import PyLean.DiffCore
import PyLean.TextLibs.GlobSel
import PyLean.TextLibs.FnmatchDiff

/-! `glob.*` difftest cases; see `GlobArea` in `difftest/textlibs_diff.py`. The file system is the
case's tables (anything not listed: `ENOENT`, `EBADF` for an fd scan, success for `close`);
`fnmatch`'s `re` is the fake of `FnmatchDiff`; `_compile_pattern`'s `re.compile` raises
`ValueError('cboom')` when the code points of the regex sum to a multiple of 7, and otherwise its
`.match` is the pair (regex, ignorecase). -/

namespace PyLean.TextLibs.Glob

open Lean PyLean PyLean.Diff
open PyLean.TextLibs.Path (PV PathArg decArg nats)
open PyLean.TextLibs.Fnmatch (S encPV fakeCp fakeMt)

def decObj (j : Json) : Except String GObj := do
  if let .ok b := j.getObjVal? "b" then return .pv ⟨true, ← nats b⟩
  if let .ok s := j.getObjVal? "s" then return .pv ⟨false, ← nats s⟩
  if let .ok b := j.getObjVal? "ba" then return .byteslike "bytearray" (← nats b)
  return .other (← (← field j "o").getStr?)

def decPVg (j : Json) : Except String PV := do
  if let .ok b := j.getObjVal? "b" then return ⟨true, ← nats b⟩
  return ⟨false, ← nats (← field j "s")⟩

def decSeps (j : Json) : Except String (List S) := do
  if let .ok _ := j.getObjVal? "none" then return []
  (← (← field j "xs").getArr?).toList.mapM nats

def lk {α β : Type} [BEq α] (t : List (α × β)) (k : α) : Option β := (t.find? (·.1 == k)).map (·.2)

def decKey (j : Json) : Except String (Option Int) :=
  match j with
  | .null => pure none
  | _ => some <$> j.getInt?

def decErrOr {α : Type} (a : Json) (key : String) (f : Json → Except String α) :
    Except String (Except Nat α) := do
  if let .ok e := a.getObjVal? "e" then return .error (← e.getNat?)
  return .ok (← f (← field a key))

def decListing (a : Json) : Except String (Except Nat Listing) := do
  if let .ok e := a.getObjVal? "e" then return .error (← e.getNat?)
  let ents ← (← (← field a "ents").getArr?).toList.mapM fun x => do
    let p ← x.getArr?
    let nm ← nats p[0]!
    let d : Except Nat Bool ← match p[1]!.getBool? with
      | .ok b => pure (.ok b)
      | .error _ => pure (.error (← (← field p[1]! "e").getNat?))
    return ({ name := nm, isDir := d } : DEnt)
  let stop ← match ← field a "stop" with
    | .null => pure none
    | s => some <$> s.getNat?
  return .ok ⟨ents, stop⟩

def decTbl {β : Type} (j : Json) (f : Json → Except String β) :
    Except String (List ((Option Int × List Nat) × β)) :=
  do (← j.getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return ((← decKey a[0]!, ← nats a[1]!), ← f a[2]!)

def decOs (j : Json) : Except String GOs := do
  let lst ← decTbl (← field j "lstat") fun a => decErrOr a "m" fun m => UInt32.ofNat <$> m.getNat?
  let st ← decTbl (← field j "stat") fun a => decErrOr a "m" fun m => UInt32.ofNat <$> m.getNat?
  let op ← decTbl (← field j "open") fun a => decErrOr a "fd" fun x => (Fin.ofNat 2147483648 ·) <$> x.getNat?
  let sc ← (← (← field j "scan").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← nats a[0]!, ← decListing a[1]!)
  let fsc ← (← (← field j "fdscan").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← a[0]!.getInt?, ← decListing a[1]!)
  let cl ← (← (← field j "close").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← a[0]!.getInt?, ← a[1]!.getNat?)
  return { lstat := fun d b => (lk lst (d, b)).getD (.error 2)
           stat := fun d b => (lk st (d, b)).getD (.error 2)
           openDir := fun d b => (lk op (d, b)).getD (.error 2)
           close := fun fd => match lk cl fd with
             | some e => .error e
             | none => .ok ()
           scandir := fun b => (lk sc b).getD (.error 2)
           fdscandir := fun fd => (lk fsc fd).getD (.error 9)
           fuel := 64 }

def encRun (r : Run) : Json :=
  Json.mkObj [("ys", toJson (r.ys.map encPV)),
    ("exc", match r.exc with
      | none => Json.null
      | some e => toJson [e.className, e.message])]

def encList (l : List PV) : Json := toJson (l.map encPV)

def encAObj : AObj → Json
  | .none => Json.null
  | .bool b => toJson b
  | .int n => Json.mkObj [("i", toJson n)]
  | .path (.val v) => encPV v
  | .path (.fsp c _ _) => Json.mkObj [("o", toJson c)]
  | .path (.other c) => Json.mkObj [("o", toJson c)]

def encAud (c : AudCall) : Json := Json.arr #[toJson c.ev, Json.arr (c.args.map encAObj).toArray]

/-- The fake `re.compile` of `_compile_pattern`. -/
def fakeCompile (regex : S) (ign : Bool) : Py (S × Bool) :=
  if regex.sum % 7 = 0 then .error (.valueError "cboom") else .ok (regex, ign)

/-- An unused matcher (the `gcompile` cases only look at what `re.compile` returned). -/
def fakeMtU (_ : S × Bool) (_ : PV) (_ : Option Nat) : Py Bool := .ok true

def decEB (j : Json) : Except String (Except Nat Bool) :=
  match j.getBool? with
  | .ok b => pure (.ok b)
  | .error _ => do return .error (← (← field j "e").getNat?)

def decSListing (a : Json) : Except String (Except Nat (List SEnt × Option Nat)) := do
  if let .ok e := a.getObjVal? "e" then return .error (← e.getNat?)
  let ents ← (← (← field a "ents").getArr?).toList.mapM fun x => do
    let p ← x.getArr?
    return ({ name := ← nats p[0]!, isDir := ← decEB p[1]!, isDirNF := ← decEB p[2]! } : SEnt)
  let stop ← match ← field a "stop" with
    | .null => pure none
    | s => some <$> s.getNat?
  return .ok (ents, stop)

def decSOs (j : Json) : Except String SOs := do
  let lst ← decTbl (← field j "lstat") fun a => decErrOr a "m" fun m => UInt32.ofNat <$> m.getNat?
  let sc ← (← (← field j "scan").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    return (← nats a[0]!, ← decSListing a[1]!)
  return { lstat := fun b => (lk lst (none, b)).getD (.error 2)
           scandir := fun b => (lk sc b).getD (.error 2)
           fuel := 2000 }

/-- The fake `re.compile` of the selector cases: `ValueError('cboom')` when the code points of the
regex sum to a multiple of 29; the matcher is the regex with `I` appended when `re.IGNORECASE`. -/
def fakeSelCp (regex : S) (ign : Bool) : Py S :=
  if regex.sum % 29 = 0 then .error (.valueError "cboom") else .ok (regex ++ (if ign then [73] else []))

/-- Its `match(s[, pos])`. -/
def fakeSelMt (k : S) (s : PV) (pos : Option Nat) : Py Bool :=
  if s.isb then .error (.typeError "cannot use a string pattern on a bytes-like object")
  else
    let n := k.sum + s.s.sum + 3 * pos.getD 0
    if n % 13 = 0 then .error (.valueError "mboom") else .ok (n % 4 != 0)

def encGRun (r : GRun PV) : Json :=
  Json.mkObj [("ys", toJson (r.ys.map encPV)),
    ("exc", match r.exc with
      | none => Json.null
      | some e => toJson [e.className, e.message])]

def decRecur (j : Json) : Except String Recur := do
  match ← j.getStr? with
  | "no" => pure .no
  | "yes" => pure .yes
  | _ => pure .noSym

def runSel (fn : String) (j : Json) : Except String Json := do
  let so ← decSOs (← field j "fs")
  let parts ← (← (← field j "parts").getArr?).toList.mapM nats
  let F := GFields.init (← nats (← field j "sep")) (← getBool j "cs") (← getBool j "ped")
    (← decRecur (← field j "recur"))
  let root ← decPVg (← field j "root")
  match fn with
  | "glob.sscandir" =>
    return encPy (fun (l : List (SEnt × PV × PV) × Option PyExc) =>
      toJson (l.1.map fun (_, n, p) => Json.arr #[encPV n, encPV p])) (strScandir so root)
  | "glob.gcompile" =>
    let alt ← match ← field j "alt" with
      | .null => pure none
      | a => some <$> nats a
    let r := gCompile F (strOps so fakeCompile fakeMtU) (parts.headD []) alt
    return encPy (fun (p : S × Bool) => Json.arr #[toJson p.1, toJson p.2]) r
  | _ =>
    let O := strOps so fakeSelCp fakeSelMt
    let ex ← getBool j "ex"
    return encPy encGRun (do
      let sel ← selector F O parts
      sel root ex)

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "glob.select" | "glob.gcompile" | "glob.sscandir" => runSel fn j
  | "glob.has_magic" => return encPy toJson (hasMagic (← decObj (← field j "x")))
  | "glob.isrecursive" => return encPy toJson (.ok (isrecursive (← decObj (← field j "x"))) : Py Bool)
  | "glob.ishidden" => return encPy toJson (ishidden (← decPVg (← field j "x")))
  | "glob.escape" => return encPy encPV (escape (← decArg (← field j "x")))
  | "glob.translate" =>
    return encPy toJson (translate (← decObj (← field j "pat")) (← getBool j "rec") (← getBool j "incl")
      (← decSeps (← field j "seps")))
  | "glob.compile" =>
    let r := compilePattern fakeCompile (← decObj (← field j "pat")) (← decSeps (← field j "seps"))
      (← getBool j "cs") (← getBool j "rec")
    return encPy (fun (p : S × Bool) => Json.arr #[toJson p.1, toJson p.2]) r
  | "glob.join" => return encPy encPV (joinG (← decPVg (← field j "d")) (← decPVg (← field j "b")))
  | _ =>
    let o ← decOs (← field j "fs")
    let pat ← decPVg (← field j "pat")
    let root ← match ← field j "root" with
      | .null => pure none
      | r => some <$> decArg r
    let dfd ← decKey (← field j "dir_fd")
    let rec_ ← getBool j "rec"
    let incl ← getBool j "incl"
    let auds ← (← (← field j "aud").getArr?).toList.mapM Json.getStr?
    let aud : String → List AObj → Py Unit := fun ev _ =>
      if auds.contains ev then .error (.named "RuntimeError" "hook") else .ok ()
    match fn with
    | "glob.glob" => return encPy encList (glob fakeCp fakeMt aud o pat root dfd rec_ incl).2
    | "glob.iglob" => return encPy encRun (iglob fakeCp fakeMt aud o pat root dfd rec_ incl).2
    | "glob.iglob_aud" =>
      let r := iglob fakeCp fakeMt aud o pat root dfd rec_ incl
      return Json.mkObj [("ok", Json.mkObj [("aud", Json.arr (r.1.map encAud).toArray),
        ("raised", match r.2 with
          | .ok _ => Json.null
          | .error e => toJson e.className)])]
    | _ =>
      let d ← decPVg (← field j "d")
      let b ← decPVg (← field j "b")
      let dironly ← getBool j "dironly"
      match fn with
      | "glob.iterdir" => return encPy encRun (.ok (iterdir o d dfd dironly) : Py Run)
      | "glob.rlistdir" => return encPy encRun (.ok (rlistdir o o.fuel d dfd dironly incl) : Py Run)
      | "glob.glob0" => return encPy encList (glob0 o d b dfd dironly incl)
      | "glob.glob1" => return encPy encList (glob1 fakeCp fakeMt o d b dfd dironly incl)
      | "glob.glob2" => return encPy encRun (.ok (glob2 o d b dfd dironly incl) : Py Run)
      | "glob.lexists" => return encPy toJson (lexistsG o d dfd)
      | "glob.isdir" => return encPy toJson (isdirG o d dfd)
      | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Glob
