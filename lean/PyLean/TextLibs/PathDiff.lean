import PyLean.DiffCore
import PyLean.TextLibs.PathPxModel
import PyLean.TextLibs.PathNtJoin

/-! `path.*` difftest cases; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Path

open Lean PyLean PyLean.Diff

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def decPV (j : Json) : Except String PV := do
  if let .ok b := j.getObjVal? "b" then return ⟨true, ← nats b⟩
  return ⟨false, ← nats (← field j "s")⟩

def decArg (j : Json) : Except String PathArg := do
  if let .ok x := j.getObjVal? "pl" then
    if let .ok e := x.getObjVal? "raise" then
      let a ← e.getArr?
      let cls ← a[0]!.getStr?
      let msg ← a[1]!.getStr?
      return .fsp "PL" (.error (match cls with
        | "ValueError" => .valueError msg
        | "TypeError" => .typeError msg
        | _ => .named cls msg)) ""
    if let .ok c := x.getObjVal? "bad" then return .fsp "PL" (.ok none) (← c.getStr?)
    return .fsp "PL" (.ok (some (← decPV x))) ""
  if let .ok c := j.getObjVal? "o" then return .other (← c.getStr?)
  return .val (← decPV j)

def decExc (j : Json) : Except String PyExc := do
  let a ← j.getArr?
  let cls ← a[0]!.getStr?
  let msg ← a[1]!.getStr?
  return match cls with
    | "ValueError" => .valueError msg
    | "TypeError" => .typeError msg
    | _ => .named cls msg

def decOs (j : Json) : Except String NtOs := do
  let env ← (← (← field j "env").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return (← nats a[0]!, ← nats a[1]!)
  let c ← field j "cwd"
  let cwdb : Py (List Nat) ← match c.getObjVal? "raise" with
    | .ok e => do let x ← decExc e; pure (Except.error x)
    | .error _ => do let x ← nats c; pure (Except.ok x)
  return { env, cwdb }

/-- The `PxOs` of a case: `decOs`, the tables of `lstat` (stat triple or errno; missing paths
`ENOENT`) and `readlink` (target bytes or errno; missing paths `EINVAL`), the uid and the password
tables. -/
def decPx (j : Json) : Except String PxOs := do
  let base ← decOs j
  let lst ← (← (← field j "lstat").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    let k ← nats a[0]!
    match a[1]!.getNat? with
    | .ok n => pure (k, (Except.error n : Except Nat PxStat))
    | .error _ =>
      let t ← a[1]!.getArr?
      pure (k, Except.ok ⟨(← t[0]!.getNat?).toUInt32, ← t[1]!.getNat?, ← t[2]!.getNat?⟩)
  let rl ← (← (← field j "readlink").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    let k ← nats a[0]!
    match a[1]!.getNat? with
    | .ok n => pure (k, (Except.error n : Except Nat (List Nat)))
    | .error _ => pure (k, Except.ok (← nats a[1]!))
  let pu ← (← (← field j "pwuid").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return (← a[0]!.getNat?, ← nats a[1]!)
  let pn ← (← (← field j "pwnam").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return (← nats a[0]!, ← nats a[1]!)
  return { base with
    lstat := fun b => match lst.find? (·.1 == b) with | some (_, x) => x | none => .error 2
    readlink := fun b => match rl.find? (·.1 == b) with | some (_, x) => x | none => .error 22
    uid := ← getNat j "uid"
    pwuid := fun u => (pu.find? (·.1 == u)).map (·.2)
    pwnam := fun n => (pn.find? (·.1 == n)).map (·.2)
    fuel := 100000 }

def decStrict (j : Json) : Except String Strict := do
  match ← getStr j "strict" with
  | "AM" => return .allowMissing
  | "ABL" => return .allButLast
  | "T" | "O" => return .other (.ok true)
  | "raise" => return .other (.error (.valueError "sb"))
  | _ => return .other (.ok false)

def encPV (v : PV) : Json := Json.arr #[toJson v.isb, toJson v.s]

def enc2 (x : PV × PV) : Json := Json.arr #[encPV x.1, encPV x.2]

/-- An argument of the `path.*obj` cases, `difftest/textlibs_pathobj_diff.py`: the state is the log of the calls. `"str"`, `"bytes"`:
what `isinstance` finds (`"r"`: raises), and `"repr"` the class name (absent: raises). `"log"`: these questions are logged. -/
def decJArg (j : Json) : Except String (JArg (List String)) := do
  let .ok c := j.getObjVal? "cls" | return .val (← decPV j)
  let k := match j.getObjVal? "id" with | .ok (.str k) => k | _ => ""
  let r : Option FsRes ← match j.getObjVal? "id", j.getObjVal? "raise", j.getObjVal? "bad" with
    | .error _, _, _ => pure none
    | _, .ok e, _ => do pure (some (.raised ⟨← decExc e, ← getBool j "caught"⟩))
    | _, _, .ok b => do pure (some (.bad (← b.getStr?)))
    | _, _, _ => do pure (some (.path (← decPV j)))
  let log := (j.getObjVal? "log").isOk
  let step {α : Type} (tag : String) (r : Py α) (s : List String) : Py α × List String := (r, if log then s ++ [k ++ tag] else s)
  let ask (key : String) : Py Bool := match j.getObjVal? key with
    | .ok (.bool b) => .ok b
    | .ok _ => .error (.valueError "cls")
    | .error _ => .ok false
  return .obj {
    name := ← c.getStr?
    fspath := r.map fun r s => (r, s ++ [k])
    isStr := step ":class" (ask "str")
    isBytes := step ":class" (ask "bytes")
    clsRepr := step ":class" (match j.getObjVal? "repr" with | .ok (.str r) => .ok r | _ => .error (.valueError "cls")) }

def runObj (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM decJArg
  let a := args.headD (.val ⟨false, []⟩)
  let out {α : Type} (enc : α → Json) (r : Py α × List String) : Json := .mkObj [("ok", .mkObj [("r", encPy enc r.1), ("log", toJson r.2)])]
  match fn with
  | "path.pjoinobj" => return out encPV (joinJ a (args.drop 1) [])
  | "path.njoinobj" => return out encPV (joinNJ a (args.drop 1) [])
  | "path.psplitobj" => return out enc2 (splitJ a [])
  | "path.psplitextobj" => return out enc2 (splitextJ a [])
  | "path.nsplitdriveobj" => return out enc2 (splitdriveJ a [])
  | "path.nsplitextobj" => return out enc2 (splitextNJ a [])
  | _ => throw s!"unknown fn {fn}"

def run (fn : String) (j : Json) : Except String Json := do
  if fn.endsWith "obj" then return ← runObj fn j
  let args ← (← (← field j "args").getArr?).toList.mapM decArg
  let a := args.headD (.other "NoneType")
  let rest := args.drop 1
  let lift (f : List Nat → PV → Json) : Json :=
    encPy id (do let v ← fspath a; return f v.s v)
  match fn with
  | "path.pisabs" => return encPy toJson (isabsP a)
  | "path.psplit" => return encPy enc2 (splitP a)
  | "path.psplitext" => return encPy enc2 (splitextP a)
  | "path.pbasename" => return encPy encPV (basenameP a)
  | "path.pdirname" => return encPy encPV (dirnameP a)
  | "path.pjoin" => return encPy encPV (joinP a rest)
  | "path.psplitroot" =>
    return lift fun s v => let (d, r, t) := splitrootP s
      Json.arr #[encPV ⟨v.isb, d⟩, encPV ⟨v.isb, r⟩, encPV ⟨v.isb, t⟩]
  | "path.pnormpath" =>
    return lift fun s v => Json.arr #[encPV ⟨v.isb, normpathC s⟩, encPV ⟨v.isb, normpathPy s⟩]
  | "path.pgetsep" => return encPy encPV (.ok (getSepP a))
  | "path.pnormcase" => return encPy encPV (normcaseP a)
  | "path.psplitdrive" => return encPy enc2 (splitdriveP a)
  | "path.pismount" => return encPy toJson (ismountPx (← decPx j) a)
  | "path.pexpanduser" => return encPy encPV (expanduserPx (← decPx j) a)
  | "path.pexpandvars" => return encPy encPV (expandvarsPx (← decPx j) a)
  | "path.pabspath" => return encPy encPV (abspathPx (← decPx j) a)
  | "path.prealpath" => return encPy encPV (realpathPx (← decPx j) a (← decStrict j))
  | "path.prelpath" =>
    let st := if (j.getObjVal? "snone").isOk then none else
      match rest.head? with
      | some (.other "NoneType") => none
      | x => x
    return encPy encPV (relpathPx (← decPx j) a st)
  | "path.pcommonpath" =>
    let stop ← match j.getObjVal? "stop" with
      | .ok .null | .error _ => pure none
      | .ok e => some <$> decExc e
    return encPy encPV (commonpathPx ⟨args, stop⟩)
  | "path.nisabs" => return encPy toJson (isabsN a)
  | "path.nsplit" => return encPy enc2 (splitNt a)
  | "path.nsplitext" => return encPy enc2 (splitextN a)
  | "path.nsplitroot" =>
    return lift fun s v => let (d, r, t) := splitrootN s
      Json.arr #[encPV ⟨v.isb, d⟩, encPV ⟨v.isb, r⟩, encPV ⟨v.isb, t⟩]
  | "path.njoin" => return encPy encPV (joinN a rest)
  | "path.nnormpath" => return lift fun s v => encPV ⟨v.isb, normpathN s⟩
  | "path.nbothseps" => return encPy encPV (.ok (bothseps a))
  | "path.nbasename" => return encPy encPV (basenameNt a)
  | "path.ndirname" => return encPy encPV (dirnameNt a)
  | "path.nnormcase" => return encPy encPV (normcaseNt a)
  | "path.nabspath" => return encPy encPV (abspathNt (← decOs j) a)
  | "path.nismount" => return encPy toJson (ismountNt (← decOs j) a)
  | "path.nisreserved" => return encPy toJson (isreservedNt a)
  | "path.nisreservedname" => return encPy toJson (isreservednameNt (← nats (← field j "name")))
  | "path.nexpanduser" => return encPy encPV (expanduserNt (← decOs j) a)
  | "path.nexpandvars" => return encPy encPV (expandvarsNt (← decOs j) a)
  | "path.nrelpath" =>
    let st := if (j.getObjVal? "snone").isOk then none else
      match rest.head? with
      | some (.other "NoneType") => none
      | x => x
    return encPy encPV (relpathNt (← decOs j) a st)
  | "path.ncommonpath" =>
    let stop ← match j.getObjVal? "stop" with
      | .ok .null | .error _ => pure none
      | .ok e => some <$> decExc e
    return encPy encPV (commonpathNt ⟨args, stop⟩)
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Path
