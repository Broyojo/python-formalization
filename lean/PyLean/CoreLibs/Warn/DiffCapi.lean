import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Warn.Capi
import PyLean.CoreLibs.Warn.DiffCall
import PyLean.CoreLibs.Warn.DiffFmt

/-! `warn.capi_*` cases (`corelibs_diff.py`, `WARN_CAPI=1`): the C API through `ctypes`, the
unawaited async generator method and coroutine warnings through real objects, `get_source_line`
through `_warnings.warn_explicit(module_globals=G)`, and the fork hooks.

Categories: 1 UserWarning, 3 DeprecationWarning, 5 `BadInit` (its `__init__` raises
`ValueError('bad message')`), 8 ResourceWarning, 9 RuntimeWarning, 10 the int 5 (not callable),
11 ValueError, 12 `W1` (a UserWarning subclass); sources 0..2, 100 the async generator, 101 the
coroutine. Filters are empty and `defaultaction` is the case's `act`; `_showwarnmsg` records.
The stack cases use the frames and globals of `warn.call_c`. The `%p` address in `repr()` of a
coroutine or async generator is the token `<REPR>` on both sides (the harness replaces the
`repr()` it computed before the drop). Filenames given as bytes are valid UTF-8 (Lean's `String`
holds no lone surrogate), so the filesystem codec is the strict decoder here. -/

namespace PyLean.CoreLibs.Warn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc

def capiHier : Hier := ⟨fun c b =>
  dHier.sub c b || (c == "RWSub" && (b == "RuntimeWarning" || excIsA "Warning" b))⟩

def capiCatName : Nat → String
  | 1 => "UserWarning" | 3 => "DeprecationWarning" | 5 => "BadInit" | 8 => "ResourceWarning"
  | 9 => "RuntimeWarning" | 11 => "ValueError" | 12 => "W1" | _ => "?"

def capiMk (k : Nat) : Py Unit :=
  if k = 5 then .error (.valueError "bad message")
  else if k = 10 then .error (.typeError "'int' object is not callable")
  else .ok ()

/-- The warning `PyErr_SetObject(category, message)` raises is an instance of the category. -/
def capiExc (cat : Nat) (e : PyExc) : Json :=
  match e with
  | .named "Warning" t => Json.arr #["exc", jStr (capiCatName cat), jStr t]
  | e => Json.arr #["exc", jStr e.className, jStr e.message]

def capiOut (cat : Nat) (o : Py Bool) : Json :=
  match o with
  | .ok b => Json.arr #["ok", jBool b]
  | .error e => capiExc cat e

def capiMod : ModArg → Json
  | .some s => jStr s
  | .obj => Json.arr #["obj"]
  | _ => .null

def capiEnv (imp : Py Unit) : Env :=
  { isSub := fun _ _ => .ok true, isSubPy := fun _ _ => false, matchFilename := matchFilename,
    shw := .call (.ok ()) (.ok ()), hier := capiHier, importW := imp }

def capiCfg (j : Json) : Except String WCfg := do
  let act ← (← j.getObjVal? "act").getStr?
  return ⟨false, false, .val (.str act), .dict []⟩

def capiCatOpt (j : Json) : Except String (Option Nat) := do
  match ← j.getObjVal? "cat" with
  | .null => return none
  | v => return some (← v.getNat?)

def jBytes (j : Json) : Except String (List Nat) := do (← jArr j).mapM (fun x => x.getNat?)

def capiBeh (i : Nat) : Py String :=
  match i with
  | 0 => .ok "S0" | 1 => .ok "é\u2028" | 2 => .ok "" | 3 => .error (.valueError "sv")
  | 4 => .error (.named "RuntimeError" "sr")
  | _ => .error (.typeError "warn_CapiObj.__str__() must return a str, not int")

def capiBehR (i : Nat) : Py String :=
  match i with
  | 5 => .error (.typeError "warn_CapiObj.__repr__() must return a str, not int")
  | i => capiBeh i

def pPiece (j : Json) : Except String FPiece := do
  match ← jStrAt j 0 with
  | "lit" => return .lit (← jBytes (← jGetI j 1))
  | "pct" => return .pct
  | "s" => return .s (← jBytes (← jGetI j 1))
  | "d" => return .d (← jIntAt j 1)
  | "U" => return .U (← jStrAt j 1)
  | "S" => return .S (capiBeh (← jNatAt j 1))
  | _ => return .R (capiBehR (← jNatAt j 2))

def pPieces (j : Json) : Except String (List FPiece) := do (← jArr j).mapM pPiece

/-- The stack and globals of a case (as `runCall`). -/
def capiW (j : Json) : Except String (WEnv × Nat) := do
  let gs ← (← jArr (← j.getObjVal? "globals")).mapM pGlob
  let k := gs.length
  let globals : Nat → Globals := fun i =>
    if h : i < k then gs[i] else if i = k then ⟨.str "sys", .missing⟩
    else if i = k + 1 then ⟨.str "_py_warnings", .missing⟩ else ⟨.str "top", .missing⟩
  let frames ← (← jArr (← j.getObjVal? "frames")).mapM fun f => do
    return (⟨← jStrAt f 0, (← jIntAt f 2) + 2, ← jNatAt f 1⟩ : Frame)
  return ({ frames := frames ++ [⟨"<top>", 3, k + 2⟩], self := ⟨"PYW", 505, k + 1⟩, globals := globals,
            sysG := k, userWarning := 1, mkMsg := capiMk, lines := fun _ => .ok () }, k)

/-- `[out, shown, registries]` of a stack case: `text` and `cat` are the message and category the
C function passes (when it gets that far). -/
def capiStackJson (W : WEnv) (k : Nat) (cat : Nat) (text : String) (r : CRes) : Json :=
  let sh : Json := match r.src, r.w.ctx with
    | some s, some x => Json.arr #[jStr x.filename, jInt x.lineno, capiMod x.module, jStr text, toJson cat,
        jOpt toJson s]
    | _, _ => .null
  let regs := (List.range (k + 3)).map fun i =>
    match r.w.reg with
    | some (g, r') => if g = i then jRegV (.dict r') else jRegV (W.globals i).reg
    | none => jRegV (W.globals i).reg
  Json.arr #[capiOut cat r.w.out, sh, Json.arr regs.toArray]

def textOr (p : Py String) : String := match p with
  | .ok t => t
  | .error _ => ""

def runCapiDw (fn : String) (j : Json) : Except String Json := do
  let (W, k) ← capiW j
  let K ← capiCfg j
  let E := capiEnv (.ok ())
  match fn with
  | "capi_ex" =>
    let cat ← capiCatOpt j
    let text ← jBytes (← j.getObjVal? "text")
    let sl ← (← j.getObjVal? "sl").getInt?
    let r := pyErrWarnEx 9 W E K [] VER cat text sl
    return Json.mkObj [("ok", capiStackJson W k (cat.getD 9) (textOr (fromCStr text)) r)]
  | "capi_fmt" =>
    let cat ← capiCatOpt j
    let ps ← pPieces (← j.getObjVal? "ps")
    let sl ← (← j.getObjVal? "sl").getInt?
    let r := pyErrWarnFormat 9 W E K [] VER cat sl ps
    return Json.mkObj [("ok", capiStackJson W k (cat.getD 9) (textOr (fromFormat ps)) r)]
  | _ =>
    let src : Option Nat := match j.getObjVal? "src" with
      | .ok v => v.getNat?.toOption
      | _ => none
    let ps ← pPieces (← j.getObjVal? "ps")
    let sl ← (← j.getObjVal? "sl").getInt?
    let r := pyErrResourceWarning 9 8 W E K [] VER src sl ps
    return Json.mkObj [("ok", capiStackJson W k 8 (textOr (fromFormat ps)) r)]

def jUnr (u : Unr) : Json :=
  Json.arr #[jStr (match u.exc with | .named "Warning" _ => "RuntimeWarning" | e => e.className),
    jStr u.exc.message, jOpt jStr u.msg]

def runCapiUnaw (fn : String) (j : Json) : Except String Json := do
  let (W, k) ← capiW j
  let K ← capiCfg j
  let q ← j.getObjVal? "qual"
  let qk ← jStrAt q 0
  let qt ← jStrAt q 1
  let objRepr : Py String := if qk = "sr" then .error (.named "RuntimeError" "qs") else .ok "<REPR>"
  if fn = "capi_agen" then
    let E := capiEnv (.ok ())
    let meth ← (← j.getObjVal? "meth").getStr?
    let qualRepr : Py String := if qk = "rr" then .error (.valueError "qr") else .ok ("'" ++ qt ++ "'")
    let (r, us, _) := cUnawaitedAgen 9 W E K [] VER 100 (.ok ("'" ++ meth ++ "'")) qualRepr objRepr none
    let text := textOr (do let b ← qualRepr; pure ("coroutine method '" ++ meth ++ "' of " ++ b ++ " was never awaited"))
    let base := capiStackJson W k 9 text r
    let out : Json := match r.w.out with
      | .ok b => Json.arr #["ok", jBool b]
      | .error _ => Json.arr #["ok", jBool false]
    match base with
    | .arr a => return Json.mkObj [("ok", Json.arr #[out, a[1]!, a[2]!, Json.arr (us.map jUnr).toArray, jBool false])]
    | _ => throw "bad"
  else
    let imp ← (← j.getObjVal? "imp").getStr?
    let importW : Py Unit := match imp with
      | "raise" => .error (.named "RuntimeError" "no import")
      | "none" => .error (.named "ModuleNotFoundError" "import of warnings halted; None in sys.modules")
      | _ => .ok ()
    let E := capiEnv importW
    let ufn ← (← j.getObjVal? "ufn").getStr?
    let fnAttr : AttrR Unit := match ufn with
      | "del" => .missing
      | "ga" => .raises (.keyError "'k'")
      | "gae" => .raises (.named "AE" "a")
      | _ => .found ()
    let call : Py Unit := match ufn with
      | "rw" => .error (.named "RuntimeWarning" "rw")
      | "rwsub" => .error (.named "RWSub" "rws")
      | "ve" => .error (.valueError "v")
      | _ => .ok ()
    let qualStr : Py String := if qk = "sr" then .error (.named "RuntimeError" "qs") else .ok qt
    let (ro, us) := cUnawaitedCoro 9 W E K [] VER 101 fnAttr call qualStr objRepr
    let called := match getWarningsAttr E.hier true E.importW true fnAttr, call with
      | .ok (some ()), .ok () => true
      | _, _ => false
    let text := textOr (do let b ← qualStr; pure ("coroutine '" ++ b ++ "' was never awaited"))
    let (out, sh, regs) : Json × Json × Json := match ro with
      | none => (Json.arr #["ok", jBool false], .null,
          Json.arr ((List.range (k + 3)).map fun i => jRegV (W.globals i).reg).toArray)
      | some r =>
        match capiStackJson W k 9 text r with
        | .arr a => (match r.w.out with
            | .ok b => Json.arr #["ok", jBool b]
            | .error _ => Json.arr #["ok", jBool false], a[1]!, a[2]!)
        | _ => (.null, .null, .null)
    return Json.mkObj [("ok", Json.arr #[out, sh, regs, Json.arr (us.map jUnr).toArray, jBool called])]

def capiXReg (kind : String) : RegArg :=
  match kind with
  | "empty" => .dict []
  | "stale" => .dict [(.version, exactInt (VER - 1))]
  | "seen" => [(Key.version, exactInt VER), (.tri "m" 9 1, exactInt 1), (.tri "m" 1 7, exactInt 1)].foldl
      (fun r (k, v) => regSet r k v) [] |> .dict
  | "obj" => .obj
  | _ => .none

/-- The registry after the call: the one `warn_explicit` left, or the argument untouched when the
call failed before reaching it. -/
def capiXJson (reg : RegArg) (cat : Nat) (fn text : String) (ln : Int) (mod : ModArg) (x : XRes) : Json :=
  let sh : Json := match x.src with
    | some _ => Json.arr #[jStr fn, jInt ln, capiMod mod, jStr text, toJson cat, .null]
    | none => .null
  let r : Option Reg := match x.r.reg, reg with
    | some r, _ => some r
    | none, .dict r => some r
    | none, _ => none
  Json.arr #[capiOut cat x.r.out, sh, jOpt jReg r]

def runCapiX (fn : String) (j : Json) : Except String Json := do
  let K ← capiCfg j
  let E := capiEnv (.ok ())
  let cat ← capiCatOpt j
  let ln ← (← j.getObjVal? "ln").getInt?
  let reg := capiXReg (← (← j.getObjVal? "reg").getStr?)
  if fn = "capi_xo" then
    let m ← j.getObjVal? "msg"
    let msg : XMsg ← match ← jStrAt m 0 with
      | "s" => pure (.str (← jStrAt m 1))
      | _ => pure (.warn (← jNatAt m 1) (← jStrAt m 2))
    let file ← (← j.getObjVal? "file").getStr?
    let mo ← j.getObjVal? "modv"
    let mod : ModArg ← match ← jStrAt mo 0 with
      | "null" => pure .omitted
      | "s" => pure (.some (← jStrAt mo 1))
      | "none" => pure .none
      | _ => pure .obj
    let x := pyErrWarnExplicitObject 9 E K [] VER capiMk cat msg file ln mod reg
    let (text, c) := match msg with
      | .str t => (t, cat.getD 9)
      | .warn k t => (t, k)
    return Json.mkObj [("ok", capiXJson reg c file text ln mod x)]
  else
    let file ← jBytes (← j.getObjVal? "file")
    let modB : Option (List Nat) ← match ← j.getObjVal? "modv" with
      | .null => pure none
      | v => pure (some (← jBytes v))
    let fsDec := fromCStr
    let fileS := textOr (fromCStr file)
    let modA : ModArg := match modB with
      | none => .omitted
      | some b => match fromCStr b with
        | .ok s => .some s
        | .error _ => .omitted
    if fn = "capi_x" then
      let text ← jBytes (← j.getObjVal? "text")
      let x := pyErrWarnExplicit 9 E K [] VER capiMk fsDec cat text file ln modB reg
      return Json.mkObj [("ok", capiXJson reg (cat.getD 9) fileS (textOr (fromCStr text)) ln modA x)]
    else
      let ps ← pPieces (← j.getObjVal? "ps")
      let x := pyErrWarnExplicitFormat E K [] VER capiMk fsDec cat file ln modB reg ps
      return Json.mkObj [("ok", capiXJson reg (cat.getD 9) fileS (textOr (fromFormat ps)) ln modA x)]

def pNmO (s : String) : NmO :=
  match s with
  | "m" => .str "m"
  | "pkg.m" => .str "pkg.m"
  | "none" => .none
  | _ => .obj 7

def runCapiGsl (j : Json) : Except String Json := do
  let srcs ← j.getObjVal? "srcs"
  let srcOf : String → Py SrcO := fun key =>
    match srcs.getObjVal? key with
    | .ok s => match s.getArrVal? 0 with
      | .ok (.str "str") => match s.getArrVal? 1 with
        | .ok (.str t) => .ok (.str t)
        | _ => .error (.valueError "nosrc")
      | .ok (.str "none") => .ok .none
      | .ok (.str "bytes") => .ok (.obj "bytes")
      | .ok (.str "imp") => .error (.named "ImportError" "imp")
      | .ok (.str "mnf") => .error (.named "ModuleNotFoundError" "mnf")
      | .ok (.str "myimp") => .error (.named "MyImportError" "my")
      | _ => .error (.valueError "nosrc")
    | .error _ => .error (.valueError "nosrc")
  let getSource : NmO → Py SrcO := fun n => match n with
    | .str "m" => srcOf "m"
    | .str "pkg.m" => srcOf "pkg.m"
    | .none => srcOf "n"
    | .obj 7 => srcOf "i"
    | _ => .error (.valueError "nosrc")
  let bless : Py (AttrR (NmO → Py SrcO)) := match ← (← j.getObjVal? "bless").getStr? with
    | "raise" => .error (.named "RuntimeError" "bless")
    | "none" | "nogs" => .ok .missing
    | "gsve" => .ok (.raises (.valueError "gs"))
    | "gsae" => .ok (.raises (.named "AE" "a"))
    | _ => .ok (.found getSource)
  let spec : DLook (AttrR NmO) := match ← (← j.getObjVal? "spec").getStr? with
    | "missing" => .missing
    | "none" | "noname" => .val .missing
    | "namenone" => .val (.found .none)
    | "m" => .val (.found (.str "m"))
    | "pkg.m" => .val (.found (.str "pkg.m"))
    | "int" => .val (.found (.obj 7))
    | "ae" => .val (.raises (.named "AE" "a"))
    | "ve" => .val (.raises (.valueError "sn"))
    | _ => .raises (.named "RuntimeError" "eq")
  let name : DLook NmO := match ← (← j.getObjVal? "name").getStr? with
    | "missing" => .missing
    | "eq" => .raises (.named "RuntimeError" "eq")
    | s => .val (pNmO s)
  let G : GsEnv := ⟨capiHier, bless, spec, name⟩
  let ln ← (← j.getObjVal? "ln").getInt?
  let r := cGetSourceLine G ln
  return Json.mkObj [("ok", encR (jOpt jStr) r)]

/-- The child's `[lock held, successful _release_lock() calls (at most 6), _acquire_lock() returned]`
after a fork from thread 0. -/
def runCapiFork (j : Json) : Except String Json := do
  let n ← (← j.getObjVal? "n").getNat?
  let l : LockSt := match ← (← j.getObjVal? "who").getStr? with
    | "self" => ⟨some 0, n⟩
    | "other" => ⟨some 1, n⟩
    | _ => ⟨none, 0⟩
  let c := forkChild 0 l
  let rec rel : Nat → LockSt → Nat
    | 0, _ => 0
    | f + 1, s => match cRelease 0 s with
      | .ok s' => rel f s' + 1
      | .error _ => 0
  let after := (List.range (rel 6 c)).foldl (fun s _ => match cRelease 0 s with | .ok s' => s' | .error _ => s) c
  return Json.mkObj [("ok", Json.arr #[jBool c.owner.isSome, toJson (rel 6 c), jBool (cAcquire 0 after).isSome])]

def capiHandler1 : Handler := fun fn j =>
  match fn with
  | "capi_ex" | "capi_fmt" | "capi_res" => some (runCapiDw fn j)
  | "capi_agen" | "capi_coro" => some (runCapiUnaw fn j)
  | "capi_xo" | "capi_x" | "capi_xf" => some (runCapiX fn j)
  | "capi_gsl" => some (runCapiGsl j)
  | "capi_fork" => some (runCapiFork j)
  | _ => none

def capiHandler : Handler := fun fn j => (capiHandler1 fn j).map (·.map cpify)

end PyLean.CoreLibs.Warn
