import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Warn.DiffOps
import PyLean.CoreLibs.Warn.DiffWe
import PyLean.CoreLibs.Warn.Depr
import PyLean.CoreLibs.Warn.MatchFn
import PyLean.CoreLibs.Warn.Unawaited

/-! `warn.fmt`, `warn.fimpl`, `warn.wm`, `warn.show`, `warn.mf`, `warn.depinit`, `warn.depcall`,
`warn.depfn` and `warn.unaw` cases (`corelibs_diff.py`, the `_py_warnings` formatting part).

Objects 0..4 are the harness's `warn_FOBJ`, 10..14 its categories `warn_FCAT` (UserWarning, a
falsy class `FW`, a class whose `bool()` raises `BE('cb')`, one whose `__name__` raises
`RuntimeError('cn')`, one whose `__name__` is 42), 5..7 the `deprecated` messages (a str
subclass, an object whose `__class__` is `str`, one whose `__class__` raises). `BE` is a
`BaseException` subclass, `MyOSError` an `OSError` subclass. A recorder callback that must report
its arguments "raises" the sentinel `REC` (it is always the body's last step), and the case is run
again with it succeeding. -/

namespace PyLean.CoreLibs.Warn

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc PyLean.CoreLibs.Warn.Fmt

def be (m : String) : PyExc := .named "BE" m

def dE : Fmt.OEnv where
  fmt k := match k with
    | 0 => .ok "F0" | 1 => .error (.valueError "f1") | 2 => .ok "F2" | 3 => .ok "F3" | 4 => .ok "F4"
    | _ => .ok "?"
  str k := match k with
    | 0 => .ok "S0" | 1 => .error (.keyError "'s1'") | 2 => .ok "S2" | 3 => .ok "S3" | 4 => .ok "S4"
    | _ => .ok "?"
  repr k := match k with
    | 0 => .ok "R0" | 1 => .error (.typeError "r1") | 2 => .ok "R2" | 3 => .error (be "r3") | 4 => .ok "R4"
    | _ => .ok "?"
  truth k := match k with
    | 1 => .error (.zeroDivisionError "b1") | 2 => .ok false | 11 => .ok false | 12 => .error (be "cb")
    | _ => .ok true
  name k := match k with
    | 0 => .error (attrErr "O0" "__name__") | 1 => .error (.named "RuntimeError" "n1")
    | 2 => .ok (.str "nm2") | 3 => .ok (.int 42) | 4 => .error (.named "AttributeError" "a4")
    | 10 => .ok (.str "UserWarning") | 11 => .ok (.str "FW") | 12 => .ok (.str "CB")
    | 13 => .error (.named "RuntimeError" "cn") | 14 => .ok (.int 42)
    | _ => .ok (.str "?")
  strip k := match k with
    | 0 => .ok (.str "st0") | 1 => .error (.indexError "t1") | 2 => .ok (.obj 0) | 3 => .ok (.int 7)
    | _ => .ok .none
  write k _ := match k with
    | 0 => .ok () | 1 => .error (.named "OSError" "w1") | 2 => .error (.valueError "w2")
    | 3 => .error (.named "MyOSError" "w3") | _ => .error (be "w4")

def recE : PyExc := .named "REC" ""

def pO (j : Json) : Except String O :=
  match j with
  | .null => .ok .none
  | .str s => .ok (.str s)
  | v => do
    match v.getObjVal? "i" with
    | .ok n => return .int (← n.getInt?)
    | .error _ => match v.getObjVal? "p" with
      | .ok p => do
        let k ← p.getNat?
        let neg ← (← v.getObjVal? "neg").getBool?
        return .int (if neg then -((10 : Int) ^ k) else (10 : Int) ^ k)
      | .error _ => return .obj (← (← v.getObjVal? "o").getNat?)

def jO : O → Json
  | .none => Json.null
  | .str s => jStr s
  | .int i => if i.natAbs < 10 ^ 300 then Json.mkObj [("i", toJson i)] else Json.mkObj [("big", toJson true)]
  | .obj k => Json.mkObj [("o", toJson k)]

def fld (j : Json) (k : String) : Except String O := do pO (← j.getObjVal? k)

def lcEnv (kind : String) : Py Unit × (O → O → Py O) :=
  match kind with
  | "none" => (.error (.named "ImportError" "import of linecache halted; None in sys.modules"), fun _ _ => .ok .none)
  | "raise" => (.ok (), fun _ _ => .error (.valueError "lc"))
  | "be" => (.ok (), fun _ _ => .error (be "lc"))
  | "empty" => (.ok (), fun _ _ => .ok (.str ""))
  | "obj2" => (.ok (), fun _ _ => .ok (.obj 2))
  | "obj0" => (.ok (), fun _ _ => .ok (.obj 0))
  | "obj3" => (.ok (), fun _ _ => .ok (.obj 3))
  | _ => (.ok (), fun fn _ => .ok (.str ("  code " ++ (match fn with | .str s => s | _ => "?") ++ " \t")))

def pFEnv (j : Json) (E : Fmt.OEnv) : Except String Fmt.FEnv := do
  let (imp, gl) := lcEnv (optStr j "lc" "text")
  let tm := optStr j "tm" "none"
  let frames ← match j.getObjVal? "frames" with
    | .ok (.arr a) => a.toList.mapM fun f => do return (← pO (← jGetI f 0), ← pO (← jGetI f 1))
    | _ => pure []
  return { E := E, H := dHier, lcImport := imp, getline := gl,
           tmImport := if tm = "none" then .error (.named "ImportError" "import of tracemalloc halted; None in sys.modules") else .ok (),
           isTracing := match tm with
             | "raisetr" => .error (.valueError "tr") | "betr" => .error (be "tr")
             | "off" | "offtb" => .ok false | _ => .ok true,
           getTb := fun _ => match tm with
             | "raisetb" => .error (.keyError "'tb'") | "betb" => .error (be "tb")
             | "tb" | "offtb" => .ok (some frames) | _ => .ok none }

def jExc (e : PyExc) : Json := Json.arr #["exc", jStr e.className, jStr e.message]

def jPyS (r : Py String) : Json :=
  match r with
  | .ok s => Json.arr #["ok", jStr s]
  | .error e => jExc e

def runFmt (fn : String) (j : Json) : Except String Json := do
  let msg ← fld j "message"
  let cat ← fld j "category"
  let filename ← fld j "filename"
  let lineno ← fld j "lineno"
  let line ← fld j "line"
  let F ← pFEnv j dE
  match fn with
  | "fmt" =>
    return Json.mkObj [("ok", Json.arr #[jPyS (formatwarning F msg cat filename lineno line), Json.arr #[]])]
  | "fimpl" =>
    let src ← fld j "source"
    let r := (wmInit dE msg cat filename lineno .none line src).bind (formatImpl F)
    return Json.mkObj [("ok", Json.arr #[jPyS r, Json.arr #[]])]
  | "wm" =>
    let src ← fld j "source"
    let file ← fld j "file"
    let module ← fld j "module"
    let sub := optBool j "sub"
    let r := match wmInit dE msg cat filename lineno file line src module with
      | .ok m => Json.arr #["ok", Json.arr #[jO m.catName, jPyS (wmStr dE m),
          jPyS (wmRepr (if sub then "warn_SubWM" else "WarningMessage") (if sub then .ok "SUB" else wmStr dE m))]]
      | .error e => jExc e
    return Json.mkObj [("ok", Json.arr #[r, Json.arr #[]])]
  | _ =>
    let file ← fld j "file"
    -- `missingctx`: a `_Context` whose `log` was deleted; `aw_*`: a subprocess with
    -- `-X context_aware_warnings=1`, inside `catch_warnings()` (`aw_missing`, the log deleted),
    -- `catch_warnings(record=True)` (`aw_record`), or outside one (`aw_gmissing`)
    let (cls, log) : Fmt.CtxCls × Fmt.LogV := match optStr j "ctx" "global" with
      | "list" | "aw_record" => (.ctx, .list 0)
      | "missing" | "aw_gmissing" => (.glob, .missing)
      | "missingctx" | "aw_missing" => (.ctx, .missing)
      | _ => (.glob, globalCtxInit)
    let stderr : Py O ← match j.getObjVal? "stderr" with
      | .ok .null => pure (.ok .none)
      | .ok (.str "del") => pure (.error (.named "AttributeError" "module 'sys' has no attribute 'stderr'"))
      | .ok (.str "s") => pure (.ok (.str "s"))
      | .ok v => pure (.ok (← pO v))
      | _ => pure (.ok .none)
    let S : Fmt.SEnv := { F := F, cls := cls, log := log, stderr := stderr }
    let r := showwarning S msg cat filename lineno file line
    -- the attempted write, from a run whose `write` reports its arguments
    let Srec : Fmt.SEnv := { S with F := { F with E := { dE with write := fun k t => .error (.named "REC" (toString k ++ "\x01" ++ t)) } } }
    let att := match showwarning Srec msg cat filename lineno file line with
      | .error (.named "REC" s) => match s.splitOn "\x01" with
        | k :: rest => Json.arr #[Json.arr #[toJson k.toNat!, jStr ("\x01".intercalate rest)]]
        | _ => Json.arr #[]
      | _ => Json.arr #[]
    let res := match r with
      | .ok (.logged _ m) => Json.arr #["ok", Json.arr (#[jStr "logged", toJson (1 : Nat)] ++
          #[m.message, m.category, m.filename, m.lineno, m.file, m.line, m.source, m.module, m.catName].map jO)]
      | .ok _ => Json.arr #["ok", Json.arr #["done"]]
      | .error e => jExc e
    return Json.mkObj [("ok", Json.arr #[res, att])]

/-! ## `_match_filename` -/

def strDrop (s : String) (i : Nat) : String := String.ofList (s.toList.drop i)

def pPat (j : Json) : Except String MatchFn.Pat := do
  let k ← jStrAt j 0
  let t ← jStrAt j 1
  let hit : MatchFn.MR := .obj (.ok true)
  match k with
  | "lit" => return fun s p => .ok (if (strDrop s (p.getD 0)).startsWith t then hit else .none)
  | "end" => return fun s p => .ok (if strDrop s (p.getD 0) = t then hit else .none)
  | "caret" => return fun s p => .ok (if p.getD 0 = 0 ∧ s.startsWith t then hit else .none)
  | "any" => return fun _ _ => .ok hit
  | _ =>
    let kind ← jStrAt j 2
    return fun s p =>
      if !(strDrop s (p.getD 0)).startsWith t then .ok .none
      else match kind with
        | "f" => .ok (.obj (.ok false))
        | "raise" => .error (.valueError "pm")
        | "braise" => .ok (.obj (.error (be "mb")))
        | _ => .ok hit

def runMf (j : Json) : Except String Json := do
  let p ← pPat (← j.getObjVal? "pat")
  let fnm ← (← j.getObjVal? "filename").getStr?
  let win ← (← j.getObjVal? "win").getBool?
  let r := match MatchFn.matchFilename p fnm win with
    | .ok b => Json.arr #["ok", jBool b]
    | .error e => jExc e
  return Json.mkObj [("ok", r)]

/-! ## `deprecated` -/

def dM : Depr.MsgE where
  isStr k := match k with
    | 5 | 6 => .ok true | 7 => .error (.named "RuntimeError" "cls") | _ => .ok false
  tpName k := match k with
    | 0 => "O0" | 1 => "O1" | 2 => "O2" | 3 => "O3" | 4 => "O4" | 5 => "warn_StrSub" | 6 => "warn_LieStr"
    | _ => "warn_RaiseCls"

def runDepInit (j : Json) : Except String Json := do
  let r := match Depr.deprInit dM (← fld j "message") (← fld j "category") (← fld j "stacklevel") with
    | .ok d => Json.arr #["ok", Json.arr #[jO d.message, jO d.category, jO d.stacklevel]]
    | .error e => jExc e
  return Json.mkObj [("ok", r)]

def noattr (tp : String) : PyExc :=
  .named "AttributeError" s!"'{tp}' object has no attribute '__deprecated__' and no __dict__ for setting new attributes"

/-- `object.__new__` is 1. -/
def objNew : Nat := 1

def argE (kind : String) : Depr.ArgE :=
  let base : Depr.ArgE := {
    setDep := .ok (), isType := .ok false, callable := false, getNew := .ok objNew,
    wraps := (fun _ => .ok ()), setNew := .ok (), ownInitSub := .ok false, getInitSub := .ok 0,
    isMethod := (fun _ => .ok false), func := (fun f => .ok f), setInitSub := .ok (), wrapsArg := .ok (),
    isCoroFn := .ok false, repr := .ok "?" }
  match kind with
  | "plain" => { base with isType := .ok true, callable := true }
  | "newc" => { base with isType := .ok true, callable := true, getNew := .ok 2 }
  | "isub" => { base with isType := .ok true, callable := true, ownInitSub := .ok true, getInitSub := .ok 3, isMethod := (fun f => .ok (f = 3)), func := (fun _ => .ok 4) }
  | "isubsm" => { base with isType := .ok true, callable := true, ownInitSub := .ok true, getInitSub := .ok 5 }
  | "int" => { base with isType := .ok true, callable := true, getNew := .ok 6, setNew := .error (.typeError "cannot set '__new__' attribute of immutable type 'int'"), setDep := .error (.typeError "cannot set '__deprecated__' attribute of immutable type 'int'") }
  | "func" | "lam" => { base with callable := true }
  | "afunc" => { base with callable := true, isCoroFn := .ok true }
  | "builtin" => { base with callable := true, setDep := .error (.named "AttributeError" "'builtin_function_or_method' object has no attribute '__deprecated__' and no __dict__ for setting new attributes") }
  | "five" => { base with repr := .ok "5", setDep := .error (noattr "int") }
  | "bad" => { base with repr := .error (.typeError "r1") }
  | _ => { base with repr := .ok "'s'", setDep := .error (noattr "str") }

def clsName (kind : String) : String :=
  match kind with
  | "plain" => "P" | "newc" => "N" | "isub" => "I" | "isubsm" => "J" | _ => "S"

/-- `stacklevel + 1` for object 0 (no `__add__`). -/
def dAdd : Nat → Py O := fun _ => .error (.typeError "unsupported operand type(s) for +: 'O0' and 'int'")

/-- One call of an installed function: the warn call it made (via a recording `warn`) and its
outcome. -/
def runInner (d : Depr.Dep) (call : Depr.WarnE → Py O) : Json × Json :=
  let catN : O → String := fun c => match c with
    | .obj 100 => "DeprecationWarning" | .obj 101 => "UserWarning" | _ => "?"
  let rec_ : Depr.WarnE := { warn := fun _ _ _ => .error (.named "REC" ""), add := dAdd }
  let ok_ : Depr.WarnE := { warn := fun _ _ _ => .ok (), add := dAdd }
  let calls := match call rec_ with
    | .error (.named "REC" _) => match Depr.addOne dAdd d.stacklevel with
      | .ok sl => Json.arr #[Json.arr #[jO d.message, jStr (catN d.category), jO sl]]
      | .error _ => Json.arr #[]
    | _ => Json.arr #[]
  let res := match call ok_ with
    | .ok _ => Json.arr #["ok"]
    | .error e => jExc e
  (res, calls)

def runDepCall (j : Json) : Except String Json := do
  let kind ← (← j.getObjVal? "arg").getStr?
  let msg ← (← j.getObjVal? "msg").getStr?
  let cat : O := match j.getObjVal? "category" with
    | .ok (.str "DW") => .obj 100 | .ok (.str "UW") => .obj 101 | _ => .none
  let sl ← match j.getObjVal? "stacklevel" with
    | .ok (.str "x") => pure (O.str "x")
    | .ok v => pO v
    | _ => pure O.none
  let d : Depr.Dep := ⟨.str msg, cat, sl⟩
  let A := argE kind
  let r := Depr.depCall A d
  let first := match r with
    | .ok (.wrapper _) => Json.arr #["ok", "wrapper"]
    | .ok _ => Json.arr #["ok", "same"]
    | .error e => jExc e
  let dep : Json := match r with
    | .ok _ => if kind = "int" ∨ kind = "builtin" then Json.null else jStr msg
    | .error _ => Json.null
  let isCls := kind = "plain" ∨ kind = "newc" ∨ kind = "isub" ∨ kind = "isubsm" ∨ kind = "int"
  let fnRes : Py O := match kind with
    | "func" => .ok (.int 2) | "lam" => .ok (.int 3) | "afunc" => .ok (.str "coro")
    | "builtin" => .error (.typeError "object of type 'int' has no len()")
    | _ => .ok .none
  let jv : Py O → Json := fun v => match v with
    | .ok (.int i) => Json.arr #["ok", toJson i]
    | .ok (.str s) => Json.arr #["ok", jStr s]
    | .ok _ => Json.arr #["ok"]
    | .error e => jExc e
  let noWarn : Json := Json.arr #[]
  let rest : Array Json := match r with
    | .error _ => #[]
    | .ok out =>
      if isCls then
        -- `res()`, `res(1)`, `type("S", (res,), {})`, `type("S", (res,), {})()`; the class is 9, a
        -- subclass 10; `original_new(...)` succeeds
        let N (c : Nat) : Depr.NewE := {
          initIsObj := .ok (kind != "newc"),
          name := .ok (if c = 9 then clsName kind else "S"), callOrig := (fun _ => .ok (.obj 0)) }
        match out with
        | .cls orig _ =>
          let a := runInner d fun W => Depr.newCall W d 9 orig objNew 9 false (N 9)
          let b := runInner d fun W => Depr.newCall W d 9 orig objNew 9 true (N 9)
          let c := runInner d fun W => Depr.fwdCall W d (.ok .none)
          let e := runInner d fun W => do
            let _ ← Depr.fwdCall W d (.ok .none)
            -- `S()`: `cls` is not `arg`, so no warning
            Depr.newCall { W with warn := fun _ _ _ => .ok () } d 9 orig objNew 10 false (N 10)
          #[a.1, a.2, b.1, b.2, c.1, c.2, e.1, e.2]
        | _ =>
          -- `category` is `None`: the class is unchanged
          let b := if kind = "newc" then Json.arr #["ok"]
            else jExc (.typeError (clsName kind ++ "() takes no arguments"))
          #[Json.arr #["ok"], noWarn, b, noWarn, Json.arr #["ok"], noWarn, Json.arr #["ok"], noWarn]
      else if kind = "five" ∨ kind = "bad" ∨ kind = "str" then #[]
      else match out with
        | .wrapper coro =>
          let a := runInner d fun W => Depr.fwdCall W d fnRes
          let a1 := match a.1, fnRes with
            | Json.arr #["ok"], .ok v => jv (.ok v)
            | x, _ => x
          #[jBool coro, a1, a.2]
        | _ => #[jBool (kind = "afunc"), jv fnRes, noWarn]
  return Json.mkObj [("ok", Json.arr (#[first, dep] ++ rest))]

/-! ## `_deprecated` -/

def runDepFn (j : Json) : Except String Json := do
  let name ← (← j.getObjVal? "name").getStr?
  let message : Depr.DMsg := match j.getObjVal? "message" with
    | .ok (.str "custom {name}:{remove}") => .custom fun n r => .ok ("custom " ++ n ++ ":" ++ r)
    | .ok (.str "{name!r}|{remove}") => .custom fun n r => .ok (reprS n ++ "|" ++ r)
    | .ok (.str _) => .custom fun _ _ => .error (.keyError "'nope'")
    | _ => .dflt
  let remove ← (← jArr (← j.getObjVal? "remove")).mapM fun v => match v with
    | .obj _ => pure ((10 : Int) ^ 5000)
    | v => v.getInt?
  let ver ← j.getObjVal? "ver"
  let v : Depr.Ver := ⟨← jIntAt ver 0, ← jIntAt ver 1, ← jStrAt ver 3⟩
  let recw : String → String → Int → Py Unit := fun m c s =>
    .error (.named "REC" (m ++ "\x01" ++ c ++ "\x01" ++ toString s))
  let r := match Depr.deprecated_ recw name message remove v with
    | .error (.named "REC" s) => match s.splitOn "\x01" with
      | [m, c, sl] => Json.arr #["ok", Json.arr #[Json.arr #[jStr m, jStr c, toJson sl.toInt!]]]
      | _ => Json.arr #["bad"]
    | .error e => jExc e
    | .ok () => Json.arr #["ok", Json.arr #[]]
  return Json.mkObj [("ok", r)]

/-! ## `_warn_unawaited_coroutine` -/

def runUnaw (j : Json) : Except String Json := do
  let qual ← (← j.getObjVal? "qualname").getStr?
  let origin ← match ← j.getObjVal? "origin" with
    | .null => pure none
    | v => some <$> (← jArr v).mapM fun t => do return (← jStrAt t 0, ← jIntAt t 1, ← jStrAt t 2)
  let lines ← j.getObjVal? "lines"
  let lcRaise := optStr j "lc" "ok" = "raise"
  let imp := optBool j "imp"
  let U : Unaw.UEnv := {
    imp := if imp then .error (.named "ModuleNotFoundError" "import of traceback halted; None in sys.modules") else .ok ()
    getline := fun fn ln =>
      if lcRaise ∧ ln = 3 then .error (.valueError "gl")
      else match lines.getObjVal? (fn ++ ":" ++ toString ln) with
        | .ok (.str s) => .ok s
        | _ => .ok ""
    warn := fun m c s src => .error (.named "REC" (m ++ "\x01" ++ c ++ "\x01" ++ toString s ++ "\x01" ++ toString src)) }
  let r := match Unaw.warnUnawaited U ⟨qual, origin⟩ with
    | .error (.named "REC" s) => match s.splitOn "\x01" with
      | [m, c, sl, src] => Json.arr #["ok", Json.arr #[Json.arr #[jStr m, jStr c, toJson sl.toInt!, jBool (src = "true")]]]
      | _ => Json.arr #["bad"]
    | .error e => jExc e
    | .ok () => Json.arr #["ok", Json.arr #[]]
  return Json.mkObj [("ok", r)]

/-- Every string as its code points (the harness's `warn_cpify`). -/
partial def cpify : Json → Json
  | .str s => Json.mkObj [("cp", Json.arr (s.toList.map (fun c => toJson c.toNat)).toArray)]
  | .arr a => .arr (a.map cpify)
  | .obj kv => Json.mkObj (kv.toList.map fun (k, v) => (k, cpify v))
  | v => v

def fmtHandler1 : Handler := fun fn j =>
  match fn with
  | "fmt" | "fimpl" | "wm" | "show" => some (runFmt fn j)
  | "mf" => some (runMf j)
  | "depinit" => some (runDepInit j)
  | "depcall" => some (runDepCall j)
  | "depfn" => some (runDepFn j)
  | "unaw" => some (runUnaw j)
  | _ => none

def fmtHandler : Handler := fun fn j => (fmtHandler1 fn j).map (·.map cpify)

end PyLean.CoreLibs.Warn
