import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Misc.Getopt.Model

/-! `misc.getopt` difftest cases; see `misc_gen_getopt` in `difftest/corelibs_diff.py`. A `str`
travels as its list of code points. -/

namespace PyLean.CoreLibs.Misc.Getopt

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc

def jS (s : Str) : Json := Json.arr (s.map (fun n => toJson n)).toArray
def jSs (l : List Str) : Json := jList jS l

def jOpt1 : Opt → Json
  | .pair n v => Json.arr #[jS n, jS v]
  | .nonopts a => Json.arr #[Json.null, jSs a]

def jOpts (l : List Opt) : Json := jList jOpt1 l

def jHas : HasArg → Json
  | .no => toJson false
  | .yes => toJson true
  | .opt => toJson "?"

/-- `["ok", v]`, `["gerr", msg, opt, args, str(e)]` or `["exc", class, message]`. -/
def jRes {α : Type} (enc : α → Json) : G α → Json
  | .ok v => Json.arr #["ok", enc v]
  | .error (.getopt e) => Json.arr #["gerr", jS e.msg, jS e.opt, jSs e.args, jS e.msg]
  | .error (.py e) => Json.arr #["exc", toJson e.className, toJson e.message]

def strJ (j : Json) : Except String Str := do (← j.getArr?).toList.mapM Json.getNat?
def strsJ (j : Json) : Except String (List Str) := do (← j.getArr?).toList.mapM strJ

def optJ (j : Json) : Except String Opt := do
  let n ← jGetI j 0
  let v ← jGetI j 1
  match n with
  | .null => return .nonopts (← strsJ v)
  | _ => return .pair (← strJ n) (← strJ v)

def optsJ (j : Json) : Except String (List Opt) := do (← j.getArr?).toList.mapM optJ

/-- The `GetoptError` that `misc_go_mkgerr` makes: `GetoptError(msg[, opt])` (`init`), then `msg`
and `opt` reversed and `args` reassigned (`set`), or `msg` and `opt` deleted so that the class's
`''` shows (`del`); or `GetoptError.__new__(GetoptError, *args)` without `__init__` (`new`). -/
def gerrJ (g : Json) : Except String GErr := do
  let kind ← getStr g "kind"
  let msg ← strJ (← field g "msg")
  let opt : Option Str := match g.getObjVal? "opt" with
    | .ok .null | .error _ => none
    | .ok v => (strJ v).toOption
  match kind, opt with
  | "init", none => return GErr.init msg
  | "init", some o => return GErr.init msg o
  | "set", some o =>
    return { msg := msg.reverse, opt := o.reverse, args := ← strsJ (← field g "args") }
  | "del", some o => return { msg := [], opt := [], args := [msg, o] }
  | "new", _ => return { msg := [], opt := [], args := ← strsJ (← field g "args") }
  | _, _ => throw s!"bad GetoptError spec {kind}"

/-- `{"s": str}` or `{"l": [str], "stop": null | "value" | "type" | "gerr"}`; for `"gerr"`, `"g"`
is the `GetoptError` that a generator after its items, a `__len__` or a `__class__` raises. -/
def longJ (j : Json) : Except String LongArg := do
  match j.getObjVal? "s" with
  | .ok s => return .str (← strJ s)
  | .error _ =>
    let items ← strsJ (← field j "l")
    match j.getObjVal? "stop" with
    | .ok (.str "value") => return .iter items (some (.py (.valueError "boom")))
    | .ok (.str "type") =>
      return .iter items (some (.py (.typeError "'int' object is not iterable")))
    | .ok (.str "gerr") => return .iter items (some (.getopt (← gerrJ (← field j "g"))))
    | _ => return .iter items none

def envJ (j : Json) : Except String (Option Str) :=
  match j.getObjVal? "env" with
  | .ok .null | .error _ => pure none
  | .ok v => some <$> strJ v

def runOp (j : Json) : Except String Json := do
  let op ← getStr j "op"
  match op with
  | "getopt" =>
    let r := getopt (← strsJ (← field j "args")) (← strJ (← field j "so")) (← longJ (← field j "lo"))
    return toJson (jRes (fun (o, a, s) => Json.arr #[jOpts o, jSs a, jBool s]) r)
  | "gnu" =>
    let r := gnuGetopt (← strsJ (← field j "args")) (← strJ (← field j "so"))
      (← longJ (← field j "lo")) (← envJ j)
    return toJson (jRes (fun (o, a) => Json.arr #[jOpts o, jSs a]) r)
  | "longs" =>
    let opts ← optsJ (← field j "opts")
    let r := doLongs opts (← strJ (← field j "opt")) (← strsJ (← field j "lo"))
      (← strsJ (← field j "args"))
    let st := match r with
      | .ok (o, _) => o
      | .error _ => opts
    return Json.arr #[jRes (fun (_, a) => Json.arr #[jBool true, jSs a]) r, jOpts st]
  | "shorts" =>
    let opts ← optsJ (← field j "opts")
    let (st, r) := doShorts opts (← strJ (← field j "opt")) (← strJ (← field j "so"))
      (← strsJ (← field j "args"))
    return Json.arr #[jRes (fun a => Json.arr #[jBool true, jSs a]) r, jOpts st]
  | "lha" =>
    let r := longHasArgs (← strJ (← field j "opt")) (← strsJ (← field j "lo"))
    return jRes (fun (h, n) => Json.arr #[jHas h, jS n]) r
  | "sha" =>
    let r := shortHasArg (← strJ (← field j "opt")) (← strJ (← field j "so"))
    return jRes jHas r
  | "err" =>
    let msg ← strJ (← field j "msg")
    let e := match j.getObjVal? "opt" with
      | .ok .null | .error _ => GErr.init msg
      | .ok v => match strJ v with
        | .ok o => GErr.init msg o
        | .error _ => GErr.init msg
    return Json.arr #[jS e.msg, jS e.opt, jSs e.args, jS e.msg]
  | _ => throw s!"unknown getopt op {op}"

/-- The case's outcome, `{"ok": ...}` as `misc_run_getopt` writes it. -/
def runCase (j : Json) : Except String Json := do
  return Json.mkObj [("ok", ← runOp j)]

end PyLean.CoreLibs.Misc.Getopt
