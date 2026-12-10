import PyLean.DiffCore
import PyLean.ImportSys.ZipDiff
import PyLean.ImportSys.ZipReprObj

/-!
Differential-testing handler for `zipimporter.__repr__` over arbitrary attribute values
(`ImportSys/ZipReprObj.lean`) and for the `importlib.resources` models
(`ImportSys/Resources*.lean`); cases from `difftest/importsys_res.py`. Every case records the
Python-level callbacks it runs, in order (`log`), and the outcome is that log with the value or
exception.
-/

namespace PyLean.ImportSys.Rsrc

open Lean PyLean.ImportSys PyLean.ImportSys.Zip PyLean.ImportSys.CachePath

/-- The outcome: `{"ok": {"log": [...], "val": v}}` or `{"ok": {"log": [...], "exc": c, "msg": m}}`. -/
def encOut (log : List String) (r : Except Exc Json) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("val", v)])]
  | .error e => Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("exc", toJson e.cls),
      ("msg", toJson e.msg)])]

/-! ### `zrepr`: `vals` = [archive, path_sep, prefix]

A value is `{"absent": true}` (attribute deleted / global deleted), `{"s": t}` (an exact `str`),
`{"int": n}`, `{"path": t}` (`pathlib.PurePosixPath(t)`, formatted by `object.__format__` as
`str()`), `{"obj": tag, "res": r}` (an instance of `F`) or `{"sub": text, "tag": tag, "res": r}`
(an instance of the `str` subclass `SS`); `F`/`SS.__format__` logs `fmt:<tag>:<spec>` and then
does `r`: `{"str": t}` returns `t`, `{"bad": true}` returns `5`, `{"raise": m}` raises
`ValueError(m)`. -/

def reprEnv (vals : Array Json) : ReprEnv (List String) Json where
  archive _ s := match (vals.getD 0 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error (.attrError "'zipimporter' object has no attribute 'archive'"))
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  pathSep s := match (vals.getD 1 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error { cls := "NameError", msg := "name 'path_sep' is not defined" })
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  prefixAttr _ s := match (vals.getD 2 .null) with
    | v => if (v.getObjVal? "absent").isOk then
        (s, .error (.attrError "'zipimporter' object has no attribute 'prefix'"))
      else match v.getObjValAs? String "s" with
        | .ok t => (s, .ok (.exact (u t)))
        | .error _ => (s, .ok (.obj v))
  fmtCall o spec s :=
    match o.getObjValAs? Int "int", o.getObjValAs? String "path" with
    | .ok n, _ => (s, .ok (.isStr (u (toString n))))
    | _, .ok t => (s, .ok (.isStr (u t)))
    | _, _ =>
      let tag := (o.getObjValAs? String "tag").toOption.getD
        ((o.getObjValAs? String "obj").toOption.getD "?")
      let s := s ++ [s!"fmt:{tag}:{String.ofList (spec.map Char.ofNat)}"]
      let r := (o.getObjVal? "res").toOption.getD .null
      match r.getObjValAs? String "str", r.getObjValAs? String "raise" with
      | .ok t, _ => (s, .ok (.isStr (u t)))
      | _, .ok m => (s, .error (.valueError m))
      | _, _ => (s, .ok (.notStr (Json.num 5)))
  qual o := if (o.getObjVal? "sub").isOk then "importsys_res.SS"
    else if (o.getObjVal? "obj").isOk then "importsys_res.F" else "int"

def runZRepr (j : Json) : Except String Json := do
  let vals ← (← j.getObjVal? "vals").getArr?
  let r := zreprObj (reprEnv vals) .null []
  pure (encOut r.1 (r.2.map encU))

def resFns : List String := ["zrepr"]

def runRes (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "zrepr" => runZRepr j
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.Rsrc
