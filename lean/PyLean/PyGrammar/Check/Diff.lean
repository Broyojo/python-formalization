import PyLean.DiffCore
import PyLean.PyGrammar.Ast
import PyLean.PyGrammar.Check.Preprocess
import PyLean.PyGrammar.Check.Constant

/-! Difftest handler for `Python/ast.c` and `Python/ast_preprocess.c`: `fn` starts with `check.`. -/

namespace PyLean.PyGrammar.Check

open Lean PyLean PyLean.Diff

/-- A location-carrying error, in the difftest's `msg|l|o|el|eo|None` shape. -/
def encFuture (e : FutureError) : Json :=
  Json.mkObj [("exc", toJson "SyntaxError"),
    ("msg", toJson s!"{e.msg}|{e.loc.lineno}|{e.loc.colOffset + 1}|{e.loc.endLineno}|{e.loc.endColOffset + 1}|None")]

/-- An object of the `const` part: `{"b": base, "x": exact, "n": tp_name, "i": items}`. -/
partial def cobjOfJ (j : Json) : Except String CObj := do
  let b ← match ← getStr j "b" with
    | "none" => pure CBase.none | "ellipsis" => pure .ellipsis | "int" => pure .int
    | "float" => pure .float | "complex" => pure .complex | "bool" => pure .bool
    | "str" => pure .str | "bytes" => pure .bytes | "tuple" => pure .tuple
    | "frozenset" => pure .frozenset | "other" => pure .other
    | s => throw s!"bad base {s}"
  let items ← (← (← field j "i").getArr?).toList.mapM cobjOfJ
  return .obj ⟨← getStr j "n", b, ← getBool j "x"⟩ items

def handler : Handler := fun fn j =>
  if fn == "check.const" then
    some do
      let o ← cobjOfJ (← field j "obj")
      return encPy (fun _ => Json.null) (validateConst (fun _ => .ok ()) 0 o)
  else if fn == "check.validate" then
    some do
      let t ← Ast.ofJ (← field j "tree")
      return encPy (fun _ => Json.null) (validate t)
  else if fn == "check.preprocess" then
    some do
      let t ← Ast.ofJ (← field j "tree")
      let opt ← getInt j "optimize"
      let only ← getBool j "syntax_only"
      match astPreprocess t opt only with
      | .ok r => return Json.mkObj [("ok", r.toJ)]
      | .error e => return encFuture e
  else if fn == "check.cfwarn" then
    -- `compile(src)`: `compiler_setup` with warnings on; `wmode` is the warnings filter
    some do
      let t ← Ast.ofJ (← field j "tree")
      let opt ← getInt j "optimize"
      let mode ← getStr j "wmode"
      let hook : List Warn → Warn → WarnRes :=
        if mode == "error" then fun _ _ => .syntaxWarning else fun _ _ => .ok
      match compilerPreprocess t (if opt == -1 then 0 else opt) hook with
      | .error e => return encFuture e
      | .ok (r, ws) =>
        if mode == "error" then
          match r with
          | .error (.syntaxError (m, l, o, el, eo)) =>
            return Json.mkObj [("exc", toJson "SyntaxError"), ("msg", toJson s!"{m}|{l}|{o}|{el}|{eo}")]
          | .error .modelFuel => throw "model fuel"
          | .error (.other _) => throw "unexpected exception"
          | .ok _ => return Json.mkObj [("ok", toJson "ok")]
        else
          return Json.mkObj [("ok", Json.mkObj [("warns",
            Json.arr (ws.map fun w => Json.arr #[toJson w.1, toJson w.2.1]).toArray)])]
  else none

end PyLean.PyGrammar.Check
