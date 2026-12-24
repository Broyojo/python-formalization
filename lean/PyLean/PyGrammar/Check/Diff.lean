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
    -- `compile(src)`: `compiler_setup` with warnings on. The warnings filter: `wmode` for every
    -- warning, `error` for those at a line of `elines`. `rec`: the C stack is taken to run out
    -- when a walk function is entered inside more than `rec` nodes (the Python side runs on a
    -- small thread stack and keeps its trees far from that depth either way).
    some do
      let t ← Ast.ofJ (← field j "tree")
      let opt ← getInt j "optimize"
      let mode ← getStr j "wmode"
      let elines ← (← (← field j "elines").getArr?).toList.mapM (·.getInt?)
      let recLim ← getOptInt j "rec"
      let hook : List Warn → Warn → WarnRes := fun _ w =>
        if mode == "error" || elines.contains w.2.1 then .syntaxWarning else .ok
      let rec_ : List Ctor → Option PyExc := fun p =>
        match recLim with
        | some n => if (p.length : Int) > n then
            some (.named "RecursionError" "~Stack overflow during compilation") else none
        | none => none
      match compilerPreprocess t (if opt == -1 then 0 else opt) hook rec_ with
      | .error e => return encFuture e
      | .ok (r, ws) =>
        let res ← match r with
          | .ok _ => pure "ok"
          | .error (.syntaxError (m, l, o, el, eo)) => pure s!"SE|{m}|{l}|{o}|{el}|{eo}"
          | .error (.other (.named "RecursionError" _)) => pure "RE"
          | .error .modelFuel => throw "model fuel"
          | .error .noException => throw "no exception"
          | .error (.other _) => throw "unexpected exception"
        -- the warning raised as an error is handed over but not recorded by `catch_warnings`
        let shown := match r with
          | .error (.syntaxError _) => ws.dropLast
          | _ => ws
        return Json.mkObj [("ok", Json.mkObj [("warns",
            Json.arr (shown.map fun w => Json.arr #[toJson w.1, toJson w.2.1]).toArray),
          ("res", toJson res)])]
  else none

end PyLean.PyGrammar.Check
