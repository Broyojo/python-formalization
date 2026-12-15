import PyLean.DiffCore
import PyLean.TextLibs.ReCompileEmit

/-! `re.comp` difftest cases: `_compiler._compile(code, data, flags)` on a tree from
`difftest/textlibs_diff.py` (`comp_enc`). Each lookbehind body comes with its `getwidth()`,
which is the callback `W`. -/

namespace PyLean.TextLibs.Re

open Lean PyLean PyLean.Diff

def catOfName : String → Except String Cat
  | "CATEGORY_DIGIT" => pure .digit | "CATEGORY_NOT_DIGIT" => pure .notDigit
  | "CATEGORY_SPACE" => pure .space | "CATEGORY_NOT_SPACE" => pure .notSpace
  | "CATEGORY_WORD" => pure .word | "CATEGORY_NOT_WORD" => pure .notWord
  | s => throw s!"category {s}"

def decSetItem (j : Json) : Except String SetItem := do
  let a := (← j.getArr?).toList
  match a with
  | [k, c] =>
    match ← k.getStr? with
    | "l" => return .literal (← c.getNat?)
    | "c" => return .category (← catOfName (← c.getStr?))
    | s => throw s!"item {s}"
  | [_, lo, hi] => return .range (← lo.getNat?) (← hi.getNat?)
  | _ => return .negate

def repKindOf : String → Except String RepeatKind
  | "MAX_REPEAT" => pure .max | "MIN_REPEAT" => pure .min | "POSSESSIVE_REPEAT" => pure .possessive
  | s => throw s!"repeat {s}"

mutual
  partial def decCNode (j : Json) : Except String CNode := do
    let a := (← j.getArr?)
    let k ← (a.getD 0 Json.null).getStr?
    let at_ (i : Nat) : Json := a.getD i Json.null
    match k with
    | "lit" => return .lit (← (at_ 1).getBool?) (← (at_ 2).getNat?)
    | "in" => return .in_ (← (← (at_ 1).getArr?).toList.mapM decSetItem)
    | "any" => return .any
    | "rep" =>
      let kd ← repKindOf (← (at_ 1).getStr?)
      let lo ← (at_ 2).getNat?
      let hi ← (at_ 3).getNat?
      return .repeat_ kd lo hi (← decCList (at_ 4))
    | "sub" =>
      let g ← match at_ 1 with
        | .null => pure none
        | v => some <$> v.getNat?
      return .subpattern g (← (at_ 2).getNat?) (← (at_ 3).getNat?) (← decCList (at_ 4))
    | "atom" => return .atomic (← decCList (at_ 1))
    | "succ" => return .success
    | "fail" => return .failure
    | "as" => return .assertion (← (at_ 1).getBool?) (← (at_ 2).getInt?) (← decCList (at_ 3))
    | "at" => return .at_ (← (at_ 1).getNat?)
    | "br" => return .branch (← (← (at_ 1).getArr?).toList.mapM decCList)
    | "cat" => return .category (← (at_ 1).getNat?)
    | "gref" => return .groupref (← (at_ 1).getNat?)
    | "gex" =>
      let no ← match at_ 3 with
        | .null => pure none
        | v => some <$> decCList v
      return .grouprefExists (← (at_ 1).getNat?) (← decCList (at_ 2)) no
    | "other" => return .other (← (at_ 1).getStr?)
    | s => throw s!"node {s}"

  partial def decCList (j : Json) : Except String (List CNode) := do
    (← j.getArr?).toList.mapM decCNode
end

def decWidth (j : Json) : Except String (Py (Nat × Nat)) := do
  match j.getObjVal? "ok" with
  | .ok v =>
    let a := (← v.getArr?)
    return .ok ((← (a.getD 0 Json.null).getNat?), (← (a.getD 1 Json.null).getNat?))
  | .error _ => return .error (.named (← getStr j "exc") (← getStr j "msg"))

def runComp (j : Json) : Except String Json := do
  let tree ← decCList (← field j "tree")
  let flags ← getNat j "flags"
  let prefix_ ← (← (← field j "prefix").getArr?).toList.mapM Json.getNat?
  let table ← (← (← field j "widths").getArr?).toList.mapM fun w => do
    let a ← w.getArr?
    return ((← decCList (a.getD 0 Json.null)), (← decWidth (a.getD 1 Json.null)))
  let W : List CNode → Py (Nat × Nat) := fun q =>
    match table.find? (·.1 == q) with
    | some (_, r) => r
    | none => .error (.named "Harness" "no width")
  let out : Json := match cmpSeq W flags tree prefix_ with
    | .ok code => Json.mkObj [("code", toJson code), ("exc", Json.null)]
    | .error (e, code) =>
      Json.mkObj [("code", toJson code), ("exc", Json.arr #[toJson e.className, toJson e.message])]
  return Json.mkObj [("ok", out)]

end PyLean.TextLibs.Re
