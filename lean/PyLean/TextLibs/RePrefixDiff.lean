import PyLean.DiffCore
import PyLean.TextLibs.RePrefixLaw
import PyLean.TextLibs.ReCompileEmitDiff

/-! `re.pfx` difftest cases: a tree in the `re.parse` encoding (`re_nodes` in
`difftest/textlibs_diff.py`), decoded to `Node`, for `_get_charset_prefix` and
`_get_literal_prefix`. -/

namespace PyLean.TextLibs.Re

open Lean PyLean PyLean.Diff

def atOfName : String → Except String AtCode
  | "AT_BEGINNING" => pure .beginning | "AT_BEGINNING_STRING" => pure .beginningString
  | "AT_BOUNDARY" => pure .boundary | "AT_NON_BOUNDARY" => pure .nonBoundary
  | "AT_END" => pure .end_ | "AT_END_STRING" => pure .endString
  | s => throw s!"at {s}"

mutual
  partial def decNode (j : Json) : Except String Node := do
    let a := (← j.getArr?)
    let k ← (a.getD 0 Json.null).getStr?
    let at_ (i : Nat) : Json := a.getD i Json.null
    match k with
    | "lit" => return .literal (← (at_ 1).getNat?)
    | "nlit" => return .notLiteral (← (at_ 1).getNat?)
    | "any" => return .any
    | "in" => return .in_ (← (← (at_ 1).getArr?).toList.mapM decSetItem)
    | "at" => return .at_ (← atOfName (← (at_ 1).getStr?))
    | "gref" => return .groupref (← (at_ 1).getNat?)
    | "gex" =>
      let no ← match at_ 3 with
        | .null => pure none
        | v => some <$> decNodes v
      return .grouprefExists (← (at_ 1).getNat?) (← decNodes (at_ 2)) no
    | "br" => return .branch (← (← (at_ 1).getArr?).toList.mapM decNodes)
    | "sub" =>
      let g ← match at_ 1 with
        | .null => pure none
        | v => some <$> v.getNat?
      return .subpattern g (← (at_ 2).getNat?) (← (at_ 3).getNat?) (← decNodes (at_ 4))
    | "rep" =>
      return .repeat_ (← repKindOf (← (at_ 1).getStr?)) (← (at_ 2).getNat?) (← (at_ 3).getNat?)
        (← decNodes (at_ 4))
    | "atom" => return .atomic (← decNodes (at_ 1))
    | "as" => return .assert_ (← (at_ 1).getInt?) (← decNodes (at_ 2))
    | "nas" => return .assertNot (← (at_ 1).getInt?) (← decNodes (at_ 2))
    | "fail" => return .failure
    | s => throw s!"node {s}"

  partial def decNodes (j : Json) : Except String (List Node) := do
    (← j.getArr?).toList.mapM decNode
end

end PyLean.TextLibs.Re
