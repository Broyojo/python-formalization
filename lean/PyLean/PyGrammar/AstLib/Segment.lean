import PyLean.PyGrammar.AstLib.Doc
import PyLean.PyGrammar.Unparse.AstPy
import PyLean.UnicodeObj.CodecUtf8
import PyLean.UnicodeObj.CodecProps

/-!
# `_splitlines_no_ff` and `get_source_segment` (`Lib/ast.py:355-419`)

`source` is a `str` (a list of code points); `lineno`, `end_lineno`, `col_offset` and
`end_col_offset` are what the node holds. Line numbers are taken by `- 1`, offsets are slice bounds
of the UTF-8 encoding of a line. Scope: a location value is an `int`, a `bool` or `None`; a `float`
or an object with `__sub__` or `__index__` is not modelled (the model raises the `TypeError` an
object without them raises).
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-! ## `_splitlines_no_ff`, `Lib/ast.py:355-371` -/

/-- `_line_pattern.finditer(source)` (`(.*?(?:\r\n|\n|\r|$))`): the matches, each by
`Unparse.lineMatch`, then the empty match at the end. `f` bounds the number of matches. -/
def lineMatches (s : List Nat) : List (List Nat) := Unparse.splitNoFF (s.length + 1) s

/-- `_splitlines_no_ff(source, maxlines)`: `enumerate(..., 1)` with `break` once
`lineno > maxlines`. -/
def splitlinesNoFF (s : List Nat) (maxlines : Option Int) : List (List Nat) :=
  match maxlines with
  | none => lineMatches s
  | some m => (lineMatches s).take m.toNat

/-! ## `get_source_segment`, `Lib/ast.py:385-419` -/

/-- `x - 1` for a location value. -/
def locSub1 (h : Heap) (r : Ref) : Except Exn Int :=
  match h.get r with
  | .int n => .ok (n - 1)
  | .bool b => .ok ((if b then 1 else 0) - 1)
  | _ => .error (typeErr ("unsupported operand type(s) for -: '" ++ h.tpName r ++ "' and 'int'"))

/-- A slice bound: `None` is the default. -/
def sliceIdx (h : Heap) (r : Ref) : Except Exn (Option Int) :=
  match h.get r with
  | .none => .ok none
  | .int n => .ok (some n)
  | .bool b => .ok (some (if b then 1 else 0))
  | _ => .error (typeErr "slice indices must be integers or None or have an __index__ method")

/-- `PySlice_AdjustIndices` for one bound with step 1. -/
def adjust (len : Nat) (dflt : Nat) : Option Int → Nat
  | none => dflt
  | some i => if i < 0 then (i + len).toNat else min i.toNat len

/-- `xs[a:b]`. -/
def sliceL {α : Type} (xs : List α) (a b : Option Int) : List α :=
  let s := adjust xs.length 0 a
  let e := adjust xs.length xs.length b
  (xs.drop s).take (e - s)

/-- `lines[i]`. -/
def idxL (xs : List (List Nat)) (i : Int) : Except Exn (List Nat) :=
  let j := if i < 0 then i + xs.length else i
  if j < 0 then .error (excOf "IndexError" "list index out of range")
  else match xs[j.toNat]? with
    | some x => .ok x
    | none => .error (excOf "IndexError" "list index out of range")

def ofUExc (e : PyExc) : Exn := excOf e.className e.message

/-- `s.encode()`. -/
def encodeU8 (s : List Nat) : Except Exn (List Nat) :=
  match UnicodeObj.utf8Encode s .strict with
  | .ok b => .ok b
  | .error e => .error (ofUExc e)

/-- `b.decode()`. -/
def decodeU8 (b : List Nat) : Except Exn (List Nat) :=
  match UnicodeObj.utf8Decode b .strict with
  | .ok s => .ok s
  | .error e => .error (ofUExc e)

/-- `try: x = node.<name> except AttributeError: return None`: `none` is the early return. -/
def tryAttr (h : Heap) (n : Ref) (name : String) : Except Exn (Option Ref) := h.getattrD n name

/-- The `try` block, `Lib/ast.py:394-402`: `none` for `return None`, else
`(lineno, end_lineno, col_offset, end_col_offset)`. -/
def segLocs (h : Heap) (n : Ref) : Except Exn (Option (Int × Int × Ref × Ref)) := do
  let some el ← tryAttr h n "end_lineno" | return none
  if h.isNone el then return none
  let some ec ← tryAttr h n "end_col_offset" | return none
  if h.isNone ec then return none
  let some l ← tryAttr h n "lineno" | return none
  let lineno ← locSub1 h l
  let some el ← tryAttr h n "end_lineno" | return none
  let endLineno ← locSub1 h el
  let some co ← tryAttr h n "col_offset" | return none
  let some ec ← tryAttr h n "end_col_offset" | return none
  return some (lineno, endLineno, co, ec)

/-- `get_source_segment(source, node, padded=padded)`: `none` is `None`. -/
def getSourceSegment (h : Heap) (source : List Nat) (n padded : Ref) :
    Except Exn (Option (List Nat)) := do
  let some (lineno, endLineno, co, ec) ← segLocs h n | return none
  let lines := splitlinesNoFF source (some (endLineno + 1))
  if endLineno == lineno then
    let b ← encodeU8 (← idxL lines lineno)
    let s ← decodeU8 (sliceL b (← sliceIdx h co) (← sliceIdx h ec))
    return some s
  let padding ← if ← truth h padded then do
      let b ← encodeU8 (← idxL lines lineno)
      let s ← decodeU8 (sliceL b none (← sliceIdx h co))
      pure (Unparse.padWhitespace s)
    else pure []
  let b ← encodeU8 (← idxL lines lineno)
  let first := padding ++ (← decodeU8 (sliceL b (← sliceIdx h co) none))
  let b ← encodeU8 (← idxL lines endLineno)
  let last ← decodeU8 (sliceL b none (← sliceIdx h ec))
  let mid := sliceL lines (some (lineno + 1)) (some endLineno)
  return some ((first :: mid ++ [last]).flatten)

end PyLean.PyGrammar.AstLib
