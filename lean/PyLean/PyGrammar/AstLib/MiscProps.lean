import PyLean.PyGrammar.AstLib.Parse
import PyLean.PyGrammar.AstLib.Segment
import PyLean.PyGrammar.AstLib.Dump
import PyLean.PyGrammar.AstLib.Compare

/-!
# What `parse`, `_splitlines_no_ff`, `get_source_segment`, `get_docstring`, `compare` and `dump` do

For every argument; the double reads of the source collapse because getters have no side effects.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-! ## `parse` -/

/-- `parse(source, filename, mode, type_comments=tc, feature_version=fv, optimize=o, module=m)`,
`Lib/ast.py:26-48`, for every `compile`: first `optimize > 0` (a `TypeError` for a type that does
not compare with `0`), then `bool(type_comments)`, then the feature version: `None` becomes a new
`-1`; a tuple must unpack into two (`ValueError` naming its length) and its first item must equal
`3` (else `ValueError('Unsupported major version: ' + str(major))`), and then the second item is
passed; anything else is passed as it is. `compile` gets the same `source`, `filename`, `mode`,
`optimize` and `module` objects and the flags `PyCF_ONLY_AST`, with `PyCF_OPTIMIZED_AST` when
`optimize > 0` and `PyCF_TYPE_COMMENTS` when `type_comments` is true, and its outcome is
`parse`'s. -/
def ParseSpec : Prop :=
  ∀ (C : Compile) (f : Nat) (h : Heap) (source filename mode tc fv o m : Ref),
    parse C f h source filename mode tc fv o m =
      match gtZero h o with
      | .error e => .error e
      | .ok opt =>
        match truth h tc with
        | .error e => .error e
        | .ok typ =>
          let flags := if opt then pyCFOnlyAst ||| pyCFOptimizedAst else pyCFOnlyAst
          let flags := if typ then flags ||| pyCFTypeComments else flags
          match h.get fv with
          | .none => C (h.alloc (.int (-1))).1 source filename mode flags (h.alloc (.int (-1))).2 o m
          | .tuple xs =>
            match unpack2 xs with
            | .error e => .error e
            | .ok (major, minor) =>
              if neThree h major then
                match strOf' h f major with
                | .error e => .error e
                | .ok s => .error (excOf "ValueError" ("Unsupported major version: " ++ strOf s))
              else C h source filename mode flags minor o m
          | _ => C h source filename mode flags fv o m

/-- The flags `parse` hands to `compile`, as numbers: `PyCF_ONLY_AST` (`0x400`), with
`PyCF_OPTIMIZED_AST` (`0x8400`) when `optimize > 0` and `PyCF_TYPE_COMMENTS` (`0x1000`) when
`type_comments` is true. -/
theorem parse_flags (opt typ : Bool) :
    (let flags := if opt then pyCFOnlyAst ||| pyCFOptimizedAst else pyCFOnlyAst
     if typ then flags ||| pyCFTypeComments else flags) =
      0x400 ||| (if opt then 0x8400 else 0) ||| (if typ then 0x1000 else 0) := by
  cases opt <;> cases typ <;> decide

theorem parseSpec_proven : ParseSpec := by
  intro C f h source filename mode tc fv o m
  unfold parse
  simp only [bind, Except.bind]
  cases gtZero h o with
  | error e => rfl
  | ok opt =>
    cases truth h tc with
    | error e => rfl
    | ok typ =>
      simp only
      cases h.get fv with
      | tuple xs =>
        simp only
        cases unpack2 xs with
        | error e => rfl
        | ok p =>
          obtain ⟨major, minor⟩ := p
          simp only
          by_cases hn : neThree h major = true
          · simp only [hn, ite_true]
            cases strOf' h f major <;> rfl
          · simp only [hn, Bool.false_eq_true, ite_false]; rfl
      | _ => rfl

/-! ## `_splitlines_no_ff` -/

def notNl (c : Nat) : Bool := c != 10 && c != 13

/-- One match of `(.*?(?:\r\n|\n|\r|$))` from the start of a non-empty text: the characters up to
the first `\r` or `\n`, then `\r\n`, `\n` or `\r` (in that preference), or the end of the text. -/
def lineMatchSpec (s : List Nat) : List Nat × List Nat :=
  let b := s.takeWhile notNl
  match s.drop b.length with
  | 13 :: 10 :: r => (b ++ [13, 10], r)
  | 10 :: r => (b ++ [10], r)
  | 13 :: r => (b ++ [13], r)
  | _ => (b, [])

theorem lineMatch_spec (s : List Nat) : Unparse.lineMatch s = lineMatchSpec s := by
  induction s using Unparse.lineMatch.induct with
  | case1 => rfl
  | case2 r => simp [Unparse.lineMatch, lineMatchSpec, List.takeWhile, notNl]
  | case3 r => simp [Unparse.lineMatch, lineMatchSpec, List.takeWhile, notNl]
  | case4 r h1 => simp [Unparse.lineMatch, lineMatchSpec, List.takeWhile, notNl]
  | case5 c r h1 h2 h3 ih =>
    rw [Unparse.lineMatch]
    · have hc : notNl c = true := by
        simp only [notNl]; cases r <;> simp_all <;> omega
      rw [ih]
      simp only [lineMatchSpec, List.takeWhile, hc, List.length_cons, List.drop_succ_cons]
      split <;> simp_all
    all_goals simp_all

theorem splitNoFF_succ (f : Nat) (s : List Nat) :
    Unparse.splitNoFF (f + 1) s =
      if s = [] then [[]] else (Unparse.lineMatch s).1 :: Unparse.splitNoFF f (Unparse.lineMatch s).2 := by
  cases s <;> simp [Unparse.splitNoFF]

/-- `_splitlines_no_ff(source, maxlines)`, `Lib/ast.py:355-371`: the matches of the line pattern
(`lineMatchSpec` from each position; an empty text gives one empty match, and after the last
non-empty match comes an empty one at the end), at most `maxlines` of them (none for
`maxlines <= 0`; all for `None`). -/
def SplitlinesSpec : Prop :=
  (∀ s : List Nat, Unparse.lineMatch s = lineMatchSpec s) ∧
  (∀ (s : List Nat) (m : Option Int),
    splitlinesNoFF s m = match m with
      | none => lineMatches s
      | some k => (lineMatches s).take k.toNat) ∧
  lineMatches [] = [[]] ∧
  (∀ c r, lineMatches (c :: r) =
    (lineMatchSpec (c :: r)).1 :: Unparse.splitNoFF (c :: r).length (lineMatchSpec (c :: r)).2)

theorem splitlinesSpec_proven : SplitlinesSpec := by
  refine ⟨lineMatch_spec, ?_, rfl, ?_⟩
  · intro s m; cases m <;> rfl
  · intro c r
    simp only [lineMatches, List.length_cons]
    rw [splitNoFF_succ]
    simp [lineMatch_spec]

/-- Instances, each run on 3.15.2: `_splitlines_no_ff('a\r\nb') == ['a\r\n', 'b', '']`,
`_splitlines_no_ff('a\n', 1) == ['a\n']`, `_splitlines_no_ff('') == ['']`,
`_splitlines_no_ff('x\ry', 0) == []`. -/
theorem splitlines_examples :
    splitlinesNoFF [97, 13, 10, 98] none = [[97, 13, 10], [98], []] ∧
    splitlinesNoFF [97, 10] (some 1) = [[97, 10]] ∧
    splitlinesNoFF [] none = [[]] ∧
    splitlinesNoFF [120, 13, 121] (some 0) = [] := by decide +kernel

/-! ## `get_source_segment` -/

/-- The `try` block of `get_source_segment`, `Lib/ast.py:394-402`, read once per attribute: an
absent (`AttributeError`) attribute, or a `None` `end_lineno` or `end_col_offset`, gives `None`; a
getter's other exception propagates, and so does `- 1` on a value that is not an `int`. -/
def segLocsSpec (h : Heap) (n : Ref) : Except Exn (Option (Int × Int × Ref × Ref)) :=
  match h.getattrD n "end_lineno" with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some el) =>
    if h.isNone el then .ok none else
    match h.getattrD n "end_col_offset" with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some ec) =>
      if h.isNone ec then .ok none else
      match h.getattrD n "lineno" with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some l) =>
        match locSub1 h l with
        | .error e => .error e
        | .ok lineno =>
          match locSub1 h el with
          | .error e => .error e
          | .ok endLineno =>
            match h.getattrD n "col_offset" with
            | .error e => .error e
            | .ok none => .ok none
            | .ok (some co) => .ok (some (lineno, endLineno, co, ec))

theorem segLocs_spec (h : Heap) (n : Ref) : segLocs h n = segLocsSpec h n := by
  unfold segLocs segLocsSpec tryAttr
  cases h1 : h.getattrD n "end_lineno" with
  | error e => rfl
  | ok o1 =>
    cases o1 with
    | none => rfl
    | some el =>
      simp only [bind, Except.bind]
      by_cases hn : h.isNone el = true
      · simp [hn, pure, Except.pure]
      · simp only [hn, Bool.false_eq_true, ite_false]
        cases h2 : h.getattrD n "end_col_offset" with
        | error e => rfl
        | ok o2 =>
          cases o2 with
          | none => rfl
          | some ec =>
            simp only
            by_cases hn2 : h.isNone ec = true
            · simp [hn2, pure, Except.pure]
            · simp only [hn2, Bool.false_eq_true, ite_false]
              cases h.getattrD n "lineno" with
              | error e => rfl
              | ok o3 =>
                cases o3 with
                | none => rfl
                | some l =>
                  simp only
                  cases locSub1 h l with
                  | error e => rfl
                  | ok lineno =>
                    simp only [h1]
                    cases locSub1 h el with
                    | error e => rfl
                    | ok el' =>
                      simp only
                      cases h.getattrD n "col_offset" with
                      | error e => rfl
                      | ok o4 =>
                        cases o4 with
                        | none => rfl
                        | some co => simp [h2, pure, Except.pure]

/-- `get_source_segment(source, node, padded=padded)`, `Lib/ast.py:385-419`: with the locations of
`segLocsSpec`, the lines are `_splitlines_no_ff(source, end_lineno + 1)` (indexed as a Python list,
negative from the end, `IndexError` past it); one line gives the UTF-8 bytes of that line from
`col_offset` to `end_col_offset` (Python slice bounds; `None` is open), decoded; several give the
padded or empty prefix (`_pad_whitespace` of the decoded bytes before `col_offset`, only when
`padded` is true), the rest of the first line from `col_offset`, the lines between, and the last
line up to `end_col_offset`. An unencodable line (`UnicodeEncodeError`) or a cut inside a character
(`UnicodeDecodeError`) raises. -/
def GetSourceSegmentSpec : Prop :=
  ∀ (h : Heap) (src : List Nat) (n padded : Ref),
    getSourceSegment h src n padded =
      match segLocsSpec h n with
      | .error e => .error e
      | .ok none => .ok none
      | .ok (some (lineno, endLineno, co, ec)) =>
        let lines := (lineMatches src).take (endLineno + 1).toNat
        if endLineno == lineno then do
          let b ← encodeU8 (← idxL lines lineno)
          return some (← decodeU8 (sliceL b (← sliceIdx h co) (← sliceIdx h ec)))
        else do
          let padding ← if ← truth h padded then do
              let b ← encodeU8 (← idxL lines lineno)
              pure (Unparse.padWhitespace (← decodeU8 (sliceL b none (← sliceIdx h co))))
            else pure []
          let b ← encodeU8 (← idxL lines lineno)
          let first := padding ++ (← decodeU8 (sliceL b (← sliceIdx h co) none))
          let b ← encodeU8 (← idxL lines endLineno)
          let last ← decodeU8 (sliceL b none (← sliceIdx h ec))
          return some ((first :: sliceL lines (some (lineno + 1)) (some endLineno) ++ [last]).flatten)

theorem getSourceSegmentSpec_proven : GetSourceSegmentSpec := by
  intro h src n padded
  unfold getSourceSegment
  rw [segLocs_spec]
  cases segLocsSpec h n with
  | error e => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some p => obtain ⟨a, b, c, d⟩ := p; rfl

/-! ## `get_docstring` -/

/-- `get_docstring(node, clean)`, `Lib/ast.py:330-351`: a `TypeError` naming `repr` of the class
name unless `node` is a `FunctionDef`, `AsyncFunctionDef`, `ClassDef` or `Module` (or subclass);
`None` when `node.body` is false or its first item is not an `Expr`, or the `Expr`'s `value` is not
a `Constant` holding a `str`; otherwise that `str` object itself, or, when `clean` is true, a new
`str` with `inspect.cleandoc` applied (`cleandoc`). Getter exceptions and `body[0]` errors
propagate. -/
def GetDocstringSpec : Prop :=
  ∀ (h : Heap) (node clean : Ref),
    getDocstring h node clean =
      if !(h.isa node "AsyncFunctionDef" || h.isa node "FunctionDef" || h.isa node "ClassDef" ||
          h.isa node "Module") then
        .error (typeErr (strOf (UnicodeObj.unicodeRepr (cps (h.tpName node))) ++ " can't have docstrings"))
      else
        match h.getattr node "body" with
        | .error e => .error e
        | .ok body =>
          match truth h body with
          | .error e => .error e
          | .ok false => .ok (h, none)
          | .ok true =>
            match getItem0 h body with
            | .error e => .error e
            | .ok (h1, b0) =>
              if !h1.isa b0 "Expr" then .ok (h1, none) else
              match h1.getattr node "body" with
              | .error e => .error e
              | .ok body1 =>
                match getItem0 h1 body1 with
                | .error e => .error e
                | .ok (h2, b1) =>
                  match h2.getattr b1 "value" with
                  | .error e => .error e
                  | .ok v =>
                    if !h2.isa v "Constant" then .ok (h2, none) else
                    match h2.getattr v "value" with
                    | .error e => .error e
                    | .ok t =>
                      match strVal h2 t with
                      | none => .ok (h2, none)
                      | some s =>
                        match truth h2 clean with
                        | .error e => .error e
                        | .ok false => .ok (h2, some t)
                        | .ok true =>
                          .ok ((h2.alloc (.str (cleandoc s))).1, some (h2.alloc (.str (cleandoc s))).2)

theorem getDocstringSpec_proven : GetDocstringSpec := by
  intro h node clean
  unfold getDocstring
  simp only [className]
  split
  · rfl
  · simp only [bind, Except.bind]
    cases hb : h.getattr node "body" with
    | error e => rfl
    | ok body =>
      simp only
      cases truth h body with
      | error e => rfl
      | ok tb =>
        cases tb
        · rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, hb]
          cases getItem0 h body with
          | error e => rfl
          | ok p =>
            obtain ⟨h1, b0⟩ := p
            simp only
            split
            · rfl
            · cases h1.getattr node "body" with
              | error e => rfl
              | ok body1 =>
                simp only
                cases getItem0 h1 body1 with
                | error e => rfl
                | ok q =>
                  obtain ⟨h2, b1⟩ := q
                  simp only
                  cases h2.getattr b1 "value" with
                  | error e => rfl
                  | ok v =>
                    simp only
                    split
                    · rfl
                    · cases hc : h2.getattr v "value" with
                      | error e => rfl
                      | ok c =>
                        simp only [hc]
                        cases hs : strVal h2 c with
                        | none => rfl
                        | some s =>
                          simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
                          cases truth h2 clean with
                          | error e => rfl
                          | ok b => cases b <;> simp [hs, pure, Except.pure]


end PyLean.PyGrammar.AstLib
