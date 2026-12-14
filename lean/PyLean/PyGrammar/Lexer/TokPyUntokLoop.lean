import PyLean.PyGrammar.Lexer.TokPyCompat

/-!
`Untokenizer.untokenize`, `Lib/tokenize.py:226-271`, and module `untokenize`,
`Lib/tokenize.py:327-345` (with `Untokenizer.__init__`, `:168-174`), over every iterable.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `Lib/tokenize.py:263-270` for the token `t`, from the object `s1`: `add_whitespace(start)`
raises (`AddWhitespaceSpec`) and the loop ends with the object `s1`, or the loop goes on from
the object `add_whitespace` left, with `token` appended, `(prev_row, prev_col)` set to `end`
(the next row's column 0 after a `NEWLINE` (4) or `NL` (66)), `prev_type` and `prev_line`. -/
def Emits (fin : Option Exn) (t : UTok) (ts : List UTok) (ind : List (List Nat)) (n : Nat)
    (lhs : URun) (s1 : UState) (sl : Bool) (token : List Nat) (stop : Int × Int) : Prop :=
  (∀ e, addWs s1 t.start = .error e → lhs = (.error e, s1, n + 1)) ∧
  (∀ s2, addWs s1 t.start = .ok s2 → lhs = untokLoop fin ts
    { s2 with tokens := s2.tokens ++ [token],
              prevRow := if t.type = 4 ∨ t.type = 66 then stop.1 + 1 else stop.1,
              prevCol := if t.type = 4 ∨ t.type = 66 then 0 else stop.2,
              prevType := some t.type, prevLine := t.line } ind sl (n + 1))

/-- The `for t in it` loop of `Untokenizer.untokenize`, `Lib/tokenize.py:230-270`, for every
iterator, object state, indent stack, `startline` and call count `n`. The iterator's end is the
`next()` call that raises: `StopIteration` ends the loop normally, anything else propagates.
Each item costs one call and then: two items hand the item and the rest of the iterator to
`compat` (`CompatSpec`; `iter()` of the iterator is the iterator itself); any length but 2 and 5 fails to unpack; `ENCODING` (68) sets `encoding`;
`ENDMARKER` (0) ends the loop without another call; `INDENT` (5) pushes its string; `DEDENT` (6)
pops (`IndexError` on an empty stack) and moves `(prev_row, prev_col)` to its end; any other
token is written by `Emits`, after: a `NEWLINE`/`NL` sets `startline`; else, at the start of a
line with indents, the last indent is written (and `prev_col` set to its length) when the token
starts at or after its length, and `startline` is cleared either way; else an f- or t-string middle
(60, 63) with a brace is escaped (`EscapeBracketsSpec`) and its end column moved right by the
`{{` and `}}` of its last line. -/
def UntokLoopSpec : Prop :=
  ∀ (fin : Option Exn) (s : UState) (ind : List (List Nat)) (sl : Bool) (n : Nat),
    untokLoop fin [] s ind sl n = ((match fin with | none => .ok () | some e => .error e), s, n + 1) ∧
    ∀ t ts,
      (t.len = 2 → untokLoop fin (t :: ts) s ind sl n =
        compat t.toCU (.ok { items := ts.map UTok.toCU, fin }) s (n + 1)) ∧
      (t.len < 2 → untokLoop fin (t :: ts) s ind sl n = (.error (excOf "ValueError"
        ("not enough values to unpack (expected " ++ toString (5 : Nat) ++ ", got " ++
          toString t.len ++ ")")), s, n + 1)) ∧
      (2 < t.len → t.len < 5 → untokLoop fin (t :: ts) s ind sl n = (.error (excOf "ValueError"
        ("not enough values to unpack (expected " ++ toString (5 : Nat) ++ ", got " ++
          toString t.len ++ ")")), s, n + 1)) ∧
      (5 < t.len → untokLoop fin (t :: ts) s ind sl n = (.error (excOf "ValueError"
        ("too many values to unpack (expected " ++ toString (5 : Nat) ++ ", got " ++
          toString t.len ++ ")")), s, n + 1)) ∧
      (t.len = 5 →
        (t.type = 68 → untokLoop fin (t :: ts) s ind sl n =
          untokLoop fin ts { s with encoding := some t.str } ind sl (n + 1)) ∧
        (t.type = 0 → untokLoop fin (t :: ts) s ind sl n = (.ok (), s, n + 1)) ∧
        (t.type = 5 → untokLoop fin (t :: ts) s ind sl n = untokLoop fin ts s (ind ++ [t.str]) sl (n + 1)) ∧
        (t.type = 6 → ind = [] → untokLoop fin (t :: ts) s ind sl n =
          (.error { mro := ["IndexError", "LookupError", "Exception", "BaseException"],
                    msg := "pop from empty list" }, s, n + 1)) ∧
        (t.type = 6 → ind ≠ [] → untokLoop fin (t :: ts) s ind sl n =
          untokLoop fin ts { s with prevRow := t.stop.1, prevCol := t.stop.2 } ind.dropLast sl (n + 1)) ∧
        (t.type ≠ 68 → t.type ≠ 0 → t.type ≠ 5 → t.type ≠ 6 →
          let lhs := untokLoop fin (t :: ts) s ind sl n
          ((t.type = 4 ∨ t.type = 66) → Emits fin t ts ind n lhs s true t.str t.stop) ∧
          (∀ is x, t.type ≠ 4 → t.type ≠ 66 → sl = true → ind = is ++ [x] → x.length ≤ t.start.2 →
            Emits fin t ts ind n lhs { s with tokens := s.tokens ++ [x], prevCol := x.length }
              false t.str t.stop) ∧
          (∀ is x, t.type ≠ 4 → t.type ≠ 66 → sl = true → ind = is ++ [x] → t.start.2 < x.length →
            Emits fin t ts ind n lhs s false t.str t.stop) ∧
          (t.type ≠ 4 → t.type ≠ 66 → (sl = false ∨ ind = []) → (t.type = 60 ∨ t.type = 63) →
            (123 ∈ t.str ∨ 125 ∈ t.str) →
            Emits fin t ts ind n lhs s sl (escapeBrackets t.str [] false)
              (t.stop.1, t.stop.2 + ((count2 123 (lastLineOf (escapeBrackets t.str [] false)) +
                count2 125 (lastLineOf (escapeBrackets t.str [] false)) : Nat) : Int))) ∧
          (t.type ≠ 4 → t.type ≠ 66 → (sl = false ∨ ind = []) →
            (¬ (t.type = 60 ∨ t.type = 63) ∨ (123 ∉ t.str ∧ 125 ∉ t.str)) →
            Emits fin t ts ind n lhs s sl t.str t.stop)))

/-- `Untokenizer.untokenize(iterable)`, `Lib/tokenize.py:226-271`, for every iterable and object
state: `iter(iterable)` raising propagates before any `next()`; otherwise the loop
(`UntokLoopSpec`) runs from an empty indent stack and `startline` false, and its normal end
returns `"".join(self.tokens)` of the object it left. -/
def UntokenizeMethodSpec : Prop :=
  UntokLoopSpec ∧
  (∀ (e : Exn) (s : UState), untokenizeM (.error e) s = (.error e, s, 0)) ∧
  (∀ (i : UIter) (s s' : UState) (n : Nat),
    (∀ e, untokLoop i.fin i.items s [] false 0 = (.error e, s', n) →
      untokenizeM (.ok i) s = (.error e, s', n)) ∧
    (untokLoop i.fin i.items s [] false 0 = (.ok (), s', n) →
      untokenizeM (.ok i) s = (.ok s'.tokens.flatten, s', n)))

theorem untokLoopSpec_proven : UntokLoopSpec := by
  intro fin s ind sl n
  refine ⟨by cases fin <;> rfl, fun t ts => ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_,
    fun h => ?_, fun h5 => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h hi => ?_, fun h hi => ?_,
      fun h68 h0 hi5 h6 => ?_⟩⟩⟩
  · simp only [untokLoop, h, if_true]
  · have a : t.len ≠ 2 := by omega
    have b : t.len ≠ 5 := by omega
    have c : t.len < 5 := by omega
    simp only [untokLoop, a, b, if_false, if_true, ne_eq, not_false_eq_true, unpackErr, c,
      valueErr]; rfl
  · have a : t.len ≠ 2 := by omega
    have b : t.len ≠ 5 := by omega
    simp only [untokLoop, a, b, if_false, if_true, ne_eq, not_false_eq_true, unpackErr, h2,
      valueErr]; rfl
  · have a : t.len ≠ 2 := by omega
    have b : t.len ≠ 5 := by omega
    have c : ¬ t.len < 5 := by omega
    simp only [untokLoop, a, b, if_false, if_true, ne_eq, not_false_eq_true, unpackErr, c,
      valueErr]; rfl
  · simp [untokLoop, h5, h]
  · simp [untokLoop, h5, h]
  · simp [untokLoop, h5, h]
  · simp [untokLoop, h5, h, hi, indexErr]
  · simp [untokLoop, h5, h, hi]
  · have pre : ∀ s1 sl' token stop, untokPre t s ind sl = (s1, sl', token, stop) →
        Emits fin t ts ind n (untokLoop fin (t :: ts) s ind sl n) s1 sl' token stop := by
      intro s1 sl' token stop hp
      refine ⟨fun e he => ?_, fun s2 hs => ?_⟩
      · simp only [untokLoop, h5, h68, h0, hi5, h6, if_false, ne_eq, not_true_eq_false,
          hp, he]
        simp
      · simp only [untokLoop, h5, h68, h0, hi5, h6, if_false, ne_eq, not_true_eq_false, hp, hs]
        by_cases hn : t.type = 4 ∨ t.type = 66 <;> simp [hn, UState.push]
    refine ⟨fun hn => pre _ _ _ _ ?_, fun is x h4 h66 hsl hind hx => pre _ _ _ _ ?_,
      fun is x h4 h66 hsl hind hx => pre _ _ _ _ ?_, fun h4 h66 hsl hm hb => pre _ _ _ _ ?_,
      fun h4 h66 hsl hm => pre _ _ _ _ ?_⟩
    · simp [untokPre, hn]
    · have hne : ind ≠ [] := by simp [hind]
      simp [untokPre, h4, h66, hsl, hne, hind, hx, UState.push]
    · have hne : ind ≠ [] := by simp [hind]
      have hx' : ¬ x.length ≤ t.start.2 := by omega
      simp [untokPre, h4, h66, hsl, hne, hind, hx']
    · have hb' : ¬ (sl = true ∧ ind ≠ []) := by rcases hsl with h | h <;> simp [h]
      simp [untokPre, h4, h66, hb', hm, hb]
    · have hb' : ¬ (sl = true ∧ ind ≠ []) := by rcases hsl with h | h <;> simp [h]
      rcases hm with hm | ⟨b1, b2⟩
      · simp [untokPre, h4, h66, hb', hm]
      · simp [untokPre, h4, h66, hb', b1, b2]

theorem untokenizeMethodSpec_proven : UntokenizeMethodSpec := by
  refine ⟨untokLoopSpec_proven, fun e s => rfl, fun i s s' n => ⟨fun e h => ?_, fun h => ?_⟩⟩
  · simp [untokenizeM, h, Except.map]
  · simp [untokenizeM, h, Except.map]

/-- Module `untokenize(iterable)`, `Lib/tokenize.py:327-345`, for every iterable and every
`str.encode`: it runs `Untokenizer.untokenize` (`UntokenizeMethodSpec`) on a fresh
`Untokenizer()`, whose `__init__` (`Lib/tokenize.py:168-174`) sets no tokens, `prev_row` 1,
`prev_col` 0, `prev_type`, `prev_line` `""` and `encoding` `None`; its exception propagates;
otherwise the `str` is returned as is when no `ENCODING` token set `encoding`, and else
`out.encode(encoding)` (bytes, or what `encode` raises). -/
def UntokenizeModSpec : Prop :=
  ∀ (E : UEnc) (it : UIterable),
    let s0 : UState := ⟨[], 1, 0, none, [], none⟩
    (∀ e s n, untokenizeM it s0 = (.error e, s, n) → untokenizeMod E it = (.error e, n)) ∧
    (∀ out s n, untokenizeM it s0 = (.ok out, s, n) → s.encoding = none →
      untokenizeMod E it = (.ok (.str out), n)) ∧
    (∀ out s n enc, untokenizeM it s0 = (.ok out, s, n) → s.encoding = some enc →
      (∀ b, E enc out = .ok b → untokenizeMod E it = (.ok (.bytes b), n)) ∧
      (∀ x, E enc out = .error x → untokenizeMod E it = (.error x, n)))

theorem untokenizeModSpec_proven : UntokenizeModSpec := by
  intro E it
  have h0 : uInit = ⟨[], 1, 0, none, [], none⟩ := rfl
  refine ⟨fun e s n h => ?_, fun out s n h he => ?_, fun out s n enc h he => ⟨fun b hb => ?_,
    fun x hx => ?_⟩⟩
  · simp only [untokenizeMod, h0, h]
  · simp only [untokenizeMod, h0, h, he]
  · simp only [untokenizeMod, h0, h, he, hb, Except.map]
  · simp only [untokenizeMod, h0, h, he, hx, Except.map]

end PyLean.PyGrammar.Lexer.TokPy
