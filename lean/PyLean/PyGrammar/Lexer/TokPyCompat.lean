import PyLean.PyGrammar.Lexer.TokPyUntokProps

/-! `Untokenizer.compat`, `Lib/tokenize.py:273-324`: its whole body over every iterator. -/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `tokval` after `+= ' '` for `NAME` (1) and `NUMBER` (2) and the space before a `STRING` (3)
that follows a `STRING`, `Lib/tokenize.py:286-293`. -/
def cVal (tok : UTok) (L : CLocals) : List Nat :=
  (if tok.type = 3 ∧ L.prevstring = true then [32] else []) ++ tok.str ++
    (if tok.type = 1 ∨ tok.type = 2 then [32] else [])

/-- `in_fstring_or_tstring` after `Lib/tokenize.py:297-300`: up at `FSTRING_START` (59) and
`TSTRING_START` (62), down at `FSTRING_END` (61) and `TSTRING_END` (64). -/
def cDepth (tok : UTok) (L : CLocals) : Int :=
  if tok.type = 59 ∨ tok.type = 62 then L.depth + 1
  else if tok.type = 61 ∨ tok.type = 64 then L.depth - 1 else L.depth

/-- `Lib/tokenize.py:315-324` on the object `s` and the value `v`: a space before a lone brace
that repeats the last token while inside an f- or t-string (`depth ≠ 0`), a separate `" "`
token when a `STRING` or `FSTRING_START` follows a `STRING` or `FSTRING_END` (61), then `v`, and
`prev_type`. -/
def cEmit (s : UState) (v : List Nat) (toknum depth : Int) : UState :=
  let v := if (v = [123] ∨ v = [125]) ∧ s.tokens.getLast? = some v ∧ depth ≠ 0 then 32 :: v else v
  let s := if (toknum = 3 ∨ toknum = 59) ∧ (s.prevType = some 3 ∨ s.prevType = some 61)
    then { s with tokens := s.tokens ++ [[32]] } else s
  { s with tokens := s.tokens ++ [v], prevType := some toknum }

/-- One iteration of `compat`'s loop, `Lib/tokenize.py:281-324`, for every token and state:
`tok[:2]` of fewer than two items fails to unpack; `ENCODING` (68) only sets `encoding`;
`INDENT` (5) and `DEDENT` (6, an empty stack raising `IndexError`) change the stack, `prevstring`
and the depth only; any other token goes through the `elif` chain (`NEWLINE` (4) and `NL` (66)
start a line; else the first token of a line writes the current indent first; else an `FSTRING_MIDDLE`
(60) or `TSTRING_MIDDLE` (63) has its brackets escaped) and then `cEmit`. -/
def CompatTokSpec : Prop :=
  ∀ (tok : UTok) (s : UState) (L : CLocals),
    (tok.len < 2 → compatTok tok s L = .error (excOf "ValueError"
      ("not enough values to unpack (expected " ++ toString (2 : Nat) ++ ", got " ++
        toString tok.len ++ ")"))) ∧
    (2 ≤ tok.len → tok.type = 68 → compatTok tok s L = .ok ({ s with encoding := some tok.str }, L)) ∧
    (2 ≤ tok.len → tok.type = 5 → compatTok tok s L =
      .ok (s, { L with indents := L.indents ++ [tok.str], prevstring := false })) ∧
    (2 ≤ tok.len → tok.type = 6 → L.indents = [] → compatTok tok s L =
      .error { mro := ["IndexError", "LookupError", "Exception", "BaseException"],
               msg := "pop from empty list" }) ∧
    (2 ≤ tok.len → tok.type = 6 → L.indents ≠ [] → compatTok tok s L =
      .ok (s, { L with indents := L.indents.dropLast, prevstring := false })) ∧
    (2 ≤ tok.len → tok.type ≠ 68 → tok.type ≠ 5 → tok.type ≠ 6 →
      ((tok.type = 4 ∨ tok.type = 66) → compatTok tok s L =
        .ok (cEmit s (cVal tok L) tok.type (cDepth tok L),
          { L with prevstring := false, depth := cDepth tok L, startline := true })) ∧
      (∀ is x, tok.type ≠ 4 → tok.type ≠ 66 → L.startline = true → L.indents = is ++ [x] →
        compatTok tok s L = .ok (cEmit { s with tokens := s.tokens ++ [x] } (cVal tok L) tok.type
          (cDepth tok L), { L with prevstring := decide (tok.type = 3), depth := cDepth tok L,
                                   startline := false })) ∧
      (tok.type ≠ 4 → tok.type ≠ 66 → (L.startline = false ∨ L.indents = []) →
        (tok.type = 60 ∨ tok.type = 63) → compatTok tok s L =
          .ok (cEmit s (escapeBrackets tok.str [] false) tok.type (cDepth tok L),
            { L with prevstring := false, depth := cDepth tok L })) ∧
      (tok.type ≠ 4 → tok.type ≠ 66 → (L.startline = false ∨ L.indents = []) →
        tok.type ≠ 60 → tok.type ≠ 63 → compatTok tok s L =
          .ok (cEmit s (cVal tok L) tok.type (cDepth tok L),
            { L with prevstring := decide (tok.type = 3), depth := cDepth tok L })))

/-- `compat(token, iterable)`, `Lib/tokenize.py:273-324`, for every iterator: the loop over
`chain([token], iterable)` starts with no indents, `startline` set iff `token` is a `NEWLINE` or
`NL`, no previous string and depth 0; it takes `token` without calling `next()`, then makes one
`next()` call per item, and ends at the first exception (the object left as it was before that
token) or after the call that ends the iterator (`StopIteration` returns normally, anything
else propagates); each iteration is `CompatTokSpec`. -/
def CompatSpec : Prop :=
  CompatTokSpec ∧
  (∀ (fin : Option Exn) (token : UTok) (rest : List UTok) (s : UState) (n : Nat) (L0 : CLocals),
    L0 = ⟨[], decide (token.type = 4 ∨ token.type = 66), false, 0⟩ →
    (∀ e, compatTok token s L0 = .error e → compat fin token rest s n = (.error e, s, n)) ∧
    (∀ s' L', compatTok token s L0 = .ok (s', L') →
      compat fin token rest s n = compatRest fin rest s' L' n)) ∧
  (∀ (fin : Option Exn) (s : UState) (L : CLocals) (n : Nat),
    compatRest fin [] s L n = ((match fin with | none => .ok () | some e => .error e), s, n + 1) ∧
    ∀ t ts,
      (∀ e, compatTok t s L = .error e → compatRest fin (t :: ts) s L n = (.error e, s, n + 1)) ∧
      (∀ s' L', compatTok t s L = .ok (s', L') →
        compatRest fin (t :: ts) s L n = compatRest fin ts s' L' (n + 1)))

theorem getLastD_iff (l : List (List Nat)) (v : List Nat) :
    (l ≠ [] ∧ l.getLastD [] = v) ↔ l.getLast? = some v := by
  rw [List.getLastD_eq_getLast?]
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 h]
  | some x =>
    have : l ≠ [] := by rintro rfl; simp at h
    simp [this]

theorem cEmit_eq (s : UState) (v : List Nat) (toknum depth : Int) :
    { (if (toknum = 3 ∨ toknum = 59) ∧
        (s.prevType = some 3 ∨ s.prevType = some 61) then s.push [32] else s).push
      (if (v = [123] ∨ v = [125]) ∧ s.tokens ≠ [] ∧ s.tokens.getLastD [] = v ∧ depth ≠ 0
        then 32 :: v else v) with prevType := some toknum } = cEmit s v toknum depth := by
  have key : ((v = [123] ∨ v = [125]) ∧ s.tokens ≠ [] ∧ s.tokens.getLastD [] = v ∧ depth ≠ 0) ↔
      ((v = [123] ∨ v = [125]) ∧ s.tokens.getLast? = some v ∧ depth ≠ 0) := by
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, (getLastD_iff _ _).1 ⟨b, c⟩, d⟩
    · rintro ⟨a, b, d⟩; obtain ⟨b, c⟩ := (getLastD_iff _ _).2 b; exact ⟨a, b, c, d⟩
  unfold cEmit
  simp only [UState.push]
  by_cases c1 : (v = [123] ∨ v = [125]) ∧ s.tokens.getLast? = some v ∧ depth ≠ 0
  · have c1' := key.2 c1
    rw [if_pos c1, if_pos c1']
  · have c1' : ¬ ((v = [123] ∨ v = [125]) ∧ s.tokens ≠ [] ∧ s.tokens.getLastD [] = v ∧ depth ≠ 0) :=
      fun h => c1 (key.1 h)
    rw [if_neg c1, if_neg c1']

theorem cVal_eq (tok : UTok) (L : CLocals) :
    (if tok.type = 3 ∧ L.prevstring = true then
        32 :: (if tok.type = 1 ∨ tok.type = 2 then tok.str ++ [32] else tok.str)
      else if tok.type = 1 ∨ tok.type = 2 then tok.str ++ [32] else tok.str) = cVal tok L := by
  unfold cVal
  by_cases h3 : tok.type = 3 <;> by_cases hp : L.prevstring = true <;>
    by_cases h1 : tok.type = 1 <;> by_cases h2 : tok.type = 2 <;> simp_all

theorem cDepth_eq (tok : UTok) (L : CLocals) :
    (if tok.type = 59 ∨ tok.type = 62 then L.depth + 1
      else if tok.type = 61 ∨ tok.type = 64 then L.depth - 1 else L.depth) =
      cDepth tok L := rfl

/-- `compatTok` once the first tests pass: the `elif` chain then `cEmit`. -/
theorem compatTok_main (tok : UTok) (s : UState) (L : CLocals) (hl : ¬ tok.len < 2)
    (h68 : tok.type ≠ 68) (h5 : tok.type ≠ 5) (h6 : tok.type ≠ 6) :
    compatTok tok s L =
      let L' : CLocals := { L with prevstring := decide (tok.type = 3), depth := cDepth tok L }
      let (s1, sl, v) :=
        if tok.type = 4 ∨ tok.type = 66 then (s, true, cVal tok L)
        else if L.startline = true ∧ L.indents ≠ [] then
          ({ s with tokens := s.tokens ++ [L.indents.getLastD []] }, false, cVal tok L)
        else if tok.type = 60 ∨ tok.type = 63 then (s, L.startline, escapeBrackets (cVal tok L) [] false)
        else (s, L.startline, cVal tok L)
      .ok (cEmit s1 v tok.type (cDepth tok L), { L' with startline := sl }) := by
  have e68 : ¬ tok.type = 68 := h68
  have e5 : ¬ tok.type = 5 := h5
  have e6 : ¬ tok.type = 6 := h6
  unfold compatTok
  simp only [hl, e68, e5, e6, if_false, cVal_eq, cDepth_eq]
  by_cases a : tok.type = 4 ∨ tok.type = 66
  · simp only [a, if_true]; rw [cEmit_eq]
  · by_cases b : L.startline = true ∧ L.indents ≠ []
    · simp only [a, b, if_true, if_false, UState.push]; rw [← cEmit_eq]; rfl
    · by_cases c : tok.type = 60 ∨ tok.type = 63
      · simp only [a, b, c, if_true, if_false]; rw [cEmit_eq]
      · simp only [a, b, c, if_false]; rw [cEmit_eq]

theorem compatTokSpec_proven : CompatTokSpec := by
  intro tok s L
  refine ⟨fun h => ?_, fun h h1 => ?_, fun h h1 => ?_, fun h h1 hi => ?_, fun h h1 hi => ?_,
    fun h h1 h2 h3 => ?_⟩
  · simp only [compatTok, h, if_true, unpackErr, valueErr]; rfl
  · have : ¬ tok.len < 2 := by omega
    simp [compatTok, this, h1]
  · have : ¬ tok.len < 2 := by omega
    simp [compatTok, this, h1]
  · have : ¬ tok.len < 2 := by omega
    simp [compatTok, this, h1, hi, indexErr]
  · have : ¬ tok.len < 2 := by omega
    simp [compatTok, this, h1, hi]
  · have hl : ¬ tok.len < 2 := by omega
    rw [compatTok_main tok s L hl h1 h2 h3]
    refine ⟨fun hn => ?_, fun is x h4 h66 hsl hind => ?_, fun h4 h66 hsl hm => ?_,
      fun h4 h66 hsl h60 h63 => ?_⟩
    · have h3' : ¬ tok.type = 3 := by omega
      simp [hn, h3']
    · have a : ¬ (tok.type = 4 ∨ tok.type = 66) := by omega
      have b : L.startline = true ∧ L.indents ≠ [] := ⟨hsl, by simp [hind]⟩
      simp only [a, b, if_true, if_false, hind, List.getLastD_concat]
      simp
    · have a : ¬ (tok.type = 4 ∨ tok.type = 66) := by omega
      have b : ¬ (L.startline = true ∧ L.indents ≠ []) := by
        rcases hsl with h | h <;> simp [h]
      have h3' : ¬ tok.type = 3 := by omega
      have hv : cVal tok L = tok.str := by
        unfold cVal; have : ¬ (tok.type = 1 ∨ tok.type = 2) := by omega
        simp [h3', this]
      simp only [a, b, hm, if_true, if_false, hv]
      simp [h3']
    · have a : ¬ (tok.type = 4 ∨ tok.type = 66) := by omega
      have b : ¬ (L.startline = true ∧ L.indents ≠ []) := by
        rcases hsl with h | h <;> simp [h]
      have c : ¬ (tok.type = 60 ∨ tok.type = 63) := by omega
      simp only [a, b, c, if_false]

theorem compatSpec_proven : CompatSpec := by
  refine ⟨compatTokSpec_proven, fun fin token rest s n L0 hL => ⟨fun e h => ?_, fun s' L' h => ?_⟩,
    fun fin s L n => ⟨?_, fun t ts => ⟨fun e h => ?_, fun s' L' h => ?_⟩⟩⟩
  · subst hL; unfold compat; simp only [h]
  · subst hL; unfold compat; simp only [h]
  · cases fin <;> rfl
  · simp [compatRest, h]
  · simp [compatRest, h]

end PyLean.PyGrammar.Lexer.TokPy
