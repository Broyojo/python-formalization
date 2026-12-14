import PyLean.PyGrammar.Lexer.TokPyUntokProps

/-! `Untokenizer.compat`, `Lib/tokenize.py:273-324`: its whole body over every token object,
iterable and object state. -/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `tokval` after `+= ' '` for `NAME` (1) and `NUMBER` (2) and the space before a `STRING` (3)
that follows a `STRING`, `Lib/tokenize.py:286-293`. -/
def cVal (k : Int) (v : List Nat) (L : CLocals) : List Nat :=
  (if k = 3 ∧ L.prevstring = true then [32] else []) ++ v ++
    (if k = 1 ∨ k = 2 then [32] else [])

/-- `in_fstring_or_tstring` after `Lib/tokenize.py:297-300`: up at `FSTRING_START` (59) and
`TSTRING_START` (62), down at `FSTRING_END` (61) and `TSTRING_END` (64). -/
def cDepth (k : Int) (L : CLocals) : Int :=
  if k = 59 ∨ k = 62 then L.depth + 1
  else if k = 61 ∨ k = 64 then L.depth - 1 else L.depth

/-- `Lib/tokenize.py:315-324` on the object `s` and the value `v`: a space before a lone brace
that repeats the last token while inside an f- or t-string (`depth ≠ 0`), a separate `" "`
token when a `STRING` or `FSTRING_START` follows a `STRING` or `FSTRING_END` (61), then `v`, and
`prev_type`. -/
def cEmit (s : UState) (v : List Nat) (toknum depth : Int) : UState :=
  let v := if (v = [123] ∨ v = [125]) ∧ s.tokens.getLast? = some v ∧ depth ≠ 0 then 32 :: v else v
  let s := if (toknum = 3 ∨ toknum = 59) ∧ (s.prevType = some 3 ∨ s.prevType = some 61)
    then { s with tokens := s.tokens ++ [[32]] } else s
  { s with tokens := s.tokens ++ [v], prevType := some toknum }

/-- One iteration of `compat`'s loop, `Lib/tokenize.py:281-324`, for every token object and
state: `toknum, tokval = tok[:2]` raising (a short sequence's unpack `ValueError`, a
non-subscriptable object's `TypeError`, whatever `__getitem__` or the unpacking raises) ends it
with that exception; else with `toknum = k`, `tokval = v`: `ENCODING` (68) only sets `encoding`;
`INDENT` (5) and `DEDENT` (6, an empty stack raising `IndexError`) change the stack, `prevstring`
and the depth only; any other token goes through the `elif` chain (`NEWLINE` (4) and `NL` (66)
start a line; else the first token of a line writes the current indent first; else an
`FSTRING_MIDDLE` (60) or `TSTRING_MIDDLE` (63) has its brackets escaped) and then `cEmit`. -/
def CompatTokSpec : Prop :=
  ∀ (tok : CTok) (s : UState) (L : CLocals),
    (∀ e, tok.head = .error e → compatTok tok s L = .error e) ∧
    ∀ (k : Int) (v : List Nat), tok.head = .ok (k, v) →
    (k = 68 → compatTok tok s L = .ok ({ s with encoding := some v }, L)) ∧
    (k = 5 → compatTok tok s L =
      .ok (s, { L with indents := L.indents ++ [v], prevstring := false })) ∧
    (k = 6 → L.indents = [] → compatTok tok s L =
      .error { mro := ["IndexError", "LookupError", "Exception", "BaseException"],
               msg := "pop from empty list" }) ∧
    (k = 6 → L.indents ≠ [] → compatTok tok s L =
      .ok (s, { L with indents := L.indents.dropLast, prevstring := false })) ∧
    (k ≠ 68 → k ≠ 5 → k ≠ 6 →
      ((k = 4 ∨ k = 66) → compatTok tok s L =
        .ok (cEmit s (cVal k v L) k (cDepth k L),
          { L with prevstring := false, depth := cDepth k L, startline := true })) ∧
      (∀ is x, k ≠ 4 → k ≠ 66 → L.startline = true → L.indents = is ++ [x] →
        compatTok tok s L = .ok (cEmit { s with tokens := s.tokens ++ [x] } (cVal k v L) k
          (cDepth k L), { L with prevstring := decide (k = 3), depth := cDepth k L,
                                 startline := false })) ∧
      (k ≠ 4 → k ≠ 66 → (L.startline = false ∨ L.indents = []) →
        (k = 60 ∨ k = 63) → compatTok tok s L =
          .ok (cEmit s (escapeBrackets v [] false) k (cDepth k L),
            { L with prevstring := false, depth := cDepth k L })) ∧
      (k ≠ 4 → k ≠ 66 → (L.startline = false ∨ L.indents = []) →
        k ≠ 60 → k ≠ 63 → compatTok tok s L =
          .ok (cEmit s (cVal k v L) k (cDepth k L),
            { L with prevstring := decide (k = 3), depth := cDepth k L })))

/-- `compat(token, iterable)`, `Lib/tokenize.py:273-324`, for every token object, iterable,
object state and call count `n`: `token[0]` raising ends it at once (no `tok[:2]`, no `iter()`);
else `startline` starts set iff `token[0]` is `NEWLINE` (4) or `NL` (66), with no indents, no
previous string and depth 0, and the first iteration runs on `token` (`CompatTokSpec`, no
`next()` call), ending it with the object as it was on an exception; only then is
`iter(iterable)` called, and its exception propagates with the object as the first iteration
left it; then each item costs one `next()` call and an iteration, until the first exception
(the object left as it was before that item) or the call that ends the iterator
(`StopIteration` returns normally, anything else propagates). -/
def CompatSpec : Prop :=
  CompatTokSpec ∧
  (∀ (token : CTok) (iterable : CIterable) (s : UState) (n : Nat),
    (∀ e, token.item0 = .error e → compat token iterable s n = (.error e, s, n)) ∧
    ∀ t0, token.item0 = .ok t0 →
      (∀ e, compatTok token s ⟨[], decide (t0 = 4 ∨ t0 = 66), false, 0⟩ = .error e →
        compat token iterable s n = (.error e, s, n)) ∧
      (∀ s' L', compatTok token s ⟨[], decide (t0 = 4 ∨ t0 = 66), false, 0⟩ = .ok (s', L') →
        (∀ e, iterable = .error e → compat token iterable s n = (.error e, s', n)) ∧
        (∀ i, iterable = .ok i → compat token iterable s n = compatRest i.fin i.items s' L' n))) ∧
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

theorem cVal_eq (k : Int) (v : List Nat) (L : CLocals) :
    (if k = 3 ∧ L.prevstring = true then
        32 :: (if k = 1 ∨ k = 2 then v ++ [32] else v)
      else if k = 1 ∨ k = 2 then v ++ [32] else v) = cVal k v L := by
  unfold cVal
  by_cases h3 : k = 3 <;> by_cases hp : L.prevstring = true <;>
    by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp_all

theorem cDepth_eq (k : Int) (L : CLocals) :
    (if k = 59 ∨ k = 62 then L.depth + 1
      else if k = 61 ∨ k = 64 then L.depth - 1 else L.depth) =
      cDepth k L := rfl

/-- `compatBody` once the first tests pass: the `elif` chain then `cEmit`. -/
theorem compatBody_main (k : Int) (v : List Nat) (s : UState) (L : CLocals)
    (h68 : k ≠ 68) (h5 : k ≠ 5) (h6 : k ≠ 6) :
    compatBody k v s L =
      let L' : CLocals := { L with prevstring := decide (k = 3), depth := cDepth k L }
      let (s1, sl, w) :=
        if k = 4 ∨ k = 66 then (s, true, cVal k v L)
        else if L.startline = true ∧ L.indents ≠ [] then
          ({ s with tokens := s.tokens ++ [L.indents.getLastD []] }, false, cVal k v L)
        else if k = 60 ∨ k = 63 then (s, L.startline, escapeBrackets (cVal k v L) [] false)
        else (s, L.startline, cVal k v L)
      .ok (cEmit s1 w k (cDepth k L), { L' with startline := sl }) := by
  have e68 : ¬ k = 68 := h68
  have e5 : ¬ k = 5 := h5
  have e6 : ¬ k = 6 := h6
  unfold compatBody
  simp only [e68, e5, e6, if_false, cVal_eq, cDepth_eq]
  by_cases a : k = 4 ∨ k = 66
  · simp only [a, if_true]; rw [cEmit_eq]
  · by_cases b : L.startline = true ∧ L.indents ≠ []
    · simp only [a, b, if_true, if_false, UState.push]; rw [← cEmit_eq]; rfl
    · by_cases c : k = 60 ∨ k = 63
      · simp only [a, b, c, if_true, if_false]; rw [cEmit_eq]
      · simp only [a, b, c, if_false]; rw [cEmit_eq]

theorem compatTokSpec_proven : CompatTokSpec := by
  intro tok s L
  refine ⟨fun e he => by simp [compatTok, he], fun k v hv => ?_⟩
  have ht : compatTok tok s L = compatBody k v s L := by simp [compatTok, hv]
  rw [ht]
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 hi => ?_, fun h1 hi => ?_, fun h1 h2 h3 => ?_⟩
  · simp [compatBody, h1]
  · simp [compatBody, h1]
  · simp [compatBody, h1, hi, indexErr]
  · simp [compatBody, h1, hi]
  · rw [compatBody_main k v s L h1 h2 h3]
    refine ⟨fun hn => ?_, fun is x h4 h66 hsl hind => ?_, fun h4 h66 hsl hm => ?_,
      fun h4 h66 hsl h60 h63 => ?_⟩
    · have h3' : ¬ k = 3 := by omega
      simp [hn, h3']
    · have a : ¬ (k = 4 ∨ k = 66) := by omega
      have b : L.startline = true ∧ L.indents ≠ [] := ⟨hsl, by simp [hind]⟩
      simp only [a, b, if_true, if_false, hind, List.getLastD_concat]
      simp
    · have a : ¬ (k = 4 ∨ k = 66) := by omega
      have b : ¬ (L.startline = true ∧ L.indents ≠ []) := by
        rcases hsl with h | h <;> simp [h]
      have h3' : ¬ k = 3 := by omega
      have hv : cVal k v L = v := by
        unfold cVal; have : ¬ (k = 1 ∨ k = 2) := by omega
        simp [h3', this]
      simp only [a, b, hm, if_true, if_false, hv]
      simp [h3']
    · have a : ¬ (k = 4 ∨ k = 66) := by omega
      have b : ¬ (L.startline = true ∧ L.indents ≠ []) := by
        rcases hsl with h | h <;> simp [h]
      have c : ¬ (k = 60 ∨ k = 63) := by omega
      simp only [a, b, c, if_false]

theorem compatSpec_proven : CompatSpec := by
  refine ⟨compatTokSpec_proven, ?_, ?_⟩
  · intro token iterable s n
    refine ⟨fun e he => ?_, fun t0 h0 => ⟨fun e h => ?_, fun s' L' h => ⟨fun e hi => ?_, fun i hi => ?_⟩⟩⟩
    · unfold compat; simp only [he]
    · unfold compat; simp only [h0]; simp only [h]
    · unfold compat; simp only [h0]; simp only [h, hi]
    · unfold compat; simp only [h0]; simp only [h, hi]
  intro fin s L n
  refine ⟨?_, fun t ts => ⟨fun e h => ?_, fun s' L' h => ?_⟩⟩
  · cases fin <;> rfl
  · simp [compatRest, h]
  · simp [compatRest, h]

end PyLean.PyGrammar.Lexer.TokPy
