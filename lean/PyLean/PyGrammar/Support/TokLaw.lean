import PyLean.PyGrammar.Support.Lex

/-! What the error and warning functions of `Parser/tokenizer/helpers.c` do, for every state, and functions that differ from them. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_TABSPACE E_DECODE utf8Decode EOF)

/-- Bytes that start a character among the first `n` from `p`. -/
def starts (s : Tok) (p n : Nat) : Nat := ((List.range n).filter fun i => decide (s.at (p + i) / 64 ≠ 2)).length

/-- The 1-based column of a character from the column of its byte; 0 and less stay. -/
def charColumn (s : Tok) (c : Int) : Int := if c > 0 then 1 + starts s s.lineStart (c - 1).toNat else c

/-- The whole physical line at `line_start`, without its newline. -/
def physLine (s : Tok) : List Nat := (s.from s.lineStart).takeWhile fun b => b != 10 && b != 0

/-- The `SyntaxError` for columns `c` and `e` in bytes, -1 for the end of what has been read. -/
def errorAt (s : Tok) (msg : String) (c e : Int) : Exn :=
  let col := if c = -1 then toInt32 (utf8Decode (s.bytes s.lineStart (s.cur - s.lineStart))).length else charColumn s c
  ⟨syntaxMro, msg, some ⟨s.filename, some s.lineno, some col, some (utf8Decode (physLine s)), some s.lineno,
    some (if e = -1 then col else charColumn s e)⟩⟩

/-- An error is reported once: a state that has `E_ERROR` stays as it is. -/
def reported (s : Tok) (e : Exn) : Tok := if s.done = E_ERROR then s else { s with err := some e, done := E_ERROR }

theorem charCol_eq (s : Tok) (l : Nat) : ∀ (n i : Nat) (acc : Int),
    charColLoop s l n i acc = acc + (((List.range' i n).filter fun i => decide (s.at (l + i) / 64 ≠ 2)).length : Int)
  | 0, _, _ => by simp [charColLoop]
  | n + 1, i, acc => by
    rw [charColLoop, charCol_eq s l n, List.range'_succ, List.filter_cons]
    by_cases h : s.at (l + i) / 64 = 2 <;> simp [h] <;> omega

theorem bytes_eq (s : Tok) (p : Nat) : ∀ n, n ≤ (s.from p).length → s.bytes p n = (s.from p).take n := by
  intro n hn
  apply List.ext_getElem
  · simp [Tok.bytes, hn]
  · intro i h1 h2
    simp only [Tok.bytes, List.length_map, List.length_range] at h1
    have : p + i < s.mem.length := by simp [Tok.from] at hn; omega
    simp [Tok.bytes, Tok.from, Tok.at, List.getD_eq_getElem?_getD, this]

theorem takeWhile_take {α : Type} (p : α → Bool) : ∀ l : List α, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | a :: l => by
    by_cases h : p a = true
    · simp [List.takeWhile_cons, h, takeWhile_take p l]
    · simp [List.takeWhile_cons, h]

theorem line_bytes (s : Tok) : s.bytes s.lineStart (lineLen s s.lineStart) = physLine s := by
  have h : lineLen s s.lineStart ≤ (s.from s.lineStart).length := (List.takeWhile_sublist _).length_le
  rw [bytes_eq _ _ _ h, lineLen, takeWhile_take]; rfl

theorem range_eq (s : Tok) (msg : String) (c e : Int) :
    syntaxerrorRange s msg c e = (ERRORTOKEN, reported s (errorAt s msg c e)) := by
  unfold syntaxerrorRange reported
  by_cases h : s.done = E_ERROR
  · simp [h]
  · simp only [h, ite_false]
    have ht : (if lineLen s s.lineStart ≠ s.cur - s.lineStart then utf8Decode (s.bytes s.lineStart (lineLen s s.lineStart))
        else utf8Decode (s.bytes s.lineStart (s.cur - s.lineStart))) = utf8Decode (physLine s) := by
      by_cases hl : lineLen s s.lineStart = s.cur - s.lineStart
      · rw [ite_eq_right (by simp [hl]), ← hl, line_bytes]
      · rw [ite_eq_left hl, line_bytes]
    have hc : ∀ x : Int, (if x > 0 then charCol s s.lineStart x else x) = charColumn s x := by
      intro x
      unfold charColumn charCol starts
      by_cases hx : x > 0
      · rw [ite_eq_left hx, ite_eq_left hx, charCol_eq, List.range_eq_range']
      · rw [ite_eq_right hx, ite_eq_right hx]
    simp only [ht, hc, errorAt]

abbrev SyntaxErrorFn := Tok → String → Int × Tok
abbrev KnownFn := Tok → Int → Int → String → Int × Tok
abbrev RangeFn := Tok → String → Int → Int → Int × Tok

/-- `_syntaxerror_range`: the token type is `ERRORTOKEN`; the first error of a tokenizer sets a `SyntaxError` on the current line, whose
columns count characters while the arguments count bytes, and whose text is the whole physical line, however much of it was read. -/
def RangeIs (f : RangeFn) : Prop := ∀ s msg c e, f s msg c e = (ERRORTOKEN, reported s (errorAt s msg c e))

/-- `_PyTokenizer_syntaxerror`: from the number of characters read on the line, to the same place. -/
def SyntaxErrorIs (f : SyntaxErrorFn) : Prop := ∀ s msg,
  let n := toInt32 (utf8Decode (s.bytes s.lineStart (s.cur - s.lineStart))).length
  f s msg = (ERRORTOKEN, reported s ⟨syntaxMro, msg, some ⟨s.filename, some s.lineno, some n, some (utf8Decode (physLine s)),
    some s.lineno, some n⟩⟩)

def KnownIs (f : KnownFn) : Prop := ∀ s c e msg, f s c e msg = (ERRORTOKEN, reported s (errorAt s msg c e))

/-- Wrong: the columns stay in bytes. -/
def rangeBytes : RangeFn := fun s msg c e =>
  (ERRORTOKEN, reported s ⟨syntaxMro, msg, some ⟨s.filename, some s.lineno, some c, some (utf8Decode (physLine s)), some s.lineno, some e⟩⟩)
/-- Wrong: a later error replaces an earlier one. -/
def rangeAgain : RangeFn := fun s msg c e => (ERRORTOKEN, { s with err := some (errorAt s msg c e), done := E_ERROR })
/-- Wrong: the text ends where reading has stopped. -/
def rangeShort : RangeFn := fun s msg c e =>
  (ERRORTOKEN, reported s { errorAt s msg c e with loc := (errorAt s msg c e).loc.map fun l =>
    { l with text := some (utf8Decode (s.bytes s.lineStart (s.cur - s.lineStart))) } })

/-- The line `éa b`, read to the `a`. -/
def exLine : Tok := { mem := [195, 169, 97, 32, 98, 10], cur := 3, inp := 6, col := 3, lineno := 1 }

def errCols (r : Int × Tok) : Option (Option Int × Option Int × Option Nat) :=
  r.2.err.bind fun e => e.loc.map fun l => (l.col, l.endCol, l.text.map List.length)

def SyntaxErrorLaw : Prop :=
  (RangeIs syntaxerrorRange ∧ (∀ g, RangeIs g → g = syntaxerrorRange) ∧ ¬ RangeIs rangeBytes ∧ ¬ RangeIs rangeAgain ∧ ¬ RangeIs rangeShort) ∧
  (SyntaxErrorIs syntaxerror ∧ (∀ g, SyntaxErrorIs g → g = syntaxerror) ∧ ¬ SyntaxErrorIs (fun s m => rangeAgain s m (-1) (-1)) ∧
    ¬ SyntaxErrorIs (fun s m => rangeShort s m (-1) (-1)) ∧ ¬ SyntaxErrorIs (fun s m => syntaxerrorRange s m 0 0)) ∧
  (KnownIs syntaxerrorKnown ∧ (∀ g, KnownIs g → g = syntaxerrorKnown) ∧ ¬ KnownIs (fun s c e m => rangeBytes s m c e) ∧
    ¬ KnownIs (fun s c e m => syntaxerrorRange s m e c) ∧ ¬ KnownIs (fun s c _ m => syntaxerrorRange s m c (-1)))

theorem syntaxerror_is : SyntaxErrorIs syntaxerror := fun s m => by simp [syntaxerror, range_eq, errorAt]

theorem rangeBytes_wrong : ¬ RangeIs rangeBytes := fun h => absurd (congrArg errCols (h exLine "" 3 3)) (by decide)
theorem rangeAgain_wrong : ¬ RangeIs rangeAgain := fun h =>
  absurd (congrArg (fun r => r.2.err.isSome) (h { exLine with done := E_ERROR } "" 3 3)) (by decide)
theorem rangeShort_wrong : ¬ RangeIs rangeShort := fun h => absurd (congrArg errCols (h exLine "" 3 3)) (by decide)
theorem errAgain_wrong : ¬ SyntaxErrorIs (fun s m => rangeAgain s m (-1) (-1)) := fun h =>
  absurd (congrArg (fun r => r.2.err.isSome) (h { exLine with done := E_ERROR } "")) (by decide)
theorem errShort_wrong : ¬ SyntaxErrorIs (fun s m => rangeShort s m (-1) (-1)) := fun h =>
  absurd (congrArg errCols (h exLine "")) (by decide)
theorem errZero_wrong : ¬ SyntaxErrorIs (fun s m => syntaxerrorRange s m 0 0) := fun h =>
  absurd (congrArg errCols (h exLine "")) (by decide)
theorem knownBytes_wrong : ¬ KnownIs (fun s c e m => rangeBytes s m c e) := fun h =>
  absurd (congrArg errCols (h exLine 3 3 "")) (by decide)
theorem knownSwap_wrong : ¬ KnownIs (fun s c e m => syntaxerrorRange s m e c) := fun h =>
  absurd (congrArg errCols (h exLine 1 3 "")) (by decide)
theorem knownNoEnd_wrong : ¬ KnownIs (fun s c _ m => syntaxerrorRange s m c (-1)) := fun h =>
  absurd (congrArg errCols (h exLine 1 3 "")) (by decide)

theorem syntaxErrorLaw_proven : SyntaxErrorLaw :=
  ⟨⟨range_eq, fun g h => by funext s m c e; rw [h, range_eq], rangeBytes_wrong, rangeAgain_wrong, rangeShort_wrong⟩,
    ⟨syntaxerror_is, fun g h => by funext s m; rw [h, syntaxerror_is], errAgain_wrong, errShort_wrong, errZero_wrong⟩,
    ⟨fun s c e m => range_eq s m c e, fun g h => by funext s c e m; rw [h]; exact (range_eq s m c e).symm,
      knownBytes_wrong, knownSwap_wrong, knownNoEnd_wrong⟩⟩

/-! ### `_PyTokenizer_indenterror` -/

/-- It sets no exception: `done` tells the caller, who raises the `TabError`. The rest of the line is dropped, and from then on
`tok_nextc` gives `EOF` and does not read, whatever the input. -/
def IndentIs (f : Tok → Int × Tok) : Prop := ∀ s,
  f s = (ERRORTOKEN, { s with done := E_TABSPACE, cur := s.inp }) ∧ ∀ U : Underflow, nextc U (f s).2 = (EOF, (f s).2)

def indentRaise (s : Tok) : Int × Tok := syntaxerror s "inconsistent use of tabs and spaces in indentation"
def indentStay (s : Tok) : Int × Tok := (ERRORTOKEN, { s with done := E_TABSPACE })
def indentError (s : Tok) : Int × Tok := (ERRORTOKEN, { s with done := E_ERROR, cur := s.inp })

def IndentLaw : Prop :=
  IndentIs indenterror ∧ (∀ g, IndentIs g → g = indenterror) ∧ ¬ IndentIs indentRaise ∧ ¬ IndentIs indentStay ∧ ¬ IndentIs indentError

theorem indentLaw_proven : IndentLaw := by
  refine ⟨fun s => ⟨rfl, fun U => ?_⟩, fun g h => funext fun s => (h s).1, ?_, ?_, ?_⟩
  · simp [indenterror, nextc, E_TABSPACE, E_OK]
  · intro h; exact absurd (congrArg (fun r => r.2.done) (h exLine).1) (by decide)
  · intro h; exact absurd (congrArg (fun r => r.2.cur) (h exLine).1) (by decide)
  · intro h; exact absurd (congrArg (fun r => r.2.done) (h exLine).1) (by decide)

/-! ### The two warnings -/

/-- The call of `PyErr_WarnExplicitObject` that both make. -/
def warnOf (s : Tok) (cat msg : String) : Warn := ⟨cat, msg, s.filename, s.lineno, s.module⟩

abbrev ParserWarnFn := Filter → Tok → String → String → Int × Tok

/-- `_PyTokenizer_parser_warn`: nothing with `report_warnings` off; else one warning on the current line. If the filter lets it pass the
result is 0. If it raises, the result is -1 and `done` is `E_ERROR`; an exception of the category, or of a subclass, is replaced by a
`SyntaxError` with the same message at the place that has been read, and any other stays. (`done` is `E_ERROR` already only after an
error, when the lexer has stopped; then the exception of the category is dropped.) -/
def ParserWarnIs (f : ParserWarnFn) : Prop := ∀ W s cat msg,
  let w := warnOf s cat msg
  let s1 := { s with warns := w :: s.warns }
  (s.reportWarnings = false → f W s cat msg = (0, s)) ∧
  (s.reportWarnings = true →
    (W s.warns w = none → f W s cat msg = (0, s1)) ∧
    ∀ e, W s.warns w = some e →
      (e.isA cat = false → f W s cat msg = (-1, { s1 with err := some e, done := E_ERROR })) ∧
      (e.isA cat = true → s.done ≠ E_ERROR → f W s cat msg = (-1, { s1 with err := some (errorAt s msg (-1) (-1)), done := E_ERROR })) ∧
      (e.isA cat = true → s.done = E_ERROR → f W s cat msg = (-1, { s1 with err := none })))

abbrev EscapeFn := Filter → Tok → Int → Int × Tok

/-- `_PyTokenizer_warn_invalid_escape_sequence`, for a character `c` that is ASCII, as a brace is. A raised `SyntaxWarning` becomes a
`SyntaxError` with a shorter message and the result is `ERRORTOKEN`; another exception gives -1 and leaves `done` alone. A `c` that is
negative as a `char` fails in `PyUnicode_FromFormat`. -/
def EscapeIs (f : EscapeFn) : Prop := ∀ W s c,
  (s.reportWarnings = false → f W s c = (0, s)) ∧
  (s.reportWarnings = true → toChar c < 0 → f W s c = (-1, { s with err := some charArgError })) ∧
  (s.reportWarnings = true → 0 ≤ toChar c →
    let w := warnOf s "SyntaxWarning" (escLong (toChar c))
    let s1 := { s with warns := w :: s.warns }
    (W s.warns w = none → f W s c = (0, s1)) ∧
    ∀ e, W s.warns w = some e →
      (e.isA "SyntaxWarning" = false → f W s c = (-1, { s1 with err := some e })) ∧
      (e.isA "SyntaxWarning" = true →
        f W s c = (ERRORTOKEN, reported { s1 with err := none } (errorAt s (escShort (toChar c)) (-1) (-1)))))

theorem parserWarn_is : ParserWarnIs parserWarn := by
  intro W s cat msg w s1
  refine ⟨fun h => by simp [parserWarn, h], fun h => ⟨fun hw => ?_, fun e he => ⟨fun hc => ?_, fun hc hd => ?_, fun hc hd => ?_⟩⟩⟩
  · have hw : W s.warns ⟨cat, msg, s.filename, s.lineno, s.module⟩ = none := hw
    simp [parserWarn, h, warnExplicit, hw, s1, w, warnOf]
  all_goals have he : W s.warns ⟨cat, msg, s.filename, s.lineno, s.module⟩ = some e := he
  · simp [parserWarn, h, warnExplicit, he, hc, s1, w, warnOf]
  · simp [parserWarn, h, warnExplicit, he, hc, syntaxerror, range_eq, reported, hd, s1, w, warnOf]; rfl
  · simp [parserWarn, h, warnExplicit, he, hc, syntaxerror, range_eq, reported, hd, s1, w, warnOf]

theorem escape_is : EscapeIs warnInvalidEscape := by
  intro W s c
  refine ⟨fun h => by simp [warnInvalidEscape, h], fun h hc => by simp [warnInvalidEscape, h, hc], fun h hc => ?_⟩
  intro w s1
  have hc' : ¬ toChar c < 0 := by omega
  refine ⟨fun hw => ?_, fun e he => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have hw : W s.warns ⟨"SyntaxWarning", escLong (toChar c), s.filename, s.lineno, s.module⟩ = none := hw
    simp [warnInvalidEscape, h, hc, warnExplicit, hw, s1, w, warnOf]
  all_goals have he : W s.warns ⟨"SyntaxWarning", escLong (toChar c), s.filename, s.lineno, s.module⟩ = some e := he
  · simp [warnInvalidEscape, h, hc, warnExplicit, he, hm, s1, w, warnOf]
  · simp only [warnInvalidEscape, h, hc', warnExplicit, he, hm, syntaxerror, range_eq, s1, w, warnOf, Option.any_some, ite_true,
      ite_false, Bool.not_true, Bool.false_eq_true]
    rfl

/-- Wrong: the warning goes on as an exception of its own class. -/
def pwRaw : ParserWarnFn := fun W s cat msg =>
  if !s.reportWarnings then (0, s) else
  let r := warnExplicit W s cat msg
  if r.1 then (-1, { r.2 with done := E_ERROR }) else (0, r.2)
/-- Wrong: every exception becomes a `SyntaxError`. -/
def pwAll : ParserWarnFn := fun W s cat msg =>
  if !s.reportWarnings then (0, s) else
  let r := warnExplicit W s cat msg
  if r.1 then (-1, (syntaxerror { r.2 with err := none } msg).2) else (0, r.2)
/-- Wrong: `report_warnings` is not asked. -/
def pwAlways : ParserWarnFn := fun W s cat msg => parserWarn W { s with reportWarnings := true } cat msg

def raiseAll (c : String) : Filter := fun _ _ => some ⟨[c], "", none⟩

/-- Wrong: a raised warning gives -1 as other exceptions do. -/
def escMinus : EscapeFn := fun W s c =>
  let r := warnInvalidEscape W s c
  if r.1 = ERRORTOKEN then (-1, r.2) else r
/-- Wrong: the exception of the filter stays. -/
def escRaw : EscapeFn := fun W s c =>
  if !s.reportWarnings then (0, s) else
  let r := warnExplicit W s "SyntaxWarning" (escLong (toChar c))
  if r.1 then (-1, r.2) else (0, r.2)
/-- Wrong: `done` is set for every exception, as `_PyTokenizer_parser_warn` does. -/
def escDone : EscapeFn := fun W s c =>
  let r := warnInvalidEscape W s c
  if r.1 = -1 then (-1, { r.2 with done := E_ERROR }) else r

def WarnLaw : Prop :=
  (ParserWarnIs parserWarn ∧ (∀ g, ParserWarnIs g → g = parserWarn) ∧ ¬ ParserWarnIs pwRaw ∧ ¬ ParserWarnIs pwAll ∧
    ¬ ParserWarnIs pwAlways) ∧
  (EscapeIs warnInvalidEscape ∧ (∀ g, EscapeIs g → g = warnInvalidEscape) ∧ ¬ EscapeIs escMinus ∧ ¬ EscapeIs escRaw ∧ ¬ EscapeIs escDone)

theorem warnLaw_proven : WarnLaw := by
  refine ⟨⟨parserWarn_is, ?_, ?_, ?_, ?_⟩, ⟨escape_is, ?_, ?_, ?_, ?_⟩⟩
  · intro g h
    funext W s cat msg
    have a := h W s cat msg
    have b := parserWarn_is W s cat msg
    by_cases hr : s.reportWarnings = true
    · cases hw : W s.warns (warnOf s cat msg) with
      | none => rw [(a.2 hr).1 hw, (b.2 hr).1 hw]
      | some e =>
        have a := (a.2 hr).2 e hw
        have b := (b.2 hr).2 e hw
        by_cases hc : e.isA cat = true
        · by_cases hd : s.done = E_ERROR
          · rw [a.2.2 hc hd, b.2.2 hc hd]
          · rw [a.2.1 hc hd, b.2.1 hc hd]
        · have hc : e.isA cat = false := by simpa using hc
          rw [a.1 hc, b.1 hc]
    · have hr : s.reportWarnings = false := by simpa using hr
      rw [a.1 hr, b.1 hr]
  · intro h
    have h := ((h (raiseAll "A") exLine "A" "").2 rfl).2 _ rfl
    exact absurd (congrArg (fun r => r.2.err.bind (·.loc) |>.isSome) (h.2.1 (by decide) (by decide))) (by decide)
  · intro h
    have h := ((h (raiseAll "B") exLine "A" "").2 rfl).2 _ rfl
    exact absurd (congrArg (fun r => r.2.err.bind (·.loc) |>.isSome) (h.1 (by decide))) (by decide)
  · intro h
    exact absurd (congrArg (fun r => r.2.warns.length) ((h (fun _ _ => none) { exLine with reportWarnings := false } "A" "").1 rfl)) (by decide)
  · intro g h
    funext W s c
    have a := h W s c
    have b := escape_is W s c
    by_cases hr : s.reportWarnings = true
    · by_cases h0 : toChar c < 0
      · rw [a.2.1 hr h0, b.2.1 hr h0]
      · have a := a.2.2 hr (by omega)
        have b := b.2.2 hr (by omega)
        cases hw : W s.warns (warnOf s "SyntaxWarning" (escLong (toChar c))) with
        | none => rw [a.1 hw, b.1 hw]
        | some e =>
          by_cases hc : e.isA "SyntaxWarning" = true
          · rw [(a.2 e hw).2 hc, (b.2 e hw).2 hc]
          · have hc : e.isA "SyntaxWarning" = false := by simpa using hc
            rw [(a.2 e hw).1 hc, (b.2 e hw).1 hc]
    · have hr : s.reportWarnings = false := by simpa using hr
      rw [a.1 hr, b.1 hr]
  · intro h
    have h := ((h (raiseAll "SyntaxWarning") exLine 123).2.2 rfl (by decide)).2 _ rfl
    exact absurd (congrArg (fun r => r.1) (h.2 (by decide))) (by decide)
  · intro h
    have h := ((h (raiseAll "SyntaxWarning") exLine 123).2.2 rfl (by decide)).2 _ rfl
    exact absurd (congrArg (fun r => r.1) (h.2 (by decide))) (by decide)
  · intro h
    have h := ((h (raiseAll "B") exLine 123).2.2 rfl (by decide)).2 _ rfl
    exact absurd (congrArg (fun r => r.2.done) (h.1 (by decide))) (by decide)

end PyLean.PyGrammar.Support
