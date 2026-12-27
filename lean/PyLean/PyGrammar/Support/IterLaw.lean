import PyLean.PyGrammar.Support.Iter
import PyLean.PyGrammar.Support.OffsetLaw

/-! What the functions of `Python/Python-tokenize.c` do. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF utf8Decode utf8Encode)

/-! ### `tokenizeriter_new_impl` -/

abbrev IterNewFn := Nat → (Option (List Nat) → Bool → Bool → Except Exn Tok) → Bool → Option (List Nat) → Except Exn Iter

/-- `tokenizeriter_new_impl(type, readline, extra_tokens, encoding)`: `MemoryError` if one of the two objects cannot be made. Else
`_PyTokenizer_FromReadline(readline, encoding, 1, 1)` is called, whose exception comes out; its state gets the file name `<string>`, and
`tok_extra_tokens` if `extra_tokens` is true. The iterator is not done, has no line kept, and its numbers are 0. -/
def IterNewIs (f : IterNewFn) : Prop := ∀ room make extra enc,
  (room < 2 → f room make extra enc = .error noMemory) ∧
  (2 ≤ room → (∀ e, make enc true true = .error e → f room make extra enc = .error e) ∧
    ∀ t, make enc true true = .ok t → f room make extra enc = .ok
      { tok := { t with filename := some (ofS "<string>"), extra := extra || t.extra }, done := false, lastLine := none, lastLineno := 0,
        lastEndLineno := 0, diff := 0 })

theorem iterNew_is : IterNewIs iterNew := by
  intro room make extra enc
  refine ⟨fun h => ?_, fun h => ⟨fun e he => ?_, fun t ht => ?_⟩⟩
  · by_cases h1 : room < 1 <;> simp only [iterNew, h1, h, ite_true, ite_false]
  all_goals
    have h1 : ¬ room < 1 := by omega
    have h2 : ¬ room < 2 := by omega
  · simp only [iterNew, h1, h2, ite_false, he]
  · simp only [iterNew, h1, h2, ite_false, ht]
    cases extra <;> rfl

/-- Wrong: `tok_extra_tokens` always. -/
def iterExtra : IterNewFn := fun room make _ enc => iterNew room make true enc
/-- Wrong: the encoding is not passed on. -/
def iterNoEnc : IterNewFn := fun room make extra _ => iterNew room make extra none
/-- Wrong: carriage returns are not kept. -/
def iterCr : IterNewFn := fun room make extra enc => iterNew room (fun e x _ => make e x false) extra enc
/-- Wrong: the state has no file name. -/
def iterNoFile : IterNewFn := fun room make extra enc =>
  (iterNew room make extra enc).map fun it => { it with tok := { it.tok with filename := none } }

def okI {α : Type} : Except Exn α → Option α
  | .ok x => some x
  | .error _ => none

def IterNewLaw : Prop :=
  IterNewIs iterNew ∧ (∀ g, IterNewIs g → g = iterNew) ∧ ¬ IterNewIs iterExtra ∧ ¬ IterNewIs iterNoEnc ∧ ¬ IterNewIs iterCr ∧ ¬ IterNewIs iterNoFile

theorem iterNewLaw_proven : IterNewLaw := by
  refine ⟨iterNew_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext room make extra enc
    have a := h room make extra enc
    have b := iterNew_is room make extra enc
    by_cases hr : room < 2
    · exact (a.1 hr).trans (b.1 hr).symm
    · have a := a.2 (Nat.le_of_not_lt hr)
      have b := b.2 (Nat.le_of_not_lt hr)
      cases hm : make enc true true with
      | error e => exact (a.1 e hm).trans (b.1 e hm).symm
      | ok t => exact (a.2 t hm).trans (b.2 t hm).symm
  · have h := (h 2 (fun _ _ _ => .ok {}) false none).2 (by decide) |>.2 _ rfl
    exact absurd (congrArg (fun r => (okI r).map (·.tok.extra)) h) (by decide)
  · have h := (h 2 (fun e _ _ => .ok { encoding := e }) false (some [])).2 (by decide) |>.2 _ rfl
    exact absurd (congrArg (fun r => (okI r).map (·.tok.encoding)) h) (by decide)
  · have h := (h 2 (fun _ _ c => .ok { contLine := c }) false none).2 (by decide) |>.2 _ rfl
    exact absurd (congrArg (fun r => (okI r).map (·.tok.contLine)) h) (by decide)
  · have h := (h 2 (fun _ _ _ => .ok {}) false none).2 (by decide) |>.2 _ rfl
    exact absurd (congrArg (fun r => (okI r).map (·.tok.filename)) h) (by decide)

/-! ### `_tokenizer_error` -/

/-- The class and the text for each value of `tok->done` that reports a line. -/
def errorTable : List (Nat × String × String) := [
  (13, "SyntaxError", "invalid token"),
  (18, "TabError", "inconsistent use of tabs and spaces in indentation"),
  (20, "IndentationError", "too many levels of indentation"),
  (21, "IndentationError", "unindent does not match any outer indentation level"),
  (25, "SyntaxError", "unexpected character after line continuation character")]

abbrev ErrFn := ProgramText → Iter → Int × Iter

/-- `_tokenizer_error(it)`. An exception that is set stays, with -1. Else, with `tok->done` at
- `E_EOF`: -1 and `SyntaxError` `unexpected EOF in multi-line statement` on this line, at the number of bytes in the buffer, as a C `int`;
  its text is that of the file with this name, if there is one, and its end is on the same line without a column;
- `E_INTR`: -1 and `KeyboardInterrupt`; `E_NOMEM`: -1 and `MemoryError`;
- anything else with an empty buffer, as an error of `readline` or of the codec leaves it: -1 and `MemoryError`;
- anything else: the class and text of the table, else `SyntaxError` `unknown tokenization error`, with this line number, the text of the
  buffer without the last newline, decoded with `replace`, and the column after it in characters, the newline counted; no end. This gives
  0, although an exception is set, and only the exception is changed. If the column cannot be found, -1 and that exception.
The last byte is taken off whatever it is; it is a newline (the `assert` in the source). -/
def ErrIs (f : ErrFn) : Prop := ∀ prog it,
  let t := it.tok
  let set (e : Exn) : Iter := { it with tok := { t with err := some e } }
  (t.err ≠ none → f prog it = (-1, it)) ∧
  (t.err = none →
    (t.done = 11 →
      let col := toInt32 ((t.inp : Int) - t.buf)
      f prog it = (-1, set (excOf "SyntaxError" "unexpected EOF in multi-line statement" (some ⟨t.filename, some t.lineno,
        if t.inp < t.buf then some 0 else if col < 0 then none else some col, prog t.filename t.lineno,
        if t.lineno < 0 then none else some t.lineno, none⟩)))) ∧
    (t.done = 12 → f prog it = (-1, set (excOf "KeyboardInterrupt" "" none))) ∧
    (t.done = 15 → f prog it = (-1, set noMemory)) ∧
    (t.done ∉ [11, 12, 15] → t.inp ≤ t.buf → f prog it = (-1, set noMemory)) ∧
    (t.done ∉ [11, 12, 15] → t.buf < t.inp → ∀ cls msg,
      (t.done, cls, msg) ∈ errorTable ∨ ((∀ x ∈ errorTable, x.1 ≠ t.done) ∧ cls = "SyntaxError" ∧ msg = "unknown tokenization error") →
      let line := utf8Decode (t.bytes t.buf (t.inp - t.buf - 1))
      let col := offsetStr line (t.inp - t.buf)
      (col.1 ≠ -1 → f prog it = (0, set (excOf cls msg (some ⟨t.filename, some t.lineno, some col.1, some line, none, none⟩)))) ∧
      (col.1 = -1 → f prog it = (-1, { it with tok := { t with err := col.2 } }))))

theorem err_is : ErrIs tokenizerError := by
  intro prog it t set
  refine ⟨fun h => ?_, fun h => ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_, fun hd hb => ?_, fun hd hb cls msg hc => ?_⟩⟩
  · have : it.tok.err.isSome = true := by cases he : it.tok.err with | none => exact absurd he h | some _ => rfl
    simp only [tokenizerError, this, ite_true]
  all_goals
    have he : it.tok.err.isSome = false := by rw [show it.tok.err = none from h]; rfl
  · simp only [t] at hd
    simp only [tokenizerError, he, eq_true hd, Bool.false_eq_true, ite_false, ite_true, eq_false (show ¬ it.tok.done = 13 by omega)]
    have h1 : (if (if (it.tok.inp : Int) - it.tok.buf < 0 then (0 : Int) else toInt32 ((it.tok.inp : Int) - it.tok.buf)) ≥ 0 then
        some (if (it.tok.inp : Int) - it.tok.buf < 0 then (0 : Int) else toInt32 ((it.tok.inp : Int) - it.tok.buf)) else none) =
        if it.tok.inp < it.tok.buf then some 0 else if toInt32 ((it.tok.inp : Int) - it.tok.buf) < 0 then none
          else some (toInt32 ((it.tok.inp : Int) - it.tok.buf)) := by
      by_cases k : it.tok.inp < it.tok.buf
      · rw [ite_eq_left (show (it.tok.inp : Int) - it.tok.buf < 0 by omega), ite_eq_left k, ite_eq_left (by omega)]
      · rw [ite_eq_right (show ¬ (it.tok.inp : Int) - it.tok.buf < 0 by omega), ite_eq_right k]
        by_cases k2 : toInt32 ((it.tok.inp : Int) - it.tok.buf) < 0
        · rw [ite_eq_left k2, ite_eq_right (by omega)]
        · rw [ite_eq_right k2, ite_eq_left (by omega)]
    have h2 : (if it.tok.lineno ≥ 0 then some it.tok.lineno else none) = if it.tok.lineno < 0 then none else some it.tok.lineno := by
      by_cases k : it.tok.lineno < 0
      · rw [ite_eq_left k, ite_eq_right (by omega)]
      · rw [ite_eq_right k, ite_eq_left (by omega)]
    rw [h1, h2]
  · simp only [t] at hd
    simp only [tokenizerError, he, eq_true hd, Bool.false_eq_true, ite_false, ite_true, eq_false (show ¬ it.tok.done = 13 by omega), eq_false (show ¬ it.tok.done = 11 by omega), eq_false (show ¬ it.tok.done = 21 by omega)]
    rfl
  · simp only [t] at hd
    simp only [tokenizerError, he, eq_true hd, Bool.false_eq_true, ite_false, ite_true, eq_false (show ¬ it.tok.done = 13 by omega), eq_false (show ¬ it.tok.done = 11 by omega),
      eq_false (show ¬ it.tok.done = 21 by omega), eq_false (show ¬ it.tok.done = 12 by omega)]
    rfl
  · simp only [t, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hb
    obtain ⟨d1, d2, d3⟩ := hd
    simp only [tokenizerError, he, eq_false d1, eq_false d2, eq_false d3, eq_true (show (it.tok.inp : Int) - it.tok.buf - 1 < 0 by omega),
      Bool.false_eq_true, ite_false, ite_true, ite_self]
    rfl
  · intro line col
    simp only [t] at hb
    have hs : ¬ (it.tok.inp : Int) - it.tok.buf - 1 < 0 := by omega
    simp only [t, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
    obtain ⟨d1, d2, d3⟩ := hd
    have s1 : ((it.tok.inp : Int) - it.tok.buf - 1).toNat = it.tok.inp - it.tok.buf - 1 := by omega
    have s2 : ((it.tok.inp : Int) - it.tok.buf).toNat = it.tok.inp - it.tok.buf := by omega
    have key : tokenizerError prog it = if col.1 = -1 then (-1, { it with tok := { t with err := col.2 } }) else
        (0, set (excOf cls msg (some ⟨t.filename, some t.lineno, some col.1, some line, none, none⟩))) := by
      rcases hc with hc | ⟨hc, rfl, rfl⟩
      · simp only [errorTable, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, t] at hc
        rcases hc with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;>
          (simp only [tokenizerError, he, eq_false hs, Bool.false_eq_true, ite_false, s1, s2]
           repeat first | rw [ite_eq_right (show ¬ it.tok.done = _ by omega)] | rw [ite_eq_left k])
      · have k13 : ¬ it.tok.done = 13 := fun k => hc _ (.head _) k.symm
        have k18 : ¬ it.tok.done = 18 := fun k => hc _ (.tail _ (.head _)) k.symm
        have k20 : ¬ it.tok.done = 20 := fun k => hc _ (.tail _ (.tail _ (.head _))) k.symm
        have k21 : ¬ it.tok.done = 21 := fun k => hc _ (.tail _ (.tail _ (.tail _ (.head _)))) k.symm
        have k25 : ¬ it.tok.done = 25 := fun k => hc _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) k.symm
        simp only [tokenizerError, he, hs, d1, d2, d3, k13, k18, k20, k21, k25, Bool.false_eq_true, ite_false, s1, s2]; rfl
    exact ⟨fun k => by rw [key, ite_eq_right k], fun k => by rw [key, ite_eq_left k]⟩

/-- Wrong: every error of the indentation is an `IndentationError`. -/
def errTab : ErrFn := fun prog it => tokenizerError prog { it with tok := { it.tok with done := if it.tok.done = 18 then 20 else it.tok.done } }
/-- Wrong: an exception that is set is lost. -/
def errLose : ErrFn := fun prog it => tokenizerError prog { it with tok := { it.tok with err := none } }
/-- Wrong: the column of the error is in bytes. -/
def errBytes : ErrFn := fun prog it =>
  let r := tokenizerError prog it
  (r.1, { r.2 with tok := { r.2.tok with err := r.2.tok.err.map fun e =>
    { e with loc := e.loc.map fun l => { l with col := some ((it.tok.inp : Int) - it.tok.buf) } } } })
/-- Wrong: an empty buffer is an empty line. -/
def errEmpty : ErrFn := fun prog it =>
  if it.tok.inp ≤ it.tok.buf then
    let r := tokenizerError prog { it with tok := { it.tok with mem := [10], buf := 0, inp := 1 } }
    (r.1, { it with tok := { it.tok with err := r.2.tok.err } })
  else tokenizerError prog it
/-- Wrong: the newline is part of the text. -/
def errNl : ErrFn := fun prog it =>
  let r := tokenizerError prog it
  (r.1, { r.2 with tok := { r.2.tok with err := r.2.tok.err.map fun e =>
    { e with loc := e.loc.map fun l => { l with text := l.text.map (· ++ [10]) } } } })

def ErrLaw : Prop :=
  ErrIs tokenizerError ∧
  (∀ g, ErrIs g → g = tokenizerError) ∧
  ¬ ErrIs errTab ∧ ¬ ErrIs errLose ∧ ¬ ErrIs errBytes ∧ ¬ ErrIs errNl ∧ ¬ ErrIs errEmpty

theorem errLaw_proven : ErrLaw := by
  refine ⟨err_is, fun g h => funext fun prog => funext fun it => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a := h prog it
    have b := err_is prog it
    by_cases he : it.tok.err = none
    · have a := a.2 he
      have b := b.2 he
      by_cases h1 : it.tok.done = 11
      · exact (a.1 h1).trans (b.1 h1).symm
      · by_cases h2 : it.tok.done = 12
        · exact (a.2.1 h2).trans (b.2.1 h2).symm
        · by_cases h3 : it.tok.done = 15
          · exact (a.2.2.1 h3).trans (b.2.2.1 h3).symm
          · have hd : it.tok.done ∉ [11, 12, 15] := by simp [h1, h2, h3]
            by_cases hb : it.tok.buf < it.tok.inp
            case neg => exact (a.2.2.2.1 hd (Nat.le_of_not_lt hb)).trans (b.2.2.2.1 hd (Nat.le_of_not_lt hb)).symm
            have hx : ∃ cls msg, (it.tok.done, cls, msg) ∈ errorTable ∨
                ((∀ x ∈ errorTable, x.1 ≠ it.tok.done) ∧ cls = "SyntaxError" ∧ msg = "unknown tokenization error") := by
              by_cases k : ∃ x ∈ errorTable, x.1 = it.tok.done
              · obtain ⟨⟨d, c, m⟩, hx, hd⟩ := k
                exact ⟨c, m, .inl (by rw [← hd]; exact hx)⟩
              · exact ⟨_, _, .inr ⟨fun x hx hd => k ⟨x, hx, hd⟩, rfl, rfl⟩⟩
            obtain ⟨cls, msg, hx⟩ := hx
            have a := a.2.2.2.2 hd hb cls msg hx
            have b := b.2.2.2.2 hd hb cls msg hx
            by_cases hc : (offsetStr (utf8Decode (it.tok.bytes it.tok.buf (it.tok.inp - it.tok.buf - 1))) (it.tok.inp - it.tok.buf)).1 = -1
            · exact (a.2 hc).trans (b.2 hc).symm
            · exact (a.1 hc).trans (b.1 hc).symm
    · exact (a.1 he).trans (b.1 he).symm
  · have h := ((h (fun _ _ => none) { tok := { mem := [10], inp := 1, done := 18 } }).2 rfl).2.2.2.2 (by decide) (by decide) _ _
      (.inl (.tail _ (.head _)))
    exact absurd (congrArg (fun r => r.2.tok.err.map (·.msg)) (h.1 (by decide))) (by decide)
  · have h := (h (fun _ _ => none) { tok := { done := 12, err := some noMemory } }).1 (by decide)
    exact absurd (congrArg (fun r => r.2.tok.err) h) (by decide)
  · have h := ((h (fun _ _ => none) { tok := { mem := [195, 169, 10], inp := 3, done := 13 } }).2 rfl).2.2.2.2 (by decide) (by decide) _ _
      (.inl (.head _))
    exact absurd (congrArg (fun r => r.2.tok.err.map fun e => e.loc.map (·.col)) (h.1 (by decide))) (by decide)
  · have h := ((h (fun _ _ => none) { tok := { mem := [97, 10], inp := 2, done := 13 } }).2 rfl).2.2.2.2 (by decide) (by decide) _ _
      (.inl (.head _))
    exact absurd (congrArg (fun r => r.2.tok.err.map fun e => e.loc.map (·.text)) (h.1 (by decide))) (by decide)
  · have h := ((h (fun _ _ => none) { tok := { done := 22 } }).2 rfl).2.2.2.1 (by decide) (by decide)
    exact absurd (congrArg (·.1) h) (by decide)

/-! ### `_get_current_line` -/

abbrev LineOfFn := Iter → Nat → Int → Bool → Option (List Nat) × Bool × Iter

/-- `_get_current_line(it, line_start, size, &line_changed)`: if the tokenizer is on another line than that of the last token, the text of
`size` bytes at `line_start`, decoded with `replace`; it is kept, and the difference between bytes and characters starts at 0 again;
`line_changed` stays. Else the line that was kept, `line_changed` is 0, and nothing else changes. -/
def CurrentIs (f : LineOfFn) : Prop := ∀ it p size ch,
  (it.tok.lineno ≠ it.lastLineno →
    let line := utf8Decode (it.tok.bytes p size.toNat)
    f it p size ch = (some line, ch, { it with lastLine := some line, diff := 0 })) ∧
  (it.tok.lineno = it.lastLineno → f it p size ch = (it.lastLine, false, it))

theorem current_is : CurrentIs currentLine := by
  intro it p size ch
  exact ⟨fun h => by simp only [currentLine]; rw [ite_eq_left h], fun h => by simp only [currentLine]; rw [ite_eq_right fun k => k h]⟩

/-- Wrong: nothing is kept. -/
def curAlways : LineOfFn := fun it p size ch =>
  (some (utf8Decode (it.tok.bytes p size.toNat)), ch, { it with lastLine := some (utf8Decode (it.tok.bytes p size.toNat)), diff := 0 })
/-- Wrong: the difference is carried over to the next line. -/
def curDiff : LineOfFn := fun it p size ch => let r := currentLine it p size ch; (r.1, r.2.1, { r.2.2 with diff := it.diff })
/-- Wrong: a line that was kept counts as changed. -/
def curFlag : LineOfFn := fun it p size ch => let r := currentLine it p size ch; (r.1, ch, r.2.2)

def CurrentLaw : Prop :=
  CurrentIs currentLine ∧ (∀ g, CurrentIs g → g = currentLine) ∧ ¬ CurrentIs curAlways ∧ ¬ CurrentIs curDiff ∧ ¬ CurrentIs curFlag

theorem currentLaw_proven : CurrentLaw := by
  refine ⟨current_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext it p size ch
    by_cases hl : it.tok.lineno = it.lastLineno
    · exact ((h it p size ch).2 hl).trans ((current_is it p size ch).2 hl).symm
    · exact ((h it p size ch).1 hl).trans ((current_is it p size ch).1 hl).symm
  · exact absurd (congrArg (·.1) ((h { lastLine := some [1] } 0 0 true).2 rfl)) (by decide)
  · exact absurd (congrArg (·.2.2.diff) ((h { lastLineno := 1, diff := 3 } 0 0 true).1 (by decide))) (by decide)
  · exact absurd (congrArg (·.2.1) ((h {} 0 0 true).2 rfl)) (by decide)

end PyLean.PyGrammar.Support
