import PyLean.PyGrammar.Support.IterLaw

/-! What `_get_col_offsets` and `tokenizeriter_next`, `Python/Python-tokenize.c:206-350`, do. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF utf8Decode utf8Encode)

/-! ### `_get_col_offsets` -/

abbrev ColFn := Iter → Option Nat → Option Nat → Nat → List Nat → Bool → Int → Int → Int → Int → Int × Int × Iter

/-- `_get_col_offsets(it, token, line_start, line, line_changed, lineno, end_lineno, &col, &end_col)`. A token without text leaves both
numbers. Else, for a token from `a` to `b`:
- the column is, on a line that has just been read, the number of characters of the line before `a`, which also gives the difference
  between bytes and characters; else the number of bytes before `a` less the difference that is kept;
- the end, for a token on one line, is the column and the characters from `a` to `b`, and the difference grows by the bytes less the
  characters of the token; else it is the number of characters of the last line of the token before `b`, and the difference grows by the
  bytes less the characters there. For `b` before `tok->line_start` the end and the difference stay.
An exception from counting stays set. Both line numbers are kept.
A token that starts before `line_start` leaves the column and what is known of its start: with an end before `tok->line_start` nothing is
counted, and with an end on another line the end is counted as above. A token on one line that starts before `line_start` and ends at
`tok->line_start` or after makes the C code read before the line, and is left out; one with a single pointer does not occur
(`Parser/lexer/state.c:119`). -/
def ColIs (f : ColFn) : Prop := ∀ it p line ch l el c0 e0,
  f it none none p line ch l el c0 e0 = (c0, e0, { it with lastLineno := l, lastEndLineno := el }) ∧
  ∀ a b,
    (a < p → b < it.tok.lineStart →
      f it (some a) (some b) p line ch l el c0 e0 = (c0, e0, { it with lastLineno := l, lastEndLineno := el })) ∧
    (a < p → it.tok.lineStart ≤ b → l ≠ el →
      let last := b - it.tok.lineStart
      let e := offsetRaw (cstr (it.tok.from it.tok.lineStart)) last
      f it (some a) (some b) p line ch l el c0 e0 = (c0, e, { it with diff := it.diff + (last - e), lastLineno := l, lastEndLineno := el })) ∧
    (p ≤ a →
    let first := if ch then offsetLine line 0 (a - p) else ((a - p : Nat) - it.diff, none)
    let d : Int := if ch then (a - p : Nat) - first.1 else it.diff
    let last := b - it.tok.lineStart
    let second := if l = el then offsetLine line (a - p) last else (offsetRaw (cstr (it.tok.from it.tok.lineStart)) last, none)
    (b < it.tok.lineStart → f it (some a) (some b) p line ch l el c0 e0 =
      (first.1, e0, { it with tok := { it.tok with err := first.2.or it.tok.err }, diff := d, lastLineno := l, lastEndLineno := el })) ∧
    (it.tok.lineStart ≤ b → f it (some a) (some b) p line ch l el c0 e0 =
      (first.1, if l = el then first.1 + second.1 else second.1,
        { it with tok := { it.tok with err := second.2.or (first.2.or it.tok.err) }
                  diff := d + ((if l = el then (b : Int) - a else last) - second.1), lastLineno := l, lastEndLineno := el })))

theorem col_is : ColIs colOffsets := by
  intro it p line ch l el c0 e0
  refine ⟨rfl, fun a b => ⟨fun hp hb => ?_, fun hp hb hl => ?_, fun hp => ?_⟩⟩
  · have hp' : ¬ a ≥ p := by omega
    have hb' : ¬ b ≥ it.tok.lineStart := by omega
    simp only [colOffsets, ite_eq_right hp', ite_eq_right hb']
  · have hp' : ¬ a ≥ p := by omega
    intro last e
    simp only [colOffsets, ite_eq_right hp', ge_iff_le, hb, ite_true, hl, ite_false]
    rfl
  intro first d last second
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · have hb' : ¬ b ≥ it.tok.lineStart := by omega
    cases ch with
    | true =>
      simp only [first, d, ite_true]
      rcases ho : offsetLine line 0 (a - p) with ⟨n, _ | e⟩ <;>
        simp only [colOffsets, ge_iff_le, hp, ite_true, ho, ite_eq_right hb', Option.or] <;> rfl
    | false =>
      simp only [first, d, colOffsets, ge_iff_le, hp, ite_true, Bool.false_eq_true, ite_false, ite_eq_right hb', Option.or]
  · by_cases hl : l = el
    · simp only [second, hl, ite_true]
      rcases hs : offsetLine line (a - p) last with ⟨m, _ | e'⟩ <;> cases ch with
      | true =>
        simp only [first, d, ite_true]
        rcases ho : offsetLine line 0 (a - p) with ⟨n, _ | e⟩ <;>
          simp only [colOffsets, ge_iff_le, hp, hb, ite_true, ho, show b - it.tok.lineStart = last from rfl, hs, Option.or, Option.getD_some] <;> rfl
      | false =>
        simp only [first, d, colOffsets, ge_iff_le, hp, hb, ite_true, Bool.false_eq_true, ite_false, show b - it.tok.lineStart = last from rfl,
          hs, Option.or, Option.getD_some] <;> rfl
    · simp only [second, hl, ite_false]
      cases ch with
      | true =>
        simp only [first, d, ite_true]
        rcases ho : offsetLine line 0 (a - p) with ⟨n, _ | e⟩ <;>
          simp only [colOffsets, ge_iff_le, hp, hb, ite_true, ho, hl, ite_false, Option.or] <;> rfl
      | false =>
        simp only [first, d, colOffsets, ge_iff_le, hp, hb, ite_true, Bool.false_eq_true, ite_false, hl, Option.or] <;> rfl

theorem startsBefore_width : ∀ (cs : List Nat) (i : Nat), i ≤ cs.length → startsBefore cs (width cs i) = i
  | [], i, h => by simp at h; subst h; rfl
  | c :: cs, 0, _ => by rw [width_zero, startsBefore_zero]
  | c :: cs, i + 1, h => by
    have hp := enc_pos c
    rw [width_succ, startsBefore_cons, ite_eq_left (by omega), Nat.add_sub_cancel_left,
      startsBefore_width cs i (by simpa using h)]; omega

theorem width_add : ∀ (cs : List Nat) (i k : Nat), i ≤ cs.length → width cs (i + k) = width cs i + width (cs.drop i) k
  | cs, 0, k, _ => by simp [width_zero]
  | [], i + 1, k, h => by simp at h
  | c :: cs, i + 1, k, h => by
    rw [show i + 1 + k = (i + k) + 1 by omega, width_succ, width_succ, width_add cs i k (by simpa using h), List.drop_succ_cons]; omega

theorem width_le (cs : List Nat) (i : Nat) (h : i ≤ cs.length) : width cs i ≤ (utf8Encode cs).length := by
  have := width_add cs i (cs.length - i) h
  rw [show i + (cs.length - i) = cs.length by omega] at this
  have h2 : width cs cs.length = (utf8Encode cs).length := by simp [width]
  omega

/-- What the arithmetic is for: a token on one line `cs`, from the first byte of character `i` to that of character `j`, is reported at the
columns `i` and `j`, if the line has just been read or the difference is that of the characters before the token. Then the difference is
that of the characters before `j`, so the next token on the line finds it right if only ASCII lies between. No exception is set. -/
def Characters (f : ColFn) : Prop := ∀ it p cs ch l c0 e0 i j, (∀ c ∈ cs, Scalar c) → i ≤ j → j ≤ cs.length → it.tok.lineStart = p →
  (ch = false → it.diff = (width cs i : Int) - i) →
  f it (some (p + width cs i)) (some (p + width cs j)) p cs ch l l c0 e0 =
    ((i : Int), (j : Int), { it with diff := (width cs j : Int) - j, lastLineno := l, lastEndLineno := l })

theorem characters : Characters colOffsets := by
  intro it p cs ch l c0 e0 i j hc hij hj hp hd
  subst hp
  have hm : width cs i ≤ width cs j := by
    have := width_add cs i (j - i) (by omega); rw [show i + (j - i) = j by omega] at this; omega
  have h := ((col_is it it.tok.lineStart cs ch l l c0 e0).2 (it.tok.lineStart + width cs i) (it.tok.lineStart + width cs j)).2.2 (by omega) |>.2 (by omega)
  have o1 : offsetLine cs 0 (width cs i) = ((i : Int), none) := by
    have := (offsetLine_is cs hc (width cs i) (width_le cs i (by omega))).1 0 (by omega)
    rw [width_zero, List.drop_zero, Nat.sub_zero, startsBefore_width cs i (by omega)] at this; exact this
  have o2 : offsetLine cs (width cs i) (width cs j) = (((j - i : Nat) : Int), none) := by
    have := (offsetLine_is cs hc (width cs j) (width_le cs j hj)).1 i (by omega)
    have hw := width_add cs i (j - i) (by omega)
    rw [show i + (j - i) = j by omega] at hw
    rw [show width cs j - width cs i = width (cs.drop i) (j - i) by omega, startsBefore_width _ _ (by simp; omega)] at this
    exact this
  rw [h]
  simp only [Nat.add_sub_cancel_left, o1, o2, ite_true, Option.none_or]
  cases ch with
  | true =>
    simp only [ite_true, Option.none_or]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show (i : Int) + ((j - i : Nat) : Int) = j; omega
    · exact congrArg (fun z => ({ it with diff := z, lastLineno := l, lastEndLineno := l } : Iter))
        (show ((width cs i : Nat) : Int) - i + (((it.tok.lineStart + width cs j : Nat) : Int) - ((it.tok.lineStart + width cs i : Nat) : Int) - ((j - i : Nat) : Int)) =
          (width cs j : Int) - j by omega)
  | false =>
    have hd := hd rfl
    simp only [Bool.false_eq_true, ite_false, Option.none_or, hd]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show ((width cs i : Int)) - ((width cs i : Int) - i) = i; omega
    · show ((width cs i : Int)) - ((width cs i : Int) - i) + ((j - i : Nat) : Int) = j; omega
    · exact congrArg (fun z => ({ it with diff := z, lastLineno := l, lastEndLineno := l } : Iter))
        (show ((width cs i : Nat) : Int) - i + (((it.tok.lineStart + width cs j : Nat) : Int) - ((it.tok.lineStart + width cs i : Nat) : Int) - ((j - i : Nat) : Int)) =
          (width cs j : Int) - j by omega)

/-- Wrong: columns in bytes. -/
def colBytes : ColFn := fun it start stop p _ _ l el c0 e0 =>
  (match start with | some a => (a - p : Nat) | none => c0, match stop with | some b => (b - it.tok.lineStart : Nat) | none => e0,
    { it with lastLineno := l, lastEndLineno := el })
/-- Wrong: the difference is not carried over to the next token. -/
def colForget : ColFn := fun it start stop p line ch l el c0 e0 =>
  let r := colOffsets it start stop p line ch l el c0 e0
  (r.1, r.2.1, { r.2.2 with diff := 0 })
/-- Wrong: the end of a token of many lines counts from its start. -/
def colFlat : ColFn := fun it start stop p line ch l _ c0 e0 => colOffsets it start stop p line ch l l c0 e0
/-- Wrong: a token that starts before `line_start` gets a column too, without the check of :212. -/
def colAny : ColFn := fun it start stop p line ch l el c0 e0 =>
  let r := colOffsets it start stop p line ch l el c0 e0
  match start with
  | some a => if a < p then ((a : Int) - p - it.diff, r.2) else r
  | none => r
/-- Wrong: a kept line counts as new. -/
def colNew : ColFn := fun it start stop p line _ l el c0 e0 => colOffsets it start stop p line true l el c0 e0

def ColLaw : Prop :=
  ColIs colOffsets ∧
  (∀ g, ColIs g → ∀ it start stop p line ch l el c0 e0, (start = none ↔ stop = none) →
    (∀ a b, start = some a → stop = some b → p ≤ a ∨ b < it.tok.lineStart ∨ l ≠ el) →
    g it start stop p line ch l el c0 e0 = colOffsets it start stop p line ch l el c0 e0) ∧
  Characters colOffsets ∧ ¬ ColIs colBytes ∧ ¬ ColIs colForget ∧ ¬ ColIs colFlat ∧ ¬ ColIs colNew ∧ ¬ ColIs colAny ∧ ¬ Characters colBytes ∧ ¬ Characters colForget

theorem colLaw_proven : ColLaw := by
  refine ⟨col_is, fun g h it start stop p line ch l el c0 e0 hn hp => ?_, characters, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a := h it p line ch l el c0 e0
    have b := col_is it p line ch l el c0 e0
    cases start with
    | none => rw [hn.1 rfl]; exact a.1.trans b.1.symm
    | some x => cases stop with
      | none => exact absurd (hn.2 rfl) (by simp)
      | some y =>
        have a := a.2 x y
        have b := b.2 x y
        by_cases hx : x < p
        · by_cases hb : y < it.tok.lineStart
          · exact (a.1 hx hb).trans (b.1 hx hb).symm
          · have hl : l ≠ el := (hp x y rfl rfl).resolve_left (by omega) |>.resolve_left hb
            exact (a.2.1 hx (Nat.le_of_not_lt hb) hl).trans (b.2.1 hx (Nat.le_of_not_lt hb) hl).symm
        have a := a.2.2 (Nat.le_of_not_lt hx)
        have b := b.2.2 (Nat.le_of_not_lt hx)
        by_cases hb : y < it.tok.lineStart
        · exact (a.1 hb).trans (b.1 hb).symm
        · exact (a.2 (Nat.le_of_not_lt hb)).trans (b.2 (Nat.le_of_not_lt hb)).symm
  · have h := ((h {} 0 [233] true 1 1 0 0).2 0 2).2.2 (by decide) |>.2 (by decide)
    exact absurd (congrArg (·.2.1) h) (by decide)
  · have h := ((h {} 0 [233] true 1 1 0 0).2 0 2).2.2 (by decide) |>.2 (by decide)
    exact absurd (congrArg (·.2.2.diff) h) (by decide)
  · have h := ((h { tok := { mem := [97, 97, 10, 97], lineStart := 3 } } 0 [97, 97, 97] true 1 2 0 0).2 2 4).2.2 (by decide) |>.2 (by decide)
    exact absurd (congrArg (·.2.1) h) (by decide)
  · have h := ((h { diff := 1 } 0 [97, 97] false 1 1 0 0).2 1 1).2.2 (by decide) |>.2 (by decide)
    exact absurd (congrArg (·.1) h) (by decide)
  · have h := ((h { tok := { lineStart := 2 } } 2 [97] false 1 1 5 5).2 0 1).1 (by decide) (by decide)
    exact absurd (congrArg (·.1) h) (by decide)
  · have h := h {} 0 [233] true 1 0 0 0 1 (by simp [Scalar, isSurrogate]) (by decide) (by decide) rfl (by simp)
    exact absurd (congrArg (·.2.1) h) (by decide)
  · have h := h {} 0 [233] true 1 0 0 0 1 (by simp [Scalar, isSurrogate]) (by decide) (by decide) rfl (by simp)
    exact absurd (congrArg (·.2.2.diff) h) (by decide)

/-! ### `tokenizeriter_next` -/

abbrev NextFn := Get → ProgramText → Iter → Option Item × Iter

/-- `it->done` after a call that saw a token of this type: `ENDMARKER` ends the iterator. -/
def Iter.after (it : Iter) (type : Int) : Iter := { it with done := decide (type = 0) || it.done }

/-- `tokenizeriter_next(it)`, for every result of `_PyTokenizer_Get`; `q` is the iterator after it.
- `ERRORTOKEN`: no item; the exception that is set stays, and if there is none `_tokenizer_error` sets one.
- An iterator that is done: no item and `StopIteration` `EOF`, whatever the token is.
- A token whose text is not UTF-8: no item and the `UnicodeDecodeError`.
- Else an item, with the text of the token, empty if it has none. Its line is empty with `extra_tokens` for the tokens at the end
  (`ENDMARKER`, and `DEDENT` at `E_EOF`), else that of `_get_current_line`, from `multi_line_start` for a string and `line_start` for
  others, without a newline that the tokenizer added. It starts on `first_lineno` for a string, else on `lineno`, and ends on `lineno`; the
  columns are those of `_get_col_offsets`, from -1 and -1.
- With `extra_tokens`: every operator is `OP`; the tokens at the end are at column 0 of the next line; `NEWLINE` is one column longer, and
  its text is `\n`, or `\r\n` after a carriage return, unless the newline was added; `NL` for an added newline has no text.
After `ENDMARKER`, `it->done` is 1. -/
def NextIs (f : NextFn) : Prop := ∀ get prog it type start stop tok, get it.tok = (type, start, stop, tok) →
  let q := { it with tok := tok }
  (type = 67 → (tok.err ≠ none → f get prog it = (none, q)) ∧ (tok.err = none → f get prog it = (none, (tokenizerError prog q).2))) ∧
  (type ≠ 67 → it.done = true →
    f get prog it = (none, { q with done := true, tok := { tok with err := some (excOf "StopIteration" "EOF" none) } })) ∧
  (type ≠ 67 → it.done = false → ∀ text,
    ((start = none ∨ stop = none) → text = .ok []) → (∀ a b, start = some a → stop = some b → text = decodeStrict (tok.bytes a (b - a))) →
    (∀ e, text = .error e → f get prog it = (none, Iter.after { q with tok := { tok with err := some e } } type)) ∧
    ∀ str, text = .ok str →
      let atEnd := type = 0 ∨ (type = 6 ∧ tok.done = 11)
      let string := type ∈ [3, 60, 63]
      let p := if string then tok.multiLineStart else tok.lineStart
      let size : Int := (tok.inp : Int) - p
      ∀ line ch q', (if tok.extra = true ∧ atEnd then (some [], true, q)
          else currentLine q p (if 1 ≤ size ∧ tok.implicitNewline = true then size - 1 else size) true) = (line, ch, q') →
        (line = none → f get prog it = (none, Iter.after q' type)) ∧
        ∀ text', line = some text' →
          let first := if string then tok.firstLineno else tok.lineno
          ∀ col ecol r, colOffsets q' start stop p text' ch first tok.lineno (-1) (-1) = (col, ecol, r) →
            (tok.extra = false → f get prog it = (some ⟨type, str, first, col, tok.lineno, ecol, text'⟩, Iter.after r type)) ∧
            (tok.extra = true →
              let newline := if tok.at (tok.start.getD 0) = 13 then [13, 10] else [10]
              let str := if type = 4 ∧ tok.implicitNewline = false then newline else if type = 66 ∧ tok.implicitNewline = true then [] else str
              let type' := if 6 < type ∧ type < 55 then 55 else type
              f get prog it = (some (if atEnd then ⟨type', str, first + 1, 0, first + 1, 0, text'⟩
                else ⟨type', str, first, col, tok.lineno, if type = 4 then ecol + 1 else ecol, text'⟩), Iter.after r type)))

theorem exit_eq (r : Option Item) (type : Int) (it : Iter) : exitNext r type it = (r, Iter.after it type) := by
  by_cases h : type = 0
  · simp only [exitNext, Iter.after, h, ite_true, decide_true, Bool.true_or]
  · simp only [exitNext, Iter.after, h, ite_false, decide_false, Bool.false_or]

theorem string_iff (type : Int) : isStringLit type = true ↔ type ∈ [3, 60, 63] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  simp only [isStringLit, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  exact Iff.rfl

theorem current_tok (it : Iter) (p : Nat) (size : Int) (ch : Bool) : (currentLine it p size ch).2.2.tok = it.tok := by
  unfold currentLine; split <;> rfl

/-- Counting changes nothing of the tokenizer but the exception. -/
theorem col_tok (it : Iter) (start stop : Option Nat) (p : Nat) (line : List Nat) (ch : Bool) (l el c e : Int) :
    ∃ x, (colOffsets it start stop p line ch l el c e).2.2.tok = { it.tok with err := x } := by
  have note : ∀ (i : Iter) (x : Option Exn) (y : Option Exn), i.tok = { it.tok with err := x } →
      ∃ z, (match y with | some e => { i with tok := { i.tok with err := some e } } | none => i : Iter).tok = { it.tok with err := z } := by
    intro i x y h
    cases y with
    | none => exact ⟨x, h⟩
    | some y => exact ⟨some y, by simp only [h]⟩
  unfold colOffsets
  extract_lets nt r byteOffset col it1 q it2
  have h1 : ∃ x, it1.tok = { it.tok with err := x } := by
    simp only [it1, r]
    cases start with
    | none => exact ⟨it.tok.err, rfl⟩
    | some a =>
      simp only
      split
      · split
        · exact note it it.tok.err (offsetLine line 0 (a - p)).2 rfl
        · exact ⟨it.tok.err, rfl⟩
      · exact ⟨it.tok.err, rfl⟩
  obtain ⟨x, h1⟩ := h1
  show ∃ x, q.2.tok = _
  simp only [q]
  cases stop with
  | none => exact ⟨x, h1⟩
  | some b =>
    simp only
    split
    · split
      · exact note it1 x _ h1
      · exact ⟨x, h1⟩
    · exact ⟨x, h1⟩

theorem adjust_eq (t : Tok) (e : Option Exn) (atEnd : Prop) [Decidable atEnd] (type : Int) (str line : List Nat) (l c el ec : Int)
    (h : atEnd → type = 0 ∨ type = 6) :
    adjustItem { t with err := e } (decide atEnd) ⟨type, str, l, c, el, ec, line⟩ =
      let newline := if t.at (t.start.getD 0) = 13 then [13, 10] else [10]
      let str := if type = 4 ∧ t.implicitNewline = false then newline else if type = 66 ∧ t.implicitNewline = true then [] else str
      let type' := if 6 < type ∧ type < 55 then 55 else type
      if atEnd then ⟨type', str, l + 1, 0, l + 1, 0, line⟩ else ⟨type', str, l, c, el, if type = 4 then ec + 1 else ec, line⟩ := by
  have ha : ({ t with err := e } : Tok).at = t.at := rfl
  by_cases hE : atEnd
  · rcases h hE with rfl | rfl <;> simp [adjustItem, hE]
  · by_cases h4 : type = 4
    · subst h4
      cases hi : t.implicitNewline <;> simp [adjustItem, hE, hi, Tok.at] <;> split <;> simp
    · by_cases h66 : type = 66
      · subst h66
        cases hi : t.implicitNewline <;> simp [adjustItem, hE, hi]
      · by_cases hop : 6 < type ∧ type < 55
        · simp [adjustItem, hE, h4, h66, hop]
        · have : ¬ ((decide (type > 6) && decide (type < 55)) = true) := by simpa using hop
          simp only [adjustItem, hE, h4, h66, hop, decide_false, Bool.false_eq_true, ite_false, false_and, ite_eq_right this]

/-- The rest of the body, after the line is known. -/
def finishItem (q : Iter) (type : Int) (start stop : Option Nat) (str : List Nat) (atEnd : Prop) [Decidable atEnd] (string : Prop)
    [Decidable string] (l : Option (List Nat) × Bool × Iter) : Option Item × Iter :=
  match l.1 with
  | none => (none, Iter.after l.2.2 type)
  | some line =>
    let first := if string then l.2.2.tok.firstLineno else l.2.2.tok.lineno
    let c := colOffsets l.2.2 start stop (if string then q.tok.multiLineStart else q.tok.lineStart) line l.2.1 first l.2.2.tok.lineno (-1) (-1)
    let v : Item := ⟨type, str, first, c.1, l.2.2.tok.lineno, c.2.1, line⟩
    let v := if c.2.2.tok.extra then adjustItem c.2.2.tok (decide atEnd) v else v
    (some v, Iter.after c.2.2 v.type)

theorem next_finish (q : Iter) (type : Int) (start stop : Option Nat) (str : List Nat) :
    let atEnd := type = 0 ∨ (type = 6 ∧ q.tok.done = 11)
    let p := if type ∈ [3, 60, 63] then q.tok.multiLineStart else q.tok.lineStart
    let size : Int := (q.tok.inp : Int) - p
    nextItem q type start stop str = finishItem q type start stop str atEnd (type ∈ [3, 60, 63])
      (if q.tok.extra = true ∧ atEnd then (some [], true, q)
        else currentLine q p (if 1 ≤ size ∧ q.tok.implicitNewline = true then size - 1 else size) true) := by
  intro atEnd p size
  have h1 : (decide (type = 0) || (decide (type = 6) && decide (q.tok.done = E_EOF))) = decide atEnd := by
    simp [atEnd, show E_EOF = 11 from rfl]
  have h2 : ∀ (a b : Nat), (if isStringLit type = true then a else b) = if type ∈ [3, 60, 63] then a else b := fun a b => by
    by_cases h : type ∈ [3, 60, 63]
    · rw [ite_eq_left h, ite_eq_left ((string_iff type).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun k => h ((string_iff type).1 k)]
  have h3 : ∀ (a b : Int), (if isStringLit type = true then a else b) = if type ∈ [3, 60, 63] then a else b := fun a b => by
    by_cases h : type ∈ [3, 60, 63]
    · rw [ite_eq_left h, ite_eq_left ((string_iff type).2 h)]
    · rw [ite_eq_right h, ite_eq_right fun k => h ((string_iff type).1 k)]
  have h4 : ∀ (x y : Option (List Nat) × Bool × Iter), (if (q.tok.extra && decide atEnd) = true then x else y) =
      if q.tok.extra = true ∧ atEnd then x else y := fun x y => by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h5 : (if (decide (size ≥ 1) && q.tok.implicitNewline) = true then size - 1 else size) =
      if 1 ≤ size ∧ q.tok.implicitNewline = true then size - 1 else size := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  unfold nextItem finishItem
  dsimp only
  rw [h1, h2, h4, h5]
  simp only [exit_eq, h3]
  rfl

def tailNext (q : Iter) (type : Int) (start stop : Option Nat) : Except Exn (List Nat) → Option Item × Iter
  | .error e => (none, Iter.after { q with tok := { q.tok with err := some e } } type)
  | .ok str => nextItem q type start stop str

theorem next_is : NextIs iterNext := by
  intro get prog it type start stop tok hg q
  refine ⟨fun h => ⟨fun he => ?_, fun he => ?_⟩, fun h hd => ?_, fun h hd text h0 h1 => ⟨fun e he => ?_, fun str hs => ?_⟩⟩
  · subst h
    simp only [iterNext, hg, show (67 : Int) = ERRORTOKEN from rfl, ite_true]
    rw [ite_eq_right he]; rfl
  · subst h
    simp only [iterNext, hg, show (67 : Int) = ERRORTOKEN from rfl, ite_true]
    rw [ite_eq_left he]; rfl
  · have h' : ¬ type = ERRORTOKEN := h
    simp only [iterNext, hg, h', ite_false, hd, Bool.true_or, ite_true, exit_eq, Iter.after, Bool.or_true]
    rfl
  all_goals
    have h' : ¬ type = ERRORTOKEN := h
    have ht : tokenText tok start stop = text := by
      cases start with
      | none => exact (h0 (.inl rfl)).symm
      | some a => cases stop with
        | none => exact (h0 (.inr rfl)).symm
        | some b => exact (h1 a b rfl rfl).symm
    have hnd : ¬ it.done = true := by rw [hd]; decide
    have hb : iterNext get prog it = tailNext q type start stop (tokenText tok start stop) := by
      simp only [iterNext, hg, h', ite_false, Bool.or_eq_true, eq_false hnd, decide_false, or_false, Bool.false_eq_true, exit_eq]
      cases tokenText tok start stop <;> rfl
    rw [hb, ht]
  · rw [he]; rfl
  · rw [hs, show tailNext q type start stop (.ok str) = nextItem q type start stop str from rfl]
    intro atEnd string p size line ch q' hl
    have hf := next_finish q type start stop str
    dsimp only at hf
    rw [show (if q.tok.extra = true ∧ (type = 0 ∨ (type = 6 ∧ q.tok.done = 11)) then _ else _) = (line, ch, q') from hl] at hf
    have hq : q'.tok = tok := by
      have : (line, ch, q').2.2.tok = tok := by
        rw [← hl]; split
        · rfl
        · exact current_tok _ _ _ _
      exact this
    refine ⟨fun hn => ?_, fun text' hl' => ?_⟩
    · subst hn; exact hf
    · subst hl'
      intro first col ecol r hc
      have hf : nextItem q type start stop str = (some (if r.tok.extra then adjustItem r.tok (decide atEnd) ⟨type, str, first, col, tok.lineno, ecol, text'⟩
          else ⟨type, str, first, col, tok.lineno, ecol, text'⟩),
          Iter.after r (if r.tok.extra then adjustItem r.tok (decide atEnd) ⟨type, str, first, col, tok.lineno, ecol, text'⟩
          else ⟨type, str, first, col, tok.lineno, ecol, text'⟩).type) := by
        rw [hf]
        simp only [finishItem, hq]
        rw [show colOffsets q' start stop _ text' ch _ tok.lineno (-1) (-1) = (col, ecol, r) from hc]
      obtain ⟨x, hx⟩ : ∃ x, r.tok = { tok with err := x } := by
        obtain ⟨x, hx⟩ := col_tok q' start stop p text' ch first tok.lineno (-1) (-1)
        rw [hc, hq] at hx; exact ⟨x, hx⟩
      have hre : r.tok.extra = tok.extra := by rw [hx]
      refine ⟨fun hX => ?_, fun hX => ?_⟩
      · rw [hf, hre]
        simp only [show tok.extra = false from hX, Bool.false_eq_true, ite_false]
      · intro newline str' type'
        have ha := adjust_eq tok x atEnd type str text' first col tok.lineno ecol (fun k => k.imp id And.left)
        rw [hf, hre]
        simp only [show tok.extra = true from hX, ite_true]
        rw [hx, ha]
        have hz : type' = 0 ↔ type = 0 := by
          simp only [type']; split <;> omega
        by_cases hE : atEnd
        · simp only [hE, ite_true, Iter.after]
          exact Prod.ext rfl (by simp only [show decide ((if 6 < type ∧ type < 55 then 55 else type) = 0) = decide (type = 0) from decide_eq_decide.2 hz])
        · simp only [hE, ite_false, Iter.after]
          exact Prod.ext rfl (by simp only [show decide ((if 6 < type ∧ type < 55 then 55 else type) = 0) = decide (type = 0) from decide_eq_decide.2 hz])

theorem next_unique (g : NextFn) (h : NextIs g) : g = iterNext := by
  funext get prog it
  rcases hg : get it.tok with ⟨type, start, stop, tok⟩
  have a := h get prog it type start stop tok hg
  have b := next_is get prog it type start stop tok hg
  by_cases ht : type = 67
  · by_cases he : tok.err = none
    · exact ((a.1 ht).2 he).trans ((b.1 ht).2 he).symm
    · exact ((a.1 ht).1 he).trans ((b.1 ht).1 he).symm
  · cases hd : it.done with
    | true => exact (a.2.1 ht hd).trans (b.2.1 ht hd).symm
    | false =>
      obtain ⟨text, h0, h1⟩ : ∃ text : Except Exn (List Nat), ((start = none ∨ stop = none) → text = .ok []) ∧
          (∀ a b, start = some a → stop = some b → text = decodeStrict (tok.bytes a (b - a))) := by
        cases start with
        | none => exact ⟨.ok [], fun _ => rfl, by simp⟩
        | some x => cases stop with
          | none => exact ⟨.ok [], fun _ => rfl, by simp⟩
          | some y => exact ⟨_, by simp, by rintro _ _ ⟨⟩ ⟨⟩; rfl⟩
      have a := a.2.2 ht hd text h0 h1
      have b := b.2.2 ht hd text h0 h1
      cases text with
      | error e => exact (a.1 e rfl).trans (b.1 e rfl).symm
      | ok str =>
        have a := a.2 str rfl
        have b := b.2 str rfl
        dsimp only at a b
        obtain ⟨line, ch, q', hl⟩ : ∃ line ch q', (if tok.extra = true ∧ (type = 0 ∨ type = 6 ∧ tok.done = 11) then (some [], true, { it with tok := tok })
            else currentLine { it with tok := tok } (if type ∈ [3, 60, 63] then tok.multiLineStart else tok.lineStart)
              (if 1 ≤ (tok.inp : Int) - (if type ∈ [3, 60, 63] then tok.multiLineStart else tok.lineStart : Nat) ∧ tok.implicitNewline = true then
                (tok.inp : Int) - (if type ∈ [3, 60, 63] then tok.multiLineStart else tok.lineStart : Nat) - 1
                else (tok.inp : Int) - (if type ∈ [3, 60, 63] then tok.multiLineStart else tok.lineStart : Nat)) true) = (line, ch, q') :=
          ⟨_, _, _, rfl⟩
        have a := a _ _ _ hl
        have b := b _ _ _ hl
        cases line with
        | none => exact (a.1 rfl).trans (b.1 rfl).symm
        | some text' =>
          have a := a.2 text' rfl _ _ _ rfl
          have b := b.2 text' rfl _ _ _ rfl
          cases hx : tok.extra with
          | false => exact (a.1 hx).trans (b.1 hx).symm
          | true => exact (a.2 hx).trans (b.2 hx).symm

/-- Wrong: `ENDMARKER` does not end the iterator. -/
def nextOn : NextFn := fun get prog it => let r := iterNext get prog it; (r.1, { r.2 with done := it.done })
/-- Wrong: operators keep their own types. -/
def nextExact : NextFn := fun get prog it =>
  let r := iterNext get prog it
  (r.1.map fun v => { v with type := (get it.tok).1 }, r.2)
/-- Wrong: a newline that the tokenizer added is shown. -/
def nextAdded : NextFn := fun get prog it => iterNext (fun t => let g := get t; (g.1, g.2.1, g.2.2.1, { g.2.2.2 with implicitNewline := false })) prog it
/-- Wrong: an iterator that is done goes on. -/
def nextDone : NextFn := fun get prog it => iterNext get prog { it with done := false }
/-- Wrong: a string of many lines starts where it ends. -/
def nextLast : NextFn := fun get prog it =>
  let r := iterNext get prog it
  (r.1.map fun v => { v with lineno := v.endLineno }, r.2)

def NextLaw : Prop :=
  NextIs iterNext ∧ (∀ g, NextIs g → g = iterNext) ∧ ¬ NextIs nextOn ∧ ¬ NextIs nextExact ∧ ¬ NextIs nextAdded ∧ ¬ NextIs nextDone ∧
  ¬ NextIs nextLast

theorem nextLaw_proven : NextLaw := by
  let np : ProgramText := fun _ _ => none
  refine ⟨next_is, next_unique, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := congrFun (congrFun (congrFun (next_unique _ h) fun t => (0, none, none, t)) np) {}
    exact absurd (congrArg (·.2.done) h) (by decide)
  · have h := congrFun (congrFun (congrFun (next_unique _ h) fun t => (7, none, none, t)) np) { lastLineno := 1, tok := { extra := true } }
    exact absurd (congrArg (fun r => r.1.map (·.type)) h) (by decide)
  · have h := congrFun (congrFun (congrFun (next_unique _ h) fun t => (4, none, none, t)) np) { lastLineno := 1, tok := { extra := true, implicitNewline := true } }
    exact absurd (congrArg (fun r => r.1.map (·.str)) h) (by decide)
  · have h := congrFun (congrFun (congrFun (next_unique _ h) fun t => (1, none, none, t)) np) { lastLineno := 1, done := true }
    exact absurd (congrArg (fun r => r.1.isSome) h) (by decide)
  · have h := congrFun (congrFun (congrFun (next_unique _ h) fun t => (3, none, none, t)) np) { tok := { lineno := 1 } }
    exact absurd (congrArg (fun r => r.1.map (·.lineno)) h) (by decide)

end PyLean.PyGrammar.Support
