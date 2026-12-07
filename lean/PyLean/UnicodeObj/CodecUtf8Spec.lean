import PyLean.UnicodeObj.ObjectUtf8Props
import PyLean.UnicodeObj.CodecWideDec

/-!
The UTF-8 encoding form of The Unicode Standard, §3.9, as tables, independent of the code in
Objects/stringlib/codecs.h.

* `specUtf8` is Table 3-6, the bit distribution of a code point over one to four bytes.
* `table37` is Table 3-7, the well-formed byte sequences, one row per line of the table, each
  byte given by its allowed range.
* `maxSubpart` is the length of the maximal subpart of an ill-formed subsequence (D93b): the
  longest prefix of what follows that is still the start of some row of Table 3-7.

`bad8` says what a decoder that follows the "U+FFFD substitution of maximal subparts" practice
(§3.9, after D93b) must report at the first ill-formed position: an invalid start byte when no
row starts with that byte, otherwise the maximal subpart, as an invalid continuation if a byte
follows it, and as an unexpected end of data if the input ends inside it.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- Table 3-7, Well-Formed UTF-8 Byte Sequences: the range of each byte, row by row. -/
def table37 : List (List (Nat × Nat)) :=
  [[(0x00, 0x7F)],
   [(0xC2, 0xDF), (0x80, 0xBF)],
   [(0xE0, 0xE0), (0xA0, 0xBF), (0x80, 0xBF)],
   [(0xE1, 0xEC), (0x80, 0xBF), (0x80, 0xBF)],
   [(0xED, 0xED), (0x80, 0x9F), (0x80, 0xBF)],
   [(0xEE, 0xEF), (0x80, 0xBF), (0x80, 0xBF)],
   [(0xF0, 0xF0), (0x90, 0xBF), (0x80, 0xBF), (0x80, 0xBF)],
   [(0xF1, 0xF3), (0x80, 0xBF), (0x80, 0xBF), (0x80, 0xBF)],
   [(0xF4, 0xF4), (0x80, 0x8F), (0x80, 0xBF), (0x80, 0xBF)]]

/-- `l` is a prefix of a sequence that the row allows. -/
def inRow : List (Nat × Nat) → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | (lo, hi) :: r, b :: t => decide (lo ≤ b) && decide (b ≤ hi) && inRow r t

/-- `l` is the start of some well-formed sequence. -/
def wfPrefix (l : List Nat) : Bool := table37.any fun row => inRow row l

/-- `l` is one well-formed sequence. -/
def wfSeq (l : List Nat) : Bool := table37.any fun row => row.length == l.length && inRow row l

/-- The length of the maximal subpart at the head of `r` (D93b), 0 when no row starts with the
first byte. Only meaningful when no prefix of `r` is a whole sequence. -/
def maxSubpart (r : List Nat) : Nat :=
  if 3 ≤ r.length ∧ wfPrefix (r.take 3) = true then 3
  else if 2 ≤ r.length ∧ wfPrefix (r.take 2) = true then 2
  else if 1 ≤ r.length ∧ wfPrefix (r.take 1) = true then 1
  else 0

/-- What the decoder reports when `r` follows the well-formed prefix: nothing (`none`, it stops
there), or an error with its reason and length. `final = false` is `codecs.utf_8_decode(b, errors,
False)`: an incomplete sequence at the end is left for the next call, and so is `ED` followed by
one byte in `A0..BF` (the start of an encoded surrogate, kept back for `surrogatepass`,
unicodeobject.c:5228-5234). -/
def bad8 (final : Bool) (r : List Nat) : Option (String × Nat) :=
  if r = [] then none
  else if maxSubpart r = 0 then some ("invalid start byte", 1)
  else if !final ∧ r.length = 2 ∧ r.headD 0 = 0xED ∧ 0xA0 ≤ r.getD 1 0 ∧ r.getD 1 0 ≤ 0xBF then none
  else if maxSubpart r < r.length then some ("invalid continuation byte", maxSubpart r)
  else if final then some ("unexpected end of data", maxSubpart r)
  else none

/-- Table 3-6, UTF-8 Bit Distribution: `0xxxxxxx`; `110yyyyy 10xxxxxx`;
`1110zzzz 10yyyyyy 10xxxxxx`; `11110uuu 10uuzzzz 10yyyyyy 10xxxxxx`. -/
def specUtf8 (c : Nat) : List Nat :=
  if c < 2 ^ 7 then [c]
  else if c < 2 ^ 11 then [0b11000000 + c / 2 ^ 6, 0b10000000 + c % 2 ^ 6]
  else if c < 2 ^ 16 then
    [0b11100000 + c / 2 ^ 12, 0b10000000 + c / 2 ^ 6 % 2 ^ 6, 0b10000000 + c % 2 ^ 6]
  else
    [0b11110000 + c / 2 ^ 18, 0b10000000 + c / 2 ^ 12 % 2 ^ 6, 0b10000000 + c / 2 ^ 6 % 2 ^ 6,
      0b10000000 + c % 2 ^ 6]

/-! ## Table 3-7 in arithmetic form -/

theorem wfPrefix1 (a : Nat) : wfPrefix [a] = true ↔ a ≤ 0x7F ∨ (0xC2 ≤ a ∧ a ≤ 0xF4) := by
  simp only [wfPrefix, table37, inRow, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> omega

/-- The low end of the second byte's range in Table 3-7, by the first byte. -/
def lo2 (a : Nat) : Nat := if a = 0xE0 then 0xA0 else if a = 0xF0 then 0x90 else 0x80

/-- The high end of the second byte's range in Table 3-7, by the first byte. -/
def hi2 (a : Nat) : Nat := if a = 0xED then 0x9F else if a = 0xF4 then 0x8F else 0xBF

theorem wfPrefix2 (a b : Nat) : wfPrefix [a, b] = true ↔
    0xC2 ≤ a ∧ a ≤ 0xF4 ∧ lo2 a ≤ b ∧ b ≤ hi2 a := by
  simp only [wfPrefix, table37, inRow, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
    Bool.and_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    false_or]
  unfold lo2 hi2
  constructor
  · intro h
    (repeat' split) <;> omega
  · intro ⟨h1, h2, h3, h4⟩
    (repeat' split at h3) <;> (repeat' split at h4) <;> by_cases r1 : a ≤ 0xDF <;> by_cases r2 : a ≤ 0xEC <;> by_cases r3 : a ≤ 0xEF <;> by_cases r4 : a ≤ 0xF3
    all_goals repeat' (first | (apply Or.inl; omega) | apply Or.inr)
    all_goals omega

theorem wfPrefix3 (a b c : Nat) : wfPrefix [a, b, c] = true ↔
    0xE0 ≤ a ∧ a ≤ 0xF4 ∧ lo2 a ≤ b ∧ b ≤ hi2 a ∧ 0x80 ≤ c ∧ c ≤ 0xBF := by
  simp only [wfPrefix, table37, inRow, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
    Bool.and_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
    false_or]
  unfold lo2 hi2
  constructor
  · intro h
    (repeat' split) <;> omega
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    (repeat' split at h3) <;> (repeat' split at h4) <;> by_cases r1 : a ≤ 0xDF <;> by_cases r2 : a ≤ 0xEC <;> by_cases r3 : a ≤ 0xEF <;> by_cases r4 : a ≤ 0xF3
    all_goals repeat' (first | (apply Or.inl; omega) | apply Or.inr)
    all_goals omega

theorem wfSeq_shape (l : List Nat) (h : wfSeq l = true) :
    (∃ a, l = [a] ∧ a ≤ 0x7F) ∨
    (∃ a b, l = [a, b] ∧ 0xC2 ≤ a ∧ a ≤ 0xDF ∧ 0x80 ≤ b ∧ b ≤ 0xBF) ∨
    (∃ a b c, l = [a, b, c] ∧ 0xE0 ≤ a ∧ a ≤ 0xEF ∧ lo2 a ≤ b ∧ b ≤ hi2 a ∧ 0x80 ≤ c ∧ c ≤ 0xBF) ∨
    (∃ a b c d, l = [a, b, c, d] ∧ 0xF0 ≤ a ∧ a ≤ 0xF4 ∧ lo2 a ≤ b ∧ b ≤ hi2 a ∧ 0x80 ≤ c ∧
      c ≤ 0xBF ∧ 0x80 ≤ d ∧ d ≤ 0xBF) := by
  unfold lo2 hi2
  match l, h with
  | [a], h =>
    simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at h
    left; exact ⟨a, rfl, by omega⟩
  | [a, b], h =>
    simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at h
    right; left; exact ⟨a, b, rfl, by omega⟩
  | [a, b, c], h =>
    simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at h
    right; right; left
    refine ⟨a, b, c, rfl, ?_⟩
    (repeat' split) <;> omega
  | [a, b, c, d], h =>
    simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false] at h
    right; right; right
    refine ⟨a, b, c, d, rfl, ?_⟩
    (repeat' split) <;> omega
  | [], h => simp [wfSeq, table37] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => simp [wfSeq, table37] at h

theorem inRow_take : ∀ (row : List (Nat × Nat)) (l : List Nat) (k : Nat),
    inRow row l = true → inRow row (l.take k) = true
  | _, [], _, _ => by simp [inRow]
  | [], _ :: _, _, h => by simp [inRow] at h
  | (lo, hi) :: r, b :: t, 0, _ => by simp [inRow]
  | (lo, hi) :: r, b :: t, k + 1, h => by
    simp only [inRow, Bool.and_eq_true] at h
    simp only [List.take_succ_cons, inRow, Bool.and_eq_true]
    exact ⟨h.1, inRow_take r t k h.2⟩

theorem wfPrefix_take {l : List Nat} (k : Nat) (h : wfPrefix l = true) : wfPrefix (l.take k) = true := by
  simp only [wfPrefix, List.any_eq_true] at *
  obtain ⟨row, hr, hin⟩ := h
  exact ⟨row, hr, inRow_take row l k hin⟩

theorem wfSeq_prefix {l : List Nat} (h : wfSeq l = true) : wfPrefix l = true := by
  simp only [wfSeq, wfPrefix, List.any_eq_true, Bool.and_eq_true] at *
  obtain ⟨row, hr, _, hin⟩ := h
  exact ⟨row, hr, hin⟩

/-! ## The maximal subpart, by cases -/

theorem take_take_le {l : List Nat} {j k : Nat} (h : j ≤ k) : (l.take k).take j = l.take j := by
  rw [List.take_take]; congr 1; omega

theorem maxSubpart_zero {r : List Nat} (h : wfPrefix (r.take 1) = false) : maxSubpart r = 0 := by
  have h2 : wfPrefix (r.take 2) = false := by
    cases e : wfPrefix (r.take 2)
    · rfl
    · have := wfPrefix_take 1 e; rw [take_take_le (by omega)] at this; rw [this] at h; cases h
  have h3 : wfPrefix (r.take 3) = false := by
    cases e : wfPrefix (r.take 3)
    · rfl
    · have := wfPrefix_take 1 e; rw [take_take_le (by omega)] at this; rw [this] at h; cases h
  simp [maxSubpart, h, h2, h3]

theorem maxSubpart_zero' {a : Nat} {t : List Nat} (h : ¬ (a ≤ 0x7F ∨ (0xC2 ≤ a ∧ a ≤ 0xF4))) :
    maxSubpart (a :: t) = 0 := by
  apply maxSubpart_zero
  have e : (a :: t).take 1 = [a] := rfl
  rw [e, Bool.eq_false_iff, ne_eq, wfPrefix1]
  exact h

theorem maxSubpart_one {r : List Nat} (h1 : wfPrefix (r.take 1) = true) (hl : 1 ≤ r.length)
    (h : wfPrefix (r.take 2) = false ∨ r.length < 2) : maxSubpart r = 1 := by
  have h3 : wfPrefix (r.take 3) = false ∨ r.length < 3 := by
    rcases h with h | h
    · left
      cases e : wfPrefix (r.take 3)
      · rfl
      · have := wfPrefix_take 2 e; rw [take_take_le (by omega)] at this; rw [this] at h; cases h
    · right; omega
  unfold maxSubpart
  rw [if_neg (by rcases h3 with h3 | h3 <;> simp [h3] <;> omega),
    if_neg (by rcases h with h | h <;> simp [h] <;> omega), if_pos ⟨hl, h1⟩]

theorem maxSubpart_two {r : List Nat} (h2 : wfPrefix (r.take 2) = true) (hl : 2 ≤ r.length)
    (h : wfPrefix (r.take 3) = false ∨ r.length < 3) : maxSubpart r = 2 := by
  unfold maxSubpart
  rw [if_neg (by rcases h with h | h <;> simp [h] <;> omega), if_pos ⟨hl, h2⟩]

theorem maxSubpart_three {r : List Nat} (h3 : wfPrefix (r.take 3) = true) (hl : 3 ≤ r.length) :
    maxSubpart r = 3 := by
  unfold maxSubpart
  rw [if_pos ⟨hl, h3⟩]

theorem lohi_of {a b : Nat} (h1 : lo2 a ≤ b) (h2 : b ≤ hi2 a) :
    0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xE0 → 0xA0 ≤ b) ∧ (a = 0xF0 → 0x90 ≤ b) ∧
    (a = 0xED → b ≤ 0x9F) ∧ (a = 0xF4 → b ≤ 0x8F) := by
  unfold lo2 at h1; unfold hi2 at h2
  (repeat' split at h1) <;> (repeat' split at h2) <;> omega

theorem lohi_to {a b : Nat} (h : 0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xE0 → 0xA0 ≤ b) ∧
    (a = 0xF0 → 0x90 ≤ b) ∧ (a = 0xED → b ≤ 0x9F) ∧ (a = 0xF4 → b ≤ 0x8F)) :
    lo2 a ≤ b ∧ b ≤ hi2 a := by
  unfold lo2 hi2
  constructor <;> (repeat' split) <;> omega

/-! ## `utf8_decode` (codecs.h:22-252, `utf8Step`) against the tables -/

/-- A whole sequence of Table 3-7 at the head is read as one character of that length. -/
theorem step_of_wfSeq {l : List Nat} (h : wfSeq l = true) (t : List Nat) :
    ∃ c, utf8Step (l ++ t) = .char c l.length := by
  rcases wfSeq_shape l h with ⟨a, rfl, h1⟩ | ⟨a, b, rfl, h1, h2, h3, h4⟩ |
    ⟨a, b, c, rfl, h1, h2, h3, h4, h5, h6⟩ | ⟨a, b, c, d, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · refine ⟨a, ?_⟩
    simp only [List.cons_append, List.nil_append, utf8Step, List.length_cons, List.length_nil]
    rw [if_pos (by omega)]
  · simp only [List.cons_append, List.nil_append, utf8Step, step2, List.length_cons,
      List.length_nil]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    simp only [isCont, show 0x80 ≤ b by omega, show b < 0xC0 by omega, decide_true, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, if_false]
    exact ⟨_, rfl⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lohi_of h3 h4
    simp only [List.cons_append, List.nil_append, utf8Step, step3, List.length_cons,
      List.length_nil]
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [isCont, show 0x80 ≤ b by omega, show b < 0xC0 by omega, show 0x80 ≤ c by omega,
      show c < 0xC0 by omega, decide_true, Bool.and_true, Bool.not_true, Bool.false_eq_true,
      if_false]
    rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    exact ⟨_, rfl⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := lohi_of h3 h4
    simp only [List.cons_append, List.nil_append, utf8Step, step4, List.length_cons,
      List.length_nil]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp only [isCont, show 0x80 ≤ b by omega, show b < 0xC0 by omega, show 0x80 ≤ c by omega,
      show c < 0xC0 by omega, show 0x80 ≤ d by omega, show d < 0xC0 by omega, decide_true,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [if_neg (by simp; omega), if_neg (by simp; omega)]
    exact ⟨_, rfl⟩

/-- A character read by `utf8_decode` is a scalar value, and the bytes it took are its Table 3-6
encoding. -/
theorem step_char_spec {r : List Nat} {c n : Nat} (hv : Bytes.Valid r)
    (h : utf8Step r = .char c n) :
    (c ≤ maxUnicode ∧ isSurrogate c = false) ∧ r.take n = specUtf8 c := by
  match r, hv, h with
  | [], _, h => simp [utf8Step] at h
  | [a], hv, h =>
    have ha := hv a (by simp)
    simp only [utf8Step] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain ⟨h1, h2⟩ := U8.char.inj h; subst h1 h2))
    simp [specUtf8, isSurrogate, maxUnicode]
    omega
  | [a, b], hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    simp only [utf8Step, step2] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain ⟨h1, h2⟩ := U8.char.inj h; subst h1 h2))
    all_goals simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at *
    all_goals simp only [specUtf8, isSurrogate, maxUnicode, List.take, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    all_goals (repeat' split) <;> simp only [List.cons.injEq, and_true, Nat.reducePow, List.take_succ_cons, List.take_zero, decide_eq_false_iff_not, Bool.and_eq_false_iff, true_and, and_self] <;> omega
  | [a, b, c'], hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c' (by simp)
    simp only [utf8Step, step2, step3] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain ⟨h1, h2⟩ := U8.char.inj h; subst h1 h2))
    all_goals simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *
    all_goals simp only [specUtf8, isSurrogate, maxUnicode, List.take, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    all_goals (repeat' split) <;> simp only [List.cons.injEq, and_true, Nat.reducePow, List.take_succ_cons, List.take_zero, decide_eq_false_iff_not, Bool.and_eq_false_iff, true_and, and_self] <;> omega
  | a :: b :: c' :: d :: t, hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c' (by simp)
    have hd := hv d (by simp)
    simp only [utf8Step, step2, step3, step4] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain ⟨h1, h2⟩ := U8.char.inj h; subst h1 h2))
    all_goals simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *
    all_goals simp only [specUtf8, isSurrogate, maxUnicode, List.take, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    all_goals (repeat' split) <;> simp only [List.cons.injEq, and_true, Nat.reducePow, List.take_succ_cons, List.take_zero, decide_eq_false_iff_not, Bool.and_eq_false_iff, true_and, and_self] <;> omega


/-- `wfPrefix2` with the second byte's range as implications, the form `omega` works with. -/
theorem wfPrefix2' (a b : Nat) : wfPrefix [a, b] = true ↔
    0xC2 ≤ a ∧ a ≤ 0xF4 ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xE0 → 0xA0 ≤ b) ∧ (a = 0xF0 → 0x90 ≤ b) ∧
    (a = 0xED → b ≤ 0x9F) ∧ (a = 0xF4 → b ≤ 0x8F) := by
  rw [wfPrefix2]
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    have := lohi_of h3 h4
    omega
  · intro ⟨h1, h2, h3⟩
    have := lohi_to h3
    omega

theorem wfPrefix3' (a b c : Nat) : wfPrefix [a, b, c] = true ↔
    0xE0 ≤ a ∧ a ≤ 0xF4 ∧ 0x80 ≤ b ∧ b ≤ 0xBF ∧ (a = 0xE0 → 0xA0 ≤ b) ∧ (a = 0xF0 → 0x90 ≤ b) ∧
    (a = 0xED → b ≤ 0x9F) ∧ (a = 0xF4 → b ≤ 0x8F) ∧ 0x80 ≤ c ∧ c ≤ 0xBF := by
  rw [wfPrefix3]
  constructor
  · intro ⟨h1, h2, h3, h4, h5, h6⟩
    have := lohi_of h3 h4
    omega
  · intro ⟨h1, h2, h3⟩
    have := lohi_to (a := a) (b := b) (by omega)
    omega

/-- An error of `utf8_decode` against Table 3-7: `invalid start byte` (1) where no row starts with
the byte, and otherwise an error of length `k - 1` that is the maximal subpart, followed by a byte. -/
theorem step_err_spec {r : List Nat} {k : Nat} (hv : Bytes.Valid r) (h : utf8Step r = .err k) :
    (k = 1 ∧ maxSubpart r = 0) ∨ (2 ≤ k ∧ maxSubpart r = k - 1 ∧ k - 1 < r.length) := by
  match r, hv, h with
  | [], _, h => simp [utf8Step] at h
  | [a], hv, h =>
    have ha := hv a (by simp)
    simp only [utf8Step] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain rfl := U8.err.inj h))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals (first
      | (left; exact ⟨by first | trivial | omega, maxSubpart_zero' (by omega)⟩)
      | (right; refine ⟨by first | trivial | omega, ?_, by simp⟩))
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | [a, b], hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    simp only [utf8Step, step2] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain rfl := U8.err.inj h))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals (first
      | (left; exact ⟨by first | trivial | omega, maxSubpart_zero' (by omega)⟩)
      | (right; refine ⟨by first | trivial | omega, ?_, by simp⟩))
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | [a, b, c], hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    simp only [utf8Step, step2, step3] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain rfl := U8.err.inj h))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals (first
      | (left; exact ⟨by first | trivial | omega, maxSubpart_zero' (by omega)⟩)
      | (right; refine ⟨by first | trivial | omega, ?_, by simp⟩))
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | a :: b :: c :: d :: t, hv, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    have hd := hv d (by simp)
    simp only [utf8Step, step2, step3, step4] at h
    (repeat' split at h) <;> (first | (simp at h; done) | (obtain rfl := U8.err.inj h))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals (first
      | (left; exact ⟨by first | trivial | omega, maxSubpart_zero' (by omega)⟩)
      | (right; refine ⟨by first | trivial | omega, ?_, by simp⟩))
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega

/-- `utf8_decode` stops at the end of the input (return value 0) exactly inside the maximal
subpart: what is left is a proper prefix of a row of Table 3-7. -/
theorem step_stop_spec {r : List Nat} (hv : Bytes.Valid r) (hne : r ≠ []) (h : utf8Step r = .stop) :
    maxSubpart r = r.length := by
  match r, hv, hne, h with
  | [a], hv, _, h =>
    have ha := hv a (by simp)
    simp only [utf8Step] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | [a, b], hv, _, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    simp only [utf8Step, step2] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | [a, b, c], hv, _, h =>
    have ha := hv a (by simp)
    have hb := hv b (by simp)
    have hc := hv c (by simp)
    simp only [utf8Step, step2, step3] at h
    (repeat' split at h) <;> (try (simp at h; done))
    all_goals (try simp only [isCont, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.or_eq_false_iff] at *)
    all_goals simp only [maxSubpart, List.take_succ_cons, List.take_zero, List.take_nil,
      List.length_cons, List.length_nil, wfPrefix1, wfPrefix2', wfPrefix3']
    all_goals (repeat' split) <;> omega
  | a :: b :: c :: d :: t, hv, _, h =>
    simp only [utf8Step, step2, step3, step4] at h
    (repeat' split at h) <;> simp at h

/-- No prefix of what `utf8_decode` refuses is a sequence of Table 3-7. -/
theorem step_noseq {r : List Nat} (h : ∀ c n, utf8Step r ≠ .char c n) (k : Nat) :
    wfSeq (r.take k) = false := by
  cases e : wfSeq (r.take k)
  · rfl
  · obtain ⟨c, hc⟩ := step_of_wfSeq e (r.drop k)
    rw [List.take_append_drop] at hc
    exact absurd hc (h _ _)


/-- Table 3-6 and Table 3-7 agree: the bit distribution of a scalar value is a well-formed
sequence. -/
theorem wfSeq_spec (c : Nat) (hc : c ≤ maxUnicode) (hs : isSurrogate c = false) :
    wfSeq (specUtf8 c) = true := by
  simp only [isSurrogate, Bool.and_eq_false_iff, decide_eq_false_iff_not, maxUnicode] at hs hc
  unfold specUtf8
  simp only [Nat.reducePow]
  split
  · simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Nat.reduceAdd, Nat.reduceEqDiff, false_and, and_false,
      false_or, or_false, true_and]
    omega
  split
  · simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false, Nat.reduceAdd, Nat.reduceEqDiff,
      false_and, and_false, true_and]
    omega
  split
  · simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false, Nat.reduceAdd, Nat.reduceEqDiff,
      false_and, and_false, true_and]
    by_cases r1 : c < 0x1000 <;> by_cases r2 : c < 0xD000 <;> by_cases r3 : c < 0xE000
    all_goals repeat' (first | (apply Or.inl; omega) | apply Or.inr)
    all_goals omega
  · simp only [wfSeq, table37, inRow, List.any_cons, List.any_nil, List.length_cons,
      List.length_nil, beq_iff_eq, Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, false_or, or_false, Nat.reduceAdd, Nat.reduceEqDiff,
      false_and, and_false, true_and]
    by_cases r1 : c < 0x40000 <;> by_cases r2 : c < 0x100000
    all_goals repeat' (first | (apply Or.inl; omega) | apply Or.inr)
    all_goals omega

/-- Table 3-6 is what the encoder's `utf8EncodeChar` writes, for every code point. -/
theorem specUtf8_eq (c : Nat) : specUtf8 c = utf8EncodeChar c := by
  unfold specUtf8 utf8EncodeChar
  simp only [Nat.reducePow]

/-- `utf8_decode` reads Table 3-6 of a scalar value back as that value. -/
theorem step_specUtf8 (c : Nat) (r : List Nat) (hc : c ≤ maxUnicode) (hs : isSurrogate c = false) :
    utf8Step (specUtf8 c ++ r) = .char c (specUtf8 c).length := by
  rw [specUtf8_eq]; exact utf8Step_char c r hc hs

end PyLean.UnicodeObj
