import PyLean.PyGrammar.Support.Peg
import PyLean.PyGrammar.Support.IdentLaw

/-! The functions from columns in bytes to columns in characters, `Parser/pegen.c:27-76`, and the line of an error,
`Parser/pegen_errors.c:244-284`. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (utf8Decode utf8Encode utf8Enc decodeReplace)

/-- A code point that UTF-8 can encode. -/
def Scalar (c : Nat) : Prop := c < 0x110000 ∧ isSurrogate c = false

/-- The bytes of the first `k` characters. -/
def width (cs : List Nat) (k : Nat) : Nat := (utf8Encode (cs.take k)).length

/-- How many characters of `cs` start before byte `e`. -/
def startsBefore (cs : List Nat) (e : Nat) : Nat := ((List.range cs.length).filter fun k => decide (width cs k < e)).length

theorem enc_append (a b : List Nat) : utf8Encode (a ++ b) = utf8Encode a ++ utf8Encode b := by simp [utf8Encode]
theorem enc_cons (c : Nat) (cs : List Nat) : utf8Encode (c :: cs) = utf8Enc c ++ utf8Encode cs := by simp [utf8Encode]
theorem width_succ (c : Nat) (cs : List Nat) (k : Nat) : width (c :: cs) (k + 1) = (utf8Enc c).length + width cs k := by
  simp [width, List.take_succ_cons, enc_cons]
theorem width_zero (cs : List Nat) : width cs 0 = 0 := rfl

theorem startsBefore_nil (e : Nat) : startsBefore [] e = 0 := rfl

theorem startsBefore_cons (c : Nat) (cs : List Nat) (e : Nat) :
    startsBefore (c :: cs) e = (if 0 < e then 1 else 0) + startsBefore cs (e - (utf8Enc c).length) := by
  have : ∀ k, decide (width (c :: cs) (k + 1) < e) = decide (width cs k < e - (utf8Enc c).length) := by
    intro k; rw [width_succ, decide_eq_decide]; omega
  simp only [startsBefore, List.length_cons, List.range_succ_eq_map, List.filter_cons, width_zero, List.filter_map, List.length_map]
  have hf : ((fun k => decide (width (c :: cs) k < e)) ∘ Nat.succ) = fun k => decide (width cs k < e - (utf8Enc c).length) := by
    funext k; exact this k
  rw [hf]
  by_cases h : 0 < e
  · simp [h]; omega
  · simp [h]

theorem startsBefore_zero (cs : List Nat) : startsBefore cs 0 = 0 := by simp [startsBefore]

/-- The four shapes of an encoded character, with sums for the bit operations. -/
theorem enc_shape {c : Nat} (h : c < 0x110000) :
    (c < 128 ∧ utf8Enc c = [c]) ∨
    (128 ≤ c ∧ c < 2048 ∧ utf8Enc c = [192 + c / 64, 128 + c % 64]) ∨
    (2048 ≤ c ∧ c < 65536 ∧ utf8Enc c = [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64]) ∨
    (65536 ≤ c ∧ utf8Enc c = [240 + c / 262144, 128 + c / 4096 % 64, 128 + c / 64 % 64, 128 + c % 64]) := by
  have o4 : ∀ x, x < 16 → 240 ||| x % 8 = 240 + x % 8 := fun x _ => or240 _ (by omega)
  by_cases h1 : c < 128
  · exact .inl ⟨h1, by simp [utf8Enc, h1]⟩
  · by_cases h2 : c < 2048
    · refine .inr (.inl ⟨by omega, h2, ?_⟩)
      simp only [utf8Enc, h1, h2, ite_false, ite_true, Nat.shiftRight_eq_div_pow, and63]
      rw [or192 _ (by omega), or128 _ (by omega)]
    · by_cases h3 : c < 65536
      · refine .inr (.inr (.inl ⟨by omega, h3, ?_⟩))
        simp only [utf8Enc, h1, h2, h3, ite_false, ite_true, Nat.shiftRight_eq_div_pow, and63]
        rw [or224 _ (by omega), or128 _ (by omega), or128 _ (by omega)]
      · refine .inr (.inr (.inr ⟨by omega, ?_⟩))
        simp only [utf8Enc, h1, h2, h3, ite_false, Nat.shiftRight_eq_div_pow, and63]
        rw [or240 _ (by omega), or128 _ (by omega), or128 _ (by omega), or128 _ (by omega)]

theorem enc_pos (c : Nat) : 0 < (utf8Enc c).length := by unfold utf8Enc; split <;> (try split) <;> (try split) <;> simp

/-! ### The loop over bytes -/

theorem offsetLoop_run (data : List Nat) : ∀ (cs : List Nat) (f col stop : Nat) (len : Int), (∀ c ∈ cs, Scalar c) →
    (∃ r, data.drop col = utf8Encode cs ++ r) → stop ≤ col + (utf8Encode cs).length → stop - col ≤ f →
    offsetLoop data f col stop len = (len + startsBefore cs (stop - col), none)
  | cs, 0, col, stop, len, _, _, _, hf => by
    rw [show stop - col = 0 by omega, startsBefore_zero]; simp [offsetLoop]
  | [], f + 1, col, stop, len, _, _, hs, _ => by
    have : ¬ col < stop := by simp [utf8Encode] at hs; omega
    rw [show stop - col = 0 by omega, startsBefore_zero]; simp [offsetLoop, this]
  | c :: cs, f + 1, col, stop, len, hc, ⟨r, hr⟩, hs, hf => by
    by_cases hlt : col < stop
    · have hsc := hc c (by simp)
      have hw : 0 < (utf8Enc c).length := enc_pos c
      have hd : data.drop (col + (utf8Enc c).length) = utf8Encode cs ++ r := by
        rw [← List.drop_drop, hr, enc_cons, List.append_assoc, List.drop_left]
      have hb : data.getD col 0 = (utf8Enc c).headD 0 := by
        have h1 : (data.drop col).head? = some ((utf8Enc c).headD 0) := by
          rw [hr, enc_cons]
          cases he : utf8Enc c with
          | nil => rw [he] at hw; simp at hw
          | cons a b => rfl
        rw [List.head?_drop] at h1
        rw [List.getD_eq_getElem?_getD, h1]; rfl
      have ih := offsetLoop_run data cs f (col + (utf8Enc c).length) stop (len + 1) (fun x hx => hc x (by simp [hx])) ⟨r, hd⟩
        (by rw [enc_cons, List.length_append] at hs; omega) (by omega)
      have hsb : startsBefore (c :: cs) (stop - col) = 1 + startsBefore cs (stop - (col + (utf8Enc c).length)) := by
        rw [startsBefore_cons, ite_eq_left (by omega), Nat.sub_sub]
      rw [hsb, offsetLoop, ite_eq_left hlt, hb]
      have fin : (len + 1 + (startsBefore cs (stop - (col + (utf8Enc c).length)) : Nat), (none : Option Exn)) =
          (len + ((1 + startsBefore cs (stop - (col + (utf8Enc c).length)) : Nat) : Int), none) := by
        congr 1; push_cast; omega
      rw [← fin, ← ih]
      have hcc := hsc.1
      rcases enc_shape hsc.1 with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, he⟩ <;> simp only [he, List.headD_cons, List.length_cons, List.length_nil]
      · simp [h1]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [show stop - col = 0 by omega, startsBefore_zero]; simp [offsetLoop, hlt]

/-- A byte that starts no character is a continuation byte. -/
theorem mid_byte : ∀ (cs r : List Nat) (col : Nat), (∀ c ∈ cs, Scalar c) → col < (utf8Encode cs).length → (∀ k, col ≠ width cs k) →
    ∃ b, (utf8Encode cs ++ r)[col]? = some b ∧ 128 ≤ b ∧ b < 192
  | [], _, _, _, h, _ => by simp [utf8Encode] at h
  | c :: cs, r, col, hc, hl, hk => by
    have h0 : col ≠ 0 := hk 0
    rw [enc_cons, List.length_append] at hl
    rw [enc_cons, List.append_assoc]
    by_cases h : col < (utf8Enc c).length
    · rw [List.getElem?_append_left h]
      rcases enc_shape (hc c (by simp)).1 with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] at h ⊢ <;>
        simp only [List.length_cons, List.length_nil] at h
      · omega
      · obtain rfl : col = 1 := by omega
        exact ⟨_, rfl, by omega, by omega⟩
      · have : col = 1 ∨ col = 2 := by omega
        rcases this with rfl | rfl <;> exact ⟨_, rfl, by omega, by omega⟩
      · have : col = 1 ∨ col = 2 ∨ col = 3 := by omega
        rcases this with rfl | rfl | rfl <;> exact ⟨_, rfl, by omega, by omega⟩
    · rw [List.getElem?_append_right (by omega)]
      exact mid_byte cs r _ (fun x hx => hc x (by simp [hx])) (by omega) fun k e => hk (k + 1) (by rw [width_succ]; omega)

abbrev LineFn := List Nat → Nat → Nat → Int × Option Exn

/-- `_PyPegen_byte_offset_to_character_offset_line(line, col, end)`, for a `str` without surrogates and byte columns up to its length:
from the first byte of a character it is the number of characters that start from there and before `end`, so the one that holds `end`
counts; from another byte it is -1 with `ValueError`, unless nothing is asked for. -/
def OffsetLineIs (f : LineFn) : Prop := ∀ cs, (∀ c ∈ cs, Scalar c) → ∀ stop, stop ≤ (utf8Encode cs).length →
  (∀ k, k ≤ cs.length → f cs (width cs k) stop = ((startsBefore (cs.drop k) (stop - width cs k) : Int), none)) ∧
  (∀ col, (∀ k, col ≠ width cs k) → col < stop →
    f cs col stop = (-1, some ⟨["ValueError", "Exception", "BaseException", "object"], "Invalid UTF-8 sequence", none⟩)) ∧
  (∀ col, stop ≤ col → f cs col stop = (0, none))

theorem offsetLine_is : OffsetLineIs offsetLine := by
  intro cs hc stop hs
  refine ⟨fun k _ => ?_, fun col hk hlt => ?_, fun col h => ?_⟩
  · have e : utf8Encode cs = utf8Encode (cs.take k) ++ utf8Encode (cs.drop k) := by rw [← enc_append, List.take_append_drop]
    rw [offsetLine, offsetLoop_run _ (cs.drop k) (stop - width cs k) (width cs k) stop 0 (fun c h => hc c (List.mem_of_mem_drop h)) ⟨[0], by
      rw [e, width, List.append_assoc, List.drop_left]⟩ (by
        have := congrArg List.length e
        rw [List.length_append] at this; simp only [width]; omega) (Nat.le_refl _), Int.zero_add]
  · obtain ⟨b, h1, h2, h3⟩ := mid_byte cs [0] col hc (by omega) hk
    obtain ⟨f, hf⟩ : ∃ f, stop - col = f + 1 := ⟨stop - col - 1, by omega⟩
    rw [offsetLine, hf, offsetLoop, ite_eq_left hlt, List.getD_eq_getElem?_getD, h1]
    simp only [Option.getD_some]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  · rw [offsetLine, show stop - col = 0 by omega]; rfl

/-- Wrong: columns in bytes. -/
def lineBytes : LineFn := fun cs col stop => if (offsetLine cs col stop).1 < 0 then offsetLine cs col stop else ((stop - col : Nat), none)
/-- Wrong: the character that holds `end` does not count. -/
def lineFloor : LineFn := fun cs col stop => if stop = 0 then (0, none) else offsetLine cs col (if stop < (utf8Encode cs).length then stop - 1 else stop)
/-- Wrong: a start inside a character is not seen. -/
def lineMid : LineFn := fun cs col stop => ((offsetLine cs col stop).1.toNat, none)

def OffsetLineLaw : Prop :=
  OffsetLineIs offsetLine ∧ (∀ g, OffsetLineIs g → ∀ cs, (∀ c ∈ cs, Scalar c) → ∀ stop, stop ≤ (utf8Encode cs).length → ∀ col,
    g cs col stop = offsetLine cs col stop) ∧ ¬ OffsetLineIs lineBytes ∧ ¬ OffsetLineIs lineFloor ∧ ¬ OffsetLineIs lineMid

theorem scalars : ∀ c ∈ [233, 97], Scalar c := by
  intro c h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem width_const (cs : List Nat) (k : Nat) (h : cs.length ≤ k) : width cs k = width cs cs.length := by
  simp [width, List.take_of_length_le h]

theorem offsetLineLaw_proven : OffsetLineLaw := by
  refine ⟨offsetLine_is, fun g h cs hc stop hs col => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a := h cs hc stop hs
    have b := offsetLine_is cs hc stop hs
    by_cases hlt : col < stop
    · by_cases hk : ∀ k, col ≠ width cs k
      · rw [a.2.1 col hk hlt, b.2.1 col hk hlt]
      · obtain ⟨k, hk⟩ := Classical.not_forall.1 hk
        have hk : col = width cs k := Classical.not_not.1 hk
        by_cases hl : k ≤ cs.length
        · rw [hk, a.1 k hl, b.1 k hl]
        · rw [hk, width_const cs k (by omega), a.1 _ (Nat.le_refl _), b.1 _ (Nat.le_refl _)]
    · rw [a.2.2 col (by omega), b.2.2 col (by omega)]
  · exact absurd ((h [233, 97] scalars 2 (by decide)).1 0 (by decide)) (by decide)
  · exact absurd ((h [233, 97] scalars 1 (by decide)).1 0 (by decide)) (by decide)
  · refine absurd ((h [233, 97] scalars 2 (by decide)).2.1 1 (fun k => ?_) (by decide)) (by decide)
    by_cases hk : k ≤ 2
    · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · rw [width_const _ k (by simp; omega)]; decide

/-! ### The decoder on a text that may be cut inside a character -/

theorem decode_nil' (f : Nat) : decodeReplace f [] = [] := by cases f <;> rfl

theorem decode_one (f c : Nat) (r : List Nat) (hc : Scalar c) :
    (decodeReplace (f + 1) (utf8Enc c ++ r)).length = 1 + (decodeReplace f r).length := by
  obtain ⟨hc, hs⟩ := hc
  have hs : ¬ (0xD800 ≤ c ∧ c < 0xE000) := by simpa [isSurrogate] using hs
  rcases enc_shape hc with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, he⟩ <;> rw [he]
  · simp [decodeReplace, h1]; omega
  · have a1 : ¬ 192 + c / 64 < 128 := by omega
    have a2 : (decide (194 ≤ 192 + c / 64) && decide (192 + c / 64 < 224)) = true := by simp; omega
    have a3 : (decide (128 ≤ 128 + c % 64) && decide (128 + c % 64 < 192)) = true := by simp; omega
    simp only [List.cons_append, List.nil_append, decodeReplace, a1, a2, a3, ite_true, ite_false, List.length_cons]; omega
  · have a1 : ¬ 224 + c / 4096 < 128 := by omega
    have a2 : (decide (194 ≤ 224 + c / 4096) && decide (224 + c / 4096 < 224)) = false := by simp
    have a3 : (decide (224 ≤ 224 + c / 4096) && decide (224 + c / 4096 < 240)) = true := by simp; omega
    have a4 : (decide ((if (224 + c / 4096 == 224) = true then 160 else 128) ≤ 128 + c / 64 % 64) &&
        decide (128 + c / 64 % 64 ≤ (if (224 + c / 4096 == 237) = true then 159 else 191))) = true := by
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> split <;> omega
    have a5 : (decide (128 ≤ 128 + c % 64) && decide (128 + c % 64 < 192)) = true := by simp; omega
    simp only [List.cons_append, List.nil_append, decodeReplace, a1, a2, a3, a4, a5, ite_true, ite_false, Bool.false_eq_true, List.length_cons]; omega
  · have a1 : ¬ 240 + c / 262144 < 128 := by omega
    have a2 : (decide (194 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 224)) = false := by simp; omega
    have a3 : (decide (224 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 240)) = false := by simp
    have a3' : (decide (240 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 245)) = true := by simp; omega
    have a4 : (decide ((if (240 + c / 262144 == 240) = true then 144 else 128) ≤ 128 + c / 4096 % 64) &&
        decide (128 + c / 4096 % 64 ≤ (if (240 + c / 262144 == 244) = true then 143 else 191))) = true := by
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> split <;> omega
    have a5 : (decide (128 ≤ 128 + c / 64 % 64) && decide (128 + c / 64 % 64 < 192)) = true := by simp; omega
    have a6 : (decide (128 ≤ 128 + c % 64) && decide (128 + c % 64 < 192)) = true := by simp; omega
    simp only [List.cons_append, List.nil_append, decodeReplace, a1, a2, a3, a3', a4, a5, a6, ite_true, ite_false, Bool.false_eq_true, List.length_cons]; omega

/-- A character that is cut short is one U+FFFD. -/
theorem decode_cut (f c j : Nat) (hc : Scalar c) (h0 : 0 < j) (h : j < (utf8Enc c).length) :
    (decodeReplace (f + 1) ((utf8Enc c).take j)).length = 1 := by
  obtain ⟨hc, hs⟩ := hc
  have hs : ¬ (0xD800 ≤ c ∧ c < 0xE000) := by simpa [isSurrogate] using hs
  rcases enc_shape hc with ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, he⟩ <;> rw [he] at h ⊢ <;> simp only [List.length_cons, List.length_nil] at h
  · omega
  · obtain rfl : j = 1 := by omega
    have a1 : ¬ 192 + c / 64 < 128 := by omega
    have a2 : (decide (194 ≤ 192 + c / 64) && decide (192 + c / 64 < 224)) = true := by simp; omega
    simp only [List.take_succ_cons, List.take_zero, decodeReplace, a1, a2, ite_true, ite_false, List.length_cons, List.length_nil]
  · have a1 : ¬ 224 + c / 4096 < 128 := by omega
    have a2 : (decide (194 ≤ 224 + c / 4096) && decide (224 + c / 4096 < 224)) = false := by simp
    have a3 : (decide (224 ≤ 224 + c / 4096) && decide (224 + c / 4096 < 240)) = true := by simp; omega
    have a4 : (decide ((if (224 + c / 4096 == 224) = true then 160 else 128) ≤ 128 + c / 64 % 64) &&
        decide (128 + c / 64 % 64 ≤ (if (224 + c / 4096 == 237) = true then 159 else 191))) = true := by
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> split <;> omega
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;>
      simp only [List.take_succ_cons, List.take_zero, decodeReplace, a1, a2, a3, a4, ite_true, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]
  · have a1 : ¬ 240 + c / 262144 < 128 := by omega
    have a2 : (decide (194 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 224)) = false := by simp; omega
    have a3 : (decide (224 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 240)) = false := by simp
    have a3' : (decide (240 ≤ 240 + c / 262144) && decide (240 + c / 262144 < 245)) = true := by simp; omega
    have a4 : (decide ((if (240 + c / 262144 == 240) = true then 144 else 128) ≤ 128 + c / 4096 % 64) &&
        decide (128 + c / 4096 % 64 ≤ (if (240 + c / 262144 == 244) = true then 143 else 191))) = true := by
      simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
      constructor <;> split <;> omega
    have a5 : (decide (128 ≤ 128 + c / 64 % 64) && decide (128 + c / 64 % 64 < 192)) = true := by simp; omega
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp only [List.take_succ_cons, List.take_zero, decodeReplace, a1, a2, a3, a3', a4, a5, ite_true, ite_false, Bool.false_eq_true, List.length_cons, List.length_nil]

theorem decode_take : ∀ (cs : List Nat) (f e : Nat), (∀ c ∈ cs, Scalar c) → min e (utf8Encode cs).length < f →
    (decodeReplace f ((utf8Encode cs).take e)).length = startsBefore cs e
  | [], f, e, _, _ => by simp [utf8Encode, decode_nil', startsBefore_nil]
  | c :: cs, 0, e, _, h => by omega
  | c :: cs, f + 1, e, hc, hf => by
    have hp := enc_pos c
    rw [enc_cons, List.length_append] at hf
    rw [startsBefore_cons, enc_cons]
    by_cases h0 : e = 0
    · subst h0; simp [decode_nil', startsBefore_zero]
    · rw [ite_eq_left (by omega)]
      by_cases h : e < (utf8Enc c).length
      · rw [List.take_append_of_le_length (by omega), decode_cut f c e (hc c (by simp)) (by omega) h, Nat.sub_eq_zero_of_le (by omega), startsBefore_zero]
      · rw [List.take_append, List.take_of_length_le (by omega), decode_one f c _ (hc c (by simp)),
          decode_take cs f _ (fun x hx => hc x (by simp [hx])) (by omega)]

abbrev RawFn := List Nat → Nat → Int

/-- `_PyPegen_byte_offset_to_character_offset_raw(str, col)` on the UTF-8 of `cs`, which has no NUL: the number of characters that start
before byte `col`, where the NUL at the end is one more, and nothing comes after it. On other bytes it is the length of what the decoder
makes of the first `col` bytes, NUL included, with U+FFFD for errors. -/
def OffsetRawIs (f : RawFn) : Prop :=
  (∀ cs col, (∀ c ∈ cs, Scalar c) → f (utf8Encode cs) col = startsBefore (cs ++ [0]) col) ∧
  ∀ str col, f str col = (utf8Decode ((str ++ [0]).take col)).length

theorem offsetRaw_eq (str : List Nat) (col : Nat) : offsetRaw str col = (utf8Decode ((str ++ [0]).take col)).length := by
  simp only [offsetRaw]
  by_cases h : col > str.length + 1
  · rw [ite_eq_left h, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
  · rw [ite_eq_right h]

theorem scalar_zero : Scalar 0 := ⟨by decide, by decide⟩

theorem offsetRaw_chars (cs : List Nat) (col : Nat) (hc : ∀ c ∈ cs, Scalar c) : offsetRaw (utf8Encode cs) col = startsBefore (cs ++ [0]) col := by
  have e : utf8Encode cs ++ [0] = utf8Encode (cs ++ [0]) := by rw [enc_append]; rfl
  rw [offsetRaw_eq, e, utf8Decode, decode_take _ _ _ (fun c h => by
    rcases List.mem_append.1 h with h | h
    · exact hc c h
    · rw [List.mem_singleton.1 h]; exact scalar_zero) (by rw [List.length_take]; omega)]

def OffsetRawLaw : Prop :=
  OffsetRawIs offsetRaw ∧ (∀ g, OffsetRawIs g → g = offsetRaw) ∧ ¬ OffsetRawIs (fun _ col => col) ∧
  ¬ OffsetRawIs (fun str col => offsetRaw str (min col str.length)) ∧ ¬ OffsetRawIs (fun str col => offsetRaw str (col - 1)) ∧
  ¬ OffsetRawIs (fun str col => if col ≤ str.length + 1 then offsetRaw str col else -1)

theorem offsetRawLaw_proven : OffsetRawLaw := by
  refine ⟨⟨fun cs col hc => offsetRaw_chars cs col hc, offsetRaw_eq⟩, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext str col; rw [h.2, offsetRaw_eq]
  · exact absurd (h.1 [233, 97] 2 scalars) (by decide)
  · exact absurd (h.1 [233, 97] 4 scalars) (by decide)
  · exact absurd (h.1 [233, 97] 1 scalars) (by decide)
  · exact absurd (h.1 [233, 97] 9 scalars) (by decide)

abbrev StrFn := List Nat → Nat → Int × Option Exn

/-- `_PyPegen_byte_offset_to_character_offset(line, col)` on a `str`: with a surrogate it is -1 and the `UnicodeEncodeError` that names
the first run of them; else the number of characters that start before byte `col`, where the text ends at its first NUL, which counts. -/
def OffsetStrIs (f : StrFn) : Prop := ∀ cs col, (∀ c ∈ cs, c < 0x110000) →
  ((∃ c ∈ cs, isSurrogate c = true) → f cs col = (-1, some (surrogateExn cs))) ∧
  ((∀ c ∈ cs, isSurrogate c = false) → f cs col = ((startsBefore (cs.takeWhile (· ≠ 0) ++ [0]) col : Int), none))

theorem cstr_enc : ∀ cs : List Nat, (∀ c ∈ cs, Scalar c) → cstr (utf8Encode cs) = utf8Encode (cs.takeWhile (· ≠ 0))
  | [], _ => rfl
  | c :: cs, h => by
    have ih := cstr_enc cs fun x hx => h x (by simp [hx])
    by_cases h0 : c = 0
    · subst h0; rfl
    · have hn : ∀ b ∈ utf8Enc c, (decide (b ≠ 0)) = true := by
        rcases enc_shape (h c (by simp)).1 with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ <;> rw [he] <;> intro b hb <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;> simp <;> omega
      have ht : (c :: cs).takeWhile (· ≠ 0) = c :: cs.takeWhile (· ≠ 0) := by rw [List.takeWhile_cons]; simp [h0]
      rw [ht, enc_cons, enc_cons, ← ih, cstr, List.takeWhile_append_of_pos hn]; rfl

theorem offsetStr_is : OffsetStrIs offsetStr := by
  intro cs col hc
  refine ⟨fun ⟨c, h1, h2⟩ => ?_, fun h => ?_⟩
  · have : cs.any isSurrogate = true := List.any_eq_true.2 ⟨c, h1, h2⟩
    simp [offsetStr, this]
  · have : cs.any isSurrogate = false := by
      rw [List.any_eq_false]; intro c hc; simp [h c hc]
    have hs : ∀ c ∈ cs, Scalar c := fun c hc' => ⟨hc c hc', h c hc'⟩
    simp only [offsetStr, this, Bool.false_eq_true, ite_false]
    rw [cstr_enc cs hs, offsetRaw_chars _ _ fun c hc' => hs c (List.mem_of_mem_takeWhile' hc')]
where
  List.mem_of_mem_takeWhile' {c : Nat} {l : List Nat} (h : c ∈ l.takeWhile (· ≠ 0)) : c ∈ l := (List.takeWhile_subset _) h

def OffsetStrLaw : Prop :=
  OffsetStrIs offsetStr ∧ (∀ g, OffsetStrIs g → ∀ cs col, (∀ c ∈ cs, c < 0x110000) → g cs col = offsetStr cs col) ∧
  ¬ OffsetStrIs (fun cs col => (offsetRaw (utf8Encode cs) col, none)) ∧ ¬ OffsetStrIs (fun cs col => (min col cs.length, none)) ∧
  ¬ OffsetStrIs (fun cs col => (offsetRaw (utf8Encode cs) col, (offsetStr cs col).2))

theorem small : ∀ c ∈ [0xD800], c < 0x110000 := by decide

theorem offsetStrLaw_proven : OffsetStrLaw := by
  refine ⟨offsetStr_is, fun g h cs col hc => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hs : ∃ c ∈ cs, isSurrogate c = true
    · rw [(h cs col hc).1 hs, (offsetStr_is cs col hc).1 hs]
    · have hs : ∀ c ∈ cs, isSurrogate c = false := fun c hc' => by
        cases e : isSurrogate c with
        | false => rfl
        | true => exact absurd ⟨c, hc', e⟩ hs
      rw [(h cs col hc).2 hs, (offsetStr_is cs col hc).2 hs]
  · exact absurd (congrArg (fun r => r.2.isSome) ((h [0xD800] 1 small).1 ⟨0xD800, by decide, by decide⟩)) (by decide)
  · exact absurd (congrArg (fun r => r.1) ((h [97, 0, 97] 3 (by decide)).2 (by decide))) (by decide)
  · exact absurd (congrArg (fun r => r.1) ((h [0xD800] 1 small).1 ⟨0xD800, by decide, by decide⟩)) (by decide)

/-! ### `get_error_line_from_tokenizer_buffers` -/

/-- The lines of a text; there is always one more than newlines. -/
def splitNl : List Nat → List (List Nat)
  | [] => [[]]
  | c :: r => if c = 10 then [] :: splitNl r else match splitNl r with
    | [] => [[c]]
    | l :: ls => (c :: l) :: ls

abbrev ErrLineFn := Parser → Int → List Nat

/-- `get_error_line_from_tokenizer_buffers(p, lineno)`. The text is the source of the statement at a prompt, else the whole string; if
there is none the line is empty. The line is that of number `lineno`, counted from `starting_lineno` if that is not 0; the number is not
let past the lines that have been read, whose newlines are before `interactive_src_end` or `inp` (or before the end of the text, if that
pointer is of another buffer, before it), and it is the first line for a number below 1. It is decoded with U+FFFD for errors. -/
def ErrLineIs (f : ErrLineFn) : Prop := ∀ p lineno,
  let text := if p.tok.fpInteractive then p.tok.src else p.tok.str
  let read := if p.tok.fpInteractive then p.tok.srcLen else p.tok.strLen
  let number := if p.startingLineno = 0 then lineno else lineno - p.startingLineno + 1
  (text = none → f p lineno = []) ∧
  ∀ s, text = some s →
    let readText := if read < 0 then s else s.take read.toNat
    f p lineno = utf8Decode ((splitNl s).getD (min (number - 1).toNat (readText.count 10)) [])

theorem splitNl_ne : ∀ s, splitNl s ≠ []
  | [] => by simp [splitNl]
  | c :: r => by
    rw [splitNl]; split
    · simp
    · split <;> simp

theorem split_first (a r : List Nat) (h : 10 ∉ a) : splitNl (a ++ 10 :: r) = a :: splitNl r := by
  induction a with
  | nil => simp [splitNl]
  | cons x a ih =>
    have hx : x ≠ 10 := fun e => h (by simp [e])
    rw [List.cons_append, splitNl, ite_eq_right hx, ih fun k => h (by simp [k])]

theorem split_last (a : List Nat) (h : 10 ∉ a) : splitNl a = [a] := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have hx : x ≠ 10 := fun e => h (by simp [e])
    rw [splitNl, ite_eq_right hx, ih fun k => h (by simp [k])]

theorem first_nl (s : List Nat) : 10 ∉ s ∨ ∃ a r, s = a ++ 10 :: r ∧ 10 ∉ a := by
  induction s with
  | nil => exact .inl (by simp)
  | cons x s ih =>
    by_cases hx : x = 10
    · exact .inr ⟨[], s, by rw [hx]; rfl, by simp⟩
    · rcases ih with h | ⟨a, r, h1, h2⟩
      · exact .inl (by simp [Ne.symm hx, h])
      · exact .inr ⟨x :: a, r, by rw [h1]; rfl, by simp [h2, Ne.symm hx]⟩

theorem take_nl (a r : List Nat) (h : 10 ∉ a) : (a ++ 10 :: r).takeWhile (· ≠ 10) = a ∧ (a ++ 10 :: r).dropWhile (· ≠ 10) = 10 :: r := by
  have : ∀ x ∈ a, (decide (x ≠ 10)) = true := fun x hx => by simpa using fun e : x = 10 => h (e ▸ hx)
  exact ⟨by rw [List.takeWhile_append_of_pos this]; simp, by rw [List.dropWhile_append_of_pos this]; simp⟩

theorem lineLoop_spec : ∀ (n : Nat) (s : List Nat) (left : Int), 0 ≤ left →
    (lineLoop n s left).takeWhile (· ≠ 10) = (splitNl s).getD (min n ((s.take left.toNat).count 10)) []
  | 0, s, left, _ => by
    rw [lineLoop, Nat.zero_min]
    rcases first_nl s with h | ⟨a, r, rfl, h⟩
    · rw [split_last s h]
      have : ∀ x ∈ s, (decide (x ≠ 10)) = true := fun x hx => by simpa using fun e : x = 10 => h (e ▸ hx)
      simpa using List.takeWhile_append_of_pos (l₂ := []) this
    · rw [split_first a r h, (take_nl a r h).1]; rfl
  | n + 1, s, left, hl => by
    rcases first_nl s with h | ⟨a, r, rfl, h⟩
    · have ht : ∀ x ∈ s, (decide (x ≠ 10)) = true := fun x hx => by simpa using fun e : x = 10 => h (e ▸ hx)
      have hd : s.dropWhile (· ≠ 10) = [] := by simpa using List.dropWhile_append_of_pos (l₂ := []) ht
      have hc : (s.take left.toNat).count 10 = 0 := List.count_eq_zero.2 fun k => h (List.mem_of_mem_take k)
      rw [lineLoop, hd, hc, split_last s h, Nat.min_zero]
      simpa using List.takeWhile_append_of_pos (l₂ := []) ht
    · obtain ⟨h1, h2⟩ := take_nl a r h
      rw [lineLoop, h2]
      simp only [h1]
      rw [split_first a r h]
      by_cases hd : ((a.length : Int) + 1 > left)
      · have hc : ((a ++ 10 :: r).take left.toNat).count 10 = 0 := by
          rw [List.take_append_of_le_length (by omega)]
          exact List.count_eq_zero.2 fun k => h (List.mem_of_mem_take k)
        rw [ite_eq_left hd, hc, h1]; rfl
      · have hc : ((a ++ 10 :: r).take left.toNat).count 10 = 1 + (r.take (left - (a.length + 1)).toNat).count 10 := by
          rw [List.take_append, List.take_of_length_le (by omega), show left.toNat - a.length = (left - (a.length + 1)).toNat + 1 by omega,
            List.take_succ_cons, List.count_append, List.count_eq_zero.2 h, List.count_cons_self]; omega
        rw [ite_eq_right hd, hc, lineLoop_spec n r _ (by omega), show min (n + 1) (1 + (r.take (left - (a.length + 1)).toNat).count 10) =
          min n ((r.take (left - (a.length + 1)).toNat).count 10) + 1 by omega]
        rfl

theorem errLine_is : ErrLineIs errorLine := by
  intro p lineno text read number
  refine ⟨fun h => ?_, fun s h => ?_⟩
  · simp only [text] at h; simp only [errorLine, h]
  · simp only [text] at h
    have hn : (if p.startingLineno ≠ 0 then lineno - p.startingLineno + 1 else lineno) = number := by
      simp only [number]; by_cases h0 : p.startingLineno = 0 <;> simp [h0]
    simp only [errorLine, h, hn]
    by_cases hr : read < 0
    · have hr' := hr
      simp only [read] at hr
      simp only [hr, hr', ite_true]
      rw [lineLoop_spec _ _ _ (by omega), Int.toNat_natCast, List.take_length]
    · have hr' := hr
      simp only [read] at hr
      simp only [hr, hr', ite_false]
      rw [lineLoop_spec _ _ _ (by omega)]

/-- Wrong: a number past the lines read gives an empty line. -/
def errStrict : ErrLineFn := fun p lineno =>
  match p.tok.str with
  | none => []
  | some s => utf8Decode ((splitNl s).getD (lineno - 1).toNat [])
/-- Wrong: the lines count from 0. -/
def errZero : ErrLineFn := fun p lineno => errorLine p (lineno + 1)
/-- Wrong: `starting_lineno` has no effect. -/
def errStart : ErrLineFn := fun p lineno => errorLine { p with startingLineno := 0 } lineno

def twoLines : Parser := { tok := { str := some [97, 10, 98], strLen := 1 } }

def ErrLineLaw : Prop :=
  ErrLineIs errorLine ∧ (∀ g, ErrLineIs g → g = errorLine) ∧ ¬ ErrLineIs errStrict ∧ ¬ ErrLineIs errZero ∧ ¬ ErrLineIs errStart

theorem errLineLaw_proven : ErrLineLaw := by
  refine ⟨errLine_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext p lineno
    have a := h p lineno
    have b := errLine_is p lineno
    cases ht : (if p.tok.fpInteractive = true then p.tok.src else p.tok.str) with
    | none => rw [a.1 ht, b.1 ht]
    | some s => rw [a.2 s ht, b.2 s ht]
  · exact absurd ((h twoLines 2).2 _ rfl) (by decide)
  · exact absurd ((h { tok := { str := some [97, 10, 98], strLen := 3 } } 1).2 _ rfl) (by decide)
  · exact absurd ((h { tok := { str := some [97, 10, 98], strLen := 3 }, startingLineno := 5 } 5).2 _ rfl) (by decide)

end PyLean.PyGrammar.Support
