import PyLean.TextLibs.Pp.Eval
import PyLean.UnicodeObj.SrRepr

/-! The evaluator of Eval.lean reads the `repr` of a str and of an atom back. -/

namespace PyLean.TextLibs.Pp.Ev

open PyLean.UnicodeObj (unicodeRepr hexDigits hexLower)
open PyLean.UnicodeObj.SubRepr (reprEsc reprDoc reprQuoteDoc)

theorem hexVal_lower {d : Nat} (h : d < 16) : hexVal (hexLower d) = some d := by
  have : ∀ d, d < 16 → hexVal (hexLower d) = some d := by decide
  exact this d h
theorem hexDigits_succ (w n : Nat) : hexDigits (w + 1) n = hexLower (n / 16 ^ w % 16) :: hexDigits w n := by
  unfold hexDigits
  rw [List.range_succ, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons]
  rw [Nat.shiftRight_eq_div_pow, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.pow_mul]
theorem hexN_digits (n : Nat) (t : T) : ∀ w a, hexN w a (hexDigits w n ++ t) = some (a * 16 ^ w + n % 16 ^ w, t)
  | 0, a => by simp [hexN, hexDigits, Nat.mod_one]
  | w + 1, a => by
    rw [hexDigits_succ, List.cons_append, hexN, hexVal_lower (Nat.mod_lt _ (by decide))]
    dsimp only
    rw [hexN_digits n t w, Nat.pow_succ, Nat.mod_mul]
    congr 2
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 16 (16 ^ w), Nat.mul_comm (n / 16 ^ w % 16)]
    omega
theorem hexN_all {n w : Nat} (h : n < 16 ^ w) (t : T) : hexN w 0 (hexDigits w n ++ t) = some (n, t) := by
  rw [hexN_digits, Nat.mod_eq_of_lt h]; simp

theorem oneChar_esc {q c : Nat} (hq : q = 39 ∨ q = 34) (hc : c ≤ 0x10FFFF) (t : T) : oneChar (reprEsc q c ++ t) = some (c, t) ∧ ∃ d r, reprEsc q c = d :: r ∧ d ≠ q := by
  unfold reprEsc
  split
  · rename_i h
    have : c = 92 ∨ c = 39 ∨ c = 34 := by omega
    exact ⟨by simp [oneChar, this], 92, _, rfl, by omega⟩
  split
  · subst c; exact ⟨by simp [oneChar], 92, _, rfl, by omega⟩
  split
  · subst c; exact ⟨by simp [oneChar], 92, _, rfl, by omega⟩
  split
  · subst c; exact ⟨by simp [oneChar], 92, _, rfl, by omega⟩
  split
  · rename_i h1 h2 h3 h4 h5
    have : c ≠ 0 := by rintro rfl; revert h5; decide
    exact ⟨by simp [oneChar, show c ≠ 92 by omega, this, h3, h4], c, _, rfl, by omega⟩
  split
  · exact ⟨by simp only [List.cons_append, List.nil_append, oneChar]; exact hexN_all (by omega) t, 92, _, rfl, by omega⟩
  split
  · exact ⟨by simp only [List.cons_append, List.nil_append, oneChar]; exact hexN_all (by omega) t, 92, _, rfl, by omega⟩
  · refine ⟨?_, 92, _, rfl, by omega⟩
    simp only [List.cons_append, List.nil_append, oneChar]
    rw [hexN_all (by omega) t]
    simp [hc]
theorem strBody_esc {q : Nat} (hq : q = 39 ∨ q = 34) (rest : T) : ∀ (s : T) (n : Nat), s.length < n → (∀ c ∈ s, c ≤ 0x10FFFF) →
    strBody q n (s.flatMap (reprEsc q) ++ q :: rest) = some (s, rest)
  | _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | [], n + 1, _, _ => by simp [strBody]
  | c :: s, n + 1, h, hc => by
    obtain ⟨h1, d, r, h2, h3⟩ := oneChar_esc hq (hc c (by simp)) (s.flatMap (reprEsc q) ++ q :: rest)
    rw [List.flatMap_cons, List.append_assoc]
    rw [h2, List.cons_append] at h1 ⊢
    rw [strBody, if_neg h3, h1]
    dsimp only
    rw [strBody_esc hq rest s n (by simp at h; omega) fun c h => hc c (by simp [h])]
theorem esc_len (q c : Nat) : 1 ≤ (reprEsc q c).length := by
  unfold reprEsc
  repeat' split
  all_goals simp
theorem flat_len (q : Nat) : ∀ s : T, s.length ≤ (s.flatMap (reprEsc q)).length
  | [] => by simp
  | c :: s => by have := esc_len q c; have := flat_len q s; rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
/-- The first character is no quote. -/
def NoQuote (t : T) : Prop := ∀ c r, t = c :: r → c ≠ 39 ∧ c ≠ 34
theorem repr_doc {s : T} (h : ∀ c ∈ s, c ≤ 0x10FFFF) : unicodeRepr s = reprDoc s := (UnicodeObj.SubRepr.reprFinish_facts s h).1
theorem quote_doc (s : T) : reprQuoteDoc s = 39 ∨ reprQuoteDoc s = 34 := by unfold reprQuoteDoc; split <;> simp
/-- A literal is read up to its end, unless a quote follows, which would make `''` the beginning of a longer one. -/
theorem lit_repr {s rest : T} (h : ∀ c ∈ s, c ≤ 0x10FFFF) (hr : NoQuote rest) : lit (unicodeRepr s ++ rest) = some (s, rest) := by
  rw [repr_doc h]
  have hq := quote_doc s
  unfold reprDoc
  generalize reprQuoteDoc s = q at hq
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [lit, if_pos hq, if_neg, strBody_esc hq rest s _ _ h]
  · have := flat_len q s; simp only [List.length_append, List.length_cons]; omega
  · intro e
    cases s with
    | nil =>
      cases rest with
      | nil => simp at e
      | cons a r => have := hr a r rfl; simp at e; omega
    | cons c s =>
      obtain ⟨-, d, r, h2, h3⟩ := oneChar_esc hq (h c (by simp)) []
      rw [List.flatMap_cons, h2] at e
      simp at e; exact h3 e.1
theorem repr_head (s : T) (h : ∀ c ∈ s, c ≤ 0x10FFFF) : ∃ q r, unicodeRepr s = q :: r ∧ (q = 39 ∨ q = 34) := by
  rw [repr_doc h]; exact ⟨_, _, rfl, quote_doc s⟩

/-! ### Ints and names -/

theorem digits_all (n : Nat) : ∀ c ∈ digits n, isDigit c = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits]
    split
    · intro c hc; simp at hc; subst hc; simp [isDigit]; omega
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact ih _ (by omega) c hc
      · simp at hc; subst hc; simp [isDigit]; omega
theorem natOf_digits (n : Nat) : natOf (digits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [digits]
    split
    · simp [natOf]
    · have := ih (n / 10) (by omega)
      unfold natOf at this ⊢
      rw [List.foldl_append, this]; simp; omega
theorem digits_ne (n : Nat) : digits n ≠ [] := by rw [digits]; split <;> simp
theorem digits_zero (n : Nat) : (digits n).head? = some 48 → (digits n).length = 1 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h
    rw [digits] at h ⊢
    split
    · rfl
    · rename_i hn
      rw [if_neg hn] at h
      replace h : (digits (n / 10)).head? = some 48 := by
        obtain ⟨c, r, e⟩ := List.exists_cons_of_ne_nil (digits_ne (n / 10))
        rw [e] at h ⊢; simpa using h
      have h1 := ih (n / 10) (by omega) h
      exfalso
      rw [digits] at h h1
      split at h
      · simp at h; omega
      · rename_i h2; rw [if_neg h2] at h1; have := List.length_pos_iff.2 (digits_ne (n / 10 / 10)); rw [List.length_append] at h1; simp only [List.length_singleton] at h1; omega
theorem digits_len : ∀ (k n : Nat), n < 10 ^ (k + 1) → (digits n).length ≤ k + 1
  | 0, n, h => by rw [digits, if_pos (by simpa using h)]; simp
  | k + 1, n, h => by
    rw [digits]
    split
    · simp
    · have := digits_len k (n / 10) (by rw [Nat.pow_succ] at h; omega)
      simp; omega
/-- The first character ends a word. -/
def EndWord (t : T) : Prop := ∀ c r, t = c :: r → isWord c = false
theorem span_word {w rest : T} (hw : ∀ c ∈ w, isWord c = true) (hr : EndWord rest) : (w ++ rest).takeWhile isWord = w ∧ (w ++ rest).dropWhile isWord = rest := by
  have e : rest.takeWhile isWord = [] ∧ rest.dropWhile isWord = rest := by
    cases rest with
    | nil => simp
    | cons c r => simp [hr c r rfl]
  rw [List.takeWhile_append_of_pos hw, List.dropWhile_append_of_pos hw, e.1, e.2]; simp
theorem evInt_digits {n : Nat} {rest : T} (hn : n < 10 ^ 4300) (hr : EndWord rest) : evInt (digits n ++ rest) = some (n, rest) := by
  have hw : ∀ c ∈ digits n, isWord c = true := fun c hc => by unfold isWord; rw [digits_all n c hc]; rfl
  obtain ⟨h1, h2⟩ := span_word hw hr
  rw [show 4300 = 4299 + 1 from rfl] at hn
  unfold evInt
  rw [h1, h2]
  dsimp only
  rw [if_pos ⟨digits_ne n, by rw [List.all_eq_true]; exact digits_all n, digits_zero n, digits_len 4299 n hn⟩, natOf_digits]
theorem evName_word {a : Atom} {rest : T} (ha : a = .none ∨ a = .true ∨ a = .false) (hr : EndWord rest) : evName (atomText a ++ rest) = some (.atom a, rest) := by
  have hw : ∀ c ∈ atomText a, isWord c = true := by rcases ha with rfl | rfl | rfl <;> decide
  obtain ⟨h1, h2⟩ := span_word hw hr
  unfold evName
  rw [h1, h2]
  rcases ha with rfl | rfl | rfl <;> simp [atomText]
end PyLean.TextLibs.Pp.Ev
