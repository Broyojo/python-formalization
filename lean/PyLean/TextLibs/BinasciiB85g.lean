import PyLean.TextLibs.BinasciiB85f

/-!
`binascii.a2b_base85` with `ignorechars`: taking the ignored bytes out of the input changes nothing but
the positions in the messages. For every input, alphabet, `ignorechars` and `canonical`, decoding the
input and decoding it with the ignored bytes removed (and no `ignorechars`) give the same bytes, or the
same error up to the position it names: both "bad Base85 character at position i", both "Base85
overflow in hunk starting at byte j", or the same error exactly (`SimPos`).

This strengthens `b85_filter` (`TextLibs/BinasciiB85.lean`, `Except.toOption` only) to keep the kind of
each error, and lifts it from the loop to `a2b_base85` itself.
-/

namespace PyLean.TextLibs.Binascii

open PyLean

set_option linter.unusedSimpArgs false

/-- The message for a byte outside the alphabet, `Modules/binascii.c` (3.15.2) `binascii_a2b_base85_impl`. -/
def bad85 (i : Int) : String := s!"bad Base85 character at position {i}"

/-- Equal, or the same error at another position. -/
def SimPos {α : Type} (a b : Py α) : Prop :=
  a = b ∨ (∃ i j : Int, a = .error (err (bad85 i)) ∧ b = .error (err (bad85 j))) ∨
    (∃ i j : Nat, a = .error (err (ovf85 i)) ∧ b = .error (err (ovf85 j)))

theorem SimPos.map {α β : Type} (f : α → β) {a b : Py α} (h : SimPos a b) : SimPos (a.map f) (b.map f) := by
  rcases h with rfl | ⟨i, j, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨i, j, rfl, rfl⟩)
  · exact .inr (.inr ⟨i, j, rfl, rfl⟩)

theorem b85_padphaseS (t : Nat → Nat) (ig ig' : Option (List Nat)) (k : Bool) (N N' : Nat) :
    ∀ (n : Nat) (st : St85) (len : Int) (f f' : Nat), st.pos < 5 → (st.pos = 0 ∨ 4 - st.pos ≤ n) → len ≤ 0 →
      n + 2 ≤ f → n + 2 ≤ f' →
      SimPos (a2bB85Loop t ig k N f [] len st) (a2bB85Loop t ig' k N' f' [] len st) := by
  intro n
  induction n with
  | zero =>
    intro st len f f' hp hn hl hf hf'
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    by_cases h0 : st.pos = 0
    · have : (decide (len ≤ 0) && st.pos == 0) = true := by simp [h0]; omega
      simp only [a2bB85Loop, this, if_true]
      exact .inl rfl
    · have h4 : st.pos = 4 := by omega
      have : (decide (len ≤ 0) && st.pos == 0) = false := by simp [h0]
      simp only [a2bB85Loop, this, Bool.false_eq_true, if_false]
      simp only [show (84 : Nat) < 85 by decide, if_true, h4, beq_self_eq_true, Bool.true_and]
      split
      · exact .inr (.inr ⟨_, _, rfl, rfl⟩)
      · simp only [show (4 + 1 != 5) = false by decide, Bool.false_eq_true, if_false]
        obtain ⟨g2, rfl⟩ : ∃ g2, g = g2 + 1 := ⟨g - 1, by omega⟩
        obtain ⟨g2', rfl⟩ : ∃ g2, g' = g2 + 1 := ⟨g' - 1, by omega⟩
        rw [b85_stop t ig k N g2 _ _ (by omega), b85_stop t ig' k N' g2' _ _ (by omega)]
        exact .inl rfl
  | succ n ih =>
    intro st len f f' hp hn hl hf hf'
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨g', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    by_cases h0 : st.pos = 0
    · have : (decide (len ≤ 0) && st.pos == 0) = true := by simp [h0]; omega
      simp only [a2bB85Loop, this, if_true]
      exact .inl rfl
    · have : (decide (len ≤ 0) && st.pos == 0) = false := by simp [h0]
      simp only [a2bB85Loop, this, Bool.false_eq_true, if_false]
      simp only [show (84 : Nat) < 85 by decide, if_true]
      split
      · exact .inr (.inr ⟨_, _, rfl, rfl⟩)
      · by_cases h5 : st.pos + 1 = 5
        · simp only [h5, show (5 != 5) = false by decide, Bool.false_eq_true, if_false]
          obtain ⟨g2, rfl⟩ : ∃ g2, g = g2 + 1 := ⟨g - 1, by omega⟩
          obtain ⟨g2', rfl⟩ : ∃ g2, g' = g2 + 1 := ⟨g' - 1, by omega⟩
          rw [b85_stop t ig k N g2 _ _ (by omega), b85_stop t ig' k N' g2' _ _ (by omega)]
          exact .inl rfl
        · have : (st.pos + 1 != 5) = true := by simpa using h5
          simp only [this, if_true]
          exact ih _ _ _ _ (by simp only; omega) (by simp only; omega) (by omega) (by omega) (by omega)

theorem b85_filterS (t : Nat → Nat) (ig : Option (List Nat)) (k : Bool) (N N' : Nat) :
    ∀ (s : List Nat) (st : St85) (f f' : Nat), st.pos < 5 → s.length + 6 ≤ f → (s.filter (keep85 t ig)).length + 6 ≤ f' →
      SimPos (a2bB85Loop t ig k N f s s.length st)
        (a2bB85Loop t none k N' f' (s.filter (keep85 t ig)) (s.filter (keep85 t ig)).length st) := by
  intro s
  induction s with
  | nil =>
    intro st f f' hp hf hf'
    exact b85_padphaseS t ig none k N N' 4 st 0 f f' hp (by omega) (by omega) (by simp at hf; omega) (by simp at hf'; omega)
  | cons x xs ih =>
    intro st f f' hp hf hf'
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hg : xs.length + 6 ≤ g := by simp at hf; omega
    have hst1 : (decide (((x :: xs).length : Int) ≤ 0) && st.pos == 0) = false := by simp; omega
    have e1 : ((x :: xs).length : Int) - 1 = xs.length := by simp
    by_cases hd : t x < 85
    · have hk : keep85 t ig x = true := by simp [keep85, Nat.not_le.mpr hd]
      rw [List.filter_cons_of_pos hk] at hf' ⊢
      obtain ⟨g', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by simp at hf'; omega⟩
      have hg' : (xs.filter (keep85 t ig)).length + 6 ≤ g' := by simp at hf'; omega
      have hst2 : (decide (((x :: xs.filter (keep85 t ig)).length : Int) ≤ 0) && st.pos == 0) = false := by simp; omega
      have e2 : ((x :: xs.filter (keep85 t ig)).length : Int) - 1 = (xs.filter (keep85 t ig)).length := by simp
      simp only [a2bB85Loop, hst1, hst2, Bool.false_eq_true, if_false, hd, if_true]
      split
      · exact .inr (.inr ⟨_, _, rfl, rfl⟩)
      · by_cases h5 : st.pos + 1 = 5
        · have c1 : ¬ ((x :: xs).length : Int) < 1 := by simp; omega
          have c2 : ¬ ((x :: xs.filter (keep85 t ig)).length : Int) < 1 := by simp; omega
          simp only [h5, show (5 != 5) = false by decide, Bool.false_eq_true, if_false, c1, c2,
            show ¬ (4 : Nat) = 0 by decide, show decide ((4 : Nat) < 4) = false by decide, Bool.and_false,
            Bool.false_and, e1, e2]
          exact ih _ _ _ (by simp) hg hg'
        · have : (st.pos + 1 != 5) = true := by simpa using h5
          simp only [this, if_true, e1, e2]
          exact ih _ _ _ (by simp only; omega) hg hg'
    · by_cases hi : ign ig x = true
      · have hk : keep85 t ig x = false := by simp [keep85, Nat.not_lt.mp hd, hi]
        rw [List.filter_cons_of_neg (by simp [hk])] at hf' ⊢
        simp only [a2bB85Loop, hst1, Bool.false_eq_true, if_false, hd, Option.getD_some, hi, Bool.not_true]
        have hp5 : (st.pos != 5) = true := by simp; omega
        simp only [hp5, if_true, e1]
        exact ih _ _ _ hp hg hf'
      · have hk : keep85 t ig x = true := by simp [keep85, hi]
        rw [List.filter_cons_of_pos hk] at hf' ⊢
        obtain ⟨g', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by simp at hf'; omega⟩
        have hst2 : (decide (((x :: xs.filter (keep85 t ig)).length : Int) ≤ 0) && st.pos == 0) = false := by simp; omega
        have hi' : ign ig x = false := by simpa using hi
        simp only [a2bB85Loop, hst1, hst2, Bool.false_eq_true, if_false, hd, Option.getD_some, hi',
          show ign none x = false from rfl, Bool.not_false, if_true]
        exact .inr (.inl ⟨_, _, rfl, rfl⟩)

/-- **The `ignorechars` law of `a2b_base85`.** For every byte string, alphabet argument, `ignorechars`
and `canonical`: decoding gives what decoding the input with the ignored bytes (non-alphabet bytes that
`ignorechars` names) removed gives, without `ignorechars`; or the same error, up to the position in a
"bad Base85 character" or "Base85 overflow" message. Ignored bytes inside a group, inside the last
group and after it are covered. -/
def B85FilterLaw : Prop :=
  ∀ (s : List Nat) (alpha : AlphaArg) (g : List Nat) (k : Bool),
    SimPos (a2bB85 (.bytes s) alpha (.bytes g) k)
      (a2bB85 (.bytes (s.filter (keep85 (revT (alphaChars85 alpha) none) (if g.isEmpty then none else some g))))
        alpha (.bytes []) k)

theorem b85FilterLaw_proven : B85FilterLaw := by
  intro s alpha g k
  by_cases hA : (alphaChars85 alpha).length = 85
  · rw [a2bB85_eq alpha hA, a2bB85_eq alpha hA]
    apply SimPos.map
    have := b85_filterS (revT (alphaChars85 alpha) none) (if g.isEmpty then none else some g) k s.length
      (s.filter (keep85 (revT (alphaChars85 alpha) none) (if g.isEmpty then none else some g))).length s {}
      (s.length + 6) _ (by decide) (Nat.le_refl _) (Nat.le_refl _)
    simpa using this
  · left
    cases alpha with
    | absent => exact absurd (by decide) hA
    | bytes a =>
      simp only [alphaChars85] at hA
      simp [a2bB85, asciiBuffer, alphaDec, bufData, decTable, hA, bind, Except.bind]
    | other t => simp [a2bB85, asciiBuffer, alphaDec, bind, Except.bind]

/-! ### Witnesses, each run on CPython 3.15.2 -/

/-- `a2b_base85(b'0\n0', ignorechars=b'\n')` is `a2b_base85(b'00')`, one zero byte: the group is not
restarted at the ignored byte. `a2b_base85(b'000\n', ignorechars=b'\n')` is two bytes, like `b'000'`:
the trailing ignored byte does not lengthen the last group. -/
theorem b85_wit_ignored :
    a2bB85 (.bytes [48, 10, 48]) .absent (.bytes [10]) false = .ok [0] ∧
      a2bB85 (.bytes [48, 48, 48, 10]) .absent (.bytes [10]) false = .ok [0, 0] := by
  decide +kernel

/-- `a2b_base85(b' ~~~~~', ignorechars=b' ')` overflows like `b'~~~~~'` (at byte 5 there, 0 here), and
`a2b_base85(b'\n"', ignorechars=b'\n')` refuses `"` at position 1 where `b'"'` refuses it at 0. -/
theorem b85_wit_positions :
    a2bB85 (.bytes [32, 126, 126, 126, 126, 126]) .absent (.bytes [32]) false = .error (err (ovf85 5)) ∧
      a2bB85 (.bytes [126, 126, 126, 126, 126]) .absent (.bytes []) false = .error (err (ovf85 0)) ∧
      a2bB85 (.bytes [10, 34]) .absent (.bytes [10]) false = .error (err (bad85 1)) ∧
      a2bB85 (.bytes [34]) .absent (.bytes []) false = .error (err (bad85 0)) := by
  decide +kernel

end PyLean.TextLibs.Binascii
