import PyLean.LongObj.PylongBodies

/-! Wrong versions of the four functions of `PylongBodies.lean`, each refuted by the statement of its function. -/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ### `compute_powers` -/

section
variable {α : Type}

/-- Prints without `show`. -/
def cpW1 (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (w M : Nat) (needHi _ : Bool) : Shown (PowDict α) :=
  computePowersS mul pow base w M needHi true
/-- `need_hi` is ignored. -/
def cpW2 (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (w M : Nat) (_ sh : Bool) : Shown (PowDict α) :=
  computePowersS mul pow base w M false sh
/-- The smallest exponent is missing. -/
def cpW3 (mul : α → α → Py α) (pow : α → Nat → Py α) (base : α) (w M : Nat) (needHi sh : Bool) : Shown (PowDict α) :=
  match computePowersS mul pow base w M needHi sh with
  | (o, .ok d) => (o, .ok d.tail)
  | r => r

/-- `compute_powers(w, 2, M)` on ints. -/
theorem cp_ints {g : {α : Type} → (α → α → Py α) → (α → Nat → Py α) → α → Nat → Nat → Bool → Bool → Shown (PowDict α)}
    (hg : ComputePowersIs g) (w M : Nat) (needHi sh : Bool) : ∃ need keys : List Nat, need.Pairwise (· < ·) ∧
      (∀ k ∈ need, k ∈ keys) ∧ (∀ k, k ∈ need ↔ ∃ x, Reach M w x ∧ M < x ∧ k = whichOf needHi x) ∧
      g (α := Nat) (fun a b => .ok (a * b)) (fun a n => .ok (a ^ n)) 2 w M needHi sh =
        (if sh then (keys.map (powLine need keys)).flatten else [], .ok (need.map fun k => (k, 2 ^ k))) := by
  obtain ⟨need, keys, h1, -, h2, h4, -, -, -, h3⟩ := hg Nat (fun a b => .ok (a * b)) (fun a n => .ok (a ^ n)) 2 w M needHi sh
  exact ⟨need, keys, h1, h4, h2, h3 (fun k => 2 ^ k) (fun _ => rfl) (fun n => by simp [Nat.pow_succ]) (fun n => by simp [Nat.pow_add])⟩

theorem powLine_ne (need keys : List Nat) (n : Nat) : powLine need keys n ≠ [] := by
  simp [powLine]

theorem reach_le {M w x : Nat} (h : Reach M w x) : x ≤ w := by
  induction h with
  | top => exact Nat.le_refl _
  | @lo x _ _ ih => have := shr1 x; omega
  | @hi x _ _ ih => omega

theorem map_inj {l l' : List Nat} (h : l.map (fun k => (k, 2 ^ k)) = l'.map fun k => (k, 2 ^ k)) : l = l' := by
  have := congrArg (List.map Prod.fst) h
  simpa [List.map_map, Function.comp_def] using this

theorem cpW1_refuted : ¬ComputePowersIs cpW1 := by
  intro h
  obtain ⟨_, _, -, -, -, h1⟩ := cp_ints h 5 2 false false
  obtain ⟨need, keys, -, h2, h3, h4⟩ := cp_ints computePowersAny_proven 5 2 false true
  have e : (keys.map (powLine need keys)).flatten = [] := by
    have := (congrArg Prod.fst h4).symm.trans (congrArg Prod.fst h1)
    simpa using this
  have hk := h2 _ ((h3 _).2 ⟨5, Reach.top, by decide, rfl⟩)
  exact powLine_ne need keys _ (List.flatten_eq_nil_iff.1 e _ (List.mem_map_of_mem hk))
theorem cpW2_refuted : ¬ComputePowersIs cpW2 := by
  intro h
  obtain ⟨n1, _, -, -, a, h1⟩ := cp_ints h 5 2 true false
  obtain ⟨n2, _, -, -, b, h2⟩ := cp_ints computePowersAny_proven 5 2 false false
  have e := (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
  simp only [Except.ok.injEq] at e
  have e := map_inj e
  have hk := (a _).2 ⟨5, Reach.top, by decide, rfl⟩
  rw [e, b] at hk
  obtain ⟨x, hx, -, h3⟩ := hk
  have := reach_le hx
  have := shr1 x
  simp only [whichOf, if_true, Bool.false_eq_true, if_false] at h3
  omega
theorem cpW3_refuted : ¬ComputePowersIs cpW3 := by
  intro h
  obtain ⟨n1, _, s1, -, a, h1⟩ := cp_ints h 5 2 false false
  obtain ⟨n2, _, s2, -, b, h2⟩ := cp_ints computePowersAny_proven 5 2 false false
  have hn := filter_sorted s1 s2 fun x => (a x).trans (b x).symm
  subst hn
  have hk := (a _).2 ⟨5, Reach.top, by decide, rfl⟩
  change cpW3 _ _ _ _ _ _ _ = _ at h1
  change computePowersS _ _ _ _ _ _ _ = _ at h2
  simp only [cpW3, h2, Prod.mk.injEq, Except.ok.injEq, true_and] at h1
  cases n1 with
  | nil => cases hk
  | cons x t =>
    have := congrArg List.length h1.2
    simp at this

end

/-! ### `int_to_decimal_string` -/

/-- The path through `Decimal` is taken without the C `_decimal` too. -/
def itdsW1 (_ : Bool) (strf : Int → Py (List Char)) (n : Int) : Py (List Char) := intToDecimalStringB true strf n
/-- An exception of `str` gives `'0'`. -/
def itdsW2 (cdec : Bool) (strf : Int → Py (List Char)) (n : Int) : Py (List Char) :=
  match intToDecimalStringB cdec strf n with
  | .error _ => .ok ['0']
  | r => r
/-- No sign. -/
def itdsW3 (cdec : Bool) (strf : Int → Py (List Char)) (n : Int) : Py (List Char) := intToDecimalStringB cdec strf n.natAbs

theorem pieces_ne : ∀ (f n w : Nat), w < f → ∃ m, m ∈ pieces f n w
  | 0, _, _, h => by omega
  | f + 1, n, w, h => by
    rw [pieces]
    have := shr1 w
    split
    · exact ⟨n, by simp⟩
    · obtain ⟨m, hm⟩ := pieces_ne f (n % 10 ^ (w >>> 1)) (w >>> 1) (by omega)
      exact ⟨m, List.mem_append_right _ hm⟩

theorem bits_pow (k : Nat) : bitLength (2 ^ k) > k := by
  apply Decidable.byContradiction
  intro hc
  have h1 := lt_two_pow_bitLength' (2 ^ k)
  have h2 : 2 ^ bitLength (2 ^ k) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem itdsW1_refuted : ¬IntToDecimalStringIs itdsW1 := by
  intro h
  obtain ⟨N, hN⟩ : ∃ N : Nat, bitLength N > 450000 := ⟨_, bits_pow 450000⟩
  have hb : bitLength (N : Int).natAbs > 450000 := by rw [Int.natAbs_natCast]; exact hN
  have h1 := (h false (fun _ => .error .stopIteration) .stopIteration N (fun _ => Or.inr rfl)).2 (fun h => by cases h.2)
  obtain ⟨m, hm⟩ := pieces_ne _ (N : Int).natAbs _ (Nat.lt_succ_self (digitGuess (bitLength (N : Int).natAbs)))
  have h2 := h1.2 ⟨m, hm, rfl⟩
  have h3 := (intToDecimalStringAny_proven true (fun _ => .error .stopIteration) .stopIteration N (fun _ => Or.inr rfl)).1
    ⟨hb, rfl⟩
  unfold itdsW1 at h2
  rw [h3] at h2
  cases h2
theorem itdsW2_refuted : ¬IntToDecimalStringIs itdsW2 := fun h =>
  absurd (((h false (fun _ => .error .stopIteration) .stopIteration 5 (fun _ => Or.inr rfl)).2 (fun h => by cases h.2)).2
    ⟨5, by decide +kernel, rfl⟩) (by decide +kernel)
theorem itdsW3_refuted : ¬IntToDecimalStringIs itdsW3 := fun h =>
  absurd (((h false (fun m => .ok (Nat.toDigits 10 m.natAbs)) .stopIteration (-5) (fun _ => Or.inl rfl)).2 (fun h => by cases h.2)).1
    fun _ _ => rfl) (by decide +kernel)

/-! ### `_int2digits` -/

/-- One more digit at the top. -/
def i2dW1 (a n : Nat) : Py (List Nat) := do return (← int2digits a n) ++ [0]
/-- `[0]` for 0. -/
def i2dW2 (a n : Nat) : Py (List Nat) := if a = 0 then .ok [0] else int2digits a n
/-- The highest digit first. -/
def i2dW3 (a n : Nat) : Py (List Nat) := do return (← int2digits a n).reverse
/-- `a` as the only digit. -/
def i2dW4 (a _ : Nat) : Py (List Nat) := .ok (if a = 0 then [] else [a])

theorem i2dW1_refuted : ¬Int2DigitsIs i2dW1 := by
  intro h
  obtain ⟨l, h1, -, -, -, h2, -⟩ := h 5 2 (by decide)
  have : i2dW1 5 2 = .ok [1, 1, 0] := by decide +kernel
  rw [this] at h1; cases h1; exact h2 0 rfl rfl
theorem i2dW2_refuted : ¬Int2DigitsIs i2dW2 := by
  intro h
  obtain ⟨l, h1, -, -, -, h2, -⟩ := h 0 2 (by decide)
  have : i2dW2 0 2 = .ok [0] := by decide +kernel
  rw [this] at h1; cases h1; exact h2 0 rfl rfl
theorem i2dW3_refuted : ¬Int2DigitsIs i2dW3 := by
  intro h
  obtain ⟨l, h1, -, h2, -⟩ := h 6 2 (by decide)
  have : i2dW3 6 2 = .ok [1, 2] := by decide +kernel
  rw [this] at h1; cases h1; exact absurd h2 (by decide +kernel)
theorem i2dW4_refuted : ¬Int2DigitsIs i2dW4 := by
  intro h
  obtain ⟨l, h1, h2, -⟩ := h 6 2 (by decide)
  have : i2dW4 6 2 = .ok [6] := by decide +kernel
  rw [this] at h1; cases h1; exact absurd (h2 6 (by simp)) (by decide)

/-! ### `int_divmod` -/

/-- No check of `b == 0`. -/
def divmodW1 (a b : Int) : Py (Int × Int) := if b = 0 then .ok (0, a) else intDivmod a b
/-- Truncation. -/
def divmodW2 (a b : Int) : Py (Int × Int) := if b = 0 then .error (.zeroDivisionError "division by zero") else .ok (a.tdiv b, a.tmod b)
/-- The remainder keeps its sign for a negative `b`. -/
def divmodW3 (a b : Int) : Py (Int × Int) := if b < 0 then intDivmod (-a) (-b) else intDivmod a b

theorem divmodW1_refuted : ¬IntDivmodIs divmodW1 := fun h =>
  absurd ((h 1 0).1 rfl) (by decide +kernel)
theorem divmodW2_refuted : ¬IntDivmodIs divmodW2 := by
  intro h
  obtain ⟨q, r, h1, -, h2, -⟩ := (h (-1) 2).2 (by decide)
  have : divmodW2 (-1) 2 = .ok (0, -1) := by decide +kernel
  rw [this] at h1; cases h1; exact absurd h2 (by decide +kernel)
theorem divmodW3_refuted : ¬IntDivmodIs divmodW3 := by
  intro h
  obtain ⟨q, r, h1, -, -, h2⟩ := (h 3 (-2)).2 (by decide)
  have : divmodW3 3 (-2) = .ok (-2, 1) := by decide +kernel
  rw [this] at h1; cases h1; exact absurd h2 (by decide +kernel)

end PyLean.LongObj
