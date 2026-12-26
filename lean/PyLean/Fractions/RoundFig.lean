import PyLean.Fractions.FormatF

/-!
The rounding helpers of `Fraction.__format__`: `_round_to_exponent` (fractions.py:73-99) and
`_round_to_figures` (fractions.py:102-138), each result pinned for every input.
-/

namespace PyLean.Fractions

open PyLean

/-- `_round_to_exponent(n, d, exponent, no_neg_zero)` for every `n`, `d > 0` (its documented
precondition), `exponent` and flag: with `R` the integer nearest to `n/d / 10**exponent`, ties
to even, the significand is `|R|`; the sign is that of `n`, also when `R` is 0, unless
`no_neg_zero` asks for the sign of `R`. -/
def RoundToExponentExact : Prop :=
  ∀ (n d e : Int) (z : Bool), 0 < d →
    ∃ R : Int, HalfEven R (n * 10 ^ (-e).toNat) (d * 10 ^ e.toNat) ∧
      roundToExponent n d e z = (if z then decide (R < 0) else decide (n < 0), (R.natAbs : Int))

theorem p10 (k : Nat) : (0 : Int) < 10 ^ k := Int.pow_pos (by decide)

theorem roundToExponentExact_proven : RoundToExponentExact := by
  intro n d e z hd
  by_cases he : e ≥ 0
  · have h0 : (-e).toNat = 0 := by omega
    refine ⟨_, by
      have := roundToExponent_halfEven n (d * 10 ^ e.toNat) (Int.mul_pos hd (p10 _))
      simpa only [h0, Int.pow_zero, Int.mul_one] using this, ?_⟩
    simp only [roundToExponent, he, ↓reduceIte]
  · have h0 : e.toNat = 0 := by omega
    refine ⟨_, by
      have := roundToExponent_halfEven (n * 10 ^ (-e).toNat) d hd
      simpa only [h0, Int.pow_zero, Int.mul_one] using this, ?_⟩
    simp only [roundToExponent, he, ↓reduceIte]
    cases z
    · have hp := p10 (-e).toNat
      have : decide (n * 10 ^ (-e).toNat < 0) = decide (n < 0) := by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        constructor
        · intro h; apply Int.lt_of_not_ge; intro hn
          have := Int.mul_nonneg hn (Int.le_of_lt hp); omega
        · intro h; exact Int.mul_neg_of_neg_of_pos h hp
      simp [this]
    · rfl

/-! ## Comparing with powers of ten -/

/-- `10**k <= a/b`, for ints `a`, `b > 0` and any int `k`. -/
def PowLe (k a b : Int) : Prop := b * 10 ^ k.toNat ≤ a * 10 ^ (-k).toNat
/-- `a/b <= 10**k`. -/
def LePow (a b k : Int) : Prop := a * 10 ^ (-k).toNat ≤ b * 10 ^ k.toNat

theorem scale_iff {k : Int} {p q : Nat} (h : k = (p : Int) - q) (a b : Int) :
    b * 10 ^ k.toNat ≤ a * 10 ^ (-k).toNat ↔ b * 10 ^ p ≤ a * 10 ^ q := by
  by_cases hk : 0 ≤ k
  · have h1 : (-k).toNat = 0 := by omega
    have h2 : p = k.toNat + q := by omega
    rw [h1, h2, Int.pow_add, ← Int.mul_assoc, Int.pow_zero, Int.mul_one]
    exact ⟨fun h => mul_le_mul_r h (Int.le_of_lt (p10 _)), fun h => le_of_mul_le_mul_r h (p10 _)⟩
  · have h1 : k.toNat = 0 := by omega
    have h2 : q = (-k).toNat + p := by omega
    rw [h1, h2, Int.pow_add, ← Int.mul_assoc, Int.pow_zero, Int.mul_one]
    exact ⟨fun h => mul_le_mul_r h (Int.le_of_lt (p10 _)), fun h => le_of_mul_le_mul_r h (p10 _)⟩

theorem powLe_iff {k : Int} {p q : Nat} (h : k = (p : Int) - q) (a b : Int) :
    PowLe k a b ↔ b * 10 ^ p ≤ a * 10 ^ q := scale_iff h a b
theorem lePow_iff {k : Int} {p q : Nat} (h : k = (p : Int) - q) (a b : Int) :
    LePow a b k ↔ a * 10 ^ q ≤ b * 10 ^ p := by
  have := scale_iff (k := -k) (p := q) (q := p) (by omega) b a
  simpa only [LePow, Int.neg_neg] using this

/-! ## String comparison of digit strings -/

theorem val_cons (c : Char) (t : List Char) (h : Asc (c :: t)) :
    digitsValue (c :: t) = (c.toNat - 48) * 10 ^ t.length + digitsValue t := by
  have hc := h c (by simp)
  have h1 : Asc [c] := by intro x hx; simp at hx; subst hx; exact hc
  have := digitsValue_split [c] t h1 (fun x hx => h x (by simp [hx]))
  rw [List.singleton_append] at this
  rw [this]
  congr 2
  simp [digitsValue, digitStep, (ascii_digit_props hc).2.1]

theorem val_lt (l : List Char) (h : Asc l) : digitsValue l < 10 ^ l.length := by
  induction l with
  | nil => simp [digitsValue]
  | cons c t ih =>
    have hc := h c (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [val_cons c t h]
    simp only [List.length_cons, Nat.pow_succ]
    have : (c.toNat - 48) * 10 ^ t.length ≤ 9 * 10 ^ t.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem strLe_iff (s t : List Char) (hs : Asc s) (ht : Asc t) :
    strLe s t = true ↔ digitsValue s * 10 ^ t.length < digitsValue t * 10 ^ s.length ∨
      (digitsValue s * 10 ^ t.length = digitsValue t * 10 ^ s.length ∧ s.length ≤ t.length) := by
  induction s generalizing t with
  | nil =>
    simp only [strLe, digitsValue, List.foldl_nil, Nat.zero_mul, List.length_nil, Nat.pow_zero,
      Nat.mul_one, Nat.zero_le, and_true, true_iff]
    omega
  | cons c s ih =>
    cases t with
    | nil => simp [strLe, digitsValue]
    | cons d t =>
      have hc := hs c (by simp)
      have hd := ht d (by simp)
      have hs' : Asc s := fun x hx => hs x (by simp [hx])
      have ht' : Asc t := fun x hx => ht x (by simp [hx])
      have ih := ih t hs' ht'
      have hvs := val_lt s hs'
      have hvt := val_lt t ht'
      rw [val_cons c s hs, val_cons d t ht]
      have hlt : (c < d) ↔ c.toNat < d.toNat := by rw [Char.lt_def, UInt32.lt_iff_toNat_lt]; rfl
      simp only [strLe, List.length_cons, Nat.pow_succ]
      have hps : 0 < 10 ^ s.length := Nat.pow_pos (by decide)
      have hpt : 0 < 10 ^ t.length := Nat.pow_pos (by decide)
      generalize digitsValue s = vs at *
      generalize digitsValue t = vt at *
      generalize hP : 10 ^ s.length = P at *
      generalize hQ : 10 ^ t.length = Q at *
      -- the two products, over the common factor `10`
      have e1 : ((c.toNat - 48) * P + vs) * (Q * 10) = 10 * ((c.toNat - 48) * (P * Q) + vs * Q) := by grind
      have e2 : ((d.toNat - 48) * Q + vt) * (P * 10) = 10 * ((d.toNat - 48) * (P * Q) + vt * P) := by grind
      rw [e1, e2]
      have b1 : vs * Q < P * Q := Nat.mul_lt_mul_of_pos_right hvs hpt
      have b2 : vt * P < P * Q := by rw [Nat.mul_comm P Q]; exact Nat.mul_lt_mul_of_pos_right hvt hps
      by_cases h1 : c < d
      · have h1' := hlt.mp h1
        have := Nat.mul_le_mul_right (P * Q) (show (c.toNat - 48) + 1 ≤ d.toNat - 48 by omega)
        rw [Nat.add_mul] at this
        simp only [h1, ↓reduceIte, true_iff]
        left; omega
      · by_cases h2 : c = d
        · subst h2
          simp only [h1, ↓reduceIte]
          rw [ih]
          constructor
          · rintro (h | ⟨h, h'⟩)
            · left; omega
            · right; exact ⟨by omega, by omega⟩
          · rintro (h | ⟨h, h'⟩)
            · left; omega
            · right; exact ⟨by omega, by omega⟩
        · have h3 : d.toNat < c.toNat := by
            have h4 : ¬ c.toNat < d.toNat := fun h => h1 (hlt.mpr h)
            have h5 : c.toNat ≠ d.toNat := fun h => h2 (Char.toNat_inj.mp h)
            omega
          have := Nat.mul_le_mul_right (P * Q) (show (d.toNat - 48) + 1 ≤ c.toNat - 48 by omega)
          rw [Nat.add_mul] at this
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, false_iff]
          omega

/-! ## Digit counts -/

theorem numDigits_le_iff {n k : Nat} (hk : 0 < k) : numDigits n ≤ k ↔ n < 10 ^ k :=
  Nat.length_toDigits_le_iff (by decide) hk

theorem numDigits_pos (n : Nat) : 0 < numDigits n := List.length_pos_iff.mpr (D_ne_nil n)

theorem lt_pow_numDigits (n : Nat) : n < 10 ^ numDigits n := (numDigits_le_iff (numDigits_pos n)).mp (Nat.le_refl _)

theorem pow_le_of_numDigits {n : Nat} (hn : 0 < n) : 10 ^ (numDigits n - 1) ≤ n := by
  rcases Nat.lt_or_ge 1 (numDigits n) with h | h
  · apply Nat.le_of_not_lt; intro hc
    have := (numDigits_le_iff (n := n) (k := numDigits n - 1) (by omega)).mpr hc
    omega
  · have : numDigits n - 1 = 0 := by omega
    rw [this]; exact hn

theorem numDigits_eq {n k : Nat} (h1 : 10 ^ k ≤ n) (h2 : n < 10 ^ (k + 1)) : numDigits n = k + 1 := by
  have a := (numDigits_le_iff (n := n) (k := k + 1) (by omega)).mpr h2
  have b := lt_pow_numDigits n
  apply Nat.le_antisymm a
  apply Nat.lt_of_not_le; intro hc
  have := Nat.pow_le_pow_right (show 0 < 10 by decide) hc
  omega

/-! ## Half-even rounding and bounds -/

theorem halfEven_neg {R N D : Int} (h : HalfEven R N D) : HalfEven (-R) (-N) D := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : -N - -R * D = -(N - R * D) := by grind
  unfold HalfEven; rw [e]
  exact ⟨by omega, by omega, fun h => by have := h3 (by omega); omega⟩

theorem halfEven_ge {R N D K : Int} (hD : 0 < D) (h : HalfEven R N D) (hK : K * D ≤ N) : K ≤ R := by
  apply Int.le_of_not_gt; intro hc
  have := mul_le_mul_r (show R + 1 ≤ K by omega) (Int.le_of_lt hD)
  have h2 := h.2.1
  grind

theorem halfEven_le {R N D K : Int} (hD : 0 < D) (h : HalfEven R N D) (hK : N ≤ K * D) : R ≤ K := by
  apply Int.le_of_not_gt; intro hc
  have := mul_le_mul_r (show K + 1 ≤ R by omega) (Int.le_of_lt hD)
  have h2 := h.1
  grind

theorem halfEven_abs_bounds {R N D : Int} {K L : Nat} (hD : 0 < D) (h : HalfEven R N D)
    (h1 : (K : Int) * D ≤ N.natAbs) (h2 : (N.natAbs : Int) ≤ L * D) : K ≤ R.natAbs ∧ R.natAbs ≤ L := by
  rcases Int.lt_or_le N 0 with hn | hn
  · have h' := halfEven_neg h
    have a := halfEven_ge (K := K) hD h' (by omega)
    have b := halfEven_le (K := L) hD h' (by omega)
    omega
  · have a := halfEven_ge (K := K) hD h (by omega)
    have b := halfEven_le (K := L) hD h (by omega)
    omega

/-! ## `_round_to_figures` -/

/-- `_round_to_figures(n, d, f)` for every `n`, `d > 0` and `f >= 1` (its documented
preconditions).

`n = 0` gives `(False, 0, 1 - f)`. An `n` or `d` past the 4300-digit limit is `str()`'s
`ValueError`. Otherwise let `m` be the int with `10**(m-1) <= |n|/d <= 10**m`; when `|n|/d` is
itself a power of ten two such `m` exist, and it is the larger one if `d <= |n|`, else the
smaller. Let `R` be `n/d / 10**(m-f)` rounded to an int, ties to even, so that
`10**(f-1) <= |R| <= 10**f`. If `|R|` has more than 4300 digits, `str()` raises the
`ValueError`; if `|R|` is `10**f` the result is `(n < 0, 10**(f-1), m-f+1)`, otherwise it is
`(n < 0, |R|, m-f)`. -/
def RoundToFiguresExact : Prop :=
  ∀ (n d : Int) (f : Nat), 0 < d → 1 ≤ f →
    (n = 0 → roundToFigures n d f = .ok (false, 0, 1 - (f : Int))) ∧
    (n ≠ 0 → numDigits n.natAbs > maxStrDigits ∨ numDigits d.natAbs > maxStrDigits →
      roundToFigures n d f = .error (.valueError limitToStrMsg)) ∧
    (n ≠ 0 → numDigits n.natAbs ≤ maxStrDigits → numDigits d.natAbs ≤ maxStrDigits →
      ∃ m R : Int, PowLe (m - 1) n.natAbs d ∧ LePow n.natAbs d m ∧
        (LePow n.natAbs d (m - 1) → d ≤ n.natAbs) ∧ (PowLe m n.natAbs d → (n.natAbs : Int) < d) ∧
        HalfEven R (n * 10 ^ (-(m - f)).toNat) (d * 10 ^ (m - f).toNat) ∧
        10 ^ (f - 1) ≤ R.natAbs ∧ R.natAbs ≤ 10 ^ f ∧
        roundToFigures n d f =
          if numDigits R.natAbs > maxStrDigits then .error (.valueError limitToStrMsg)
          else if R.natAbs = 10 ^ f then .ok (decide (n < 0), 10 ^ (f - 1), m - f + 1)
          else .ok (decide (n < 0), (R.natAbs : Int), m - f))

theorem roundToFiguresExact_proven : RoundToFiguresExact := by
  intro n d f hd hf
  refine ⟨fun h => by simp [roundToFigures, h, pure, Except.pure], fun hn h => ?_, fun hn h1 h2 => ?_⟩
  · by_cases ha : numDigits n.natAbs > maxStrDigits
    · simp [roundToFigures, hn, strInt, ha, bind, Except.bind]
    · have hb : numDigits d.natAbs > maxStrDigits := by rcases h with h | h; exact absurd h ha; exact h
      simp [roundToFigures, hn, strInt, ha, hb, bind, Except.bind]
  obtain ⟨b, rfl⟩ : ∃ b : Nat, d = b := ⟨d.natAbs, by omega⟩
  simp only [Int.natAbs_natCast] at h2 ⊢
  generalize ha : n.natAbs = a at *
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hcmp := strLe_iff (D b) (D a) (asc_D b) (asc_D a)
  rw [digitsValue_D, digitsValue_D] at hcmp
  change _ ↔ b * 10 ^ numDigits a < a * 10 ^ numDigits b ∨
    (b * 10 ^ numDigits a = a * 10 ^ numDigits b ∧ numDigits b ≤ numDigits a) at hcmp
  have a1 := pow_le_of_numDigits ha0
  have a2 := lt_pow_numDigits a
  have b1 := pow_le_of_numDigits hb0
  have b2 := lt_pow_numDigits b
  have la := numDigits_pos a
  have lb := numDigits_pos b
  let m : Int := (numDigits a : Int) - numDigits b + (if strLe (D b) (D a) then 1 else 0)
  have hstrn : strInt (a : Int) = .ok (D a) := by
    simp [strInt, Nat.not_lt.mpr h1]
  have hstrd : strInt (b : Int) = .ok (D b) := by
    simp [strInt, Nat.not_lt.mpr h2]
  -- products of the bounds
  have P1 : 10 ^ (numDigits a - 1) * 10 ^ numDigits b ≤ a * 10 ^ numDigits b := Nat.mul_le_mul_right _ a1
  have P2 : a * 10 ^ numDigits b < 10 ^ numDigits a * 10 ^ numDigits b :=
    Nat.mul_lt_mul_of_pos_right a2 (Nat.pow_pos (by decide))
  have P3 : 10 ^ (numDigits b - 1) * 10 ^ numDigits a ≤ b * 10 ^ numDigits a := Nat.mul_le_mul_right _ b1
  have P4 : b * 10 ^ numDigits a < 10 ^ numDigits b * 10 ^ numDigits a :=
    Nat.mul_lt_mul_of_pos_right b2 (Nat.pow_pos (by decide))
  have Ea : 10 ^ numDigits a = 10 * 10 ^ (numDigits a - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have Eb : 10 ^ numDigits b = 10 * 10 ^ (numDigits b - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have Q1 : 10 ^ numDigits a * 10 ^ numDigits b = 10 * (10 ^ (numDigits a - 1) * 10 ^ numDigits b) := by
    rw [Ea]; exact Nat.mul_assoc _ _ _
  have Q2 : 10 ^ numDigits b * 10 ^ numDigits a = 10 * (10 ^ (numDigits b - 1) * 10 ^ numDigits a) := by
    rw [Eb]; exact Nat.mul_assoc _ _ _
  have Q3 : 10 ^ numDigits b * 10 ^ numDigits a = 10 ^ numDigits a * 10 ^ numDigits b := Nat.mul_comm _ _
  have S1 : b * 10 ^ (numDigits a + 1) = 10 * (b * 10 ^ numDigits a) := by rw [Nat.pow_succ]; grind
  have S2 : a * 10 ^ (numDigits b + 1) = 10 * (a * 10 ^ numDigits b) := by rw [Nat.pow_succ]; grind
  have cast : ∀ x y p q : Nat, ((x : Int) * 10 ^ p ≤ (y : Int) * 10 ^ q) ↔ x * 10 ^ p ≤ y * 10 ^ q := by
    intro x y p q
    rw [← Int.ofNat_le]; simp only [Int.natCast_mul, Int.natCast_pow]; rfl
  have hm : PowLe (m - 1) a b ∧ LePow a b m ∧ (LePow a b (m - 1) → (b : Int) ≤ a) ∧
      (PowLe m a b → (a : Int) < b) := by
    by_cases hc : strLe (D b) (D a) = true
    · have hc' := hcmp.mp hc
      have hme : m = (numDigits a : Int) - numDigits b + 1 := by simp only [m, hc, ↓reduceIte]
      rw [powLe_iff (p := numDigits a) (q := numDigits b) (by omega), lePow_iff (p := numDigits a + 1) (q := numDigits b) (by omega),
        lePow_iff (p := numDigits a) (q := numDigits b) (by omega), powLe_iff (p := numDigits a + 1) (q := numDigits b) (by omega),
        cast, cast, cast, cast]
      refine ⟨by omega, by omega, fun h => ?_, fun h => by omega⟩
      have hl : numDigits b ≤ numDigits a := by omega
      have he : b * 10 ^ numDigits a = a * 10 ^ numDigits b := by omega
      have := Nat.mul_le_mul_left b (Nat.pow_le_pow_right (show 0 < 10 by decide) hl)
      rw [he] at this
      have := Nat.le_of_mul_le_mul_right this (Nat.pow_pos (by decide))
      omega
    · have hc' : ¬ _ := fun h => hc (hcmp.mpr h)
      have hme : m = (numDigits a : Int) - numDigits b := by simp only [m, hc]; simp
      rw [powLe_iff (p := numDigits a) (q := numDigits b + 1) (by omega), lePow_iff (p := numDigits a) (q := numDigits b) (by omega),
        lePow_iff (p := numDigits a) (q := numDigits b + 1) (by omega), powLe_iff (p := numDigits a) (q := numDigits b) (by omega),
        cast, cast, cast, cast]
      refine ⟨by omega, by omega, fun h => by omega, fun h => ?_⟩
      have hl : numDigits a < numDigits b := by omega
      have he : b * 10 ^ numDigits a = a * 10 ^ numDigits b := by omega
      have := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (show 1 < 10 by decide) hl) ha0
      rw [← he] at this
      have := Nat.lt_of_mul_lt_mul_right this
      omega
  obtain ⟨R, hR, hr⟩ := roundToExponentExact_proven n b (m - f) false hd
  have hD : (0 : Int) < b * 10 ^ (m - f).toNat := Int.mul_pos hd (p10 _)
  have habs : ((n * 10 ^ (-(m - f)).toNat).natAbs : Int) = a * 10 ^ (-(m - f)).toNat := by
    rw [Int.natAbs_mul, ha, Int.natAbs_pow]; simp
  have hbd := halfEven_abs_bounds (K := 10 ^ (f - 1)) (L := 10 ^ f) hD hR
    (by
      rw [habs]
      have := (powLe_iff (k := m - 1) (p := (m - f).toNat + (f - 1)) (q := (-(m - f)).toNat) (by omega) a b).mp hm.1
      rw [Int.pow_add] at this
      rw [Int.natCast_pow]; simp only [Int.cast_ofNat_Int]; grind)
    (by
      rw [habs]
      have := (lePow_iff (k := m) (p := (m - f).toNat + f) (q := (-(m - f)).toNat) (by omega) a b).mp hm.2.1
      rw [Int.pow_add] at this
      rw [Int.natCast_pow]; simp only [Int.cast_ofNat_Int]; grind)
  refine ⟨m, R, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, hR, hbd.1, hbd.2, ?_⟩
  have hexp : (((D a).length : Int) - (D b).length + (if strLe (D b) (D a) then 1 else 0)) - f = m - f := rfl
  simp only [roundToFigures, hn, ↓reduceIte, ha, hstrn, hstrd, bind, Except.bind, hexp, hr, Bool.false_eq_true]
  by_cases hl : numDigits R.natAbs > maxStrDigits
  · simp only [strInt, Int.natAbs_natCast, hl, ↓reduceIte]
  · have hlen : (R.natAbs = 10 ^ f ∧ numDigits R.natAbs = f + 1) ∨ (R.natAbs ≠ 10 ^ f ∧ numDigits R.natAbs ≠ f + 1) := by
      by_cases he : R.natAbs = 10 ^ f
      · exact Or.inl ⟨he, numDigits_eq (by omega) (by rw [he, Nat.pow_succ]; have := Nat.pow_pos (n := f) (show 0 < 10 by decide); omega)⟩
      · have := (numDigits_le_iff (n := R.natAbs) (k := f) (by omega)).mpr (by omega)
        exact Or.inr ⟨he, by omega⟩
    have hs : strInt (R.natAbs : Int) = .ok (D R.natAbs) := by simp [strInt, hl]
    simp only [hs, hl, ↓reduceIte]
    rcases hlen with ⟨he, hle⟩ | ⟨he, hle⟩
    · have hle' : (D (10 ^ f)).length = f + 1 := by rw [← he]; exact hle
      simp only [hle', he, ↓reduceIte, pure, Except.pure]
      congr 3
      rw [pyDiv_of_nonneg _ (by decide)]
      have : ((10 ^ f : Nat) : Int) = 10 ^ (f - 1) * 10 := by
        rw [Int.natCast_pow, ← Int.pow_succ]; congr 1; omega
      rw [this, Int.mul_ediv_cancel _ (by decide)]
    · have hle' : (D R.natAbs).length ≠ f + 1 := hle
      simp only [hle', he, ↓reduceIte, pure, Except.pure]

/-- What formatting needs besides: the significand passed `str()`, and the decimal exponent is
small. -/
theorem roundToFigures_ok {n d : Int} {f : Nat} (hd : 0 < d) (hf : 1 ≤ f) {neg : Bool} {S e : Int}
    (h : roundToFigures n d f = .ok (neg, S, e)) :
    0 ≤ S ∧ numDigits S.natAbs ≤ maxStrDigits ∧ (e + f).natAbs ≤ 4302 := by
  have h0 := roundToFiguresExact_proven n d f hd hf
  by_cases hn : n = 0
  · rw [h0.1 hn] at h; cases h
    refine ⟨by omega, by decide, by omega⟩
  by_cases hbig : numDigits n.natAbs > maxStrDigits ∨ numDigits d.natAbs > maxStrDigits
  · rw [h0.2.1 hn hbig] at h; cases h
  obtain ⟨m, R, k1, k2, -, -, -, -, k5, k6⟩ := h0.2.2 hn (by omega) (by omega)
  rw [k6] at h
  clear h0 k6
  split at h
  · cases h
  rename_i hl
  obtain ⟨b, rfl⟩ : ∃ b : Nat, d = b := ⟨d.natAbs, by omega⟩
  simp only [Int.natAbs_natCast] at hbig
  have a2 := (numDigits_le_iff (n := n.natAbs) (k := 4300) (by decide)).mp (by unfold maxStrDigits at hbig; omega)
  have b2 := (numDigits_le_iff (n := b) (k := 4300) (by decide)).mp (by unfold maxStrDigits at hbig; omega)
  have cast : ∀ x y p q : Nat, ((x : Int) * 10 ^ p ≤ (y : Int) * 10 ^ q) ↔ x * 10 ^ p ≤ y * 10 ^ q := by
    intro x y p q
    rw [← Int.ofNat_le]; simp only [Int.natCast_mul, Int.natCast_pow]; rfl
  have hm : m.natAbs ≤ 4301 := by
    apply Nat.le_of_not_lt; intro hc
    rcases Int.lt_or_le m 0 with hm0 | hm0
    · unfold LePow at k2
      rw [cast] at k2
      have e0 : m.toNat = 0 := by omega
      rw [e0, Nat.pow_zero, Nat.mul_one] at k2
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show 4300 ≤ (-m).toNat by omega)
      have := Nat.mul_le_mul (show 1 ≤ n.natAbs by omega) this
      omega
    · unfold PowLe at k1
      rw [cast] at k1
      have e0 : (-(m - 1)).toNat = 0 := by omega
      rw [e0, Nat.pow_zero, Nat.mul_one] at k1
      have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show 4300 ≤ (m - 1).toNat by omega)
      have := Nat.mul_le_mul (show 1 ≤ b by omega) this
      omega
  split at h
  · rename_i he
    cases h
    refine ⟨Int.le_of_lt (p10 _), ?_, by omega⟩
    have h1 : ((10 : Int) ^ (f - 1)).natAbs = 10 ^ (f - 1) := by rw [Int.natAbs_pow]; rfl
    rw [h1]
    have hk : 0 < maxStrDigits := by decide
    rw [numDigits_le_iff hk]
    have := (numDigits_le_iff (n := R.natAbs) hk).mp (by omega)
    have := Nat.pow_le_pow_right (show 0 < 10 by decide) (show f - 1 ≤ f by omega)
    omega
  · cases h
    exact ⟨by omega, by simpa using hl, by omega⟩

end PyLean.Fractions
