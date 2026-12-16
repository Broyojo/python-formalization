import PyLean.Binary64.FloatPack4

/-!
Exact steps. `hash`, `float.hex` and `PyFloat_Pack2` take a double apart with `frexp`,
`ldexp`, multiplications by powers of two, truncations and subtractions of the integer
part. Each of these lands on a number that binary64 holds exactly, so the rounding in
`F64` does nothing. The lemmas here say so, one operation at a time, for values of the
form `N * 2 ^ e` with `N < 2 ^ 53` and `-1074 ≤ e ≤ 971`.
-/

namespace PyLean.Binary64

open PyLean F64

/-- `y` is a finite float with the exact value `q`. -/
def HasVal (y : F64) (q : Rat) : Prop := y.isFinite = true ∧ y.toRat = q

theorem hasVal_self {x : F64} (hx : x.isFinite = true) : HasVal x x.toRat := ⟨hx, rfl⟩

theorem hasVal_zero (s : Bool) : HasVal (zero s) 0 := ⟨zero_isFinite s, zero_toRat s⟩

theorem grid_nonneg (N : Nat) (e : Int) : 0 ≤ (N : Rat) * pw e :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))

theorem grid_lt_limit {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he2 : e ≤ 971) :
    (N : Rat) * pw e < overflowLimit := by
  have h1 : (N : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
  have h1' : ((2 ^ 53 - 1 : Nat) : Rat) = 9007199254740991 := by simp
  rw [h1'] at h1
  have h2 : pw e ≤ pw 971 := pw_le he2
  have h3 : (N : Rat) * pw e ≤ (N : Rat) * pw 971 :=
    Rat.mul_le_mul_of_nonneg_left h2 Rat.natCast_nonneg
  have h4 : (N : Rat) * pw 971 ≤ 9007199254740991 * pw 971 :=
    Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos _))
  have h5 : pw 971 = 2 * pw 970 := by rw [show (971 : Int) = 970 + 1 from rfl, pw_succ]
  have hlim : overflowLimit = 18014398509481983 * pw 970 := by
    unfold overflowLimit; congr 1
  have hL := pw_pos 970
  rw [hlim]
  rw [h5] at h4 h3
  revert h3 h4 hL
  generalize pw 970 = t
  generalize pw e = u
  intro h3 h4 hL
  have h6 : (9007199254740991 : Rat) * (2 * t) < 18014398509481983 * t := by grind
  have h7 := Rat.le_trans h3 h4
  grind

/-- `±N * 2 ^ e` rounds to itself. -/
theorem ofRat_grid (s : Bool) {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) :
    HasVal (ofRat (if s then -((N : Rat) * pw e) else (N : Rat) * pw e))
      (if s then -((N : Rat) * pw e) else (N : Rat) * pw e) := by
  have hv := grid_nonneg N e
  have hb := grid_lt_limit hN he2
  have he : binary64.etiny ≤ e := by simp [Fmt.etiny, binary64]; omega
  cases s
  · have hb' : Rat.abs ((N : Rat) * pw e) < overflowLimit := by rw [abs_of_nonneg hv]; exact hb
    exact ⟨(ofRat_isFinite _).2 hb', ofRat_exact ⟨N, e, hN, he, Or.inl rfl⟩ hb'⟩
  · have hb' : Rat.abs (-((N : Rat) * pw e)) < overflowLimit := by
      rw [abs_neg, abs_of_nonneg hv]; exact hb
    exact ⟨(ofRat_isFinite _).2 hb', ofRat_exact ⟨N, e, hN, he, Or.inr rfl⟩ hb'⟩

theorem ofRat_grid_pos {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) :
    HasVal (ofRat ((N : Rat) * pw e)) ((N : Rat) * pw e) :=
  ofRat_grid false hN he1 he2

theorem mul_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) {N : Nat}
    {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) (hq : qa * qb = (N : Rat) * pw e) :
    HasVal (F64.mul a b) (qa * qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  rw [mul_of_finite hfa hfb]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_grid_pos hN he1 he2

theorem div_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) (hbz : qb ≠ 0)
    {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971)
    (hq : qa / qb = (N : Rat) * pw e) :
    HasVal (F64.div a b) (qa / qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  have hz : b.isZero = false := by
    cases h : b.isZero
    · rfl
    · exact absurd (toRat_of_isZero h) hbz
  rw [div_of_finite hfa hfb hz]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_grid_pos hN he1 he2

theorem sub_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) {N : Nat}
    {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) (hq : qa - qb = (N : Rat) * pw e) :
    HasVal (F64.sub a b) (qa - qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  have hfn : b.neg.isFinite = true := by rw [neg_isFinite]; exact hfb
  unfold F64.sub
  rw [add_of_finite hfa hfn, toRat_neg]
  have e : a.toRat + -b.toRat = a.toRat - b.toRat := (Rat.sub_eq_add_neg _ _).symm
  rw [e]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_grid_pos hN he1 he2

theorem add_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) {N : Nat}
    {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971) (hq : qa + qb = (N : Rat) * pw e) :
    HasVal (F64.add a b) (qa + qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  rw [add_of_finite hfa hfb]
  split
  · rename_i h; rw [h]; exact hasVal_zero _
  · rw [hq]; exact ofRat_grid_pos hN he1 he2

theorem neg_hasVal {a : F64} {q : Rat} (ha : HasVal a q) : HasVal a.neg (-q) := by
  obtain ⟨hf, rfl⟩ := ha
  exact ⟨by rw [neg_isFinite]; exact hf, toRat_neg a⟩

theorem ldexp_hasVal {x : F64} {q : Rat} (hx : HasVal x q) {n : Int} (hn1 : -2200 ≤ n)
    (hn2 : n ≤ 2200) {N : Nat} {e : Int} (hN : N < 2 ^ 53) (he1 : -1074 ≤ e) (he2 : e ≤ 971)
    (hq : q * pw n = (N : Rat) * pw e) :
    HasVal (F64.ldexp x n) (q * pw n) := by
  obtain ⟨hf, rfl⟩ := hx
  unfold F64.ldexp
  by_cases hz : x.isZero = true
  · simp only [hf, hz, Bool.not_true, Bool.or_true, ↓reduceIte]
    rw [toRat_of_isZero hz, Rat.zero_mul]
    exact ⟨hf, toRat_of_isZero hz⟩
  · have hz' : x.isZero = false := by simpa using hz
    have h1 : ¬ (2200 < n) := by omega
    have h2 : ¬ (n < -2200) := by omega
    simp only [hf, hz', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h1, h2,
      dyadic_eq]
    have e1 : x.toRat * (((1 : Nat) : Rat) * pw n) = x.toRat * pw n := by
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    rw [e1, hq]
    exact ofRat_grid_pos hN he1 he2

theorem isZero_of_hasVal {y : F64} {q : Rat} (h : HasVal y q) : y.isZero = decide (q = 0) := by
  obtain ⟨hf, rfl⟩ := h
  cases hz : y.isZero
  · have : y.toRat ≠ 0 := fun h0 => by rw [(isZero_iff_toRat hf).2 h0] at hz; cases hz
    simp [this]
  · simp [toRat_of_isZero hz]

theorem eq_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) :
    F64.eq a b = decide (qa = qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  exact eq_of_finite hfa hfb

theorem lt_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) :
    F64.lt a b = decide (qa < qb) := by
  obtain ⟨hfa, rfl⟩ := ha
  obtain ⟨hfb, rfl⟩ := hb
  exact lt_of_finite hfa hfb

theorem gt_hasVal {a b : F64} {qa qb : Rat} (ha : HasVal a qa) (hb : HasVal b qb) :
    F64.gt a b = decide (qb < qa) := lt_hasVal hb ha

/-- The integer part, toward zero, of a nonnegative value. -/
theorem truncInt_of_nonneg {y : F64} {q : Rat} (h : HasVal y q) (hq : 0 ≤ q) :
    y.truncInt = q.floor := by
  obtain ⟨hf, rfl⟩ := h
  unfold truncInt floorInt ceilInt
  cases hs : y.sign
  · rfl
  · simp only [↓reduceIte]
    have hv := toRat_of_finite hf
    rw [hs] at hv
    simp only [↓reduceIte] at hv
    have h0 := mantVal_nonneg y
    have hz : y.toRat = 0 := by grind
    rw [hz]; rfl

theorem ofInt_hasVal {n : Int} (h : n.natAbs < 2 ^ 53) : HasVal (ofInt n) n := ofInt_small h

/-- `N / 2 ^ k` split into its integer part and the rest. -/
theorem nat_split (N k : Nat) :
    (N : Rat) * pw (-(k : Int)) = ((N / 2 ^ k : Nat) : Rat) + ((N % 2 ^ k : Nat) : Rat) * pw (-(k : Int)) := by
  have h := Nat.div_add_mod N (2 ^ k)
  have hc : (N : Rat) = ((2 ^ k : Nat) : Rat) * ((N / 2 ^ k : Nat) : Rat) + ((N % 2 ^ k : Nat) : Rat) := by
    rw [← Rat.natCast_mul, ← Rat.natCast_add, h]
  have hp : ((2 ^ k : Nat) : Rat) * pw (-(k : Int)) = 1 := by
    rw [← pw_natCast, ← pw_add, show (k : Int) + -(k : Int) = 0 by omega, pw_zero]
  rw [hc, Rat.add_mul]
  congr 1
  rw [Rat.mul_comm (((2 ^ k : Nat) : Rat)), Rat.mul_assoc, hp, Rat.mul_one]

theorem rest_lt_one {R k : Nat} (h : R < 2 ^ k) : (R : Rat) * pw (-(k : Int)) < 1 := by
  have hp : ((2 ^ k : Nat) : Rat) * pw (-(k : Int)) = 1 := by
    rw [← pw_natCast, ← pw_add, show (k : Int) + -(k : Int) = 0 by omega, pw_zero]
  have h1 : (R : Rat) < ((2 ^ k : Nat) : Rat) := Rat.natCast_lt_natCast.2 h
  rw [← hp]
  exact (Rat.mul_lt_mul_right (pw_pos _)).2 h1

theorem floor_nat_pw (N k : Nat) : ((N : Rat) * pw (-(k : Int))).floor = ((N / 2 ^ k : Nat) : Int) := by
  rw [nat_split]
  apply floor_eq_of
  · have := grid_nonneg (N % 2 ^ k) (-(k : Int))
    rw [Rat.intCast_natCast]; grind
  · have := rest_lt_one (R := N % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))
    rw [Rat.intCast_natCast]; grind

/-- Truncating a nonnegative exact value and subtracting the integer part are both exact:
`bits = (unsigned short)f` and `f - bits` of floatobject.c:1964-1967, or `y` and `m - y` of
pyhash.c:115-116. -/
theorem trunc_frac {y : F64} {N : Nat} {e : Int} (hy : HasVal y ((N : Rat) * pw e)) (hN : N < 2 ^ 53)
    (he : -1074 ≤ e) (hw : (N : Rat) * pw e < ((2 ^ 53 : Nat) : Rat)) :
    ∃ B : Nat, y.truncInt = (B : Int) ∧ (B : Rat) ≤ (N : Rat) * pw e ∧ (N : Rat) * pw e < (B : Rat) + 1 ∧
      HasVal (F64.sub y (F64.ofInt (B : Int))) ((N : Rat) * pw e - B) := by
  rcases Int.lt_or_le e 0 with hlt | hge
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = -(k : Int) := ⟨(-e).toNat, by omega⟩
    have ht : y.truncInt = ((N / 2 ^ k : Nat) : Int) := by
      rw [truncInt_of_nonneg hy (grid_nonneg _ _), floor_nat_pw]
    have hsplit := nat_split N k
    have hB : N / 2 ^ k < 2 ^ 53 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN
    have hyv := ofInt_hasVal (n := ((N / 2 ^ k : Nat) : Int)) (hB : N / 2 ^ k < 2 ^ 53)
    have hR : N % 2 ^ k < 2 ^ 53 := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hN
    have hq : (N : Rat) * pw (-(k : Int)) - (((N / 2 ^ k : Nat) : Int) : Rat) =
        ((N % 2 ^ k : Nat) : Rat) * pw (-(k : Int)) := by
      rw [hsplit, Rat.intCast_natCast]; grind
    have hsub := sub_hasVal hy hyv hR he (by omega) hq
    have h0 := grid_nonneg (N % 2 ^ k) (-(k : Int))
    have h1 := rest_lt_one (R := N % 2 ^ k) (Nat.mod_lt _ (Nat.two_pow_pos k))
    refine ⟨N / 2 ^ k, ht, ?_, ?_, ?_⟩
    · rw [hsplit]; grind
    · rw [hsplit]; grind
    · rw [Rat.intCast_natCast] at hsub; exact hsub
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, e = (k : Int) := ⟨e.toNat, by omega⟩
    have hI : (N : Rat) * pw (k : Int) = ((N * 2 ^ k : Nat) : Rat) := by
      rw [pw_natCast, Rat.natCast_mul]
    rw [hI] at hy hw ⊢
    have hI53 : N * 2 ^ k < 2 ^ 53 := Rat.natCast_lt_natCast.1 hw
    have ht : y.truncInt = ((N * 2 ^ k : Nat) : Int) := by
      rw [truncInt_of_nonneg hy Rat.natCast_nonneg, ← Rat.intCast_natCast, Rat.floor_intCast]
    have hyv := ofInt_hasVal (n := ((N * 2 ^ k : Nat) : Int)) (hI53 : N * 2 ^ k < 2 ^ 53)
    have hq : ((N * 2 ^ k : Nat) : Rat) - (((N * 2 ^ k : Nat) : Int) : Rat) = ((0 : Nat) : Rat) * pw 0 := by
      rw [Rat.intCast_natCast, Rat.sub_self]; simp
    have hsub := sub_hasVal hy hyv (by decide) (by decide) (by decide) hq
    refine ⟨N * 2 ^ k, ht, Rat.le_refl, by grind, ?_⟩
    rw [Rat.intCast_natCast] at hsub; exact hsub

/-- Constants as exact values. -/
theorem d0_hasVal : HasVal d0 0 := hasVal_zero false
theorem d1_hasVal : HasVal d1 1 := by unfold HasVal; decide +kernel
theorem d2_hasVal : HasVal d2 2 := by unfold HasVal; decide +kernel
theorem d16_hasVal : HasVal d16 16 := by unfold HasVal; decide +kernel
theorem dHalf_hasVal : HasVal dHalf ((1 : Nat) * pw (-1)) := by unfold HasVal; decide +kernel

/-- `frexp` of a finite nonzero float: `±mant / 2 ^ b` and `lsbExp + b`, with `b` the bit
length of the significand. -/
theorem frexp_hasVal {x : F64} (hx : x.isFinite = true) (hz : x.isZero = false) :
    HasVal (F64.frexp x).1 (if x.sign then -((x.mant : Rat) * pw (-((Nat.log2 x.mant + 1 : Nat) : Int)))
      else (x.mant : Rat) * pw (-((Nat.log2 x.mant + 1 : Nat) : Int))) ∧
    (F64.frexp x).2 = x.lsbExp + ((Nat.log2 x.mant + 1 : Nat) : Int) := by
  have hb : Nat.log2 x.mant + 1 ≤ 53 := by
    have := mant_lt x
    have h2 : Nat.log2 x.mant < 53 := (Nat.log2_lt (by have := mant_pos_of_not_zero hz; omega)).2 this
    omega
  have hm : mkRat x.mant (2 ^ (Nat.log2 x.mant + 1)) =
      (x.mant : Rat) * pw (-((Nat.log2 x.mant + 1 : Nat) : Int)) := by
    rw [← dyadic_eq]; rfl
  simp only [F64.frexp, hx, hz, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hm]
  constructor
  · exact ofRat_grid x.sign (mant_lt x) (by omega) (by omega)
  all_goals first | trivial | rfl

end PyLean.Binary64
