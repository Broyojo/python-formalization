import PyLean.Binary64.DtoaMode2

/-!
The floating-point quick path of `_Py_dg_dtoa` in mode 2 (dtoa.c:2401-2497) writes only
digits, at most `ilim` of them.

Rounding to nearest is monotone (`ofRat_mono`), so the scaled value `u / 10 ** k` that
`quickScale` computes (dtoa.c:2410-2433) is monotone in `u` for each `k` (`quickScale_le`).
-/

namespace PyLean.Binary64
open F64

namespace DQ

theorem qnan_notFinite : qnan.isFinite = false := by decide +kernel

/-- Round to nearest is monotone. -/
theorem ofRat_mono {q q' : Rat} (h : q ≤ q') (hf : (ofRat q).isFinite = true)
    (hf' : (ofRat q').isFinite = true) : (ofRat q).toRat ≤ (ofRat q').toRat := by
  apply Rat.not_lt.1
  intro hc
  have ra := toRat_rep hf
  have rb := toRat_rep hf'
  by_cases h1 : q ≤ (ofRat q').toRat
  · exact Rat.not_le.2 hc (Dk.rnd_le rb h1 hf)
  by_cases h2 : (ofRat q).toRat ≤ q'
  · exact Rat.not_le.2 hc (Dk.rnd_ge ra h2 hf')
  have n1 := ofRat_nearest_rep q hf rb
  have n2 := ofRat_nearest_rep q' hf' ra
  have h1' := Rat.not_le.1 h1
  have h2' := Rat.not_le.1 h2
  rw [abs_of_nonpos (by grind : q - (ofRat q).toRat ≤ 0), abs_of_nonneg (by grind : 0 ≤ q - (ofRat q').toRat)] at n1
  rw [abs_of_nonneg (by grind : 0 ≤ q' - (ofRat q').toRat), abs_of_nonpos (by grind : q' - (ofRat q).toRat ≤ 0)] at n2
  have hq : q = q' := by grind
  subst hq
  exact absurd hc (by simp)

/-- `a` is a finite nonnegative double below `b`, whenever `b` is finite. -/
def Le (a b : F64) : Prop := b.isFinite = true → a.isFinite = true ∧ 0 ≤ a.toRat ∧ a.toRat ≤ b.toRat

theorem ofRat_nonneg {q : Rat} (h : 0 ≤ q) (hf : (ofRat q).isFinite = true) : 0 ≤ (ofRat q).toRat :=
  Dk.rnd_ge rep_zero h hf

theorem mul_le {a b c : F64} (hc : c.isFinite = true) (hc0 : 0 < c.toRat) (h : Le a b) :
    Le (F64.mul a c) (F64.mul b c) := by
  intro hm
  have hb : b.isFinite = true := by
    rcases classify b with h1 | h1 | h1
    · exact h1
    · exfalso
      have hz : c.isZero = false := by
        cases hcz : c.isZero
        · rfl
        · rw [toRat_of_isZero hcz] at hc0; exact absurd hc0 (by decide)
      unfold F64.mul at hm
      simp [isNaN_false_of_finite hc, h1, hz] at hm
      rcases classify b with h2 | h2 | h2
      · rw [isInf_false_of_finite h2] at h1; cases h1
      · have : b.isNaN = false := by
          cases hn : b.isNaN
          · rfl
          · rw [isNaN_eq] at hn; rw [isInf_eq] at h1; omega
        simp [this] at hm
        rw [inf_isFinite] at hm; cases hm
      · rw [isNaN_eq] at h2; rw [isInf_eq] at h1; omega
    · exfalso
      unfold F64.mul at hm
      simp [h1, qnan_notFinite] at hm
  obtain ⟨ha, a0, ab⟩ := h hb
  have hc0' := Rat.le_of_lt hc0
  rw [mul_of_finite ha hc]
  rw [mul_of_finite hb hc] at hm ⊢
  have p1 : 0 ≤ a.toRat * c.toRat := Rat.mul_nonneg a0 hc0'
  have p2 : a.toRat * c.toRat ≤ b.toRat * c.toRat := Rat.mul_le_mul_of_nonneg_right ab hc0'
  by_cases hbz : b.toRat * c.toRat = 0
  · have haz : a.toRat * c.toRat = 0 := by grind
    simp only [haz, hbz, ↓reduceIte]
    exact ⟨zero_isFinite _, by rw [zero_toRat]; decide, by rw [zero_toRat, zero_toRat]; decide⟩
  · simp only [hbz, ↓reduceIte] at hm ⊢
    have hlim := (ofRat_isFinite _).1 hm
    by_cases haz : a.toRat * c.toRat = 0
    · simp only [haz, ↓reduceIte]
      exact ⟨zero_isFinite _, by rw [zero_toRat]; decide, by rw [zero_toRat]; exact ofRat_nonneg (by grind) hm⟩
    · simp only [haz, ↓reduceIte]
      have hfa : (ofRat (a.toRat * c.toRat)).isFinite = true := by
        apply (ofRat_isFinite _).2
        rw [abs_of_nonneg p1]; rw [abs_of_nonneg (Rat.le_trans p1 p2)] at hlim; grind
      exact ⟨hfa, ofRat_nonneg p1 hfa, ofRat_mono p2 hfa hm⟩

theorem div_le {a b c : F64} (hc : c.isFinite = true) (hc0 : 0 < c.toRat) (h : Le a b) :
    Le (F64.div a c) (F64.div b c) := by
  intro hm
  have hz : c.isZero = false := by
    cases hcz : c.isZero
    · rfl
    · rw [toRat_of_isZero hcz] at hc0; exact absurd hc0 (by decide)
  have hb : b.isFinite = true := by
    rcases classify b with h1 | h1 | h1
    · exact h1
    · exfalso
      have hn : b.isNaN = false := by
        cases hn : b.isNaN
        · rfl
        · rw [isNaN_eq] at hn; rw [isInf_eq] at h1; omega
      unfold F64.div at hm
      simp [isNaN_false_of_finite hc, h1, hn, isInf_false_of_finite hc] at hm
      rw [inf_isFinite] at hm; cases hm
    · exfalso
      unfold F64.div at hm
      simp [h1, qnan_notFinite] at hm
  obtain ⟨ha, a0, ab⟩ := h hb
  rw [div_of_finite ha hc hz]
  rw [div_of_finite hb hc hz] at hm ⊢
  have p1 : 0 ≤ a.toRat / c.toRat := by
    rw [Rat.div_def]; exact Rat.mul_nonneg a0 (Rat.le_of_lt (Rat.inv_pos.2 hc0))
  have p2 : a.toRat / c.toRat ≤ b.toRat / c.toRat := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right ab (Rat.le_of_lt (Rat.inv_pos.2 hc0))
  by_cases hbz : b.toRat / c.toRat = 0
  · have haz : a.toRat / c.toRat = 0 := by grind
    simp only [haz, hbz, ↓reduceIte]
    exact ⟨zero_isFinite _, by rw [zero_toRat]; decide, by rw [zero_toRat, zero_toRat]; decide⟩
  · simp only [hbz, ↓reduceIte] at hm ⊢
    have hlim := (ofRat_isFinite _).1 hm
    by_cases haz : a.toRat / c.toRat = 0
    · simp only [haz, ↓reduceIte]
      exact ⟨zero_isFinite _, by rw [zero_toRat]; decide, by rw [zero_toRat]; exact ofRat_nonneg (by grind) hm⟩
    · simp only [haz, ↓reduceIte]
      have hfa : (ofRat (a.toRat / c.toRat)).isFinite = true := by
        apply (ofRat_isFinite _).2
        rw [abs_of_nonneg p1]; rw [abs_of_nonneg (Rat.le_trans p1 p2)] at hlim; grind
      exact ⟨hfa, ofRat_nonneg p1 hfa, ofRat_mono p2 hfa hm⟩

theorem bigtens_pos : ∀ i, i < 5 → (bigtens i).isFinite = true ∧ 0 < (bigtens i).toRat := by
  decide +kernel

theorem tens_pos : ∀ i, i < 16 → (tens i).isFinite = true ∧ 0 < (tens i).toRat := by
  decide +kernel

/-- The multiplications by `bigtens[i]` of dtoa.c:2415-2418 and :2428-2431 keep `Le`. -/
theorem fold_le (j : Nat) : ∀ (l : List Nat), (∀ i ∈ l, i < 5) → ∀ (a b : F64 × Nat), Le a.1 b.1 →
    Le (l.foldl (fun (st : F64 × Nat) i =>
      if (j / 2 ^ i) &&& 1 != 0 then (F64.mul st.1 (bigtens i), st.2 + 1) else st) a).1
      (l.foldl (fun (st : F64 × Nat) i =>
      if (j / 2 ^ i) &&& 1 != 0 then (F64.mul st.1 (bigtens i), st.2 + 1) else st) b).1 := by
  intro l
  induction l with
  | nil => intro _ a b h; exact h
  | cons i is ih =>
    intro hl a b h
    simp only [List.foldl_cons]
    apply ih (fun i' hi' => hl i' (by simp [hi']))
    obtain ⟨f, p⟩ := bigtens_pos i (hl i (by simp))
    split
    · exact mul_le f p h
    · exact h

def qsC (k : Int) : Bool := (k.toNat / 16) &&& Bletch != 0

def qsU1 (u : F64) (k : Int) : F64 := if qsC k then F64.div u (bigtens 4) else u

def qsJ (k : Int) : Nat := if qsC k then (k.toNat / 16) &&& (Bletch - 1) else k.toNat / 16

def qsDS (k : Int) : F64 :=
  ((List.range 5).foldl (fun (st : F64 × Nat) i =>
    if (qsJ k / 2 ^ i) &&& 1 != 0 then (F64.mul st.1 (bigtens i), st.2 + 1) else st)
    (tens (k.toNat &&& 0xf), if qsC k then 3 else 2)).1

theorem qs_pos (u : F64) {k : Int} (hk : 0 < k) : (quickScale u k).1 = F64.div (qsU1 u k) (qsDS k) := by
  unfold quickScale qsU1 qsDS qsJ qsC
  simp only [hk, ↓reduceIte]
  split <;> rfl

theorem qs_neg (u : F64) {k : Int} (hk : k < 0) : (quickScale u k).1 =
    ((List.range 5).foldl (fun (st : F64 × Nat) i =>
      if (((-k).toNat / 16) / 2 ^ i) &&& 1 != 0 then (F64.mul st.1 (bigtens i), st.2 + 1) else st)
      (F64.mul u (tens ((-k).toNat &&& 0xf)), 2)).1 := by
  unfold quickScale
  simp only [show ¬ (0 < k) by omega, ↓reduceIte,
    show (k != 0) = true by simp; omega]

theorem qs_zero (u : F64) : (quickScale u 0).1 = u := by
  unfold quickScale; simp

/-- `quickScale` is monotone in `u`, given that the divisor `qsDS k` is a positive double
when `k > 0`. -/
theorem quickScale_le {u v : F64} (k : Int) (hds : 0 < k → (qsDS k).isFinite = true ∧ 0 < (qsDS k).toRat)
    (h : Le u v) : Le (quickScale u k).1 (quickScale v k).1 := by
  rcases Int.lt_trichotomy k 0 with hk | hk | hk
  · rw [qs_neg u hk, qs_neg v hk]
    apply fold_le _ _ (fun i hi => by simpa using hi)
    obtain ⟨f, p⟩ := tens_pos ((-k).toNat &&& 0xf) (by
      have := Nat.and_le_right (n := (-k).toNat) (m := 0xf); omega)
    exact mul_le f p h
  · subst hk; rw [qs_zero, qs_zero]; exact h
  · rw [qs_pos u hk, qs_pos v hk]
    obtain ⟨f, p⟩ := hds hk
    apply div_le f p
    unfold qsU1
    split
    · obtain ⟨f4, p4⟩ := bigtens_pos 4 (by decide)
      exact div_le f4 p4 h
    · exact h

/-! ## The estimate leaves a margin below `10 ** (k + 1)` -/

open Dk in
def tbl2OK (n : Int) : Bool := n == 0 || decide (1 + 1 / 536870912 ≤ (10 : Rat) ^ n / pw (tblI n))

open Dk in
/-- No power of ten other than `1` lies within `2^-29` above a power of two. -/
theorem tbl2_all : (List.range 632).all (fun j => tbl2OK ((j : Int) - 323)) = true := by decide +kernel

theorem tbl2_at {n : Int} (h0 : -323 ≤ n) (h1 : n ≤ 308) : tbl2OK n = true := by
  have := List.all_eq_true.1 tbl2_all (n + 323).toNat (List.mem_range.2 (by omega))
  have e : (((n + 323).toNat : Nat) : Int) - 323 = n := by omega
  rw [e] at this; exact this

open Dk in
/-- The margin version of `k_core`: under the same hypotheses, with `n = floor(ds) + 1`,
`X < 10 ** n * (1 - 2^-31)`, except for `n = 0`, where `X < 1`. -/
theorem k_core_m {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1074 ≤ i) (hi1 : i ≤ 1023) {X : Rat} (hX1 : X < pw (i + 1))
    (hX2 : X ≤ (d.toRat + 1 / 2147483648) * pw i) :
    X < (10 : Rat) ^ ((dsF d i).toRat.floor + 1) * (1 - 1 / 2147483648) ∨
      ((dsF d i).toRat.floor + 1 = 0 ∧ X < 1) := by
  obtain ⟨-, hl, hu⟩ := ds_near hd hd1 hd2 (i := i) (by omega) (by omega)
  have hlt := Rat.lt_floor_add_one (dsF d i).toRat
  have hfl := Rat.floor_le (dsF d i).toRat
  have riu : (i : Rat) ≤ 1023 := by have := intR_le hi1; push_cast at this; exact this
  have hn309 : (dsF d i).toRat.floor + 1 ≤ 309 := by
    have : (dsF d i).toRat < 309 := by unfold dsE q1 q2 q3 at hu; grind
    have : (dsF d i).toRat.floor < 309 := Rat.floor_lt_iff.2 (by push_cast; exact this)
    omega
  generalize (dsF d i).toRat.floor + 1 = n at hlt hfl hn309 ⊢
  generalize (dsF d i).toRat = ds at hl hlt hu hfl
  unfold dsE at hl
  have hp := pw_pos i
  by_cases hb : (10 : Rat) ^ n < pw i
  · exfalso
    have := bottom (by omega) (by omega) hb
    unfold q1 q2 q3 at *; push_cast at hlt; grind
  have hb' := Rat.not_lt.1 hb
  by_cases h2 : (10 : Rat) ^ n < pw (i + 1)
  · left
    obtain ⟨r1, r2⟩ := n_range hi0 hi1 hb' h2
    have ht := tbl_at r1 r2
    simp only [tblOK, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    generalize tblI n = j at t1 t2 t3
    have hpj := pw_pos j
    have j1 : pw j ≤ (10 : Rat) ^ n := Rat.not_lt.1 fun h =>
      Rat.not_le.2 ((Rat.div_lt_iff hpj).2 (by rw [Rat.one_mul]; exact h)) t1
    have j2 : (10 : Rat) ^ n < pw (j + 1) := by
      rw [pw_succ]; exact (Rat.div_lt_iff hpj).1 t2
    have hij := pw_unique hb' h2 j1 j2
    subst hij
    have e10 : (10 : Rat) ^ n = (10 : Rat) ^ n / pw i * pw i := by
      rw [Rat.div_mul_cancel (pw_ne i)]
    rw [e10]
    generalize (10 : Rat) ^ n / pw i = r at t1 t2 t3
    have hd : d.toRat + 1 / 2147483648 < r * (1 - 1 / 2147483648) := by
      unfold q1 q2 q3 at *; push_cast at hlt; grind
    have := Rat.mul_lt_mul_of_pos_right hd hp
    grind
  · have h2' := Rat.not_lt.1 h2
    by_cases hn0 : n = 0
    · right
      subst hn0
      refine ⟨rfl, ?_⟩
      have : (10 : Rat) ^ (0 : Int) = 1 := by simp
      grind
    · left
      by_cases h309 : n = 309
      · subst h309
        have a1 := pw_le (show i + 1 ≤ 1024 by omega)
        have a2 : pw 1024 < (10 : Rat) ^ (309 : Int) * (1 - 1 / 2147483648) := by decide +kernel
        grind
      have hn1 : n ≤ 308 := by omega
      have hn0' : -323 ≤ n := by
        apply Int.not_lt.1; intro hc
        have a1 := ten_le (show n ≤ -324 by omega)
        have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1073) := by decide +kernel
        have a3 := pw_le (show -1073 ≤ i + 1 by omega)
        grind
      have ht := tbl_at hn0' hn1
      have ht2 := tbl2_at hn0' hn1
      simp only [tblOK, Bool.and_eq_true, decide_eq_true_eq] at ht
      simp only [tbl2OK] at ht2
      obtain ⟨⟨t1, t2⟩, -⟩ := ht
      generalize tblI n = j at t1 t2 ht2
      have hpj := pw_pos j
      have j2 : (10 : Rat) ^ n < pw (j + 1) := by
        rw [pw_succ]; exact (Rat.div_lt_iff hpj).1 t2
      have hij : i + 1 ≤ j := by
        apply Int.not_lt.1; intro hc
        have := pw_le (show j + 1 ≤ i + 1 by omega)
        grind
      have a1 := pw_le hij
      have e10 : (10 : Rat) ^ n = (10 : Rat) ^ n / pw j * pw j := by
        rw [Rat.div_mul_cancel (pw_ne j)]
      rw [e10]
      generalize (10 : Rat) ^ n / pw j = r at t1 t2 ht2
      have : pw j < r * (1 - 1 / 2147483648) * pw j := by
        have h3 : (1 : Rat) < r * (1 - 1 / 2147483648) := by grind
        have := Rat.mul_lt_mul_of_pos_right h3 hpj
        grind
      grind

/-- Two finite doubles `0 <= x < y` are at least `2^-53 * y` apart. -/
theorem lt_gap {x y : F64} (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 ≤ x.toRat)
    (hxy : x.toRat < y.toRat) : x.toRat ≤ y.toRat * (1 - 1 / 9007199254740992) := by
  have hys : y.sign = false := by
    cases h : y.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign hy h; grind
  by_cases hx00 : x.toRat = 0
  · rw [hx00]; have : 0 < y.toRat := by grind
    grind
  have hxs : x.sign = false := by
    cases h : x.sign
    · rfl
    · have := Dk.toRat_nonpos_of_sign hx h; grind
  have hxv := toRat_of_finite hx
  have hyv := toRat_of_finite hy
  simp only [hxs, hys, Bool.false_eq_true, ↓reduceIte] at hxv hyv
  have hA := mant_lt x
  have hB := mant_lt y
  have ha := lsbExp_ge x
  rw [hxv, hyv] at hxy ⊢
  rw [hxv] at hx0
  generalize x.mant = A at hA hxy hx0 ⊢
  by_cases hab : y.lsbExp ≤ x.lsbExp
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x.lsbExp - y.lsbExp by omega)
    have e : (A : Rat) * pw x.lsbExp = ((A * 2 ^ t : Nat) : Rat) * pw y.lsbExp := by
      rw [show x.lsbExp = (t : Int) + y.lsbExp by omega, pw_add, pw_natCast]; push_cast; grind
    rw [e] at hxy ⊢
    have hp := pw_pos y.lsbExp
    have h1 : ((A * 2 ^ t : Nat) : Rat) < (y.mant : Rat) := by
      apply Rat.not_le.1; intro h
      have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp); grind
    have h2 : A * 2 ^ t + 1 ≤ y.mant := Rat.natCast_lt_natCast.1 h1
    have h3 : ((A * 2 ^ t : Nat) : Rat) + 1 ≤ (y.mant : Rat) := by exact_mod_cast h2
    have h4 : (y.mant : Rat) < 9007199254740992 := by exact_mod_cast hB
    have h5 : ((A * 2 ^ t : Nat) : Rat) ≤ (y.mant : Rat) * (1 - 1 / 9007199254740992) := by grind
    have := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt hp)
    grind
  · have hb2 : y.bexp ≠ 0 := by
      intro h; unfold F64.lsbExp at hab; rw [h] at hab; omega
    have hm : y.mant = 2 ^ 52 + y.frac := by unfold F64.mant; simp [hb2]
    have hB2 : (4503599627370496 : Rat) ≤ (y.mant : Rat) := by
      rw [hm]; push_cast; have : (0 : Rat) ≤ (y.frac : Rat) := Rat.natCast_nonneg; grind
    have hA2 : (A : Rat) ≤ 9007199254740991 := by
      have : A ≤ 9007199254740991 := by omega
      exact_mod_cast this
    have hle := pw_le (show x.lsbExp ≤ y.lsbExp - 1 by omega)
    have hp := pw_pos y.lsbExp
    have e : pw (y.lsbExp - 1) = pw y.lsbExp / 2 := by
      rw [pw_sub, pw_one]; rfl
    rw [e] at hle
    have hA0 : (0 : Rat) ≤ (A : Rat) := Rat.natCast_nonneg
    have c1 : (A : Rat) * pw x.lsbExp ≤ 9007199254740991 * (pw y.lsbExp / 2) := by
      have := Rat.mul_le_mul_of_nonneg_left hle hA0
      have := Rat.mul_le_mul_of_nonneg_right hA2 (Rat.le_of_lt (pw_pos x.lsbExp))
      grind
    have c2 : 4503599627370496 * (1 - 1 / 9007199254740992) * pw y.lsbExp ≤
        (y.mant : Rat) * pw y.lsbExp * (1 - 1 / 9007199254740992) := by
      have := Rat.mul_le_mul_of_nonneg_right hB2 (Rat.le_of_lt hp)
      grind
    grind

open Dk in
/-- `k_sub` with the margin of `k_core_m`. -/
theorem k_sub_m {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp = 0)
    (hz : u.isZero = false) {i : Int}
    (hi : i = ((d2b u).2.2 : Int) + (d2b u).2.1 + ((Bias : Int) + (P - 1) - 1)) {x : Nat}
    (hx : x = if 32 < i then shl32 (word0 u) (64 - i).toNat ||| (word1 u / 2 ^ (i - 32).toNat)
      else shl32 (word1 u) (32 - i).toNat) :
    (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).isFinite = true ∧
    1 ≤ (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).toRat ∧
    (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).toRat < 2 ∧
    -1100 ≤ i - ((Bias : Int) + (P - 1) - 1 + 1) ∧ i - ((Bias : Int) + (P - 1) - 1 + 1) ≤ 1100 ∧
    (u.toRat < (10 : Rat) ^ ((dsF (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1))
      (i - ((Bias : Int) + (P - 1) - 1 + 1))).toRat.floor + 1) * (1 - 1 / 2147483648) ∨
     ((dsF (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1))
      (i - ((Bias : Int) + (P - 1) - 1 + 1))).toRat.floor + 1 = 0 ∧ u.toRat < 1)) := by
  obtain ⟨L, hL, l1, l2, f1, f2⟩ := sub_len hs hf hb hz
  rw [← hi] at hL
  subst hL
  obtain ⟨w1, w2, -⟩ := word_parts u
  simp only [hs, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at w1
  rw [w1, w2] at hx
  have hX := sub_x (f := u.frac) l1 l2 f1 f2
  simp only [← hx] at hX
  obtain ⟨x1, x2, x3, x4⟩ := hX
  obtain ⟨df, dv⟩ := sub_d2 x1 x2
  generalize setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1) = d2 at df dv ⊢
  have hc : ((Bias : Int) + (P - 1) - 1 + 1) = 1075 := by decide
  rw [hc]
  have p31 : pw (-31) = 1 / 2147483648 := by decide +kernel
  have xr1 : ((2 ^ 31 : Nat) : Rat) ≤ (x : Rat) := Rat.natCast_le_natCast.2 x1
  have xr2 : (x : Rat) < ((2 ^ 32 : Nat) : Rat) := Rat.natCast_lt_natCast.2 x2
  have d1 : 1 ≤ d2.toRat := by rw [dv, p31]; push_cast at xr1; grind
  have d2' : d2.toRat < 2 := by rw [dv, p31]; push_cast at xr2; grind
  refine ⟨df, d1, d2', by omega, by omega, ?_⟩
  have hu : u.toRat = (u.frac : Rat) * pw (-1074) := by
    rw [toRat_of_finite hf, hs]
    have hm : u.mant = u.frac := by unfold F64.mant; simp [hb]
    have hl : u.lsbExp = -1074 := by unfold F64.lsbExp; rw [hb]; rfl
    simp [hm, hl]
  apply k_core_m df d1 d2' (by omega) (by omega)
  · rw [hu, show (L : Int) - 1075 + 1 = (L : Int) + -1074 by omega, pw_add, pw_natCast]
    exact Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.2 f2) (pw_pos _)
  · rw [hu, dv]
    have e : ((x : Rat) * pw (-31) + 1 / 2147483648) * pw ((L : Int) - 1075) =
        ((x + 1 : Nat) : Rat) * pw (((L - 32 : Nat) : Int) + (-1074 - ((32 - L : Nat) : Int))) := by
      rw [show ((L - 32 : Nat) : Int) + (-1074 - ((32 - L : Nat) : Int)) = -31 + ((L : Int) - 1075) by omega,
        pw_add, p31]
      push_cast; grind
    rw [e]
    have h5 : ((u.frac * 2 ^ (32 - L) : Nat) : Rat) < (((x + 1) * 2 ^ (L - 32) : Nat) : Rat) :=
      Rat.natCast_lt_natCast.2 x4
    rw [Rat.natCast_mul, Rat.natCast_mul, ← pw_natCast, ← pw_natCast] at h5
    have h6 := Rat.mul_lt_mul_of_pos_right h5 (pw_pos (-1074 - ((32 - L : Nat) : Int)))
    rw [Rat.mul_assoc, Rat.mul_assoc, ← pw_add, ← pw_add,
      show ((32 - L : Nat) : Int) + (-1074 - ((32 - L : Nat) : Int)) = -1074 by omega] at h6
    exact Rat.le_of_lt h6

open Dk in
/-- `k_normal` with the margin of `k_core_m`. -/
theorem k_normal_m {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp ≠ 0) :
    (u.toRat < (10 : Rat) ^ ((dsF (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u))
      ((u.bexp : Int) - Bias)).toRat.floor + 1) * (1 - 1 / 2147483648) ∨
     ((dsF (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u))
      ((u.bexp : Int) - Bias)).toRat.floor + 1 = 0 ∧ u.toRat < 1)) := by
  obtain ⟨d2f, d2a, d2b⟩ := d2_facts hs
  have hv := d2_val hs hf hb
  have hbl := bexp_lt u
  have hfin := (isFinite_eq u).1 hf
  apply k_core_m d2f d2a d2b (by unfold Bias; omega) (by unfold Bias; omega)
  · rw [hv, pw_succ]
    have := pw_pos ((u.bexp : Int) - Bias)
    have := Rat.mul_lt_mul_of_pos_right d2b this
    grind
  · rw [hv]
    have := pw_pos ((u.bexp : Int) - Bias)
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt this)

/-! ## A bound on `u` for each `k` -/

/-- What the `k` of dtoa.c:2322-2330 leaves of `u`: `10 ** (k + 1)` less a relative `2^-53`
when `k` came from the exact `tens[k]` comparison (`-1 <= k <= 21`), less `2^-31` otherwise. -/
def qBnd (k : Int) : Rat :=
  (10 : Rat) ^ (k + 1) * (if -1 ≤ k ∧ k ≤ 21 then 1 - 1 / 9007199254740992 else 1 - 1 / 2147483648)

theorem qBnd_ge (K : Int) : (10 : Rat) ^ (K + 1) * (1 - 1 / 2147483648) ≤ qBnd K := by
  have hp : (0 : Rat) < (10 : Rat) ^ (K + 1) := Rat.zpow_pos (by decide)
  unfold qBnd
  split
  · have : (1 : Rat) - 1 / 2147483648 ≤ 1 - 1 / 9007199254740992 := by decide +kernel
    exact Rat.mul_le_mul_of_nonneg_left this (Rat.le_of_lt hp)
  · exact Rat.le_refl

open Dk in
theorem kOf_margin {u d : F64} (uf : u.isFinite = true) (hx0 : 0 ≤ u.toRat) (hd : d.isFinite = true)
    (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2) {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100)
    (hm : u.toRat < (10 : Rat) ^ ((dsF d i).toRat.floor + 1) * (1 - 1 / 2147483648) ∨
      ((dsF d i).toRat.floor + 1 = 0 ∧ u.toRat < 1)) :
    u.toRat ≤ qBnd (D2.kOf u d i).1 := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 hi1
  have hk1 := k1_floor f l u'
  unfold D2.kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hm
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hK22 : K ≤ 22 := by have := hc.2; unfold Ten_pmax at this; omega
    obtain ⟨t1, t2⟩ := tens_exact K.toNat (by omega)
    split
    · rename_i hl
      rw [lt_of_finite uf t1] at hl
      simp only [decide_eq_true_eq] at hl
      have g := lt_gap uf t1 hx0 hl
      simp only
      unfold qBnd
      rw [if_pos (by omega), show K - 1 + 1 = ((K.toNat : Nat) : Int) by omega, z10_nat, ← t2]
      exact g
    · simp only
      rcases hm with hm | hm
      · have := qBnd_ge K; grind
      · omega
  · simp only
    rcases hm with hm | ⟨hm0, hm1⟩
    · have := qBnd_ge K; grind
    · have hK : K = -1 := by omega
      subst hK
      have h1 : d1.isFinite = true ∧ d1.toRat = 1 := ⟨d1_hasVal.1, d1_hasVal.2⟩
      have g := lt_gap uf h1.1 hx0 (by rw [h1.2]; exact hm1)
      rw [h1.2] at g
      unfold qBnd
      rw [if_pos (by omega)]
      have : (10 : Rat) ^ ((-1 : Int) + 1) = 1 := by decide +kernel
      rw [this]
      exact g

open Dk in
/-- Below the overflow threshold the estimate gives `k <= 308`. -/
theorem kOf_le308 (u : F64) {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1023) : (D2.kOf u d i).1 ≤ 308 := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 (by omega)
  obtain ⟨-, -, hn⟩ := ds_near hd hd1 hd2 hi0 (by omega)
  have hk1 := k1_floor f l u'
  have riu : (i : Rat) ≤ 1023 := by have := intR_le hi1; push_cast at this; exact this
  have : (dsF d i).toRat < 309 := by unfold dsE q1 q2 q3 at hn; grind
  have hf : (dsF d i).toRat.floor < 309 := Rat.floor_lt_iff.2 (by push_cast; exact this)
  unfold D2.kOf
  simp only
  rw [hk1]
  generalize (dsF d i).toRat.floor = K at hf
  split
  · split <;> simp only <;> omega
  · simp only; omega

/-- For every nonzero finite positive double, `u <= qBnd k` with the `k` that `_Py_dg_dtoa`
computes. -/
theorem k_margin {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false) :
    u.toRat ≤ qBnd (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1 ∧
    (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1 ≤ 308 := by
  have hx0 : 0 ≤ u.toRat := by rw [toRat_of_finite uf, us]; exact mantVal_nonneg u
  unfold D2.tripOf
  rw [Dk.i0_eq us]
  by_cases hb : u.bexp = 0
  · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := Dk.k_sub us uf hb hz rfl rfl
    have hm := k_sub_m us uf hb hz rfl rfl
    refine ⟨kOf_margin uf hx0 a1 a2 a3 a4 a5 hm.2.2.2.2.2, ?_⟩
    obtain ⟨L, hL, -, l2, -⟩ := Dk.sub_len us uf hb hz
    have := (D2.k_up u a1 a2 a3 a4 a5).2 (by rw [hL]; unfold Bias P; omega)
    omega
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte]
    obtain ⟨d2f, d2a, d2b'⟩ := Dk.d2_facts (u := u) us
    have hbl := bexp_lt u
    have hfin := (isFinite_eq u).1 uf
    exact ⟨kOf_margin uf hx0 d2f d2a d2b' (by unfold Bias; omega) (by unfold Bias; omega) (k_normal_m us uf hb),
      kOf_le308 u d2f d2a d2b' (by unfold Bias; omega) (by unfold Bias; omega)⟩

/-! ## The per-`k` table -/

def maxD : F64 := F64.ofBits 0x7fefffffffffffff

theorem maxD_facts : maxD.isFinite = true ∧ maxD.toRat = 9007199254740991 * pw 971 := by decide +kernel

theorem toRat_le_maxD {x : F64} (hx : x.isFinite = true) (hs : x.sign = false) : x.toRat ≤ maxD.toRat := by
  rw [maxD_facts.2, toRat_of_finite hx, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h1 : (x.mant : Rat) ≤ 9007199254740991 := by
    have := mant_lt x
    have : x.mant ≤ 9007199254740991 := by omega
    exact_mod_cast this
  have hb := (isFinite_eq x).1 hx
  have hbl := bexp_lt x
  have h2 : pw x.lsbExp ≤ pw 971 := pw_le (by unfold F64.lsbExp; omega)
  have a := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos x.lsbExp))
  have b := Rat.mul_le_mul_of_nonneg_left h2 (show (0 : Rat) ≤ 9007199254740991 by decide)
  exact Rat.le_trans a b

/-- `qBnd k` rounded down to the `2^-1074` grid, capped at the largest double. -/
def qX (k : Int) : Rat := ((qBnd k * pw 1074).floor : Rat) / pw 1074

def qB (k : Int) : F64 := if maxD.toRat ≤ qX k then maxD else F64.ofRat (qX k)

def qOK (k : Int) : Bool :=
  (qB k).isFinite && (quickScale (qB k) k).1.isFinite && decide ((quickScale (qB k) k).1.toRat < 10) &&
    (decide (k ≤ 0) || ((qsDS k).isFinite && decide (0 < (qsDS k).toRat)))

set_option maxRecDepth 100000 in
/-- For each `k` the quick path can see, the scaled bound is below `10`. -/
theorem q_all : (List.range 633).all (fun j => qOK ((j : Int) - 324)) = true := by decide +kernel

theorem q_at {k : Int} (h0 : -324 ≤ k) (h1 : k ≤ 308) : qOK k = true := by
  have := List.all_eq_true.1 q_all (k + 324).toNat (List.mem_range.2 (by omega))
  have e : (((k + 324).toNat : Nat) : Int) - 324 = k := by omega
  rw [e] at this; exact this

/-- A double is on the `2^-1074` grid. -/
theorem grid_le {x : F64} (hx : x.isFinite = true) (hs : x.sign = false) {Q : Rat} (h : x.toRat ≤ Q) :
    x.toRat ≤ ((Q * pw 1074).floor : Rat) / pw 1074 := by
  have hv := toRat_of_finite hx
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
  have hl := lsbExp_ge x
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x.lsbExp + 1074 by omega)
  have hp := pw_pos 1074
  have e : x.toRat * pw 1074 = (((x.mant * 2 ^ t : Nat) : Int) : Rat) := by
    rw [hv, Rat.mul_assoc, ← pw_add, show x.lsbExp + 1074 = (t : Int) by omega, pw_natCast]
    push_cast; rfl
  have h2 : (((x.mant * 2 ^ t : Nat) : Int) : Rat) ≤ Q * pw 1074 := by
    rw [← e]; exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hp)
  have h3 := Rat.le_floor_iff.2 h2
  have h4 := Rat.intCast_le_intCast.2 h3
  rw [← e] at h4
  rw [D2.le_div' hp]; exact h4

theorem le_qB {x : F64} (hx : x.isFinite = true) (hs : x.sign = false) {k : Int} (h : x.toRat ≤ qBnd k) :
    Le x (qB k) := by
  intro hf
  have hx0 : 0 ≤ x.toRat := by rw [toRat_of_finite hx, hs]; exact mantVal_nonneg x
  refine ⟨hx, hx0, ?_⟩
  unfold qB at hf ⊢
  split
  · exact toRat_le_maxD hx hs
  · rename_i hc
    rw [if_neg hc] at hf
    exact Dk.rnd_ge (toRat_rep hx) (grid_le hx hs h) hf

/-- The first value the digit loop sees is below `10`: `u / 10 ** k` for the computed `k`. -/
theorem qs_lt10 {u : F64} (uf : u.isFinite = true) (us : u.sign = false) (hz : u.isZero = false) :
    (quickScale u (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1).1.isFinite = true ∧
    0 ≤ (quickScale u (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1).1.toRat ∧
    (quickScale u (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1).1.toRat < 10 := by
  obtain ⟨hm, h308⟩ := k_margin uf us hz
  have hK := D2.k_ns uf us hz
  generalize (D2.kOf u (D2.tripOf u (d2b u).2.1 (d2b u).2.2).1
      (D2.tripOf u (d2b u).2.1 (d2b u).2.2).2.1).1 = k at hm h308 hK ⊢
  have hlow := D2.pw_le_toRat uf us hz
  have hk0 : -324 ≤ k := by
    apply Int.not_lt.1; intro hc
    have a1 := Dk.ten_le (show k + 1 ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    grind
  have hq := q_at hk0 h308
  simp only [qOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨hB, hf⟩, hlt⟩, hds⟩ := hq
  have hle := quickScale_le k (fun hk => by
    rcases hds with h | h
    · omega
    · exact h) (le_qB uf us hm)
  obtain ⟨a, b, c⟩ := hle hf
  exact ⟨a, b, by grind⟩

/-! ## The digit loop -/

def y10 : F64 := F64.ofRat (10 - pw (-49))

theorem y10_facts : y10.isFinite = true ∧ y10.toRat = 10 - pw (-49) := by decide +kernel

theorem ten_hasVal : HasVal (F64.ofInt 10) 10 := ofInt_hasVal (n := 10) (by decide)

/-- `10 * w`, rounded, for a double `w` in `[0, 1)`, is a double in `[0, 10)`: dtoa.c:2479 and
the `dval(&u) *= 10.` of dtoa.c:2399. -/
theorem mul10 {w : F64} (wf : w.isFinite = true) (w0 : 0 ≤ w.toRat) (w1 : w.toRat < 1) :
    (F64.mul w (F64.ofInt 10)).isFinite = true ∧ 0 ≤ (F64.mul w (F64.ofInt 10)).toRat ∧
      (F64.mul w (F64.ofInt 10)).toRat < 10 := by
  obtain ⟨tf, tv⟩ := ten_hasVal
  have g := lt_gap wf d1_hasVal.1 w0 (by rw [d1_hasVal.2]; exact w1)
  rw [d1_hasVal.2] at g
  rw [mul_of_finite wf tf, tv]
  have q0 : 0 ≤ w.toRat * 10 := Rat.mul_nonneg w0 (by decide)
  have q1 : w.toRat * 10 ≤ 10 - 10 / 9007199254740992 := by
    have := Rat.mul_le_mul_of_nonneg_right g (show (0 : Rat) ≤ 10 by decide)
    grind
  by_cases hq : w.toRat * 10 = 0
  · simp only [hq, ↓reduceIte]
    exact ⟨zero_isFinite _, by rw [zero_toRat]; decide, by rw [zero_toRat]; decide⟩
  simp only [hq, ↓reduceIte]
  have hf : (ofRat (w.toRat * 10)).isFinite = true := by
    apply (ofRat_isFinite _).2
    rw [abs_of_nonneg q0]
    have : (10 : Rat) < overflowLimit := by decide +kernel
    grind
  refine ⟨hf, ofRat_nonneg q0 hf, ?_⟩
  obtain ⟨yf, yv⟩ := y10_facts
  have hp : pw (-49) = 16 / 9007199254740992 := by decide +kernel
  by_cases hy : w.toRat * 10 ≤ y10.toRat
  · have := Dk.rnd_le (toRat_rep yf) hy hf
    rw [yv, hp] at this; grind
  · apply Rat.not_le.1; intro hc
    have n := ofRat_nearest_rep (w.toRat * 10) hf (toRat_rep yf)
    have hy' := Rat.not_le.1 hy
    rw [yv, hp] at hy'
    rw [abs_of_nonpos (by grind : w.toRat * 10 - (ofRat (w.toRat * 10)).toRat ≤ 0),
      abs_of_nonneg (by grind : 0 ≤ w.toRat * 10 - y10.toRat), yv, hp] at n
    grind

/-- One step of dtoa.c:2475-2478: for a double `u` in `[0, 10)`, `L = (Long)u` is a digit and
`u - L` is exact, in `[0, 1)`. -/
theorem step {u : F64} (uf : u.isFinite = true) (u0 : 0 ≤ u.toRat) (u1 : u.toRat < 10) :
    isDigit (48 + u.truncInt.toNat) = true ∧ (F64.sub u (F64.ofInt u.truncInt)).isFinite = true ∧
      0 ≤ (F64.sub u (F64.ofInt u.truncInt)).toRat ∧ (F64.sub u (F64.ofInt u.truncInt)).toRat < 1 := by
  have hv : ∃ (N : Nat) (e : Int), N < 2 ^ 53 ∧ -1074 ≤ e ∧ u.toRat = (N : Rat) * pw e := by
    cases hs : u.sign
    · refine ⟨u.mant, u.lsbExp, mant_lt u, lsbExp_ge u, ?_⟩
      rw [toRat_of_finite uf, hs]; rfl
    · refine ⟨0, 0, by decide, by decide, ?_⟩
      have := Dk.toRat_nonpos_of_sign uf hs
      have : u.toRat = 0 := by grind
      rw [this]; simp
  obtain ⟨N, e, hN, he, hu⟩ := hv
  obtain ⟨B, hB, b1, b2, hsub⟩ := trunc_frac (y := u) ⟨uf, hu⟩ hN he (by
    rw [← hu]; have : (10 : Rat) < ((2 ^ 53 : Nat) : Rat) := by decide
    grind)
  rw [hB]
  rw [← hu] at b1 b2 hsub
  have hB9 : B ≤ 9 := by
    have : (B : Rat) < 10 := by grind
    have : (B : Rat) < ((10 : Nat) : Rat) := this
    have := Rat.natCast_lt_natCast.1 this
    omega
  refine ⟨?_, hsub.1, ?_, ?_⟩
  · simp [isDigit]; omega
  · rw [hsub.2]; grind
  · rw [hsub.2]; grind

/-- The digit loop of dtoa.c:2474-2490 writes digits only, at most `ilim` of them, when it
starts from a double in `[0, 10)`. -/
theorem quickDigits_ok (eps : F64) : ∀ (fuel : Nat) (ilim : Int) (i : Nat) (u : F64) (s : List Nat)
    (k : Int) (r : List Nat × Int), u.isFinite = true → 0 ≤ u.toRat → u.toRat < 10 →
    (∀ c ∈ s, isDigit c = true) → s.length + 1 = i → (i : Int) ≤ ilim →
    quickDigits eps fuel ilim i u s k = some r → D2.DigOK ilim r.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ h; simp [quickDigits] at h
  | succ fuel ih =>
    intro ilim i u s k r uf u0 u1 hs hl hi h
    obtain ⟨hd, wf, w0, w1⟩ := step uf u0 u1
    have hs' : ∀ c ∈ (48 + u.truncInt.toNat) :: s, isDigit c = true := by
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hd
      · exact hs c hc
    have hlen : (((48 + u.truncInt.toNat) :: s).length : Int) = i := by simp; omega
    unfold quickDigits at h
    simp only at h
    generalize (48 + u.truncInt.toNat) :: s = s' at hs' hlen h
    generalize F64.sub u (F64.ofInt u.truncInt) = w at wf w0 w1 h
    by_cases hz : w.isZero = true
    · simp only [hz, ↓reduceIte, beq_self_eq_true] at h
      split at h
      · cases h
        obtain ⟨a, b⟩ := D2.bumpUp_ok s' k (by intro h; rw [h] at hlen; simp at hlen; omega) hs'
        exact ⟨a, by omega⟩
      · split at h
        · cases h
          obtain ⟨a, b⟩ := D2.strip_ok s' hs'
          exact ⟨a, by simp only; omega⟩
        · cases h
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i he
        have hie : (i : Int) = ilim := by simpa using he
        split at h
        · cases h
          obtain ⟨a, b⟩ := D2.bumpUp_ok s' k (by intro h; rw [h] at hlen; simp at hlen; omega) hs'
          exact ⟨a, by omega⟩
        · split at h
          · cases h
            obtain ⟨a, b⟩ := D2.strip_ok s' hs'
            exact ⟨a, by simp only; omega⟩
          · cases h
      · rename_i he
        have hie : (i : Int) ≠ ilim := by simpa using he
        obtain ⟨m1, m2, m3⟩ := mul10 wf w0 w1
        exact ih ilim (i + 1) _ s' k r m1 m2 m3 hs' (by omega) (by omega) h

/-- The quick path of `_Py_dg_dtoa` in mode 2 writes digits only, at most `ilim` of them. -/
theorem quick_ok (x : F64) (hx : x.isFinite = true) : ∀ (k : Int) (kc : Bool) (ilim : Int)
    (r : List Nat × Int), x.abs.isZero = false →
    D2.kOf x.abs (D2.tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).1
      (D2.tripOf x.abs (d2b x.abs).2.1 (d2b x.abs).2.2).2.1 = (k, kc) →
    1 ≤ ilim → ilim ≤ 14 → dtoaQuick x.abs k ilim ilim ilim kc = some r → D2.DigOK ilim r.1 := by
  intro k kc ilim r hz hK hi _ h
  obtain ⟨us, uf, -⟩ := Dk.abs_facts hx
  have hq := qs_lt10 uf us hz
  rw [hK] at hq
  simp only at hq
  unfold dtoaQuick at h
  generalize quickScale x.abs k = Q at hq h
  obtain ⟨u1, ieps1⟩ := Q
  simp only at hq h
  obtain ⟨f1, a1, b1⟩ := hq
  have hn0 : (ilim == 0) = false := by simp; omega
  by_cases hc : (kc && F64.lt u1 d1 && decide (0 < ilim)) = true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨-, hlt⟩, -⟩ := hc
    rw [lt_of_finite f1 d1_hasVal.1, d1_hasVal.2] at hlt
    simp only [decide_eq_true_eq] at hlt
    simp only [show ¬ (ilim ≤ 0) by omega, ↓reduceIte, hn0, Bool.false_eq_true] at h
    obtain ⟨m1, m2, m3⟩ := mul10 f1 a1 hlt
    exact quickDigits_ok _ _ ilim 1 _ [] _ r m1 m2 m3 (by simp) rfl (by omega) h
  · rw [if_neg hc] at h
    simp only [hn0, Bool.false_eq_true, ↓reduceIte] at h
    exact quickDigits_ok _ _ ilim 1 _ [] _ r f1 a1 b1 (by simp) rfl (by omega) h

end DQ

end PyLean.Binary64
