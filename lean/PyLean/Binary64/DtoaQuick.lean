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

end DQ

end PyLean.Binary64
