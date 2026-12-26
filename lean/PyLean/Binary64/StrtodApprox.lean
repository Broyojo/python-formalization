import PyLean.Binary64.StrtodBigcomp

/-!
The initial approximation of `_Py_dg_strtod` (dtoa.c:1624-1687): multiplying or dividing the first
16 digits by powers of ten keeps the relative error below `40 * 2 ** -52`, which is far inside the
2048 ulps the correction loop needs.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

/-- `x` is a positive double within `n * 2 ** -52` of `q`, relatively. -/
structure Apx (n : Nat) (x : F64) (q : Rat) : Prop where
  fin : x.isFinite = true
  sgn : x.sign = false
  pos : 0 < q
  err : Rat.abs (x.toRat - q) ≤ (n : Rat) * pw (-52) * q

theorem sub_mul' (a b c : Rat) : (a - b) * c = a * c - b * c := by grind

theorem eps_facts : 0 < pw (-52) ∧ pw (-52) ≤ 1 / 1000000000000000 := by decide +kernel

theorem Apx.mono {n m : Nat} {x : F64} {q : Rat} (h : Apx n x q) (hm : n ≤ m) : Apx m x q := by
  refine ⟨h.fin, h.sgn, h.pos, Rat.le_trans h.err ?_⟩
  have h1 : (n : Rat) ≤ (m : Rat) := by exact_mod_cast hm
  exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos _))) (Rat.le_of_lt h.pos)

theorem Apx.two {n : Nat} {x : F64} {q : Rat} (h : Apx n x q) (hn : n ≤ 1000) :
    q ≤ 1001 / 1000 * x.toRat ∧ x.toRat ≤ 1001 / 1000 * q := by
  have h1 : (n : Rat) ≤ 1000 := by exact_mod_cast hn
  obtain ⟨e1, e2⟩ := eps_facts
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt e1)
  have h3 : (n : Rat) * pw (-52) ≤ 1 / 1000000000000 := by grind
  have h4 := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt h.pos)
  have a1 := DS.abs_sub_ge (a := x.toRat) (b := q)
  have a2 := DS.abs_sub_ge' (a := x.toRat) (b := q)
  have := h.err
  have := h.pos
  constructor <;> grind

/-- One rounding, away from the ends of the range. -/
theorem round_rel {r : Rat} (h1 : pw (-1022) ≤ r) (hf : (ofRat r).isFinite = true) :
    Rat.abs ((ofRat r).toRat - r) ≤ 5 / 8 * pw (-52) * r := by
  have h0 : 0 < r := DS.lt_le (pw_pos _) h1
  have hX := ofRat_mono_rep hf (rep_pw (by omega)) h1
  have hs := sign_ofRat (Rat.le_of_lt h0)
  have hz : (ofRat r).isZero = false := not_zero_of_pos (DS.lt_le (pw_pos _) hX)
  have he := round_err h0 hz hf
  have hb : 1 ≤ (ofRat r).bexp := bexp_ge_of_val hf hs (k := 1) (by omega) hX
  have hm : (4503599627370496 : Rat) ≤ ((ofRat r).mant : Rat) := by exact_mod_cast mant_ge hb
  have h2 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (pw_pos (ofRat r).lsbExp))
  rw [← DS.toRat_pos_eq hf hs] at h2
  have hh := DS.hiH_eq (ofRat r)
  have e : pw (-52) = 1 / 4503599627370496 := by decide +kernel
  have a1 := DS.abs_sub_ge (a := (ofRat r).toRat) (b := r)
  rw [e]
  have : 5 / 8 * (1 / 4503599627370496) * r = 5 / 36028797018963968 * r := by
    rw [show (5 / 8 * (1 / 4503599627370496) : Rat) = 5 / 36028797018963968 by decide +kernel]
  rw [this]
  grind

/-- Multiplying two relative errors, then rounding. -/
theorem mul_err {x y p q e : Rat} {a b : Nat} (hp : 0 < p) (hq : 0 < q) (he : 0 < e) (he2 : e ≤ 1 / 1000000000000000)
    (ha : a ≤ 100) (hb : b ≤ 100) (h1 : Rat.abs (x - p) ≤ (a : Rat) * e * p) (h2 : Rat.abs (y - q) ≤ (b : Rat) * e * q) :
    Rat.abs (x * y - p * q) ≤ ((a : Rat) + b + 1 / 4) * e * (p * q) := by
  have ha' : (a : Rat) ≤ 100 := by exact_mod_cast ha
  have hb' : (b : Rat) ≤ 100 := by exact_mod_cast hb
  have ha0 : (0 : Rat) ≤ (a : Rat) := Rat.natCast_nonneg
  have hb0 : (0 : Rat) ≤ (b : Rat) := Rat.natCast_nonneg
  obtain ⟨s, hs⟩ : ∃ s : Rat, x = p * (1 + s) := ⟨x / p - 1, by
    have := Rat.div_mul_cancel (a := x) (Rat.ne_of_gt hp); grind⟩
  obtain ⟨t, ht⟩ : ∃ t : Rat, y = q * (1 + t) := ⟨y / q - 1, by
    have := Rat.div_mul_cancel (a := y) (Rat.ne_of_gt hq); grind⟩
  have k1 : Rat.abs s ≤ (a : Rat) * e := by
    refine Rat.le_of_mul_le_mul_right (c := p) ?_ hp
    rw [← abs_mul_pos _ hp, show s * p = x - p by rw [hs]; grind]; exact h1
  have k2 : Rat.abs t ≤ (b : Rat) * e := by
    refine Rat.le_of_mul_le_mul_right (c := q) ?_ hq
    rw [← abs_mul_pos _ hq, show t * q = y - q by rw [ht]; grind]; exact h2
  have hpq := Rat.mul_pos hp hq
  rw [show x * y - p * q = (s + t + s * t) * (p * q) by rw [hs, ht]; grind, abs_mul_pos _ hpq]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (Rat.le_of_lt hpq)
  have b1 := DS.abs_sub_ge (a := s) (b := 0)
  have b2 := DS.abs_sub_ge' (a := s) (b := 0)
  have b3 := DS.abs_sub_ge (a := t) (b := 0)
  have b4 := DS.abs_sub_ge' (a := t) (b := 0)
  rw [show s - 0 = s by grind] at b1 b2
  rw [show t - 0 = t by grind] at b3 b4
  generalize hA : (a : Rat) * e = A at *
  generalize hB : (b : Rat) * e = B at *
  have c1 := Rat.mul_nonneg (show 0 ≤ A - s by grind) (show 0 ≤ B + t by grind)
  have c2 := Rat.mul_nonneg (show 0 ≤ A + s by grind) (show 0 ≤ B - t by grind)
  have c3 := Rat.mul_nonneg (show 0 ≤ A - s by grind) (show 0 ≤ B - t by grind)
  have c4 := Rat.mul_nonneg (show 0 ≤ A + s by grind) (show 0 ≤ B + t by grind)
  have hA0 : 0 ≤ A := by rw [← hA]; exact Rat.mul_nonneg ha0 (Rat.le_of_lt he)
  have hB0 : 0 ≤ B := by rw [← hB]; exact Rat.mul_nonneg hb0 (Rat.le_of_lt he)
  have hAs : A ≤ 100 * (1 / 1000000000000000) := by
    rw [← hA]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ha' (Rat.le_of_lt he)) (Rat.mul_le_mul_of_nonneg_left he2 (by decide +kernel))
  have hAB : A * B ≤ e / 4 := by
    have d1 := Rat.mul_le_mul_of_nonneg_right hAs hB0
    have d2 := Rat.mul_le_mul_of_nonneg_right hb' (Rat.le_of_lt he)
    rw [hB] at d2; grind
  have e1 : ((a : Rat) + b + 1 / 4) * e = A + B + e / 4 := by rw [← hA, ← hB]; grind
  rw [e1, abs_eq_ite]
  split <;> grind

theorem round_apx {r q : Rat} {n : Nat} (hn : n ≤ 300) (hq : 0 < q) (h1 : pw (-1021) ≤ q) (h2 : q ≤ pw 1000)
    (he : Rat.abs (r - q) ≤ ((n : Rat) + 1 / 4) * pw (-52) * q) : r ≠ 0 ∧ Apx (n + 1) (ofRat r) q := by
  obtain ⟨e1, e2⟩ := eps_facts
  have hn' : (n : Rat) ≤ 300 := by exact_mod_cast hn
  have k1 : ((n : Rat) + 1 / 4) * pw (-52) ≤ 1 / 1000 := by
    have := Rat.mul_le_mul_of_nonneg_right (show (n : Rat) + 1 / 4 ≤ 301 by grind) (Rat.le_of_lt e1)
    grind
  have k2 := Rat.mul_le_mul_of_nonneg_right k1 (Rat.le_of_lt hq)
  have a1 := DS.abs_sub_ge (a := r) (b := q)
  have a2 := DS.abs_sub_ge' (a := r) (b := q)
  have hhalf : pw (-1021) = 2 * pw (-1022) := by rw [← pw_succ]; exact congrArg pw (by decide)
  have hr1 : pw (-1022) ≤ r := by grind
  have hr0 : 0 < r := DS.lt_le (pw_pos _) hr1
  have hr2 : r < overflowLimit := by
    have : pw 1001 < overflowLimit := lt_trans' (pw_lt (by omega)) pw1023_lt_limit
    have h3 : pw 1001 = 2 * pw 1000 := by rw [← pw_succ]; exact congrArg pw (by decide)
    grind
  have hf : (ofRat r).isFinite = true := (ofRat_isFinite r).2 (by rw [abs_of_nonneg (Rat.le_of_lt hr0)]; exact hr2)
  refine ⟨Rat.ne_of_gt hr0, hf, sign_ofRat (Rat.le_of_lt hr0), hq, ?_⟩
  have h3 := round_rel hr1 hf
  have h4 : 5 / 8 * pw (-52) * r ≤ 3 / 4 * pw (-52) * q := by
    have h5 : r ≤ 1001 / 1000 * q := by grind
    have := Rat.mul_le_mul_of_nonneg_left h5 (show 0 ≤ 5 / 8 * pw (-52) by grind)
    have h6 := Rat.mul_pos e1 hq
    grind
  have h5 : Rat.abs ((ofRat r).toRat - q) ≤ Rat.abs ((ofRat r).toRat - r) + Rat.abs (r - q) := by
    have b1 := DS.abs_sub_ge (a := (ofRat r).toRat) (b := r)
    have b2 := DS.abs_sub_ge' (a := (ofRat r).toRat) (b := r)
    rw [abs_eq_ite]; split <;> grind
  refine Rat.le_trans h5 ?_
  have e3 : ((n + 1 : Nat) : Rat) * pw (-52) * q = ((n : Rat) + 1 / 4) * pw (-52) * q + 3 / 4 * pw (-52) * q := by
    rw [cast_succ]; grind
  rw [e3]; grind

theorem Apx.mul {a b : Nat} {x y : F64} {p q : Rat} (hx : Apx a x p) (hy : Apx b y q) (ha : a ≤ 100) (hb : b ≤ 100)
    (h1 : pw (-1021) ≤ p * q) (h2 : p * q ≤ pw 1000) : Apx (a + b + 1) (F64.mul x y) (p * q) := by
  obtain ⟨e1, e2⟩ := eps_facts
  have h := mul_err hx.pos hy.pos e1 e2 ha hb hx.err hy.err
  rw [← Rat.natCast_add] at h
  obtain ⟨h3, h4⟩ := round_apx (by omega) (Rat.mul_pos hx.pos hy.pos) h1 h2 h
  rw [mul_of_finite hx.fin hy.fin, ite_eq_right h3]
  exact h4

theorem Apx.div_exact {a : Nat} {x y : F64} {p q : Rat} (hx : Apx a x p) (hy : HasVal y q) (hq : 0 < q) (ha : a ≤ 100)
    (h1 : pw (-1021) ≤ p * q⁻¹) (h2 : p * q⁻¹ ≤ pw 1000) : Apx (a + 1) (F64.div x y) (p * q⁻¹) := by
  obtain ⟨e1, e2⟩ := eps_facts
  have hqi : 0 < q⁻¹ := Rat.inv_pos.2 hq
  have h : Rat.abs (x.toRat * q⁻¹ - p * q⁻¹) ≤ ((a : Rat) + 1 / 4) * pw (-52) * (p * q⁻¹) := by
    rw [← sub_mul', abs_mul_pos _ hqi, ← Rat.mul_assoc]
    refine Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hx.err ?_) (Rat.le_of_lt hqi)
    have := Rat.mul_pos e1 hx.pos
    grind
  obtain ⟨h3, h4⟩ := round_apx (by omega) (Rat.mul_pos hx.pos hqi) h1 h2 h
  have hyz : y.isZero = false := not_zero_of_pos (by rw [hy.2]; exact hq)
  rw [div_of_finite hx.fin hy.1 hyz, hy.2, Rat.div_def, ite_eq_right h3]
  exact h4

theorem Apx.scale {n : Nat} {x y : F64} {q : Rat} {j : Int} (h : Apx n x q) (hf : y.isFinite = true)
    (hs : y.sign = false) (hv : y.toRat = x.toRat * pw j) : Apx n y (q * pw j) := by
  refine ⟨hf, hs, Rat.mul_pos h.pos (pw_pos _), ?_⟩
  rw [hv, ← sub_mul', abs_mul_pos _ (pw_pos _), ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right h.err (Rat.le_of_lt (pw_pos _))

theorem apx_exact {x : F64} {q : Rat} (h : HasVal x q) (hs : x.sign = false) (hq : 0 < q) : Apx 0 x q := by
  refine ⟨h.1, hs, hq, ?_⟩
  rw [h.2, Rat.sub_self, abs_of_nonneg Rat.le_refl]
  have : ((0 : Nat) : Rat) = 0 := rfl
  rw [this]; grind

/-! ## The tables -/

theorem tens_apx : ∀ i, i < 16 → (tens i).isFinite = true ∧ (tens i).sign = false ∧
    (tens i).toRat = (10 : Rat) ^ (i : Int) := by decide +kernel

theorem bigtens_dec : ∀ j, j < 5 → (bigtens j).isFinite = true ∧ (bigtens j).sign = false ∧
    Rat.abs ((bigtens j).toRat - (10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int)) ≤
      ((1 : Nat) : Rat) * pw (-52) * (10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int) := by decide +kernel

theorem tinytens_dec : ∀ j, j < 4 → (tinytens j).isFinite = true ∧ (tinytens j).sign = false ∧
    Rat.abs ((tinytens j).toRat - (10 : Rat) ^ (-((16 * 2 ^ j : Nat) : Int))) ≤
      ((1 : Nat) : Rat) * pw (-52) * (10 : Rat) ^ (-((16 * 2 ^ j : Nat) : Int)) := by decide +kernel

theorem tinytens4_dec : (tinytens 4).isFinite = true ∧ (tinytens 4).sign = false ∧
    Rat.abs ((tinytens 4).toRat - (10 : Rat) ^ (-256 : Int) * pw 106) ≤
      ((1 : Nat) : Rat) * pw (-52) * ((10 : Rat) ^ (-256 : Int) * pw 106) := by decide +kernel

theorem ten_pos (a : Int) : (0 : Rat) < (10 : Rat) ^ a := Rat.zpow_pos (by decide)

theorem bigtens_apx {j : Nat} (h : j < 5) : Apx 1 (bigtens j) ((10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int)) :=
  ⟨(bigtens_dec j h).1, (bigtens_dec j h).2.1, ten_pos _, (bigtens_dec j h).2.2⟩

theorem tinytens_apx {j : Nat} (h : j < 4) : Apx 1 (tinytens j) ((10 : Rat) ^ (-((16 * 2 ^ j : Nat) : Int))) :=
  ⟨(tinytens_dec j h).1, (tinytens_dec j h).2.1, ten_pos _, (tinytens_dec j h).2.2⟩

theorem tinytens4_apx : Apx 1 (tinytens 4) ((10 : Rat) ^ (-256 : Int) * pw 106) :=
  ⟨tinytens4_dec.1, tinytens4_dec.2.1, Rat.mul_pos (ten_pos _) (pw_pos _), tinytens4_dec.2.2⟩

/-! ## `scaleUp` -/

/-- One turn of `for(j = 0; e1 > 1; j++, e1 >>= 1) if (e1 & 1) dval(&rv) *= bigtens[j];`. -/
def upTurn (st : Nat × Nat × F64) : Nat × Nat × F64 :=
  let (e, j, rv) := st
  if 1 < e then (e / 2, j + 1, if e &&& 1 != 0 then F64.mul rv (bigtens j) else rv) else st

theorem scaleUp_eq (rv0 : F64) (e1 : Nat) : scaleUp rv0 e1 =
    (let rv1 := if (e1 &&& 15) != 0 then F64.mul rv0 (tens (e1 &&& 15)) else rv0
     let e2 := e1 - (e1 &&& 15)
     if e2 == 0 then .ok rv1
     else if 308 < e2 then .error .ovfl
     else
      let r := (List.range 8).foldl (fun st _ => upTurn st) (e2 / 16, 0, rv1)
      let rv3 := setWord0 r.2.2 (word0 r.2.2 + 2 ^ 32 - P * Exp_msk1)
      let rv4 := F64.mul rv3 (bigtens r.2.1)
      if Exp_msk1 * (1024 + Bias - P) < (word0 rv4 &&& Exp_mask) then .error .ovfl
      else if Exp_msk1 * (1024 + Bias - 1 - P) < (word0 rv4 &&& Exp_mask) then .ok (mkWords Big0 Big1)
      else .ok (setWord0 rv4 (word0 rv4 + P * Exp_msk1))) := by
  have hf : (fun (st : Nat × Nat × F64) (_ : Nat) => upTurn st) = fun st _ =>
      let (e, j, rv) := st
      if 1 < e then (e / 2, j + 1, if e &&& 1 != 0 then F64.mul rv (bigtens j) else rv) else st := rfl
  unfold scaleUp
  rw [hf]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem land15 (n : Nat) : n &&& 15 = n % 16 := Nat.and_two_pow_sub_one_eq_mod n 4
theorem land1 (n : Nat) : n &&& 1 = n % 2 := Nat.and_two_pow_sub_one_eq_mod n 1

/-- The invariant of the squaring loop: `E` is what is left to multiply plus what was done. -/
def UpInv (E : Nat) (p : Rat) (st : Nat × Nat × F64) (m : Nat) : Prop :=
  ∃ low, E = st.1 * 2 ^ st.2.1 + low ∧ low < 2 ^ st.2.1 ∧ 1 ≤ st.1 ∧ (st.1 = 1 ∨ st.2.1 = m) ∧ st.2.1 ≤ m ∧
    Apx (2 + 2 * st.2.1) st.2.2 (p * (10 : Rat) ^ ((16 * low : Nat) : Int))

theorem upTurn_ok {E : Nat} {p : Rat} (hE : E < 32) (hp1 : 1 ≤ p) (hp2 : p ≤ (10 : Rat) ^ (31 : Int))
    {st : Nat × Nat × F64} {m : Nat} (h : UpInv E p st m) : UpInv E p (upTurn st) (m + 1) := by
  obtain ⟨e, j, rv⟩ := st
  obtain ⟨low, h1, h2, h3, h4, h5, h6⟩ := h
  simp only at h1 h2 h3 h4 h5 h6
  unfold upTurn
  by_cases he : 1 < e
  · simp only [he, ↓reduceIte, land1]
    have hj : j = m := by omega
    subst hj
    have hj4 : j < 4 := by
      apply Nat.not_le.1; intro hc
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) hc
      have := Nat.mul_le_mul_right (2 ^ j) (show 2 ≤ e from he)
      omega
    have hp2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    by_cases ho : e % 2 = 0
    · refine ⟨low, ?_, by simp only [hp2j]; omega, by simp only; omega, Or.inr rfl, by simp only; omega, ?_⟩
      · simp only [hp2j]
        have : e = 2 * (e / 2) := by omega
        rw [h1]; conv => lhs; rw [this]
        grind
      · simp only [ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact h6.mono (by omega)
    · have ho1 : (e % 2 != 0) = true := by simp; omega
      have hE2 : E = e / 2 * (2 * 2 ^ j) + (low + 2 ^ j) := by
        have : e = 2 * (e / 2) + 1 := by omega
        rw [h1]; conv => lhs; rw [this]
        grind
      refine ⟨low + 2 ^ j, by simp only [hp2j]; exact hE2, by simp only [hp2j]; omega, by simp only; omega,
        Or.inr rfl, by simp only; omega, ?_⟩
      simp only [ho1, ↓reduceIte]
      have e1 : p * (10 : Rat) ^ ((16 * (low + 2 ^ j) : Nat) : Int) =
          p * (10 : Rat) ^ ((16 * low : Nat) : Int) * (10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int) := by
        rw [Rat.mul_assoc, ← ten_add]; congr 2; omega
      rw [e1]
      have hlow : low + 2 ^ j ≤ 15 := by
        have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hj4
        have := Nat.mul_le_mul_right (2 * 2 ^ j) (show 1 ≤ e / 2 by omega)
        omega
      refine (h6.mul (bigtens_apx (by omega)) (by omega) (by omega) ?_ ?_).mono (by omega) <;> rw [← e1]
      · have a1 := Dk.ten_le (show (0 : Int) ≤ ((16 * (low + 2 ^ j) : Nat) : Int) by omega)
        have a2 : (10 : Rat) ^ (0 : Int) = 1 := by decide +kernel
        rw [a2] at a1
        have a3 := Rat.mul_le_mul_of_nonneg_left a1 (show 0 ≤ p by grind)
        have a4 : pw (-1021) ≤ 1 := by decide +kernel
        grind
      · have a1 := Dk.ten_le (show ((16 * (low + 2 ^ j) : Nat) : Int) ≤ 240 by omega)
        have a3 := Rat.mul_le_mul_of_nonneg_left a1 (show 0 ≤ p by grind)
        have a4 := Rat.mul_le_mul_of_nonneg_right hp2 (Rat.le_of_lt (ten_pos 240))
        rw [← ten_add] at a4
        have a5 : (10 : Rat) ^ (31 + 240 : Int) ≤ pw 1000 := by decide +kernel
        exact Rat.le_trans a3 (Rat.le_trans a4 a5)
  · simp only [he, ↓reduceIte]
    exact ⟨low, h1, h2, h3, Or.inl (by simp only; omega), by simp only; omega, h6⟩

theorem upLoop_ok {E : Nat} {p : Rat} (hE : E < 32) (hE1 : 1 ≤ E) (hp1 : 1 ≤ p) (hp2 : p ≤ (10 : Rat) ^ (31 : Int))
    {rv : F64} (h : Apx 2 rv p) : ∀ m, UpInv E p ((List.range m).foldl (fun st _ => upTurn st) (E, 0, rv)) m := by
  intro m
  induction m with
  | zero =>
    refine ⟨0, by simp, by simp, hE1, Or.inr rfl, by simp, ?_⟩
    have : p * (10 : Rat) ^ ((16 * 0 : Nat) : Int) = p := by
      rw [show (10 : Rat) ^ ((16 * 0 : Nat) : Int) = 1 by decide +kernel, Rat.mul_one]
    rw [this]; exact h
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    exact upTurn_ok hE hp1 hp2 ih

/-- What the scaling leaves for `rv0 * 10 ** n`. -/
theorem scaleUp_ok {rv0 : F64} {p : Rat} {n : Nat} (h0 : Apx 1 rv0 p) (hp1 : 1 ≤ p) (hp2 : p < (10 : Rat) ^ (16 : Int)) :
    (scaleUp rv0 n = .error .ovfl ∧ overflowLimit < p * (10 : Rat) ^ (n : Int)) ∨
    ∃ rv, scaleUp rv0 n = .ok rv ∧ n ≤ 400 ∧ 2 * (p * (10 : Rat) ^ (n : Int)) < 3 * pw 1025 ∧
      (Apx 40 rv (p * (10 : Rat) ^ (n : Int)) ∨
        (rv = maxFinite ∧ pw 971 ≤ (1 + 40 * pw (-52)) * (p * (10 : Rat) ^ (n : Int) * pw (-53)))) := by
  rw [scaleUp_eq]
  simp only [land15]
  have hp0 : 0 < p := by grind
  -- the first multiplication
  have hrv1 : Apx 2 (if (n % 16 != 0) = true then F64.mul rv0 (tens (n % 16)) else rv0)
      (p * (10 : Rat) ^ ((n % 16 : Nat) : Int)) := by
    have hlo : (1 : Rat) ≤ (10 : Rat) ^ ((n % 16 : Nat) : Int) := by
      have a1 := Dk.ten_le (show (0 : Int) ≤ ((n % 16 : Nat) : Int) by omega)
      rwa [show (10 : Rat) ^ (0 : Int) = 1 by decide +kernel] at a1
    split
    · obtain ⟨t1, t2, t3⟩ := tens_apx (n % 16) (Nat.mod_lt _ (by decide))
      refine h0.mul (apx_exact ⟨t1, t3⟩ t2 (ten_pos _)) (by omega) (by omega) ?_ ?_
      · have := Rat.mul_le_mul_of_nonneg_left hlo (Rat.le_of_lt hp0)
        have a4 : pw (-1021) ≤ 1 := by decide +kernel
        grind
      · have a1 := Dk.ten_le (show ((n % 16 : Nat) : Int) ≤ 15 by omega)
        have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
        have a4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hp2) (Rat.le_of_lt (ten_pos 15))
        rw [← ten_add] at a4
        exact Rat.le_trans a3 (Rat.le_trans a4 (by decide +kernel))
    · rename_i hc
      have : n % 16 = 0 := by simpa using hc
      rw [this, show (10 : Rat) ^ ((0 : Nat) : Int) = 1 by decide +kernel, Rat.mul_one]
      exact h0.mono (by omega)
  have hq1 : 1 ≤ p * (10 : Rat) ^ ((n % 16 : Nat) : Int) := by
    have a1 := Dk.ten_le (show (0 : Int) ≤ ((n % 16 : Nat) : Int) by omega)
    rw [show (10 : Rat) ^ (0 : Int) = 1 by decide +kernel] at a1
    have := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0); grind
  have hq2 : p * (10 : Rat) ^ ((n % 16 : Nat) : Int) ≤ (10 : Rat) ^ (31 : Int) := by
    have a1 := Dk.ten_le (show ((n % 16 : Nat) : Int) ≤ 15 by omega)
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
    have a4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hp2) (Rat.le_of_lt (ten_pos 15))
    rw [← ten_add] at a4
    exact Rat.le_trans a3 a4
  have hsplit : p * (10 : Rat) ^ (n : Int) =
      p * (10 : Rat) ^ ((n % 16 : Nat) : Int) * (10 : Rat) ^ ((16 * (n / 16) : Nat) : Int) := by
    rw [Rat.mul_assoc, ← ten_add]; congr 2; omega
  rw [hsplit]
  generalize (if (n % 16 != 0) = true then F64.mul rv0 (tens (n % 16)) else rv0) = rv1 at *
  generalize p * (10 : Rat) ^ ((n % 16 : Nat) : Int) = p' at *
  by_cases h1 : n - n % 16 = 0
  · -- one factor was enough
    right
    simp only [h1, beq_self_eq_true, ↓reduceIte]
    have : 16 * (n / 16) = 0 := by omega
    rw [this, show (10 : Rat) ^ ((0 : Nat) : Int) = 1 by decide +kernel, Rat.mul_one]
    exact ⟨rv1, rfl, by omega, DS.lt_le' (Rat.mul_le_mul_of_nonneg_left hq2 (by decide +kernel)) (by decide +kernel), Or.inl (hrv1.mono (by omega))⟩
  have h1' : (n - n % 16 == 0) = false := by simpa using h1
  simp only [h1', Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : 308 < n - n % 16
  · left
    simp only [h2, ↓reduceIte, true_and]
    have a1 := Dk.ten_le (show (320 : Int) ≤ ((16 * (n / 16) : Nat) : Int) by omega)
    have a2 : overflowLimit < (10 : Rat) ^ (320 : Int) := by decide +kernel
    have a3 := Rat.mul_le_mul_of_nonneg_right hq1 (Rat.le_of_lt (ten_pos ((16 * (n / 16) : Nat) : Int)))
    grind
  simp only [h2, ↓reduceIte]
  have hE : (n - n % 16) / 16 = n / 16 := by omega
  rw [hE]
  have hinv := upLoop_ok (E := n / 16) (by omega) (by omega) hq1 hq2 hrv1 8
  generalize (List.range 8).foldl (fun st _ => upTurn st) (n / 16, 0, rv1) = st at *
  obtain ⟨e, j, rv2⟩ := st
  obtain ⟨low, i1, i2, i3, i4, i5, i6⟩ := hinv
  simp only at i1 i2 i3 i4 i5 i6 ⊢
  have hj4 : j ≤ 4 := by
    apply Nat.not_lt.1; intro hc
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 5 ≤ j from hc)
    have := Nat.mul_le_mul_right (2 ^ j) i3
    omega
  have he1 : e = 1 := by omega
  subst he1
  have i7 := i6.two (by omega)
  -- `rv2` lowered by `2 ** 53`
  have hrv2 : 1 / 2 ≤ rv2.toRat := by
    have a1 := Dk.ten_le (show (0 : Int) ≤ ((16 * low : Nat) : Int) by omega)
    rw [show (10 : Rat) ^ (0 : Int) = 1 by decide +kernel] at a1
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 (show 0 ≤ p' by grind)
    grind
  have hb2 : 1022 ≤ rv2.bexp := bexp_ge_of_val i6.fin i6.sgn (k := 1022) (by omega)
    (Rat.le_trans (by decide +kernel) hrv2)
  have hbf := bexp_of_fin i6.fin
  obtain ⟨p1, -, p3⟩ := word_parts rv2
  rw [i6.sgn] at p1
  simp only [Bool.false_eq_true, ↓reduceIte] at p1
  obtain ⟨s1, s2, s3, s4, s5⟩ := setWord0_scale (y := rv2) (w := word0 rv2 + 2 ^ 32 - P * Exp_msk1) (j := -53)
    (by omega) (by omega) (by omega) (by omega) (by unfold P Exp_msk1; omega)
  have hrv3 := i6.scale s1 (s2.trans i6.sgn) s5
  generalize setWord0 rv2 (word0 rv2 + 2 ^ 32 - P * Exp_msk1) = rv3 at *
  have hbt := bigtens_apx (j := j) (by omega)
  have hQ : p' * (10 : Rat) ^ ((16 * low : Nat) : Int) * pw (-53) * (10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int) =
      p' * (10 : Rat) ^ ((16 * (n / 16) : Nat) : Int) * pw (-53) := by
    have : (10 : Rat) ^ ((16 * (n / 16) : Nat) : Int) =
        (10 : Rat) ^ ((16 * low : Nat) : Int) * (10 : Rat) ^ ((16 * 2 ^ j : Nat) : Int) := by
      rw [← ten_add]; congr 1; omega
    rw [this]; grind
  have hq0 : 1 ≤ p' * (10 : Rat) ^ ((16 * (n / 16) : Nat) : Int) := by
    have a1 := Dk.ten_le (show (0 : Int) ≤ ((16 * (n / 16) : Nat) : Int) by omega)
    rw [show (10 : Rat) ^ (0 : Int) = 1 by decide +kernel] at a1
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 (show 0 ≤ p' by grind)
    grind
  generalize p' * (10 : Rat) ^ ((16 * (n / 16) : Nat) : Int) = q at *
  have hback : q * pw (-53) * pw 53 = q := pw_cancel q (-53)
  have c1 : Exp_msk1 * (1024 + Bias - P) = 1994 * 2 ^ 20 := by decide
  have c2 : Exp_msk1 * (1024 + Bias - 1 - P) = 1993 * 2 ^ 20 := by decide
  rw [c1, c2]
  by_cases hbig : q * pw (-53) ≤ pw 1000
  · -- the product is in range
    have hm := (hrv3.mul hbt (by omega) (by omega) (by
        rw [hQ]
        have := Rat.mul_le_mul_of_nonneg_right hq0 (Rat.le_of_lt (pw_pos (-53)))
        have a4 : pw (-1021) ≤ 1 * pw (-53) := by decide +kernel
        exact Rat.le_trans a4 this) (by rw [hQ]; exact hbig)).mono (m := 40) (by omega)
    rw [hQ] at hm
    generalize F64.mul rv3 (bigtens j) = rv4 at *
    have hm2 := hm.two (by omega)
    rw [exp_word hm.sgn]
    by_cases hc1 : 1994 < rv4.bexp
    · left
      have hc : 1994 * 2 ^ 20 < rv4.bexp * 2 ^ 20 := by omega
      simp only [hc, ↓reduceIte, true_and]
      have a1 := val_ge_of_bexp hm.fin hm.sgn (by omega)
      have a2 : pw 972 ≤ pw ((rv4.bexp : Int) - 1023) := pw_le (by omega)
      have a3 : pw 971 < q * pw (-53) := by
        have : pw 972 = 2 * pw 971 := by rw [← pw_succ]; exact congrArg pw (by decide)
        have := pw_pos 971
        grind
      have a4 := Rat.mul_lt_mul_of_pos_right a3 (pw_pos 53)
      rw [hback, ← pw_add] at a4
      exact lt_trans' limit_lt_1024 a4
    · have hc : ¬ 1994 * 2 ^ 20 < rv4.bexp * 2 ^ 20 := by omega
      right
      simp only [hc, ↓reduceIte]
      have hq26 : 2 * q < 3 * pw 1025 := by
        have a1 := val_lt_of_bexp hm.fin hm.sgn (k := 1995) (by omega)
        have a1 : rv4.toRat < pw 972 := a1
        have := Rat.mul_lt_mul_of_pos_right (show 2 * (q * pw (-53)) < 3 * pw 972 by grind) (pw_pos 53)
        rw [Rat.mul_assoc, hback, Rat.mul_assoc, ← pw_add] at this; exact this
      by_cases hc2 : rv4.bexp = 1994
      · have hc : 1993 * 2 ^ 20 < rv4.bexp * 2 ^ 20 := by omega
        simp only [hc, ↓reduceIte, maxFinite_facts.2.2.2.2.2.1]
        refine ⟨_, rfl, by omega, hq26, Or.inr ⟨rfl, ?_⟩⟩
        have a1 := val_ge_of_bexp hm.fin hm.sgn (by omega)
        rw [hc2] at a1
        have a1 : pw 971 ≤ rv4.toRat := a1
        have a2 := DS.abs_sub_ge (a := rv4.toRat) (b := q * pw (-53))
        have a3 := hm.err
        have : ((40 : Nat) : Rat) = 40 := rfl
        rw [this] at a3
        grind
      · have hc : ¬ 1993 * 2 ^ 20 < rv4.bexp * 2 ^ 20 := by omega
        simp only [hc, ↓reduceIte]
        refine ⟨_, rfl, by omega, hq26, Or.inl ?_⟩
        have hb4 : 900 ≤ rv4.bexp := bexp_ge_of_val hm.fin hm.sgn (k := 900) (by omega) (by
          have := Rat.mul_le_mul_of_nonneg_right hq0 (Rat.le_of_lt (pw_pos (-53)))
          have a4 : 2 * pw ((((900 : Nat) : Int)) - 1023) ≤ 1 * pw (-53) := by decide +kernel
          grind)
        obtain ⟨q1, -, q3⟩ := word_parts rv4
        rw [hm.sgn] at q1
        simp only [Bool.false_eq_true, ↓reduceIte] at q1
        obtain ⟨t1, t2, t3, t4, t5⟩ := setWord0_scale (y := rv4) (w := word0 rv4 + P * Exp_msk1) (j := 53)
          (by omega) (by omega) (by omega) (by omega) (by unfold P Exp_msk1; omega)
        have := hm.scale t1 (t2.trans hm.sgn) t5
        rwa [hback] at this
  · -- far out of range
    left
    have hbig := Rat.not_le.1 hbig
    have h3 := hrv3.two (by omega)
    have h4 := hbt.two (by omega)
    have hprod : pw 999 ≤ rv3.toRat * (bigtens j).toRat := by
      have b1 := Rat.mul_le_mul_of_nonneg_right h3.1 (Rat.le_of_lt hbt.pos)
      have b2 := Rat.mul_le_mul_of_nonneg_left h4.1 (toRat_nonneg hrv3.fin hrv3.sgn)
      rw [hQ] at b1
      have : pw 1000 = 2 * pw 999 := by rw [← pw_succ]; exact congrArg pw (by decide)
      grind
    have hpos := DS.lt_le (pw_pos _) hprod
    rw [mul_of_finite hrv3.fin hbt.fin, ite_eq_right (Rat.ne_of_gt hpos)]
    have hsg := sign_ofRat (Rat.le_of_lt hpos)
    have hb : 1995 ≤ (ofRat (rv3.toRat * (bigtens j).toRat)).bexp := by
      by_cases hf : (ofRat (rv3.toRat * (bigtens j).toRat)).isFinite = true
      · exact bexp_ge_of_val hf hsg (k := 1995) (by omega)
          (Rat.le_trans (pw_le (by omega)) (ofRat_mono_rep hf (rep_pw (by omega)) hprod))
      · have := fin_of_bexp (x := ofRat (rv3.toRat * (bigtens j).toRat))
        apply Nat.not_lt.1; intro hc; exact hf (this (by omega))
    rw [exp_word hsg]
    have hc : 1994 * 2 ^ 20 < (ofRat (rv3.toRat * (bigtens j).toRat)).bexp * 2 ^ 20 := by omega
    simp only [hc, ↓reduceIte, true_and]
    have a4 := Rat.mul_lt_mul_of_pos_right hbig (pw_pos 53)
    rw [hback, ← pw_add] at a4
    exact lt_trans' (lt_trans' limit_lt_1024 (pw_lt (by omega))) a4

end DStr
end PyLean.Binary64
