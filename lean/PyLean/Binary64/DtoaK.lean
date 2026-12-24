import PyLean.Binary64.DtoaKeeps

namespace PyLean.Binary64
open F64

namespace Dk

def q1 : Rat := 5215702578316129 / 18014398509481984
def q2 : Rat := 6344356229335219 / 36028797018963968
def q3 : Rat := 5422874305198587 / 18014398509481984

theorem cC_vals : cC1.toRat = q1 ∧ cC2.toRat = q2 ∧ cC3.toRat = q3 := by
  unfold cC1 cC2 cC3 q1 q2 q3; decide +kernel

def tblI (n : Int) : Int :=
  if 0 ≤ n then (Nat.log2 (10 ^ n.toNat) : Int) else -((Nat.log2 (10 ^ (-n).toNat) : Int) + 1)

def tblOK (n : Int) : Bool :=
  let i := tblI n
  let r := (10 : Rat) ^ n / pw i
  decide (1 ≤ r) && decide (r < 2) && decide ((n : Rat) + 1 / 1073741824 ≤ (r - 3 / 2) * q1 + q2 + i * q3)

theorem tbl_all : (List.range 632).all (fun j => tblOK ((j : Int) - 323)) = true := by decide +kernel


local notation "e40" => (1 / 1099511627776 : Rat)

theorem pw40 : pw (-40) = e40 := by decide +kernel

theorem rep_grid (m : Int) (hm : m.natAbs < 2 ^ 53) : Rep binary64 ((m : Rat) * e40) := by
  rw [← pw40]
  cases m with
  | ofNat a =>
    have := rep_dy a (-40) (by simpa using hm) (by decide)
    rw [Int.ofNat_eq_natCast, Rat.intCast_natCast]; exact this
  | negSucc a =>
    have := rep_ndy (a + 1) (-40) (by simpa using hm) (by decide)
    have e : ((Int.negSucc a : Int) : Rat) = -((a + 1 : Nat) : Rat) := by
      rw [Int.negSucc_eq]; push_cast; rfl
    rw [e, Rat.neg_mul]; exact this

/-- A rounded operation whose exact result has magnitude at most 1000 is off by at most
`2^-40`: the grid of multiples of `2^-40` there is made of doubles. -/
theorem rnd_grid {q : Rat} (s : Bool) (h1 : -1000 ≤ q) (h2 : q ≤ 1000) :
    (if q = 0 then zero s else ofRat q).isFinite = true ∧
      q - e40 ≤ (if q = 0 then zero s else ofRat q).toRat ∧
      (if q = 0 then zero s else ofRat q).toRat ≤ q + e40 := by
  have hf1 := Rat.floor_le (q * 1099511627776)
  have hf2 := Rat.lt_floor_add_one (q * 1099511627776)
  generalize (q * 1099511627776).floor = m at hf1 hf2
  push_cast at hf2
  have hm1 : (m : Rat) < ((2 ^ 52 : Int) : Rat) := by push_cast; grind
  have hm2 : ((-2 ^ 52 : Int) : Rat) < (m : Rat) := by push_cast; grind
  have hm1' := Rat.intCast_lt_intCast.1 hm1
  have hm2' := Rat.intCast_lt_intCast.1 hm2
  have r1 := rep_grid m (by omega)
  have r2 := rep_grid (m + 1) (by omega)
  have e : ((m + 1 : Int) : Rat) = (m : Rat) + 1 := by push_cast; rfl
  rw [e] at r2
  have hl : (m : Rat) * e40 ≤ q := by grind
  have hh : q ≤ ((m : Rat) + 1) * e40 := by grind
  obtain ⟨a, b, c⟩ := rnd_bound s r1 r2 hl hh (lim_of_le (B := 1000) (by grind) h2 (by decide))
  exact ⟨a, by grind, by grind⟩

def dsF (d : F64) (i : Int) : F64 :=
  F64.add (F64.add (F64.mul (F64.sub d c15) cC1) cC2) (F64.mul (F64.ofInt i) cC3)

/-- The exact value the estimate approximates, with the three constants as doubles. -/
def dsE (d : Rat) (i : Int) : Rat := (d - 3 / 2) * q1 + q2 + i * q3

/-- The four rounded operations of dtoa.c:2320-2321 leave `ds` within `5 * 2^-40` of
`(d2 - 1.5) * C1 + C2 + i * C3` for `d2` in `[1, 2)` and `|i| <= 1100`. -/
theorem ds_near {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100) :
    (dsF d i).isFinite = true ∧ dsE d.toRat i - 5 * e40 ≤ (dsF d i).toRat ∧
      (dsF d i).toRat ≤ dsE d.toRat i + 5 * e40 := by
  obtain ⟨f1, -, -⟩ := cC1_facts
  obtain ⟨f2, -, -⟩ := cC2_facts
  obtain ⟨f3, -, -⟩ := cC3_facts
  obtain ⟨v1, v2, v3⟩ := cC_vals
  obtain ⟨fn, vn⟩ := c15_neg
  unfold dsF dsE
  have ht1 := rnd_grid (d.sign && c15.neg.sign) (q := d.toRat + c15.neg.toRat)
    (by rw [vn]; grind) (by rw [vn]; grind)
  rw [← add_of_finite hd fn] at ht1
  have e1 : F64.sub d c15 = F64.add d c15.neg := rfl
  rw [← e1, vn] at ht1
  generalize F64.sub d c15 = t1 at ht1 ⊢
  obtain ⟨g1, l1, u1⟩ := ht1
  have ht2 := rnd_grid (t1.sign != cC1.sign) (q := t1.toRat * cC1.toRat)
    (by rw [v1]; unfold q1; grind) (by rw [v1]; unfold q1; grind)
  rw [← mul_of_finite g1 f1, v1] at ht2
  generalize F64.mul t1 cC1 = t2 at ht2 ⊢
  obtain ⟨g2, l2, u2⟩ := ht2
  have ht3 := rnd_grid (t2.sign && cC2.sign) (q := t2.toRat + cC2.toRat)
    (by rw [v2]; unfold q1 q2 at *; grind) (by rw [v2]; unfold q1 q2 at *; grind)
  rw [← add_of_finite g2 f2, v2] at ht3
  generalize F64.add t2 cC2 = t3 at ht3 ⊢
  obtain ⟨g3, l3, u3⟩ := ht3
  have hi := ofInt_small (n := i) (by omega)
  have hiR1 : (-1100 : Rat) ≤ (i : Rat) := by
    have := Rat.intCast_le_intCast.2 hi0; push_cast at this; exact this
  have hiR2 : (i : Rat) ≤ 1100 := by
    have := Rat.intCast_le_intCast.2 hi1; push_cast at this; exact this
  have ht4 := rnd_grid ((ofInt i).sign != cC3.sign) (q := (ofInt i).toRat * cC3.toRat)
    (by rw [v3, hi.2]; unfold q3; grind) (by rw [v3, hi.2]; unfold q3; grind)
  rw [← mul_of_finite hi.1 f3, v3, hi.2] at ht4
  generalize F64.mul (ofInt i) cC3 = t4 at ht4 ⊢
  obtain ⟨g4, l4, u4⟩ := ht4
  have ht5 := rnd_grid (t3.sign && t4.sign) (q := t3.toRat + t4.toRat)
    (by unfold q1 q2 q3 at *; grind) (by unfold q1 q2 q3 at *; grind)
  rw [← add_of_finite g3 g4] at ht5
  obtain ⟨g5, l5, u5⟩ := ht5
  refine ⟨g5, ?_, ?_⟩ <;> unfold q1 q2 q3 at * <;> grind


/-! ## Powers of ten against powers of two -/

theorem z10_nat (b : Nat) : (10 : Rat) ^ (b : Int) = ((10 ^ b : Nat) : Rat) := by
  simp [Rat.zpow_natCast]

theorem z10_neg (b : Nat) : (10 : Rat) ^ (-(b : Int)) = (((10 ^ b : Nat) : Rat))⁻¹ := by
  rw [Rat.zpow_neg, z10_nat]

theorem inv_lt_inv' {X Y : Rat} (hX : 0 < X) (hY : 0 < Y) (h : X⁻¹ < Y⁻¹) : Y < X := by
  have := Rat.mul_lt_mul_of_pos_left h (Rat.mul_pos hX hY)
  rw [Rat.mul_comm X Y, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hX), Rat.mul_one,
    Rat.mul_comm Y X, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hY), Rat.mul_one] at this
  exact this

theorem inv_le_inv' {X Y : Rat} (hX : 0 < X) (hY : 0 < Y) (h : X⁻¹ ≤ Y⁻¹) : Y ≤ X := by
  have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt (Rat.mul_pos hX hY))
  rw [Rat.mul_comm X Y, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hX), Rat.mul_one,
    Rat.mul_comm Y X, Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt hY), Rat.mul_one] at this
  exact this

/-- `log10 2 < 146 / 485`, as `2 ^ 485 < 10 ^ 146`. -/
theorem nat_ub {a b : Nat} (h : 10 ^ b < 2 ^ a) : 485 * b < 146 * a := by
  have h1 : (10 ^ b) ^ 485 < (2 ^ a) ^ 485 := Nat.pow_lt_pow_left h (by decide)
  have h2 : (2 ^ a) ^ 485 ≤ 10 ^ (146 * a) := by
    rw [← Nat.pow_mul, Nat.mul_comm a 485, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) a
  rw [← Nat.pow_mul] at h1
  have h3 := Nat.lt_of_lt_of_le h1 h2
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 h3
  omega

/-- `59 / 196 < log10 2`, as `10 ^ 59 < 2 ^ 196`. -/
theorem nat_lb {a b : Nat} (h : 2 ^ a < 10 ^ b) : 59 * a < 196 * b := by
  have h1 : (2 ^ a) ^ 196 < (10 ^ b) ^ 196 := Nat.pow_lt_pow_left h (by decide)
  have h2 : 10 ^ (59 * a) ≤ (2 ^ a) ^ 196 := by
    rw [← Nat.pow_mul, Nat.mul_comm a 196, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) a
  rw [← Nat.pow_mul 10 b 196] at h1
  have h3 := Nat.lt_of_le_of_lt h2 h1
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 h3
  omega

theorem intR_le {a b : Int} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := Rat.intCast_le_intCast.2 h

/-- Below the bottom of the binade: `10 ^ n < 2 ^ i` gives `n <= i * C3 + 1/50`, from the
two rational bounds on `log10 2` above. -/
theorem bottom {n i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100) (h : (10 : Rat) ^ n < pw i) :
    (n : Rat) ≤ i * q3 + 1 / 50 := by
  unfold q3
  have r0 := intR_le hi0
  have r1 := intR_le hi1
  push_cast at r0 r1
  by_cases hi : 0 ≤ i
  · have ri := intR_le hi
    push_cast at ri
    by_cases hn : n ≤ 0
    · have rn := intR_le hn
      push_cast at rn
      grind
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
      rw [z10_nat, pw_natCast] at h
      have := nat_ub (Rat.natCast_lt_natCast.1 h)
      have h5 : ((485 * b : Int) : Rat) ≤ ((146 * a : Int) : Rat) := intR_le (by omega)
      push_cast at h5 r0 r1 ri ⊢
      grind
  · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have hi' : i = -(a : Int) := by omega
    subst hi'
    by_cases hn : 0 ≤ n
    · exfalso
      obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [z10_nat] at h
      have h1 : pw (-(a : Int)) ≤ pw (-1) := pw_le (by omega)
      have h2 : pw (-1) = 1 / 2 := by decide +kernel
      have h3 : (1 : Rat) ≤ ((10 ^ b : Nat) : Rat) := by
        have : 1 ≤ 10 ^ b := Nat.one_le_pow _ _ (by decide)
        exact_mod_cast this
      grind
    · obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
      have hn' : n = -(b : Int) := by omega
      subst hn'
      rw [z10_neg, pw_neg, pw_natCast] at h
      have p1 : (0 : Rat) < ((10 ^ b : Nat) : Rat) := by
        have : 0 < 10 ^ b := Nat.pow_pos (by decide)
        exact_mod_cast this
      have p2 : (0 : Rat) < ((2 ^ a : Nat) : Rat) := by
        have : 0 < 2 ^ a := Nat.pow_pos (by decide)
        exact_mod_cast this
      have h1 := inv_lt_inv' p1 p2 h
      have := nat_lb (Rat.natCast_lt_natCast.1 h1)
      have h5 : ((196 * (-(b : Int)) : Int) : Rat) ≤ ((59 * (-(a : Int)) : Int) : Rat) := intR_le (by omega)
      push_cast at h5 r0 r1 ⊢
      grind


theorem tbl_at {n : Int} (h0 : -323 ≤ n) (h1 : n ≤ 308) : tblOK n = true := by
  have := List.all_eq_true.1 tbl_all (n + 323).toNat (List.mem_range.2 (by omega))
  have e : (((n + 323).toNat : Nat) : Int) - 323 = n := by omega
  rw [e] at this; exact this

theorem pw_unique {i j : Int} {v : Rat} (h1 : pw i ≤ v) (h2 : v < pw (i + 1)) (h3 : pw j ≤ v)
    (h4 : v < pw (j + 1)) : i = j := by
  rcases Int.lt_trichotomy i j with h | h | h
  · have := pw_le (show i + 1 ≤ j by omega); grind
  · exact h
  · have := pw_le (show j + 1 ≤ i by omega); grind

theorem pos10 (b : Nat) : (0 : Rat) < ((10 ^ b : Nat) : Rat) := by
  have : 0 < 10 ^ b := Nat.pow_pos (by decide)
  exact_mod_cast this

theorem pos2 (b : Nat) : (0 : Rat) < ((2 ^ b : Nat) : Rat) := by
  have : 0 < 2 ^ b := Nat.pow_pos (by decide)
  exact_mod_cast this

theorem ten_le {a b : Int} (h : a ≤ b) : (10 : Rat) ^ a ≤ (10 : Rat) ^ b := by
  obtain ⟨k, hk⟩ := Int.le.dest h
  rw [← hk, Rat.zpow_add (by decide), Rat.zpow_natCast]
  have h1 : (1 : Rat) ≤ (10 : Rat) ^ k := by
    have : (1 : Rat) ≤ ((10 ^ k : Nat) : Rat) := by
      have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
      exact_mod_cast this
    simpa using this
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (Rat.zpow_pos (n := a) (by decide : (0 : Rat) < 10)))
  simpa using this

/-- A power of ten inside a binade of doubles has an exponent in `[-323, 308]`. -/
theorem n_range {n i : Int} (hi0 : -1074 ≤ i) (hi1 : i ≤ 1023) (h1 : pw i ≤ (10 : Rat) ^ n)
    (h2 : (10 : Rat) ^ n < pw (i + 1)) : -323 ≤ n ∧ n ≤ 308 := by
  constructor
  · apply Int.not_lt.1; intro hc
    have a1 := ten_le (show n ≤ -324 by omega)
    have a2 : (10 : Rat) ^ (-324 : Int) < pw (-1074) := by decide +kernel
    have a3 := pw_le hi0
    grind
  · apply Int.not_lt.1; intro hc
    have a1 := ten_le (show 309 ≤ n by omega)
    have a2 : pw 1024 < (10 : Rat) ^ (309 : Int) := by decide +kernel
    have a3 := pw_le (show i + 1 ≤ 1024 by omega)
    grind

/-- The core of "never too small": if `X` lies in the binade `[2^i, 2^(i+1))` and its
leading part `d` in `[1, 2)` is cut short by less than `2^-31` (zero for a normal double,
up to `2^-31` for a subnormal, where dtoa.c:2311-2314 keeps 32 bits), then
`X < 10 ^ (floor(ds) + 1)`. Below the binade's power of ten the slack of the linear
estimate at `d = 1` (about 0.0313) covers the error of `C3` against `log10 2`; at the power
of ten `tbl_all` checks the estimate once per power of ten, with a margin of `2^-30` that
covers rounding (`ds_near`) and the cut. -/
theorem k_core {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1074 ≤ i) (hi1 : i ≤ 1023) {X : Rat} (hX1 : X < pw (i + 1))
    (hX2 : X ≤ (d.toRat + 1 / 2147483648) * pw i) :
    X < (10 : Rat) ^ ((dsF d i).toRat.floor + 1) := by
  obtain ⟨-, hl, -⟩ := ds_near hd hd1 hd2 (i := i) (by omega) (by omega)
  have hlt := Rat.lt_floor_add_one (dsF d i).toRat
  generalize (dsF d i).toRat.floor + 1 = n at hlt ⊢
  generalize (dsF d i).toRat = ds at hl hlt
  apply Rat.not_le.1; intro hc
  unfold dsE at hl
  by_cases hb : (10 : Rat) ^ n < pw i
  · have := bottom (by omega) (by omega) hb
    unfold q1 q2 q3 at *; grind
  · have hb' := Rat.not_lt.1 hb
    have h2 : (10 : Rat) ^ n < pw (i + 1) := by grind
    obtain ⟨r1, r2⟩ := n_range hi0 hi1 hb' h2
    have ht := tbl_at r1 r2
    simp only [tblOK, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨t1, t2⟩, t3⟩ := ht
    generalize tblI n = j at t1 t2 t3
    have hp := pw_pos j
    have j1 : pw j ≤ (10 : Rat) ^ n := Rat.not_lt.1 fun h =>
      Rat.not_le.2 ((Rat.div_lt_iff hp).2 (by rw [Rat.one_mul]; exact h)) t1
    have j2 : (10 : Rat) ^ n < pw (j + 1) := by
      rw [pw_succ]; exact (Rat.div_lt_iff hp).1 t2
    have hij := pw_unique hb' h2 j1 j2
    subst hij
    have hr : (10 : Rat) ^ n / pw i ≤ d.toRat + 1 / 2147483648 := Rat.not_lt.1 fun h => by
      have := (Rat.lt_div_iff hp).1 h; grind
    generalize (10 : Rat) ^ n / pw i = r at t1 t2 t3 hr
    unfold q1 q2 q3 at *; grind

end Dk
end PyLean.Binary64
