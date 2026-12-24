import PyLean.Binary64.DtoaKeeps
import PyLean.Binary64.DtoaKernel

/-!
The `k` estimate of `_Py_dg_dtoa` (dtoa.c:2274-2330) is never too small: for every finite
positive double `u`, `u < 10 ** (k + 1)` (`dtoa_k_never_small`).

With `u = d2 * 2 ** i`, `d2` in `[1, 2)`, the estimate is
`ds = (d2 - 1.5) * C1 + C2 + i * C3` in binary64. Each of its four roundings is off by at
most `2^-40` (`rnd_grid`, `ds_near`). If `10 ** n <= u` with `n = floor(ds) + 1`, either
`10 ** n < 2 ** i`, and two rational bounds on `log10 2` (`2 ** 485 < 10 ** 146`,
`10 ** 59 < 2 ** 196`) leave `n` below the estimate at `d2 = 1` (`bottom`), or `10 ** n`
lies in the binade of `u`; there `tbl_all` checks, once for each of the 632 powers of ten
`10 ** -323 .. 10 ** 308`, that the exact linear estimate at `10 ** n / 2 ** i` clears `n`
by `2^-30`, which covers the rounding and the 32-bit cut of a subnormal's `d2`
(dtoa.c:2308-2315). That check is a fact about how close powers of ten come to
`1.5 * 2 ** i`, and no bound on the linear estimate alone gives it: at `d2 = 1.5` the slack
of the adjusted constant (`1.19e-13`) is smaller than `i * (log10 2 - C3)` (`C3` is `2.2e-16` low) for `i > 541`.
-/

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


/-! ## The model's `k`: floor, then the `tens[k]` check -/

theorem flr_eq_of {q : Rat} {n : Int} (h1 : (n : Rat) ≤ q) (h2 : q < (n : Rat) + 1) :
    q.floor = n := by
  apply Int.le_antisymm
  · have : q.floor < n + 1 := by
      rw [Rat.floor_lt_iff]; push_cast; exact h2
    omega
  · exact Rat.le_floor_iff.2 h1

/-- `k = (int)ds; if (ds < 0. && ds != k) k--;` (dtoa.c:2322-2324) is `floor(ds)`. -/
theorem k1_floor {ds : F64} (hf : ds.isFinite = true) (h1 : -1000 ≤ ds.toRat) (h2 : ds.toRat ≤ 1000) :
    (if F64.lt ds d0 && F64.ne ds (F64.ofInt ds.truncInt) then ds.truncInt - 1 else ds.truncInt) =
      ds.toRat.floor := by
  have hv := toRat_of_finite hf
  have hm := mantVal_nonneg ds
  rw [lt_of_finite hf d0_isFinite, d0_toRat]
  cases hs : ds.sign
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
    have h0 : 0 ≤ ds.toRat := by rw [hv]; exact hm
    rw [truncInt_of_nonneg (hasVal_self hf) h0]
    simp [Rat.not_lt.2 h0]
  · have ht : ds.truncInt = ds.toRat.ceil := by unfold truncInt ceilInt; simp [hs]
    rw [ht]
    have c1 : ds.toRat.ceil ≤ 1000 := Rat.ceil_le_iff.2 (by push_cast; exact h2)
    have c2 : -1001 < ds.toRat.ceil := Rat.lt_ceil_iff.2 (by push_cast; grind)
    have hi := ofInt_small (n := ds.toRat.ceil) (by omega)
    rw [F64.ne, eq_of_finite hf hi.1, hi.2]
    have hlc := Rat.ceil_lt (x := ds.toRat)
    have hle := Rat.le_ceil (x := ds.toRat)
    generalize ds.toRat.ceil = c at hlc hle ⊢
    by_cases hn : ds.toRat < 0
    · by_cases he : ds.toRat = (c : Rat)
      · have hd : decide (ds.toRat = (c : Rat)) = true := decide_eq_true he
        simp only [hn, hd, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [he, Rat.floor_intCast]
      · have hd : decide (ds.toRat = (c : Rat)) = false := decide_eq_false he
        simp only [hn, hd, decide_true, Bool.not_false, Bool.and_self, ↓reduceIte]
        symm; apply flr_eq_of
        · push_cast; grind
        · push_cast
          have : ds.toRat < (c : Rat) := Rat.lt_of_le_of_ne hle he
          grind
    · simp only [hs, ↓reduceIte] at hv
      have h0 : ds.toRat = 0 := by grind
      simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [h0] at hlc hle ⊢
      rw [show (0 : Rat) = ((0 : Int) : Rat) from rfl, Rat.floor_intCast]
      have : (c : Rat) < ((1 : Int) : Rat) := by push_cast; grind
      have : ((0 : Int) : Rat) ≤ (c : Rat) := by push_cast; grind
      have := Rat.intCast_lt_intCast.1 ‹(c : Rat) < ((1 : Int) : Rat)›
      have := Rat.intCast_le_intCast.1 ‹((0 : Int) : Rat) ≤ (c : Rat)›
      omega

theorem d2_toRat {u : F64} :
    (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).toRat = ((2 ^ 52 + u.frac : Nat) : Rat) * pw (-52) := by
  obtain ⟨_, h2, h3⟩ := word_parts u
  have hF := frac_word u
  have hor : u.frac / 2 ^ 32 ||| Exp_1 = 2 ^ 20 * 1023 + u.frac / 2 ^ 32 := by
    rw [show Exp_1 = 2 ^ 20 * 1023 from rfl, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h3 1023]
  have hfl := frac_lt u
  have hbits : (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).bits = 1023 * 2 ^ 52 + u.frac := by
    unfold mkWords; rw [hF, hor, h2, bits_ofBits]; omega
  generalize mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u) = d at hbits ⊢
  have e1 : d.sign = false := by unfold F64.sign; rw [hbits]; simp; omega
  have e2 : d.bexp = 1023 := by unfold F64.bexp; rw [hbits]; omega
  have e3 : d.frac = u.frac := by show d.bits % 2 ^ 52 = u.frac; rw [hbits]; omega
  have hf : d.isFinite = true := by rw [isFinite_eq, e2]; omega
  have hm : d.mant = 2 ^ 52 + u.frac := by unfold F64.mant; rw [e2, e3]; simp
  have hl : d.lsbExp = -52 := by unfold F64.lsbExp; rw [e2]; rfl
  rw [toRat_of_finite hf, e1, hm, hl]
  simp

/-- A normal double is `d2 * 2 ** (bexp - Bias)`, with `d2` the double of dtoa.c:2280-2282. -/
theorem d2_val {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp ≠ 0) :
    u.toRat = (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u)).toRat * pw ((u.bexp : Int) - Bias) := by
  rw [d2_toRat, toRat_of_finite hf, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : u.mant = 2 ^ 52 + u.frac := by unfold F64.mant; simp [hb]
  have hl : u.lsbExp = -52 + ((u.bexp : Int) - Bias) := by unfold F64.lsbExp Bias; omega
  rw [hm, hl, pw_add, Rat.mul_assoc]

/-- The estimate is never too small for a normal double: `u < 10 ** (floor(ds) + 1)`. -/
theorem k_normal {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp ≠ 0) :
    u.toRat < (10 : Rat) ^ ((dsF (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u))
      ((u.bexp : Int) - Bias)).toRat.floor + 1) := by
  obtain ⟨d2f, d2a, d2b⟩ := d2_facts hs
  have hv := d2_val hs hf hb
  have hbl := bexp_lt u
  have hfin := (isFinite_eq u).1 hf
  apply k_core d2f d2a d2b (by unfold Bias; omega) (by unfold Bias; omega)
  · rw [hv, pw_succ]
    have := pw_pos ((u.bexp : Int) - Bias)
    have := Rat.mul_lt_mul_of_pos_right d2b this
    grind
  · rw [hv]
    have := pw_pos ((u.bexp : Int) - Bias)
    exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt this)

/-- The `tens[k]` check of dtoa.c:2326-2330 keeps `u < 10 ** (k + 1)`, and when it runs
(`k_check` false) it also gives `10 ** k <= u` unless it lowered `k`. -/
theorem k_step {u : F64} (hf : u.isFinite = true) {k1 : Int} (h : u.toRat < (10 : Rat) ^ (k1 + 1)) :
    u.toRat < (10 : Rat) ^ ((if 0 ≤ k1 && k1 ≤ Ten_pmax then
      (if F64.lt u (tens k1.toNat) then k1 - 1 else k1, false) else (k1, true) : Int × Bool).1 + 1) := by
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hk : k1 ≤ 22 := by have := hc.2; unfold Ten_pmax at this; omega
    obtain ⟨t1, t2⟩ := tens_exact k1.toNat (by omega)
    rw [lt_of_finite hf t1, t2]
    split
    · rename_i hl
      simp only [decide_eq_true_eq] at hl
      have e : k1 - 1 + 1 = ((k1.toNat : Nat) : Int) := by omega
      rw [e, z10_nat]; exact hl
    · exact h
  · exact h


/-! ## Subnormals: the 32-bit leading part of dtoa.c:2308-2315 -/

theorem toRat_nonpos_of_sign {y : F64} (hf : y.isFinite = true) (hs : y.sign = true) : y.toRat ≤ 0 := by
  have hv := toRat_of_finite hf
  have := mantVal_nonneg y
  simp only [hs, ↓reduceIte] at hv
  grind

/-- A positive double in `[2^e, 2^(e+1))`, `e >= -1022`, has biased exponent `e + 1023`. -/
theorem bexp_of_range {y : F64} (hf : y.isFinite = true) (hs : y.sign = false) {e : Int}
    (he : -1022 ≤ e) (h1 : pw e ≤ y.toRat) (h2 : y.toRat < pw (e + 1)) : (y.bexp : Int) = e + 1023 := by
  have hv := toRat_of_finite hf
  simp only [hs, Bool.false_eq_true, ↓reduceIte] at hv
  have hfl := frac_lt y
  have p52 : ((2 ^ 52 : Nat) : Rat) = pw 52 := (pw_natCast 52).symm
  by_cases hb : y.bexp = 0
  · exfalso
    have hm : y.mant = y.frac := by unfold F64.mant; simp [hb]
    have hl : y.lsbExp = -1074 := by unfold F64.lsbExp; rw [hb]; rfl
    rw [hm, hl] at hv
    have a1 : (y.frac : Rat) < ((2 ^ 52 : Nat) : Rat) := Rat.natCast_lt_natCast.2 hfl
    have a2 := Rat.mul_lt_mul_of_pos_right a1 (pw_pos (-1074))
    rw [p52, ← pw_add] at a2
    have a3 := pw_le (show (52 : Int) + -1074 ≤ e by omega)
    grind
  · have hm : y.mant = 2 ^ 52 + y.frac := by unfold F64.mant; simp [hb]
    have hl : y.lsbExp = (y.bexp : Int) - 1075 := by unfold F64.lsbExp; omega
    rw [hm, hl] at hv
    have a1 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + y.frac : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
    have a2 : ((2 ^ 52 + y.frac : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.2 (by omega)
    have b1 := Rat.mul_le_mul_of_nonneg_right a1 (Rat.le_of_lt (pw_pos ((y.bexp : Int) - 1075)))
    have b2 := Rat.mul_lt_mul_of_pos_right a2 (pw_pos ((y.bexp : Int) - 1075))
    rw [p52, ← pw_add] at b1
    rw [← pw_natCast, ← pw_add] at b2
    have := pw_unique h1 h2 (j := (y.bexp : Int) - 1023) (by rw [hv]; grind)
      (by rw [hv, show (y.bexp : Int) - 1023 + 1 = ((53 : Nat) : Int) + ((y.bexp : Int) - 1075) by omega]; exact b2)
    omega

/-- `dval(&d2) = x; word0(&d2) -= 31*Exp_msk1;` (dtoa.c:2313-2314) for a 32-bit `x` with its
top bit set gives `x / 2 ** 31`. -/
theorem sub_d2 {X : Nat} (h1 : 2 ^ 31 ≤ X) (h2 : X < 2 ^ 32) :
    (setWord0 (F64.ofInt X) (word0 (F64.ofInt X) + 2 ^ 32 - 31 * Exp_msk1)).isFinite = true ∧
    (setWord0 (F64.ofInt X) (word0 (F64.ofInt X) + 2 ^ 32 - 31 * Exp_msk1)).toRat = (X : Rat) * pw (-31) := by
  have hd := ofInt_small (n := (X : Int)) (by omega)
  generalize F64.ofInt X = d at hd ⊢
  obtain ⟨df, dv⟩ := hd
  push_cast at dv
  have hX1 : pw 31 ≤ (X : Rat) := by
    rw [show (31 : Int) = ((31 : Nat) : Int) from rfl, pw_natCast]; exact Rat.natCast_le_natCast.2 h1
  have hX2 : (X : Rat) < pw (31 + 1) := by
    rw [show (31 + 1 : Int) = ((32 : Nat) : Int) from rfl, pw_natCast]; exact Rat.natCast_lt_natCast.2 h2
  have ds : d.sign = false := by
    cases h : d.sign
    · rfl
    · have := toRat_nonpos_of_sign df h; have := pw_pos 31; grind
  have db : d.bexp = 1054 := by
    have := bexp_of_range df ds (e := 31) (by omega) (by rw [dv]; exact hX1) (by rw [dv]; exact hX2)
    omega
  obtain ⟨w1, w2, w3⟩ := word_parts d
  simp only [ds, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, db] at w1
  have hfl := frac_lt d
  have hw : (word0 d + 2 ^ 32 - 31 * Exp_msk1) % 2 ^ 32 = 1023 * 2 ^ 20 + d.frac / 2 ^ 32 := by
    rw [w1]; unfold Exp_msk1; omega
  have hbits : (setWord0 d (word0 d + 2 ^ 32 - 31 * Exp_msk1)).bits = 1023 * 2 ^ 52 + d.frac := by
    unfold setWord0 mkWords
    rw [hw, w2, bits_ofBits]; omega
  generalize setWord0 d (word0 d + 2 ^ 32 - 31 * Exp_msk1) = y at hbits ⊢
  have hbe : y.bexp = 1023 := by show (y.bits / 2 ^ 52) % 2048 = _; rw [hbits]; omega
  have hfr : y.frac = d.frac := by show y.bits % 2 ^ 52 = _; rw [hbits]; omega
  have hsg : y.sign = false := by unfold F64.sign; rw [hbits]; simp; omega
  have hfin : y.isFinite = true := by unfold F64.isFinite; rw [hbe]; simp
  refine ⟨hfin, ?_⟩
  rw [← dv, toRat_of_finite hfin, toRat_of_finite df, hsg, ds]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hm : y.mant = d.mant := by unfold F64.mant; rw [hbe, db, hfr]; simp
  have hl : y.lsbExp = d.lsbExp + -31 := by unfold F64.lsbExp; rw [hbe, db]; omega
  rw [hm, hl, pw_add, Rat.mul_assoc]

/-- The 32 leading bits of a fraction of bit length `L`, dtoa.c:2311-2312:
`x * 2 ** (L - 32) <= f < (x + 1) * 2 ** (L - 32)` (exact when `L <= 32`). -/
theorem sub_x {f L : Nat} (hL1 : 1 ≤ L) (hL2 : L ≤ 52) (h1 : 2 ^ (L - 1) ≤ f) (h2 : f < 2 ^ L) :
    let X := if 32 < (L : Int) then shl32 (f / 2 ^ 32) (64 - (L : Int)).toNat ||| (f % 2 ^ 32 / 2 ^ ((L : Int) - 32).toNat)
      else shl32 (f % 2 ^ 32) (32 - (L : Int)).toNat
    2 ^ 31 ≤ X ∧ X < 2 ^ 32 ∧ X * 2 ^ (L - 32) ≤ f * 2 ^ (32 - L) ∧ f * 2 ^ (32 - L) < (X + 1) * 2 ^ (L - 32) := by
  intro X
  by_cases hL : 32 < L
  · obtain ⟨a, rfl⟩ : ∃ a, L = a + 32 := ⟨L - 32, by omega⟩
    have e1 : (64 - ((a + 32 : Nat) : Int)).toNat = 32 - a := by omega
    have e2 : (((a + 32 : Nat) : Int) - 32).toNat = a := by omega
    have pa : 0 < 2 ^ a := Nat.two_pow_pos a
    have p32 : 2 ^ 32 = 2 ^ (32 - a) * 2 ^ a := by rw [← Nat.pow_add]; congr 1; omega
    have pL : 2 ^ (a + 32) = 2 ^ 32 * 2 ^ a := by rw [Nat.pow_add, Nat.mul_comm]
    have hw0 : f / 2 ^ 32 < 2 ^ a := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← pL]; exact h2
    have hw1 : f % 2 ^ 32 / 2 ^ a < 2 ^ (32 - a) := by
      rw [Nat.div_lt_iff_lt_mul pa, ← p32]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hX : X = f / 2 ^ a := by
      show (if 32 < ((a + 32 : Nat) : Int) then _ else _) = _
      rw [if_pos (by omega), e1, e2, shl32_eq (by omega), show 32 - (32 - a) = a by omega,
        Nat.mod_eq_of_lt hw0, or_add hw1]
      have hf : f = f % 2 ^ 32 + 2 ^ (32 - a) * (f / 2 ^ 32) * 2 ^ a := by
        have := Nat.mod_add_div f (2 ^ 32)
        rw [Nat.mul_assoc, Nat.mul_comm (f / 2 ^ 32), ← Nat.mul_assoc, ← p32]; omega
      conv => rhs; rw [hf]
      rw [Nat.add_mul_div_right _ _ pa]; omega
    have hs : 32 - (a + 32) = 0 := by omega
    have ht : a + 32 - 32 = a := by omega
    rw [hs, ht, Nat.pow_zero, Nat.mul_one, hX]
    refine ⟨?_, ?_, Nat.div_mul_le_self _ _, ?_⟩
    · rw [Nat.le_div_iff_mul_le pa, ← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    · rw [Nat.div_lt_iff_lt_mul pa, ← Nat.pow_add, Nat.add_comm]; exact h2
    · have := Nat.lt_mul_div_succ f pa
      rw [Nat.mul_comm]; exact this
  · have e3 : (32 - (L : Int)).toNat = 32 - L := by omega
    have hf32 : f < 2 ^ 32 := Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hX : X = 2 ^ (32 - L) * f := by
      show (if 32 < (L : Int) then _ else _) = _
      rw [if_neg (by omega), e3, shl32_eq (by omega), show 32 - (32 - L) = L by omega,
        Nat.mod_eq_of_lt hf32, Nat.mod_eq_of_lt h2]
    have ht : L - 32 = 0 := by omega
    rw [ht, Nat.pow_zero, Nat.mul_one, Nat.mul_one, hX, Nat.mul_comm f]
    refine ⟨?_, ?_, Nat.le_refl _, Nat.lt_succ_self _⟩
    · have := Nat.mul_le_mul_left (2 ^ (32 - L)) h1
      rw [← Nat.pow_add, show 32 - L + (L - 1) = 31 by omega] at this; exact this
    · have := Nat.mul_lt_mul_of_pos_left h2 (Nat.two_pow_pos (32 - L))
      rw [← Nat.pow_add, show 32 - L + L = 32 by omega] at this; exact this


theorem pw_move {x y : Rat} {a b : Int} (h : x * pw a = y * pw b) : x = y * pw (b - a) := by
  have := congrArg (· * pw (-a)) h
  try simp only at this
  rw [Rat.mul_assoc, Rat.mul_assoc, ← pw_add, ← pw_add, show a + -a = 0 by omega, pw_zero,
    Rat.mul_one, show b + -a = b - a by omega] at this
  exact this

/-- For a nonzero subnormal, `bbits + be + 1074` from `d2b` (dtoa.c:2311) is the bit length
`L` of the fraction. -/
theorem sub_len {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp = 0)
    (hz : u.isZero = false) :
    ∃ L : Nat, ((d2b u).2.2 : Int) + (d2b u).2.1 + ((Bias : Int) + (P - 1) - 1) = L ∧ 1 ≤ L ∧ L ≤ 52 ∧
      2 ^ (L - 1) ≤ u.frac ∧ u.frac < 2 ^ L := by
  obtain ⟨-, hv, -⟩ := d2bSpec_proven u hf
  have hv := hv hz
  have hfr : u.frac ≠ 0 := fun h => by
    have := (isZero_eq u).2 ⟨hb, h⟩; rw [hz] at this; cases this
  have hu : u.toRat = (u.frac : Rat) * pw (-1074) := by
    rw [toRat_of_finite hf, hs]
    have hm : u.mant = u.frac := by unfold F64.mant; simp [hb]
    have hl : u.lsbExp = -1074 := by unfold F64.lsbExp; rw [hb]; rfl
    simp [hm, hl]
  have hfl := frac_lt u
  have hc : ((Bias : Int) + (P - 1) - 1) = 1074 := by decide
  rw [hc]
  generalize d2b u = D at hv ⊢
  obtain ⟨B, be, bb⟩ := D
  simp only at hv ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have h0 : (0 : Rat) ≤ (u.frac : Rat) * pw (-1074) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (pw_pos _))
  rw [hu, abs_of_nonneg h0] at h1
  by_cases he : 0 ≤ be + 1074
  · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le he
    have h5 := pw_move h1.symm
    rw [show be - -1074 = (t : Int) by omega, pw_natCast] at h5
    have h6 : u.frac = B.val * 2 ^ t := by exact_mod_cast h5
    have hbb : 1 ≤ bb := by
      rcases Nat.eq_zero_or_pos bb with h | h
      · subst h; simp at h4; omega
      · exact h
    have hlo : 2 ^ (bb + t - 1) ≤ u.frac := by
      rw [h6, show bb + t - 1 = (bb - 1) + t by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ h3
    have hhi : u.frac < 2 ^ (bb + t) := by
      rw [h6, Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h4 (Nat.two_pow_pos _)
    have h52 : bb + t - 1 < 52 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt hlo hfl)
    exact ⟨bb + t, by omega, by omega, by omega, hlo, hhi⟩
  · exfalso
    have h5 := pw_move h1
    obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -1074 - be by omega)
    rw [ht, pw_natCast] at h5
    have h6 : B.val = u.frac * 2 ^ t := by exact_mod_cast h5
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc] at h6
    omega


/-- The estimate is never too small for a nonzero subnormal: with `d2` the 32-bit leading
part of dtoa.c:2311-2314 and `i` its exponent (:2315), `u < 10 ** (floor(ds) + 1)`. -/
theorem k_sub {u : F64} (hs : u.sign = false) (hf : u.isFinite = true) (hb : u.bexp = 0)
    (hz : u.isZero = false) {i : Int}
    (hi : i = ((d2b u).2.2 : Int) + (d2b u).2.1 + ((Bias : Int) + (P - 1) - 1)) {x : Nat}
    (hx : x = if 32 < i then shl32 (word0 u) (64 - i).toNat ||| (word1 u / 2 ^ (i - 32).toNat)
      else shl32 (word1 u) (32 - i).toNat) :
    (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).isFinite = true ∧
    1 ≤ (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).toRat ∧
    (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1)).toRat < 2 ∧
    -1100 ≤ i - ((Bias : Int) + (P - 1) - 1 + 1) ∧ i - ((Bias : Int) + (P - 1) - 1 + 1) ≤ 1100 ∧
    u.toRat < (10 : Rat) ^ ((dsF (setWord0 (F64.ofInt x) (word0 (F64.ofInt x) + 2 ^ 32 - 31 * Exp_msk1))
      (i - ((Bias : Int) + (P - 1) - 1 + 1))).toRat.floor + 1) := by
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
  apply k_core df d1 d2' (by omega) (by omega)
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


theorem ds_range {d : F64} (hd : d.isFinite = true) (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2)
    {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100) :
    (dsF d i).isFinite = true ∧ -1000 ≤ (dsF d i).toRat ∧ (dsF d i).toRat ≤ 1000 := by
  obtain ⟨f, l, u⟩ := ds_near hd hd1 hd2 hi0 hi1
  have r0 := intR_le hi0
  have r1 := intR_le hi1
  push_cast at r0 r1
  unfold dsE q1 q2 q3 at *
  exact ⟨f, by grind, by grind⟩

/-- From `u < 10 ** (floor(ds) + 1)` to the `k` of dtoa.c:2322-2330. -/
theorem k_from_ds {u : F64} (hf : u.isFinite = true) {d : F64} (hd : d.isFinite = true)
    (hd1 : 1 ≤ d.toRat) (hd2 : d.toRat < 2) {i : Int} (hi0 : -1100 ≤ i) (hi1 : i ≤ 1100)
    (h : u.toRat < (10 : Rat) ^ ((dsF d i).toRat.floor + 1)) :
    u.toRat < (10 : Rat) ^ ((let k0 := (dsF d i).truncInt
      let k1 := if F64.lt (dsF d i) d0 && F64.ne (dsF d i) (F64.ofInt k0) then k0 - 1 else k0
      if 0 ≤ k1 && k1 ≤ Ten_pmax then (if F64.lt u (tens k1.toNat) then k1 - 1 else k1, false)
      else (k1, true) : Int × Bool).1 + 1) := by
  obtain ⟨f, l, u'⟩ := ds_range hd hd1 hd2 hi0 hi1
  simp only
  rw [k1_floor f l u']
  exact k_step hf h

end Dk

open Dk in
/-- The comment at dtoa.c:2274-2275: the estimate `k` of `floor(log10(u))` "should never
leave k too small". For every finite positive double `u`, the `k` that `_Py_dg_dtoa`
computes at dtoa.c:2276-2330 (normal and subnormal leading part, the `log10` estimate `ds`
in binary64, `floor`, then the `tens[k]` check) satisfies `u < 10 ** (k + 1)`. This is
what makes `b < 10 * S` hold before the first `quorem` (QuoremSpec). The statement copies
the model's text of those lines. -/
theorem dtoa_k_never_small (u : F64) (hf : u.isFinite = true) (hs : u.sign = false)
    (hz : u.isZero = false) :
    let (_, be, bbits) := d2b u
    let i0 : Nat := (word0 u / 2 ^ 20) &&& (Exp_mask / 2 ^ 20)
    let (d2', i1, _) : F64 × Int × Bool :=
      if i0 != 0 then
        (mkWords ((word0 u &&& Frac_mask) ||| Exp_1) (word1 u), (i0 : Int) - Bias, false)
      else
        let i : Int := bbits + be + ((Bias : Int) + (P - 1) - 1)
        let x : Nat :=
          if 32 < i then shl32 (word0 u) (64 - i).toNat ||| (word1 u / 2 ^ (i - 32).toNat)
          else shl32 (word1 u) (32 - i).toNat
        let d := F64.ofInt x
        (setWord0 d (word0 d + 2 ^ 32 - 31 * Exp_msk1), i - ((Bias : Int) + (P - 1) - 1 + 1), true)
    let ds := F64.add
      (F64.add (F64.mul (F64.sub d2' (F64.ofBits 0x3ff8000000000000))
          (F64.ofRat (mkRat 289529654602168 (10 ^ 15))))
        (F64.ofRat (mkRat 1760912590558 (10 ^ 13))))
      (F64.mul (F64.ofInt i1) (F64.ofRat (mkRat 301029995663981 (10 ^ 15))))
    let k0 := ds.truncInt
    let k1 := if F64.lt ds d0 && F64.ne ds (F64.ofInt k0) then k0 - 1 else k0
    let (k, _) : Int × Bool :=
      if 0 ≤ k1 && k1 ≤ Ten_pmax then
        (if F64.lt u (tens k1.toNat) then k1 - 1 else k1, false)
      else (k1, true)
    u.toRat < (10 : Rat) ^ (k + 1) := by
  have hsub := fun (hb : u.bexp = 0) => k_sub hs hf hb hz rfl rfl
  have hnorm := fun (hb : u.bexp ≠ 0) => k_normal hs hf hb
  have e : ∀ d i, F64.add (F64.add (F64.mul (F64.sub d (F64.ofBits 0x3ff8000000000000))
      (F64.ofRat (mkRat 289529654602168 (10 ^ 15)))) (F64.ofRat (mkRat 1760912590558 (10 ^ 13))))
      (F64.mul (F64.ofInt i) (F64.ofRat (mkRat 301029995663981 (10 ^ 15)))) = dsF d i := fun _ _ => rfl
  simp only [e]
  rw [i0_eq hs]
  generalize d2b u = D at hsub ⊢
  obtain ⟨B, be, bb⟩ := D
  simp only at hsub ⊢
  by_cases hb : u.bexp = 0
  · simp only [hb, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hsub hb
    have h := k_from_ds hf a1 a2 a3 a4 a5 a6
    generalize dsF _ _ = ds at h ⊢
    simpa using h
  · have hb' : (u.bexp != 0) = true := by simp [hb]
    simp only [hb', ↓reduceIte]
    obtain ⟨d2f, d2a, d2b'⟩ := d2_facts (u := u) hs
    have hbl := bexp_lt u
    have hfin := (isFinite_eq u).1 hf
    have h := k_from_ds hf d2f d2a d2b' (by unfold Bias; omega) (by unfold Bias; omega) (hnorm hb)
    generalize dsF _ _ = ds at h ⊢
    simpa using h

end PyLean.Binary64
