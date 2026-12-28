import PyLean.CoreLibs.CalStat.SqrtErr

/-!
`math.sqrt` of the float model near the exact root, the compensated sums of `math.sumprod` (`dl_sum`, `dl_mul`, `tl_fma`, `tl_to_d`)
with their errors.
-/

namespace PyLean.CoreLibs.CalStat.SqrtP

open PyLean
open PyLean.Binary64
open PyLean.Binary64.F64 (abs_eq_ite abs_neg rep_neg)
open PyLean.MathInt (OnGrid onGrid_add onGrid_neg onGrid_sub rep_onGrid rep_of_onGrid sterbenzQ)

theorem abs_iff {a b : Rat} : Rat.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  rw [abs_eq_ite]; constructor
  · split <;> grind
  · split <;> grind

theorem is_fin {x : Flt} {q : Rat} (h : Is x q) (hq : q ≠ 0) : x = .fin q := by
  obtain ⟨h1, h2, -, -⟩ := h
  cases x <;> simp_all [Flt.isFinite, Flt.toRat]

theorem is_sub {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (h : Rat.abs (a - b) < overflowLimit) : Is (Flt.sub x y) (R (a - b)) := by
  rw [Rat.sub_eq_add_neg] at h ⊢; exact is_add hx (is_neg hy) h

theorem rep_zero : Rep binary64 0 := ⟨0, 0, by decide, by decide, .inl (by simp)⟩

theorem lim_big : pw 1001 < overflowLimit := by decide +kernel

theorem is_pz : Is Flt.pz 0 := ⟨rfl, rfl, rep_zero, by decide +kernel⟩

/-! ### Grids -/

theorem grid_step {k : Int} {a b : Rat} (ha : OnGrid k a) (hb : OnGrid k b) (h : a < b) : a + pw k ≤ b := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  have hp := pw_pos k
  have : (m : Rat) < n := Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hp)
  have h2 : m < n := by exact_mod_cast this
  have h3 : ((m + 1 : Int) : Rat) ≤ n := by exact_mod_cast h2
  have := Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hp)
  push_cast at this; grind

theorem grid_top {j : Int} {x : Rat} (hj : -1074 ≤ j) (hx : Rep binary64 x) (h1 : pw (52 + j) ≤ x) : OnGrid j x := by
  obtain ⟨M, E, hM, hE, hq⟩ := hx
  have hp := pw_pos E
  have p0 := pw_pos (52 + j)
  have hn : (0 : Rat) ≤ M * pw E := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hp)
  have hv : x = M * pw E := by rcases hq with h | h <;> grind
  have := MathInt.mant_lt_pw (E := E) hM
  have hh : j ≤ E := by
    apply Classical.byContradiction; intro hc
    have : pw (53 + E) ≤ pw (52 + j) := pw_le (by omega)
    grind
  exact MathInt.onGrid_mono hh ⟨M, by rw [hv, Rat.intCast_natCast]⟩

theorem pw_grid {k n : Int} (h : k ≤ n) : OnGrid k (pw n) := MathInt.onGrid_mono h ⟨1, by simp⟩

/-- The largest number below a power of two. -/
theorem rep_below {j : Int} {x : Rat} (hj : -1074 ≤ j) (hx : Rep binary64 x) (h2 : x < pw (53 + j)) : x ≤ pw (53 + j) - pw j := by
  by_cases h1 : pw (52 + j) ≤ x
  · have := grid_step (grid_top hj hx h1) (pw_grid (by omega)) h2; grind
  · have e1 : pw (53 + j) = 2 * pw (52 + j) := by rw [show (53 : Int) + j = 52 + j + 1 by omega, pw_succ]
    have e2 : pw j ≤ pw (52 + j) := pw_le (by omega)
    grind

/-! ### The square root -/

theorem or_one (r : Nat) : (r % 2 = 1 ∧ r ||| 1 = r) ∨ (r % 2 = 0 ∧ r ||| 1 = r + 1) := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · right
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (r / 2)
    rw [show 2 ^ 1 * (r / 2) = r by omega] at this
    exact ⟨h, this.symm⟩
  · left
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) (r / 2)
    rw [show 2 ^ 1 * (r / 2) + 1 = r by omega] at this
    exact ⟨h, by conv => lhs; rw [this]
                 rw [Nat.or_assoc, Nat.or_self, ← this]⟩

/-- What `sqrtRat` rounds: a number whose square is within `2 ** -60` of `q`, relatively. -/
theorem sqrtRat_eq {q : Rat} (hq : 0 < q) : ∃ (r r' : Nat) (k p : Int), pw k ≤ q ∧ q < pw (k + 1) ∧ p = 64 - k / 2 ∧ Flt.sqrtRat q = Flt.ofRat ((r' : Rat) * pw (-p)) ∧
    ((r * r : Nat) : Rat) ≤ q * pw (2 * p) ∧ q * pw (2 * p) < (((r + 1) * (r + 1) : Nat) : Rat) ∧
    ((r' = r ∧ (r % 2 = 1 ∨ ((r * r : Nat) : Rat) = q * pw (2 * p))) ∨ (r' = r + 1 ∧ r % 2 = 0)) := by
  obtain ⟨hn, hd, hv⟩ := natAbs_div_den (Rat.ne_of_gt hq)
  rw [if_neg (by grind)] at hv
  obtain ⟨k1, k2⟩ := floorLog2Q_spec hn hd
  rw [hv] at k1 k2
  unfold Flt.sqrtRat
  dsimp only
  rw [floorLog2_eq, pow2_eq, pow2_eq]
  generalize floorLog2Q q.num.natAbs q.den = k at *
  generalize hp : 64 - k / 2 = p
  have hs : 0 < q * pw (2 * p) := Rat.mul_pos hq (pw_pos _)
  obtain ⟨s, hsd⟩ : ∃ s, q * pw (2 * p) = s := ⟨_, rfl⟩
  rw [hsd] at hs ⊢
  obtain ⟨sn, sd, sv⟩ := natAbs_div_den (Rat.ne_of_gt hs)
  rw [if_neg (by grind)] at sv
  obtain ⟨r, i1, i2, i3⟩ := MathInt.isqrtFloorSqrt_proven (s.num.natAbs / s.den)
  rw [i1]; dsimp only
  have sd' : (0 : Rat) < s.den := by exact_mod_cast sd
  have lo : ((s.num.natAbs / s.den : Nat) : Rat) ≤ s := by
    conv => rhs; rw [← sv]
    refine Rat.not_lt.1 ?_
    rw [Rat.div_lt_iff sd', Rat.not_lt]; exact_mod_cast Nat.div_mul_le_self _ _
  have hi : s < ((s.num.natAbs / s.den + 1 : Nat) : Rat) := by
    conv => lhs; rw [← sv]
    rw [Rat.div_lt_iff sd']
    have := Nat.lt_div_mul_add (a := s.num.natAbs) sd
    have h2 : s.num.natAbs < (s.num.natAbs / s.den + 1) * s.den := by rw [Nat.add_mul, Nat.one_mul]; exact this
    exact_mod_cast h2
  refine ⟨r, _, k, p, k1, k2, hp.symm, rfl, ?_, ?_, ?_⟩
  · have : ((r * r : Nat) : Rat) ≤ ((s.num.natAbs / s.den : Nat) : Rat) := by exact_mod_cast i2
    grind
  · have : ((s.num.natAbs / s.den + 1 : Nat) : Rat) ≤ (((r + 1) * (r + 1) : Nat) : Rat) := by exact_mod_cast i3
    grind
  · split
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      left; refine ⟨rfl, .inr ?_⟩
      conv => rhs; rw [hsd, ← sv]
      rw [he.1, he.2]; grind
    · rcases or_one r with h | h
      · left; exact ⟨h.2, .inl h.1⟩
      · right; exact ⟨h.2, h.1⟩

theorem sq_near {r r' s : Rat} (h0 : 0 ≤ r) (h1 : r * r ≤ s) (h2 : s < (r + 1) * (r + 1)) (hs : 340282366920938463463374607431768211456 ≤ s) (hr : r' = r ∨ r' = r + 1) :
    Rat.abs (r' * r' - s) ≤ 1 / 1152921504606846976 * s := by
  have hb : 4611686018427387904 ≤ r := by
    apply Rat.not_lt.1; intro hc
    have : (r + 1) * (r + 1) ≤ 4611686018427387905 * 4611686018427387905 := by
      refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (c := r + 1) (b := 4611686018427387905) (by grind) (by grind)) (Rat.mul_le_mul_of_nonneg_right (by grind) (by grind))
    grind
  have hb2 : 4611686018427387904 * r ≤ r * r := Rat.mul_le_mul_of_nonneg_right hb h0
  rw [abs_iff]
  rcases hr with rfl | rfl <;> constructor <;> grind

theorem sqrt_near {q : Rat} (h0 : pw (-1074) ≤ q) (h1 : Rep binary64 q) (h2 : q < pw 1024) :
    ∃ h, 0 < h ∧ Is (Flt.sqrtRat q) h ∧ Rat.abs (h * h - q) ≤ 1 / 2251799813685248 * q ∧ h * h ≤ pw 1024 - pw 971 := by
  have hq : 0 < q := by have := pw_pos (-1074); grind
  obtain ⟨r, r', k, p, k1, k2, hp, he, r1, r2, r3⟩ := sqrtRat_eq hq
  have hk : -1074 ≤ k := by
    apply Classical.byContradiction; intro hc
    have : pw (k + 1) ≤ pw (-1074) := pw_le (by omega)
    grind
  have hk2 : k ≤ 1023 := by
    apply Classical.byContradiction; intro hc
    have : pw 1024 ≤ pw k := pw_le (by omega)
    grind
  have hs : 340282366920938463463374607431768211456 ≤ q * pw (2 * p) := by
    have h3 : pw 128 ≤ pw k * pw (2 * p) := by rw [← pw_add]; exact pw_le (by omega)
    rw [show pw 128 = 340282366920938463463374607431768211456 by decide +kernel] at h3
    exact Rat.le_trans h3 (Rat.mul_le_mul_of_nonneg_right k1 (Rat.le_of_lt (pw_pos _)))
  have near := sq_near (r := (r : Rat)) (r' := (r' : Rat)) Rat.natCast_nonneg (by exact_mod_cast r1) (by push_cast at r2; exact r2) hs
    (by rcases r3 with h | h
        · left; rw [h.1]
        · right; rw [h.1]; push_cast; rfl)
  have cancel : pw (2 * p) * (pw (-p) * pw (-p)) = 1 := by rw [← pw_add, ← pw_add, show 2 * p + (-p + -p) = 0 by omega, pw_zero]
  have hpp := pw_pos (-p)
  have hsq0 : 0 < pw (-p) * pw (-p) := Rat.mul_pos hpp hpp
  have near2 : Rat.abs (((r' : Rat) * pw (-p)) * ((r' : Rat) * pw (-p)) - q) ≤ 1 / 1152921504606846976 * q := by
    have e1 : ((r' : Rat) * pw (-p)) * ((r' : Rat) * pw (-p)) - q = ((r' : Rat) * r' - q * pw (2 * p)) * (pw (-p) * pw (-p)) := by grind
    rw [e1, Binary64.abs_mul_pos _ hsq0]
    have := Rat.mul_le_mul_of_nonneg_right near (Rat.le_of_lt hsq0)
    grind
  generalize hx : (r' : Rat) * pw (-p) = x at *
  have hx0 : 0 ≤ x := by rw [← hx]; exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt hpp)
  rw [abs_iff] at near2
  have b0 : pw (-1074) = pw (-537) * pw (-537) := by rw [← pw_add]; rfl
  have pm := pw_pos (-537)
  have hxl : pw (-538) ≤ x := by
    apply Rat.not_lt.1; intro hc
    have : x * x ≤ pw (-538) * pw (-538) := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hc) hx0) (Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) (Rat.le_of_lt (pw_pos _)))
    have e : pw (-1074) = 4 * (pw (-538) * pw (-538)) := by decide +kernel
    have := Rat.mul_pos (pw_pos (-538)) (pw_pos (-538))
    grind
  have hxu : x < pw 513 := by
    apply Rat.not_le.1; intro hc
    have : pw 513 * pw 513 ≤ x * x := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt (pw_pos _))) (Rat.mul_le_mul_of_nonneg_right hc hx0)
    have e : pw 513 * pw 513 = 4 * pw 1024 := by decide +kernel
    grind
  have xl : Rat.abs x < overflowLimit := by
    rw [abs_of_nonneg hx0]; have : pw 513 < overflowLimit := by decide +kernel
    grind
  have en : Rat.abs (x - R x) ≤ 1 / 9007199254740992 * x := by
    rcases R_err xl with h | h
    · have : eta ≤ 1 / 9007199254740992 * pw (-538) := by decide +kernel
      grind
    · rwa [abs_of_nonneg hx0] at h
  rw [abs_iff] at en
  have is := is_ofRat xl
  rw [← he] at is
  have rp : 0 < R x := by have := pw_pos (-538); grind
  have ex : R x * R x - x * x = (R x - x) * (R x + x) := by grind
  have m1 : (R x - x) * (R x + x) ≤ 1 / 9007199254740992 * x * (R x + x) := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have m2 : -(1 / 9007199254740992 * x) * (R x + x) ≤ (R x - x) * (R x + x) := Rat.mul_le_mul_of_nonneg_right (by grind) (by grind)
  have m3 : x * (R x + x) ≤ x * (18014398509481985 / 9007199254740992 * x) := Rat.mul_le_mul_of_nonneg_left (by grind) hx0
  have fin : Rat.abs (R x * R x - q) ≤ 1 / 2251799813685248 * q := by rw [abs_iff]; constructor <;> grind
  refine ⟨R x, rp, is, fin, ?_⟩
  by_cases hbig : q < pw 1023
  · rw [abs_iff] at fin
    have : pw 1024 = 2 * pw 1023 := by decide +kernel
    have : pw 971 ≤ 1 / 2 * pw 1023 := by decide +kernel
    grind
  · have hk3 : k = 1023 := by
      apply Classical.byContradiction; intro hc
      have : pw (k + 1) ≤ pw 1023 := pw_le (by omega)
      grind
    subst hk3
    have hp' : p = -447 := by rw [hp]; rfl
    subst hp'
    have top := rep_below (j := 971) (by omega) h1 h2
    have r4 : r * r ≤ 2 ^ 130 - 2 ^ 77 := by
      have : ((r * r : Nat) : Rat) ≤ (pw 1024 - pw 971) * pw (2 * -447) := Rat.le_trans r1 (Rat.mul_le_mul_of_nonneg_right top (Rat.le_of_lt (pw_pos _)))
      rw [show (pw 1024 - pw 971) * pw (2 * -447) = ((2 ^ 130 - 2 ^ 77 : Nat) : Rat) by decide +kernel] at this
      exact_mod_cast this
    have r5 : r < 2 ^ 65 - 2 ^ 11 := by
      apply Classical.byContradiction; intro hc
      have := Nat.mul_le_mul (Nat.not_lt.1 hc) (Nat.not_lt.1 hc)
      omega
    have r6 : r' < 2 ^ 65 - 2 ^ 11 := by omega
    have x1 : x < pw 512 - pw 458 := by
      have : (r' : Rat) < ((2 ^ 65 - 2 ^ 11 : Nat) : Rat) := by exact_mod_cast r6
      have := Rat.mul_lt_mul_of_pos_right this hpp
      rw [hx, show ((2 ^ 65 - 2 ^ 11 : Nat) : Rat) * pw (- -447) = pw 512 - pw 458 by decide +kernel] at this
      exact this
    have y1 : Rep binary64 (pw 512 - pw 459) := ⟨2 ^ 53 - 1, 459, by decide, by decide, .inl (by decide +kernel)⟩
    have n := R_nearest xl y1
    have e459 : pw 459 = 2 * pw 458 := by decide +kernel
    have p458 := pw_pos 458
    have x2 : R x < pw 512 := by
      rw [abs_eq_ite, abs_eq_ite (x - _)] at n
      split at n <;> split at n <;> grind
    have x3 := rep_below (j := 459) (by omega) (R_rep xl) x2
    have x4 : R x * R x ≤ (pw 512 - pw 459) * (pw 512 - pw 459) :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_left x3 (Rat.le_of_lt rp)) (Rat.mul_le_mul_of_nonneg_right x3 (by decide +kernel))
    have : (pw 512 - pw 459) * (pw 512 - pw 459) ≤ pw 1024 - pw 971 := by decide +kernel
    grind

/-! ### `dl_sum` -/

/-- A sum that is a float comes out exactly, with no rest. -/
theorem dlSum_exact {x y : Flt} {a b : Rat} (hx : Is x a) (hy : Is y b) (ha : Rat.abs a < overflowLimit) (hb : Rat.abs b < overflowLimit)
    (hr : Rep binary64 (a + b)) (hab : Rat.abs (a + b) < overflowLimit) : Is (dlSum x y).hi (a + b) ∧ Is (dlSum x y).lo 0 := by
  have h1 := is_add hx hy hab
  rw [R_exact hab hr] at h1
  have e1 : a + b - a = b := by grind
  have h2 := is_sub h1 hx (by rw [e1]; exact hb)
  rw [e1, R_exact hb hy.2.2.1] at h2
  have e2 : a + b - b = a := by grind
  have h3 := is_sub h1 h2 (by rw [e2]; exact ha)
  rw [e2, R_exact ha hx.2.2.1] at h3
  have z : Rat.abs 0 < overflowLimit := lim_pos
  have h4 := is_sub hx h3 (by rw [show a - a = 0 by grind]; exact z)
  have h5 := is_sub hy h2 (by rw [show b - b = 0 by grind]; exact z)
  rw [show a - a = 0 by grind, R_zero] at h4
  rw [show b - b = 0 by grind, R_zero] at h5
  have h6 := is_add h4 h5 (by rw [Rat.add_zero]; exact z)
  rw [Rat.add_zero, R_zero] at h6
  exact ⟨h1, h6⟩

theorem lim_of {q M : Rat} (h : Rat.abs q ≤ M) (hM : M ≤ pw 1001) : Rat.abs q < overflowLimit := by have := lim_big; grind

/-- Any sum: rounded once, and the rest is at most `6 u M`. -/
theorem dlSum_near {x y : Flt} {a b M : Rat} (hx : Is x a) (hy : Is y b) (ha : Rat.abs a ≤ M) (hb : Rat.abs b ≤ M) (hM : 4 * M ≤ pw 1001) :
    Is (dlSum x y).hi (R (a + b)) ∧ Rat.abs (R (a + b) - (a + b)) ≤ 2 / 9007199254740992 * M ∧
      ∃ L, Is (dlSum x y).lo L ∧ Rat.abs L ≤ 7 / 9007199254740992 * M := by
  have m0 : 0 ≤ M := Rat.le_trans (abs_nonneg a) ha
  have ha' := abs_iff.1 ha
  have hb' := abs_iff.1 hb
  have s0 : Rat.abs (a + b) ≤ 2 * M := abs_iff.2 (by constructor <;> grind)
  have h1 := is_add hx hy (lim_of s0 (by grind))
  have e1 := add_rel hx.2.2.1 hy.2.2.1 (lim_of s0 (by grind))
  have e1' := abs_iff.1 (Rat.le_trans e1 (Rat.mul_le_mul_of_nonneg_left s0 (by decide +kernel)))
  have s2 : Rat.abs (R (a + b) - a) ≤ 2 * M := abs_iff.2 (by constructor <;> grind)
  have h2 := is_sub h1 hx (lim_of s2 (by grind))
  have e2 := add_rel h1.2.2.1 (rep_neg hx.2.2.1) (by rw [← Rat.sub_eq_add_neg]; exact lim_of s2 (by grind))
  rw [← Rat.sub_eq_add_neg] at e2
  have s2' : Rat.abs (R (a + b) - a) ≤ 9007199254740994 / 9007199254740992 * M := abs_iff.2 (by constructor <;> grind)
  have e2' := abs_iff.1 (Rat.le_trans e2 (Rat.mul_le_mul_of_nonneg_left s2' (by decide +kernel)))
  generalize hz : R (R (a + b) - a) = z at *
  have s3 : Rat.abs (R (a + b) - z) ≤ 9007199254740994 / 9007199254740992 * M := abs_iff.2 (by constructor <;> grind)
  have h3 := is_sub h1 h2 (lim_of s3 (by grind))
  have e3 := add_rel h1.2.2.1 (rep_neg h2.2.2.1) (by rw [← Rat.sub_eq_add_neg]; exact lim_of s3 (by grind))
  rw [← Rat.sub_eq_add_neg] at e3
  have e3' := abs_iff.1 (Rat.le_trans e3 (Rat.mul_le_mul_of_nonneg_left s3 (by decide +kernel)))
  generalize hw : R (R (a + b) - z) = w at *
  have s4 : Rat.abs (a - w) ≤ 5 / 2 / 9007199254740992 * M := abs_iff.2 (by constructor <;> grind)
  have h4 := is_sub hx h3 (lim_of s4 (by grind))
  have e4 := add_rel hx.2.2.1 (rep_neg h3.2.2.1) (by rw [← Rat.sub_eq_add_neg]; exact lim_of s4 (by grind))
  rw [← Rat.sub_eq_add_neg] at e4
  have e4' := abs_iff.1 (Rat.le_trans e4 (Rat.mul_le_mul_of_nonneg_left s4 (by decide +kernel)))
  have s5 : Rat.abs (b - z) ≤ 7 / 2 / 9007199254740992 * M := abs_iff.2 (by constructor <;> grind)
  have h5 := is_sub hy h2 (lim_of s5 (by grind))
  have e5 := add_rel hy.2.2.1 (rep_neg h2.2.2.1) (by rw [← Rat.sub_eq_add_neg]; exact lim_of s5 (by grind))
  rw [← Rat.sub_eq_add_neg] at e5
  have e5' := abs_iff.1 (Rat.le_trans e5 (Rat.mul_le_mul_of_nonneg_left s5 (by decide +kernel)))
  have s4' := abs_iff.1 s4
  have s5' := abs_iff.1 s5
  have s6 : Rat.abs (R (a - w) + R (b - z)) ≤ 13 / 2 / 9007199254740992 * M := abs_iff.2 (by constructor <;> grind)
  have h6 := is_add h4 h5 (lim_of s6 (by grind))
  have e6 := add_rel h4.2.2.1 h5.2.2.1 (lim_of s6 (by grind))
  have e6' := abs_iff.1 (Rat.le_trans e6 (Rat.mul_le_mul_of_nonneg_left s6 (by decide +kernel)))
  have s6' := abs_iff.1 s6
  exact ⟨h1, abs_iff.2 (by constructor <;> grind), _, h6, abs_iff.2 (by constructor <;> grind)⟩

end PyLean.CoreLibs.CalStat.SqrtP
