import PyLean.CoreLibs.Ptm.Laws
import PyLean.Binary64.FloatRem

/-! Proofs of the laws of Python/pytime.c about whole numbers. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Ptm
open PyLean.Binary64
variable {O S T : Type}

theorem c64_of {x : Int} (h : I64 x) : c64 x = some x := if_pos h
theorem clamp_of {x : Int} (h : I64 x) : clamp x = x := by unfold clamp I64 at *; (repeat' split) <;> omega
theorem clamp_I64 (x : Int) : I64 (clamp x) := by unfold clamp I64 MIN MAX; (repeat' split) <;> omega

theorem gcdLoop_eq : ∀ (n : Nat) (x y : Int), 0 ≤ x → 0 ≤ y → y.toNat < n → gcdLoop n x y = (Int.gcd x y : Int) := by
  intro n
  induction n with
  | zero => intro x y _ _ h; omega
  | succ n ih =>
    intro x y hx hy h
    unfold gcdLoop
    split
    · rename_i h0
      have h1 := Int.emod_nonneg x h0
      have h2 := Int.emod_lt_of_pos x (show 0 < y by omega)
      rw [Int.tmod_eq_emod_of_nonneg hx, ih y (x % y) hy h1 (by omega)]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      show ((Nat.gcd n (m % n) : Nat) : Int) = ((Nat.gcd m n : Nat) : Int)
      rw [Nat.gcd_comm n, ← Nat.gcd_rec, Nat.gcd_comm]
    · rename_i h0
      have : y = 0 := by omega
      subst this; rw [Int.gcd_zero_right]; omega
theorem gcd_eq {x y : Int} (hx : 1 ≤ x) (hy : 1 ≤ y) : gcd_ x y = (Int.gcd x y : Int) := gcdLoop_eq _ x y (by omega) (by omega) (by omega)

theorem fracSet_law (n d : Int) : (n < 1 ∨ d < 1 → fracSet_ n d = (-1, none)) ∧ (1 ≤ n → 1 ≤ d → (fracSet_ n d).1 = 0 ∧ match (fracSet_ n d).2 with
    | none => False
    | some (a, b) => 1 ≤ a ∧ 1 ≤ b ∧ a * d = b * n ∧ Int.gcd a b = 1) := by
  refine ⟨fun h => if_pos h, fun hn hd => ?_⟩
  have e : fracSet_ n d = (0, some (n.tdiv (Int.gcd n d), d.tdiv (Int.gcd n d))) := by
    unfold fracSet_; rw [if_neg (by omega), gcd_eq hn hd]
  rw [e]
  have hg : 0 < Int.gcd n d := Int.gcd_pos_of_ne_zero_left _ (by omega)
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left n d
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right n d
  have hcop := Int.gcd_ediv_gcd_ediv_gcd hg
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tdiv_eq_ediv_of_nonneg (by omega)]
  generalize hG : Int.gcd n d = G at *
  have hG' : (G : Int) ≠ 0 := by omega
  have e1 : n / (G : Int) = a := by rw [ha]; exact Int.mul_ediv_cancel_left _ hG'
  have e2 : d / (G : Int) = b := by rw [hb]; exact Int.mul_ediv_cancel_left _ hG'
  rw [e1, e2] at hcop ⊢
  have hGp : 0 < (G : Int) := by omega
  refine ⟨rfl, ?_, ?_, ?_, hcop⟩
  · apply Int.pos_of_mul_pos_right (a := (G : Int)) <;> omega
  · apply Int.pos_of_mul_pos_right (a := (G : Int)) <;> omega
  · rw [hb]; conv => rhs; rw [ha]
    grind

theorem add_law {a b : Int} (ha : I64 a) (hb : I64 b) : add_ a b = some (clamp (a + b), code (a + b)) := by
  unfold add_
  by_cases h : I64 (a + b)
  · rw [clamp_of h, c64_of h]; unfold code; rw [if_pos h]; unfold I64 MIN MAX at *; rw [if_neg (by omega), if_neg (by omega)]; rfl
  · unfold code; rw [if_neg h]; unfold clamp I64 MIN MAX at *
    by_cases hp : 0 < b
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
theorem Add_law {a b : Int} (ha : I64 a) (hb : I64 b) : Add_ a b = some (clamp (a + b)) := by unfold Add_; rw [add_law ha hb]; rfl

theorem mulCheck_law {a b : Int} (hb : 0 ≤ b) : mulCheck_ a b = true ↔ ¬ I64 (a * b) := by
  unfold mulCheck_
  split
  · rename_i h0
    have hb' : 0 < b := by omega
    have e1 : MIN.tdiv b = -((2 ^ 63 : Int) / b) := by unfold MIN; rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by decide)]
    have e2 : MAX.tdiv b = MAX / b := Int.tdiv_eq_ediv_of_nonneg (by decide)
    have h1 : -a ≤ (2 ^ 63 : Int) / b ↔ -a * b ≤ 2 ^ 63 := Int.le_ediv_iff_mul_le hb'
    have h2 : a ≤ MAX / b ↔ a * b ≤ MAX := Int.le_ediv_iff_mul_le hb'
    rw [e1, e2]
    rw [Int.neg_mul] at h1
    unfold I64
    unfold MIN at *
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have : b = 0 := by omega
    subst this; simp [I64, MIN, MAX]

theorem mul_law {a b : Int} (hb : 0 ≤ b) : mul_ a b = some (clamp (a * b), code (a * b)) := by
  unfold mul_
  split
  · rename_i h
    have h := (mulCheck_law hb).1 h
    have hs : (0 ≤ a → 0 ≤ a * b) ∧ (a < 0 → a * b ≤ 0) := ⟨fun h => Int.mul_nonneg h hb, fun h => Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hb⟩
    unfold clamp code
    rw [if_neg h]
    unfold I64 MIN MAX at *
    (repeat' split) <;> first | rfl | omega
  · rename_i h
    have h : I64 (a * b) := Decidable.byContradiction fun h' => h ((mulCheck_law hb).2 h')
    rw [c64_of h, clamp_of h]; unfold code; rw [if_pos h]; rfl
theorem Mul_law {a b : Int} (hb : 0 ≤ b) : Mul_ a b = some (clamp (a * b)) := by unfold Mul_; rw [mul_law hb]; rfl

/-- Of two parts with one sign the sum is clamped as the whole -/
theorem clamp_two {p r : Int} (h : (0 ≤ p ∧ 0 ≤ r) ∨ (p ≤ 0 ∧ r ≤ 0)) : clamp (clamp p + r) = clamp (p + r) := by
  unfold clamp MIN MAX; (repeat' split) <;> omega

theorem tdiv_split {t n d : Int} (hd : 1 ≤ d) : (t * n).tdiv d = t.tdiv d * n + (t.tmod d * n).tdiv d ∨ ¬ (0 ≤ n) := by
  by_cases hn : 0 ≤ n
  · left
    have hb : ∀ x : Int, 0 ≤ x → (x * n).tdiv d = x.tdiv d * n + (x.tmod d * n).tdiv d := by
      intro x hx
      have h1 := Int.emod_nonneg x (show d ≠ 0 by omega)
      have h2 := Int.mul_ediv_add_emod x d
      rw [Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg hx hn), Int.tdiv_eq_ediv_of_nonneg hx, Int.tmod_eq_emod_of_nonneg hx, Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg h1 hn)]
      have e : x * n = x % d * n + d * (x / d * n) := by
        conv => lhs; rw [← h2]
        grind
      rw [e, Int.add_mul_ediv_left _ _ (by omega)]; omega
    by_cases ht : 0 ≤ t
    · exact hb t ht
    · have := hb (-t) (by omega)
      rw [Int.neg_mul, Int.neg_tdiv, Int.neg_tdiv, Int.neg_tmod, Int.neg_mul, Int.neg_mul, Int.neg_tdiv] at this
      omega
  · right; exact hn

theorem tdiv_I64 {x d : Int} (hx : I64 x) (hd : 1 ≤ d) : I64 (x.tdiv d) ∧ (0 ≤ x → 0 ≤ x.tdiv d) ∧ (x ≤ 0 → x.tdiv d ≤ 0) := by
  have h : ∀ y : Int, 0 ≤ y → 0 ≤ y.tdiv d ∧ y.tdiv d ≤ y := fun y hy => by
    rw [Int.tdiv_eq_ediv_of_nonneg hy]; exact ⟨Int.ediv_nonneg hy (by omega), Int.ediv_le_self _ hy⟩
  unfold I64 MIN MAX at *
  by_cases h0 : 0 ≤ x
  · have := h x h0; refine ⟨by omega, by omega, fun _ => ?_⟩
    have : x = 0 := by omega
    subst this; simp
  · have := h (-x) (by omega); rw [Int.neg_tdiv] at this; omega

theorem tmod_sign {x d : Int} (hd : 1 ≤ d) : (0 ≤ x → 0 ≤ x.tmod d ∧ x.tmod d < d) ∧ (x ≤ 0 → x.tmod d ≤ 0 ∧ -d < x.tmod d) := by
  have h : ∀ y : Int, 0 ≤ y → 0 ≤ y.tmod d ∧ y.tmod d < d := fun y hy => by
    rw [Int.tmod_eq_emod_of_nonneg hy]; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  refine ⟨h x, fun h0 => ?_⟩
  have := h (-x) (by omega); rw [Int.neg_tmod] at this; omega

theorem clamp_sign (x : Int) : (0 ≤ x → 0 ≤ clamp x) ∧ (x ≤ 0 → clamp x ≤ 0) := by unfold clamp MIN MAX; constructor <;> intro <;> (repeat' split) <;> omega

theorem fracMul_law {t n d : Int} (ht : I64 t) (hn : 0 ≤ n) (hd : 1 ≤ d) :
    fracMul_ t n d = some (if I64 (t.tmod d * n) then clamp ((t * n).tdiv d) else clamp (clamp (t.tdiv d * n) + (clamp (t.tmod d * n)).tdiv d)) := by
  unfold fracMul_
  split
  · rename_i h; subst h
    rw [Mul_law hn, Int.tmod_one, Int.tdiv_one, if_pos (by rw [Int.zero_mul]; decide)]
  · dsimp only
    rw [Mul_law hn]
    have hr := tdiv_I64 (clamp_I64 (t.tmod d * n)) hd
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Mul_law hn]
    simp only [Option.bind_some]
    rw [Add_law (clamp_I64 _) hr.1]
    split
    · rename_i h
      rw [clamp_of h] at hr ⊢
      rcases tdiv_split (t := t) (n := n) hd with e | e
      · rw [e, clamp_two]
        have h1 := tmod_sign (x := t) hd
        have h2 := tdiv_I64 ht hd
        by_cases h0 : 0 ≤ t
        · left; exact ⟨Int.mul_nonneg (h2.2.1 h0) hn, hr.2.1 (Int.mul_nonneg (h1.1 h0).1 hn)⟩
        · right; exact ⟨Int.mul_nonpos_of_nonpos_of_nonneg (h2.2.2 (by omega)) hn, hr.2.2 (Int.mul_nonpos_of_nonpos_of_nonneg (h1.2 (by omega)).1 hn)⟩
      · exact absurd hn e
    · rfl

theorem fromTimespec_law {a b : Int} (r : Bool) (s : St S) (hb : I64 b) : fromTimespec_ a b r s = some (told a b r s) := by
  unfold fromTimespec_ told nanos
  rw [mul_law (by decide)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [add_law (clamp_I64 _) hb]
  simp only [Option.bind_some]
  by_cases h1 : I64 (a * 1000000000)
  · by_cases h2 : I64 (a * 1000000000 + b)
    · rw [clamp_of h1, clamp_of h2, if_pos (show Fits a b from ⟨h1, h2⟩)]; simp [code, h1, h2]
    · rw [clamp_of h1, if_neg (show ¬ Fits a b from fun h => h2 h.2)]; cases r <;> simp [code, h1, h2, overflow_, PYTIME]
  · rw [if_neg (show ¬ Fits a b from fun h => h1 h.1)]; cases r <;> simp [code, h1, overflow_, PYTIME]

theorem fromTimeval_law {a b : Int} (r : Bool) (s : St S) :
    fromTimeval_ a b r s = if I64 (b * 1000) then some (told a (b * 1000) r s) else none := by
  split
  · rename_i h
    rw [← fromTimespec_law r s h]
    unfold fromTimeval_ fromTimespec_
    rw [c64_of h]; rfl
  · rename_i h
    unfold fromTimeval_; rw [mul_law (by decide), c64, if_neg h]; rfl

/-! Quotients -/

theorem le_div' {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by rw [← Rat.not_lt, Rat.div_lt_iff hc, Rat.not_lt]

theorem ratdiv {t k : Int} (hk : 0 < k) : ((t : Rat) / k).floor = t / k := by
  have hk' : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
  have h1 := Int.mul_ediv_add_emod t k
  have h2 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos t hk
  generalize t / k = q at *
  generalize t % k = r at *
  have e : (t : Rat) = k * q + r := by rw [← h1]; push_cast; rfl
  have hr0 : (0 : Rat) ≤ r := by exact_mod_cast h2
  have hr1 : (r : Rat) < k := by exact_mod_cast h3
  apply floor_eq_of
  · rw [le_div' hk', e]; grind
  · rw [Rat.div_lt_iff hk', e]; grind
theorem ratceil {t k : Int} (hk : 0 < k) : ((t : Rat) / k).ceil = -(-t / k) := by
  rw [Rat.ceil_eq_neg_floor_neg, ← ratdiv hk, Rat.intCast_neg, neg_div']
theorem ratpos {t k : Int} (hk : 0 < k) : 0 ≤ (t : Rat) / k ↔ 0 ≤ t := by
  have hk' : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
  rw [le_div' hk', Rat.zero_mul]; norm_cast
theorem ratrest {t k : Int} (hk : 0 < k) : (t : Rat) / k - ((t / k : Int) : Rat) = ((t % k : Int) : Rat) / k := by
  have hk' : (k : Rat) ≠ 0 := by have : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
                                 grind
  have h1 := Int.mul_ediv_add_emod t k
  generalize t / k = q at *
  generalize t % k = r at *
  have e : (t : Rat) = k * q + r := by rw [← h1]; push_cast; rfl
  rw [e]; grind

/-- The quotient of C and the rest, by the quotient that rounds down -/
theorem tdiv_cases {t k : Int} (hk : 1 < k) :
    (0 ≤ t ∧ t.tdiv k = t / k ∧ t.tmod k = t % k) ∨
    (t < 0 ∧ t % k = 0 ∧ t.tdiv k = t / k ∧ t.tmod k = 0) ∨
    (t < 0 ∧ 0 < t % k ∧ t.tdiv k = t / k + 1 ∧ t.tmod k = t % k - k) := by
  by_cases h : 0 ≤ t
  · left; exact ⟨h, Int.tdiv_eq_ediv_of_nonneg h, Int.tmod_eq_emod_of_nonneg h⟩
  · right
    have h1 := Int.mul_ediv_add_emod t k
    have h2 := Int.emod_nonneg t (show k ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos t (show 0 < k by omega)
    have h4 := Int.mul_tdiv_add_tmod t k
    have h5 := (tmod_sign (x := t) (show 1 ≤ k by omega)).2 (by omega)
    have h6 : k * (t / k - t.tdiv k) = t.tmod k - t % k := by rw [Int.mul_sub]; omega
    by_cases h7 : t % k = 0
    · left
      have : t / k - t.tdiv k = 0 := by
        by_cases h8 : t / k - t.tdiv k = 0
        · exact h8
        · exfalso
          rcases Int.lt_or_gt_of_ne h8 with h8 | h8
          · have := Int.mul_le_mul_of_nonneg_left (show t / k - t.tdiv k ≤ -1 by omega) (show 0 ≤ k by omega); omega
          · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t / k - t.tdiv k by omega) (show 0 ≤ k by omega); omega
      rw [this] at h6; omega
    · right
      have : t / k - t.tdiv k = -1 := by
        by_cases h8 : t / k - t.tdiv k = -1
        · exact h8
        · exfalso
          rcases Int.lt_or_gt_of_ne h8 with h8 | h8
          · have := Int.mul_le_mul_of_nonneg_left (show t / k - t.tdiv k ≤ -2 by omega) (show 0 ≤ k by omega); omega
          · have := Int.mul_le_mul_of_nonneg_left (show 0 ≤ t / k - t.tdiv k by omega) (show 0 ≤ k by omega); omega
      rw [this] at h6; omega

theorem ceil_cases (t : Int) {k : Int} (hk : 1 < k) : -(-t / k) = if t % k = 0 then t / k else t / k + 1 := by
  have h1 := Int.mul_ediv_add_emod t k
  have h2 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos t (show 0 < k by omega)
  split
  · rename_i h
    have : -t = k * (-(t / k)) := by rw [Int.mul_neg]; omega
    rw [this, Int.mul_ediv_cancel_left _ (by omega)]; omega
  · have : -t = (k - t % k) + k * (-(t / k) - 1) := by rw [Int.mul_sub, Int.mul_neg]; omega
    rw [this, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega

theorem ediv_bound {t k : Int} (ht : I64 t) (hk : 1 < k) : -(2 ^ 62) ≤ t / k ∧ t / k ≤ 2 ^ 62 := by
  have h1 := Int.mul_ediv_add_emod t k
  have h2 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos t (show 0 < k by omega)
  unfold I64 MIN MAX at ht
  have h4 := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show (0 : Int) ≤ 2 ^ 62 by decide)
  constructor
  · rw [Int.le_ediv_iff_mul_le (by omega), Int.neg_mul]; omega
  · exact Int.ediv_le_of_le_mul (by omega) (by omega)

/-- Each way through the C text gives what the law says -/
macro "ptm_ways" : tactic => `(tactic| ((repeat' split) <;> first | rfl | (congr 1; omega) | (exfalso; omega) | (rw [c64_of (by unfold I64 MIN MAX; omega)] <;> first | rfl | (congr 1; omega))))

theorem divideUp_law {t k : Int} (ht : I64 t) (hk : 1 < k) : divideUp_ t k = some (rq 3 ((t : Rat) / k)) := by
  have hp := ratpos (t := t) (show 0 < k by omega)
  have hb := ediv_bound ht hk
  have h3 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h4 := Int.emod_lt_of_pos t (show 0 < k by omega)
  unfold divideUp_ rq
  simp only [show ¬ (3 : Int) = 2 by decide, show ¬ (3 : Int) = 1 by decide, show ¬ (3 : Int) = 0 by decide, ite_false]
  rw [ratceil (by omega), ratdiv (by omega), ceil_cases t hk]
  simp only [hp]
  rcases tdiv_cases (t := t) hk with ⟨h, e1, e2⟩ | ⟨h, h', e1, e2⟩ | ⟨h, h', e1, e2⟩ <;> rw [e1, e2] <;> (try dsimp only) <;> ptm_ways

theorem cabs_of {x : Int} (h : -(2 ^ 63) < x ∧ x ≤ 2 ^ 63 - 1) : cabs x = some (if x < 0 then -x else x) := by
  unfold cabs; split
  · exact c64_of (by unfold I64 MIN MAX; omega)
  · rfl

theorem half_lt {r k : Int} (hk : 0 < k) : ((r : Rat) / k < 1 / 2 ↔ 2 * r < k) ∧ (1 / 2 < (r : Rat) / k ↔ k < 2 * r) := by
  have hk' : (0 : Rat) < (k : Rat) := by exact_mod_cast hk
  have e1 : (2 * r < k) ↔ ((2 : Rat) * r < k) := by norm_cast
  have e2 : (k < 2 * r) ↔ ((k : Rat) < 2 * r) := by norm_cast
  rw [Rat.div_lt_iff hk', Rat.lt_div_iff hk', e1, e2]
  constructor <;> constructor <;> intro h <;> grind

theorem divide_law {t k : Int} (m : Int) (ht : I64 t) (hk : 1 < k) (h2k : k % 2 = 0) (hkI : I64 k) : divide_ t k m = some (rq m ((t : Rat) / k)) := by
  have hp := ratpos (t := t) (show 0 < k by omega)
  have hb := ediv_bound ht hk
  have hup := divideUp_law ht hk
  unfold rq at hup ⊢
  simp only [show ¬ (3 : Int) = 2 by decide, show ¬ (3 : Int) = 1 by decide, show ¬ (3 : Int) = 0 by decide, ite_false] at hup
  unfold divide_
  rw [hup, ratceil (by omega), ratdiv (by omega), ratrest (by omega), ceil_cases t hk]
  simp only [hp, (half_lt (r := t % k) (k := k) (by omega)).1, (half_lt (r := t % k) (k := k) (by omega)).2]
  have h3 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h4 := Int.emod_lt_of_pos t (show 0 < k by omega)
  have hk2 : k.tdiv 2 = k / 2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hkb : t % k ≤ 2 ^ 63 - 1 ∨ t < 0 := by
    by_cases h : 0 ≤ t
    · left; have h5 := Int.mul_ediv_add_emod t k; have h6 := Int.mul_nonneg (show 0 ≤ k by omega) (Int.ediv_nonneg h (show 0 ≤ k by omega)); unfold I64 MAX at ht; omega
    · right; omega
  rcases tdiv_cases (t := t) hk with ⟨h, e1, e2⟩ | ⟨h, h', e1, e2⟩ | ⟨h, h', e1, e2⟩ <;> rw [e1, e2]
  · by_cases hm : m = 2
    · subst hm
      have hn := Int.ediv_nonneg h (show 0 ≤ k by omega)
      have a1 : cabs (t % k) = some (t % k) := by rw [cabs_of (by omega), if_neg (by omega)]
      have a2 : cabs (t / k) = some (t / k) := by rw [cabs_of (by omega), if_neg (by omega)]
      rw [a1, a2]
      simp only [ite_true, Option.bind_eq_bind, Option.bind_some, Int.tmod_eq_emod_of_nonneg hn, hk2]
      ptm_ways
    · simp only [hm, ite_false]; ptm_ways
  · by_cases hm : m = 2
    · subst hm
      rw [cabs_of (by omega), cabs_of (by omega)]
      simp only [ite_true, Option.bind_eq_bind, Option.bind_some, hk2]
      rw [if_neg (by omega)]; show some _ = some _; ptm_ways
    · simp only [hm, ite_false]; ptm_ways
  · have hrb : t % k - k > -(2 ^ 63) := by unfold I64 MIN MAX at hkI; omega
    by_cases hm : m = 2
    · subst hm
      have hq : t / k + 1 ≤ 0 := by have := Int.ediv_neg_of_neg_of_pos (show t < 0 by omega) (show 0 < k by omega); omega
      have a1 : cabs (t % k - k) = some (k - t % k) := by rw [cabs_of (by omega), if_pos (by omega)]; first | rfl | (congr 1; omega)
      have a2 : cabs (t / k + 1) = some (-(t / k + 1)) := by rw [cabs_of (by omega)]; split <;> first | rfl | (congr 1; omega)
      have he : (-(t / k + 1)).tmod 2 = (t / k + 1) % 2 := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
      rw [a1, a2]
      simp only [ite_true, Option.bind_eq_bind, Option.bind_some, hk2, he]
      ptm_ways
    · simp only [hm, ite_false]; ptm_ways

theorem divmod_law {t k : Int} (ht : I64 t) (hk : 1 < k) (hk' : I64 k) : divmod_ t k = some (0, t / k, t % k) := by
  have hb := ediv_bound ht hk
  have h3 := Int.emod_nonneg t (show k ≠ 0 by omega)
  have h4 := Int.emod_lt_of_pos t (show 0 < k by omega)
  unfold divmod_
  rcases tdiv_cases (t := t) hk with ⟨h, e1, e2⟩ | ⟨h, h', e1, e2⟩ | ⟨h, h', e1, e2⟩ <;> rw [e1, e2]
  · simp only [show ¬ t % k < 0 by omega, ite_false]
  · simp [h']
  · simp only [show t % k - k < 0 by omega, ite_true]
    rw [if_neg (by unfold MIN; omega), show t % k - k + k = t % k by omega, show t / k + 1 - 1 = t / k by omega,
      c64_of (by unfold I64 MAX MIN at *; omega), c64_of (by unfold I64 MAX MIN at *; omega)]; rfl

theorem c1000 : ((1000 : Int) : Rat) = 1000 := rfl

theorem rq_bound {t k : Int} (m : Int) (ht : I64 t) (hk : 1 < k) : -(2 ^ 62) - 1 ≤ rq m ((t : Rat) / k) ∧ rq m ((t : Rat) / k) ≤ 2 ^ 62 + 1 := by
  have hb := ediv_bound ht hk
  unfold rq
  rw [ratceil (by omega), ratdiv (by omega), ceil_cases t hk]
  constructor <;> (repeat' split) <;> omega

theorem asUs_law {t : Int} (m : Int) (ht : I64 t) : divide_ t 1000 m = some (us t m) := divide_law m ht (by decide) (by decide) (by decide)
theorem timeval_law {t : Int} (m : Int) (ht : I64 t) : timeval_ t m = some (0, us t m / 1000000, us t m % 1000000) := by
  have hb : I64 (us t m) := by have := rq_bound (k := 1000) m ht (by decide); rw [c1000] at this; unfold I64 MIN MAX us; exact ⟨by have := this.1; omega, by have := this.2; omega⟩
  unfold timeval_
  rw [asUs_law m ht]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [divmod_law hb (by decide) (by decide)]
  simp only [Option.bind_some]
  have h1 := Int.emod_nonneg (us t m) (show (1000000 : Int) ≠ 0 by decide)
  have h2 := Int.emod_lt_of_pos (us t m) (show (0 : Int) < 1000000 by decide)
  rw [show toInt32 (us t m % 1000000) = us t m % 1000000 by unfold toInt32; omega]; rfl
theorem timevalStruct_law {t : Int} (m : Int) (r : Bool) (s : St S) (ht : I64 t) : timevalStruct_ t m r s = some ((0, us t m / 1000000, us t m % 1000000), s) := by
  unfold timevalStruct_; rw [timeval_law m ht]; simp [narrow_]
theorem timespec_law {t : Int} (r : Bool) (s : St S) (ht : I64 t) : timespec_ t r s = some ((0, t / 1000000000, t % 1000000000), s) := by
  unfold timespec_; rw [divmod_law ht (by decide) (by decide)]; simp [narrow_]

end PyLean.CoreLibs.Ptm
