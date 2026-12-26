import PyLean.Binary64.StrtodDown

/-!
The initial approximation starts the correction loop in a good state (`St`), or leaves through
`ovfl` or `undfl` correctly.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt

theorem ten_zero : (10 : Rat) ^ (0 : Int) = 1 := by decide +kernel

/-- A small relative error is a small number of ulps. -/
theorem near_apx {x : F64} {q T : Rat} (h : Apx 40 x q) (h1 : q ≤ T) (h2 : T ≤ q + q / 1000000000000000) :
    Near 2048 x T := by
  have h3 := h.two (by omega)
  have hm : (x.mant : Rat) ≤ 9007199254740992 := by
    have := mant_lt x
    have : x.mant ≤ 9007199254740992 := by omega
    exact_mod_cast this
  have h4 := Rat.mul_le_mul_of_nonneg_right hm (Rat.le_of_lt (pw_pos x.lsbExp))
  rw [← DS.toRat_pos_eq h.fin h.sgn] at h4
  have h5 := h.err
  have e1 : ((40 : Nat) : Rat) * pw (-52) * q ≤ q / 100000000000000 := by
    have : ((40 : Nat) : Rat) * pw (-52) ≤ 1 / 100000000000000 := by decide +kernel
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt h.pos)
    grind
  have a1 := DS.abs_sub_ge (a := x.toRat) (b := q)
  have a2 := DS.abs_sub_ge' (a := x.toRat) (b := q)
  have hq := h.pos
  unfold Near
  rw [abs_eq_ite]
  split <;> grind

/-- dtoa.c:1669-1674 for the four exact table entries. -/
theorem down4_ok {p : Rat} {rv : F64} (E : Nat) (h : Apx 2 rv p) (hp1 : (10 : Rat) ^ (-15 : Int) ≤ p)
    (hp2 : p ≤ (10 : Rat) ^ (16 : Int)) : ∀ m, m ≤ 4 →
    Apx (2 + 2 * m) ((List.range m).foldl
      (fun rv j => if (E / 2 ^ j) &&& 1 != 0 then F64.mul rv (tinytens j) else rv) rv)
      (p * (10 : Rat) ^ (-((16 * (E % 2 ^ m) : Nat) : Int))) := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [show 2 ^ 0 = 1 from rfl, Nat.mod_one, show (10 : Rat) ^ (-((16 * 0 : Nat) : Int)) = 1 by decide +kernel, Rat.mul_one]
    exact h
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, land1] at ih ⊢
    generalize (List.range m).foldl
      (fun rv j => if (E / 2 ^ j) % 2 != 0 then F64.mul rv (tinytens j) else rv) rv = rv' at *
    have hmod : E % 2 ^ (m + 1) = E % 2 ^ m + 2 ^ m * (E / 2 ^ m % 2) := by rw [Nat.pow_succ, Nat.mod_mul]
    rw [hmod]
    by_cases ho : E / 2 ^ m % 2 = 0
    · simp only [ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      exact ih.mono (show 2 + 2 * m ≤ 2 + 2 * (m + 1) by omega)
    · have ho1 : E / 2 ^ m % 2 = 1 := by omega
      simp only [ho1, show ((1 : Nat) != 0) = true from rfl, ↓reduceIte, Nat.mul_one]
      have e1 : p * (10 : Rat) ^ (-((16 * (E % 2 ^ m + 2 ^ m) : Nat) : Int)) =
          p * (10 : Rat) ^ (-((16 * (E % 2 ^ m) : Nat) : Int)) * (10 : Rat) ^ (-((16 * 2 ^ m : Nat) : Int)) := by
        rw [Rat.mul_assoc, ← ten_add]; congr 2; omega
      rw [e1]
      have hlow : E % 2 ^ m + 2 ^ m ≤ 15 := by
        have h1 := Nat.mod_lt E (Nat.two_pow_pos m)
        have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (show m ≤ 3 by omega)
        omega
      have hp0 : 0 < p := h.pos
      refine (ih.mul (tinytens_apx (j := m) (by omega)) (by omega) (by omega) ?_ ?_).mono
        (show 2 + 2 * m + 1 + 1 ≤ 2 + 2 * (m + 1) by omega) <;> rw [← e1]
      · have a1 := Dk.ten_le (show (-240 : Int) ≤ -((16 * (E % 2 ^ m + 2 ^ m) : Nat) : Int) by omega)
        have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
        have a4 := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt (ten_pos (-240)))
        rw [← ten_add] at a4
        have a5 : pw (-1021) ≤ (10 : Rat) ^ (-15 + -240 : Int) := by decide +kernel
        exact Rat.le_trans a5 (Rat.le_trans a4 a3)
      · have a1 := Dk.ten_le (show -((16 * (E % 2 ^ m + 2 ^ m) : Nat) : Int) ≤ 0 by omega)
        rw [ten_zero] at a1
        have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
        have a5 : (10 : Rat) ^ (16 : Int) ≤ pw 1000 := by decide +kernel
        grind

theorem raw_split (rv0 : F64) (n : Nat) : rawDown rv0 n =
    (if ((n / 16) / 16) &&& 1 != 0 then F64.mul ((List.range 4).foldl
        (fun rv j => if ((n / 16) / 2 ^ j) &&& 1 != 0 then F64.mul rv (tinytens j) else rv)
        (if (n &&& 15) != 0 then F64.div rv0 (tens (n &&& 15)) else rv0)) (tinytens 4)
      else (List.range 4).foldl
        (fun rv j => if ((n / 16) / 2 ^ j) &&& 1 != 0 then F64.mul rv (tinytens j) else rv)
        (if (n &&& 15) != 0 then F64.div rv0 (tens (n &&& 15)) else rv0)) := by
  unfold rawDown
  rw [show List.range 5 = List.range 4 ++ [4] from rfl, List.foldl_append]
  rfl

theorem first_div {rv0 : F64} {p : Rat} (n : Nat) (h0 : Apx 1 rv0 p) (hp1 : 1 ≤ p) (hp2 : p < (10 : Rat) ^ (16 : Int)) :
    Apx 2 (if (n &&& 15 != 0) = true then F64.div rv0 (tens (n &&& 15)) else rv0)
      (p * (10 : Rat) ^ (-((n % 16 : Nat) : Int))) ∧
    (10 : Rat) ^ (-15 : Int) ≤ p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) ∧
    p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) ≤ (10 : Rat) ^ (16 : Int) := by
  have hp0 : 0 < p := h0.pos
  have b1 : (10 : Rat) ^ (-15 : Int) ≤ p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) := by
    have a1 := Dk.ten_le (show (-15 : Int) ≤ -((n % 16 : Nat) : Int) by omega)
    have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt (ten_pos (-((n % 16 : Nat) : Int))))
    grind
  have b2 : p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) ≤ (10 : Rat) ^ (16 : Int) := by
    have a1 := Dk.ten_le (show -((n % 16 : Nat) : Int) ≤ 0 by omega)
    rw [ten_zero] at a1
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
    grind
  refine ⟨?_, b1, b2⟩
  rw [land15]
  split
  · obtain ⟨t1, t2, t3⟩ := tens_apx (n % 16) (Nat.mod_lt _ (by decide))
    have hinv : (10 : Rat) ^ (-((n % 16 : Nat) : Int)) = ((10 : Rat) ^ ((n % 16 : Nat) : Int))⁻¹ := Rat.zpow_neg _ _
    rw [hinv] at b1 b2 ⊢
    exact h0.div_exact ⟨t1, t3⟩ (ten_pos _) (by omega) (Rat.le_trans (by decide +kernel) b1)
      (Rat.le_trans b2 (by decide +kernel))
  · rename_i hc
    have : n % 16 = 0 := by simpa using hc
    rw [this, show (10 : Rat) ^ (-((0 : Nat) : Int)) = 1 by decide +kernel, Rat.mul_one]
    exact h0.mono (by omega)

set_option maxRecDepth 100000 in
/-- Digits just below `2 ** -1022` never come out at or above it. -/
theorem min_dec : ∀ k, k < 16 → ∀ t, t < 24 →
    (rawDown (F64.ofInt ((10 ^ (308 + k) / 2 ^ 1022 - t : Nat) : Int)) (308 + k)).bexp < 107 := by decide +kernel

/-- The number of digits below `2 ** -1022` that could round to it is small. -/
theorem min_window {Y n : Nat} (hY : Y < 10 ^ 16) (hn : n < 512)
    (h1 : (Y : Rat) * (10 : Rat) ^ (-(n : Int)) < pw (-1022))
    (h2 : pw (-1022) ≤ (Y : Rat) * (10 : Rat) ^ (-(n : Int)) + (Y : Rat) * (10 : Rat) ^ (-(n : Int)) / 100000000000000) :
    (rawDown (F64.ofInt (Y : Int)) n).bexp < 107 := by
  have hpn : (0 : Rat) < ((10 ^ n : Nat) : Rat) := natCast_pos' (Nat.pow_pos (by decide))
  have hc : (10 : Rat) ^ (-(n : Int)) * ((10 ^ n : Nat) : Rat) = 1 := by
    rw [← ten_nat, ← ten_add, show -(n : Int) + n = 0 by omega, ten_zero]
  have hc2 : pw (-1022) * ((2 ^ 1022 : Nat) : Rat) = 1 := by decide +kernel
  have hpp : (0 : Rat) < ((2 ^ 1022 : Nat) : Rat) := natCast_pos' (Nat.two_pow_pos _)
  -- as naturals
  have a1 : Y * 2 ^ 1022 < 10 ^ n := by
    have b := Rat.mul_lt_mul_of_pos_right (Rat.mul_lt_mul_of_pos_right h1 hpn) hpp
    have e1 : (Y : Rat) * (10 : Rat) ^ (-(n : Int)) * ((10 ^ n : Nat) : Rat) * ((2 ^ 1022 : Nat) : Rat) =
        (Y : Rat) * ((2 ^ 1022 : Nat) : Rat) := by rw [Rat.mul_assoc _ _ ((10 ^ n : Nat) : Rat), hc, Rat.mul_one]
    have e2 : pw (-1022) * ((10 ^ n : Nat) : Rat) * ((2 ^ 1022 : Nat) : Rat) = ((10 ^ n : Nat) : Rat) := by
      calc _ = pw (-1022) * ((2 ^ 1022 : Nat) : Rat) * ((10 ^ n : Nat) : Rat) := by grind
        _ = _ := by rw [hc2, Rat.one_mul]
    rw [e1, e2, ← Rat.natCast_mul] at b
    exact Rat.natCast_lt_natCast.1 b
  have a2 : 100000000000000 * 10 ^ n ≤ 100000000000001 * (Y * 2 ^ 1022) := by
    have h2 : 100000000000000 * pw (-1022) ≤ 100000000000001 * ((Y : Rat) * (10 : Rat) ^ (-(n : Int))) := by grind
    have b := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hpn)) (Rat.le_of_lt hpp)
    have e1 : 100000000000001 * ((Y : Rat) * (10 : Rat) ^ (-(n : Int))) * ((10 ^ n : Nat) : Rat) * ((2 ^ 1022 : Nat) : Rat) =
        100000000000001 * ((Y : Rat) * ((2 ^ 1022 : Nat) : Rat)) := by
      calc _ = 100000000000001 * ((Y : Rat) * ((10 : Rat) ^ (-(n : Int)) * ((10 ^ n : Nat) : Rat)) * ((2 ^ 1022 : Nat) : Rat)) := by grind
        _ = _ := by rw [hc, Rat.mul_one]
    have e2 : 100000000000000 * pw (-1022) * ((10 ^ n : Nat) : Rat) * ((2 ^ 1022 : Nat) : Rat) =
        100000000000000 * ((10 ^ n : Nat) : Rat) := by
      calc _ = 100000000000000 * (pw (-1022) * ((2 ^ 1022 : Nat) : Rat) * ((10 ^ n : Nat) : Rat)) := by grind
        _ = _ := by rw [hc2, Rat.one_mul]
    rw [e1, e2] at b
    have : ((100000000000000 * 10 ^ n : Nat) : Rat) ≤ ((100000000000001 * (Y * 2 ^ 1022) : Nat) : Rat) := by
      rw [Rat.natCast_mul, Rat.natCast_mul, Rat.natCast_mul Y]; exact b
    exact Rat.natCast_le_natCast.1 this
  have hY1 : 1 ≤ Y := by
    apply Nat.pos_of_ne_zero; intro h; subst h
    have := Nat.pow_pos (n := n) (show 0 < 10 by decide); omega
  have hn1 : 308 ≤ n := by
    apply Nat.not_lt.1; intro h
    have h3 : 10 ^ n ≤ 10 ^ 307 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 10 ^ 307 < 2 ^ 1022 := by decide +kernel
    have := Nat.mul_le_mul_right (2 ^ 1022) hY1
    omega
  have hn2 : n < 324 := by
    apply Nat.not_le.1; intro h
    have h3 : 10 ^ 324 ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) h
    have h4 : 100000000000001 * (10 ^ 16 * 2 ^ 1022) < 100000000000000 * 10 ^ 324 := by decide +kernel
    have := Nat.mul_le_mul_right (2 ^ 1022) (Nat.le_of_lt hY)
    omega
  have hc1 : Y ≤ 10 ^ n / 2 ^ 1022 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (Nat.le_of_lt a1)
  have hc3 : 10 ^ n / 2 ^ 1022 < Y + 24 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.add_mul]
    have hY2 : Y < 2300000000000000 := by
      apply Nat.not_le.1; intro h
      have h3 : 10 ^ n ≤ 10 ^ 323 := Nat.pow_le_pow_right (by decide) (by omega)
      have h4 : 10 ^ 323 < 2300000000000000 * 2 ^ 1022 := by decide +kernel
      have := Nat.mul_le_mul_right (2 ^ 1022) h
      omega
    have := Nat.mul_le_mul_right (2 ^ 1022) (Nat.le_of_lt hY2)
    generalize Y * 2 ^ 1022 = A at *
    generalize 2 ^ 1022 = B at *
    omega
  have := min_dec (n - 308) (by omega) (10 ^ n / 2 ^ 1022 - Y) (by omega)
  rw [show 308 + (n - 308) = n by omega, show 10 ^ n / 2 ^ 1022 - (10 ^ n / 2 ^ 1022 - Y) = Y by omega] at this
  exact this

theorem ofInt_apx {Y : Nat} (h0 : 0 < Y) (h : Y < 10 ^ 16) : Apx 1 (F64.ofInt (Y : Int)) (Y : Rat) := by
  have hY1 : (1 : Rat) ≤ (Y : Rat) := by exact_mod_cast h0
  have hY2 : (Y : Rat) ≤ ((10 ^ 16 : Nat) : Rat) := by exact_mod_cast (Nat.le_of_lt h)
  have := (round_apx (r := (Y : Rat)) (q := (Y : Rat)) (n := 0) (by omega) (by grind)
    (Rat.le_trans (by decide +kernel) hY1) (Rat.le_trans hY2 (by decide +kernel)) (by
      rw [Rat.sub_self, abs_of_nonneg Rat.le_refl]
      have := pw_pos (-52)
      have h2 := Rat.mul_nonneg (Rat.le_of_lt this) (show (0 : Rat) ≤ Y by grind)
      have : ((0 : Nat) : Rat) = 0 := rfl
      rw [this]; grind)).2
  unfold F64.ofInt; rw [Rat.intCast_natCast]; exact this

/-- `T` is the value of the digits kept, `Y` the first 16. -/
def InitOK (T : Rat) (n : Int) : Except StrtodExit (F64 × Nat) → Prop
  | .error .ovfl => overflowLimit < T
  | .error .undfl => T < pw (-1100)
  | .error (.ret _) => False
  | .ok (rv, S) => ∃ x, Sc S rv x ∧ St S 2048 x T ∧ TB S T ∧ T < pw 1026 ∧ -512 ≤ n ∧ n ≤ 400 ∧ (S = 106 → T < pw (-700))

/-- A state without scaling. -/
theorem init0 {rv : F64} {q T : Rat} {n : Int} (h : Apx 40 rv q) (h1 : q ≤ T) (h2 : T ≤ q + q / 1000000000000000)
    (hq1 : pw (-860) ≤ q) (hq2 : q < pw 1025) (hn1 : -512 ≤ n) (hn2 : n ≤ 400) : InitOK T n (.ok (rv, 0)) := by
  have hq0 := h.pos
  have h3 := h.two (by omega)
  have hrv : pw (-861) ≤ rv.toRat := by
    have : pw (-860) = 2 * pw (-861) := by rw [← pw_succ]; exact congrArg pw (by decide)
    have := pw_pos (-861); grind
  have hz : rv.isZero = false := not_zero_of_pos (DS.lt_le (pw_pos _) hrv)
  refine ⟨rv, ⟨h.fin, h.sgn, h.fin, h.sgn, ?_, Or.inl ⟨rfl, Rat.le_trans (pw_le (by omega)) hrv⟩⟩,
    ⟨⟨fun hc => ?_, fun hc => by omega⟩, Or.inl (near_apx h h1 h2)⟩, ⟨fun _ => Rat.le_trans hq1 h1, fun hc => by omega,
      by grind⟩, ?_, hn1, hn2, fun hc => by omega⟩
  · rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one]
  · rw [hc] at hz; exact absurd hz (by decide)
  · have : pw 1026 = 2 * pw 1025 := by rw [← pw_succ]; exact congrArg pw (by decide)
    grind

theorem down_init {Y n : Nat} {T : Rat} (hY0 : 0 < Y) (hY : Y < 10 ^ 16)
    (h1 : (Y : Rat) * (10 : Rat) ^ (-(n : Int)) ≤ T)
    (h2 : T ≤ (Y : Rat) * (10 : Rat) ^ (-(n : Int)) + (Y : Rat) * (10 : Rat) ^ (-(n : Int)) / 1000000000000000) :
    InitOK T (-(n : Int)) (scaleDown (F64.ofInt (Y : Int)) n) := by
  have h0 := ofInt_apx hY0 hY
  have hp1 : (1 : Rat) ≤ (Y : Rat) := by exact_mod_cast hY0
  have hp2 : (Y : Rat) < (10 : Rat) ^ (16 : Int) := by
    have : (Y : Rat) < ((10 ^ 16 : Nat) : Rat) := by exact_mod_cast hY
    exact DS.lt_le this (by decide +kernel)
  obtain ⟨hd, hd1, hd2⟩ := first_div n h0 hp1 hp2
  have hmw := min_window (Y := Y) (n := n) hY
  generalize F64.ofInt (Y : Int) = rv0 at *
  generalize (Y : Rat) = p at *
  have hp0 : 0 < p := h0.pos
  rw [scaleDown_eq]
  have hqs : p * (10 : Rat) ^ (-(n : Int)) =
      p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) * (10 : Rat) ^ (-((16 * (n / 16) : Nat) : Int)) := by
    rw [Rat.mul_assoc, ← ten_add]; congr 2; omega
  have hqpos : 0 < p * (10 : Rat) ^ (-(n : Int)) := Rat.mul_pos hp0 (ten_pos _)
  by_cases c0 : n / 16 = 0
  · -- one division was enough
    simp only [c0, beq_self_eq_true, ↓reduceIte]
    have : p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) = p * (10 : Rat) ^ (-(n : Int)) := by
      congr 2; omega
    rw [this] at hd hd1 hd2
    exact init0 (hd.mono (by omega)) h1 h2 (Rat.le_trans (by decide +kernel) hd1)
      (DS.lt_le' hd2 (by decide +kernel)) (by omega) (by omega)
  have c0' : (n / 16 == 0) = false := by simpa using c0
  simp only [c0', Bool.false_eq_true, ↓reduceIte]
  by_cases c1 : 32 ≤ n / 16
  · simp only [c1, ↓reduceIte]
    show T < pw (-1100)
    have a1 := Dk.ten_le (show -(n : Int) ≤ -512 by omega)
    have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
    have a4 := Rat.mul_lt_mul_of_pos_right hp2 (ten_pos (-512))
    have a5 : 2 * ((10 : Rat) ^ (16 : Int) * (10 : Rat) ^ (-512 : Int)) < pw (-1100) := by decide +kernel
    grind
  simp only [c1, ↓reduceIte]
  have h4 := down4_ok (n / 16) hd hd1 hd2 4 (by omega)
  have hraw := raw_split rv0 n
  generalize (List.range 4).foldl
    (fun rv j => if ((n / 16) / 2 ^ j) &&& 1 != 0 then F64.mul rv (tinytens j) else rv)
    (if (n &&& 15) != 0 then F64.div rv0 (tens (n &&& 15)) else rv0) = rv4 at *
  have c16 : (n / 16) &&& 16 = 16 * ((n / 16) / 16 % 2) := by
    have := land_high_mask (x := n / 16) (n := 5) (k := 4) (by omega) (by omega)
    rw [show 2 ^ 5 - 2 ^ 4 = 16 from rfl] at this
    rw [this]; omega
  rw [land1] at hraw
  rw [c16]
  by_cases c2 : (n / 16) / 16 % 2 = 0
  · -- no scaling
    have hlt : n / 16 < 16 := by omega
    rw [c2] at hraw ⊢
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero] at hraw ⊢
    have hcl : clearLow 0 (rawDown rv0 n) = rv4 := by
      rw [hraw]; unfold clearLow; simp
    rw [hcl]
    have hmm : n / 16 % 2 ^ 4 = n / 16 := Nat.mod_eq_of_lt hlt
    rw [hmm, ← hqs] at h4
    have hq1 : (10 : Rat) ^ (-255 : Int) ≤ p * (10 : Rat) ^ (-(n : Int)) := by
      have a1 := Dk.ten_le (show (-255 : Int) ≤ -(n : Int) by omega)
      have := Rat.mul_le_mul_of_nonneg_right hp1 (Rat.le_of_lt (ten_pos (-(n : Int))))
      grind
    have hq2 : p * (10 : Rat) ^ (-(n : Int)) ≤ (10 : Rat) ^ (16 : Int) := by
      have a1 := Dk.ten_le (show -(n : Int) ≤ 0 by omega)
      rw [ten_zero] at a1
      have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
      grind
    have hin := init0 (n := -(n : Int)) (h4.mono (by omega)) h1 h2 (Rat.le_trans (by decide +kernel) hq1)
      (DS.lt_le' hq2 (by decide +kernel)) (by omega) (by omega)
    have hz : rv4.isZero = false := by
      obtain ⟨x, k1, -⟩ := hin
      apply not_zero_of_pos
      have := h4.two (by omega); grind
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact hin
  · -- scaling
    have c3 : (n / 16) / 16 % 2 = 1 := by omega
    rw [c3] at hraw ⊢
    simp only [show ((1 : Nat) != 0) = true from rfl, show ((16 * 1 : Nat) != 0) = true from rfl, ↓reduceIte,
      show 2 * P = 106 from rfl] at hraw ⊢
    have hq2S : p * (10 : Rat) ^ (-((n % 16 : Nat) : Int)) * (10 : Rat) ^ (-((16 * (n / 16 % 2 ^ 4) : Nat) : Int)) *
        ((10 : Rat) ^ (-256 : Int) * pw 106) = p * (10 : Rat) ^ (-(n : Int)) * pw 106 := by
      rw [← Rat.mul_assoc, Rat.mul_assoc _ _ ((10 : Rat) ^ (-256 : Int)), ← ten_add, Rat.mul_assoc p, ← ten_add]
      congr 3; omega
    have hqu : p * (10 : Rat) ^ (-(n : Int)) < pw (-790) := by
      have a1 := Dk.ten_le (show -(n : Int) ≤ -256 by omega)
      have a3 := Rat.mul_le_mul_of_nonneg_left a1 (Rat.le_of_lt hp0)
      have a4 := Rat.mul_lt_mul_of_pos_right hp2 (ten_pos (-256))
      have a5 : (10 : Rat) ^ (16 : Int) * (10 : Rat) ^ (-256 : Int) < pw (-790) := by decide +kernel
      grind
    have hTu : T < pw (-789) := by
      have : pw (-789) = 2 * pw (-790) := by rw [← pw_succ]; exact congrArg pw (by decide)
      grind
    generalize hq : p * (10 : Rat) ^ (-(n : Int)) = q at *
    -- the last product
    have key : ∃ r : Rat, 0 ≤ r ∧ (rawDown rv0 n).isFinite = true ∧ (rawDown rv0 n).sign = false ∧
        (rawDown rv0 n).toRat = r ∧ r < pw (-500) ∧
        (Apx 40 (rawDown rv0 n) (q * pw 106) ∨ (r ≤ pw (-999) ∧ q * pw 106 < pw (-1000))) := by
      rw [hraw]
      by_cases hbig : pw (-1000) ≤ q * pw 106
      · have hup : q * pw 106 < pw (-684) := by
          have := Rat.mul_lt_mul_of_pos_right hqu (pw_pos 106); rwa [← pw_add] at this
        have hm := (h4.mul tinytens4_apx (by omega) (by omega)
          (by rw [hq2S]; exact Rat.le_trans (pw_le (by omega)) hbig)
          (by rw [hq2S]; exact Rat.le_trans (Rat.le_of_lt hup) (pw_le (by omega)))).mono (m := 40) (by omega)
        rw [hq2S] at hm
        have := hm.two (by omega)
        have h5 : 2 * pw (-684) ≤ pw (-500) := by rw [← pw_succ]; exact pw_le (by omega)
        exact ⟨_, toRat_nonneg hm.fin hm.sgn, hm.fin, hm.sgn, rfl, by grind, Or.inl hm⟩
      · have hbig := Rat.not_le.1 hbig
        have t1 := h4.two (by omega)
        have t2 := tinytens4_apx.two (by omega)
        have n1 := toRat_nonneg h4.fin h4.sgn
        have n2 := toRat_nonneg tinytens4_apx.fin tinytens4_apx.sgn
        have hprod : rv4.toRat * (tinytens 4).toRat < pw (-999) := by
          have b1 := Rat.mul_le_mul_of_nonneg_right t1.2 n2
          have b2 := Rat.mul_le_mul_of_nonneg_left t2.2 (Rat.le_of_lt h4.pos)
          rw [show ∀ a b c : Rat, a * (b * c) = b * (a * c) by intros; grind, hq2S] at b2
          have : pw (-999) = 2 * pw (-1000) := by rw [← pw_succ]; exact congrArg pw (by decide)
          grind
        have hnn := Rat.mul_nonneg n1 n2
        rw [mul_of_finite h4.fin tinytens4_apx.fin, h4.sgn, tinytens4_apx.sgn]
        rw [show (false != false) = false from rfl, ofRat_zero_false]
        have hf : (ofRat (rv4.toRat * (tinytens 4).toRat)).isFinite = true := by
          rw [ofRat_isFinite, abs_of_nonneg hnn]
          exact lt_trans' hprod (lt_trans' (pw_lt (by omega)) pw1023_lt_limit)
        have hle := ofRat_mono_rep' hf (rep_pw (e := -999) (by omega)) (Rat.le_of_lt hprod)
        exact ⟨_, toRat_nonneg hf (sign_ofRat hnn), hf, sign_ofRat hnn, rfl,
          DS.lt_le' hle (pw_lt (by omega)), Or.inr ⟨hle, hbig⟩⟩
    obtain ⟨r, hr0, rf, rs, hrv, hru, happ⟩ := key
    obtain ⟨x, hsc, hxz, hcase⟩ := clearLow_ok rf rs (by rw [hrv]; exact hru)
    have hcz : (clearLow 106 (rawDown rv0 n)).isZero = false := by
      apply not_zero_of_pos
      rw [hsc.val]
      exact Rat.mul_pos (toRat_pos hsc.xf hsc.xs hxz) (pw_pos _)
    simp only [hcz, Bool.false_eq_true, ↓reduceIte]
    have hls : pw (-1074) ≤ pw x.lsbExp := pw_le (lsbExp_ge x)
    have hxm : x.toRat ≤ 9007199254740992 * pw x.lsbExp := by
      have : (x.mant : Rat) ≤ 9007199254740992 := by
        have := mant_lt x
        have : x.mant ≤ 9007199254740992 := by omega
        exact_mod_cast this
      have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (pw_pos x.lsbExp))
      rwa [← DS.toRat_pos_eq hsc.xf hsc.xs] at this
    -- the distance of `rv` before the clearing
    have hdist : Rat.abs (r * pw (-106) - T) ≤ 500 * pw x.lsbExp ∧
        (107 ≤ (rawDown rv0 n).bexp → pw (-1022) ≤ q + q / 100000000000000) := by
      have hdiff : Rat.abs (x.toRat - r * pw (-106)) ≤ pw (-1074) := by
        rcases hcase with ⟨-, h⟩ | ⟨-, -, h⟩
        · rw [h, hrv, Rat.sub_self, abs_of_nonneg Rat.le_refl]; exact Rat.le_of_lt (pw_pos _)
        · rwa [hrv] at h
      have a1 := DS.abs_sub_ge' (a := x.toRat) (b := r * pw (-106))
      rcases happ with happ | ⟨h5, h6⟩
      · have hs := happ.scale (y := rawDown rv0 n) (j := 0) rf rs (by rw [pw_zero, Rat.mul_one])
        have he := happ.err
        rw [hrv] at he
        have he := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt (pw_pos (-106)))
        rw [← abs_mul_pos _ (pw_pos _), sub_mul', pw_cancel, Rat.mul_assoc, pw_cancel] at he
        have e1 : ((40 : Nat) : Rat) * pw (-52) * q ≤ q / 100000000000000 := by
          have : ((40 : Nat) : Rat) * pw (-52) ≤ 1 / 100000000000000 := by decide +kernel
          have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt hqpos)
          grind
        have b1 := DS.abs_sub_ge (a := r * pw (-106)) (b := q)
        have b2 := DS.abs_sub_ge' (a := r * pw (-106)) (b := q)
        constructor
        · rw [abs_eq_ite]; split <;> grind
        · intro h107
          have hv := val_ge_of_bexp rf rs (by omega)
          have hv : pw (-916) ≤ (rawDown rv0 n).toRat := Rat.le_trans (pw_le (by omega)) hv
          rw [hrv] at hv
          have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt (pw_pos (-106)))
          rw [← pw_add] at this
          have : pw (-1022) ≤ r * pw (-106) := this
          grind
      · have h7 := Rat.mul_le_mul_of_nonneg_right h5 (Rat.le_of_lt (pw_pos (-106)))
        rw [← pw_add] at h7
        have h8 := Rat.mul_lt_mul_of_pos_right h6 (pw_pos (-106))
        rw [pw_cancel, ← pw_add] at h8
        have h9 : pw (-999 + -106) ≤ pw (-1074) := pw_le (by omega)
        have h10 : pw (-1000 + -106) ≤ pw (-1074) := pw_le (by omega)
        have h11 := Rat.mul_nonneg hr0 (Rat.le_of_lt (pw_pos (-106)))
        constructor
        · rw [abs_eq_ite]; split <;> grind
        · intro h107
          exfalso
          have hv := val_ge_of_bexp rf rs (by omega)
          have hv : pw (-916) ≤ (rawDown rv0 n).toRat := Rat.le_trans (pw_le (by omega)) hv
          rw [hrv] at hv
          have : pw (-999) < pw (-916) := pw_lt (by omega)
          grind
    refine ⟨x, hsc, ⟨⟨fun hc => by rw [hc] at hxz; exact absurd hxz (by decide), fun _ => ?_⟩, Or.inl ?_⟩,
      ⟨fun hc => by omega, fun _ => lt_trans' hTu (pw_lt (by omega)), by grind⟩, lt_trans' hTu (pw_lt (by omega)),
      by omega, by omega, fun _ => lt_trans' hTu (pw_lt (by omega))⟩
    · rcases hcase with ⟨h107, -⟩ | ⟨-, h, -⟩
      · left
        apply Rat.not_lt.1; intro hlt
        have := hmw (by omega) (by grind) (hdist.2 h107)
        omega
      · exact Or.inr (Or.inl h)
    · have hdiff : Rat.abs (x.toRat - r * pw (-106)) ≤ pw (-1074) := by
        rcases hcase with ⟨-, h⟩ | ⟨-, -, h⟩
        · rw [h, hrv, Rat.sub_self, abs_of_nonneg Rat.le_refl]; exact Rat.le_of_lt (pw_pos _)
        · rwa [hrv] at h
      have a1 := DS.abs_sub_ge (a := x.toRat) (b := r * pw (-106))
      have a2 := DS.abs_sub_ge' (a := x.toRat) (b := r * pw (-106))
      have a3 := DS.abs_sub_ge (a := r * pw (-106)) (b := T)
      have a4 := DS.abs_sub_ge' (a := r * pw (-106)) (b := T)
      have := hdist.1
      have := pw_pos (-1074)
      unfold Near
      rw [abs_eq_ite]; split <;> grind

/-- dtoa.c:1624-1687 as a whole. -/
def scaledStart (rv : F64) (e1 : Int) : Except StrtodExit (F64 × Nat) :=
  if 0 < e1 then do return (← scaleUp rv e1.toNat, 0)
  else if e1 < 0 then scaleDown rv (-e1).toNat
  else .ok (rv, 0)

theorem init_ok {Y : Nat} {e1 : Int} {T : Rat} (hY0 : 0 < Y) (hY : Y < 10 ^ 16)
    (h1 : (Y : Rat) * (10 : Rat) ^ e1 ≤ T)
    (h2 : T ≤ (Y : Rat) * (10 : Rat) ^ e1 + (Y : Rat) * (10 : Rat) ^ e1 / 1000000000000000) :
    InitOK T e1 (scaledStart (F64.ofInt (Y : Int)) e1) := by
  have h0 := ofInt_apx hY0 hY
  have hp1 : (1 : Rat) ≤ (Y : Rat) := by exact_mod_cast hY0
  have hp2 : (Y : Rat) < (10 : Rat) ^ (16 : Int) := by
    have : (Y : Rat) < ((10 ^ 16 : Nat) : Rat) := by exact_mod_cast hY
    exact DS.lt_le this (by decide +kernel)
  unfold scaledStart
  by_cases c1 : 0 < e1
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, e1 = n := ⟨e1.toNat, by omega⟩
    simp only [c1, ↓reduceIte, Int.toNat_natCast]
    have hge : 1 ≤ (Y : Rat) * (10 : Rat) ^ (n : Int) := by
      have a1 := Dk.ten_le (show (0 : Int) ≤ (n : Int) by omega)
      rw [ten_zero] at a1
      have a3 := Rat.mul_le_mul_of_nonneg_left a1 (show (0 : Rat) ≤ Y by grind)
      grind
    rcases scaleUp_ok (n := n) h0 hp1 hp2 with ⟨h3, h4⟩ | ⟨rv, h3, h4, h5, h6⟩
    · rw [h3]; exact DS.lt_le h4 h1
    · rw [h3]
      show InitOK T n (.ok (rv, 0))
      rcases h6 with h6 | ⟨h6, h7⟩
      · -- `rv` is finite, so the product is below `2 ** 1025`
        have hlt : (Y : Rat) * (10 : Rat) ^ (n : Int) < pw 1025 := by
          have a1 := h6.two (by omega)
          have a2 := abs_toRat_lt h6.fin
          rw [abs_of_nonneg (toRat_nonneg h6.fin h6.sgn)] at a2
          have a3 := limit_lt_1024
          have : pw 1025 = 2 * pw 1024 := by rw [← pw_succ]; exact congrArg pw (by decide)
          grind
        exact init0 h6 h1 h2 (Rat.le_trans (by decide +kernel) hge) hlt (by omega) (by omega)
      · subst h6
        obtain ⟨m1, m2, m3, m4, m5, m6, m7, -, -⟩ := maxFinite_facts
        have hback := pw_cancel ((Y : Rat) * (10 : Rat) ^ (n : Int)) (-53)
        have h8 := Rat.mul_le_mul_of_nonneg_right h7 (Rat.le_of_lt (pw_pos 53))
        rw [Rat.mul_assoc, show pw 53 = pw (-(-53)) from rfl, hback, ← pw_add] at h8
        have h8 : pw 1024 ≤ (1 + 40 * pw (-52)) * ((Y : Rat) * (10 : Rat) ^ (n : Int)) := h8
        generalize (Y : Rat) * (10 : Rat) ^ (n : Int) = q at *
        have hc : (1 + 40 * pw (-52)) * (pw 1024 - 100 * pw 971) ≤ pw 1024 := by decide +kernel
        have hq3 : pw 1024 - 100 * pw 971 ≤ q := by
          refine Rat.le_of_mul_le_mul_left (c := 1 + 40 * pw (-52)) (Rat.le_trans hc h8) (by decide +kernel)
        have hmv : maxFinite.toRat ≤ pw 1024 := by decide +kernel
        have hmsc : Sc 0 maxFinite maxFinite :=
          ⟨m1, m2, m1, m2, by rw [show ((0 : Nat) : Int) = 0 from rfl, pw_zero, Rat.mul_one],
            Or.inl ⟨rfl, by decide +kernel⟩⟩
        have hT26 : T < pw 1026 := by
          have : pw 1026 = 2 * pw 1025 := by rw [← pw_succ]; exact congrArg pw (by decide)
          grind
        have hTlow : pw (-860) ≤ T := Rat.le_trans (Rat.le_trans (by decide +kernel) hge) h1
        refine ⟨maxFinite, hmsc, ⟨⟨fun hc => by rw [m3] at hc; exact absurd hc (by decide), fun hc => by omega⟩, ?_⟩,
          ⟨fun _ => hTlow, fun hc => by omega, by grind⟩, hT26, by omega, by omega, fun hc => by omega⟩
        · by_cases hT : maxFinite.toRat < T
          · exact Or.inr ⟨rfl, rfl, hT⟩
          · left
            have hT := Rat.not_lt.1 hT
            unfold Near
            rw [abs_of_nonneg (by grind), m5]
            have := pw_pos 971
            grind
  · by_cases c2 : e1 < 0
    · simp only [c1, c2, ↓reduceIte]
      obtain ⟨n, rfl⟩ : ∃ n : Nat, e1 = -(n : Int) := ⟨(-e1).toNat, by omega⟩
      rw [show (- -(n : Int)).toNat = n by omega]
      exact down_init hY0 hY h1 h2
    · have : e1 = 0 := by omega
      subst this
      simp only [Int.lt_irrefl, ↓reduceIte]
      rw [ten_zero, Rat.mul_one] at h1 h2
      exact init0 (h0.mono (by omega)) h1 h2 (Rat.le_trans (by decide +kernel) hp1)
        (lt_trans' hp2 (by decide +kernel)) (by omega) (by omega)

end DStr
end PyLean.Binary64
