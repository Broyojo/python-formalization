import PyLean.Binary64.StrtodMain

/-!
The value that `float.fromhex` computes (Objects/floatobject.c:1366-1435, `hexValue`): for the hex
digits `dig 0`, `dig 1`, ... (least significant first), `f` of them after the point, and the exponent
`e`, the exact number is `hexNat dig n * 2 ^ (e - 4 * f)`, and the result is that number correctly
rounded (`F64.ofRat`), or the `OverflowError` if it rounds past the largest float.
-/

namespace PyLean.Binary64

namespace HexF

open PyLean F64 DStr

/-- The integer with the hex digits `dig 0` (lowest) to `dig (n - 1)`. -/
def hexNat (dig : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => dig n * 16 ^ n + hexNat dig n

theorem hexNat_lt {dig : Nat → Nat} (h : ∀ i, dig i < 16) : ∀ n, hexNat dig n < 16 ^ n
  | 0 => by simp [hexNat]
  | n + 1 => by
    have h1 := hexNat_lt h n
    have h2 := Nat.mul_le_mul_right (16 ^ n) (Nat.le_of_lt_succ (h n))
    simp only [hexNat, Nat.pow_succ]
    omega

theorem hexNat_split (dig : Nat → Nat) (k : Nat) : ∀ j,
    hexNat dig (k + j) = hexNat (fun i => dig (i + k)) j * 16 ^ k + hexNat dig k
  | 0 => by simp [hexNat]
  | j + 1 => by
    rw [← Nat.add_assoc]
    simp only [hexNat]
    rw [hexNat_split dig k j, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm j k]
    omega

theorem hexNat_zero_iff (dig : Nat → Nat) : ∀ n, hexNat dig n = 0 ↔ (List.range n).any (fun i => dig i != 0) = false
  | 0 => by simp [hexNat]
  | n + 1 => by
    have h := hexNat_zero_iff dig n
    have hp : 0 < 16 ^ n := Nat.pow_pos (by decide)
    simp only [hexNat, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff]
    rw [← h]
    constructor
    · intro h0
      have h1 : dig n * 16 ^ n = 0 := by omega
      have h2 : dig n = 0 := by
        rcases Nat.mul_eq_zero.1 h1 with h2 | h2
        · exact h2
        · omega
      exact ⟨by omega, by simp [h2]⟩
    · rintro ⟨h1, h2⟩
      have h2' : dig n = 0 := by simpa using h2
      rw [h1, h2']; simp

theorem dropZeros_spec (dig : Nat → Nat) : ∀ n, dropLeadingZeros dig n ≤ n ∧
    hexNat dig (dropLeadingZeros dig n) = hexNat dig n ∧
    (dropLeadingZeros dig n = 0 ∨ dig (dropLeadingZeros dig n - 1) ≠ 0)
  | 0 => by simp [dropLeadingZeros]
  | n + 1 => by
    unfold dropLeadingZeros
    by_cases h : dig n = 0
    · obtain ⟨h1, h2, h3⟩ := dropZeros_spec dig n
      simp only [h, beq_self_eq_true, if_true]
      exact ⟨by omega, by rw [h2]; simp [hexNat, h], h3⟩
    · simp [h]

/-! ## Floats that hold an exact value and are not negative -/

/-- A finite float with the value `q` and no sign. -/
def PosVal (y : F64) (q : Rat) : Prop := HasVal y q ∧ y.sign = false

theorem posVal_unique {x y : F64} {q : Rat} (hx : PosVal x q) (hy : PosVal y q) : x = y := by
  obtain ⟨⟨fx, vx⟩, sx⟩ := hx
  obtain ⟨⟨fy, vy⟩, sy⟩ := hy
  cases hz : x.isZero
  · exact toRat_inj fx fy hz (by rw [vx, vy])
  · have hq : y.isZero = true := by
      rw [isZero_iff_toRat fy, vy, ← vx]; exact toRat_of_isZero hz
    rw [isZero_eq] at hz hq
    exact eq_of_fields (by rw [sx, sy]) (by rw [hz.1, hq.1]) (by rw [hz.2, hq.2])

theorem posVal_ofRat {q : Rat} (h0 : 0 ≤ q) (h : Rep binary64 q) (hl : q < overflowLimit) : PosVal (ofRat q) q :=
  ⟨hasVal_ofRat h (by rw [abs_of_nonneg h0]; exact hl), sign_ofRat h0⟩

theorem posVal_zero : PosVal d0 0 := ⟨d0_hasVal, by decide +kernel⟩

theorem posVal_mul {a b : F64} {qa qb : Rat} (ha : PosVal a qa) (hb : PosVal b qb) (h0 : 0 ≤ qa * qb)
    (h : Rep binary64 (qa * qb)) (hl : qa * qb < overflowLimit) : PosVal (F64.mul a b) (qa * qb) := by
  rw [mul_of_finite ha.1.1 hb.1.1, ha.1.2, hb.1.2, ha.2, hb.2]
  split
  · rename_i h0; rw [h0]; exact ⟨hasVal_zero _, by decide +kernel⟩
  · exact posVal_ofRat h0 h hl

theorem posVal_add {a b : F64} {qa qb : Rat} (ha : PosVal a qa) (hb : PosVal b qb) (h0 : 0 ≤ qa + qb)
    (h : Rep binary64 (qa + qb)) (hl : qa + qb < overflowLimit) : PosVal (F64.add a b) (qa + qb) := by
  rw [add_of_finite ha.1.1 hb.1.1, ha.1.2, hb.1.2, ha.2, hb.2]
  split
  · rename_i h0; rw [h0]; exact ⟨hasVal_zero _, by decide +kernel⟩
  · exact posVal_ofRat h0 h hl

theorem posVal_ldexp {x : F64} {q : Rat} (hx : PosVal x q) (h0 : 0 ≤ q) {n : Int} (hn1 : -2200 ≤ n) (hn2 : n ≤ 2200)
    (h : Rep binary64 (q * pw n)) (hl : q * pw n < overflowLimit) : PosVal (F64.ldexp x n) (q * pw n) := by
  obtain ⟨⟨hf, rfl⟩, hs⟩ := hx
  unfold F64.ldexp
  by_cases hz : x.isZero = true
  · simp only [hf, hz, Bool.not_true, Bool.or_true, ↓reduceIte]
    rw [toRat_of_isZero hz, Rat.zero_mul]
    exact ⟨⟨hf, toRat_of_isZero hz⟩, hs⟩
  · have hz' : x.isZero = false := by simpa using hz
    have h1 : ¬ (2200 < n) := by omega
    have h2 : ¬ (n < -2200) := by omega
    simp only [hf, hz', Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, h1, h2, dyadic_eq]
    have e1 : x.toRat * (((1 : Nat) : Rat) * pw n) = x.toRat * pw n := by
      rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    rw [e1]
    exact posVal_ofRat (Rat.mul_nonneg h0 (Rat.le_of_lt (pw_pos _))) h hl

theorem grid_lt {N : Nat} {e : Int} (hN : N ≤ 2 ^ 53) (he : e ≤ 970) : (N : Rat) * pw e < overflowLimit := by
  have h1 : (N : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.2 hN
  have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (pw_pos e))
  have h3 := Rat.mul_le_mul_of_nonneg_left (pw_le he) (Rat.natCast_nonneg (a := 2 ^ 53))
  have h4 := pw_pos 970
  have e1 : ((2 ^ 53 : Nat) : Rat) = 9007199254740992 := by simp
  have e2 : overflowLimit = 18014398509481983 * pw 970 := by unfold overflowLimit; congr 1
  rw [e1] at h2 h3; rw [e2]
  grind

theorem posVal_int {n : Nat} (h : n < 2 ^ 53) : PosVal (F64.ofInt (n : Int)) (n : Rat) := by
  have h1 := ofInt_hasVal (n := (n : Int)) (by simpa using h)
  have e : ((n : Int) : Rat) = (n : Rat) := Rat.intCast_natCast n
  have h2 : (F64.ofInt (n : Int)).sign = false := by
    unfold F64.ofInt; rw [e]; exact sign_ofRat Rat.natCast_nonneg
  rw [e] at h1
  exact ⟨h1, h2⟩

theorem posVal_16 : PosVal d16 16 := ⟨d16_hasVal, by decide +kernel⟩

theorem pw4' : pw 4 = 16 := by have := pw_natCast 4; simpa using this

/-- `x = 16.0*x + digit` on integers that stay below `2 ^ 53`. -/
theorem posVal_step {x : F64} {A d : Nat} (hx : PosVal x (A : Rat)) (h : 16 * A + d < 2 ^ 53) :
    PosVal (F64.add (F64.mul d16 x) (F64.ofInt (d : Int))) ((16 * A + d : Nat) : Rat) := by
  have e1 : (16 : Rat) * (A : Rat) = ((16 * A : Nat) : Rat) * pw 0 := by rw [pw_zero]; push_cast; grind
  have h1 := posVal_mul posVal_16 hx (by rw [e1]; exact grid_nonneg _ _) (by rw [e1]; exact rep_nat (by omega) (by decide))
    (by rw [e1]; exact grid_lt (by omega) (by decide))
  have e2 : (16 : Rat) * (A : Rat) + (d : Rat) = ((16 * A + d : Nat) : Rat) * pw 0 := by rw [pw_zero]; push_cast; grind
  have h2 := posVal_add h1 (posVal_int (n := d) (by omega)) (by rw [e2]; exact grid_nonneg _ _)
    (by rw [e2]; exact rep_nat (by omega) (by decide)) (by rw [e2]; exact grid_lt (by omega) (by decide))
  rw [e2, pw_zero, Rat.mul_one] at h2
  exact h2

/-- The loop over the digits `s + c - 1` down to `s`. -/
theorem hexAccum_val (dig : Nat → Nat) (s : Nat) : ∀ (c : Nat) (x : F64) (A : Nat), PosVal x (A : Rat) →
    A * 16 ^ c + hexNat (fun i => dig (i + s)) c < 2 ^ 53 →
    PosVal (hexAccum dig c (s + c - 1) x) ((A * 16 ^ c + hexNat (fun i => dig (i + s)) c : Nat) : Rat)
  | 0, x, A, hx, _ => by simpa [hexAccum, hexNat] using hx
  | c + 1, x, A, hx, h => by
    simp only [hexNat, Nat.pow_succ] at h ⊢
    have hp : 1 ≤ 16 ^ c := Nat.one_le_pow _ _ (by decide)
    have e1 : A * (16 ^ c * 16) + (dig (c + s) * 16 ^ c + hexNat (fun i => dig (i + s)) c) =
        (16 * A + dig (c + s)) * 16 ^ c + hexNat (fun i => dig (i + s)) c := by
      rw [Nat.add_mul, Nat.mul_comm (16 ^ c) 16, ← Nat.mul_assoc, Nat.mul_comm A 16]; omega
    rw [e1] at h ⊢
    have h2 := Nat.mul_le_mul_left (16 * A + dig (c + s)) hp
    have hs := posVal_step (d := dig (c + s)) hx (by omega)
    have := hexAccum_val dig s c _ _ hs h
    rw [show s + (c + 1) - 1 = s + c by omega, hexAccum, show s + c - 1 = s + c - 1 from rfl]
    rw [Nat.add_comm s c]
    rw [Nat.add_comm s c] at this
    exact this

/-! ## The rounded value from the quotient and the rest -/

theorem half_iff {r D : Nat} (hD : 0 < D) (hr : r < D) :
    (D < 2 * r ↔ 1 / 2 < (r : Rat) / D) ∧ (2 * r = D ↔ (r : Rat) / D = 1 / 2) := by
  obtain ⟨_, _, h1, h2, h3⟩ := frac_facts hD hr
  generalize (r : Rat) / D = x at *
  refine ⟨⟨h1, fun h => ?_⟩, ⟨h2, fun h => ?_⟩⟩
  · by_cases c : D < 2 * r
    · exact c
    · by_cases c2 : 2 * r = D
      · have := h2 c2; grind
      · have := h3 c c2; grind
  · by_cases c : D < 2 * r
    · have := h1 c; grind
    · by_cases c2 : 2 * r = D
      · exact c2
      · have := h3 c c2; grind

theorem roundInt_congr {q r D q' r' D' : Nat} (hD : 0 < D) (hr : r < D) (hD' : 0 < D') (hr' : r' < D')
    (h : (q : Rat) + (r : Rat) / D = (q' : Rat) + (r' : Rat) / D') : roundInt q r D = roundInt q' r' D' := by
  obtain ⟨a0, a1, _⟩ := frac_facts hD hr
  obtain ⟨b0, b1, _⟩ := frac_facts hD' hr'
  have hq : q = q' := by
    have h1 : (q : Rat) < ((q' + 1 : Nat) : Rat) := by rw [cast_succ]; grind
    have h2 : (q' : Rat) < ((q + 1 : Nat) : Rat) := by rw [cast_succ]; grind
    have := Rat.natCast_lt_natCast.1 h1
    have := Rat.natCast_lt_natCast.1 h2
    omega
  subst hq
  have hx : (r : Rat) / D = (r' : Rat) / D' := by grind
  obtain ⟨i1, i2⟩ := half_iff hD hr
  obtain ⟨j1, j2⟩ := half_iff hD' hr'
  have k1 : D < 2 * r ↔ D' < 2 * r' := by rw [i1, j1, hx]
  have k2 : 2 * r = D ↔ 2 * r' = D' := by rw [i2, j2, hx]
  unfold roundInt
  simp only [k1, k2]

theorem ofRat_round {q : Rat} {Q R D : Nat} {l : Int} (hq0 : 0 < q) (hD : 0 < D) (hR : R < D)
    (hq : q = ((Q : Rat) + (R : Rat) / D) * pw l) (hQ : Q < 2 ^ 53) (hl : -1074 ≤ l) (hc : l = -1074 ∨ 2 ^ 52 ≤ Q)
    (hlim : q < overflowLimit) : PosVal (ofRat q) ((roundInt Q R D : Rat) * pw l) := by
  have hne := Rat.ne_of_gt hq0
  have hns : ¬ q < 0 := Rat.not_lt.2 (Rat.le_of_lt hq0)
  obtain ⟨hn, hd, hv⟩ := natAbs_div_den hne
  rw [if_neg hns] at hv
  obtain ⟨x0, x1, _⟩ := frac_facts hD hR
  have hp := pw_pos l
  have u1 : q < pw (l + 53) := by
    have h1 : ((Q + 1 : Nat) : Rat) ≤ ((2 ^ 53 : Nat) : Rat) := Rat.natCast_le_natCast.2 (by omega)
    rw [cast_succ] at h1
    rw [Int.add_comm, pw_add, show (53 : Int) = ((53 : Nat) : Int) from rfl, pw_natCast, hq]
    exact (Rat.mul_lt_mul_right hp).2 (by grind)
  have u2 : l = -1074 ∨ pw (l + 52) ≤ q := by
    rcases hc with h | h
    · exact Or.inl h
    · right
      have h1 : ((2 ^ 52 : Nat) : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.2 h
      rw [Int.add_comm, pw_add, show (52 : Int) = ((52 : Nat) : Int) from rfl, pw_natCast, hq]
      exact Rat.mul_le_mul_of_nonneg_right (by grind) (Rat.le_of_lt hp)
  obtain ⟨v1, v2, v3⟩ := roundExp_spec binary64 (by decide) hn hd
  rw [hv] at v1 v2
  have v1' : q < pw (roundExp binary64 q.num.natAbs q.den + 53) := v1
  have v2' : roundExp binary64 q.num.natAbs q.den = -1074 ∨ pw (roundExp binary64 q.num.natAbs q.den + 52) ≤ q := v2
  have v3' : -1074 ≤ roundExp binary64 q.num.natAbs q.den := v3
  have hE : roundExp binary64 q.num.natAbs q.den = l := by
    generalize roundExp binary64 q.num.natAbs q.den = E at *
    rcases Int.lt_trichotomy E l with h | h | h
    · rcases u2 with h2 | h2
      · omega
      · have := pw_le (show E + 53 ≤ l + 52 by omega); grind
    · exact h
    · rcases v2' with h2 | h2
      · omega
      · have := pw_le (show l + 53 ≤ E + 52 by omega); grind
  obtain ⟨w1, w2, w3⟩ := divPow2_spec (n := q.num.natAbs) hd l
  rw [hv] at w3
  have hr : roundedInt binary64 q.num.natAbs q.den = roundInt Q R D := by
    unfold roundedInt
    rw [hE]
    apply roundInt_congr w1 w2 hD hR
    rw [w3, hq]
    exact Rat.mul_div_cancel (pw_ne l)
  rcases ofRat_cases hne with ⟨h, _⟩ | ⟨m, e, hdec, hval, _⟩
  · rw [if_neg hns] at h; grind
  · have hs : decide (q < 0) = false := decide_eq_false hns
    rw [hs] at hdec
    refine ⟨⟨hdec.finite, ?_⟩, hdec.sign⟩
    rw [toRat_decoded hdec, hval, hE, hr]; rfl

/-! ## The branch that rounds -/

theorem digit_bits : ∀ h : Fin 4, ∀ d : Fin 16,
    (d.val &&& (16 - 2 * 2 ^ h.val)) = d.val / 2 ^ (h.val + 1) * 2 ^ (h.val + 1) ∧
    ((d.val &&& 2 ^ h.val) != 0) = decide (d.val / 2 ^ h.val % 2 = 1) ∧
    ((d.val &&& (3 * 2 ^ h.val - 1)) != 0) =
      (decide (h.val < 3 ∧ d.val / 2 ^ (h.val + 1) % 2 = 1) || decide (d.val % 2 ^ h.val ≠ 0)) := by decide

/-- The test of the C code is rounding to nearest, ties to even. -/
theorem round_up_iff (h d M Z U : Nat) (hh : h < 4) (hd : d < 16) (hZ : Z < M) :
    roundInt (U * 2 ^ (3 - h) + d / 2 ^ (h + 1)) (d % 2 ^ (h + 1) * M + Z) (2 ^ (h + 1) * M) =
      if ((d &&& 2 ^ h) != 0 && ((d &&& (3 * 2 ^ h - 1)) != 0 || (2 ^ h == 8 && decide (U % 2 = 1)) || decide (Z ≠ 0))) = true
      then U * 2 ^ (3 - h) + d / 2 ^ (h + 1) + 1 else U * 2 ^ (3 - h) + d / 2 ^ (h + 1) := by
  obtain ⟨_, b2, b3⟩ := digit_bits ⟨h, hh⟩ ⟨d, hd⟩
  simp only at b2 b3
  rw [b2, b3]
  clear b2 b3
  unfold roundInt
  have h4 : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  have h16 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨
      d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
  rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp <;> (try omega) <;> split <;> (try split) <;> omega

/-! ## The whole computation -/

/-- The part of `hexValue` after the leading zeros are gone and the exponent is known to be moderate
(floatobject.c:1376-1435). -/
def hexCore (dig : Nat → Nat) (m : Nat) (exp : Int) : Py F64 :=
  let top_exp : Int := exp + 4 * ((m : Int) - 1) + bitsOfDigit (dig (m - 1))
  if top_exp < -1074 then .ok d0
  else if 1024 < top_exp then hexOverflow
  else
    let lsb : Int := max top_exp (-1021) - 53
    if lsb ≤ exp then .ok (F64.ldexp (hexAccum dig m (m - 1) d0) exp)
    else
      let half_eps : Nat := 2 ^ ((lsb - exp - 1) % 4).toNat
      let key_digit : Nat := ((lsb - exp - 1) / 4).toNat
      let x0 := hexAccum dig (m - 1 - key_digit) (m - 1) d0
      let digit := dig key_digit
      let x1 := F64.add (F64.mul d16 x0) (F64.ofInt (digit &&& (16 - 2 * half_eps) : Nat))
      let round_up : Bool :=
        (digit &&& half_eps) != 0 &&
          ((digit &&& (3 * half_eps - 1)) != 0 ||
            (half_eps == 8 && decide (key_digit + 1 < m) && (dig (key_digit + 1) &&& 1) != 0) ||
            (List.range key_digit).any (fun i => dig i != 0))
      if round_up then
        let x2 := F64.add x1 (F64.ofInt (2 * half_eps : Nat))
        if top_exp == 1024 && F64.eq x2 (F64.ldexp (F64.ofInt (2 * half_eps : Nat)) 53) then hexOverflow
        else .ok (F64.ldexp x2 (exp + 4 * (key_digit : Int)))
      else .ok (F64.ldexp x1 (exp + 4 * (key_digit : Int)))

theorem hexValue_eq (dig : Nat → Nat) (n f : Nat) (e : Int) : hexValue dig n f e =
    if dropLeadingZeros dig n == 0 || decide (e < longMinDiv2) then .ok d0
    else if longMaxDiv2 < e then hexOverflow
    else hexCore dig (dropLeadingZeros dig n) (e - 4 * (f : Int)) := rfl

theorem hexNat_mod2 (g : Nat → Nat) (c : Nat) : hexNat g c % 2 = if 0 < c then g 0 % 2 else 0 := by
  cases c with
  | zero => rfl
  | succ j =>
    rw [if_pos (by omega), Nat.add_comm, hexNat_split g 1 j]
    simp only [hexNat, Nat.pow_zero, Nat.pow_one]; omega

/-- The bits of the number: its top digit and its place. -/
theorem hexNat_bounds {dig : Nat → Nat} (hd : ∀ i, dig i < 16) {m : Nat} (hm : 0 < m) (ht : dig (m - 1) ≠ 0) :
    1 ≤ bitsOfDigit (dig (m - 1)) ∧ bitsOfDigit (dig (m - 1)) ≤ 4 ∧
    2 ^ (4 * (m - 1) + bitsOfDigit (dig (m - 1)) - 1) ≤ hexNat dig m ∧
    hexNat dig m < 2 ^ (4 * (m - 1) + bitsOfDigit (dig (m - 1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have h1 := hexNat_lt hd k
  have h16 : 16 ^ k = 2 ^ (4 * k) := by rw [Nat.pow_mul]
  have hb : ∀ d : Fin 16, d.val ≠ 0 → 1 ≤ bitsOfDigit d.val ∧ bitsOfDigit d.val ≤ 4 ∧
      2 ^ (bitsOfDigit d.val - 1) ≤ d.val ∧ d.val + 1 ≤ 2 ^ (bitsOfDigit d.val) := by decide
  obtain ⟨b1, b2, b3, b4⟩ := hb ⟨dig k, hd k⟩ ht
  simp only at b1 b2 b3 b4
  refine ⟨b1, b2, ?_, ?_⟩
  · rw [show 4 * k + bitsOfDigit (dig k) - 1 = (bitsOfDigit (dig k) - 1) + 4 * k by omega, Nat.pow_add, ← h16]
    have := Nat.mul_le_mul_right (16 ^ k) b3
    simp only [hexNat]; omega
  · rw [Nat.add_comm (4 * k), Nat.pow_add, ← h16]
    have := Nat.mul_le_mul_right (16 ^ k) b4
    rw [Nat.succ_mul] at this
    simp only [hexNat]; omega

theorem natCast_pow_bounds {N B : Nat} (hB : 1 ≤ B) (h1 : 2 ^ (B - 1) ≤ N) (h2 : N < 2 ^ B) (E : Int) :
    pw (E + B - 1) ≤ (N : Rat) * pw E ∧ (N : Rat) * pw E < pw (E + B) := by
  have hp := pw_pos E
  constructor
  · rw [show E + (B : Int) - 1 = ((B - 1 : Nat) : Int) + E by omega, pw_add, pw_natCast]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h1) (Rat.le_of_lt hp)
  · rw [Int.add_comm, pw_add, pw_natCast]
    exact (Rat.mul_lt_mul_right hp).2 (Rat.natCast_lt_natCast.2 h2)

theorem limit_facts : overflowLimit ≤ pw 1024 ∧ pw 1023 < overflowLimit := by
  constructor <;> decide +kernel

/-- Where the exact number lies against the overflow limit. -/
theorem limit_iff {q : Rat} {Q R D : Nat} {l : Int} {up : Bool} (hD0 : 0 < D) (hRD : R < D)
    (hqv : q = ((Q : Rat) + (R : Rat) / D) * pw l) (hQ53 : Q < 2 ^ 53)
    (hru : roundInt Q R D = if up = true then Q + 1 else Q) (hsmall : l ≠ 971 → q < pw 1023) :
    overflowLimit ≤ q ↔ (l = 971 ∧ Q + 1 = 2 ^ 53 ∧ up = true) := by
  obtain ⟨l1, l2⟩ := limit_facts
  obtain ⟨r0, r1, _⟩ := frac_facts hD0 hRD
  obtain ⟨t1, t2⟩ := half_iff hD0 hRD
  have hp := pw_pos l
  have elim : overflowLimit = (((2 ^ 53 - 1 : Nat) : Rat) + 1 / 2) * pw 971 := by decide +kernel
  have hcases := roundInt_cases Q R D
  rw [hru] at hcases
  generalize hx : (R : Rat) / D = x at *
  constructor
  · intro hge
    have l971 : l = 971 := by
      by_cases c5 : l = 971
      · exact c5
      · have := hsmall c5; grind
    subst l971
    rw [elim, hqv] at hge
    have hge' := Rat.le_of_mul_le_mul_right hge hp
    have hQ1 : ((2 ^ 53 - 1 : Nat) : Rat) < ((Q + 1 : Nat) : Rat) := by rw [cast_succ]; grind
    have hQ2 := Rat.natCast_lt_natCast.1 hQ1
    have hQ3 : Q = 2 ^ 53 - 1 := by omega
    refine ⟨rfl, by omega, ?_⟩
    rw [hQ3] at hge'
    have hx2 : 1 / 2 ≤ x := by
      generalize ((2 ^ 53 - 1 : Nat) : Rat) = y at *
      grind
    cases up with
    | true => rfl
    | false =>
      exfalso
      simp only [Bool.false_eq_true, if_false] at hcases
      by_cases w : 1 / 2 < x
      · have := t1.2 w; omega
      · have := t2.2 (by grind); omega
  · rintro ⟨l971, hQ1, hup⟩
    subst l971
    rw [elim, hqv]
    apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt hp)
    have hQ3 : Q = 2 ^ 53 - 1 := by omega
    rw [hQ3]
    generalize ((2 ^ 53 - 1 : Nat) : Rat) = y at *
    simp only [hup, if_true] at hcases
    rcases hcases with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · have := t1.1 h; grind
    · have := t2.1 h; grind
    · omega
    · omega

/-- What the call must give for the exact number `q`. -/
def roundedTo (q : Rat) : Py F64 := if overflowLimit ≤ q then hexOverflow else .ok (ofRat q)

set_option maxHeartbeats 1000000 in
theorem hexCore_eq (dig : Nat → Nat) (hd : ∀ i, dig i < 16) (m : Nat) (hm : 0 < m) (ht : dig (m - 1) ≠ 0) (E : Int) :
    hexCore dig m E = roundedTo ((hexNat dig m : Rat) * pw E) := by
  obtain ⟨b1, b2, n1, n2⟩ := hexNat_bounds hd hm ht
  unfold hexCore
  generalize bitsOfDigit (dig (m - 1)) = b at *
  obtain ⟨q1, q2⟩ := natCast_pow_bounds (by omega) n1 n2 E
  have hN0 : 0 < hexNat dig m := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) n1
  have hq0 : 0 < (hexNat dig m : Rat) * pw E := Rat.mul_pos (natCast_pos' hN0) (pw_pos E)
  have eT : E + 4 * ((m : Int) - 1) + (b : Int) = E + ((4 * (m - 1) + b : Nat) : Int) := by omega
  simp only [eT]
  generalize hB : 4 * (m - 1) + b = B at *
  obtain ⟨l1, l2⟩ := limit_facts
  unfold roundedTo
  by_cases c1 : E + (B : Int) < -1074
  · rw [if_pos c1]
    have h1 : (hexNat dig m : Rat) * pw E < pw (-1075) := by
      have := pw_le (show E + (B : Int) ≤ -1075 by omega); grind
    have h2 : pw (-1075) ≤ pw 1023 := pw_le (by omega)
    rw [if_neg (by grind), ofRat_tiny (Rat.le_of_lt hq0) h1]; rfl
  rw [if_neg c1]
  by_cases c2 : 1024 < E + (B : Int)
  · rw [if_pos c2, if_pos]
    have := pw_le (show (1024 : Int) ≤ E + (B : Int) - 1 by omega); grind
  rw [if_neg c2]
  by_cases c3 : max (E + (B : Int)) (-1021) - 53 ≤ E
  · rw [if_pos c3]
    have hB53 : B ≤ 53 := by omega
    have hN : hexNat dig m < 2 ^ 53 := Nat.lt_of_lt_of_le n2 (Nat.pow_le_pow_right (by decide) hB53)
    have h0 := hexAccum_val dig 0 m d0 0 (by simpa using posVal_zero) (by simpa using hN)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero] at h0
    have hrep : Rep binary64 ((hexNat dig m : Rat) * pw E) := rep_nat (by omega) (by omega)
    have hlt : (hexNat dig m : Rat) * pw E < overflowLimit := by
      obtain ⟨k, l, hk, hl⟩ : ∃ (k : Nat) (l : Int), E = (k : Int) + l ∧ l = max (E + (B : Int)) (-1021) - 53 :=
        ⟨(E - (max (E + (B : Int)) (-1021) - 53)).toNat, _, by omega, rfl⟩
      have g1 : hexNat dig m * 2 ^ k < 2 ^ 53 := by
        have g2 : 2 ^ B * 2 ^ k ≤ 2 ^ 53 := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_right (Nat.two_pow_pos k)).2 n2) g2
      have g3 := grid_lt_limit (e := l) g1 (by omega)
      rw [Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add, ← hk] at g3
      exact g3
    rw [if_neg (by grind)]
    have hz : (hexAccum dig m (m - 1) d0).isZero = false :=
      not_zero_of_pos (by rw [h0.1.2]; exact natCast_pos' hN0)
    exact congrArg _ (posVal_unique (posVal_ldexp h0 (Rat.le_of_lt (natCast_pos' hN0)) (by omega) (by omega) hrep hlt)
      (posVal_ofRat (Rat.le_of_lt hq0) hrep hlt))
  rw [if_neg c3]
  -- the key digit and the bit in it
  generalize hl : max (E + (B : Int)) (-1021) - 53 = l at *
  obtain ⟨h, kd, hh, hk⟩ : ∃ h kd : Nat, h < 4 ∧ l - E - 1 = 4 * (kd : Int) + h :=
    ⟨((l - E - 1) % 4).toNat, ((l - E - 1) / 4).toNat, by omega, by omega⟩
  have e1 : ((l - E - 1) % 4).toNat = h := by omega
  have e2 : ((l - E - 1) / 4).toNat = kd := by omega
  have hkm : kd + 1 ≤ m := by omega
  simp only [e1, e2]
  obtain ⟨c, rfl⟩ : ∃ c, m = kd + 1 + c := ⟨m - (kd + 1), by omega⟩
  have hNs := hexNat_split dig (kd + 1) c
  rw [show kd + 1 + c - 1 - kd = c by omega]
  have hU2 := hexNat_mod2 (fun i => dig (i + (kd + 1))) c
  generalize hU : hexNat (fun i => dig (i + (kd + 1))) c = U at *
  have hZ := hexNat_lt hd kd
  have hany := hexNat_zero_iff dig kd
  have hN2 : hexNat dig (kd + 1) = dig kd * 16 ^ kd + hexNat dig kd := rfl
  rw [hN2] at hNs
  generalize hexNat dig kd = Z at *
  generalize hM : 16 ^ kd = M at *
  have hM0 : 0 < M := by omega
  have hdk := hd kd
  -- the quotient and the rest
  have hru := round_up_iff h (dig kd) M Z U hh hdk hZ
  obtain ⟨m1, _, _⟩ := digit_bits ⟨h, hh⟩ ⟨dig kd, hdk⟩
  simp only at m1
  rw [m1]
  have hpow : 2 ^ (3 - h) * 2 ^ (h + 1) = 16 := by
    rw [← Nat.pow_add, show 3 - h + (h + 1) = 4 by omega]
  have hdm := Nat.div_add_mod (dig kd) (2 ^ (h + 1))
  have hR0 := Nat.mod_lt (dig kd) (Nat.two_pow_pos (h + 1))
  generalize hdq : dig kd / 2 ^ (h + 1) = dq at *
  generalize hdr : dig kd % 2 ^ (h + 1) = dr at *
  have hround : (((dig kd &&& 2 ^ h) != 0 && ((dig kd &&& (3 * 2 ^ h - 1)) != 0 ||
      (2 ^ h == 8 && decide (kd + 1 < kd + 1 + c) && (dig (kd + 1) &&& 1) != 0) ||
      (List.range kd).any (fun i => dig i != 0)))) =
      ((dig kd &&& 2 ^ h) != 0 && ((dig kd &&& (3 * 2 ^ h - 1)) != 0 || (2 ^ h == 8 && decide (U % 2 = 1)) || decide (Z ≠ 0))) := by
    have f1 : (List.range kd).any (fun i => dig i != 0) = decide (Z ≠ 0) := by
      by_cases z : Z = 0
      · rw [hany.1 z]; simp [z]
      · have : (List.range kd).any (fun i => dig i != 0) ≠ false := fun h => z (hany.2 h)
        simp [z] at this ⊢; exact this
    have f2 : (decide (kd + 1 < kd + 1 + c) && (dig (kd + 1) &&& 1) != 0) = decide (U % 2 = 1) := by
      rw [hU2]
      by_cases z : 0 < c
      · simp only [z, if_true, Nat.zero_add, Nat.and_one_is_mod]
        have : kd + 1 < kd + 1 + c := by omega
        have h3 := Nat.mod_two_eq_zero_or_one (dig (kd + 1))
        rcases h3 with h3 | h3 <;> simp [h3, this]
      · have : ¬ kd + 1 < kd + 1 + c := by omega
        simp [z, this]
    rw [f1, Bool.and_assoc, f2]
  rw [hround]
  clear hround
  generalize ((dig kd &&& 2 ^ h) != 0 && ((dig kd &&& (3 * 2 ^ h - 1)) != 0 || (2 ^ h == 8 && decide (U % 2 = 1)) ||
    decide (Z ≠ 0))) = up at *
  generalize hQ : U * 2 ^ (3 - h) + dq = Q at *
  -- N = Q * 2 ^ K + R
  have hDpow : 2 ^ (h + 1) * M = 2 ^ (4 * kd + h + 1) := by
    have g : 16 ^ kd = 2 ^ (4 * kd) := by rw [Nat.pow_mul]
    rw [← hM, g, ← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hNQ : hexNat dig (kd + 1 + c) = Q * (2 ^ (h + 1) * M) + (dr * M + Z) := by
    rw [hNs, ← hQ, ← hdm, Nat.pow_succ, hM, Nat.add_mul, Nat.add_mul]
    have g1 : U * 2 ^ (3 - h) * (2 ^ (h + 1) * M) = U * (M * 16) := by
      rw [← Nat.mul_assoc, Nat.mul_assoc U, hpow, Nat.mul_assoc, Nat.mul_comm 16 M]
    have g2 : dq * (2 ^ (h + 1) * M) = 2 ^ (h + 1) * dq * M := by
      rw [← Nat.mul_assoc, Nat.mul_comm dq]
    rw [g1, g2]; omega
  have hRD : dr * M + Z < 2 ^ (h + 1) * M := by
    have := Nat.mul_le_mul_right M hR0
    rw [Nat.succ_mul] at this; omega
  have hD0 : 0 < 2 ^ (h + 1) * M := by omega
  have hlE : l = E + ((4 * kd + h + 1 : Nat) : Int) := by omega
  have hqv : (hexNat dig (kd + 1 + c) : Rat) * pw E =
      ((Q : Rat) + ((dr * M + Z : Nat) : Rat) / ((2 ^ (h + 1) * M : Nat) : Rat)) * pw l := by
    rw [hlE, pw_add, pw_natCast, ← hDpow, hNQ]
    have hDne : ((2 ^ (h + 1) * M : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (natCast_pos' hD0)
    generalize 2 ^ (h + 1) * M = D at *
    generalize dr * M + Z = R at *
    rw [Rat.natCast_add, Rat.natCast_mul]
    have : (R : Rat) / (D : Rat) * (D : Rat) = R := Rat.div_mul_cancel hDne
    grind
  have hQ53 : Q < 2 ^ 53 := by
    have : Q * 2 ^ (4 * kd + h + 1) < 2 ^ 53 * 2 ^ (4 * kd + h + 1) := by
      rw [← Nat.pow_add, ← hDpow]
      have : 2 ^ B ≤ 2 ^ (53 + (4 * kd + h + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hl1 : -1074 ≤ l := by omega
  have hl2 : l ≤ 971 := by omega
  have hQlow : l = -1074 ∨ 2 ^ 52 ≤ Q := by
    by_cases c4 : l = -1074
    · exact Or.inl c4
    · right
      have g : 2 ^ 52 * 2 ^ (4 * kd + h + 1) < (Q + 1) * 2 ^ (4 * kd + h + 1) := by
        have k1 : 2 ^ 52 * 2 ^ (4 * kd + h + 1) ≤ 2 ^ (B - 1) := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
        rw [← hDpow] at k1 ⊢
        clear hDpow
        generalize 2 ^ (B - 1) = X at *
        generalize 2 ^ (h + 1) * M = Y at *
        have k2 : (Q + 1) * Y = Q * Y + Y := Nat.succ_mul Q Y
        omega
      have := Nat.lt_of_mul_lt_mul_right g
      omega
  -- the sum before the rounding
  have hUQ : U * 16 = U * 2 ^ (3 - h) * 2 ^ (h + 1) := by rw [Nat.mul_assoc, hpow]
  have hUle : U ≤ Q := by
    have := Nat.mul_le_mul_left U (Nat.one_le_two_pow (n := 3 - h)); omega
  have h0 := hexAccum_val dig (kd + 1) c d0 0 (by simpa using posVal_zero) (by rw [hU]; omega)
  rw [hU] at h0
  simp only [Nat.zero_mul, Nat.zero_add] at h0
  have p1 : ((2 ^ (h + 1) : Nat) : Rat) = pw ((h + 1 : Nat) : Int) := (pw_natCast _).symm
  have a1 : (16 : Rat) * (U : Rat) = (U : Rat) * pw 4 := by rw [pw4']; grind
  have x1 := posVal_mul posVal_16 h0 (by rw [a1]; exact grid_nonneg _ _) (by rw [a1]; exact rep_nat (by omega) (by decide))
    (by rw [a1]; exact grid_lt (by omega) (by decide))
  have hdq16 : dq * 2 ^ (h + 1) < 2 ^ 53 := by rw [Nat.mul_comm]; omega
  have a2 : (16 : Rat) * (U : Rat) + ((dq * 2 ^ (h + 1) : Nat) : Rat) = (Q : Rat) * pw ((h + 1 : Nat) : Int) := by
    have g : 16 * U + dq * 2 ^ (h + 1) = Q * 2 ^ (h + 1) := by rw [← hQ, Nat.add_mul, ← hUQ]; omega
    have g' := congrArg (fun x : Nat => (x : Rat)) g
    simp only [Rat.natCast_add, Rat.natCast_mul] at g' ⊢
    rw [← p1]; exact g'
  have x2 := posVal_add x1 (posVal_int hdq16) (by rw [a2]; exact grid_nonneg _ _)
    (by rw [a2]; exact rep_nat (by omega) (by omega)) (by rw [a2]; exact grid_lt (by omega) (by omega))
  rw [a2] at x2
  have hshift : ∀ k : Nat, (k : Rat) * pw ((h + 1 : Nat) : Int) * pw (E + 4 * (kd : Int)) = (k : Rat) * pw l := by
    intro k
    have g : ((h + 1 : Nat) : Int) + (E + 4 * (kd : Int)) = l := by omega
    rw [Rat.mul_assoc, ← pw_add, g]
  have hhp : 2 ^ (h + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2h : 2 * 2 ^ h = 2 ^ (h + 1) := by rw [Nat.pow_succ]; omega
  have fin : (hexNat dig (kd + 1 + c) : Rat) * pw E < overflowLimit →
      PosVal (ofRat ((hexNat dig (kd + 1 + c) : Rat) * pw E)) ((roundInt Q (dr * M + Z) (2 ^ (h + 1) * M) : Rat) * pw l) :=
    fun hlim => ofRat_round hq0 hD0 hRD hqv hQ53 hl1 hQlow hlim
  rw [hru] at fin
  have hgl : ∀ k : Nat, k ≤ 2 ^ 53 → (l = 971 → k < 2 ^ 53) → (k : Rat) * pw l < overflowLimit := by
    intro k k1 k2
    by_cases c5 : l = 971
    · exact grid_lt_limit (k2 c5) hl2
    · exact grid_lt k1 (by omega)
  -- where the exact number lies against the limit
  have hlimit : overflowLimit ≤ (hexNat dig (kd + 1 + c) : Rat) * pw E ↔ (l = 971 ∧ Q + 1 = 2 ^ 53 ∧ up = true) :=
    limit_iff hD0 hRD hqv hQ53 hru (fun hne => by
      have := pw_le (show E + (B : Int) ≤ 1023 by omega); grind)
  cases hup : up with
  | false =>
    subst hup
    have hn : ¬ overflowLimit ≤ (hexNat dig (kd + 1 + c) : Rat) * pw E := fun w => by have := (hlimit.1 w).2.2; cases this
    rw [if_neg hn]
    simp only [Bool.false_eq_true, if_false] at fin ⊢
    have x3 := posVal_ldexp x2 (grid_nonneg _ _) (n := E + 4 * (kd : Int)) (by omega) (by omega)
      (by rw [hshift]; exact rep_nat (by omega) hl1) (by rw [hshift]; exact hgl Q (by omega) (fun _ => hQ53))
    rw [hshift] at x3
    exact congrArg _ (posVal_unique x3 (fin (by grind)))
  | true =>
    subst hup
    simp only [if_true] at fin ⊢
    rw [h2h]
    have a3 : (Q : Rat) * pw ((h + 1 : Nat) : Int) + ((2 ^ (h + 1) : Nat) : Rat) = ((Q + 1 : Nat) : Rat) * pw ((h + 1 : Nat) : Int) := by
      rw [p1, cast_succ]; grind
    have x3 := posVal_add x2 (posVal_int (n := 2 ^ (h + 1)) (by omega)) (by rw [a3]; exact grid_nonneg _ _)
      (by rw [a3]; exact rep_nat (by omega) (by omega)) (by rw [a3]; exact grid_lt (by omega) (by omega))
    rw [a3] at x3
    have a4 : ((2 ^ (h + 1) : Nat) : Rat) * pw 53 = ((2 ^ 53 : Nat) : Rat) * pw ((h + 1 : Nat) : Int) := by
      rw [p1, show (53 : Int) = ((53 : Nat) : Int) from rfl, pw_natCast 53, Rat.mul_comm]
    have x4 := posVal_ldexp (posVal_int (n := 2 ^ (h + 1)) (by omega)) Rat.natCast_nonneg (n := 53) (by omega) (by omega)
      (by rw [a4]; exact rep_nat (by omega) (by omega)) (by rw [a4]; exact grid_lt (by omega) (by omega))
    rw [a4] at x4
    rw [eq_hasVal x3.1 x4.1]
    have heq : ((((Q + 1 : Nat) : Rat) * pw ((h + 1 : Nat) : Int) = ((2 ^ 53 : Nat) : Rat) * pw ((h + 1 : Nat) : Int))) ↔ Q + 1 = 2 ^ 53 := by
      constructor
      · intro w
        have w1 : ((Q + 1 : Nat) : Rat) = ((2 ^ 53 : Nat) : Rat) :=
          Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [w]; exact Rat.le_refl) (pw_pos _)) (Rat.le_of_mul_le_mul_right (by rw [w]; exact Rat.le_refl) (pw_pos _))
        exact_mod_cast w1
      · intro w; rw [w]
    have htop : (E + (B : Int) == 1024) = decide (l = 971) := by
      by_cases z : l = 971
      · have : E + (B : Int) = 1024 := by omega
        simp [z, this]
      · have : ¬ E + (B : Int) = 1024 := by omega
        simp [z, this]
    rw [htop]
    by_cases c6 : l = 971 ∧ Q + 1 = 2 ^ 53
    · rw [if_pos (by rw [decide_eq_true c6.1, decide_eq_true (heq.2 c6.2)]; rfl), if_pos (hlimit.2 ⟨c6.1, c6.2, rfl⟩)]
    · have hn : ¬ overflowLimit ≤ (hexNat dig (kd + 1 + c) : Rat) * pw E := fun w => c6 ⟨(hlimit.1 w).1, (hlimit.1 w).2.1⟩
      rw [if_neg hn, if_neg (by
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rintro ⟨w1, w2⟩; exact c6 ⟨w1, heq.1 w2⟩)]
      have x5 := posVal_ldexp x3 (grid_nonneg _ _) (n := E + 4 * (kd : Int)) (by omega) (by omega)
        (by rw [hshift]; exact rep_nat (by omega) hl1)
        (by rw [hshift]; exact hgl (Q + 1) (by omega) (fun w => by
          by_cases z : Q + 1 = 2 ^ 53
          · exact absurd ⟨w, z⟩ c6
          · omega))
      rw [hshift] at x5
      exact congrArg _ (posVal_unique x5 (fin (by grind)))

/-- The value of the digits and the exponent, correctly rounded. `n` is bounded by the length test of
floatobject.c:1337-1339. -/
theorem hexValue_rounded (dig : Nat → Nat) (hd : ∀ i, dig i < 16) (n f : Nat) (e : Int) (hf : f ≤ n)
    (hn : n ≤ (2 ^ 62 - 1074) / 4) :
    hexValue dig n f e = roundedTo ((hexNat dig n : Rat) * pw (e - 4 * (f : Int))) := by
  rw [hexValue_eq]
  obtain ⟨d1, d2, d3⟩ := dropZeros_spec dig n
  rw [← d2]
  generalize dropLeadingZeros dig n = m at *
  obtain ⟨l1, l2⟩ := limit_facts
  have k1 : longMinDiv2 = -4611686018427387904 := by decide
  have k2 : longMaxDiv2 = 4611686018427387903 := by decide
  have k3 : (2 ^ 62 - 1074) / 4 = 1152921504606846707 := by decide
  rw [k1, k2]; rw [k3] at hn
  by_cases hm : m = 0
  · subst hm
    have h0 : ¬ overflowLimit ≤ ((hexNat dig 0 : Nat) : Rat) * pw (e - 4 * (f : Int)) := by
      have := pw_pos 1023
      simp only [hexNat]
      rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]; grind
    unfold roundedTo
    rw [if_neg h0]
    simp only [hexNat]
    rw [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul, ofRat_zero]; rfl
  · have ht : dig (m - 1) ≠ 0 := by rcases d3 with h | h; exact absurd h hm; exact h
    have hm0 : 0 < m := by omega
    have hb : (m == 0) = false := by simp [hm]
    obtain ⟨b1, b2, n1, n2⟩ := hexNat_bounds hd hm0 ht
    obtain ⟨q1, q2⟩ := natCast_pow_bounds (by omega) n1 n2 (e - 4 * (f : Int))
    by_cases c1 : e < -4611686018427387904
    · rw [if_pos (by simp [c1])]
      unfold roundedTo
      have h1 := pw_le (show e - 4 * (f : Int) + ((4 * (m - 1) + bitsOfDigit (dig (m - 1)) : Nat) : Int) ≤ -1075 by omega)
      have h2 : pw (-1075) ≤ pw 1023 := pw_le (by omega)
      rw [if_neg (by grind), ofRat_tiny (grid_nonneg _ _) (by grind)]; rfl
    · by_cases c2 : 4611686018427387903 < e
      · rw [if_neg (by simp [hb, c1]), if_pos c2]
        unfold roundedTo
        have h1 := pw_le (show 1024 ≤ e - 4 * (f : Int) + ((4 * (m - 1) + bitsOfDigit (dig (m - 1)) : Nat) : Int) - 1 by omega)
        rw [if_pos (by grind)]
      · rw [if_neg (by simp [hb, c1]), if_neg c2]
        exact hexCore_eq dig hd m hm0 ht _

end HexF

end PyLean.Binary64
