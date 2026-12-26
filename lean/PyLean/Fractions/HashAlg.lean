import PyLean.Fractions.Hash
import PyLean.Fractions.ObjMore

/-!
`_hash_algorithm` (fractions.py:23-54) and `Fraction.__hash__` (:996-998) for every numerator
and denominator: the value `h` with `h * denominator ≡ |numerator| (mod 2**61 - 1)`, its sign
and the `-1` to `-2` rule, or `±sys.hash_info.inf` when the denominator has no inverse.
-/

namespace PyLean.Fractions

open PyLean

/-- `r` is the hash of `n / d` by the documented rules ("Hashing of numeric types"), with
`P = sys.hash_info.modulus = 2**61 - 1` and `sys.hash_info.inf = 314159` written out. -/
def HashIs (n d r : Int) : Prop :=
  (Int.gcd d (2 ^ 61 - 1) = 1 → ∃ h : Int, 0 ≤ h ∧ h < 2 ^ 61 - 1 ∧
    (h * d) % (2 ^ 61 - 1) = (n.natAbs : Int) % (2 ^ 61 - 1) ∧
    r = if 0 ≤ n then h else if h = 1 then -2 else -h) ∧
  (Int.gcd d (2 ^ 61 - 1) ≠ 1 → r = if 0 ≤ n then 314159 else -314159)

/-- `_hash_algorithm(n, d)` for every two ints; and `HashIs` leaves one value for each pair. -/
def HashAlgorithmExact : Prop :=
  (∀ n d : Int, HashIs n d (hashAlgorithm n d)) ∧
  (∀ n d r r' : Int, HashIs n d r → HashIs n d r' → r = r')

theorem modInv_emod (d : Int) :
    modInv d hashModulus = modInv ((d % hashModulus).toNat : Int) hashModulus := by
  have h0 := Int.emod_nonneg d (show (hashModulus : Int) ≠ 0 by decide)
  simp only [modInv, Int.toNat_of_nonneg h0, Int.emod_emod]

theorem gcd_emod (d : Int) : Nat.gcd (d % hashModulus).toNat hashModulus = Int.gcd d hashModulus := by
  have h0 := Int.emod_nonneg d (show (hashModulus : Int) ≠ 0 by decide)
  have h1 : Int.gcd (d % hashModulus) hashModulus = Int.gcd d hashModulus := by
    rw [Int.emod_def, Int.gcd_sub_mul_left_left]
  rw [← h1, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg h0]

theorem modInv_none (d : Int) (hd : Int.gcd d hashModulus ≠ 1) : modInv d hashModulus = none := by
  have hP : (0 : Int) < hashModulus := by decide
  have hm0 := Int.emod_nonneg d (show (hashModulus : Int) ≠ 0 by decide)
  have hm1 := Int.emod_lt_of_pos d hP
  obtain ⟨h1, _⟩ := egcd_spec (hashModulus + 1) (d % hashModulus) hashModulus hm0 (by omega) (by omega)
  rw [Int.emod_def, Int.gcd_sub_mul_left_left, ← Int.emod_def] at h1
  unfold modInv
  simp only [h1]
  rw [ite_eq_right (by omega)]

theorem hashIs_hashAlgorithm (n d : Int) : HashIs n d (hashAlgorithm n d) := by
  have hPe : (2 ^ 61 - 1 : Int) = (hashModulus : Int) := by decide
  unfold HashIs
  rw [hPe]
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · obtain ⟨x, hx, hxP, hxi⟩ := modInv_spec (d % hashModulus).toNat (by rw [gcd_emod]; exact hg)
    rw [← modInv_emod] at hx
    have h0 := Int.emod_nonneg d (show (hashModulus : Int) ≠ 0 by decide)
    have hv : intHash (intHash n.natAbs * x) = (((n.natAbs % hashModulus) * x % hashModulus : Nat) : Int) := by
      rw [intHash_nat, ← Int.natCast_mul, intHash_nat]
    have hxi' : (d * x) % (hashModulus : Int) = 1 := by
      have := congrArg (fun k : Nat => (k : Int)) hxi
      simp only [Int.natCast_emod, Int.natCast_mul, Int.toNat_of_nonneg h0, Int.natCast_one] at this
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod] at this
      exact this
    generalize hh : (((n.natAbs % hashModulus) * x % hashModulus : Nat) : Int) = h at hv
    refine ⟨h, by omega, ?_, ?_, ?_⟩
    · rw [← hh]; exact Int.ofNat_lt.mpr (Nat.mod_lt _ (by decide))
    · rw [← hh]
      simp only [Int.natCast_emod, Int.natCast_mul]
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_assoc, Int.mul_comm (x : Int) d,
        Int.mul_emod, hxi', Int.mul_one, Int.emod_emod, Int.emod_emod]
    · simp only [hashAlgorithm, hx, hv]
      by_cases hn : 0 ≤ n
      · have : ¬ h = -1 := by omega
        simp [hn, this]
      · simp only [ge_iff_le, hn, ↓reduceIte]
        by_cases h1 : h = 1
        · simp [h1]
        · rw [ite_eq_right (by omega), ite_eq_right h1]
  · simp only [hashAlgorithm, modInv_none d hg, hashInf]
    by_cases hn : 0 ≤ n <;> simp [hn]

theorem hashAlgorithmExact_proven : HashAlgorithmExact := by
  refine ⟨hashIs_hashAlgorithm, fun n d r r' h h' => ?_⟩
  by_cases hg : Int.gcd d (2 ^ 61 - 1) = 1
  · obtain ⟨a, a0, a1, a2, a3⟩ := h.1 hg
    obtain ⟨b, b0, b1, b2, b3⟩ := h'.1 hg
    have hd : (2 ^ 61 - 1 : Int) ∣ d * (a - b) := by
      have := Int.emod_emod_of_dvd
      have e : (a * d - b * d) % (2 ^ 61 - 1) = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by rw [a2, b2])
      have := Int.dvd_of_emod_eq_zero e
      rw [show d * (a - b) = a * d - b * d by grind]; exact this
    have := dvd_of_dvd_mul_coprime (gcd_one_comm hg) hd
    obtain ⟨k, hk⟩ := this
    have : a = b := by omega
    subst this
    rw [a3, b3]
  · rw [h.2 hg, h'.2 hg]

namespace Obj

/-- `hash(self)` for a Fraction whose slots are the ints `n` and `d`, coprime or not: the value
`HashIs` describes, and nothing changes. -/
def HashBody : Prop :=
  ∀ (i : Nat) (o : FObj) (w : W) (n d : Int), w.fracs[i]? = some o → o.num = .int n → o.den = .int d →
    ∃ r, hashF i w = .ok (.int r) w ∧ HashIs n d r

theorem hashBody_proven : HashBody := by
  intro i o w n d h hn hd
  exact ⟨_, by simp [hashF, getF, h, hn, hd, bind, EStateM.bind, pure, EStateM.pure], hashIs_hashAlgorithm n d⟩

end Obj

end PyLean.Fractions
