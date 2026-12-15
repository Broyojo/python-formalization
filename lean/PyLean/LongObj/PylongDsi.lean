import PyLean.LongObj.PylongInt

/-!
`_dec_str_to_int_inner` of `Lib/_pylong.py` is exact: its chopped reciprocal
arithmetic never overshoots the quotient (the `assert lo >= 0` of :315 holds), the
correction steps of :320-331 make every split exact, and with `GUARD >= 3` at most
one correction is ever needed (`_spread` never gets the key 999). Its size estimate
`w` (:353-356), computed in binary64, is always enough bytes.
-/

namespace PyLean.LongObj

open PyLean PyLean.MathInt

/-! ## Decimal lengths -/

theorem decLen_le_iff {n k : Nat} (hk : 0 < k) : (Nat.toDigits 10 n).length ≤ k ↔ n < 10 ^ k :=
  Nat.length_toDigits_le_iff (by decide) hk

theorem decLenGo_eq (n L : Nat) (hL : ∀ k, 0 < k → (n < 10 ^ k ↔ L ≤ k)) :
    ∀ f k, 0 < k → k ≤ L → L ≤ k + f → decLenGo f k n = L
  | 0, k, _, h1, h2 => by simp [decLenGo]; omega
  | f + 1, k, h0, h1, h2 => by
    rw [decLenGo]
    by_cases h : n < 10 ^ k
    · rw [if_pos h]; have := (hL k h0).1 h; omega
    · rw [if_neg h]
      have : k ≠ L := fun e => h ((hL k h0).2 (by omega))
      exact decLenGo_eq n L hL f (k + 1) (by omega) (by omega) (by omega)

theorem ten_pow_le_two_pow (b : Nat) : 10 ^ (b * 1233 / 4096) ≤ 2 ^ b := by
  have h0 : (10 : Nat) ^ 1233 ≤ 2 ^ 4096 := by decide +kernel
  have h1 : 4096 * (b * 1233 / 4096) ≤ 1233 * b := by
    have := Nat.div_mul_le_self (b * 1233) 4096
    rw [Nat.mul_comm] at this; rw [Nat.mul_comm 1233]; exact this
  have h2 : (10 ^ (b * 1233 / 4096)) ^ 4096 ≤ (2 ^ b) ^ 4096 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm _ 4096, Nat.mul_comm b 4096, Nat.pow_mul 2]
    calc 10 ^ (4096 * (b * 1233 / 4096)) ≤ 10 ^ (1233 * b) := Nat.pow_le_pow_right (by decide) h1
      _ = (10 ^ 1233) ^ b := Nat.pow_mul ..
      _ ≤ (2 ^ 4096) ^ b := Nat.pow_le_pow_left h0 b
  exact (Nat.pow_le_pow_iff_left (by decide)).1 h2

theorem two_pow_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  unfold bitLength
  split
  · subst_vars; decide
  · exact Nat.lt_log2_self

theorem two_pow_bitLength_le {n : Nat} (h : 0 < n) : 2 ^ (bitLength n - 1) ≤ n := by
  unfold bitLength
  rw [if_neg (by omega)]
  simpa using Nat.log2_self_le (by omega)

/-- `decLen` is the length of `Nat.toDigits 10 n`. -/
theorem decLen_eq (n : Nat) : decLen n = (Nat.toDigits 10 n).length := by
  obtain ⟨L, hLd⟩ : ∃ L, (Nat.toDigits 10 n).length = L := ⟨_, rfl⟩
  have hL1 : 0 < L := hLd ▸ Nat.length_toDigits_pos
  have hL : ∀ k, 0 < k → (n < 10 ^ k ↔ L ≤ k) := by
    intro k hk
    constructor
    · intro h
      rw [← hLd]; exact (decLen_le_iff hk).2 h
    · intro h
      have := (decLen_le_iff (n := n) (k := L) hL1).1 (by omega)
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) h)
  rw [hLd]
  unfold decLen
  dsimp only
  have hb := two_pow_bitLength n
  have hk0 : max (bitLength n * 1233 / 4096) 1 ≤ L := by
    by_cases h1 : bitLength n * 1233 / 4096 ≤ 1
    · rw [Nat.max_eq_right h1]; exact hL1
    · rw [Nat.max_eq_left (by omega)]
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp [bitLength] at h1
        · exact h
      have h2 := two_pow_bitLength_le hn
      have h3 := ten_pow_le_two_pow (bitLength n)
      -- 10^(k0 - 1) * 10 ≤ 2^b ≤ 2 n, so 10^(k0 - 1) ≤ n: `k0 - 1 < L`.
      obtain ⟨k, hk⟩ : ∃ k, bitLength n * 1233 / 4096 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      rw [hk, Nat.pow_succ] at h3
      have hb2 : 2 ^ bitLength n = 2 * 2 ^ (bitLength n - 1) := by
        rw [← Nat.pow_succ']; congr 1
        have : bitLength n ≠ 0 := by unfold bitLength; rw [if_neg (by omega)]; omega
        omega
      have h4 : ¬ n < 10 ^ k := by omega
      by_cases hk1 : k = 0
      · omega
      · have := (hL k (by omega))
        have : ¬ L ≤ k := fun h => h4 (this.2 h)
        omega
  have hbL : L ≤ bitLength n + 1 := by
    have : n < 10 ^ (bitLength n + 1) := by
      calc n < 2 ^ bitLength n := hb
        _ ≤ 10 ^ bitLength n := Nat.pow_le_pow_left (by decide) _
        _ ≤ 10 ^ (bitLength n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (hL _ (by omega)).1 this
  exact decLenGo_eq n L hL _ _ (by omega) hk0 (by omega)

theorem decLen_pos (n : Nat) : 0 < decLen n := by rw [decLen_eq]; exact Nat.length_toDigits_pos

theorem lt_ten_pow_decLen (n : Nat) : n < 10 ^ decLen n := by
  rw [decLen_eq]; exact (decLen_le_iff Nat.length_toDigits_pos).1 (Nat.le_refl _)

theorem decLen_le {n k : Nat} (hk : 0 < k) (h : n < 10 ^ k) : decLen n ≤ k := by
  rw [decLen_eq]; exact (decLen_le_iff hk).2 h

theorem ten_pow_decLen_le {n : Nat} (h : 0 < n) : 10 ^ (decLen n - 1) ≤ n := by
  have h1 := decLen_pos n
  by_cases h2 : decLen n = 1
  · rw [h2]; exact h
  · have := decLen_le (n := n) (k := decLen n - 1) (by omega)
    apply Nat.le_of_not_lt
    intro h3
    have := this h3
    omega

/-! ## Chopping -/

/-- What `chopD` keeps and drops: the kept coefficient times `10^d` is at most `x`, the
dropped part is below `10^d`, and when digits are dropped, `10^d * 10^(prec-1) ≤ x`. -/
theorem chop_parts (prec x : Nat) (hp : 0 < prec) :
    (x / 10 ^ (decLen x - prec)) * 10 ^ (decLen x - prec) + x % 10 ^ (decLen x - prec) = x ∧
    (x % 10 ^ (decLen x - prec)) * 10 ^ (prec - 1) ≤ x := by
  refine ⟨Nat.div_add_mod' x _, ?_⟩
  by_cases hd : decLen x - prec = 0
  · rw [hd]; simp [Nat.mod_one]
  · have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h
        have : decLen 0 = 1 := by rw [decLen_eq]; decide
        omega
      · exact h
    have h1 := ten_pow_decLen_le hx
    have h2 : 10 ^ (decLen x - prec) * 10 ^ (prec - 1) = 10 ^ (decLen x - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h3 := Nat.mod_lt x (Nat.pow_pos (n := decLen x - prec) (by decide : 0 < 10))
    calc x % 10 ^ (decLen x - prec) * 10 ^ (prec - 1)
        ≤ 10 ^ (decLen x - prec) * 10 ^ (prec - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt h3)
      _ = 10 ^ (decLen x - 1) := h2
      _ ≤ x := h1

/-! ## The size estimate -/

theorem rne53_bounds (x : Nat) : x ≤ rne53 x + x / 2 ^ 52 ∧ rne53 x ≤ x + x / 2 ^ 52 := by
  unfold rne53
  dsimp only
  split
  · omega
  · rename_i hb
    have hx : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h | h
      · subst h; simp [bitLength] at hb
      · exact h
    have h1 := two_pow_bitLength_le hx
    obtain ⟨s, hs⟩ : ∃ s, bitLength x - 53 = s := ⟨_, rfl⟩
    have hS : 2 ^ s * 2 ^ 52 ≤ x := by
      rw [← Nat.pow_add]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    have hS' : 2 ^ s ≤ x / 2 ^ 52 := (Nat.le_div_iff_mul_le (by decide)).2 hS
    have hq : x >>> s = x / 2 ^ s := Nat.shiftRight_eq_div_pow x s
    have hdm := Nat.div_add_mod x (2 ^ s)
    have hr := Nat.mod_lt x (Nat.pow_pos (n := s) (by decide : 0 < 2))
    simp only [hs, hq]
    obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ s * (x / 2 ^ s) = Y := ⟨_, rfl⟩
    split
    · rw [Nat.shiftLeft_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm, hY]
      omega
    · rw [Nat.shiftLeft_eq, Nat.mul_comm, hY]
      omega

theorem lt_of_bitLength_lt {w k : Nat} (h : bitLength w < k + 1) : w < 2 ^ k :=
  Nat.lt_of_lt_of_le (two_pow_bitLength w) (Nat.pow_le_pow_right (by decide) (by omega))

/-- The linear core: `L * 7195540 ≤ w * 17328587` for the binary64 estimate. -/
theorem byteEstimate_ratio (L : Nat) (h : byteEstimate L < 2 ^ 45) :
    L * 7195540 ≤ byteEstimate L * 17328587 := by
  unfold byteEstimate at h ⊢
  dsimp only at h ⊢
  have h1 := rne53_bounds L
  have h2 := rne53_bounds (rne53 L * 7480317065143153)
  generalize rne53 L = F at h1 h2 h ⊢
  generalize rne53 (F * 7480317065143153) = R at h1 h2 h ⊢
  split at h <;> rename_i hc <;> simp only [hc, if_true, if_false] <;> omega

/-- Combining two convergents: `p₁₃/q₁₃ = (9 p₁₂ + p₁₁)/(9 q₁₂ + q₁₁)`. -/
theorem pow_combine {a b c d U V K : Nat} (h1 : 10 ^ a * 2 ^ K ≤ U * 256 ^ c)
    (h2 : 10 ^ b * 2 ^ K ≤ V * 256 ^ d) (h3 : U ^ 9 * V ≤ 2 ^ (10 * K)) :
    10 ^ (9 * a + b) ≤ 256 ^ (9 * c + d) := by
  have hm := Nat.mul_le_mul (Nat.pow_le_pow_left h1 9) h2
  have eL : (10 ^ a * 2 ^ K) ^ 9 * (10 ^ b * 2 ^ K) = 10 ^ (9 * a + b) * 2 ^ (10 * K) := by
    have e1 : 10 ^ (9 * a + b) = 10 ^ (a * 9) * 10 ^ b := by rw [← Nat.pow_add, Nat.mul_comm]
    have e2 : 2 ^ (10 * K) = 2 ^ (K * 9) * 2 ^ K := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, e1, e2]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have eR : (U * 256 ^ c) ^ 9 * (V * 256 ^ d) = (U ^ 9 * V) * 256 ^ (9 * c + d) := by
    have e1 : 256 ^ (9 * c + d) = 256 ^ (c * 9) * 256 ^ d := by rw [← Nat.pow_add, Nat.mul_comm]
    rw [Nat.mul_pow, ← Nat.pow_mul, e1]
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [eL, eR] at hm
  have h4 := Nat.le_trans hm (Nat.mul_le_mul_right (256 ^ (9 * c + d)) h3)
  rw [Nat.mul_comm (2 ^ (10 * K))] at h4
  exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos (by decide))

/-- `10^17328587 ≤ 256^7195540`: `7195540/17328587` (a convergent of the continued
fraction of `log₂₅₆ 10`) is above it. Checked through the two previous convergents,
whose powers the kernel can evaluate, with 64-bit bounds on their ratios. -/
theorem ten_pow_le_256_pow : (10 : Nat) ^ 17328587 ≤ 256 ^ 7195540 := by
  have h12 : (10 : Nat) ^ 1838395 * 2 ^ 64 ≤ 18446749859560039958 * 256 ^ 763377 := by
    decide +kernel
  have h11 : (10 : Nat) ^ 783032 * 2 ^ 64 ≤ 18446690896985895731 * 256 ^ 325147 := by
    decide +kernel
  have hc : (18446749859560039958 : Nat) ^ 9 * 18446690896985895731 ≤ 2 ^ (10 * 64) := by
    decide +kernel
  have := pow_combine h12 h11 hc
  rw [show 9 * 1838395 + 783032 = 17328587 from rfl, show 9 * 763377 + 325147 = 7195540 from rfl]
    at this
  exact this

/-- `w` bytes always hold a string of `lenS` digits: `10**lenS <= 256**w`, whenever
:361 does not refuse. -/
theorem byteEstimate_bound (L : Nat) (h : bitLength (byteEstimate L) < 46) :
    10 ^ L ≤ 256 ^ byteEstimate L := by
  have hr := byteEstimate_ratio L (lt_of_bitLength_lt h)
  apply (Nat.pow_le_pow_iff_left (n := 17328587) (by decide)).1
  calc (10 ^ L) ^ 17328587 = (10 ^ 17328587) ^ L := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ (256 ^ 7195540) ^ L := Nat.pow_le_pow_left ten_pow_le_256_pow L
    _ = 256 ^ (L * 7195540) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 256 ^ (byteEstimate L * 17328587) := Nat.pow_le_pow_right (by decide) hr
    _ = (256 ^ byteEstimate L) ^ 17328587 := Nat.pow_mul ..

/-! ## Digit strings and bytes -/

theorem bindErr {α β : Type} (e : PyExc) (f : α → Py β) : (Except.error e >>= f) = .error e := rfl

theorem foldl_digits (s : List Nat) : ∀ a : Nat,
    s.foldl (fun acc c => acc * 10 + (c - 48)) a =
      a * 10 ^ s.length + s.foldl (fun acc c => acc * 10 + (c - 48)) 0 := by
  induction s with
  | nil => intro a; simp
  | cons c s ih =>
    intro a
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (a * 10 + (c - 48)), ih (0 * 10 + (c - 48)), Nat.pow_succ]
    grind

theorem decValAux_eq : ∀ (f : Nat) (s : List Nat),
    decValAux f s = s.foldl (fun acc c => acc * 10 + (c - 48)) 0
  | 0, s => rfl
  | f + 1, s => by
    rw [decValAux]
    split
    · rfl
    · dsimp only
      rw [decValAux_eq f, decValAux_eq f]
      conv => rhs; rw [← List.take_append_drop (s.length / 2) s]
      rw [List.foldl_append, foldl_digits (s.drop (s.length / 2))
        (List.foldl (fun acc c => acc * 10 + (c - 48)) 0 (List.take (s.length / 2) s)),
        List.length_drop]

theorem decVal_eq (s : List Nat) : decVal s = s.foldl (fun acc c => acc * 10 + (c - 48)) 0 :=
  decValAux_eq 64 s

theorem digitValue_ascii : ∀ c, c < 58 → 48 ≤ c → digitValue c = c - 48 := by decide +kernel

theorem foldl_hv {s : List Nat} (hs : AsciiDigits s) : ∀ a : Nat,
    s.foldl (fun acc c => acc * 10 + (c - 48)) a = hv 10 a s := by
  induction s with
  | nil => intro a; rfl
  | cons c s ih =>
    intro a
    have hc := hs c (by simp)
    have hne : c ≠ uscore := by unfold uscore; omega
    rw [List.foldl_cons, hv_cons, if_neg hne, digitValue_ascii c (by omega) hc.1]
    exact ih (fun x hx => hs x (by simp [hx])) _

theorem decVal_hv {s : List Nat} (hs : AsciiDigits s) : decVal s = hv 10 0 s := by
  rw [decVal_eq, foldl_hv hs]

theorem foldl_lt {s : List Nat} (hs : AsciiDigits s) : ∀ a : Nat,
    s.foldl (fun acc c => acc * 10 + (c - 48)) a < (a + 1) * 10 ^ s.length := by
  induction s with
  | nil => intro a; simp
  | cons c s ih =>
    intro a
    have hc := hs c (by simp)
    rw [List.foldl_cons, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]
    have h1 := ih (fun x hx => hs x (by simp [hx])) (a * 10 + (c - 48))
    have h2 : a * 10 + (c - 48) + 1 ≤ (a + 1) * 10 := by omega
    exact Nat.lt_of_lt_of_le h1 (by
      calc (a * 10 + (c - 48) + 1) * 10 ^ s.length ≤ ((a + 1) * 10) * 10 ^ s.length :=
            Nat.mul_le_mul_right _ h2
        _ = (a + 1) * 10 ^ s.length * 10 := Nat.mul_right_comm ..)

theorem hv_lt {s : List Nat} (hs : AsciiDigits s) : hv 10 0 s < 10 ^ s.length := by
  rw [← foldl_hv hs]
  simpa using foldl_lt hs 0

theorem length_toBytesBE (w n : Nat) : (toBytesBE w n).length = w := by
  simp [toBytesBE]

theorem fromBytesBE_toBytesBE (n : Nat) : ∀ w, fromBytesBE (toBytesBE w n) = n % 256 ^ w
  | 0 => by simp [toBytesBE, fromBytesBE, Nat.mod_one]
  | w + 1 => by
    have e : toBytesBE (w + 1) n = [n / 256 ^ w % 256] ++ toBytesBE w n := by
      simp [toBytesBE, List.range_succ]
    rw [e, fromBytesBE_append, fromBytesBE_toBytesBE n w, length_toBytesBE, Nat.mod_pow_succ]
    simp only [fromBytesBE, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
    rw [Nat.mul_comm]
    omega

/-! ## The leaf `int(str(n))` -/

/-- `int` of the digits of `v`, at fuel two or more, below the `_decimal` switch: `v`,
or the digit-limit ValueError. -/
theorem leaf_digits (f lim : Nat) (hlim : ValidLimit lim) (v : Nat) (hv2 : decLen v < 2000000) :
    pylongLeaf (f + 2) lim (decDigits v) =
      if limitHit lim (decLen v) 10 then .error (.valueError (limitToIntMsg lim (decLen v)))
      else .ok v := by
  have hb10 : (10 : Nat) = 2 ∨ (10 : Nat) = 8 ∨ (10 : Nat) = 10 ∨ (10 : Nat) = 16 := by omega
  have hl' := isLit_printed (base := 10) (pre := []) false v hb10 (.plain (by decide))
  simp only [Bool.false_eq_true, if_false, List.nil_append] at hl'
  have hT : transformDecimalAndSpace (digitBytes 10 v) = digitBytes 10 v :=
    transform_ascii (fun c hc => digitBytes_ascii hb10 v c hc)
  have hl'' : IsLit 10 (transformDecimalAndSpace (digitBytes 10 v)) false 10 (digitBytes 10 v) := by
    rw [hT]; exact hl'
  have hcnt : cnt (digitBytes 10 v) = decLen v := by rw [cnt_digitBytes hb10, decLen_eq]
  have e := pyLongFromUnicodeObject_lit (pyl := pylongHook (pylongLeaf (f + 1) lim)) (lim := lim)
    (base := 10) (fun _ => hook_ok f lim (digitBytes 10 v)
      (digitPart_of_all _ (digitBytes_spec hb10 _).1 (digitBytes_spec hb10 _).2.1)
      (fun c hc => by have := digitBytes_ascii hb10 _ c hc; omega) (by rw [hcnt]; exact hv2))
    (Or.inr (by decide)) hl'' (by rw [hcnt]; omega)
  rw [hcnt, ten_cast] at e
  have hlv : litValue false 10 (digitBytes 10 v) = v := by
    have := litValue_natAbs 10 hb10 (v : Int)
    have h0 : decide ((v : Int) < 0) = false := by simp
    rw [h0] at this
    simpa using this
  unfold pylongLeaf
  rw [intOfStrF]
  have : (pylongHook fun s => do let v ← intOfStrF (f + 1) lim s 10; return v.toInt) =
      pylongHook (pylongLeaf (f + 1) lim) := rfl
  rw [this, show decDigits v = digitBytes 10 v from rfl, e, hlv]
  split <;> simp [bindOk, bindErr, pureOk, Long.toInt_ofInt]

/-! ## One division step of `inner` -/

theorem intPart_scale (C D E : Nat) (e : Int) (he : e = (D : Int) - (E : Int)) :
    intPart ⟨C, e⟩ = C * 10 ^ D / 10 ^ E := by
  unfold intPart
  dsimp only
  split
  · rename_i h
    have h1 : e.toNat = D - E := by omega
    have h2 : 10 ^ D = 10 ^ (D - E) * 10 ^ E := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, h2, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
  · rename_i h
    have h1 : (-e).toNat = E - D := by omega
    have h2 : 10 ^ E = 10 ^ (E - D) * 10 ^ D := by rw [← Nat.pow_add]; congr 1; omega
    rw [h1, h2, Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]

/-- The error bound of the notes at _pylong.py:607-647, in integers: three truncations,
each losing less than `1/T` of its operand, lose less than `4 n R / T` in all. -/
theorem err_core {n R X T p U V e1 e0 e3 : Nat}
    (hn : n = U + e1) (hR : R = V + e0) (hX : U * V = X + e3)
    (h1 : e1 * T ≤ n) (h2 : e0 * T ≤ 2 * R) (h3 : e3 * T ≤ U * V) (hU : U ≤ n)
    (h4 : 4 * n < p * T) (hR0 : 0 < R) : n * R < X + p * R := by
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp at h4
    · exact h
  have hnR : n * R = U * V + U * e0 + e1 * R := by rw [hn, hR]; grind
  have k1 : e1 * R * T ≤ n * R := by
    rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ h1
  have k2 : U * e0 * T ≤ n * (2 * R) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul hU h2
  have k3 : U * V ≤ n * R := by rw [hnR]; omega
  have k4 : 4 * n * R < p * T * R := Nat.mul_lt_mul_of_pos_right h4 hR0
  have : n * R * T < (X + p * R) * T := by
    have e : n * R * T = X * T + e3 * T + U * e0 * T + e1 * R * T := by rw [hnR, hX]; grind
    have e' : (X + p * R) * T = X * T + p * T * R := by grind
    rw [e, e']
    have : n * (2 * R) = 2 * (n * R) := by grind
    have : 4 * n * R = 4 * (n * R) := by grind
    omega
  exact Nat.lt_of_mul_lt_mul_right this

theorem adjusted_le_of_lt {n k : Nat} (hk : 0 < k) (h : n < 10 ^ k) : adjusted n + 1 ≤ k := by
  have := decLen_le hk h; have := decLen_pos n; unfold adjusted; omega

theorem lt_ten_pow_adjusted (n : Nat) : n < 10 ^ (adjusted n + 1) := by
  have := decLen_pos n
  have h := lt_ten_pow_decLen n
  unfold adjusted
  rwa [Nat.sub_add_cancel (by omega)]

theorem ten_pow_adjusted_le {n : Nat} (h : 0 < n) : 10 ^ adjusted n ≤ n := ten_pow_decLen_le h

/-- The reciprocal of `256**k` kept by the setup loop (:375-383). -/
def recipOf (G k : Nat) : DecFin :=
  (chopD (adjusted (256 ^ k) + G + 1) ⟨390625 ^ k, -8 * (k : Int)⟩).1

/-- `hi0` of :308-311. -/
def hiOf (G n k : Nat) : Nat :=
  let p := 256 ^ k
  let prec := (adjusted n - adjusted p) + G
  let a := chopD prec ⟨n, 0⟩
  let b := chopD prec (recipOf G k)
  intPart (chopD prec ⟨a.1.c * b.1.c, a.1.e + b.1.e⟩).1

theorem p_mul_R (k : Nat) : 256 ^ k * 390625 ^ k = 10 ^ (8 * k) := by
  rw [← Nat.mul_pow, Nat.pow_mul]

/-- The chopped product never exceeds the quotient (`assert lo >= 0`, :315), and with
`GUARD >= 3` it is at most one below it (:320-331 never reach `count = 999`). -/
theorem hiOf_bounds (G n k : Nat) (hG : 1 ≤ G) (hn : n < 256 ^ k * 256 ^ k) :
    hiOf G n k * 256 ^ k ≤ n ∧ (3 ≤ G → n < hiOf G n k * 256 ^ k + 2 * 256 ^ k) := by
  -- Names of the source.
  obtain ⟨p, hp⟩ : ∃ p, 256 ^ k = p := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, 390625 ^ k = R := ⟨_, rfl⟩
  have hpR : p * R = 10 ^ (8 * k) := by rw [← hp, ← hRd, p_mul_R]
  have hp0 : 0 < p := by rw [← hp]; exact Nat.pow_pos (by decide)
  have hR0 : 0 < R := by rw [← hRd]; exact Nat.pow_pos (by decide)
  obtain ⟨P, hP⟩ : ∃ P, adjusted p + G + 1 = P := ⟨_, rfl⟩
  obtain ⟨prec, hprec⟩ : ∃ prec, (adjusted n - adjusted p) + G = prec := ⟨_, rfl⟩
  have hprec1 : 1 ≤ prec := by omega
  -- `n.adjusted() - 2 * p256.adjusted() <= 1`, so `prec <= P` (notes, :683-694).
  have hpP : prec ≤ P := by
    have h1 := lt_ten_pow_adjusted p
    have h2 : n < 10 ^ (2 * (adjusted p + 1)) := by
      rw [Nat.mul_comm, Nat.pow_mul]
      calc n < p * p := hp ▸ hn
        _ ≤ 10 ^ (adjusted p + 1) * 10 ^ (adjusted p + 1) :=
            Nat.mul_le_mul (Nat.le_of_lt h1) (Nat.le_of_lt h1)
        _ = (10 ^ (adjusted p + 1)) ^ 2 := by rw [Nat.pow_two]
    have := adjusted_le_of_lt (by omega) h2
    omega
  -- The four truncations.
  obtain ⟨d0, hd0⟩ : ∃ d0, decLen R - P = d0 := ⟨_, rfl⟩
  obtain ⟨RC, hRC⟩ : ∃ RC, R / 10 ^ d0 = RC := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ d1, decLen n - prec = d1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, n / 10 ^ d1 = A := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, decLen RC - prec = d2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, RC / 10 ^ d2 = B := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d3, decLen (A * B) - prec = d3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, A * B / 10 ^ d3 = C := ⟨_, rfl⟩
  have hhi : hiOf G n k = C * 10 ^ (d1 + d0 + d2 + d3) / 10 ^ (8 * k) := by
    unfold hiOf recipOf chopD
    simp only [hp, hRd, hP, hprec, hd0, hRC, hd1, hA, hd2, hB, hd3, hC]
    apply intPart_scale
    push_cast
    omega
  -- What each truncation keeps and drops.
  obtain ⟨c0a, c0b⟩ := chop_parts P R (by omega)
  obtain ⟨c1a, c1b⟩ := chop_parts prec n hprec1
  obtain ⟨c2a, c2b⟩ := chop_parts prec RC hprec1
  obtain ⟨c3a, c3b⟩ := chop_parts prec (A * B) hprec1
  rw [hd0, hRC] at c0a; rw [hd0] at c0b
  rw [hd1, hA] at c1a; rw [hd1] at c1b
  rw [hd2, hB] at c2a; rw [hd2] at c2b
  rw [hd3, hC] at c3a; rw [hd3] at c3b
  obtain ⟨T, hT⟩ : ∃ T, 10 ^ (prec - 1) = T := ⟨_, rfl⟩
  rw [hT] at c1b c2b c3b
  have hTP : T ≤ 10 ^ (P - 1) := hT ▸ Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨X, hX⟩ : ∃ X, C * 10 ^ (d1 + d0 + d2 + d3) = X := ⟨_, rfl⟩
  rw [hX] at hhi
  -- The pieces of `err_core`.
  obtain ⟨Q, hQ⟩ : ∃ Q, 10 ^ (d1 + d0 + d2) = Q := ⟨_, rfl⟩
  have eX : X = C * 10 ^ d3 * Q := by
    rw [← hX, ← hQ, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have eU : A * 10 ^ d1 * (B * 10 ^ d2 * 10 ^ d0) = A * B * Q := by
    rw [← hQ, Nat.pow_add, Nat.pow_add]; grind
  have hU : A * 10 ^ d1 ≤ n := by omega
  have hV : B * 10 ^ d2 * 10 ^ d0 ≤ R := by
    calc B * 10 ^ d2 * 10 ^ d0 ≤ RC * 10 ^ d0 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ R := by omega
  have hXle : X ≤ n * R := by
    calc X = C * 10 ^ d3 * Q := eX
      _ ≤ A * B * Q := Nat.mul_le_mul_right _ (by omega)
      _ = A * 10 ^ d1 * (B * 10 ^ d2 * 10 ^ d0) := eU.symm
      _ ≤ n * R := Nat.mul_le_mul hU hV
  have hpR' : 10 ^ (8 * k) = R * p := by rw [← hpR, Nat.mul_comm]
  refine ⟨?_, ?_⟩
  · -- `hi0 * p256 <= n`.
    rw [hhi, hp, hpR']
    have : X / (R * p) ≤ n / p := by
      rw [← Nat.div_div_eq_div_mul]
      apply Nat.div_le_div_right
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm]; exact hXle
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.div_mul_le_self n p)
  · intro hG3
    -- `4 n < p T`.
    have h4 : 4 * n < p * T := by
      have hpa := ten_pow_adjusted_le hp0
      have hna := lt_ten_pow_adjusted n
      by_cases hc : adjusted p ≤ adjusted n
      · have e1 : prec - 1 = (adjusted n - adjusted p) + (G - 1) := by omega
        have h5 : 10 ^ (adjusted n + 2) ≤ p * T := by
          rw [← hT, e1]
          calc 10 ^ (adjusted n + 2)
                = 10 ^ adjusted p * 10 ^ ((adjusted n - adjusted p) + 2) := by
                rw [← Nat.pow_add]; congr 1; omega
            _ ≤ p * 10 ^ ((adjusted n - adjusted p) + (G - 1)) :=
                Nat.mul_le_mul hpa (Nat.pow_le_pow_right (by decide) (by omega))
        have : 10 ^ (adjusted n + 2) = 10 * 10 ^ (adjusted n + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have e1 : prec = G := by omega
        have h100 : 100 ≤ T := by
          rw [← hT, e1]
          exact Nat.le_trans (by decide : 100 ≤ 10 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
        have hnp : n < p := Nat.lt_of_lt_of_le hna
          (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpa)
        have : p * 100 ≤ p * T := Nat.mul_le_mul_left _ h100
        omega
    have hcore : n * R < X + p * R := by
      refine err_core (U := A * 10 ^ d1) (V := B * 10 ^ d2 * 10 ^ d0)
        (e1 := n % 10 ^ d1) (e0 := RC % 10 ^ d2 * 10 ^ d0 + R % 10 ^ d0)
        (e3 := A * B % 10 ^ d3 * Q) (T := T) ?_ ?_ ?_ ?_ ?_ ?_ hU h4 hR0
      · omega
      · have : RC * 10 ^ d0 = B * 10 ^ d2 * 10 ^ d0 + RC % 10 ^ d2 * 10 ^ d0 := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      · rw [eU, eX]
        have : A * B = C * 10 ^ d3 + A * B % 10 ^ d3 := by omega
        conv => lhs; rw [this]
        rw [Nat.add_mul]
      · exact c1b
      · have k1 : RC % 10 ^ d2 * 10 ^ d0 * T ≤ R := by
          rw [Nat.mul_right_comm]
          calc RC % 10 ^ d2 * T * 10 ^ d0 ≤ RC * 10 ^ d0 := Nat.mul_le_mul_right _ c2b
            _ ≤ R := by omega
        have k2 : R % 10 ^ d0 * T ≤ R :=
          Nat.le_trans (Nat.mul_le_mul_left _ hTP) c0b
        rw [Nat.add_mul]; omega
      · rw [eU, Nat.mul_right_comm]
        exact Nat.mul_le_mul_right _ c3b
    -- `n < (hi0 + 2) p`.
    rw [hhi, hp, hpR']
    have hdm := Nat.div_add_mod X (R * p)
    have hml := Nat.mod_lt X (Nat.mul_pos hR0 hp0)
    have h6 : n * R < (X / (R * p) + 2) * p * R := by
      have e : (X / (R * p) + 2) * p * R = R * p * (X / (R * p)) + 2 * (R * p) := by grind
      rw [e]
      have : p * R = R * p := Nat.mul_comm ..
      omega
    have h7 := Nat.lt_of_mul_lt_mul_right h6
    rw [Nat.add_mul] at h7
    omega

/-! ## The recursion of `inner` -/

theorem dsiCorrect_spec {n p hi0 : Nat} (hp : 0 < p) (h1 : hi0 * p ≤ n) :
    (dsiCorrect n p hi0).1 = n / p ∧ (dsiCorrect n p hi0).2.1 = n % p ∧
      (n < hi0 * p + 2 * p → (dsiCorrect n p hi0).2.2 ≤ 1) := by
  have key : ∀ hi lo, lo < p → hi * p + lo = n → n / p = hi ∧ n % p = lo := by
    intro hi lo hlo he
    exact (Nat.div_mod_unique (a := n) (b := p) (c := lo) (d := hi) hp).2
      ⟨by rw [← he]; grind, hlo⟩
  unfold dsiCorrect
  dsimp only
  split
  · rename_i hA
    split
    · rename_i hB
      have hq := Nat.div_add_mod (n - hi0 * p - p) p
      have hr := Nat.mod_lt (n - hi0 * p - p) hp
      obtain ⟨e1, e2⟩ := key (hi0 + 1 + (n - hi0 * p - p) / p) ((n - hi0 * p - p) % p) hr
        (by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; grind)
      refine ⟨e1.symm, e2.symm, fun h => ?_⟩
      omega
    · rename_i hB
      obtain ⟨e1, e2⟩ := key (hi0 + 1) (n - hi0 * p - p) (by omega)
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
      exact ⟨e1.symm, e2.symm, fun _ => Nat.le_refl 1⟩
  · rename_i hA
    obtain ⟨e1, e2⟩ := key hi0 (n - hi0 * p) (by omega) (by omega)
    exact ⟨e1.symm, e2.symm, fun _ => Nat.zero_le 1⟩

theorem sig_cases (trap : DecTraps) (r : Bool) :
    (trap.rounded = true ∧ sigRounded trap r = .error roundedExc) ∨ sigRounded trap r = .ok () := by
  unfold sigRounded
  by_cases h : trap.rounded = true ∧ r = true
  · exact Or.inl ⟨h.1, by rw [if_pos h]; rfl⟩
  · exact Or.inr (by rw [if_neg h]; rfl)

theorem sig_false (r : Bool) : sigRounded ⟨false, i⟩ r = .ok () := by
  unfold sigRounded; simp; rfl

theorem setPrec_ok {p : Nat} (h : p ≤ decMaxPrec) : setPrec p = .ok () := by
  unfold setPrec decMaxPrec at *
  rw [if_neg (by omega), if_neg (by omega)]; rfl

theorem adjusted_lt_256 {n w : Nat} (hw : 0 < w) (h : n < 256 ^ w) : adjusted n + 1 ≤ 3 * w := by
  apply adjusted_le_of_lt (by omega)
  calc n < 256 ^ w := h
    _ ≤ 1000 ^ w := Nat.pow_le_pow_left (by decide) w
    _ = 10 ^ (3 * w) := by rw [Nat.pow_mul]

theorem reach_le {M W x : Nat} (h : Reach M W x) : x ≤ W := by
  induction h with
  | top => exact Nat.le_refl _
  | lo _ _ ih => have := shr1 ‹Nat›; omega
  | hi _ _ ih => omega

/-- What a call of `inner` gives: `w` bytes holding `n`, with `_spread` keys of at most
1 when `GUARD >= 3`; or an exception allowed by `E`. -/
def DsiGood (E : PyExc → Prop) (G w n : Nat) (r : Py (List Nat × List Nat)) : Prop :=
  (∃ bs cs, r = .ok (bs, cs) ∧ bs.length = w ∧ fromBytesBE bs = n ∧ (3 ≤ G → ∀ c ∈ cs, c ≤ 1)) ∨
  (∃ e, r = .error e ∧ E e)

theorem dsiGood_err {E : PyExc → Prop} {G w n : Nat} {e : PyExc} (he : E e) :
    DsiGood E G w n (.error e) := Or.inr ⟨e, rfl, he⟩

theorem dsi_spec {leaf : List Nat → Py Int} {trap : DecTraps} {pairs : PowDict (Nat × DecFin)}
    {G W N : Nat} {E : PyExc → Prop} (hG : 1 ≤ G) (hGW : 3 * W + G ≤ decMaxPrec)
    (hk : ∀ x, Reach 100000 W x → 100000 < x →
      dGet (x - x >>> 1) pairs = some (256 ^ (x - x >>> 1), recipOf G (x - x >>> 1)))
    (hleaf : ∀ v, v ≤ N → v < 256 ^ 100000 → leaf (decDigits v) = .ok (v : Int) ∨
      ∃ e, leaf (decDigits v) = .error e ∧ E e)
    (htrap : trap.rounded = true → 100000 < W → E roundedExc) :
    ∀ f n w, w < f → Reach 100000 W w → n < 256 ^ w → n ≤ N →
      DsiGood E G w n (dsiInner leaf trap pairs G f n w)
  | 0, _, _, h, _, _, _ => by omega
  | f + 1, n, w, hf, hr, hn, hN => by
    rw [dsiInner]
    by_cases hw : w ≤ 100000
    · rw [if_pos hw]
      rcases hleaf n hN (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw)) with
        h | ⟨e, h, he⟩
      · left
        refine ⟨toBytesBE w n, [], ?_, length_toBytesBE w n, ?_, fun _ c hc => by simp at hc⟩
        · simp only [h, bindOk, intToBytes]
          rw [if_neg (by omega), if_pos (by simpa using hn)]
          simp [pureOk, bindOk]
        · rw [fromBytesBE_toBytesBE, Nat.mod_eq_of_lt hn]
      · right; exact ⟨e, by simp only [h, bindErr], he⟩
    · rw [if_neg hw]
      dsimp only
      have hM : 100000 < w := by omega
      have hwW := reach_le hr
      have hsh := shr1 w
      obtain ⟨w1, hw1⟩ : ∃ w1, w >>> 1 = w1 := ⟨_, rfl⟩
      obtain ⟨w2, hw2⟩ : ∃ w2, w - w1 = w2 := ⟨_, rfl⟩
      have hkey := hk w hr hM
      rw [hw1, hw2] at hkey
      rw [hw1, hw2, hkey]
      dsimp only
      have hpos : 0 < 256 ^ w2 := Nat.pow_pos (by decide)
      have hnp : n < 256 ^ w2 * 256 ^ w2 := by
        rw [← Nat.pow_add]
        exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
      -- `ctx.prec = ...` is in range.
      have hprec : setPrec (adjusted n - adjusted (256 ^ w2) + G) = .ok () := by
        apply setPrec_ok
        have := adjusted_lt_256 (by omega) hn
        omega
      rw [hprec]
      simp only [bindOk]
      obtain ⟨hb1, hb2⟩ := hiOf_bounds G n w2 hG hnp
      -- The three signals.
      rcases sig_cases trap (chopD (adjusted n - adjusted (256 ^ w2) + G) ⟨n, 0⟩).2 with ⟨ht, s1⟩ | s1
      · rw [s1, bindErr]; exact dsiGood_err (htrap ht (by omega))
      rw [s1]; simp only [bindOk]
      rcases sig_cases trap (chopD (adjusted n - adjusted (256 ^ w2) + G) (recipOf G w2)).2
        with ⟨ht, s2⟩ | s2
      · rw [s2, bindErr]; exact dsiGood_err (htrap ht (by omega))
      rw [s2]; simp only [bindOk]
      rcases sig_cases trap (chopD (adjusted n - adjusted (256 ^ w2) + G)
          ⟨(chopD (adjusted n - adjusted (256 ^ w2) + G) ⟨n, 0⟩).1.c *
            (chopD (adjusted n - adjusted (256 ^ w2) + G) (recipOf G w2)).1.c,
           (chopD (adjusted n - adjusted (256 ^ w2) + G) ⟨n, 0⟩).1.e +
            (chopD (adjusted n - adjusted (256 ^ w2) + G) (recipOf G w2)).1.e⟩).2 with ⟨ht, s3⟩ | s3
      · rw [s3, bindErr]; exact dsiGood_err (htrap ht (by omega))
      rw [s3]; simp only [bindOk]
      have hhi : intPart (chopD (adjusted n - adjusted (256 ^ w2) + G)
          ⟨(chopD (adjusted n - adjusted (256 ^ w2) + G) ⟨n, 0⟩).1.c *
            (chopD (adjusted n - adjusted (256 ^ w2) + G) (recipOf G w2)).1.c,
           (chopD (adjusted n - adjusted (256 ^ w2) + G) ⟨n, 0⟩).1.e +
            (chopD (adjusted n - adjusted (256 ^ w2) + G) (recipOf G w2)).1.e⟩).1 = hiOf G n w2 := rfl
      rw [hhi, if_neg (by omega)]
      try simp only [pureOk, bindOk]
      obtain ⟨q1, q2, q3⟩ := dsiCorrect_spec hpos hb1
      rw [q1, q2]
      have r1 : Reach 100000 W w1 := hw1 ▸ Reach.lo hr hM
      have r2 : Reach 100000 W w2 := by rw [← hw2, ← hw1]; exact Reach.hi hr hM
      have hw12 : w = w1 + w2 := by omega
      have hlt1 : n / 256 ^ w2 < 256 ^ w1 := by
        apply Nat.div_lt_of_lt_mul
        rw [← Nat.pow_add, Nat.add_comm, ← hw12]; exact hn
      have hlt2 : n % 256 ^ w2 < 256 ^ w2 := Nat.mod_lt _ hpos
      have ih1 := dsi_spec hG hGW hk hleaf htrap f (n / 256 ^ w2) w1 (by omega) r1 hlt1
        (Nat.le_trans (Nat.div_le_self _ _) hN)
      have ih2 := dsi_spec hG hGW hk hleaf htrap f (n % 256 ^ w2) w2 (by omega) r2 hlt2
        (Nat.le_trans (Nat.mod_le _ _) hN)
      rcases ih1 with ⟨bs1, cs1, e1, l1, v1, c1⟩ | ⟨e, e1, he⟩
      · rw [e1]; simp only [bindOk]
        rcases ih2 with ⟨bs2, cs2, e2, l2, v2, c2⟩ | ⟨e, e2, he⟩
        · rw [e2]; simp only [bindOk, pureOk]
          left
          refine ⟨bs1 ++ bs2, (dsiCorrect n (256 ^ w2) (hiOf G n w2)).2.2 :: cs1 ++ cs2, rfl, ?_, ?_, ?_⟩
          · simp [l1, l2]; omega
          · rw [fromBytesBE_append, v1, v2, l2]
            exact Nat.div_add_mod' n _
          · intro h3 c hc
            simp only [List.cons_append, List.mem_cons, List.mem_append] at hc
            rcases hc with rfl | hc | hc
            · exact q3 (hb2 h3)
            · exact c1 h3 c hc
            · exact c2 h3 c hc
        · rw [e2]; exact dsiGood_err he
      · rw [e1]; exact dsiGood_err he

/-! ## The setup loop and the whole function -/

theorem dGet_map {α β : Type} (g : Nat → α → β) (k : Nat) : ∀ d : PowDict α,
    dGet k (d.map (fun kv => (kv.1, g kv.1 kv.2))) = (dGet k d).map (g k)
  | [] => rfl
  | (k', v) :: d => by
    unfold dGet
    simp only [List.map_cons, List.lookup_cons]
    by_cases h : k = k'
    · subst h; simp
    · have h' : (k == k') = false := by simpa using h
      simp only [h']
      exact dGet_map g k d

theorem recip_pow (k : Nat) : Dec.pow recip256 k = ⟨false, 390625 ^ k, -8 * (k : Int)⟩ := by
  simp [Dec.pow, recip256]

/-- The setup loop when nothing it does signals a trapped `Rounded`. -/
theorem dsiSetup_ok {trap : DecTraps} {G : Nat} {rpow : PowDict Dec} :
    ∀ d : PowDict Nat, (trap.rounded = false ∨ d = []) →
      (∀ k v, (k, v) ∈ d → v = 256 ^ k ∧ dGet k rpow = some (Dec.pow recip256 k) ∧
        adjusted v + G + 1 ≤ decMaxPrec) →
      dsiSetup trap G rpow d = .ok (d.map (fun kv => (kv.1, (kv.2, recipOf G kv.1))))
  | [], _, _ => rfl
  | (k, v) :: d, htr, h => by
    have htr' : trap.rounded = false := by
      rcases htr with h | h
      · exact h
      · cases h
    obtain ⟨hv, hl, hp⟩ := h k v (by simp)
    rw [dsiSetup]
    simp only [setPrec_ok hp, bindOk, hl]
    have hs : sigRounded trap (chopD (adjusted v + G + 1) ⟨(Dec.pow recip256 k).coeff,
        (Dec.pow recip256 k).exp⟩).2 = .ok () := by
      unfold sigRounded; rw [if_neg (by simp [htr'])]; rfl
    rw [hs]
    simp only [bindOk]
    rw [dsiSetup_ok d (Or.inl htr') (fun k' v' hm => h k' v' (by simp [hm]))]
    simp only [bindOk, pureOk, List.map_cons, hv, recipOf, recip_pow]

/-- With a trapped `Rounded`, the first reciprocal the setup loop chops raises it. -/
theorem dsiSetup_rounded {trap : DecTraps} {G : Nat} {rpow : PowDict Dec} {k v : Nat}
    {d : PowDict Nat} (htr : trap.rounded = true) (hv : v = 256 ^ k)
    (hl : dGet k rpow = some (Dec.pow recip256 k)) (hp : adjusted v + G + 1 ≤ decMaxPrec)
    (hr : adjusted v + G + 1 < decLen (390625 ^ k)) :
    dsiSetup trap G rpow ((k, v) :: d) = .error roundedExc := by
  rw [dsiSetup]
  simp only [setPrec_ok hp, bindOk, hl]
  have hs : sigRounded trap (chopD (adjusted v + G + 1) ⟨(Dec.pow recip256 k).coeff,
      (Dec.pow recip256 k).exp⟩).2 = .error roundedExc := by
    unfold sigRounded chopD
    rw [if_pos]
    · rfl
    · refine ⟨htr, ?_⟩
      simp only [recip_pow, decide_eq_true_eq]
      omega
  rw [hs]
  rfl

/-- A key of `pow256` at least 50001 has a reciprocal with more digits than the setup
keeps, for every `GUARD <= 100001`: `5**(8k) >= 10**(5k)` against `256**k < 10**(3k)`. -/
theorem setup_rounds {k G : Nat} (hk : 50001 ≤ k) (hG : G ≤ 100001) :
    adjusted (256 ^ k) + G + 1 < decLen (390625 ^ k) := by
  have h1 : adjusted (256 ^ k) + 1 ≤ 3 * k := by
    apply adjusted_le_of_lt (by omega)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have h2 : 5 * k < decLen (390625 ^ k) := by
    have h3 : 10 ^ (5 * k) ≤ 390625 ^ k := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) k
    have h4 := lt_ten_pow_decLen (390625 ^ k)
    exact (Nat.pow_lt_pow_iff_right (by decide)).1 (Nat.lt_of_le_of_lt h3 h4)
  omega

/-! ## Every entry of `compute_powers` is right (not only the ones a lookup finds) -/

theorem cpBuild_keys {α : Type} {mul : α → α → α} {pow : α → Nat → α} {base : α} :
    ∀ (ns : List Nat) (d d' : PowDict α), cpBuild mul pow base ns d = .ok d' →
      d'.map Prod.fst = d.map Prod.fst ++ ns
  | [], d, d', h => by
    simp only [cpBuild, Except.ok.injEq] at h; subst h; simp
  | n :: ns, d, d', h => by
    rw [cpBuild] at h
    dsimp only at h
    have step : ∀ r, cpBuild mul pow base ns (d ++ [(n, r)]) = .ok d' →
        d'.map Prod.fst = d.map Prod.fst ++ n :: ns := by
      intro r hr
      rw [cpBuild_keys ns _ d' hr]
      simp
    split at h
    · exact step _ h
    · split at h
      · split at h
        · split at h
          · exact step _ h
          · cases h
        · exact step _ h
      · exact step _ h

theorem dGet_of_mem_nodup {α : Type} {k : Nat} {v : α} : ∀ {d : PowDict α},
    (d.map Prod.fst).Nodup → (k, v) ∈ d → dGet k d = some v
  | [], _, h => by simp at h
  | (a, w) :: d, hn, h => by
    unfold dGet
    simp only [List.lookup_cons]
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 h with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simp
    · have hk : k ≠ a := by
        rintro rfl
        exact hn.1 ⟨(k, v), h1, rfl⟩
      have : (k == a) = false := by simpa using hk
      simp only [this]
      exact dGet_of_mem_nodup hn.2 h1

theorem computePowers_mem {α : Type} {mul : α → α → α} {pow : α → Nat → α} {base : α}
    (hs : ∀ n, pow base (n + 1) = mul (pow base n) base)
    (hd : ∀ n, pow base (n + n) = mul (pow base n) (pow base n)) (w M : Nat) (needHi : Bool)
    {d : PowDict α} (h : computePowers mul pow base w M needHi = .ok d) :
    ∀ k v, (k, v) ∈ d → v = pow base k ∧ ∃ x, Reach M w x ∧ M < x ∧ k = whichOf needHi x := by
  obtain ⟨d0, e0, hv, hk⟩ := computePowers_spec hs hd w M needHi
  rw [e0] at h
  injection h with h
  subst h
  obtain ⟨need, e1, hn, _, _⟩ := cpWork_result needHi M w
  obtain ⟨extra, e2, hex⟩ := cpExtra_term (M := M) ((need.map (· + 1)).sum + 1) need []
    (by omega) List.nodup_nil
  obtain ⟨keys, hkeys⟩ : ∃ keys, (need.foldr List.insert extra).mergeSort (· ≤ ·) = keys :=
    ⟨_, rfl⟩
  have hperm := List.mergeSort_perm (need.foldr List.insert extra) (· ≤ ·)
  rw [hkeys] at hperm
  have hkn : keys.Nodup := hperm.nodup_iff.2 (nodup_foldr_insert hex need)
  -- The dictionary `computePowers` returns is a filter of one `cpBuild` built from `keys`.
  have hnd : (d0.map Prod.fst).Nodup := by
    unfold computePowers at e0
    simp only [e1, bindOk, e2] at e0
    split at e0
    · cases e0
    · simp only [hkeys] at e0
      cases e3 : cpBuild mul pow base keys [] with
      | error e => rw [e3] at e0; cases e0
      | ok d1 =>
        rw [e3] at e0
        simp only [bindOk] at e0
        have hk1 := cpBuild_keys keys [] d1 e3
        simp only [List.map_nil, List.nil_append] at hk1
        split at e0
        · cases e0
        · split at e0
          · cases e0
          · injection e0 with e0
            subst e0
            have : ((d1.filter (fun kv => decide (kv.1 ∈ need))).map Prod.fst).Sublist
                (d1.map Prod.fst) := List.filter_sublist.map _
            exact (hk1 ▸ this).nodup hkn
  intro k v hm
  have hg := dGet_of_mem_nodup hnd hm
  exact ⟨hv k v hg, (hk k).1 (by rw [hg]; rfl)⟩

/-! ## `_dec_str_to_int_inner` as a whole -/

theorem byteEstimate_zero : byteEstimate 0 = 1 := by decide +kernel

theorem whichOf_true (x : Nat) : whichOf true x = x - x >>> 1 := by simp [whichOf]

/-- `pow256` as `compute_powers` returns it (:366): the powers `256**k` for exactly the
keys the recursion asks for, each key above 50000 and at most `w`. -/
theorem pow256_facts (w : Nat) : ∃ d, computePowersNat w 256 100000 true = .ok d ∧
    (∀ k v, (k, v) ∈ d → v = 256 ^ k ∧ ∃ x, Reach 100000 w x ∧ 100000 < x ∧ k = x - x >>> 1) ∧
    (∀ x, Reach 100000 w x → 100000 < x → dGet (x - x >>> 1) d = some (256 ^ (x - x >>> 1))) ∧
    (w ≤ 100000 → d = []) ∧ (100000 < w → d ≠ []) := by
  obtain ⟨d, e, hv, hk⟩ := computePowersNat_spec w 256 100000 true
  have hm := computePowers_mem (mul := (· * ·)) (pow := (· ^ ·)) (base := 256)
    (fun n => Nat.pow_succ ..) (fun n => Nat.pow_add ..) w 100000 true e
  refine ⟨d, e, fun k v h => ?_, fun x hr hx => ?_, fun hw => ?_, fun hw => ?_⟩
  · obtain ⟨h1, x, hr, hx, hk'⟩ := hm k v h
    exact ⟨h1, x, hr, hx, by rw [hk', whichOf_true]⟩
  · have := dGet_key hv hk hr hx
    simpa [whichOf_true] using this
  · cases d with
    | nil => rfl
    | cons kv t =>
      obtain ⟨_, x, hr, hx, _⟩ := hm kv.1 kv.2 (by simp)
      have := reach_le hr
      omega
  · intro h0
    have := (hk (whichOf true w)).2 ⟨w, Reach.top, hw, rfl⟩
    rw [h0] at this
    simp [dGet] at this

/-- `rpow256` (:367): `(1/D256)**k`, exact, for the same keys. -/
theorem rpow_facts (w : Nat) : ∃ rp,
    computePowers Dec.mul Dec.pow recip256 w 100000 true = .ok rp ∧
    ∀ x, Reach 100000 w x → 100000 < x →
      dGet (x - x >>> 1) rp = some (Dec.pow recip256 (x - x >>> 1)) := by
  obtain ⟨d, e, hv, hk⟩ := computePowers_spec (mul := Dec.mul) (pow := Dec.pow)
    (base := recip256) (Dec.pow_succ _) (Dec.pow_add _) w 100000 true
  refine ⟨d, e, fun x hr hx => ?_⟩
  have := dGet_keyG hv hk hr hx
  simpa [whichOf_true] using this

theorem adjusted_pow256 {k : Nat} (hk : 0 < k) : adjusted (256 ^ k) + 1 ≤ 3 * k := by
  apply adjusted_le_of_lt (by omega)
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

/-- The body of `_dec_str_to_int_inner` past the `GUARD` assertion and the size
estimate, with the two dictionaries computed. -/
theorem dsi_prefix (leaf : List Nat → Py Int) (trap : DecTraps) (s : List Nat) {G : Int}
    (hG : 0 < G) (hw : bitLength (byteEstimate s.length) < 46) {d : PowDict Nat}
    {rp : PowDict Dec} (e1 : computePowersNat (byteEstimate s.length) 256 100000 true = .ok d)
    (e2 : computePowers Dec.mul Dec.pow recip256 (byteEstimate s.length) 100000 true = .ok rp) :
    decStrToIntInner leaf trap s G =
      (dsiSetup trap G.toNat rp d >>= fun pairs =>
        if s = [] then
          if trap.invalid then .error conversionSyntaxExc
          else (leaf ("NaN".toList.map Char.toNat) >>= fun v =>
            intToBytes (byteEstimate s.length) v >>= fun b => .ok (fromBytesBE b, []))
        else (dsiInner leaf trap pairs G.toNat (byteEstimate s.length + 1) (decVal s)
          (byteEstimate s.length) >>= fun r => .ok (fromBytesBE r.1, r.2))) := by
  unfold decStrToIntInner decStrW
  have h1 : ¬ ¬ G > 0 := fun h => h hG
  have h2 : ¬ bitLength (byteEstimate s.length) ≥ 46 := by omega
  simp only [h1, h2, if_false, pureOk, bindOk, e1, e2]
  rfl

theorem limitHit_mono {lim d D : Nat} (h : limitHit lim d 10) (hd : d ≤ D) : limitHit lim D 10 := by
  unfold limitHit at *; omega

theorem decLen_mono {v n : Nat} (h : v ≤ n) : decLen v ≤ decLen n :=
  decLen_le (decLen_pos n) (Nat.lt_of_le_of_lt h (lt_ten_pow_decLen n))

theorem nan_leaf (f lim : Nat) : pylongLeaf (f + 2) lim ("NaN".toList.map Char.toNat) =
    .error (.valueError "invalid literal for int() with base 10: 'NaN'") := by
  rfl

/-- The leaf error of `int(str(n))` below the `_decimal` switch: the digit limit. -/
def LeafLimitErr (lim N : Nat) (e : PyExc) : Prop :=
  ∃ dd, limitHit lim dd 10 ∧ dd ≤ decLen N ∧ e = .valueError (limitToIntMsg lim dd)

theorem leaf_cases {f lim : Nat} (hlim : ValidLimit lim) {N v : Nat} (hv : v ≤ N)
    (hv2 : v < 256 ^ 100000) :
    pylongLeaf (f + 2) lim (decDigits v) = .ok (v : Int) ∨
      ∃ e, pylongLeaf (f + 2) lim (decDigits v) = .error e ∧ LeafLimitErr lim N e := by
  have hd : decLen v < 2000000 := by
    have : decLen v ≤ 300000 := decLen_le (by decide) (Nat.lt_of_lt_of_le hv2 (by
      rw [show 300000 = 3 * 100000 from rfl, Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _))
    omega
  rw [leaf_digits f lim hlim v hd]
  split
  · rename_i h
    exact Or.inr ⟨_, rfl, decLen v, h, decLen_mono hv, rfl⟩
  · exact Or.inl rfl

/-- The setup loop's result when it raises nothing, and what `inner` reads from it. -/
theorem setup_pairs {w G : Nat} {d : PowDict Nat} {rp : PowDict Dec} (trap : DecTraps)
    (hG : G + 3 * w ≤ decMaxPrec)
    (hm : ∀ k v, (k, v) ∈ d → v = 256 ^ k ∧ ∃ x, Reach 100000 w x ∧ 100000 < x ∧ k = x - x >>> 1)
    (hl : ∀ x, Reach 100000 w x → 100000 < x → dGet (x - x >>> 1) d = some (256 ^ (x - x >>> 1)))
    (hr : ∀ x, Reach 100000 w x → 100000 < x →
      dGet (x - x >>> 1) rp = some (Dec.pow recip256 (x - x >>> 1)))
    (htr : trap.rounded = false ∨ d = []) :
    dsiSetup trap G rp d = .ok (d.map (fun kv => (kv.1, (kv.2, recipOf G kv.1)))) ∧
    ∀ x, Reach 100000 w x → 100000 < x →
      dGet (x - x >>> 1) (d.map (fun kv => (kv.1, (kv.2, recipOf G kv.1)))) =
        some (256 ^ (x - x >>> 1), recipOf G (x - x >>> 1)) := by
  refine ⟨dsiSetup_ok d htr (fun k v h => ?_), fun x hx hM => ?_⟩
  · obtain ⟨hv, x, hx, hM, rfl⟩ := hm k v h
    have := reach_le hx
    have hsh := shr1 x
    refine ⟨hv, hr x hx hM, ?_⟩
    have := adjusted_pow256 (k := x - x >>> 1) (by omega)
    rw [hv]; omega
  · rw [dGet_map (fun k v => (v, recipOf G k)), hl x hx hM]
    rfl

/-- `_dec_str_to_int_inner(s, GUARD=G)` on every string of ASCII digits (what
`int_from_string` passes it), for every `GUARD`, with `int(str(n))` at any valid
`int_max_str_digits`, and with the `Rounded` trap of `_unbounded_dec_context` set or
not:

* `GUARD <= 0`: the `AssertionError` of :281.
* a size estimate of 46 bits or more: the `ValueError` of :361-363.
* `s == ''`: `Decimal('')` raises `InvalidOperation`, or with that trap off is a NaN
  whose `int(str(...))` raises `ValueError`.
* otherwise (with `GUARD + 3 * w <= MAX_PREC`, so every `ctx.prec` set is valid):
  - with a trapped `Rounded`, more than one leaf and `GUARD <= 100001`, the first
    chopped reciprocal raises `Rounded`;
  - else the result is `int(s)`, unless a leaf exceeds the digit limit, which can only
    happen when `int(s)` has more digits than the limit; with a single leaf that limit
    error is exactly the one of `int(str(int(s)))`. With `GUARD >= 3` every `_spread`
    key is 0 or 1 (`count = 999` is unreachable, as the comment at :325-328 says). -/
def DecStrToIntExact : Prop :=
  ∀ (f lim : Nat), ValidLimit lim → ∀ (trap : DecTraps) (s : List Nat) (G : Int), AsciiDigits s →
    let r := decStrToIntInner (pylongLeaf (f + 2) lim) trap s G
    let w := byteEstimate s.length
    let n := hv 10 0 s
    (G ≤ 0 → r = .error (.assertionError "")) ∧
    (0 < G → 46 ≤ bitLength w →
      r = .error (.valueError s!"cannot convert string of len {s.length} to int")) ∧
    (0 < G → s = [] → r = .error (if trap.invalid then conversionSyntaxExc
      else .valueError "invalid literal for int() with base 10: 'NaN'")) ∧
    (0 < G → s ≠ [] → bitLength w < 46 → G.toNat + 3 * w ≤ decMaxPrec →
      (trap.rounded = true → 100000 < w → G ≤ 100001 → r = .error roundedExc) ∧
      ((trap.rounded = false ∨ w ≤ 100000) →
        ((∃ cs, r = .ok (n, cs) ∧ (3 ≤ G → ∀ c ∈ cs, c ≤ 1)) ∨
          ∃ e, r = .error e ∧ LeafLimitErr lim n e) ∧
        (¬ limitHit lim (decLen n) 10 → ∃ cs, r = .ok (n, cs) ∧ (3 ≤ G → ∀ c ∈ cs, c ≤ 1)) ∧
        (w ≤ 100000 → limitHit lim (decLen n) 10 →
          r = .error (.valueError (limitToIntMsg lim (decLen n))))))

theorem decStrToIntExact_proven : DecStrToIntExact := by
  intro f lim hlim trap s G hs
  dsimp only
  refine ⟨fun hG => ?_, fun hG hw => ?_, fun hG he => ?_, fun hG hne hw hGw => ?_⟩
  · unfold decStrToIntInner
    rw [if_pos (by omega)]
    rfl
  · unfold decStrToIntInner decStrW
    have h1 : ¬ ¬ G > 0 := fun h => h hG
    simp only [h1, if_false, if_pos hw]
    rfl
  · subst he
    obtain ⟨d, e1, _, _, hd0, _⟩ := pow256_facts (byteEstimate ([] : List Nat).length)
    obtain ⟨rp, e2, _⟩ := rpow_facts (byteEstimate ([] : List Nat).length)
    have hw : bitLength (byteEstimate ([] : List Nat).length) < 46 := by
      simp only [List.length_nil, byteEstimate_zero]; decide
    rw [dsi_prefix _ trap [] hG hw e1 e2, hd0 (by simp only [List.length_nil, byteEstimate_zero]; omega)]
    simp only [dsiSetup, pureOk, bindOk, if_true]
    cases trap.invalid
    · simp only [Bool.false_eq_true, if_false, nan_leaf, bindErr]
    · rfl
  · obtain ⟨d, e1, hm, hl, hd0, hd1⟩ := pow256_facts (byteEstimate s.length)
    obtain ⟨rp, e2, hr⟩ := rpow_facts (byteEstimate s.length)
    have hpre := dsi_prefix (pylongLeaf (f + 2) lim) trap s hG hw e1 e2
    rw [hpre]
    have hbound := byteEstimate_bound s.length hw
    generalize hwd : byteEstimate s.length = w at e1 e2 hm hl hd0 hd1 hr hw hGw hbound ⊢
    have hGn : (G.toNat : Int) = G := Int.toNat_of_nonneg (by omega)
    refine ⟨fun htr hW hG1 => ?_, fun htr => ?_⟩
    · -- The first entry of `pow256` raises `Rounded`.
      cases d with
      | nil => exact absurd rfl (hd1 hW)
      | cons kv t =>
        obtain ⟨k, v⟩ := kv
        obtain ⟨hv, x, hx, hM, hk⟩ := hm k v (by simp)
        subst hk
        have := reach_le hx
        have hsh := shr1 x
        have hp := adjusted_pow256 (k := x - x >>> 1) (by omega)
        rw [dsiSetup_rounded htr hv (hr x hx hM) (by rw [hv]; omega)
          (by rw [hv]; exact setup_rounds (by omega) (by omega))]
        rfl
    · have htr' : trap.rounded = false ∨ d = [] := by
        rcases htr with h | h
        · exact Or.inl h
        · exact Or.inr (hd0 h)
      obtain ⟨es, hk⟩ := setup_pairs (G := G.toNat) trap (by omega) hm hl hr htr'
      rw [es]
      simp only [bindOk, if_neg hne]
      have hn : decVal s = hv 10 0 s := decVal_hv hs
      have hnw : hv 10 0 s < 256 ^ w := Nat.lt_of_lt_of_le (hv_lt hs) hbound
      have hspec := dsi_spec (leaf := pylongLeaf (f + 2) lim) (trap := trap)
        (G := G.toNat) (W := w) (N := hv 10 0 s) (E := LeafLimitErr lim (hv 10 0 s))
        (by omega) (by omega) hk (fun v h1 h2 => leaf_cases hlim h1 h2)
        (fun ht hW => by
          rcases htr with h | h
          · rw [h] at ht; cases ht
          · omega)
        (w + 1) (hv 10 0 s) w (by omega) Reach.top hnw (Nat.le_refl _)
      rw [hn]
      have hG3 : (3 ≤ G.toNat) ↔ (3 ≤ G) := by omega
      have main : ((∃ cs, (dsiInner (pylongLeaf (f + 2) lim) trap
            (d.map (fun kv => (kv.1, (kv.2, recipOf G.toNat kv.1)))) G.toNat (w + 1)
            (hv 10 0 s) w >>= fun r => Except.ok (fromBytesBE r.1, r.2)) =
              .ok (hv 10 0 s, cs) ∧ (3 ≤ G → ∀ c ∈ cs, c ≤ 1)) ∨
          ∃ e, (dsiInner (pylongLeaf (f + 2) lim) trap
            (d.map (fun kv => (kv.1, (kv.2, recipOf G.toNat kv.1)))) G.toNat (w + 1)
            (hv 10 0 s) w >>= fun r => Except.ok (fromBytesBE r.1, r.2)) = .error e ∧
              LeafLimitErr lim (hv 10 0 s) e) := by
        rcases hspec with ⟨bs, cs, e, _, hv', hc⟩ | ⟨e, e', he⟩
        · left
          refine ⟨cs, ?_, fun h3 => hc (hG3.2 h3)⟩
          rw [e]; simp only [bindOk, hv']
        · right
          exact ⟨e, by rw [e']; rfl, he⟩
      refine ⟨main, fun hnl => ?_, fun hW hl' => ?_⟩
      · rcases main with h | ⟨e, _, dd, h1, h2, _⟩
        · exact h
        · exact absurd (limitHit_mono h1 h2) hnl
      · rw [dsiInner, if_pos hW, decDigits, ← decDigits, leaf_digits f lim hlim _ (by
          have : decLen (hv 10 0 s) ≤ 300000 := decLen_le (by decide) (Nat.lt_of_lt_of_le hnw (by
            calc 256 ^ w ≤ 256 ^ 100000 := Nat.pow_le_pow_right (by decide) hW
              _ ≤ 10 ^ 300000 := by
                rw [show 300000 = 3 * 100000 from rfl, Nat.pow_mul]
                exact Nat.pow_le_pow_left (by decide) _))
          omega), if_pos hl']
        rfl

/-! ## `int_from_string` and `str_to_int` -/

/-- `int(s)` on at most 2048 ASCII digits, at any digit limit. -/
theorem leaf_gen {f lim : Nat} {s : List Nat} (hs : AsciiDigits s) (hne : s ≠ [])
    (hlen : s.length ≤ 2048) :
    pylongLeaf (f + 1) lim s = if limitHit lim s.length 10 then
      .error (.valueError (limitToIntMsg lim s.length)) else .ok (hv 10 0 s : Nat) := by
  have hasc : ∀ c ∈ s, c < 128 := fun c hc => by have := hs c hc; omega
  have hdv := dv_of_ascii hs
  have hdp : DigitPart 10 s := digitPart_of_all s hne hdv
  have hl' : IsLit 10 (transformDecimalAndSpace s) false 10 s := by
    rw [transform_ascii hasc]
    exact ⟨[], [], [], [], by simp, fun _ h => by simp at h, fun _ h => by simp at h,
      Or.inl ⟨rfl, rfl⟩, .plain (by decide), hdp⟩
  have hc : cnt s = s.length := cnt_of_digits (b := 10) (by decide) s hdv
  have e := pyLongFromUnicodeObject_lit (pyl := pylongHook (fun s => do
    let v ← intOfStrF f lim s 10
    return v.toInt)) (lim := lim) (u := s) (fun _ h => absurd h (by omega)) (Or.inr (by decide)) hl'
    (by omega)
  rw [hc, ten_cast] at e
  unfold pylongLeaf
  rw [intOfStrF, e]
  split
  · rfl
  · simp only [bindOk, pureOk]
    rw [Long.toInt_ofInt]
    rfl

/-- `_str_to_int_inner` when its leaves may fail: the value, or a leaf's exception. -/
theorem sti_gen {leaf : List Nat → Py Int} {w5 : PowDict Nat} {s : List Nat} {L : Nat}
    {E : PyExc → Prop} (hL : L = s.length) (hs : AsciiDigits s)
    (hleaf : ∀ a b, a < b → b ≤ L → b - a ≤ 2048 →
      leaf (slice s a b) = .ok (hv 10 0 (slice s a b) : Nat) ∨
        ∃ e, leaf (slice s a b) = .error e ∧ E e)
    (hk : ∀ x, Reach 2048 L x → 2048 < x → dGet (x >>> 1) w5 = some (5 ^ (x >>> 1))) :
    ∀ (f a b : Nat), b - a < f → a < b → b ≤ L → Reach 2048 L (b - a) →
      stiInner leaf w5 s f a b = .ok (hv 10 0 (slice s a b) : Nat) ∨
        ∃ e, stiInner leaf w5 s f a b = .error e ∧ E e
  | 0, _, _, h, _, _, _ => by omega
  | f + 1, a, b, h, hab, hb, hr => by
    rw [stiInner]
    by_cases hw : b - a ≤ 2048
    · rw [if_pos hw]
      exact hleaf a b hab hb hw
    · rw [if_neg hw]
      have hM : 2048 < b - a := by omega
      obtain ⟨mid, hmid⟩ : ∃ mid, (a + b + 1) >>> 1 = mid := ⟨_, rfl⟩
      have hm : mid = (a + b + 1) / 2 := by rw [← hmid, shr1]
      have hlow : (b - a) >>> 1 = b - mid := by rw [shr1]; omega
      have hhigh : (b - a) - (b - a) >>> 1 = mid - a := by rw [hlow]; omega
      have r1 : Reach 2048 L (b - mid) := hlow ▸ Reach.lo hr hM
      have r2 : Reach 2048 L (mid - a) := hhigh ▸ Reach.hi hr hM
      have e3 := hk _ hr hM
      rw [hlow] at e3
      rcases sti_gen hL hs hleaf hk f mid b (by omega) (by omega) hb r1 with e1 | ⟨e, e1, he⟩
      · rcases sti_gen hL hs hleaf hk f a mid (by omega) (by omega) (by omega) r2 with
          e2 | ⟨e, e2, he⟩
        · left
          simp only [hmid, e1, e2, bindOk, e3, pureOk]
          congr 1
          have hsl : AsciiDigits (slice s mid b) := fun c hc => hs c (mem_slice hc)
          have hsplit := slice_split s (a := a) (m := mid) (b := b) (by omega) (by omega)
          have hlen := length_slice (s := s) (a := mid) (b := b) (by omega) (by omega)
          have h10 : 10 ^ (b - mid) = 5 ^ (b - mid) * 2 ^ (b - mid) := by rw [← Nat.mul_pow]
          rw [hsplit, hv_digits_append hsl, hlen, h10]
          push_cast
          rw [Int.add_comm, Int.mul_assoc]
        · right
          exact ⟨e, by simp only [hmid, e1, e2, bindOk, bindErr], he⟩
      · right
        exact ⟨e, by simp only [hmid, e1, bindErr], he⟩

/-- A leaf exception of `_str_to_int_inner`: the digit limit, on a slice of at most 2048
digits. -/
def StiLimitErr (lim L : Nat) (e : PyExc) : Prop :=
  ∃ d, d ≤ L ∧ d ≤ 2048 ∧ limitHit lim d 10 ∧ e = .valueError (limitToIntMsg lim d)

theorem strToIntInner_gen (f lim : Nat) {s : List Nat} (hs : AsciiDigits s) (hne : s ≠ []) :
    strToIntInner (pylongLeaf (f + 1) lim) s = .ok (hv 10 0 s : Nat) ∨
      ∃ e, strToIntInner (pylongLeaf (f + 1) lim) s = .error e ∧ StiLimitErr lim s.length e := by
  obtain ⟨d, e, hv', hk⟩ := computePowersNat_spec s.length 5 2048 false
  have hkey : ∀ x, Reach 2048 s.length x → 2048 < x → dGet (x >>> 1) d = some (5 ^ (x >>> 1)) := by
    intro x hr hx
    have := dGet_key hv' hk hr hx
    simpa [whichOf_false] using this
  have hpos : 0 < s.length := List.length_pos_iff.2 hne
  have hleaf : ∀ a b, a < b → b ≤ s.length → b - a ≤ 2048 →
      pylongLeaf (f + 1) lim (slice s a b) = .ok (hv 10 0 (slice s a b) : Nat) ∨
        ∃ e, pylongLeaf (f + 1) lim (slice s a b) = .error e ∧ StiLimitErr lim s.length e := by
    intro a b hab hb hw
    have hl := length_slice (s := s) (Nat.le_of_lt hab) hb
    have hne' : slice s a b ≠ [] := by
      intro h0; rw [h0] at hl; simp at hl; omega
    rw [leaf_gen (fun c hc => hs c (mem_slice hc)) hne' (by omega)]
    split
    · rename_i h
      exact Or.inr ⟨_, rfl, _, by omega, by omega, h, rfl⟩
    · exact Or.inl rfl
  have hsp := sti_gen rfl hs hleaf hkey (s.length + 1) 0 s.length (by omega) hpos
    (Nat.le_refl _) (by simpa using Reach.top)
  have hall : slice s 0 s.length = s := by simp [slice]
  rw [hall] at hsp
  unfold strToIntInner
  simp only [e, bindOk]
  exact hsp

theorem strToIntInner_nil (f lim : Nat) :
    strToIntInner (pylongLeaf (f + 2) lim) [] =
      .error (.valueError "invalid literal for int() with base 10: ''") := by
  obtain ⟨d, e, _, _⟩ := computePowersNat_spec 0 5 2048 false
  unfold strToIntInner
  simp only [List.length_nil, e, bindOk]
  rfl

theorem strToIntInner_small {leaf : List Nat → Py Int} {t : List Nat} (hne : t ≠ [])
    (hl : t.length ≤ 2048) : strToIntInner leaf t = leaf t := by
  obtain ⟨d, e, _, _⟩ := computePowersNat_spec t.length 5 2048 false
  unfold strToIntInner
  simp only [e, bindOk]
  rw [stiInner, if_pos (by omega)]
  simp [slice]

theorem rstripU_digits {l : List Nat} (h : ∀ c ∈ l, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore) :
    rstripU l = l := by
  unfold rstripU
  cases hr : l.reverse with
  | nil => simp [List.reverse_eq_nil_iff.1 hr]
  | cons c t =>
    have hc : c ∈ l := by rw [← List.mem_reverse, hr]; simp
    have hsp : StrSearch.uniSpace c = false := by
      rcases h c hc with h1 | h1
      · exact not_space_of_digit c (by omega) (dv_of_range c (by omega) h1.1 h1.2)
      · subst h1; decide
    rw [List.dropWhile_cons, if_neg (by simp [hsp]), ← hr, List.reverse_reverse]

theorem filter_ascii {l : List Nat} (h : ∀ c ∈ l, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore) :
    AsciiDigits (l.filter (· ≠ uscore)) := by
  intro c hc
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
  exact (h c h1).resolve_right (by simpa using h2)

/-- `int_from_string(s)` on what `PyLong_FromString` passes it (digits and underscores,
then any trailing whitespace; :393-396), with `int(s)` at any valid digit limit,
`_decimal` present or not, and any traps inherited by `_unbounded_dec_context`.
`t` is `s.rstrip().replace('_', '')`.

* `t == ''`: `int('')` raises `ValueError`.
* below two million digits, or without `_decimal`: `_str_to_int_inner`, which gives
  `int(t)` unless a slice of at most 2048 digits exceeds the digit limit; exactly
  `int(t)` when `min(len(t), 2048)` digits are within it, and exactly the limit error
  of `int(t)` when `t` is a single slice over the limit.
* at two million digits or more with `_decimal`: `_dec_str_to_int_inner`, which raises
  `ValueError` when the byte estimate needs 46 bits, `Rounded` when that trap is set,
  and otherwise gives `int(t)` (exactly, when `int(t)` is within the digit limit). -/
def IntFromStringExact : Prop :=
  ∀ (f lim : Nat), ValidLimit lim → ∀ (cdec : Bool) (trap : DecTraps) (s : List Nat),
    (∀ c ∈ rstripU s, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore) →
    let t := (rstripU s).filter (· ≠ uscore)
    let r := intFromString cdec trap (pylongLeaf (f + 2) lim) s
    (t = [] → r = .error (.valueError "invalid literal for int() with base 10: ''")) ∧
    (t ≠ [] → (t.length < 2000000 ∨ cdec = false) →
      (r = .ok (hv 10 0 t : Nat) ∨ ∃ e, r = .error e ∧ StiLimitErr lim t.length e) ∧
      (¬ limitHit lim (min t.length 2048) 10 → r = .ok (hv 10 0 t : Nat)) ∧
      (t.length ≤ 2048 → limitHit lim t.length 10 →
        r = .error (.valueError (limitToIntMsg lim t.length)))) ∧
    (2000000 ≤ t.length → cdec = true →
      (46 ≤ bitLength (byteEstimate t.length) →
        r = .error (.valueError s!"cannot convert string of len {t.length} to int")) ∧
      (bitLength (byteEstimate t.length) < 46 →
        (trap.rounded = true → r = .error roundedExc) ∧
        (trap.rounded = false →
          (r = .ok (hv 10 0 t : Nat) ∨ ∃ e, r = .error e ∧ LeafLimitErr lim (hv 10 0 t) e) ∧
          (¬ limitHit lim (decLen (hv 10 0 t)) 10 → r = .ok (hv 10 0 t : Nat)))))

theorem intFromString_proven : IntFromStringExact := by
  intro f lim hlim cdec trap s hs
  dsimp only
  have ht := filter_ascii hs
  obtain ⟨t, htd⟩ : ∃ t, (rstripU s).filter (· ≠ uscore) = t := ⟨_, rfl⟩
  rw [htd] at ht
  have hr : intFromString cdec trap (pylongLeaf (f + 2) lim) s =
      if t.length ≥ 2000000 ∧ cdec = true then
        (decStrToIntInner (pylongLeaf (f + 2) lim) trap t >>= fun v => .ok (v.1 : Int))
      else strToIntInner (pylongLeaf (f + 2) lim) t := by
    unfold intFromString
    simp only [htd]
    rfl
  rw [hr, htd]
  refine ⟨fun h0 => ?_, fun hne hsm => ?_, fun hbig hc => ?_⟩
  · subst h0
    rw [if_neg (by simp)]
    exact strToIntInner_nil f lim
  · have hn : ¬ (t.length ≥ 2000000 ∧ cdec = true) := by
      rintro ⟨h1, h2⟩
      rcases hsm with h | h
      · omega
      · rw [h] at h2; cases h2
    rw [if_neg hn]
    have hg := strToIntInner_gen (f + 1) lim ht hne
    refine ⟨hg, fun hnl => ?_, fun hl hh => ?_⟩
    · rcases hg with e | ⟨e, _, d, h1, h2, h3, _⟩
      · exact e
      · exact absurd (limitHit_mono h3 (by omega : d ≤ min t.length 2048)) hnl
    · rw [strToIntInner_small hne hl, leaf_gen ht hne hl, if_pos hh]
  · rw [if_pos ⟨hbig, hc⟩]
    have hne : t ≠ [] := by intro h; rw [h] at hbig; simp at hbig
    obtain ⟨_, c2, _, c4⟩ := decStrToIntExact_proven f lim hlim trap t 8 ht
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · rw [c2 (by decide) hw]; rfl
    · have hW : 100000 < byteEstimate t.length := by
        apply Nat.lt_of_not_le
        intro hle
        have hb := byteEstimate_bound t.length hw
        have h3 : 10 ^ t.length ≤ 10 ^ 300000 := Nat.le_trans hb (Nat.le_trans
          (Nat.pow_le_pow_right (by decide) hle) (by
            rw [show 300000 = 3 * 100000 from rfl, Nat.pow_mul]
            exact Nat.pow_le_pow_left (by decide) _))
        have := (Nat.pow_le_pow_iff_right (by decide)).1 h3
        omega
      have hlt := lt_of_bitLength_lt (k := 45) (by omega : bitLength (byteEstimate t.length) < 45 + 1)
      have hGw : (8 : Int).toNat + 3 * byteEstimate t.length ≤ decMaxPrec := by
        have : (2 : Nat) ^ 45 = 35184372088832 := by decide
        have h8 : (8 : Int).toNat = 8 := rfl
        unfold decMaxPrec
        rw [h8]
        omega
      obtain ⟨d1, d2⟩ := c4 (by decide) hne hw hGw
      refine ⟨fun htr => ?_, fun htr => ?_⟩
      · rw [d1 htr hW (by decide)]; rfl
      · obtain ⟨g1, g2, _⟩ := d2 (Or.inl htr)
        refine ⟨?_, fun hnl => ?_⟩
        · rcases g1 with ⟨cs, e, _⟩ | ⟨e, e1, he⟩
          · left; rw [e]; rfl
          · right; exact ⟨e, by rw [e1]; rfl, he⟩
        · obtain ⟨cs, e, _⟩ := g2 hnl
          rw [e]; rfl

theorem dropWhile_ws {p : Nat → Bool} : ∀ (ws x : List Nat), (∀ c ∈ ws, p c = true) →
    (∀ c, x.head? = some c → p c = false) → (ws ++ x).dropWhile p = x
  | [], [], _, _ => rfl
  | [], c :: x, _, hx => by
    rw [List.nil_append, List.dropWhile_cons, if_neg (by simp [hx c rfl])]
  | c :: ws, x, hw, hx => by
    rw [List.cons_append, List.dropWhile_cons, if_pos (hw c (by simp))]
    exact dropWhile_ws ws x (fun c h => hw c (by simp [h])) hx

theorem takeWhile_run {p : Nat → Bool} : ∀ (g rest : List Nat), (∀ c ∈ g, p c = true) →
    (∀ c, rest.head? = some c → p c = false) → (g ++ rest).takeWhile p = g
  | [], [], _, _ => rfl
  | [], c :: rest, _, hr => by
    rw [List.nil_append, List.takeWhile_cons, if_neg (by simp [hr c rfl])]
  | c :: g, rest, hg, hr => by
    rw [List.cons_append, List.takeWhile_cons, if_pos (hg c (by simp))]
    rw [takeWhile_run g rest (fun c h => hg c (by simp [h])) hr]

/-- The pieces `re.match(r'\s*([+-]?)([0-9_]+)\s*', s)` sees in `s`: leading whitespace,
an optional sign, the longest run of digits and underscores, and the rest. -/
structure S2IParts (ws sign g2 rest : List Nat) : Prop where
  hws : ∀ c ∈ ws, StrSearch.uniSpace c = true
  hfirst : ∀ c, (sign ++ g2 ++ rest).head? = some c → StrSearch.uniSpace c = false
  hsign : sign = [] ∨ sign = [43] ∨ sign = [45]
  hnosign : sign = [] → ∀ c, (g2 ++ rest).head? = some c → c ≠ 43 ∧ c ≠ 45
  hdigits : ∀ c ∈ g2, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore
  hstop : ∀ c, rest.head? = some c → ¬ ((48 ≤ c ∧ c ≤ 57) ∨ c = uscore)

theorem strToIntMatch_parts {ws sign g2 rest : List Nat} (h : S2IParts ws sign g2 rest) :
    strToIntMatch (ws ++ sign ++ g2 ++ rest) = if g2 = [] then none else some (sign, g2) := by
  have hd : (ws ++ sign ++ g2 ++ rest).dropWhile (fun c => StrSearch.uniSpace c) =
      sign ++ g2 ++ rest := by
    simp only [List.append_assoc]
    exact dropWhile_ws ws (sign ++ (g2 ++ rest)) h.hws
      (fun c hc => h.hfirst c (by simpa only [List.append_assoc] using hc))
  have ht : (g2 ++ rest).takeWhile (fun c => decide ((48 ≤ c ∧ c ≤ 57) ∨ c = uscore)) = g2 :=
    takeWhile_run g2 rest (fun c hc => by simpa using h.hdigits c hc)
      (fun c hc => by simpa using h.hstop c hc)
  unfold strToIntMatch
  rw [hd]
  rcases h.hsign with rfl | rfl | rfl
  · have hn := h.hnosign rfl
    simp only [List.nil_append]
    cases hgr : g2 ++ rest with
    | nil =>
      have : g2 = [] := (List.append_eq_nil_iff.1 hgr).1
      subst this
      rfl
    | cons c t =>
      obtain ⟨h43, h45⟩ := hn c (by simp [hgr])
      rw [hgr] at ht
      have e : signSplit (c :: t) = ([], c :: t) := by
        unfold signSplit
        split
        · rename_i heq; simp at heq; omega
        · rename_i heq; simp at heq; omega
        · rfl
      simp only [e, ht]
  · simp only [List.cons_append, signSplit, List.nil_append, ht]
  · simp only [List.cons_append, signSplit, List.nil_append, ht]

/-- `_pylong.str_to_int(s)` (:402-411) on a string `s` cut into the pieces its `re.match`
sees (`S2IParts`: leading whitespace, optional sign, the digit/underscore run, the
rest). `re.match` only
anchors at the start, so text after the digit run is ignored. With `t` the digit run
without underscores:

* no digits or underscores after the sign: `ValueError` from :407;
* a run of underscores only: `int('')` raises inside `int_from_string`;
* otherwise the signed value of `t`, under the conditions of `IntFromStringExact`
  (exactly below the `_decimal` switch when the leaves are within the digit limit;
  exactly above it when `Rounded` is not trapped and `int(t)` is within the limit),
  and `Rounded` above the switch when that trap is set. -/
def StrToIntExact : Prop :=
  ∀ (f lim : Nat), ValidLimit lim → ∀ (cdec : Bool) (trap : DecTraps)
    (ws sign g2 rest : List Nat), S2IParts ws sign g2 rest →
    let r := strToInt cdec trap (pylongLeaf (f + 2) lim) (ws ++ sign ++ g2 ++ rest)
    let t := g2.filter (· ≠ uscore)
    let sv : Int := if sign = [45] then -(hv 10 0 t : Int) else hv 10 0 t
    (g2 = [] → r = .error (.valueError "invalid literal for int() with base 10")) ∧
    (g2 ≠ [] → t = [] → r = .error (.valueError "invalid literal for int() with base 10: ''")) ∧
    (t ≠ [] → (t.length < 2000000 ∨ cdec = false) →
      (r = .ok sv ∨ ∃ e, r = .error e ∧ StiLimitErr lim t.length e) ∧
      (¬ limitHit lim (min t.length 2048) 10 → r = .ok sv)) ∧
    (2000000 ≤ t.length → cdec = true → bitLength (byteEstimate t.length) < 46 →
      (trap.rounded = true → r = .error roundedExc) ∧
      (trap.rounded = false → ¬ limitHit lim (decLen (hv 10 0 t)) 10 → r = .ok sv))

theorem strToInt_proven : StrToIntExact := by
  intro f lim hlim cdec trap ws sign g2 rest hp
  dsimp only
  have hm := strToIntMatch_parts hp
  have hrs : rstripU g2 = g2 := rstripU_digits hp.hdigits
  have hI := intFromString_proven f lim hlim cdec trap g2 (by rw [hrs]; exact hp.hdigits)
  simp only [hrs] at hI
  obtain ⟨i1, i2, i3⟩ := hI
  have hsome : g2 ≠ [] → strToInt cdec trap (pylongLeaf (f + 2) lim) (ws ++ sign ++ g2 ++ rest) =
      (intFromString cdec trap (pylongLeaf (f + 2) lim) g2 >>= fun v =>
        .ok (if sign = [45] then -v else v)) := by
    intro hne
    unfold strToInt
    rw [hm, if_neg hne]
    rfl
  refine ⟨fun h0 => ?_, fun hne h0 => ?_, fun hne hsm => ?_, fun hbig hc hw => ?_⟩
  · unfold strToInt
    rw [hm, if_pos h0]
  · have hg : g2 ≠ [] := hne
    rw [hsome hg, i1 h0]
    rfl
  · have hg : g2 ≠ [] := by
      intro h; apply hne; rw [h]; rfl
    obtain ⟨j1, j2, _⟩ := i2 hne hsm
    rw [hsome hg]
    refine ⟨?_, fun hnl => ?_⟩
    · rcases j1 with e | ⟨e, e1, he⟩
      · left; rw [e]; rfl
      · right; exact ⟨e, by rw [e1]; rfl, he⟩
    · rw [j2 hnl]; rfl
  · have hg : g2 ≠ [] := by
      intro h; rw [h] at hbig; simp at hbig
    obtain ⟨_, j2⟩ := i3 hbig hc
    obtain ⟨k1, k2⟩ := j2 hw
    rw [hsome hg]
    refine ⟨fun htr => ?_, fun htr hnl => ?_⟩
    · rw [k1 htr]; rfl
    · rw [(k2 htr).2 hnl]; rfl

/-! ## The registry's statements -/

/-- `_pylong.int_to_decimal(n)` is `Decimal(n)` for every `int` `n`: sign `n < 0`,
coefficient `|n|`, exponent 0 (`Decimal.as_tuple()` is `(n < 0, digits of |n|, 0)`),
through the `compute_powers` split at 200 bits and the recursion of :157-173, for
negative `n` through `-result` (:173-175). -/
def IntToDecimalExact : Prop :=
  ∀ n : Int, intToDecimal n = .ok ⟨decide (n < 0), n.natAbs, 0⟩

theorem intToDecimalExact_proven : IntToDecimalExact := fun n => intToDecimal_spec n

/-- `int_from_string` does not depend on the traps of the decimal context that the
thread importing `_pylong` had (`_unbounded_dec_context` is a copy of it, :133). -/
def PylongTrapIndependent : Prop :=
  ∀ (f lim : Nat), ValidLimit lim → ∀ (trap : DecTraps) (s : List Nat),
    intFromString true trap (pylongLeaf (f + 2) lim) s =
      intFromString true DecTraps.default (pylongLeaf (f + 2) lim) s

theorem byteEstimate_2e6 : bitLength (byteEstimate 2000000) < 46 := by decide +kernel

/-- Counterexample: `'1' * 2_000_000` with `Rounded` trapped raises `decimal.Rounded`;
under the default traps it converts. -/
theorem pylongTrapIndependent_refuted : ¬ PylongTrapIndependent := by
  intro h
  generalize hR : List.replicate 2000000 49 = R
  have hRl : R.length = 2000000 := by rw [← hR, List.length_replicate]
  have hRc : ∀ c ∈ R, c = 49 := fun c hc => by rw [← hR] at hc; exact List.eq_of_mem_replicate hc
  have hd : ∀ c ∈ R, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore := fun c hc => by
    have := hRc c hc; omega
  have hst : rstripU R = R := rstripU_digits hd
  have hf : R.filter (· ≠ uscore) = R := by
    apply List.filter_eq_self.2
    intro c hc
    have := hRc c hc
    simp [this, uscore]
  have hs : ∀ c ∈ rstripU R, (48 ≤ c ∧ c ≤ 57) ∨ c = uscore := by rw [hst]; exact hd
  obtain ⟨_, _, i3⟩ := intFromString_proven 0 0 (Or.inl rfl) true ⟨true, true⟩ R hs
  obtain ⟨_, _, j3⟩ := intFromString_proven 0 0 (Or.inl rfl) true DecTraps.default R hs
  simp only [hst, hf, hRl] at i3 j3
  have hw : bitLength (byteEstimate 2000000) < 46 := byteEstimate_2e6
  have e1 := ((i3 (Nat.le_refl _) trivial).2 hw).1 trivial
  have e2 := (((j3 (Nat.le_refl _) trivial).2 hw).2 (by decide)).2 (by unfold limitHit; omega)
  have := h 0 0 (Or.inl rfl) ⟨true, true⟩ R
  rw [e1, e2] at this
  cases this

end PyLean.LongObj
