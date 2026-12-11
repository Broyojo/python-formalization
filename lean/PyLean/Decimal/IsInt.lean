import PyLean.Decimal.LogicalExact

/-!
`Decimal._isinteger` and `Decimal._iseven` (_pydecimal.py:2956-2969), on the coefficient string
`self._int` (`str(co)`, the digits `Nat.toDigits` spells) with Python's negative-index slicing.
-/

namespace PyLean.Decimal

open PyLean

/-- `Decimal._isinteger`, _pydecimal.py:2956-2963: a special is not; an exponent `≥ 0` is;
else `rest = self._int[self._exp:]` (the last `-exp` characters, or the whole string when it is
shorter) must be all `'0'`. -/
def isIntegerD : Dec → Bool
  | .fin _ co e =>
    if 0 ≤ e then true
    else
      let s := Nat.toDigits 10 co
      let rest := s.drop (s.length - (-e).toNat)
      rest == List.replicate rest.length '0'
  | _ => false

/-- The message of `'F' > 0` or `'n' > 0`: `_iseven` compares the exponent string of a special
with `0` (Objects/object.c `do_richcompare`). -/
def strIntGtMsg : String := "'>' not supported between instances of 'str' and 'int'"

/-- `Decimal._iseven`, _pydecimal.py:2965-2969: `not self` (a zero) or `self._exp > 0` is even;
else the character `self._int[-1+self._exp]`, the digit at position `-exp` from the right, an
`IndexError` when the string is too short. A special is truthy, so it reaches `self._exp > 0`
with a str exponent, a `TypeError`. -/
def isEvenD : Dec → Py Bool
  | .fin _ co e =>
    if co = 0 ∨ 0 < e then .ok true
    else
      let s := Nat.toDigits 10 co
      let k := (-e).toNat
      if h : k + 1 ≤ s.length then .ok (s[s.length - (k + 1)]'(by omega) ∈ "02468".toList)
      else .error (.named "IndexError" "string index out of range")
  | _ => .error (.typeError strIntGtMsg)

theorem getElem_digitsRev : ∀ (k x i : Nat) (h : i < k),
    (digitsRev k x)[i]'(by rw [digitsRev_length]; exact h) = Nat.digitChar (x / 10 ^ i % 10)
  | 0, _, _, h => absurd h (by omega)
  | k + 1, x, 0, _ => by simp [digitsRev]
  | k + 1, x, i + 1, h => by
    simp only [digitsRev, List.getElem_cons_succ]
    rw [getElem_digitsRev k (x / 10) i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem take_digitsRev (N k x : Nat) : (digitsRev N x).take k = digitsRev (min k N) x := by
  have h := digitsRev_append (min k N) (N - min k N) x
  rw [show min k N + (N - min k N) = N by omega] at h
  rw [← h, List.take_append]
  have hl := digitsRev_length (min k N) x
  rw [List.take_of_length_le (by omega), hl]
  by_cases hk : k ≤ N
  · rw [show k - min k N = 0 by omega]; simp
  · rw [Nat.min_eq_right (by omega), Nat.sub_self]; simp [digitsRev]

theorem digitChar_zero_iff : ∀ d, d < 10 → (Nat.digitChar d = '0' ↔ d = 0) := by decide

theorem digit_high (x i : Nat) (h : numDigits x ≤ i) : x / 10 ^ i % 10 = 0 := by
  have : x / 10 ^ i = 0 := by
    apply Nat.div_eq_of_lt
    exact Nat.lt_of_lt_of_le (lt_pow_numDigits x) (Nat.pow_le_pow_right (by decide) h)
  rw [this]

/-- `d._isinteger()`: a NaN or an infinity is not an integer; a finite `d` is exactly when its
exponent is `≥ 0` or every digit of the coefficient below the decimal point (the `-exp` lowest)
is `0`: `Decimal('1.00')`, `Decimal('120E-1')`, `Decimal('0E-5')` are, `Decimal('1.10')`,
`Decimal('125E-1')`, `Decimal('5E-3')` are not. -/
def IsIntegerExact : Prop :=
  (∀ neg co e, isIntegerD (.fin neg co e) = true ↔ (0 ≤ e ∨ ∀ i < (-e).toNat, co / 10 ^ i % 10 = 0)) ∧
  (∀ neg, isIntegerD (.inf neg) = false) ∧ (∀ neg sig p, isIntegerD (.nan neg sig p) = false)

theorem isIntegerExact_proven : IsIntegerExact := by
  refine ⟨fun neg co e => ?_, fun _ => rfl, fun _ _ _ => rfl⟩
  by_cases he : 0 ≤ e
  · simp [isIntegerD, he]
  · simp only [isIntegerD, he, if_false, false_or]
    generalize (-e).toNat = k
    have hrev : (List.drop ((Nat.toDigits 10 co).length - k) (Nat.toDigits 10 co)).reverse =
        digitsRev (min k (numDigits co)) co := by
      rw [← List.take_reverse, toDigits_reverse, take_digitsRev]
    generalize hr : List.drop ((Nat.toDigits 10 co).length - k) (Nat.toDigits 10 co) = rest at hrev
    rw [beq_iff_eq, List.eq_replicate_iff]
    simp only [true_and]
    constructor
    · intro hall i hi
      by_cases hN : i < numDigits co
      · have hm : Nat.digitChar (co / 10 ^ i % 10) ∈ rest := by
          rw [← List.mem_reverse, hrev, mem_digitsRev]
          exact ⟨i, by omega, rfl⟩
        exact (digitChar_zero_iff _ (Nat.mod_lt _ (by decide))).1 (hall _ hm)
      · exact digit_high co i (by omega)
    · intro hall c hc
      rw [← List.mem_reverse, hrev, mem_digitsRev] at hc
      obtain ⟨i, hi, rfl⟩ := hc
      rw [hall i (by omega)]
      rfl

theorem digitChar_even : ∀ d, d < 10 → (Nat.digitChar d ∈ "02468".toList ↔ d % 2 = 0) := by decide

/-- `d._iseven()`: a NaN or an infinity raises `TypeError("'>' not supported between instances of
'str' and 'int'")`; a zero or a positive exponent gives `True`; otherwise, with `k = -exp`, the
`k`-th digit from the right decides, `(co // 10**k) % 2 == 0`, and a coefficient of at most `k`
digits raises `IndexError('string index out of range')` (`Decimal('5E-3')`). -/
def IsEvenExact : Prop :=
  (∀ neg, isEvenD (.inf neg) = .error (.typeError strIntGtMsg)) ∧
  (∀ neg sig p, isEvenD (.nan neg sig p) = .error (.typeError strIntGtMsg)) ∧
  (∀ neg e, isEvenD (.fin neg 0 e) = .ok true) ∧
  (∀ neg co e, 0 < e → isEvenD (.fin neg co e) = .ok true) ∧
  (∀ neg co e, co ≠ 0 → e ≤ 0 → (-e).toNat < numDigits co →
    isEvenD (.fin neg co e) = .ok (decide (co / 10 ^ (-e).toNat % 2 = 0))) ∧
  (∀ neg co e, co ≠ 0 → e ≤ 0 → numDigits co ≤ (-e).toNat →
    isEvenD (.fin neg co e) = .error (.named "IndexError" "string index out of range"))

theorem isEvenExact_proven : IsEvenExact := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, fun neg e => by simp [isEvenD],
    fun neg co e he => by simp [isEvenD, he], fun neg co e h0 he hk => ?_, fun neg co e h0 he hk => ?_⟩
  · have hne : ¬ (co = 0 ∨ 0 < e) := by omega
    simp only [isEvenD, hne, if_false]
    have hlen : (Nat.toDigits 10 co).length = numDigits co := rfl
    rw [dif_pos (by omega)]
    congr 1
    have hg : (Nat.toDigits 10 co)[(Nat.toDigits 10 co).length - ((-e).toNat + 1)]'(by omega) =
        (Nat.toDigits 10 co).reverse[(-e).toNat]'(by rw [List.length_reverse]; omega) := by
      rw [List.getElem_reverse]
      congr 1
      omega
    rw [hg]
    have hd : (Nat.toDigits 10 co).reverse[(-e).toNat]'(by rw [List.length_reverse]; omega) =
        Nat.digitChar (co / 10 ^ (-e).toNat % 10) := by
      simp only [toDigits_reverse]
      exact getElem_digitsRev _ _ _ hk
    have hev := digitChar_even _ (Nat.mod_lt (co / 10 ^ (-e).toNat) (by decide : 10 > 0))
    rw [hd, decide_eq_decide, hev]
    omega
  · have hne : ¬ (co = 0 ∨ 0 < e) := by omega
    simp only [isEvenD, hne, if_false]
    have hlen : (Nat.toDigits 10 co).length = numDigits co := rfl
    rw [dif_neg (by omega)]

end PyLean.Decimal
