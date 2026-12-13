import PyLean.CoreLibs.EnumDC.EnumMember
import PyLean.CoreLibs.EnumDC.EnumFlagProps

/-!
Whole-body theorems for the helpers and member-level methods of Lib/enum.py modelled in `EnumMember.lean`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

/-! ### `bin` -/

/-- The `L` lowest bits of `r`, most significant first. -/
def lowBitsMSB : Nat → Nat → List Char
  | 0, _ => []
  | L + 1, r => lowBitsMSB L (r / 2) ++ [binDigit (r % 2)]

theorem lowBitsMSB_length (L r : Nat) : (lowBitsMSB L r).length = L := by
  induction L generalizing r with
  | zero => rfl
  | succ L ih => simp [lowBitsMSB, ih]

theorem binDigits_top (L r : Nat) (h : r < 2 ^ L) : binDigits (2 ^ L + r) = '1' :: lowBitsMSB L r := by
  induction L generalizing r with
  | zero =>
    have : r = 0 := by simp at h; omega
    subst this
    rw [binDigits]; simp [binDigit, lowBitsMSB]
  | succ L ih =>
    rw [binDigits]
    have h2 : ¬ (2 ^ (L + 1) + r < 2) := by
      have := Nat.one_le_two_pow (n := L); rw [Nat.pow_succ]; omega
    simp only [h2, ↓reduceIte]
    have hd : (2 ^ (L + 1) + r) / 2 = 2 ^ L + r / 2 := by rw [Nat.pow_succ]; omega
    have hm : (2 ^ (L + 1) + r) % 2 = r % 2 := by rw [Nat.pow_succ]; omega
    rw [hd, hm, ih (r / 2) (by rw [Nat.pow_succ] at h; omega)]
    simp [lowBitsMSB]

theorem xor_all_ones (w k : Nat) (h : k < 2 ^ w) : k ^^^ (2 ^ w - 1) = 2 ^ w - 1 - k := by
  induction w generalizing k with
  | zero =>
    have : k = 0 := by simp at h; omega
    subst this; rfl
  | succ w ih =>
    have hp : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
    have h1 := Nat.one_le_two_pow (n := w)
    have hx := Nat.div_add_mod (k ^^^ (2 ^ (w + 1) - 1)) 2
    rw [Nat.xor_div_two] at hx
    have hM : (2 ^ (w + 1) - 1) / 2 = 2 ^ w - 1 := by omega
    rw [hM, ih (k / 2) (by omega)] at hx
    have hb : (k ^^^ (2 ^ (w + 1) - 1)) % 2 = 1 - k % 2 := by
      have t := Nat.testBit_xor k (2 ^ (w + 1) - 1) 0
      rw [Nat.testBit_two_pow_sub_one] at t
      simp only [Nat.testBit_zero] at t
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
        rcases Nat.mod_two_eq_zero_or_one (k ^^^ (2 ^ (w + 1) - 1)) with hk' | hk' <;>
        simp only [hk, hk'] at t ⊢ <;> simp at t ⊢
    rw [hb] at hx
    have hk := Nat.div_add_mod k 2
    have : k % 2 < 2 := Nat.mod_lt _ (by omega)
    omega

theorem natAbs_lt_bitLength (n : Nat) : n < 2 ^ bitLength n := by
  unfold bitLength
  split
  · omega
  · exact Nat.lt_log2_self

theorem bitLength_pos_le (n : Nat) (h : n ≠ 0) : 2 ^ (bitLength n - 1) ≤ n := by
  unfold bitLength
  simp only [h, ↓reduceIte, Nat.add_sub_cancel]
  exact Nat.log2_self_le h

/-- For a negative `num` with `|num| < 2^L`, `num % 2^L = num + 2^L`. -/
theorem emod_neg_pow (num : Int) (L : Nat) (h : num < 0) (hlt : num.natAbs < 2 ^ L) :
    num % 2 ^ L = num + 2 ^ L := by
  have hcast : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by simp
  have h1 := Int.add_mul_emod_self_right num 1 (2 ^ L)
  rw [Int.one_mul, Int.emod_eq_of_lt (by omega) (by omega)] at h1
  exact h1.symm

/-- The sign character and the digits of `enum.bin(num)`, before any padding: the `L = num.bit_length()` lowest bits of
the two's complement of `num`, `0` for a non-negative value, `1` otherwise. -/
theorem enumBin_core (num : Int) :
    (if num ≥ 0 then replaceFirst1 (builtinBin (num + 2 ^ intBitLength num))
     else builtinBin (((-num - 1).toNat ^^^ ((2 : Int) ^ intBitLength num - 1 + 2 ^ intBitLength num).toNat : Nat))) =
    ['0', 'b', if num ≥ 0 then '0' else '1'] ++ lowBitsMSB (intBitLength num) (num % 2 ^ intBitLength num).toNat := by
  have hlt := natAbs_lt_bitLength num.natAbs
  unfold intBitLength
  generalize bitLength num.natAbs = L at hlt ⊢
  have hcast : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by simp
  have h1 := Nat.one_le_two_pow (n := L)
  split
  · rename_i h
    have hn : (num + 2 ^ L).natAbs = 2 ^ L + num.toNat := by omega
    have hmod : num % 2 ^ L = num := Int.emod_eq_of_lt h (by omega)
    simp only [builtinBin, show ¬ (num + 2 ^ L < 0) by omega, ↓reduceIte, List.nil_append, hn,
      binDigits_top L num.toNat (by omega), hmod, List.cons_append]
    simp [replaceFirst1]
  · rename_i h
    have hw : ((2 : Int) ^ L - 1 + 2 ^ L).toNat = 2 ^ (L + 1) - 1 := by
      have hp : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
      omega
    have hp : 2 ^ (L + 1) = 2 ^ L * 2 := Nat.pow_succ 2 L
    rw [hw, xor_all_ones (L + 1) _ (by omega)]
    have hmod := emod_neg_pow num L (by omega) hlt
    have hv : 2 ^ (L + 1) - 1 - (-num - 1).toNat = 2 ^ L + (num % 2 ^ L).toNat := by
      rw [hmod]; omega
    have hm2 : (num % 2 ^ L).toNat < 2 ^ L := by rw [hmod]; omega
    simp only [builtinBin, hv, show ¬ ((((2 ^ L + (num % 2 ^ L).toNat : Nat)) : Int) < 0) by omega, ↓reduceIte,
      List.nil_append, Int.natAbs_natCast, binDigits_top L _ hm2]
    simp

/-- `enum.bin(num, max_bits)`, every outcome, for every `int` `num` (negative and huge included) and every
`max_bits`: the text is `'0b'`, the sign bit (`0` for a non-negative value, `1` otherwise), a space, and the
`L = num.bit_length()` lowest bits of the two's complement of `num` (`num % 2**L`), most significant first, so that
the sign bit and the digits read as an `(L + 1)`-bit two's complement number give back `num`. An `int` `max_bits`
larger than `L` pads on the left with copies of the sign bit to `max_bits` digits, a smaller one changes nothing; one
past `sys.maxsize` (when it pads) is the `OverflowError` of the repeat count (its message depends on whether the
interpreter has specialized the `*`, `~`). For another `max_bits`, `L < max_bits` runs first: its exception goes out, a
false answer is the unpadded text, a true one the `TypeError` of `str * float`. An exception of `__index__` goes out. -/
def BinExact : Prop :=
  (∀ num : Int,
    let L := intBitLength num
    let sign : Char := if num ≥ 0 then '0' else '1'
    let digits := lowBitsMSB L (num % 2 ^ L).toNat
    enumBin (.ok num) none = .ok (String.ofList (['0', 'b', sign, ' '] ++ digits)) ∧
    (∀ m : Int, m ≤ 2 ^ 63 - 1 → enumBin (.ok num) (some (.int m)) =
      .ok (String.ofList (['0', 'b', sign, ' '] ++ List.replicate (m.toNat - L) sign ++ digits))) ∧
    (∀ m : Int, (L : Int) < m → m > 2 ^ 63 - 1 → enumBin (.ok num) (some (.int m)) =
      .error (.overflowError "~cannot fit 'int' into an index-sized integer")) ∧
    (∀ (lt : Nat → Py Bool) (tn : String), enumBin (.ok num) (some (.other lt tn)) =
      match lt L with
      | .error e => .error e
      | .ok true => .error (.typeError s!"can't multiply sequence by non-int of type '{tn}'")
      | .ok false => .ok (String.ofList (['0', 'b', sign, ' '] ++ digits))) ∧
    digits.length = L ∧
    (if num ≥ 0 then (0 : Int) else -(2 : Int) ^ L) + ((num % 2 ^ L).toNat : Int) = num) ∧
  (∀ (e : PyExc) (mb : Option MaxBits), enumBin (.error e) mb = .error e)

theorem binExact_proven : BinExact := by
  refine ⟨fun num => ?_, fun e mb => rfl⟩
  intro L sign digits
  have hc := enumBin_core num
  have hlen : digits.length = L := lowBitsMSB_length _ _
  refine ⟨?_, fun m hm => ?_, fun m hL hm => ?_, fun lt tn => ?_, hlen, ?_⟩
  · simp only [enumBin, bind, Except.bind, pure, Except.pure]
    rw [hc]; simp [sign, digits, L]
  · simp only [enumBin, bind, Except.bind, pure, Except.pure]
    rw [hc]
    simp only [List.take, List.drop, List.cons_append, List.nil_append, List.getLastD]
    have hlen' : (lowBitsMSB (intBitLength num) (num % 2 ^ intBitLength num).toNat).length = L := hlen
    rw [hlen']
    by_cases h : (L : Int) < m
    · simp only [h, ↓reduceIte, show ¬ (m > 2 ^ 63 - 1) by omega]
      simp only [List.length_append, List.length_replicate, hlen']
      have : m.toNat + L - m.toNat = L := by omega
      rw [this, List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
      simp [sign, digits, L]
    · simp only [h, ↓reduceIte, show m.toNat - L = 0 by omega, List.replicate_zero]
      simp [sign, digits, L]
  · simp only [enumBin, bind, Except.bind, pure, Except.pure]
    rw [hc]
    simp only [List.take, List.drop, List.cons_append, List.nil_append]
    rw [show (lowBitsMSB (intBitLength num) (num % 2 ^ intBitLength num).toNat).length = L from hlen]
    simp [hL, show (9223372036854775807 : Int) < m by omega]
  · simp only [enumBin, bind, Except.bind, pure, Except.pure]
    rw [hc]
    simp only [List.take, List.drop, List.cons_append, List.nil_append]
    rw [show (lowBitsMSB (intBitLength num) (num % 2 ^ intBitLength num).toNat).length = L from hlen]
    cases h : lt L with
    | error e => simp [h]
    | ok b => cases b <;> simp [h, sign, digits, L]
  · have hlt := natAbs_lt_bitLength num.natAbs
    show (if num ≥ 0 then (0 : Int) else -(2 : Int) ^ intBitLength num) +
      ((num % 2 ^ intBitLength num).toNat : Int) = num
    unfold intBitLength
    generalize bitLength num.natAbs = L at hlt ⊢
    have hcast : ((2 ^ L : Nat) : Int) = (2 : Int) ^ L := by simp
    split
    · rename_i h
      rw [Int.emod_eq_of_lt h (by omega)]; omega
    · rename_i h
      rw [emod_neg_pow num L (by omega) hlt]; omega

/-! ### `_high_bit` -/

/-- `_high_bit(value)`: for an `int`, `bit_length() - 1` of its absolute value: `-1` for `0`, and for `value ≠ 0` the
`r` with `2**r ≤ |value| < 2**(r+1)`. The docstring's "-1 if value is zero or negative" holds for zero only: a negative
value gives the high bit of its absolute value (`_high_bit(-5) == 2`); enum.py calls it on `Flag` values and
`CONTINUOUS` bounds. Any other object: its `bit_length()` minus one, or what that raises. -/
def HighBitExact : Prop :=
  highBitOf (.int 0) = .ok (-1) ∧
  (∀ n : Int, n ≠ 0 → ∃ r : Nat, highBitOf (.int n) = .ok r ∧ 2 ^ r ≤ n.natAbs ∧ n.natAbs < 2 ^ (r + 1)) ∧
  (∀ n : Int, highBitOf (.int (-n)) = highBitOf (.int n)) ∧
  (∀ (b : Int), highBitOf (.obj (.ok b)) = .ok (b - 1)) ∧
  (∀ e : PyExc, highBitOf (.obj (.error e)) = .error e)

theorem highBitExact_proven : HighBitExact := by
  refine ⟨rfl, fun n hn => ?_, fun n => ?_, fun b => rfl, fun e => rfl⟩
  · refine ⟨bitLength n.natAbs - 1, ?_, ?_, ?_⟩
    · have : bitLength n.natAbs ≠ 0 := by unfold bitLength; simp [Int.natAbs_eq_zero, hn]
      simp only [highBitOf, intBitLength, Except.ok.injEq]; omega
    · exact bitLength_pos_le _ (by simpa using hn)
    · have := natAbs_lt_bitLength n.natAbs
      have : bitLength n.natAbs ≠ 0 := by unfold bitLength; simp [Int.natAbs_eq_zero, hn]
      rwa [Nat.sub_add_cancel (by omega)]
  · simp [highBitOf, intBitLength]

/-! ### `show_flag_values` -/

/-- `show_flag_values(value)`, every outcome: for a non-negative `int` (an `int` subclass instance, or a member with
such a value) the list of the powers of two of its set bits, each once, lowest first; a negative one is the
`ValueError` naming `repr(value)` (or that `repr`'s exception); any other object runs `value < 0` (exception out), a
true answer is that `ValueError`, then `bool(value)`: false is `[]`, true the `TypeError` of `~value`. -/
def ShowFlagValuesExact : Prop :=
  (∀ (n : Nat) (r : Py String),
    showFlagValues (.int n) = .ok (bitsSpec n) ∧ showFlagValues (.intSub n r) = .ok (bitsSpec n) ∧
    showFlagValues (.member n r) = .ok (bitsSpec n)) ∧
  (∀ n : Int, n < 0 → showFlagValues (.int n) = .error (.valueError s!"{n} is not a positive integer")) ∧
  (∀ (v : Int) (r : Py String), v < 0 →
    showFlagValues (.member v r) = (match r with
      | .ok s => .error (.valueError s!"{s} is not a positive integer")
      | .error e => .error e) ∧
    showFlagValues (.intSub v r) = (match r with
      | .ok s => .error (.valueError s!"{s} is not a positive integer")
      | .error e => .error e)) ∧
  (∀ (lt0 truth : Py Bool) (tn : String) (r : Py String), showFlagValues (.other lt0 truth tn r) =
    match lt0 with
    | .error e => .error e
    | .ok true => (match r with
      | .ok s => .error (.valueError s!"{s} is not a positive integer")
      | .error e => .error e)
    | .ok false => match truth with
      | .error e => .error e
      | .ok false => .ok []
      | .ok true => .error (.typeError s!"bad operand type for unary ~: '{tn}'")) ∧
  (∀ n b, b ∈ bitsSpec n ↔ ∃ i, b = 2 ^ i ∧ n.testBit i = true) ∧
  (∀ n, (bitsSpec n).Pairwise (· < ·))

theorem showFlagValuesExact_proven : ShowFlagValuesExact := by
  refine ⟨fun n r => ?_, fun n h => ?_, fun v r h => ⟨?_, ?_⟩, fun lt0 truth tn r => ?_, mem_bitsSpec, bitsSpec_sorted⟩
  · have hn : ¬ ((n : Int) < 0) := by omega
    simp [showFlagValues, iterBitsLsb, hn, bitsOf_spec]
  · simp only [showFlagValues, iterBitsLsb, h, ↓reduceIte, BitsArg.repr]; rfl
  · cases r <;> simp [showFlagValues, iterBitsLsb, h, BitsArg.repr]
  · cases r <;> simp [showFlagValues, iterBitsLsb, h, BitsArg.repr]
  · rcases lt0 with e | ⟨_ | _⟩ <;> rcases r with e' | s <;> rcases truth with e'' | ⟨_ | _⟩ <;> rfl

/-! ### `_is_private` -/

/-- `_is_private(cls_name, name)` for `str`s: true exactly when `name` is `'_' + cls_name + '__'` followed by at least
one more character, and does not end in `'__'` (a mangled private name, not a dunder-looking one). -/
def IsPrivateExact : Prop :=
  ∀ c n : List Char, isPrivate c n = true ↔
    ∃ rest, n = ['_'] ++ c ++ ['_', '_'] ++ rest ∧ rest ≠ [] ∧ ¬ (['_', '_'] <:+ n)

theorem uu_prefix (l : List Char) : ['_', '_'] <+: l ↔ (l[0]? = some '_' ∧ l[1]? = some '_') := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp [List.cons_prefix_cons]
  · simp [List.cons_prefix_cons, eq_comm]

theorem isPrivateExact_proven : IsPrivateExact := by
  intro c n
  have hsuf : (['_', '_'] <:+ n) ↔ (n.reverse[0]? = some '_' ∧ n.reverse[1]? = some '_') := by
    rw [← List.reverse_prefix]; exact uu_prefix _
  rw [hsuf]
  unfold isPrivate
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨⟨hl, ⟨rest, rfl⟩⟩, hs⟩
    refine ⟨rest, by simp, fun h => by subst h; simp at hl, fun ⟨a, b⟩ => hs.elim (· a) (· b)⟩
  · rintro ⟨rest, rfl, hr, hs⟩
    refine ⟨⟨?_, ⟨rest, by simp⟩⟩, ?_⟩
    · cases rest with
      | nil => contradiction
      | cons => simp
    · by_cases ha : (['_'] ++ c ++ ['_', '_'] ++ rest).reverse[0]? = some '_'
      · exact Or.inr fun hb => hs ⟨ha, hb⟩
      · exact Or.inl ha

end PyLean.CoreLibs.EnumDC
