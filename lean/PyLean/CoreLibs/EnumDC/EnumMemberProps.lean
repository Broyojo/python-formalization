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

/-! ### `_is_internal_class` -/

/-- `_is_internal_class(cls_name, obj)`: for a class, true exactly when its `__qualname__` is `cls_name.name` or
ends with `.cls_name.name` (the class was defined in the body of a class called `cls_name`, at any nesting); for
anything else `False`, after the exception of the `__class__` lookup `isinstance` makes, if any. -/
def IsInternalClassExact : Prop :=
  (∀ c q n : List Char, ∃ b, isInternalClass c (.cls q n) = .ok b ∧
    (b = true ↔ (q = c ++ ['.'] ++ n ∨ ∃ P, q = P ++ ['.'] ++ c ++ ['.'] ++ n))) ∧
  (∀ (c : List Char) (r : Py Unit), isInternalClass c (.notType r) = r.map (fun _ => false))

theorem isInternalClassExact_proven : IsInternalClassExact := by
  refine ⟨fun c q n => ⟨_, rfl, ?_⟩, fun c r => by cases r <;> rfl⟩
  simp only [Bool.or_eq_true, beq_iff_eq, List.isSuffixOf_iff_suffix]
  constructor
  · rintro (h | ⟨P, hP⟩)
    · exact Or.inl h
    · exact Or.inr ⟨P, by rw [← hP]; simp⟩
  · rintro (h | ⟨P, hP⟩)
    · exact Or.inl h
    · exact Or.inr ⟨P, by rw [hP]; simp⟩

/-! ### Callbacks in `PyS` -/

variable {σ O : Type}

theorem bind_apply {α β : Type} (x : PyS σ α) (f : α → PyS σ β) (s : σ) :
    (x >>= f) s = match x s with
      | .ok a s' => f a s'
      | .error e s' => .error e s' := by
  show EStateM.bind x f s = _
  unfold EStateM.bind
  cases x s <;> rfl

theorem pure_apply {α : Type} (a : α) (s : σ) : (pure a : PyS σ α) s = .ok a s := rfl
theorem get_apply (s : σ) : (get : PyS σ σ) s = .ok s s := rfl
theorem throw_apply {α : Type} (e : PyExc) (s : σ) : (throw e : PyS σ α) s = .error e s := rfl
theorem modify_apply (f : σ → σ) (s : σ) : (modify f : PyS σ Unit) s = .ok () (f s) := rfl

/-! ### `_is_descriptor` -/

/-- `_is_descriptor(obj)`, every outcome, for every object and lookup behaviour: the lookups of `__get__`, `__set__`,
`__delete__` run in that order, each from the state the one before left; the first that succeeds gives `True`; an
`AttributeError` (or subclass) moves on; any other exception goes out at once; three `AttributeError`s give `False`. -/
def IsDescriptorExact : Prop :=
  ∀ (E : Env σ O) (obj : O) (s : σ), isDescriptor E obj s =
    match E.getattr obj "__get__".toList s with
    | .ok _ s1 => .ok true s1
    | .error e s1 => if E.catches e "AttributeError" = false then .error e s1 else
      match E.getattr obj "__set__".toList s1 with
      | .ok _ s2 => .ok true s2
      | .error e s2 => if E.catches e "AttributeError" = false then .error e s2 else
        match E.getattr obj "__delete__".toList s2 with
        | .ok _ s3 => .ok true s3
        | .error e s3 => if E.catches e "AttributeError" then .ok false s3 else .error e s3

theorem isDescriptorExact_proven : @IsDescriptorExact σ O := by
  intro E obj s
  simp only [isDescriptor, bind_apply, hasattrS]
  generalize "__get__".toList = g
  generalize "__set__".toList = t
  generalize "__delete__".toList = d
  cases h1 : E.getattr obj g s with
  | ok _ s1 => rfl
  | error e s1 =>
    cases c1 : E.catches e "AttributeError"
    · simp [c1]
    · cases h2 : E.getattr obj t s1 with
      | ok _ s2 => simp [c1, h2, pure_apply, bind_apply, hasattrS]
      | error e2 s2 =>
        cases c2 : E.catches e2 "AttributeError"
        · simp [c1, h2, c2, bind_apply, hasattrS]
        · cases h3 : E.getattr obj d s2 with
          | ok _ s3 => simp [c1, h2, c2, h3, pure_apply, bind_apply, hasattrS]
          | error e3 s3 => cases c3 : E.catches e3 "AttributeError" <;> simp [c1, h2, c2, h3, c3, pure_apply, bind_apply, hasattrS]

/-! ### `_make_class_unpicklable` -/

/-- `_make_class_unpicklable(obj)`, every outcome: `isinstance(obj, dict)` runs first (its exception goes out); for a
dict (an `EnumDict` included) `obj['__reduce_ex__'] = _break_on_call_reduce` then `obj['__module__'] = '<unknown>'`
through the type's `__setitem__`, otherwise the same two stores through `setattr`, the second only after the first
succeeded; the result is `None`. The installed `_break_on_call_reduce(self, proto)` always raises: for a `self`
that is not a tuple, `TypeError(repr(self) + ' cannot be pickled')` (an exact `int` in decimal), or the exception of
that `repr`; for a tuple `self` (a member of a `tuple` mix-in) `%` unpacks it: `()` is "not enough arguments", a
1-tuple formats its item, a longer one runs its first item's `repr` and then is "not all arguments converted". -/
def MakeClassUnpicklableExact : Prop :=
  (∀ (E : Env σ O) (isDict : PyS σ Bool) (setItem setAttr : List Char → O → PyS σ Unit) (brk : O) (s : σ),
    makeClassUnpicklable E isDict setItem setAttr brk s =
      match isDict s with
      | .error e s1 => .error e s1
      | .ok true s1 =>
        match setItem "__reduce_ex__".toList brk s1 with
        | .error e s2 => .error e s2
        | .ok () s2 => setItem "__module__".toList (E.ofStr "<unknown>".toList) s2
      | .ok false s1 =>
        match setAttr "__reduce_ex__".toList brk s1 with
        | .error e s2 => .error e s2
        | .ok () s2 => setAttr "__module__".toList (E.ofStr "<unknown>".toList) s2) ∧
  (∀ (E : Env σ O) (self : O) (s : σ), E.tupleItems self = none → E.asInt self = none →
    breakOnCallReduce E self s =
      match E.repr self s with
      | .ok r s1 => .error (.typeError (String.ofList (r ++ " cannot be pickled".toList))) s1
      | .error e s1 => .error e s1) ∧
  (∀ (E : Env σ O) (self : O) (n : Int) (s : σ), E.tupleItems self = none → E.asInt self = some n →
    breakOnCallReduce E self s = .error (.typeError (String.ofList ((toString n).toList ++ " cannot be pickled".toList))) s) ∧
  (∀ (E : Env σ O) (self : O) (s : σ), E.tupleItems self = some [] →
    breakOnCallReduce E self s = .error (.typeError "not enough arguments for format string (got 0)") s) ∧
  (∀ (E : Env σ O) (self x : O) (s : σ), E.tupleItems self = some [x] → E.asInt x = none →
    breakOnCallReduce E self s =
      match E.repr x s with
      | .ok r s1 => .error (.typeError (String.ofList (r ++ " cannot be pickled".toList))) s1
      | .error e s1 => .error e s1) ∧
  (∀ (E : Env σ O) (self x y : O) (rest : List O) (s : σ), E.tupleItems self = some (x :: y :: rest) →
    breakOnCallReduce E self s =
      match pctR E x s with
      | .ok _ s1 => .error (.typeError s!"not all arguments converted during string formatting (required 1, got {rest.length + 2})") s1
      | .error e s1 => .error e s1)

theorem makeClassUnpicklableExact_proven : @MakeClassUnpicklableExact σ O := by
  refine ⟨fun E isDict setItem setAttr brk s => ?_, fun E self s h1 h2 => ?_, fun E self n s h1 h2 => ?_,
    fun E self s h => ?_, fun E self x s h hx => ?_, fun E self x y rest s h => ?_⟩
  · simp only [makeClassUnpicklable, bind_apply]
    cases h : isDict s with
    | error e s1 => rfl
    | ok b s1 =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
        cases setAttr "__reduce_ex__".toList brk s1 <;> rfl
      · simp only [↓reduceIte, bind_apply]
        cases setItem "__reduce_ex__".toList brk s1 <;> rfl
  · simp only [breakOnCallReduce, fmtOneS, h1, pctR, h2, bind_apply]
    cases E.repr self s <;> rfl
  · simp only [breakOnCallReduce, fmtOneS, h1, pctR, h2, bind_apply]; rfl
  · simp only [breakOnCallReduce, fmtOneS, h, bind_apply]; rfl
  · simp only [breakOnCallReduce, fmtOneS, h, pctR, hx, bind_apply]
    cases E.repr x s <;> rfl
  · simp only [breakOnCallReduce, fmtOneS, h, bind_apply]
    cases pctR E x s <;> rfl

/-! ### The value holders -/

theorem lookup_cons' (k a : List Char) (b : O) (d : IDict O) :
    ((a, b) :: d).lookup k = if k = a then some b else d.lookup k := by
  by_cases h : k = a
  · subst h; simp [List.lookup]
  · have : (k == a) = false := by simp [h]
    simp [List.lookup, this, h]

theorem lookup_map_put (k k' : List Char) (v : O) : ∀ d : IDict O,
    (d.map (fun p => if (p.1 == k) = true then (k, v) else p)).lookup k' =
      if k' = k then (if k ∈ d.map Prod.fst then some v else none) else d.lookup k'
  | [] => by simp [List.lookup]
  | (a, b) :: d => by
    have ih := lookup_map_put k k' v d
    by_cases hak : a = k
    · subst hak
      simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, lookup_cons', ih]
      by_cases hk : k' = a <;> simp [hk]
    · have hb : (a == k) = false := by simp [hak]
      simp only [List.map_cons, hb, Bool.false_eq_true, ↓reduceIte, lookup_cons', ih]
      by_cases hk : k' = a
      · subst hk; simp [hak]
      · by_cases hk2 : k' = k
        · subst hk2
          by_cases hm : k' ∈ List.map Prod.fst d
          · simp [hm, hk]
          · have : k' ∉ a :: List.map Prod.fst d := by simp [hm, hk]
            simp [hm, this, hk]
        · simp [hk, hk2]

theorem lookup_append_put (k k' : List Char) (v : O) : ∀ d : IDict O, k ∉ d.map Prod.fst →
    (d ++ [(k, v)]).lookup k' = if k' = k then some v else d.lookup k'
  | [], _ => by simp [List.lookup, lookup_cons']
  | (a, b) :: d, h => by
    have hak : a ≠ k := fun e => h (by simp [e])
    have ih := lookup_append_put k k' v d (fun hm => h (by simp at hm ⊢; exact Or.inr hm))
    simp only [List.cons_append, lookup_cons', ih]
    by_cases hk : k' = a
    · subst hk; simp [hak]
    · simp [hk]

theorem dictPut_props (d : IDict O) (k : List Char) (v : O) : (dictPut d k v).lookup k = some v ∧
    (∀ k', k' ≠ k → (dictPut d k v).lookup k' = d.lookup k') ∧
    (dictPut d k v).map Prod.fst = (if k ∈ d.map Prod.fst then d.map Prod.fst else d.map Prod.fst ++ [k]) := by
  have hany : d.any (fun p => p.1 == k) = true ↔ k ∈ d.map Prod.fst := by
    rw [List.any_eq_true]; simp
  unfold dictPut
  by_cases h : k ∈ d.map Prod.fst
  · simp only [hany.mpr h, ↓reduceIte, h, lookup_map_put]
    refine ⟨by simp, fun k' hk => by simp [hk], ?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    by_cases hp : p.1 = k <;> simp [hp]
  · have h' : d.any (fun p => p.1 == k) = false := by
      cases hh : d.any (fun p => p.1 == k)
      · rfl
      · exact absurd (hany.mp hh) h
    simp only [h', Bool.false_eq_true, ↓reduceIte, h, lookup_append_put k _ v d h]
    exact ⟨by simp, fun k' hk => by simp [hk], by simp⟩

/-- `nonmember.__init__`, `member.__init__`, `_proto_member.__init__`, `auto.__init__` and `auto.__repr__`, every
outcome: with no data descriptor `value` on the type, `__init__(value)` stores the object given (for `auto()` with no
argument, the `_auto_null` sentinel) under `'value'` in the instance `__dict__`, keeping every other key, its value
and the order of keys (a new key last), and returns `None`; a data descriptor `value` that a subclass defines gets the
store instead. `repr(auto(v))` is `'auto(' + repr(v) + ')'` for `v` read back from the `__dict__` (an exact `int` in
decimal) when `v` is not a tuple, with `%`'s unpacking for a tuple, its `repr`'s exception going out, and the
`AttributeError` when `value` was deleted. -/
def ValueHoldersExact : Prop :=
  (∀ (h : Holder σ O) (null v : O) (s : σ), h.desc = none →
    nonmemberInit h v s = .ok () (h.setDict s (dictPut (h.dict s) "value".toList v)) ∧
    memberInit h v s = .ok () (h.setDict s (dictPut (h.dict s) "value".toList v)) ∧
    protoMemberInit h v s = .ok () (h.setDict s (dictPut (h.dict s) "value".toList v)) ∧
    autoInit h null (some v) s = .ok () (h.setDict s (dictPut (h.dict s) "value".toList v)) ∧
    autoInit h null none s = .ok () (h.setDict s (dictPut (h.dict s) "value".toList null))) ∧
  (∀ (h : Holder σ O) (set : O → PyS σ Unit) (null v : O) (s : σ), h.desc = some set →
    nonmemberInit h v s = set v s ∧ memberInit h v s = set v s ∧ protoMemberInit h v s = set v s ∧
    autoInit h null (some v) s = set v s ∧ autoInit h null none s = set null s) ∧
  (∀ (d : IDict O) (k : List Char) (v : O), (dictPut d k v).lookup k = some v ∧
    (∀ k', k' ≠ k → (dictPut d k v).lookup k' = d.lookup k') ∧
    (dictPut d k v).map Prod.fst = (if k ∈ d.map Prod.fst then d.map Prod.fst else d.map Prod.fst ++ [k])) ∧
  (∀ (E : Env σ O) (dict : σ → IDict O) (tn : List Char) (s : σ), (dict s).lookup "value".toList = none →
    autoRepr E dict tn s =
      .error (.named "AttributeError" (String.ofList ("'".toList ++ tn ++ "' object has no attribute 'value'".toList))) s) ∧
  (∀ (E : Env σ O) (dict : σ → IDict O) (tn : List Char) (v : O) (s : σ), (dict s).lookup "value".toList = some v →
    E.tupleItems v = none → E.asInt v = none →
    autoRepr E dict tn s = match E.repr v s with
      | .ok r s1 => .ok ("auto(".toList ++ r ++ ")".toList) s1
      | .error e s1 => .error e s1) ∧
  (∀ (E : Env σ O) (dict : σ → IDict O) (tn : List Char) (v : O) (n : Int) (s : σ),
    (dict s).lookup "value".toList = some v → E.tupleItems v = none → E.asInt v = some n →
    autoRepr E dict tn s = .ok ("auto(".toList ++ (toString n).toList ++ ")".toList) s) ∧
  (∀ (E : Env σ O) (dict : σ → IDict O) (tn : List Char) (v : O) (s : σ),
    (dict s).lookup "value".toList = some v → E.tupleItems v = some [] →
    autoRepr E dict tn s = .error (.typeError "not enough arguments for format string (got 0)") s) ∧
  (∀ (E : Env σ O) (dict : σ → IDict O) (tn : List Char) (v x y : O) (rest : List O) (s : σ),
    (dict s).lookup "value".toList = some v → E.tupleItems v = some (x :: y :: rest) →
    autoRepr E dict tn s = match pctR E x s with
      | .ok _ s1 => .error (.typeError s!"not all arguments converted during string formatting (required 1, got {rest.length + 2})") s1
      | .error e s1 => .error e s1)

theorem valueHoldersExact_proven : @ValueHoldersExact σ O := by
  refine ⟨fun h null v s hd => ?_, fun h set null v s hd => ?_, dictPut_props, fun E dict tn s hl => ?_,
    fun E dict tn v s hl h1 h2 => ?_, fun E dict tn v n s hl h1 h2 => ?_, fun E dict tn v s hl h1 => ?_,
    fun E dict tn v x y rest s hl h1 => ?_⟩
  · simp only [nonmemberInit, memberInit, protoMemberInit, autoInit, setValue, hd, Option.getD_some,
      Option.getD_none]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · simp [nonmemberInit, memberInit, protoMemberInit, autoInit, setValue, hd]
  · simp only [autoRepr, bind_apply, get_apply, hl]; rfl
  · simp only [autoRepr, bind_apply, get_apply, hl, fmtOneS, h1, pctR, h2]
    cases E.repr v s <;> rfl
  · simp only [autoRepr, bind_apply, get_apply, hl, fmtOneS, h1, pctR, h2]; rfl
  · simp only [autoRepr, bind_apply, get_apply, hl, fmtOneS, h1]; rfl
  · simp only [autoRepr, bind_apply, get_apply, hl, fmtOneS, h1]
    cases pctR E x s <;> rfl

/-! ### `enum.property` -/

/-- The `AttributeError('%r has no attribute %r' % (ownerclass, self.name))` outcome, from state `s`. -/
def propMissOut (E : Env σ O) (view : σ → PropObj O) (owner : O) (s : σ) : EStateM.Result PyExc σ O :=
  match (view s).name with
  | none => .error (propNoAttr "name") s
  | some n =>
    match pctR E owner s with
    | .ok a s1 => .error (.named "AttributeError" (String.ofList (a ++ " has no attribute ".toList ++ strRepr n))) s1
    | .error e s1 => .error e s1

/-- `enum.property.__get__(instance, ownerclass)`, every outcome, for every property state, owner, instance and
callback behaviour. Through the class (`instance is None`): the stored member, or the `AttributeError`
`'<repr(ownerclass)> has no attribute <repr(name)>'` (with the `AttributeError` for a missing `name` first, and the
owner's `repr` exception instead). Through an instance: `fget(instance)` when set; else for `_attr_type == 'attr'`
`getattr(_cls_type, name)`; for `'desc'` `getattr(instance._value_, name)`, `name` read after `instance._value_` ran;
otherwise `ownerclass._member_map_[name]`, where a `KeyError` (or subclass) from either step becomes that
`AttributeError` (read from the state the failure left) and any other exception goes out. Hypothesis (a type invariant
of Python's exceptions): `AttributeError` is not a subclass of `KeyError`. -/
def PropGetExact : Prop :=
  ∀ (E : Env σ O) (view : σ → PropObj O) (owner : O) (s : σ),
    ((view s).member.isSome → ∀ m, (view s).member = some m → propGet E view none owner s = .ok m s) ∧
    ((view s).member = none → propGet E view none owner s = propMissOut E view owner s) ∧
    (∀ i f, (view s).fget = some f → propGet E view (some i) owner s = E.call f [i] s) ∧
    (∀ i, (view s).fget = none → (view s).attrType = some "attr".toList →
      propGet E view (some i) owner s = match (view s).name with
        | none => .error (propNoAttr "name") s
        | some n => E.getattr (view s).clsType n s) ∧
    (∀ i, (view s).fget = none → (view s).attrType = some "desc".toList →
      propGet E view (some i) owner s = match E.getattr i "_value_".toList s with
        | .error e s1 => .error e s1
        | .ok v s1 => match (view s1).name with
          | none => .error (propNoAttr "name") s1
          | some n => E.getattr v n s1) ∧
    (∀ i, (view s).fget = none → (view s).attrType ≠ some "attr".toList → (view s).attrType ≠ some "desc".toList →
      E.catches (propNoAttr "name") "KeyError" = false →
      propGet E view (some i) owner s = match E.getattr owner "_member_map_".toList s with
        | .error e s1 => if E.catches e "KeyError" then propMissOut E view owner s1 else .error e s1
        | .ok mm s1 => match (view s1).name with
          | none => .error (propNoAttr "name") s1
          | some n => match E.getitem mm (E.ofStr n) s1 with
            | .ok r s2 => .ok r s2
            | .error e s2 => if E.catches e "KeyError" then propMissOut E view owner s2 else .error e s2)

theorem tryCatch_apply {α : Type} (x : PyS σ α) (h : PyExc → PyS σ α) (s : σ) :
    (tryCatch x h : PyS σ α) s = match x s with
      | .ok a s' => .ok a s'
      | .error e s' => h e s' := by
  show EStateM.tryCatch x h s = _
  unfold EStateM.tryCatch
  cases x s <;> rfl

theorem propMissing_apply (E : Env σ O) (view : σ → PropObj O) (owner : O) (s : σ) :
    (do throw (← propMissing E view owner) : PyS σ O) s = propMissOut E view owner s := by
  simp only [propMissing, bind_apply, get_apply, propMissOut, PropObj.getName]
  cases (view s).name with
  | none => rfl
  | some n =>
    simp only [liftPy, bind_apply, pure_apply]
    cases pctR E owner s <;> rfl

theorem propGetExact_proven : @PropGetExact σ O := by
  intro E view owner s
  refine ⟨fun _ m hm => ?_, fun hm => ?_, fun i f hf => ?_, fun i hf ha => ?_, fun i hf ha => ?_,
    fun i hf ha hd hk => ?_⟩
  · simp only [propGet, bind_apply, get_apply, hm]; rfl
  · simp only [propGet, bind_apply, get_apply, hm]; first | exact propMissing_apply E view owner s | exact (bind_apply _ _ _).symm.trans (propMissing_apply E view owner s)
  · simp only [propGet, bind_apply, get_apply, hf]
  · simp only [propGet, bind_apply, get_apply, hf, ha, ↓reduceIte, PropObj.getName]
    cases (view s).name <;> rfl
  · have hda : (some "desc".toList == some "attr".toList) = false := by decide
    simp only [propGet, bind_apply, get_apply, hf, ha, hda, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true]
    cases E.getattr i "_value_".toList s with
    | error e s1 => rfl
    | ok v s1 =>
      simp only [PropObj.getName]
      cases (view s1).name <;> rfl
  · have h1 : ((view s).attrType == some "attr".toList) = false := by simpa using ha
    have h2 : ((view s).attrType == some "desc".toList) = false := by simpa using hd
    simp only [propGet, bind_apply, get_apply, hf, h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [tryCatch_apply]
    simp only [bind_apply, get_apply]
    cases h1 : E.getattr owner "_member_map_".toList s with
    | error e s1 =>
      cases c : E.catches e "KeyError"
      · simp only [c, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [c, ↓reduceIte]; first | exact propMissing_apply E view owner s1 | exact (bind_apply _ _ _).symm.trans (propMissing_apply E view owner s1)
    | ok mm s1 =>
      cases hn : (view s1).name with
      | none => simp only [PropObj.getName, hn, liftPy, bind_apply, throw_apply, hk, Bool.false_eq_true, ↓reduceIte]
      | some n =>
        simp only [PropObj.getName, hn, liftPy, bind_apply, pure_apply]
        cases h2 : E.getitem mm (E.ofStr n) s1 with
        | ok r s2 => rfl
        | error e s2 =>
          cases c : E.catches e "KeyError"
          · simp only [c, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [c, ↓reduceIte]; first | exact propMissing_apply E view owner s2 | exact (bind_apply _ _ _).symm.trans (propMissing_apply E view owner s2)

/-- `enum.property.__set__` and `__delete__`, every outcome: with `fset` (`fdel`) set, its call on `(instance, value)`
(`(instance,)`) and its result, whatever it is; otherwise `self.clsname` then `self.name` are read (the
`AttributeError` of a missing one), then `repr(clsname)` runs, and the result is
`AttributeError('<enum ' + repr(clsname) + '> cannot set attribute ' + repr(name))` (`delete` for `__delete__`), or
that `repr`'s exception. `__set_name__(ownerclass, name)` stores `name`, then reads `ownerclass.__name__` (its
exception goes out with `name` already stored) and stores it as `clsname`, returning `None`. -/
def PropSetExact : Prop :=
  ∀ (E : Env σ O) (view : σ → PropObj O) (s : σ),
    (∀ i v f, (view s).fset = some f → propSet E view i v s = E.call f [i, v] s) ∧
    (∀ i f, (view s).fdel = some f → propDelete E view i s = E.call f [i] s) ∧
    (∀ i v, (view s).fset = none → propSet E view i v s =
      match (view s).clsname, (view s).name with
      | none, _ => .error (propNoAttr "clsname") s
      | some _, none => .error (propNoAttr "name") s
      | some c, some n => match pctR E c s with
        | .ok a s1 => .error (.named "AttributeError" (String.ofList ("<enum ".toList ++ a ++
            "> cannot set attribute ".toList ++ strRepr n))) s1
        | .error e s1 => .error e s1) ∧
    (∀ i, (view s).fdel = none → propDelete E view i s =
      match (view s).clsname, (view s).name with
      | none, _ => .error (propNoAttr "clsname") s
      | some _, none => .error (propNoAttr "name") s
      | some c, some n => match pctR E c s with
        | .ok a s1 => .error (.named "AttributeError" (String.ofList ("<enum ".toList ++ a ++
            "> cannot delete attribute ".toList ++ strRepr n))) s1
        | .error e s1 => .error e s1) ∧
    (∀ (set : σ → PropObj O → σ) (owner : O) (name : List Char),
      propSetName E view set owner name s =
        let s1 := set s { view s with name := some name }
        match E.getattr owner "__name__".toList s1 with
        | .error e s2 => .error e s2
        | .ok c s2 => .ok () (set s2 { view s2 with clsname := some c }))

theorem propCannot_apply (E : Env σ O) (p : PropObj O) (what : String) (s : σ) :
    (do throw (← propCannot E p what) : PyS σ O) s =
      match p.clsname, p.name with
      | none, _ => .error (propNoAttr "clsname") s
      | some _, none => .error (propNoAttr "name") s
      | some c, some n => match pctR E c s with
        | .ok a s1 => .error (.named "AttributeError" (String.ofList ("<enum ".toList ++ a ++
            s!"> cannot {what} attribute ".toList ++ strRepr n))) s1
        | .error e s1 => .error e s1 := by
  simp only [propCannot, bind_apply]
  cases p.clsname with
  | none => rfl
  | some c =>
    simp only [pure_apply, PropObj.getName]
    cases p.name with
    | none => rfl
    | some n =>
      simp only [liftPy, bind_apply, pure_apply]
      cases pctR E c s <;> rfl

theorem propSetExact_proven : @PropSetExact σ O := by
  intro E view s
  refine ⟨fun i v f hf => ?_, fun i f hf => ?_, fun i v hf => ?_, fun i hf => ?_,
    fun set owner name => ?_⟩
  · simp only [propSet, bind_apply, get_apply, hf]
  · simp only [propDelete, bind_apply, get_apply, hf]
  · simp only [propSet, bind_apply, get_apply, hf]; first | exact propCannot_apply E (view s) "set" s | exact (bind_apply _ _ _).symm.trans (propCannot_apply E (view s) "set" s)
  · simp only [propDelete, bind_apply, get_apply, hf]; first | exact propCannot_apply E (view s) "delete" s | exact (bind_apply _ _ _).symm.trans (propCannot_apply E (view s) "delete" s)
  · simp only [propSetName, bind_apply, modify_apply]
    cases E.getattr owner "__name__".toList _ <;> rfl

/-! ### Member methods -/

/-- Run `k` on the success of `r`, keeping an exception and its state. -/
def andThen {α β : Type} (r : EStateM.Result PyExc σ α) (k : α → σ → EStateM.Result PyExc σ β) :
    EStateM.Result PyExc σ β :=
  match r with
  | .ok a s => k a s
  | .error e s => .error e s

/-- `Enum.__repr__`, `Enum.__str__` and `Enum.__format__`, every outcome, for every member state, value type and
callback behaviour. `__repr__`: the truth of `type(self)._value_repr_` (read in `s`) is tested first; then, from the
state that left, the value's text is `_value_repr_(self._value_)` passed through `%s`, or `repr(self._value_)` (both
reading `_value_` after the test), then `%s` of `self._name_` runs before the `%s` of that result, and the text is
`'<' + type(self).__name__ + '.' + name + ': ' + value text + '>'` with the class name and `_name_` read after the truth
test; the first exception goes out with its state. `__str__`: `type(self).__name__ + '.' + %s of _name_`.
`__format__`: `str(self)` (the type's `__str__`), then `str.__format__` of that text with the spec: the text itself for
an empty spec, otherwise the `format_string_internal` result or its `ValueError`. -/
def EnumReprStrExact : Prop :=
  ∀ (E : Env σ O) (view : σ → MView O) (s : σ),
    enumRepr E view s =
      (andThen (E.truth (view s).valueRepr s) fun t s1 =>
        let m := view s1
        if t then
          andThen (E.call (view s).valueRepr [m.value] s1) fun o s2 =>
          andThen (pctS E m.name s2) fun a s3 =>
          andThen (pctS E o s3) fun b s4 =>
          .ok ("<".toList ++ m.clsName ++ ".".toList ++ a ++ ": ".toList ++ b ++ ">".toList) s4
        else
          andThen (E.repr m.value s1) fun r s2 =>
          andThen (pctS E m.name s2) fun a s3 =>
          .ok ("<".toList ++ m.clsName ++ ".".toList ++ a ++ ": ".toList ++ r ++ ">".toList) s3) ∧
    enumStr E view s = (andThen (pctS E (view s).name s) fun a s1 => .ok ((view s).clsName ++ ".".toList ++ a) s1) ∧
    (∀ (self : O) (spec : List Char), enumFormat E self spec s =
      andThen (E.str self s) fun t s1 =>
        if spec = [] then .ok ((t.map Char.toNat).map Char.ofNat) s1 else
        match UnicodeObj.formatStrAdvanced (t.map Char.toNat) (spec.map Char.toNat) with
        | .ok r => .ok (r.map Char.ofNat) s1
        | .error e => .error e s1)

theorem enumReprStrExact_proven : @EnumReprStrExact σ O := by
  intro E view s
  refine ⟨?_, ?_, fun self spec => ?_⟩
  · simp only [enumRepr, bind_apply, get_apply, andThen]
    cases E.truth (view s).valueRepr s with
    | error e s1 => rfl
    | ok t s1 =>
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, Functor.map, EStateM.map]
        cases E.repr (view s1).value s1 with
        | error e s2 => rfl
        | ok r s2 =>
          simp only [bind_apply]
          cases pctS E (view s1).name s2 <;> rfl
      · simp only [↓reduceIte, bind_apply, Functor.map, EStateM.map]
        cases E.call (view s).valueRepr [(view s1).value] s1 with
        | error e s2 => rfl
        | ok o s2 =>
          simp only [bind_apply]
          cases pctS E (view s1).name s2 with
          | error e s3 => rfl
          | ok a s3 =>
            simp only [bind_apply]
            cases pctS E o s3 <;> rfl
  · simp only [enumStr, bind_apply, get_apply, andThen]
    cases pctS E (view s).name s <;> rfl
  · simp only [enumFormat, bind_apply, andThen]
    cases E.str self s with
    | error e s1 => rfl
    | ok t s1 =>
      by_cases hs : spec = []
      · subst hs
        simp [UnicodeObj.formatStrAdvanced, UnicodeObj.formatStrAdvancedObj, liftPy, bind_apply, pure_apply]
      · simp only [hs, ↓reduceIte, bind_apply]
        cases UnicodeObj.formatStrAdvanced (t.map Char.toNat) (spec.map Char.toNat) <;> rfl

/-- `Enum.__hash__` is the hash of the member's name as `member.name` gives it, and `pickle_by_global_name(member,
proto)` is that name: for a member whose class's `name` attribute is the `enum.property` with `fget` the function
`Enum.name`, whose call on the member returns its `_name_` without effects, `hash(member)` runs `hash(_name_)` and
nothing else, exactly what `hash(member.name)` through `property.__get__` runs, and `pickle_by_global_name` returns
that `_name_` object. -/
def EnumHashName : Prop :=
  ∀ (E : Env σ O) (view : σ → MView O) (nameProp : σ → PropObj O) (self f : O) (s : σ),
    (nameProp s).fget = some f → E.call f [self] s = .ok (view s).name s →
    enumHash E view s = (andThen (propGet E nameProp (some self) (view s).cls s) fun n s1 => E.hash n s1) ∧
    enumHash E view s = E.hash (view s).name s ∧
    pickleByGlobalName E nameProp view self s = .ok (view s).name s

theorem enumHashName_proven : @EnumHashName σ O := by
  intro E view nameProp self f s hf hc
  have hp : propGet E nameProp (some self) (view s).cls s = .ok (view s).name s := by
    simp only [propGet, bind_apply, get_apply, hf, hc]
  refine ⟨?_, rfl, ?_⟩
  · rw [hp]; rfl
  · simp only [pickleByGlobalName, bind_apply, get_apply, hp]

/-- `Flag.__repr__`, `Flag.__str__` and `Flag.__bool__`, every outcome. `__repr__`: the class name and
`_value_repr_` are read in `s`, the truth of `_value_repr_` is tested, then (from the state that left) the value text
is computed as for `Enum.__repr__`; with `_name_ is None` the text is `'<' + cls_name + ': ' + value text + '>'`,
otherwise `%s` of `_name_` runs first and the text is `'<' + cls_name + '.' + name + ': ' + value text + '>'`.
`__str__`: with `_name_ is None`, `cls_name + '(' + repr(value) + ')'` (an exact `int` in decimal; `%` does not unpack a
tuple value here, since the tuple is written), otherwise `cls_name + '.' + %s of _name_`. `__bool__`: for an exact
`int` value, true exactly when its `bit_count()` (what `__len__` returns) is not zero, so `bool(f) == (len(f) != 0)`;
any other value through its own `bool()`. -/
def FlagReprStrBool : Prop :=
  ∀ (E : Env σ O) (view : σ → MView O) (s : σ),
    flagRepr' E view s =
      (andThen (E.truth (view s).valueRepr s) fun t s1 =>
        let m := view s1
        let cn := (view s).clsName
        if t then
          andThen (E.call (view s).valueRepr [m.value] s1) fun o s2 =>
          if E.isNone m.name then andThen (pctS E o s2) fun b s3 => .ok ("<".toList ++ cn ++ ": ".toList ++ b ++ ">".toList) s3
          else
            andThen (pctS E m.name s2) fun a s3 =>
            andThen (pctS E o s3) fun b s4 =>
            .ok ("<".toList ++ cn ++ ".".toList ++ a ++ ": ".toList ++ b ++ ">".toList) s4
        else
          andThen (E.repr m.value s1) fun r s2 =>
          if E.isNone m.name then .ok ("<".toList ++ cn ++ ": ".toList ++ r ++ ">".toList) s2
          else
            andThen (pctS E m.name s2) fun a s3 =>
            .ok ("<".toList ++ cn ++ ".".toList ++ a ++ ": ".toList ++ r ++ ">".toList) s3) ∧
    (E.isNone (view s).name = true →
      flagStr' E view s = andThen (pctR E (view s).value s) fun r s1 =>
        .ok ((view s).clsName ++ "(".toList ++ r ++ ")".toList) s1) ∧
    (E.isNone (view s).name = false →
      flagStr' E view s = andThen (pctS E (view s).name s) fun a s1 => .ok ((view s).clsName ++ ".".toList ++ a) s1) ∧
    (∀ n, E.asInt (view s).value = some n → flagBoolM E view s = .ok (decide (bitCount n.natAbs ≠ 0)) s) ∧
    (E.asInt (view s).value = none → flagBoolM E view s = E.truth (view s).value s)

theorem bitCount_eq_zero (k : Nat) : bitCount k = 0 ↔ k = 0 := by
  simp only [bitCount, bitsOf_spec]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hk
    have hb : (2 ^ Nat.log2 k) ∈ bitsSpec k := (mem_bitsSpec k _).2 ⟨Nat.log2 k, rfl, Nat.testBit_log2 hk⟩
    rw [List.length_eq_zero_iff.mp h] at hb
    simp at hb
  · rintro rfl; rw [bitsSpec]; rfl

theorem flagReprStrBool_proven : @FlagReprStrBool σ O := by
  intro E view s
  refine ⟨?_, fun hn => ?_, fun hn => ?_, fun n hi => ?_, fun hi => ?_⟩
  · simp only [flagRepr', bind_apply, get_apply, andThen]
    cases E.truth (view s).valueRepr s with
    | error e s1 => rfl
    | ok t s1 =>
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply, Functor.map, EStateM.map]
        cases E.repr (view s1).value s1 with
        | error e s2 => rfl
        | ok r s2 =>
          cases hn : E.isNone (view s1).name
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
            cases pctS E (view s1).name s2 <;> rfl
          · rfl
      · simp only [↓reduceIte, bind_apply, Functor.map, EStateM.map]
        cases E.call (view s).valueRepr [(view s1).value] s1 with
        | error e s2 => rfl
        | ok o s2 =>
          cases hn : E.isNone (view s1).name
          · simp only [Bool.false_eq_true, ↓reduceIte, bind_apply]
            cases pctS E (view s1).name s2 with
            | error e s3 => rfl
            | ok a s3 =>
              simp only [bind_apply]
              cases pctS E o s3 <;> rfl
          · simp only [↓reduceIte, bind_apply]
            cases pctS E o s2 <;> rfl
  · simp only [flagStr', bind_apply, get_apply, hn, ↓reduceIte, andThen]
    cases pctR E (view s).value s <;> rfl
  · simp only [flagStr', bind_apply, get_apply, hn, Bool.false_eq_true, ↓reduceIte, andThen]
    cases pctS E (view s).name s <;> rfl
  · simp only [flagBoolM, bind_apply, get_apply, hi, pure_apply]
    by_cases hz : n = 0
    · subst hz; simp [bitCount_eq_zero]
    · have : n.natAbs ≠ 0 := by omega
      simp [hz, bitCount_eq_zero, this]
  · simp only [flagBoolM, bind_apply, get_apply, hi]

/-- `global_enum_repr`, `global_flag_repr` and `global_str`, every outcome. The module part is the text of
`type(self).__module__` after its last dot (all of it when there is none). `global_enum_repr`: module, a dot, and
`%s` of `_name_`. `global_flag_repr`: with `_name_ is None`, module, a dot, the class name and the value's `repr` in
parentheses; for a value that is a positive power of two, module, a dot and the name; otherwise the name split at each
bar, each part prefixed by the module and a dot, except that for a class with boundary `KEEP` a part whose first
character is a digit (`str.isdigit`) is kept as it is and an empty part is the `IndexError` of `n[0]`; joined with
bars. `global_str`: with `_name_ is None`, the class name and the value's `repr` in parentheses, otherwise the `_name_`
object itself. -/
def GlobalReprs : Prop :=
  ∀ (E : Env σ O) (isDigit : Char → Bool) (view : σ → MView O) (s : σ),
    globalEnumRepr E view s = andThen (pctS E (view s).name s)
      (fun a s1 => .ok (lastDotted (view s).module ++ ".".toList ++ a) s1) ∧
    (E.isNone (view s).name = true →
      globalFlagRepr E isDigit view s = andThen (pctR E (view s).value s) (fun r s1 =>
        .ok (lastDotted (view s).module ++ ".".toList ++ (view s).clsName ++ "(".toList ++ r ++ ")".toList) s1) ∧
      globalStr E view s = andThen (pctR E (view s).value s) (fun r s1 =>
        .ok (.inl ((view s).clsName ++ "(".toList ++ r ++ ")".toList)) s1)) ∧
    (E.isNone (view s).name = false → globalStr E view s = .ok (.inr (view s).name) s) ∧
    (∀ (name : List Char) (v : Int), E.isNone (view s).name = false → E.asStr (view s).name = some name →
      E.asInt (view s).value = some v →
      globalFlagRepr E isDigit view s =
        if 0 < v ∧ isSingleBit v.toNat then .ok (lastDotted (view s).module ++ ".".toList ++ name) s
        else if (view s).keep = false then
          .ok ("|".toList.intercalate ((name.splitOn '|').map fun n => lastDotted (view s).module ++ ".".toList ++ n)) s
        else if [] ∈ name.splitOn '|' then .error (.indexError "string index out of range") s
        else .ok ("|".toList.intercalate ((name.splitOn '|').map fun n =>
          if isDigit (n.headD ' ') then n else lastDotted (view s).module ++ ".".toList ++ n)) s)

theorem mapM_keepPart (isDigit : Char → Bool) (module : List Char) (s : σ) : ∀ l : List (List Char),
    (l.mapM (keepPart isDigit module) : PyS σ (List (List Char))) s =
      if [] ∈ l then .error (.indexError "string index out of range") s
      else .ok (l.map fun n => if isDigit (n.headD ' ') then n else module ++ ".".toList ++ n) s
  | [] => rfl
  | n :: l => by
    have ih := mapM_keepPart isDigit module s l
    rw [List.mapM_cons, bind_apply]
    cases n with
    | nil => simp [keepPart, throw_apply]
    | cons c t =>
      simp only [keepPart, pure_apply, bind_apply, ih]
      by_cases h : [] ∈ l
      · simp [h]
      · simp [h]; try rfl

theorem globalReprs_proven : @GlobalReprs σ O := by
  intro E isDigit view s
  refine ⟨?_, fun hn => ⟨?_, ?_⟩, fun hn => ?_, fun name v hn hs hv => ?_⟩
  · simp only [globalEnumRepr, bind_apply, get_apply, andThen]
    cases pctS E (view s).name s <;> rfl
  · simp only [globalFlagRepr, bind_apply, get_apply, hn, ↓reduceIte, andThen]
    cases pctR E (view s).value s <;> rfl
  · simp only [globalStr, bind_apply, get_apply, hn, ↓reduceIte, andThen]
    cases pctR E (view s).value s <;> rfl
  · simp only [globalStr, bind_apply, get_apply, hn, Bool.false_eq_true, ↓reduceIte, pure_apply]
  · simp only [globalFlagRepr, bind_apply, get_apply, hn, hs, hv, Option.getD_some, Bool.false_eq_true,
      ↓reduceIte]
    have hsb : isSingleBitInt v = true ↔ (0 < v ∧ isSingleBit v.toNat = true) := by
      unfold isSingleBitInt
      by_cases h : v ≤ 0
      · simp [h]; omega
      · simp [h]; omega
    by_cases h1 : 0 < v ∧ isSingleBit v.toNat = true
    · simp only [hsb.mpr h1, ↓reduceIte, h1, and_self, pure_apply]
    · have h2 : isSingleBitInt v = false := by
        cases h : isSingleBitInt v
        · rfl
        · exact absurd (hsb.mp h) h1
      simp only [h2, Bool.false_eq_true, ↓reduceIte, h1]
      cases hk : (view s).keep
      · simp [pure_apply]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_apply, mapM_keepPart]
        by_cases he : [] ∈ name.splitOn '|'
        · simp [he]
        · simp [he, pure_apply]

/-- `StrEnum._generate_next_value_(name, start, count, last_values)`: `name.lower()`, whatever the other arguments:
for an ASCII name, each of `A`-`Z` becomes the lower-case letter and every other character stays; for any name, the
full Unicode lower-casing of `str.lower` (`unicode_lower_impl`). -/
def StrEnumGenerateExact : Prop :=
  (∀ name : List Char, (∀ c ∈ name, c.toNat < 128) →
    strEnumGenerate name = .ok (name.map fun c => if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c)) ∧
  (∀ name : List Char, strEnumGenerate name =
    (UnicodeObj.unicodeLower (name.map Char.toNat)).map (·.map Char.ofNat))

theorem strEnumGenerateExact_proven : StrEnumGenerateExact := by
  refine ⟨fun name h => ?_, fun name => ?_⟩
  · have ha : UnicodeObj.isAscii (name.map Char.toNat) = true := by
      simp only [UnicodeObj.isAscii, List.all_map, List.all_eq_true, Function.comp_apply, decide_eq_true_eq]
      exact h
    simp only [strEnumGenerate, UnicodeObj.unicodeLower, ha, ↓reduceIte, UnicodeObj.asciiUpperOrLower, bind,
      Except.bind, pure, Except.pure, List.map_map, Except.ok.injEq]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, UnicodeObj.pyToLower, UnicodeObj.pyIsUpper, Bool.and_eq_true,
      decide_eq_true_eq]
    split
    · rfl
    · exact Char.ofNat_toNat c
  · simp only [strEnumGenerate, bind, Except.bind, pure, Except.pure]
    cases UnicodeObj.unicodeLower (name.map Char.toNat) <;> rfl


/-! ### Closed statements for the registry: each property for every state type `σ` and object type `O`. -/

/-- `IsDescriptorExact` for every state and object type. -/
def IsDescriptorExactAll : Prop := ∀ (σ O : Type), @IsDescriptorExact σ O
theorem isDescriptorExactAll_proven : IsDescriptorExactAll := fun σ O => @isDescriptorExact_proven σ O

/-- `MakeClassUnpicklableExact` for every state and object type. -/
def MakeClassUnpicklableExactAll : Prop := ∀ (σ O : Type), @MakeClassUnpicklableExact σ O
theorem makeClassUnpicklableExactAll_proven : MakeClassUnpicklableExactAll := fun σ O => @makeClassUnpicklableExact_proven σ O

/-- `ValueHoldersExact` for every state and object type. -/
def ValueHoldersExactAll : Prop := ∀ (σ O : Type), @ValueHoldersExact σ O
theorem valueHoldersExactAll_proven : ValueHoldersExactAll := fun σ O => @valueHoldersExact_proven σ O

/-- `PropGetExact` for every state and object type. -/
def PropGetExactAll : Prop := ∀ (σ O : Type), @PropGetExact σ O
theorem propGetExactAll_proven : PropGetExactAll := fun σ O => @propGetExact_proven σ O

/-- `PropSetExact` for every state and object type. -/
def PropSetExactAll : Prop := ∀ (σ O : Type), @PropSetExact σ O
theorem propSetExactAll_proven : PropSetExactAll := fun σ O => @propSetExact_proven σ O

/-- `EnumReprStrExact` for every state and object type. -/
def EnumReprStrExactAll : Prop := ∀ (σ O : Type), @EnumReprStrExact σ O
theorem enumReprStrExactAll_proven : EnumReprStrExactAll := fun σ O => @enumReprStrExact_proven σ O

/-- `EnumHashName` for every state and object type. -/
def EnumHashNameAll : Prop := ∀ (σ O : Type), @EnumHashName σ O
theorem enumHashNameAll_proven : EnumHashNameAll := fun σ O => @enumHashName_proven σ O

/-- `FlagReprStrBool` for every state and object type. -/
def FlagReprStrBoolAll : Prop := ∀ (σ O : Type), @FlagReprStrBool σ O
theorem flagReprStrBoolAll_proven : FlagReprStrBoolAll := fun σ O => @flagReprStrBool_proven σ O

/-- `GlobalReprs` for every state and object type. -/
def GlobalReprsAll : Prop := ∀ (σ O : Type), @GlobalReprs σ O
theorem globalReprsAll_proven : GlobalReprsAll := fun σ O => @globalReprs_proven σ O

end PyLean.CoreLibs.EnumDC
