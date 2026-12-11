import PyLean.Decimal.FromExact
import PyLean.Decimal.IsInt
import PyLean.Decimal.TupleProps
import PyLean.Decimal.IntHelpers
import PyLean.Decimal.Scan

/-!
`Context.create_decimal` (Lib/_pydecimal.py:4175-4190) and `Decimal.__new__` (:552-700) end to end.

`create_decimal` runs `_fix` on what `Decimal(num, context=self)` built. For a tuple argument that
object's attributes are whatever the tuple branch (:642-685) stored without validation: a `bool`
digit passes `isinstance(digit, int)` and is joined with `str()`, so `_int` can be `'1True'`. So
`_fix` and `_fix_nan` (:1701-1803) and the rounding functions (:1815-1880) are mirrored here over
the raw `_int` string (`fixObj`): slicing, `_all_zeros`/`_exact_half` (:6219-6220), membership of
one character in `'56789'`, `int(coeff)` (which raises `ValueError` on a letter). `fixObj_toPyObj`
shows that on the attributes of a well-formed value it is `fix`, the arithmetic model pinned by
decimal-fix-exact.

Scope: a raw `_sign`/`_exp` that is a `bool` (`(True, (1,), True)`) is modelled by its int value
(`True == 1` in every comparison and in arithmetic; the object identity, visible in `as_tuple()`,
is not); `isinstance(num, str)` is an exact `str`; the tuple items' `__eq__` are the builtins'.
-/

namespace PyLean.Decimal

open PyLean PyLean.Binary64

/-! ## `_fix` over the raw attributes -/

/-- `_all_zeros(s, k)`: `re.compile('0*$').match(s, k)`, _pydecimal.py:6219. -/
def allZerosS (s : List Char) (k : Nat) : Bool := (s.drop k).all (· == '0')

/-- `_exact_half(s, k)`: `re.compile('50*$').match(s, k)`, _pydecimal.py:6220. -/
def exactHalfS (s : List Char) (k : Nat) : Bool :=
  match s.drop k with
  | c :: r => c == '5' && r.all (· == '0')
  | [] => false

/-- `self._pick_rounding_function[rounding](self, prec)`, _pydecimal.py:1815-1880, on the raw
`_int` string `s` (`prec = k < len(s)` at every call). -/
def roundObj (m : Rounding) (neg : Bool) (s : List Char) (k : Nat) : Int :=
  -- _round_down
  let down : Int := if allZerosS s k then 0 else -1
  -- _round_half_up: if self._int[prec] in '56789'
  let halfUp : Int := if s.getD k ' ' ∈ "56789".toList then 1 else down
  match m with
  | .down => down
  | .up => -down
  | .halfUp => halfUp
  | .halfDown => if exactHalfS s k then -1 else halfUp
  | .halfEven =>
    if exactHalfS s k ∧ (k = 0 ∨ s.getD (k - 1) ' ' ∈ "02468".toList) then -1 else halfUp
  | .ceiling => if neg then down else -down
  | .floor => if !neg then down else -down
  | .r05up => if k ≠ 0 ∧ s.getD (k - 1) ' ' ∉ "05".toList then down else -down

/-- `int(s)` for a string of ASCII digits and letters (what a tuple-built `_int` holds):
`ValueError('invalid literal ...')` for a letter, checked before the digit limit
(`int('1'*5000 + 'Tr')` reports the literal), then the 4300-digit limit. -/
def pyIntStr (s : List Char) : Py Nat :=
  if s.all isAsciiDigit then do
    intLimit s.length
    return digitsValue s
  else .error (.valueError "~invalid literal for int() with base 10")

/-- `not self` is false: `self._is_special or self._int != '0'`, _pydecimal.py:856-860. -/
def objTruthy (o : PyObj) : Bool :=
  match o.exp with
  | .num _ => o.int != ['0']
  | _ => true

/-- `_fix_nan`, _pydecimal.py:1701-1711, on the raw payload. -/
def fixNanObj (c : Ctx) (o : PyObj) : PyObj :=
  let maxLen := c.prec - (if c.clamp then 1 else 0)
  if o.int.length > maxLen then
    ⟨o.sign, (o.int.drop (o.int.length - maxLen)).dropWhile (· == '0'), o.exp⟩
  else o

/-- The increment and renormalization, _pydecimal.py:1766-1771: `coeff = str(int(coeff)+1)`, and
`coeff[:-1]`, `exp_min += 1` when it grew past `prec` digits. -/
def fixCarryObj (c : Ctx) (coeff : List Char) (changed : Int) (expMin : Int) : DM (List Char × Int) :=
  if changed > 0 then do
    let v ← liftPy (pyIntStr coeff)
    liftPy (strLimit (v + 1))
    let s1 := Nat.toDigits 10 (v + 1)
    if s1.length > c.prec then pure (s1.dropLast, expMin + 1) else pure (s1, expMin)
  else pure (coeff, expMin)

/-- The result and its signals, _pydecimal.py:1773-1791. -/
def fixFinishObj (c : Ctx) (neg : Bool) (coeff : List Char) (expMin : Int) (changed : Int) (sub : Bool) :
    DM PyObj := do
  let ans : PyObj ← if expMin > c.etop then do
      raiseSig c .overflow
      pure (overflowResult c neg).toPyObj
    else pure ⟨neg, coeff, .num expMin⟩
  if changed ≠ 0 ∧ sub then raiseSig c .underflow
  if sub then raiseSig c .subnormal
  if changed ≠ 0 then raiseSig c .inexact
  raiseSig c .rounded
  if !objTruthy ans then raiseSig c .clamped
  return ans

/-- `digits` and the replacement of `self` by `'1'` at `exp_min-1` when it is negative,
_pydecimal.py:1760-1763. -/
def fixDigitsObj (s : List Char) (e expMin : Int) : List Char × Nat :=
  let digits : Int := s.length + e - expMin
  if digits < 0 then (['1'], 0) else (s, digits.toNat)

/-- The rounding branch of `_fix`, _pydecimal.py:1759-1791, on the raw `_int` string. -/
def fixRoundObj (c : Ctx) (neg : Bool) (s : List Char) (e expMin : Int) (sub : Bool) : DM PyObj := do
  let p := fixDigitsObj s e expMin
  let changed := roundObj c.rounding neg p.1 p.2
  -- coeff = self._int[:digits] or '0'
  let coeff0 := if p.1.take p.2 = [] then ['0'] else p.1.take p.2
  let t ← fixCarryObj c coeff0 changed expMin
  fixFinishObj c neg t.1 t.2 changed sub

/-- `Decimal._fix(context)`, _pydecimal.py:1713-1803, on raw attributes. `Decimal(self)` (a copy)
is the object itself. -/
def fixObj (c : Ctx) (o : PyObj) : DM PyObj :=
  match o.exp with
  | .qnan | .snan => pure (fixNanObj c o)
  | .inf => pure o
  | .num e => do
    let neg := o.sign
    let s := o.int
    let etiny := c.etiny
    let etop := c.etop
    -- if not self:
    if s = ['0'] then
      let expMax := if c.clamp then etop else c.emax
      let newExp := min (max e etiny) expMax
      if newExp ≠ e then
        raiseSig c .clamped
        return ⟨neg, ['0'], .num newExp⟩
      else return o
    let expMin0 : Int := s.length + e - c.prec
    if expMin0 > etop then
      raiseSig c .overflow
      raiseSig c .inexact
      raiseSig c .rounded
      return (overflowResult c neg).toPyObj
    let sub := decide (expMin0 < etiny)
    let expMin := if sub then etiny else expMin0
    if e < expMin then fixRoundObj c neg s e expMin sub else
    if sub then raiseSig c .subnormal
    if c.clamp ∧ e > etop then
      raiseSig c .clamped
      return ⟨neg, s ++ List.replicate (e - etop).toNat '0', .num etop⟩
    return o

/-! ## `create_decimal` -/

/-- `isinstance(num, str) and (num != num.strip() or '_' in num)`, _pydecimal.py:4181. -/
def wsOrUnderscore : NewArg → Bool
  | .str s => decide (s ≠ strip s) || decide ('_' ∈ s)
  | _ => false

/-- `d._isnan() and len(d._int) > self.prec - self.clamp`, _pydecimal.py:4187. -/
def nanTooLong (c : Ctx) (o : PyObj) : Bool :=
  (o.exp == .qnan || o.exp == .snan) && decide (o.int.length > c.prec - (if c.clamp then 1 else 0))

/-- `Context.create_decimal(num)`, _pydecimal.py:4175-4190: the whitespace/underscore check, then
`Decimal(num, context=self)` (`pyNew c`, which reads this context for its own ConversionSyntax and
FloatOperation signals), the diagnostic-length check, then `d._fix(self)`. Both checks return what
`self._raise_error(ConversionSyntax, ...)` gives: the flag and `_NaN`, or InvalidOperation raised
when trapped. -/
def createDecimal (c : Ctx) (a : NewArg) : DM PyObj :=
  if wsOrUnderscore a then do
    let r ← raiseError c [] .conversionSyntax
    return (r.getD nanD).toPyObj
  else do
    let d ← pyNew c a
    if nanTooLong c d then
      let r ← raiseError c [] .conversionSyntax
      return (r.getD nanD).toPyObj
    fixObj c d

/-! ## Digit-string lemmas -/

theorem numDigits_eq_of_bounds {y m : Nat} (hm : 1 ≤ m) (h1 : 10 ^ (m - 1) ≤ y) (h2 : y < 10 ^ m) :
    numDigits y = m := by
  have hle := (numDigits_le_iff (n := y) hm).2 h2
  have hy : y ≠ 0 := by have := Nat.pow_pos (n := m - 1) (show 0 < 10 by decide); omega
  have hge : ¬ numDigits y < m := by
    intro hlt
    have := lt_pow_numDigits y
    have := Nat.pow_le_pow_right (show 1 ≤ 10 by decide) (show numDigits y ≤ m - 1 by omega)
    omega
  omega

theorem numDigits_div {x j : Nat} (hj : j < numDigits x) (hx : x ≠ 0) :
    numDigits (x / 10 ^ j) = numDigits x - j := by
  have h1 := pow_numDigits_le hx
  have h2 := lt_pow_numDigits x
  apply numDigits_eq_of_bounds (by omega)
  · rw [Nat.le_div_iff_mul_le (Nat.pow_pos (show 0 < 10 by decide)), ← Nat.pow_add]
    rw [show numDigits x - j - 1 + j = numDigits x - 1 by omega]; exact h1
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0 < 10 by decide)), ← Nat.pow_add]
    rw [show numDigits x - j + j = numDigits x by omega]; exact h2

/-- `toDigits x` split at `j` low digits. -/
theorem toDigits_split (x j : Nat) (hj : j ≤ numDigits x) :
    Nat.toDigits 10 x = (digitsRev (numDigits x - j) (x / 10 ^ j)).reverse ++ (digitsRev j x).reverse := by
  have h := digitsRev_append j (numDigits x - j) x
  rw [show j + (numDigits x - j) = numDigits x by omega, ← toDigits_reverse] at h
  rw [← List.reverse_append, h, List.reverse_reverse]

theorem digitsRev_rev_toDigits {x k : Nat} (h : numDigits x = k) :
    (digitsRev k x).reverse = Nat.toDigits 10 x := by
  rw [← h, ← toDigits_reverse, List.reverse_reverse]

theorem digitsRev_allZero : ∀ (j x : Nat), (digitsRev j x).all (· == '0') = true ↔ x % 10 ^ j = 0
  | 0, x => by simp [digitsRev, Nat.mod_one]
  | j + 1, x => by
    simp only [digitsRev, List.all_cons, Bool.and_eq_true]
    rw [digitsRev_allZero j (x / 10)]
    have hd := digitChar_zero_iff (x % 10) (Nat.mod_lt _ (by decide))
    have hm : x % 10 ^ (j + 1) = x % 10 + 10 * (x / 10 % 10 ^ j) := by
      rw [Nat.pow_succ', Nat.mod_mul]
    rw [hm]
    constructor
    · rintro ⟨h1, h2⟩
      have := hd.1 (by simpa using h1)
      omega
    · intro h
      refine ⟨by simpa using hd.2 (by omega), by omega⟩

theorem digitsRev_last (j x : Nat) (hj : 1 ≤ j) :
    (digitsRev j x).reverse = Nat.digitChar (x / 10 ^ (j - 1) % 10) :: (digitsRev (j - 1) x).reverse := by
  have h := digitsRev_append (j - 1) 1 x
  rw [show j - 1 + 1 = j by omega] at h
  rw [← h]
  simp [digitsRev]

theorem digit56789 : ∀ d, d < 10 → (Nat.digitChar d ∈ "56789".toList ↔ 5 ≤ d) := by decide
theorem digit05 : ∀ d, d < 10 → (Nat.digitChar d ∈ "05".toList ↔ d % 5 = 0) := by decide
theorem digit5 : ∀ d, d < 10 → (Nat.digitChar d = '5' ↔ d = 5) := by decide

/-- The low `j` digits as a number: the top one times `10^(j-1)` plus the rest. -/
theorem mod_top (x j : Nat) (hj : 1 ≤ j) :
    x % 10 ^ j = x % 10 ^ (j - 1) + 10 ^ (j - 1) * (x / 10 ^ (j - 1) % 10) := by
  conv => lhs; rw [show j = (j - 1) + 1 by omega, Nat.pow_succ]
  rw [Nat.mod_mul]

theorem top_iff (lo A t : Nat) (hlo : lo < A) (ht : t < 10) :
    (5 ≤ t ↔ lo + A * t ≥ 5 * A) ∧ (t = 5 ∧ lo = 0 ↔ lo + A * t = 5 * A) := by
  have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> constructor <;> constructor <;>
    intros <;> omega

/-- The rounding functions on the digit string of `x` with `k` kept digits agree with `roundDir`. -/
theorem roundObj_toDigits (m : Rounding) (neg : Bool) (x k : Nat) (hx : x ≠ 0) (hk : k < numDigits x) :
    roundObj m neg (Nat.toDigits 10 x) k =
      roundDir m neg (x / 10 ^ (numDigits x - k)) (x % 10 ^ (numDigits x - k)) (5 * 10 ^ (numDigits x - k - 1)) ∧
    (if (Nat.toDigits 10 x).take k = [] then ['0'] else (Nat.toDigits 10 x).take k) =
      Nat.toDigits 10 (x / 10 ^ (numDigits x - k)) := by
  generalize hj : numDigits x - k = j
  have hj1 : 1 ≤ j := by omega
  have hsplit := toDigits_split x j (by omega)
  rw [show numDigits x - j = k by omega] at hsplit
  have hA : (digitsRev k (x / 10 ^ j)).reverse.length = k := by simp [digitsRev_length]
  have hdrop : (Nat.toDigits 10 x).drop k = (digitsRev j x).reverse := by
    rw [hsplit, List.drop_left' hA]
  have htake : (Nat.toDigits 10 x).take k = (digitsRev k (x / 10 ^ j)).reverse := by
    rw [hsplit, List.take_left' hA]
  have hlast := digitsRev_last j x hj1
  have hlo := Nat.mod_lt x (Nat.pow_pos (n := j - 1) (show 0 < 10 by decide))
  have ht := Nat.mod_lt (x / 10 ^ (j - 1)) (show 0 < 10 by decide)
  have hmt := mod_top x j hj1
  obtain ⟨hup, hhalf⟩ := top_iff (x % 10 ^ (j - 1)) (10 ^ (j - 1)) (x / 10 ^ (j - 1) % 10) hlo ht
  -- the character at k
  have hgk : (Nat.toDigits 10 x).getD k ' ' = Nat.digitChar (x / 10 ^ (j - 1) % 10) := by
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hA, Nat.sub_self,
      hlast]
    rfl
  have hzero : allZerosS (Nat.toDigits 10 x) k = true ↔ x % 10 ^ j = 0 := by
    unfold allZerosS; rw [hdrop, List.all_reverse]; exact digitsRev_allZero j x
  have hexact : exactHalfS (Nat.toDigits 10 x) k = true ↔ x % 10 ^ j = 5 * 10 ^ (j - 1) := by
    unfold exactHalfS
    rw [hdrop, hlast]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_reverse, digitsRev_allZero, digit5 _ ht]
    rw [hmt, ← hhalf]
  have hprev : k ≠ 0 → (Nat.toDigits 10 x).getD (k - 1) ' ' = Nat.digitChar (x / 10 ^ j % 10) := by
    intro hk0
    rw [hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hA]; omega),
      List.getElem?_reverse (by rw [digitsRev_length]; omega)]
    rw [digitsRev_length, show k - 1 - (k - 1) = 0 by omega]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [digitsRev]
  have hq0 : k = 0 → x / 10 ^ j = 0 := by
    intro hk0
    apply Nat.div_eq_of_lt
    have := lt_pow_numDigits x
    rw [show j = numDigits x by omega]; exact this
  refine ⟨?_, ?_⟩
  · have hdown : (if allZerosS (Nat.toDigits 10 x) k then (0 : Int) else -1) =
        (if x % 10 ^ j = 0 then (0 : Int) else -1) := by
      by_cases h : x % 10 ^ j = 0
      · rw [if_pos (hzero.2 h), if_pos h]
      · rw [if_neg (fun h' => h (hzero.1 (by simpa using h'))), if_neg h]
    have hhu : (Nat.toDigits 10 x).getD k ' ' ∈ "56789".toList ↔ x % 10 ^ j ≥ 5 * 10 ^ (j - 1) := by
      rw [hgk, digit56789 _ ht, hup, hmt]
    have hex' : exactHalfS (Nat.toDigits 10 x) k = decide (x % 10 ^ j = 5 * 10 ^ (j - 1)) := by
      by_cases h : x % 10 ^ j = 5 * 10 ^ (j - 1)
      · simp [hexact.2 h, h]
      · simp only [h, decide_false]; cases hh : exactHalfS (Nat.toDigits 10 x) k
        · rfl
        · exact absurd (hexact.1 hh) h
    have hev : (k = 0 ∨ (Nat.toDigits 10 x).getD (k - 1) ' ' ∈ "02468".toList) ↔ x / 10 ^ j % 2 = 0 := by
      by_cases hk0 : k = 0
      · simp [hk0, hq0 hk0]
      · rw [hprev hk0, digitChar_even _ (Nat.mod_lt _ (by decide))]
        simp only [hk0, false_or]; omega
    have h05 : (k ≠ 0 ∧ (Nat.toDigits 10 x).getD (k - 1) ' ' ∉ "05".toList) ↔ x / 10 ^ j % 5 ≠ 0 := by
      by_cases hk0 : k = 0
      · simp [hk0, hq0 hk0]
      · rw [hprev hk0, digit05 _ (Nat.mod_lt _ (by decide))]
        simp only [ne_eq, hk0, not_false_eq_true, true_and]; omega
    unfold roundObj roundDir
    simp only [hdown, hex', ge_iff_le]
    cases m <;> simp only [decide_eq_true_eq] <;> (try simp only [hhu, ge_iff_le]) <;>
      (try simp only [hev]) <;> (try simp only [h05]) <;> (try rfl)
  · rw [htake]
    by_cases hk0 : k = 0
    · subst hk0; simp [digitsRev, hq0 rfl]
    · have hnd : numDigits (x / 10 ^ j) = k := by rw [numDigits_div (by omega) hx]; omega
      rw [digitsRev_rev_toDigits hnd]
      have : Nat.toDigits 10 (x / 10 ^ j) ≠ [] := Nat.toDigits_ne_nil
      simp [this]

/-! ## `fixObj` on a well-formed value is `fix` -/

theorem toDigits_zero_iff' (x : Nat) : Nat.toDigits 10 x = ['0'] ↔ x = 0 := by
  constructor
  · intro h
    have := digitsValue_toDigits x
    rw [h] at this; exact this.symm
  · rintro rfl; rfl

theorem digitsRev_mod : ∀ m x, digitsRev m x = digitsRev m (x % 10 ^ m)
  | 0, _ => rfl
  | m + 1, x => by
    simp only [digitsRev]
    have h1 : x % 10 ^ (m + 1) % 10 = x % 10 :=
      Nat.mod_mod_of_dvd x ⟨10 ^ m, by rw [Nat.pow_succ']⟩
    have h2 : x % 10 ^ (m + 1) / 10 % 10 ^ m = x / 10 % 10 ^ m := by
      rw [Nat.pow_succ', Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [h1, digitsRev_mod m (x / 10), digitsRev_mod m (x % 10 ^ (m + 1) / 10), h2]

theorem toDigits_mul_pow (x n : Nat) (hx : x ≠ 0) :
    Nat.toDigits 10 (x * 10 ^ n) = Nat.toDigits 10 x ++ List.replicate n '0' := by
  have hp := Nat.pow_pos (n := n) (show 0 < 10 by decide)
  have h1 := pow_numDigits_le hx
  have h2 := lt_pow_numDigits x
  have hnd : numDigits (x * 10 ^ n) = numDigits x + n := by
    have := numDigits_pos x
    apply numDigits_eq_of_bounds (by omega)
    · rw [show numDigits x + n - 1 = (numDigits x - 1) + n by omega, Nat.pow_add]
      exact Nat.mul_le_mul_right _ h1
    · rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right h2 hp
  rw [toDigits_split (x * 10 ^ n) n (by omega), hnd, show numDigits x + n - n = numDigits x by omega,
    Nat.mul_div_cancel _ hp, digitsRev_rev_toDigits rfl, digitsRev_mod n, Nat.mul_mod_left,
    digitsRev_zero, List.reverse_replicate]

theorem toDigits_dropLast (x : Nat) (hx : 10 ≤ x) :
    (Nat.toDigits 10 x).dropLast = Nat.toDigits 10 (x / 10) := by
  have hn : 1 < numDigits x := by
    refine Nat.lt_of_not_le (fun hc => ?_)
    have := (numDigits_le_iff (n := x) (k := 1) (by decide)).1 hc; omega
  rw [toDigits_split x 1 (by omega)]
  have hd : numDigits (x / 10 ^ 1) = numDigits x - 1 := numDigits_div hn (by omega)
  rw [digitsRev_rev_toDigits hd, Nat.pow_one]
  simp [digitsRev]

theorem dropWhile_zero_toDigits (r k : Nat) (hr : r ≠ 0) :
    (List.replicate k '0' ++ Nat.toDigits 10 r).dropWhile (· == '0') = Nat.toDigits 10 r := by
  induction k with
  | zero =>
    have hh := head_toDigits r
    have h1 := pow_numDigits_le hr
    have h2 := lt_pow_numDigits r
    have hq : 1 ≤ r / 10 ^ (numDigits r - 1) ∧ r / 10 ^ (numDigits r - 1) < 10 := by
      have := numDigits_pos r
      constructor
      · exact (Nat.le_div_iff_mul_le (Nat.pow_pos (show 0 < 10 by decide))).2 (by simpa using h1)
      · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0 < 10 by decide)), ← Nat.pow_succ']
        rw [Nat.succ_eq_add_one, show numDigits r - 1 + 1 = numDigits r by omega]; exact h2
    obtain ⟨hq1, hq2⟩ := hq
    have hne : Nat.digitChar (r / 10 ^ (numDigits r - 1)) ≠ '0' := by
      intro h; have := (digitChar_zero_iff _ hq2).1 h; omega
    cases h : Nat.toDigits 10 r with
    | nil => exact absurd h Nat.toDigits_ne_nil
    | cons a t =>
      rw [h] at hh
      simp only [List.headD_cons] at hh
      simp [List.dropWhile_cons, hh, hne]
  | succ k ih => simpa [List.replicate_succ, List.dropWhile_cons] using ih

theorem nan_drop (p m : Nat) (hm : m < numDigits p) :
    ((Nat.toDigits 10 p).drop (numDigits p - m)).dropWhile (· == '0') =
      if p % 10 ^ m = 0 then [] else Nat.toDigits 10 (p % 10 ^ m) := by
  rw [toDigits_split p m (by omega)]
  rw [List.drop_left' (by simp [digitsRev_length]), digitsRev_mod]
  generalize hr : p % 10 ^ m = r
  have hrl : r < 10 ^ m := hr ▸ Nat.mod_lt _ (Nat.pow_pos (show 0 < 10 by decide))
  by_cases h0 : r = 0
  · subst h0
    rw [digitsRev_zero, List.reverse_replicate]
    simp
  · rw [if_neg h0]
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hrl; omega
      · exact h
    have hle := (numDigits_le_iff (n := r) hm1).2 hrl
    have h := digitsRev_append (numDigits r) (m - numDigits r) r
    rw [show numDigits r + (m - numDigits r) = m by omega, div_pow_numDigits, digitsRev_zero] at h
    rw [← h, List.reverse_append, List.reverse_replicate, digitsRev_rev_toDigits rfl]
    exact dropWhile_zero_toDigits r _ h0

theorem fixNanObj_toPyObj (c : Ctx) (neg sig : Bool) (p : Nat) :
    fixNanObj c (Dec.nan neg sig p).toPyObj = (fixNan c neg sig p).toPyObj := by
  simp only [fixNanObj, fixNan, Dec.toPyObj]
  generalize c.prec - (if c.clamp = true then 1 else 0) = m
  by_cases hp : p = 0
  · subst hp; simp [numDigits_zero]
  · have hl : (Nat.toDigits 10 p).length = numDigits p := rfl
    simp only [hp, ↓reduceIte, hl, ne_eq, not_false_eq_true, and_true]
    by_cases hm : numDigits p > m
    · rw [if_pos hm, if_pos hm, nan_drop p m hm]
    · rw [if_neg hm, if_neg hm]; simp [hp]

theorem isAsciiDigit_toDigits (q : Nat) : (Nat.toDigits 10 q).all isAsciiDigit = true := by
  rw [List.all_eq_true]
  intro ch hch
  exact isAsciiDigit_iff.2 (mem_toDigits_isDigit hch)

theorem pyIntStr_toDigits (q : Nat) :
    pyIntStr (Nat.toDigits 10 q) = (do intLimit (numDigits q); pure q) := by
  simp only [pyIntStr, isAsciiDigit_toDigits, ↓reduceIte, digitsValue_toDigits]; rfl

theorem fixCarryObj_toDigits (c : Ctx) (hp : 1 ≤ c.prec) (q : Nat) (ch : Int) (dg : Nat) (em : Int)
    (hq : numDigits q = max dg 1) (fl : List Signal) :
    (fixCarryObj c (Nat.toDigits 10 q) ch em).run fl =
      ((fixCarry c q ch dg em).run fl).map (fun t => ((Nat.toDigits 10 t.1.1, t.1.2), t.2)) := by
  unfold fixCarryObj fixCarry
  by_cases hch : ch > 0
  · simp only [hch, ↓reduceIte, pyIntStr_toDigits, hq, incr]
    cases h1 : intLimit (max dg 1) with
    | error e => simp [liftPy, h1, StateT.run, bind, StateT.bind, Except.bind, Functor.map, Except.map]
    | ok u =>
      cases h2 : strLimit (q + 1) with
      | error e => simp [liftPy, h1, h2, StateT.run, bind, StateT.bind, Except.bind, Functor.map, Except.map, pure, Except.pure]
      | ok u2 =>
        have hl : (Nat.toDigits 10 (q + 1)).length = numDigits (q + 1) := rfl
        by_cases hg : numDigits (q + 1) > c.prec
        · have h10 : 10 ≤ q + 1 := by
            refine Nat.le_of_not_lt (fun hlt => ?_)
            have := (numDigits_le_iff (n := q + 1) (k := 1) (by decide)).2 (by rw [Nat.pow_one]; omega)
            omega
          simp [liftPy, h1, h2, hl, hg, toDigits_dropLast _ h10, StateT.run, bind, StateT.bind, Except.bind,
            Functor.map, Except.map, pure, Except.pure, StateT.pure]
        · simp [liftPy, h1, h2, hl, hg, StateT.run, bind, StateT.bind, Except.bind,
            Functor.map, Except.map, pure, Except.pure, StateT.pure]
  · simp [hch, StateT.run, pure, StateT.pure, Except.pure, Except.map]

theorem objTruthy_toPyObj_fin (neg : Bool) (q : Nat) (e : Int) :
    objTruthy (⟨neg, Nat.toDigits 10 q, .num e⟩ : PyObj) = !isZero (.fin neg q e) := by
  simp only [objTruthy, isZero]
  cases q with
  | zero => rfl
  | succ n =>
    have : Nat.toDigits 10 (n + 1) ≠ ['0'] := fun h => by have := (toDigits_zero_iff' _).1 h; omega
    simp [this]

theorem objTruthy_toPyObj (d : Dec) : objTruthy d.toPyObj = !isZero d := by
  cases d with
  | fin neg q e => exact objTruthy_toPyObj_fin neg q e
  | inf n => rfl
  | nan n s p => cases s <;> rfl

theorem fixCarryObj_eq (c : Ctx) (hp : 1 ≤ c.prec) (q : Nat) (ch : Int) (dg : Nat) (em : Int)
    (hq : numDigits q = max dg 1) :
    fixCarryObj c (Nat.toDigits 10 q) ch em =
      (fun t => (Nat.toDigits 10 t.1, t.2)) <$> fixCarry c q ch dg em := by
  funext fl
  have h := fixCarryObj_toDigits c hp q ch dg em hq fl
  simp only [StateT.run] at h
  rw [h]; rfl

theorem map_ite' {α β : Type} (f : α → β) (c : Prop) [Decidable c] (a b : DM α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by
  split <;> rfl

theorem fixFinishObj_eq (c : Ctx) (neg : Bool) (q : Nat) (em ch : Int) (sub : Bool) :
    fixFinishObj c neg (Nat.toDigits 10 q) em ch sub = Dec.toPyObj <$> fixFinish c neg q em ch sub := by
  unfold fixFinishObj fixFinish
  have h1 : (⟨neg, Nat.toDigits 10 q, .num em⟩ : PyObj) = (Dec.fin neg q em).toPyObj := rfl
  by_cases hem : em > c.etop <;>
    simp only [hem, ↓reduceIte, map_bind, map_pure, bind_assoc, pure_bind, h1, objTruthy_toPyObj,
      Bool.not_not, map_ite']

theorem fixDigitsObj_eq (co : Nat) (e em : Int) :
    fixDigitsObj (Nat.toDigits 10 co) e em =
      (Nat.toDigits 10 (fixDigits co e em).1, (fixDigits co e em).2) := by
  unfold fixDigitsObj fixDigits
  have hl : (Nat.toDigits 10 co).length = numDigits co := rfl
  rw [hl]
  dsimp only
  split <;> rfl

theorem fixRoundObj_eq (c : Ctx) (hp : 1 ≤ c.prec) (neg : Bool) (co : Nat) (e em : Int) (sub : Bool)
    (hco : co ≠ 0) (he : e < em) :
    fixRoundObj c neg (Nat.toDigits 10 co) e em sub = Dec.toPyObj <$> fixRound c neg co e em sub := by
  unfold fixRoundObj fixRound
  rw [fixDigitsObj_eq]
  generalize hP : fixDigits co e em = P
  have hP1 : P.1 ≠ 0 ∧ P.2 < numDigits P.1 := by
    rw [← hP]; unfold fixDigits
    dsimp only
    split
    · exact ⟨by decide, by decide⟩
    · rename_i hneg
      refine ⟨hco, ?_⟩
      show (↑(numDigits co) + e - em).toNat < numDigits co
      omega
  obtain ⟨hr, hc⟩ := roundObj_toDigits c.rounding neg P.1 P.2 hP1.1 hP1.2
  simp only [roundKeep]
  rw [hr, hc]
  have hq : numDigits (P.1 / 10 ^ (numDigits P.1 - P.2)) = max P.2 1 := by
    by_cases h2 : P.2 = 0
    · rw [h2, Nat.sub_zero, div_pow_numDigits]; rfl
    · rw [numDigits_div (by omega) hP1.1]; omega
  rw [fixCarryObj_eq c hp _ _ P.2 em hq, bind_map_left, map_bind]
  congr 1; funext t
  exact fixFinishObj_eq c neg _ _ _ sub

/-- On the attributes of a well-formed value, the raw `_fix` is `fix` (decimal-fix-exact). -/
theorem fixObj_toPyObj (c : Ctx) (hp : 1 ≤ c.prec) (d : Dec) :
    fixObj c d.toPyObj = Dec.toPyObj <$> fix c d := by
  cases d with
  | nan neg sig p =>
    have hx : fixObj c (Dec.nan neg sig p).toPyObj = pure (fixNanObj c (Dec.nan neg sig p).toPyObj) := by
      cases sig <;> rfl
    rw [hx, fixNanObj_toPyObj]; rfl
  | inf n => rfl
  | fin neg co e =>
    have hl : (Nat.toDigits 10 co).length = numDigits co := rfl
    simp only [Dec.toPyObj, fixObj, fix, hl, toDigits_zero_iff']
    by_cases h0 : co = 0
    · subst h0
      simp only [↓reduceIte]
      split <;> simp only [map_bind, map_pure, map_ite'] <;> rfl
    · simp only [h0, ↓reduceIte]
      by_cases hov : (numDigits co : Int) + e - c.prec > c.etop
      · simp only [hov, ↓reduceIte, map_bind, map_pure]; rfl
      · simp only [hov, ↓reduceIte]
        generalize decide ((numDigits co : Int) + e - c.prec < c.etiny) = sub
        by_cases hlt : e < (if sub = true then c.etiny else (numDigits co : Int) + e - c.prec)
        · simp only [hlt, ↓reduceIte]
          exact fixRoundObj_eq c hp neg co e _ _ h0 hlt
        · simp only [hlt, ↓reduceIte, map_ite', map_bind, map_pure]
          rw [show (Dec.fin neg (co * 10 ^ (e - c.etop).toNat) c.etop).toPyObj =
              ⟨neg, Nat.toDigits 10 co ++ List.replicate (e - c.etop).toNat '0', .num c.etop⟩ by
            simp only [Dec.toPyObj, toDigits_mul_pow co _ h0]]
          rfl

/-! ## The theorems -/

theorem convSyntax_run (c : Ctx) (fl : List Signal) :
    (do let r ← raiseError c [] .conversionSyntax; return (r.getD nanD).toPyObj : DM PyObj).run fl =
      afterSig c .invalidOperation fl nanD.toPyObj := by
  have hn : Signal.invalidOperation.name = "InvalidOperation" := rfl
  by_cases ht : Signal.invalidOperation ∈ c.traps <;>
    simp [raiseError, Cond.signal, handle, afterSig, ht, addFlag, hn, StateT.run, bind, StateT.bind,
      Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift]
  all_goals (by_cases hm : Signal.invalidOperation ∈ fl <;> simp [hm])

/-- A NaN whose diagnostic is longer than `prec - clamp` digits (`d._isnan() and len(d._int) >
self.prec - self.clamp` on a well-formed value: the payload `0` is the empty string). -/
def nanTooLongD (c : Ctx) : Dec → Bool
  | .nan _ _ p => p ≠ 0 && decide (numDigits p > c.prec - (if c.clamp then 1 else 0))
  | _ => false

theorem nanTooLong_toPyObj (c : Ctx) (d : Dec) : nanTooLong c d.toPyObj = nanTooLongD c d := by
  cases d with
  | fin _ _ _ => rfl
  | inf _ => rfl
  | nan n s p =>
    by_cases hp : p = 0
    · subst hp; cases s <;> simp [nanTooLong, nanTooLongD, Dec.toPyObj]
    · have hl : (Nat.toDigits 10 p).length = numDigits p := rfl
      cases s <;> simp [nanTooLong, nanTooLongD, Dec.toPyObj, hp, hl]

/-- `Context.create_decimal(num)` for every context (`prec >= 1`, a type invariant), flag state and
argument: (1) a str with surrounding whitespace or an underscore signals ConversionSyntax (raising
InvalidOperation when trapped, else flagging it and returning `_NaN`, unfixed) without parsing;
(2) otherwise `Decimal(num, context=self)`'s exception, or its object `o`: a NaN whose diagnostic
is longer than `prec - clamp` signals ConversionSyntax the same way, anything else is
`o._fix(self)` on `o`'s raw attributes; (3) when `o` is the attributes of a value `d` (every str,
int, Decimal and float argument, and every tuple of int digits), that is `nanTooLongD` or exactly
`fix self d` (decimal-fix-exact) with its flags, so `create_decimal('12345')` at prec 3 is
`1.23E+4` with Inexact and Rounded, `'NaN1234'` at prec 3 is ConversionSyntax, and `'sNaN0001'` is
`sNaN1`; (4) `_fix` on the raw attributes is `fix` exactly when they are a value's. -/
def CreateDecimalExact : Prop :=
  ∀ (c : Ctx), 1 ≤ c.prec → ∀ fl : List Signal,
    (∀ s : List Char, wsOrUnderscore (.str s) = true →
      (createDecimal c (.str s)).run fl = afterSig c .invalidOperation fl nanD.toPyObj) ∧
    (∀ a : NewArg, wsOrUnderscore a = false →
      (createDecimal c a).run fl =
        match (pyNew c a).run fl with
        | .error e => .error e
        | .ok (o, fl') =>
          if nanTooLong c o then afterSig c .invalidOperation fl' nanD.toPyObj else (fixObj c o).run fl') ∧
    (∀ (a : NewArg) (d : Dec) (fl' : List Signal), wsOrUnderscore a = false →
      (pyNew c a).run fl = .ok (d.toPyObj, fl') →
      (createDecimal c a).run fl =
        if nanTooLongD c d then afterSig c .invalidOperation fl' nanD.toPyObj
        else ((fix c d).run fl').map (fun p => (p.1.toPyObj, p.2))) ∧
    (∀ d : Dec, fixObj c d.toPyObj = Dec.toPyObj <$> fix c d)

theorem createDecimalExact_proven : CreateDecimalExact := by
  intro c hp fl
  have h2 : ∀ a : NewArg, wsOrUnderscore a = false →
      (createDecimal c a).run fl =
        match (pyNew c a).run fl with
        | .error e => .error e
        | .ok (o, fl') =>
          if nanTooLong c o then afterSig c .invalidOperation fl' nanD.toPyObj else (fixObj c o).run fl' := by
    intro a ha
    simp only [createDecimal, ha, Bool.false_eq_true, ↓reduceIte]
    show (pyNew c a >>= _).run fl = _
    rw [StateT.run_bind]
    cases h : (pyNew c a).run fl with
    | error e => rfl
    | ok r =>
      obtain ⟨o, fl'⟩ := r
      simp only [bind, Except.bind]
      by_cases hn : nanTooLong c o = true
      · simp only [hn, ↓reduceIte]; exact convSyntax_run c fl'
      · simp only [hn, ↓reduceIte, Bool.false_eq_true]
  refine ⟨fun s hs => ?_, h2, fun a d fl' ha hd => ?_, fixObj_toPyObj c hp⟩
  · simp only [createDecimal, hs, ↓reduceIte]; exact convSyntax_run c fl
  · rw [h2 a ha, hd]
    simp only [nanTooLong_toPyObj, fixObj_toPyObj c hp, StateT.run_map]
    rfl

/-- `Decimal(value, context)` for every context (the argument or `getcontext()`) and flag state:
a str whose stripped, underscore-free text does not match `_parser` signals ConversionSyntax
(InvalidOperation raised when trapped, else flagged with `_NaN` returned); a matching numeral is
`(-1)**sign * int(intpart+fracpart) * 10**(exp - len(fracpart))`, raising the int-limit
`ValueError` for an exponent or digit string of more than 4300 digits (the exponent first); an
infinity spelling the signed infinity; a NaN its kind with payload `int(diag)` (more than 4300
diagnostic digits raise); none of these touch the flags. An int is `+-|n|E0` (the str limit past
4300 digits), a Decimal is copied, a list or tuple of other than three items raises
ValueError('Invalid tuple size ...'), a three-item one is the tuple branch's attributes (no flag,
the context unread; for a finite digits sequence exactly `pyFromTuple`'s), its digits iterator is
consumed one checked digit at a time (an invalid digit raises the digit ValueError before the
iterator's own exception is reached; once all yielded digits are valid, the iterator's exception
propagates), and an infinity never iterates the digits; a float signals FloatOperation (raised when trapped, else flagged) and is then
`from_float`'s exact value (decimal-from-float-exact), anything else raises TypeError (or what
its `repr()` raises). -/
def NewExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal),
    (∀ s : List Char, pyMatch ((strip s).filter (· ≠ '_')) = none →
      (pyNew c (.str s)).run fl = afterSig c .invalidOperation fl nanD.toPyObj) ∧
    (∀ (s : List Char) (neg : Bool) (ip fr : List Char) (ex : Option (Bool × List Char)),
      pyMatch ((strip s).filter (· ≠ '_')) = some (.num neg ip fr ex) →
      (pyNew c (.str s)).run fl =
        match ex with
        | some (_, ds) =>
          if ds.length > maxStrDigits then .error (.valueError (limitToIntMsg ds.length))
          else if (ip ++ fr).length > maxStrDigits then .error (.valueError (limitToIntMsg (ip ++ fr).length))
          else .ok ((Dec.fin neg (digitsValue (ip ++ fr))
            ((if ex.map Prod.fst = some true then -(digitsValue ds : Int) else digitsValue ds) - fr.length)).toPyObj, fl)
        | none =>
          if (ip ++ fr).length > maxStrDigits then .error (.valueError (limitToIntMsg (ip ++ fr).length))
          else .ok ((Dec.fin neg (digitsValue (ip ++ fr)) (0 - fr.length)).toPyObj, fl)) ∧
    (∀ (s : List Char) (neg : Bool), pyMatch ((strip s).filter (· ≠ '_')) = some (.inf neg) →
      (pyNew c (.str s)).run fl = .ok ((Dec.inf neg).toPyObj, fl)) ∧
    (∀ (s : List Char) (neg sig : Bool) (dg : List Char),
      pyMatch ((strip s).filter (· ≠ '_')) = some (.nan neg sig dg) →
      (pyNew c (.str s)).run fl =
        if (if dg = [] then 1 else dg.length) > maxStrDigits then
          .error (.valueError (limitToIntMsg (if dg = [] then 1 else dg.length)))
        else .ok ((Dec.nan neg sig (digitsValue dg)).toPyObj, fl)) ∧
    (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits →
      (pyNew c (.int n)).run fl = .ok ((Dec.fin (decide (n < 0)) n.natAbs 0).toPyObj, fl)) ∧
    (∀ n : Int, maxStrDigits < numDigits n.natAbs →
      (pyNew c (.int n)).run fl = .error (.valueError limitToStrMsg)) ∧
    (∀ d : Dec, (pyNew c (.dec d)).run fl = .ok (d.toPyObj, fl)) ∧
    (∀ n sg ds e, n ≠ 3 → (pyNew c (.tuple n sg ds e)).run fl = .error (.valueError tupleSizeMsg)) ∧
    (∀ sg ds e, (pyNew c (.tuple 3 sg (.ofOption ds) e)).run fl = (pyFromTuple sg ds e).map (·, fl)) ∧
    (∀ sg (b : Bool) ds, pySign sg = .ok b →
      (pyNew c (.tuple 3 sg ds (.str "F"))).run fl = .ok (⟨b, ['0'], .inf⟩, fl)) ∧
    (∀ sg (b : Bool) items x e, pySign sg = .ok b → e ≠ .str "F" →
      (∀ d ∈ items, ∃ v, d.asInt? = some v ∧ 0 ≤ v ∧ v ≤ 9) →
      (pyNew c (.tuple 3 sg (.iter items (some x)) e)).run fl = .error x) ∧
    (∀ sg (b : Bool) items st e, pySign sg = .ok b → e ≠ .str "F" →
      (∃ d ∈ items, ∀ v, d.asInt? = some v → v < 0 ∨ 9 < v) →
      (pyNew c (.tuple 3 sg (.iter items st) e)).run fl = .error (.valueError
        "The second value in the tuple must be composed of integers in the range 0 through 9.")) ∧
    (∀ (f : F64) (d : Dec), fromFloatArg (.float f) = .ok d →
      (pyNew c (.float f)).run fl = afterSig c .floatOperation fl d.toPyObj) ∧
    (∀ r, (pyNew c (.other r)).run fl = .error (pctExc r (.typeError "~Cannot convert to Decimal")))

theorem newExact_proven : NewExact := by
  intro c fl
  obtain ⟨h4, h5, _, h8, _, _, _⟩ := fromNumberExact_proven c fl
  refine ⟨fun s hm => ?_, fun s neg ip fr ex hm => ?_, fun s neg hm => ?_, fun s neg sig dg hm => ?_,
    fun n hn => ?_, fun n hn => ?_, fun d => rfl, fun n sg ds e hn => ?_, fun sg ds e => ?_,
    fun sg b ds hb => ?_, fun sg b items x e hb he hd => ?_, fun sg b items st e hb he hd => ?_,
    fun f d hd => ?_, fun r => rfl⟩
  · simp only [pyNew, hm]; exact convSyntax_run c fl
  · simp only [pyNew, hm, pyParse, pyNum]
    cases ex with
    | none =>
      by_cases hl : maxStrDigits < ip.length + fr.length <;>
        simp [hl, intLimit, liftPy, StateT.run, bind, Except.bind, pure, Except.pure, Functor.map,
          Except.map, StateT.bind, StateT.pure]
    | some p =>
      obtain ⟨eneg, ds⟩ := p
      by_cases hd : maxStrDigits < ds.length
      · simp [hd, intLimit, liftPy, StateT.run, bind, Except.bind, pure, Except.pure, Functor.map,
          Except.map, StateT.bind, StateT.pure]
      · by_cases hl : maxStrDigits < ip.length + fr.length <;>
          simp [hd, hl, intLimit, liftPy, StateT.run, bind, Except.bind, pure, Except.pure, Functor.map,
            Except.map, StateT.bind, StateT.pure]
  · simp only [pyNew, hm]
    unfold pyParse; rw [hm]
    rfl
  · simp only [pyNew, hm, pyParse, pyNanVal]
    by_cases hdg : dg = []
    · subst hdg
      simp [intLimit, maxStrDigits, liftPy, StateT.run, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map, StateT.bind, StateT.pure]
    by_cases hl : maxStrDigits < dg.length <;>
      simp [hdg, hl, intLimit, liftPy, StateT.run, bind, Except.bind, pure, Except.pure, Functor.map,
        Except.map, StateT.bind, StateT.pure]
  · exact h4 n hn
  · exact h5 n hn
  · simp only [pyNew, hn, ne_eq, not_false_eq_true, ↓reduceIte]; rfl
  · simp only [pyNew, liftPy, ne_eq, not_true_eq_false, ↓reduceIte, pyFromTupleIt_ofOption]
    cases pyFromTuple sg ds e <;> rfl
  · simp only [pyNew, liftPy, ne_eq, not_true_eq_false, ↓reduceIte, pyFromTupleIt, hb]
    rfl
  · have hc : ∀ acc, collectIt items (some x) acc = .error x := by
      induction items with
      | nil => intro acc; rfl
      | cons d rest ih =>
        intro acc
        obtain ⟨v, hv, h0, h9⟩ := hd d (List.mem_cons_self ..)
        simp only [collectIt, hv, h0, h9, and_self, ↓reduceIte]
        exact ih (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')) _
    simp only [pyNew, liftPy, ne_eq, not_true_eq_false, ↓reduceIte, pyFromTupleIt, hb, he, hc,
      bind, Except.bind, StateT.run, StateT.bind, StateT.lift]
    rfl
  · have hc : ∀ acc, collectIt items st acc = .error (.valueError
        "The second value in the tuple must be composed of integers in the range 0 through 9.") := by
      induction items with
      | nil => obtain ⟨d, hd, _⟩ := hd; cases hd
      | cons d rest ih =>
        intro acc
        by_cases hbad : ∀ v, d.asInt? = some v → v < 0 ∨ 9 < v
        · simp only [collectIt]
          cases hv : d.asInt? with
          | none => rfl
          | some v =>
            have := hbad v hv
            simp only; rw [if_neg (by omega)]
        · obtain ⟨d', hd', hb'⟩ := hd
          rcases List.mem_cons.1 hd' with rfl | hr
          · exact absurd hb' hbad
          · simp only [collectIt]
            cases hv : d.asInt? with
            | none => rfl
            | some v =>
              simp only
              split
              · exact ih ⟨d', hr, hb'⟩ _
              · rfl
    simp only [pyNew, liftPy, ne_eq, not_true_eq_false, ↓reduceIte, pyFromTupleIt, hb, he, hc,
      bind, Except.bind, StateT.run, StateT.bind, StateT.lift]
    rfl
  · rw [show pyNew c (.float f) = fromNumber c (.float f) from rfl, h8 f d hd]
    unfold afterSig; rfl

end PyLean.Decimal
