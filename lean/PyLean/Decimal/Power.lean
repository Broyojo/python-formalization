import PyLean.Decimal.ExpLog
import PyLean.Decimal.Convert
import PyLean.Decimal.IsInt

/-!
`Decimal.sqrt`, `exp`, `ln`, `log10`, `_ln_exp_bound`, `_log10_exp_bound`, `_power_exact`,
`_power_modulo`, `__pow__`, `__rpow__` of `Lib/_pydecimal.py` and the `Context` methods that call
them, over the fixed-point helpers of `ExpLog.lean`.

`exp`, `ln`, `log10` and `**` read the `_log10_digits` cache through `_dexp`, `_dlog`, `_dlog10`
and `_dpower`, so they run in `DC`: the context flags (`DM`) over the cache state (`MS`). An
exception keeps the cache it leaves behind, as `MS` does, and drops the flags, as `DM` does.

The `while True` loops that raise the working precision until the result is unambiguously
roundable (`exp`, `ln`, `log10`, `**`) and Newton's loops (`sqrt`, `_power_exact`) run on fuel;
`PyExc.modelFuel` is never a Python outcome. `_shallow_copy` shares the flags and traps with the
original context, so `ans._fix(context)` after `context._set_rounding(ROUND_HALF_EVEN)` is `fix`
under `{c with rounding := .halfEven}` with the caller's flags.
-/

namespace PyLean.Decimal

open PyLean

/-! ## The flags-over-cache monad -/

/-- Flags over the `_log10_digits` cache. -/
abbrev DC := StateT (List Signal) MS

/-- A flag-only computation inside `DC`. -/
def liftDM {α : Type} (x : DM α) : DC α := fun fl => liftMS (x.run fl)

/-- A cache-only computation inside `DC`. -/
def liftMSc {α : Type} (x : MS α) : DC α := fun fl => (fun a => (a, fl)) <$> x

/-- `_One`, `_Zero`, `_Infinity`, `_NegativeInfinity`, _pydecimal.py:6487-6491. -/
def oneD : Dec := .fin false 1 0
def zeroD : Dec := .fin false 0 0

/-- The context `_shallow_copy()` + `_set_rounding(ROUND_HALF_EVEN)` gives (flags and traps
shared). -/
def Ctx.halfEven (c : Ctx) : Ctx := { c with rounding := .halfEven }

/-- `coeff % (5*10**(len(str(coeff))-p-1))` is non-zero: the loop exit of `exp` (:3161),
`ln` (:3296), `log10` (:3377) and `__pow__` (:2486), with `abs(coeff)` for the logarithms. -/
def unambiguous (coeff : Int) (p : Nat) (useAbs : Bool) : Py Bool := do
  let l ← lenStr (if useAbs then (coeff.natAbs : Int) else coeff)
  let m ← pow10 (l - p - 1)
  return coeff % (5 * m) ≠ 0

/-- Fuel for the precision-raising loops of `exp`, `ln`, `log10`, from the working precision
`start` of the first pass (`p + 3` for `exp` and `**`, `places` for the logarithms); each pass
adds 3. It covers every run: a pass whose working precision `w` has `w + 2 >= 4300` always raises
(`_iexp`'s or `_ilog`'s `len(str(M))`, or `_log10_digits`), so a run makes at most
`(4300 - start) / 3 + 1` passes (`expRun_fuel`, `logRun_fuel` in `PowerProps.lean`, `powRun_fuel`
in `PowExact.lean`: a pass of `__pow__` with `w + 3 >= 4300` raises or breaks). -/
def loopFuel (start : Int) : Nat := (4300 - start).toNat + 1

/-- `context._raise_error(InvalidOperation, msg)` (_pydecimal.py:4105-4125): the flag, then the
trap, which raises `InvalidOperation(msg)` with the explanation the caller passed; untrapped,
`InvalidOperation.handle` gives `NaN`. -/
def invalidMsg (c : Ctx) (msg : String) : DM Dec := do
  modify (fun fl => if Signal.invalidOperation ∈ fl then fl else fl ++ [.invalidOperation])
  if Signal.invalidOperation ∈ c.traps then throw (.named "InvalidOperation" msg)
  return .nan false false 0

/-! ## `sqrt` -/

/-- Newton's loop of `sqrt`, _pydecimal.py:2846-2854: `q = c//n; if n <= q: break; n = n + q >> 1`
(`n` stays positive, see `SqrtCorrect`; `c//0` would raise). -/
def sqrtNewton (c : Nat) : Nat → Nat → Py Nat
  | 0, _ => .error .modelFuel
  | k + 1, n =>
    if n = 0 then .error (.zeroDivisionError "integer division or modulo by zero")
    else
      let q := c / n
      if n ≤ q then .ok n else sqrtNewton c k ((n + q) / 2)

/-- The positive finite part of `sqrt`, _pydecimal.py:2823-2878: `(n, e)` before `_fix`. -/
def sqrtCore (prec0 : Nat) (co : Nat) (ex : Int) : Py (Nat × Int) := do
  let prec := prec0 + 1
  let (_, oc, oe) ← workRep (.fin false co ex)
  let e0 := oe / 2                              -- op.exp >> 1
  let ln := numDigits co                        -- len(self._int)
  let (c, l) : Nat × Nat := if oe % 2 ≠ 0 then (oc * 10, ln / 2 + 1) else (oc, (ln + 1) / 2)
  let shift : Int := prec - l
  let (c, exact) : Nat × Bool :=
    if shift ≥ 0 then (c * 100 ^ shift.toNat, true)
    else (c / 100 ^ (-shift).toNat, c % 100 ^ (-shift).toNat = 0)
  let e := e0 - shift
  let n ← sqrtNewton c (10 ^ prec + 2) (10 ^ prec)
  let exact := exact && n * n = c
  let (n, e) : Nat × Int :=
    if exact then
      (if shift ≥ 0 then n / 10 ^ shift.toNat else n * 10 ^ (-shift).toNat, e + shift)
    else (if n % 5 = 0 then n + 1 else n, e)
  strLimit n
  return (n, e)

/-- `Decimal.sqrt`, _pydecimal.py:2781-2878. -/
def sqrtD (c : Ctx) (a : Dec) : DM Dec := do
  if isSpecial a then
    if let some ans ← checkNans c a none then return ans
    if isinfinity a = 1 then return a
  match a with
  | .fin neg co ex =>
    if co = 0 then return ← fix c (.fin neg 0 (ex / 2))
    if neg then return ← invalidMsg c "sqrt(-x), x > 0"
    let (n, e) ← liftPy (sqrtCore c.prec co ex)
    fix c.halfEven (.fin false n e)
  | _ => invalidMsg c "sqrt(-x), x > 0"      -- -Infinity: `self._sign == 1`

/-! ## `exp` -/

/-- The `while True` loop of `exp`, _pydecimal.py:3158-3163. -/
def expLoop (cc e : Int) (p : Nat) : Nat → Int → MS (Int × Int)
  | 0, _ => throw .modelFuel
  | k + 1, extra => do
    let (coeff, exp) ← pyDexp cc e (p + extra)
    if ← liftMS (unambiguous coeff p false) then return (coeff, exp)
    else expLoop cc e p k (extra + 3)

/-- `Decimal.exp`, _pydecimal.py:3101-3174. -/
def expD (c : Ctx) (a : Dec) : DC Dec := do
  if let some ans ← liftDM (checkNans c a none) then return ans
  if isinfinity a = -1 then return zeroD
  if !decBool a then return oneD
  if isinfinity a = 1 then return a
  match a with
  | .fin neg co ex =>
    let p := c.prec
    let adj := a.adjusted
    -- `and` short-circuits: each `len(str(...))` runs only for its sign
    let big1 ← if !neg then do pure (decide (adj > (← liftDM (liftPy (lenStr ((c.emax + 1) * 3)))))) else pure false
    let big2 ← if neg then do pure (decide (adj > (← liftDM (liftPy (lenStr ((-c.etiny + 1) * 3)))))) else pure false
    let ans ← if big1 then pure (Dec.fin false 1 (c.emax + 1))
      else if big2 then pure (Dec.fin false 1 (c.etiny - 1))
      else if !neg ∧ adj < -(p : Int) then pure (Dec.fin false (10 ^ p + 1) (-(p : Int)))
      else if neg ∧ adj < -(p : Int) - 1 then pure (Dec.fin false (10 ^ (p + 1) - 1) (-(p : Int) - 1))
      else do
        let (_, oc, oe) ← liftDM (liftPy (workRep a))
        let cc : Int := if neg then -(oc : Int) else oc
        let (coeff, exp) ← liftMSc (expLoop cc oe p (loopFuel ((p : Int) + 3)) 3)
        liftDM (liftPy (strLimit coeff.natAbs))
        pure (Dec.fin false coeff.toNat exp)
    liftDM (fix c.halfEven ans)
  | _ => return a

/-! ## `_ln_exp_bound`, `_log10_exp_bound` -/

/-- Python's `<` on two strings: code-point lexicographic order. -/
def strLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: s, y :: t => if x < y then true else if x = y then strLt s t else false

/-- `Decimal._ln_exp_bound`, _pydecimal.py:3232-3254. -/
def lnExpBound : Dec → Py Int
  | .fin _ co ex => do
    let adj : Int := ex + numDigits co - 1
    if adj ≥ 1 then return (← lenStr (Int.fdiv (adj * 23) 10)) - 1
    if adj ≤ -2 then return (← lenStr (Int.fdiv ((-1 - adj) * 23) 10)) - 1
    let (_, c, e) ← workRep (.fin false co ex)
    let t ← pow10 (-e)
    if adj = 0 then
      let num ← pyStrInt (c - t)
      let den ← pyStrInt c
      return (num.length : Int) - den.length - (if strLt num den then 1 else 0)
    let s ← pyStrInt (t - c)
    return e + s.length - 1
  | _ => .error (.typeError "~special operand (not reached)")

/-- `Decimal._log10_exp_bound`, _pydecimal.py:3307-3335. -/
def log10ExpBound : Dec → Py Int
  | .fin _ co ex => do
    let adj : Int := ex + numDigits co - 1
    if adj ≥ 1 then return (← lenStr adj) - 1
    if adj ≤ -2 then return (← lenStr (-1 - adj)) - 1
    let (_, c, e) ← workRep (.fin false co ex)
    let t ← pow10 (-e)
    if adj = 0 then
      let num ← pyStrInt (c - t)
      let den ← pyStrInt (231 * c)
      return (num.length : Int) - den.length - (if strLt num den then 1 else 0) + 2
    let num ← pyStrInt (t - c)
    return num.length + e - (if strLt num "231".toList then 1 else 0) - 1
  | _ => .error (.typeError "~special operand (not reached)")

/-! ## `ln`, `log10` -/

/-- The `while True` loop of `ln`, _pydecimal.py:3292-3298, and of `log10`, :3373-3379. -/
def logLoop (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat) : Nat → Int → MS Int
  | 0, _ => throw .modelFuel
  | k + 1, places => do
    let coeff ← f cc e places
    if ← liftMS (unambiguous coeff p true) then return coeff
    else logLoop f cc e p k (places + 3)

/-- The value a log loop builds, `_dec_from_triple(int(coeff<0), str(abs(coeff)), -places)`
with the `places` it stopped at. -/
def logLoopP (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat) : Nat → Int → MS (Int × Int)
  | 0, _ => throw .modelFuel
  | k + 1, places => do
    let coeff ← f cc e places
    if ← liftMS (unambiguous coeff p true) then return (coeff, places)
    else logLoopP f cc e p k (places + 3)

/-- `Decimal.ln`, _pydecimal.py:3257-3305. -/
def lnD (c : Ctx) (a : Dec) : DC Dec := do
  if let some ans ← liftDM (checkNans c a none) then return ans
  if !decBool a then return .inf true
  if isinfinity a = 1 then return .inf false
  if cmpVal a oneD = .eq then return zeroD
  if a.neg then return ← liftDM (invalidMsg c "ln of a negative value")
  let (_, oc, oe) ← liftDM (liftPy (workRep a))
  let p := c.prec
  let b ← liftDM (liftPy (lnExpBound a))
  let places := (p : Int) - b + 2
  let (coeff, places) ← liftMSc (logLoopP pyDlog oc oe p (loopFuel places) places)
  liftDM (liftPy (strLimit coeff.natAbs))
  liftDM (fix c.halfEven (.fin (coeff < 0) coeff.natAbs (-places)))

/-- `self._int[0] == '1' and self._int[1:] == '0'*(len(self._int) - 1)`: the coefficient is a
power of ten. -/
def isTenPow (co : Nat) : Bool :=
  match Nat.toDigits 10 co with
  | d :: rest => d == '1' && rest == List.replicate rest.length '0'
  | [] => false

/-- `Decimal.log10`, _pydecimal.py:3337-3386. -/
def log10D (c : Ctx) (a : Dec) : DC Dec := do
  if let some ans ← liftDM (checkNans c a none) then return ans
  if !decBool a then return .inf true
  if isinfinity a = 1 then return .inf false
  if a.neg then return ← liftDM (invalidMsg c "log10 of a negative value")
  match a with
  | .fin _ co ex =>
    let ans ← if isTenPow co then liftDM (liftPy (pyFromInt (ex + numDigits co - 1)))
      else do
        let (_, oc, oe) ← liftDM (liftPy (workRep a))
        let p := c.prec
        let b ← liftDM (liftPy (log10ExpBound a))
        let places := (p : Int) - b + 2
        let (coeff, places) ← liftMSc (logLoopP pyDlog10 oc oe p (loopFuel places) places)
        liftDM (liftPy (strLimit coeff.natAbs))
        pure (Dec.fin (coeff < 0) coeff.natAbs (-places))
    liftDM (fix c.halfEven ans)
  | _ => return a

/-! ## `_power_exact` -/

def assertErr : PyExc := .named "AssertionError" "~"

/-- `b**e` for an int exponent; a negative one is a float (not reached, see the callers). -/
def ipow (b e : Int) : Py Int :=
  if e < 0 then .error (.typeError "~int**negative is a float (outside the int model)")
  else .ok (b ^ e.toNat)

/-- `while xc % 10 == 0: xc //= 10; xe += 1`, _pydecimal.py:2164-2166, :2170-2172 and :2179-2181
(`xc == 0` never leaves the loop: fuel). -/
def strip10 : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | k + 1, xc, xe => if xc % 10 = 0 then strip10 k (xc / 10) (xe + 1) else .ok (xc, xe)

/-- `while m % q == n % q == 0: m //= q; n //= q`, _pydecimal.py:2295-2300. -/
def stripCommon (q : Int) : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | k + 1, m, n => if m % q = 0 ∧ n % q = 0 then stripCommon q k (m / q) (n / q) else .ok (m, n)

/-- `while xc % 5 == 0: xc //= 5; e -= 1`, _pydecimal.py:2252-2254. -/
def strip5p : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | k + 1, xc, e => if xc % 5 = 0 then strip5p k (xc / 5) (e - 1) else .ok (xc, e)

/-- Newton's `n`th-root loop, _pydecimal.py:2314-2319: `(a, q, r)` at the break. -/
def rootNewton (xc n : Int) : Nat → Int → Py (Int × Int × Int)
  | 0, _ => .error .modelFuel
  | k + 1, a => do
    let d ← ipow a (n - 1)
    if d = 0 then throw (.zeroDivisionError "integer division or modulo by zero")
    let q := xc.fdiv d
    let r := xc.fmod d
    if a ≤ q then return (a, q, r)
    else rootNewton xc n k ((a * (n - 1) + q).fdiv n)

/-- The `y < 0` part of `_power_exact` for `xc` a power of 2 or 5, _pydecimal.py:2197-2283. -/
def powerExactNeg (xc xe yc ye p : Int) : Py (Option Dec) := do
  let last := xc % 10
  let r : Option (Int × Int × Int) ← if last = 2 ∨ last = 4 ∨ last = 6 ∨ last = 8 then do
      -- if xc & -xc != xc: return None   (xc is not a power of 2)
      if xc ≠ 2 ^ (bitLen xc.toNat - 1) then return none
      let e : Int := bitLen xc.toNat - 1
      let emax := Int.fdiv (p * 93) 65
      if ye ≥ (← lenStr emax) then return none
      let e ← pyDecimalLshiftExact (e * yc) ye
      let xe ← pyDecimalLshiftExact (xe * yc) ye
      match e, xe with
      | some e, some xe =>
        if e > emax then return none
        pure (some (← ipow 5 e, e, xe))
      | _, _ => return none
    else if last = 5 then do
      let e0 := Int.fdiv (bitLen xc.toNat * 28) 65
      let f ← ipow 5 e0
      if xc = 0 then throw (.zeroDivisionError "integer division or modulo by zero")
      if f.fmod xc ≠ 0 then return none
      let (_, e) ← strip5p (f.toNat + 1) (f.fdiv xc) e0
      let emax := Int.fdiv (p * 10) 3
      if ye ≥ (← lenStr emax) then return none
      let e ← pyDecimalLshiftExact (e * yc) ye
      let xe ← pyDecimalLshiftExact (xe * yc) ye
      match e, xe with
      | some e, some xe =>
        if e > emax then return none
        pure (some (← ipow 2 e, e, xe))
      | _, _ => return none
    else return none
  match r with
  | none => return none
  | some (xc, e, xe) =>
    if ¬ xc > 1 then throw assertErr
    if ¬ xc % 10 ≠ 0 then throw assertErr
    let strxc ← pyStrInt xc
    if (strxc.length : Int) > p then return none
    return some (.fin false xc.toNat (-e - xe))

/-- `Decimal._power_exact(other, p)`, _pydecimal.py:2104-2350, for `self = x`, `other = y`. -/
def powerExact (x y : Dec) (p : Int) : Py (Option Dec) := do
  let (_, xc0, xe0) ← workRep x
  let (xc, xe) ← strip10 (numDigits xc0 + 1) xc0 xe0
  let (ysign, yc0, ye0) ← workRep y
  let (yc, ye) ← strip10 (numDigits yc0 + 1) yc0 ye0
  let yInt := isIntegerD y && !y.neg
  let selfExp : Int := match x with | .fin _ _ e => e | _ => 0
  if xc = 1 then
    -- result is 10**(xe*y)
    let (xe, ye) ← strip10 (numDigits (xe * yc).natAbs + 1) (xe * yc) ye
    if ye < 0 then return none
    let exponent0 := xe * 10 ^ ye.toNat
    let exponent := if ysign then -exponent0 else exponent0
    let zeros ← if yInt then do
        let iy ← pyInt y
        pure (min (exponent - selfExp * iy) (p - 1))
      else pure 0
    return some (.fin false (10 ^ zeros.toNat) (exponent - zeros))
  if ysign then return ← powerExactNeg xc xe yc ye p
  -- y positive: y = m/n
  let xcBits : Int := bitLen xc.toNat
  let mn : Option (Int × Int) ← if ye ≥ 0 then pure (some (yc * 10 ^ ye.toNat, 1))
    else do
      if xe ≠ 0 then
        if (← lenStr (yc * xe).natAbs) ≤ -ye then return none
      if (← lenStr (yc.natAbs * xcBits)) ≤ -ye then return none
      let n0 := (10 : Int) ^ (-ye).toNat
      let (m, n) ← stripCommon 2 (yc.toNat + n0.toNat + 1) yc n0
      let (m, n) ← stripCommon 5 (m.toNat + n.toNat + 1) m n
      pure (some (m, n))
  let some (m, n) := mn | return none
  let r : Option (Int × Int) ← if n > 1 then do
      if xcBits ≤ n then return none
      let rem := xe.fmod n
      let xe := xe.fdiv n
      if rem ≠ 0 then return none
      let a0 := (1 : Int) * 2 ^ (-((-(bitLen xc.toNat : Int)).fdiv n)).toNat
      let (a, q, r) ← rootNewton xc n (a0.toNat + 2) a0
      if ¬ (a = q ∧ r = 0) then return none
      pure (some (a, xe))
    else pure (some (xc, xe))
  let some (xc, xe) := r | return none
  if xc > 1 then
    let lb ← pyLog10Lb xc
    if m > (← floorDiv (p * 100) lb) then return none
  let xc ← ipow xc m
  let xe := xe * m
  if ¬ xc > 1 then throw assertErr
  if ¬ xc % 10 ≠ 0 then throw assertErr
  let strxc ← pyStrInt xc
  if (strxc.length : Int) > p then return none
  let zeros ← if yInt then do
      let iy ← pyInt y
      pure (min (xe - selfExp * iy) (p - strxc.length))
    else pure 0
  return some (.fin false (xc.toNat * 10 ^ zeros.toNat) (xe - zeros))

/-! ## `_power_modulo` -/

/-- `pow(b, e, m)` for `m >= 1`, by repeated squaring (Objects/longobject.c `long_pow`); its value
is `b**e % m` (`powModNat_eq`, PowModProps.lean). -/
def powModNat (m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % m
  | k + 1, b, e =>
    if e = 0 then 1 % m
    else
      let h := powModNat m k (b * b % m) (e / 2)
      if e % 2 = 0 then h else (b % m) * h % m

/-- `pow(b, e, m)` for ints `b`, `e >= 0`, `m >= 1`. -/
def powMod (b : Int) (e m : Nat) : Nat := powModNat m (e + 1) (b % (m : Int)).toNat e

def invalidArg (c : Ctx) (a : Dec) : DM Dec := do
  modify (fun fl => if Signal.invalidOperation ∈ fl then fl else fl ++ [.invalidOperation])
  if Signal.invalidOperation ∈ c.traps then throw (.named "InvalidOperation" "sNaN")
  return quietOf c a

def powModMsg1 : String := "pow() 3rd argument not allowed unless all arguments are integers"
def powModMsg2 : String := "pow() 2nd argument cannot be negative when 3rd argument specified"
def powModMsg3 : String := "pow() 3rd argument cannot be 0"
def powModMsg4 : String :=
  "insufficient precision: pow() 3rd argument must not have more than precision digits"
def powModMsg5 : String :=
  "at least one of pow() 1st argument and 2nd argument must be nonzero; 0**0 is not defined"

/-- `Decimal._power_modulo` after the conversions, _pydecimal.py:2029-2102. -/
def powerModuloD (c : Ctx) (a b m : Dec) : DM Dec := do
  if isnan a ≠ 0 ∨ isnan b ≠ 0 ∨ isnan m ≠ 0 then
    if isnan a = 2 then return ← invalidArg c a
    if isnan b = 2 then return ← invalidArg c b
    if isnan m = 2 then return ← invalidArg c m
    if isnan a ≠ 0 then return quietOf c a
    if isnan b ≠ 0 then return quietOf c b
    return quietOf c m
  if ¬ (isIntegerD a && isIntegerD b && isIntegerD m) then return ← invalidMsg c powModMsg1
  -- `other < 0` compares with an int: `_convert_for_comparison` runs `int(other._int)` (:6131)
  if (← richLt c b (.rat 0 1)) = some true then return ← invalidMsg c powModMsg2
  if !decBool m then return ← invalidMsg c powModMsg3
  if m.adjusted ≥ c.prec then return ← invalidMsg c powModMsg4
  if !decBool b && !decBool a then return ← invalidMsg c powModMsg5
  let sign ← if ← liftPy (isEvenD b) then pure false else pure a.neg
  let modulo := (← liftPy (pyInt m)).natAbs
  let base ← liftPy (match a with
    | .fin _ _ e => if e ≥ 0 then .ok a else rescale a 0 .halfEven
    | _ => .ok a)
  let ex ← liftPy (match b with
    | .fin _ _ e => if e ≥ 0 then .ok b else rescale b 0 .halfEven
    | _ => .ok b)
  let (_, bi, be) ← liftPy (workRep base)
  let (_, ei, ee) ← liftPy (workRep ex)
  let r0 := (bi % modulo * powMod 10 be.toNat modulo) % modulo
  let r1 := (List.range ee.toNat).foldl (fun r _ => powMod r 10 modulo) r0
  let r := powMod r1 ei modulo
  liftPy (strLimit r)
  return .fin sign r 0

/-- `Decimal._power_modulo(other, modulo)`, _pydecimal.py:2019-2102; `none` is `NotImplemented`. -/
def powerModulo (c : Ctx) (a : Dec) (b m : Arg) : DM (Option Dec) := do
  let some o ← liftPy (convertOther false b) | return none
  let some md ← liftPy (convertOther false m) | return none
  return some (← powerModuloD c a o md)

/-! ## `__pow__` -/

/-- The `while True` loop of `__pow__`, _pydecimal.py:2509-2514. -/
def powLoop (xc xe yc ye : Int) (p : Nat) : Nat → Int → MS (Int × Int)
  | 0, _ => throw .modelFuel
  | k + 1, extra => do
    let (coeff, exp) ← pyDpower xc xe yc ye (p + extra)
    if ← liftMS (unambiguous coeff p false) then return (coeff, exp)
    else powLoop xc xe yc ye p k (extra + 3)

/-- `if len(ans._int) <= context.prec: expdiff = context.prec + 1 - len(ans._int); ans =
_dec_from_triple(ans._sign, ans._int+'0'*expdiff, ans._exp-expdiff)`, _pydecimal.py:2533-2536. -/
def powPad (c : Ctx) : Dec → Dec
  | .fin s co e =>
    if numDigits co ≤ c.prec then
      let expdiff := c.prec + 1 - numDigits co
      Dec.fin s (co * 10 ^ expdiff) (e - expdiff)
    else .fin s co e
  | d => d

/-- `for exception in ...: if newcontext.flags[exception]: context._raise_error(exception)`,
_pydecimal.py:2559-2561. -/
def raiseIfIn (c : Ctx) (nfl : List Signal) : List Signal → DM Unit
  | [] => pure ()
  | s :: ss => do
    if s ∈ nfl then raiseSig c s
    raiseIfIn c nfl ss

/-- The ending of `__pow__` when the exact result came from `_power_exact` and `other` is not an
integer, _pydecimal.py:2530-2561: `_fix` in a copy of the context with no flags and no traps,
then Inexact (and Underflow for a subnormal result) in the copy, then the copy's flags raised in
the real context in the order Overflow, Underflow, Subnormal, Inexact, Rounded, Clamped. -/
def powExactNonInt (c : Ctx) (ans : Dec) : DM Dec := do
  let ans := powPad c ans
  let nc : Ctx := { c with traps := [] }
  let (ans, nfl) ← liftPy ((fix nc ans).run [])
  let nfl := flagIn .inexact nfl
  let nfl := if .subnormal ∈ nfl then flagIn .underflow nfl else nfl
  -- context._raise_error(Overflow, 'above Emax', ans._sign): trapped, Overflow('above Emax')
  if .overflow ∈ nfl then
    modify (fun fl => if Signal.overflow ∈ fl then fl else fl ++ [.overflow])
    if Signal.overflow ∈ c.traps then throw (.named "Overflow" "above Emax")
  raiseIfIn c nfl [Signal.underflow, .subnormal, .inexact, .rounded, .clamped]
  return ans
where flagIn (s : Signal) (fl : List Signal) : List Signal := if s ∈ fl then fl else fl ++ [s]

/-- The two-argument `__pow__` after `other` is converted, _pydecimal.py:2385-2566 (the int/str
limit inside `_power_exact`, `_dpower` and the `str()` calls included). -/
def powD (c : Ctx) (a0 b : Dec) : DC Dec := do
  if let some ans ← liftDM (checkNans c a0 (some b)) then return ans
  if !decBool b then
    if !decBool a0 then return ← liftDM (invalidMsg c "0 ** 0")
    else return oneD
  let mut rs := false
  let mut a := a0
  if a0.neg then
    if isIntegerD b then
      if !(← liftDM (liftPy (isEvenD b))) then rs := true
    else
      if decBool a0 then return ← liftDM (invalidMsg c "x ** y with x negative and y not an integer")
    a := copyNegate a0
  if !decBool a then
    return if !b.neg then .fin rs 0 0 else .inf rs
  if isinfinity a ≠ 0 then
    return if !b.neg then .inf rs else .fin rs 0 0
  if cmpVal a oneD = .eq then
    let ex := match a with | .fin _ _ e => e | _ => 0
    if isIntegerD b then
      let multiplier ← if b.neg then pure 0
        else do
          -- `other > context.prec` compares with an int through `_convert_for_comparison`
          if (← liftDM (richGt c b (.rat c.prec 1))) = some true then pure (c.prec : Int)
          else liftDM (liftPy (pyInt b))
      let exp := ex * multiplier
      if exp < 1 - (c.prec : Int) then
        liftDM (raiseSig c .rounded)
        return .fin rs (10 ^ (c.prec - 1)) (1 - (c.prec : Int))
      return .fin rs (10 ^ (-exp).toNat) exp
    else
      liftDM (raiseSig c .inexact)
      liftDM (raiseSig c .rounded)
      return .fin rs (10 ^ (c.prec - 1)) (1 - (c.prec : Int))
  let selfAdj := a.adjusted
  if isinfinity b ≠ 0 then
    return if (!b.neg) = decide (selfAdj < 0) then .fin rs 0 0 else .inf rs
  let bound := (← liftDM (liftPy (log10ExpBound a))) + b.adjusted
  let mut ans : Option Dec := none
  if decide (selfAdj ≥ 0) = !b.neg then
    if bound ≥ (← liftDM (liftPy (lenStr c.emax))) then ans := some (.fin rs 1 (c.emax + 1))
  else
    if bound ≥ (← liftDM (liftPy (lenStr (-c.etiny)))) then ans := some (.fin rs 1 (c.etiny - 1))
  let mut exact := false
  if ans.isNone then
    match ← liftDM (liftPy (powerExact a b (c.prec + 1))) with
    | some d =>
      ans := some (if rs then d.withSign true else d)
      exact := true
    | none => pure ()
  let res ← match ans with
    | some d => pure d
    | none => do
      let (_, xc, xe) ← liftDM (liftPy (workRep a))
      let (ys, yc, ye) ← liftDM (liftPy (workRep b))
      let yc : Int := if ys then -(yc : Int) else yc
      let (coeff, exp) ← liftMSc (powLoop xc xe yc ye c.prec (loopFuel ((c.prec : Int) + 3)) 3)
      liftDM (liftPy (strLimit coeff.natAbs))
      pure (Dec.fin rs coeff.toNat exp)
  if exact ∧ !isIntegerD b then liftDM (powExactNonInt c res)
  else liftDM (fix c res)

/-- `Decimal.__pow__(other, modulo)`, _pydecimal.py:2352-2566; `none` is `NotImplemented`. -/
def dunderPow (c : Ctx) (a : Dec) (b : Arg) (m : Option Arg) : DC (Option Dec) := do
  match m with
  | some md => liftDM (powerModulo c a b md)
  | none =>
    let some o ← liftDM (liftPy (convertOther false b)) | return none
    return some (← powD c a o)

/-- `Decimal.__rpow__(other, modulo)`, _pydecimal.py:2568-2573. -/
def dunderRpow (c : Ctx) (a : Dec) (b : Arg) (m : Option Arg) : DC (Option Dec) := do
  let some o ← liftDM (liftPy (convertOther false b)) | return none
  dunderPow c o (.dec a) m

/-! ## `Context` methods -/

/-- `Context.sqrt`, _pydecimal.py:5544-5574. -/
def contextSqrt := ctxUn sqrtD

/-- `a = _convert_other(a, raiseit=True); return a.m(context=self)` over the cache. -/
def ctxUnC (f : Ctx → Dec → DC Dec) (c : Ctx) (a : Arg) : DC Dec := do
  let x ← liftDM (liftPy (convertRaise a))
  f c x

/-- `Context.exp`, `ln`, `log10`, _pydecimal.py:4522-4544, :4745-4765, :4767-4793. -/
def contextExp := ctxUnC expD
def contextLn := ctxUnC lnD
def contextLog10 := ctxUnC log10D

/-- `Context.power(a, b, modulo)`, _pydecimal.py:5224-5302: `NotImplemented` from `__pow__`
raises the `TypeError` that formats `b`. -/
def contextPower (c : Ctx) (a b : Arg) (m : Option Arg) : DC Dec := do
  let x ← liftDM (liftPy (convertRaise a))
  match ← dunderPow c x b m with
  | some r => return r
  | none => throw (unableExc b)

end PyLean.Decimal
