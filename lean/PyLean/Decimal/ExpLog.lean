import PyLean.Decimal.IntHelpers
import PyLean.Decimal.Division

/-!
The fixed-point helpers of `Lib/_pydecimal.py` (:5807-6083) behind `exp`, `ln`, `log10` and
`**`: `_ilog`, `_dlog10`, `_dlog`, `_Log10Memoize` (`_log10_digits`), `_iexp`, `_dexp` and
`_dpower`, over the integer helpers of `IntHelpers.lean`.

Python ints are `Int`. `x << s` (`s >= 0`) is `x * 2**s` and raises `ValueError('negative shift
count')` for `s < 0`; `x >> s` (`s >= 0`) is `x / 2**s` (floor, Lean's `/` for a positive
divisor); `a // b` is `Int.fdiv` and raises `ZeroDivisionError('division by zero')` for `b = 0`;
`len(str(n))` is the digit count plus one for a minus sign, after the int/str limit.

`_log10_digits` is the bound method `getdigits` of one module-level `_Log10Memoize` instance, so
its cached digit string `self.digits` is state threaded through `_dlog10`, `_dlog` and `_dexp`:
`MS` is `EStateM`, which keeps the state an exception leaves behind (`getdigits` assigns
`self.digits` before its `int(...)` can raise).

Scope: `10**n` for `n < 0` is a float in Python; the integer model cannot follow it, so `pow10`
raises a `~`-marked `TypeError` there. Only `_dexp` with `p < -2` (when its `q >= 0`) and `_dpower`
with `p < 1` reach it; every caller passes larger precisions. The digit string is over
`'-'` and ASCII digits (it is only ever assigned from `str()` of an int, stripped and sliced), so
`int()` is modelled for that alphabet.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Python operators on ints -/

def zeroDivMsg : String := "division by zero"

/-- `10**n`; for `n < 0` a float (out of scope, see the module note). -/
def pow10 (n : Int) : Py Int :=
  if n < 0 then .error (.typeError "~10**n with n < 0 is a float (outside the int model)")
  else .ok (10 ^ n.toNat)

/-- `a // b`. -/
def floorDiv (a b : Int) : Py Int :=
  if b = 0 then .error (.zeroDivisionError zeroDivMsg) else .ok (a.fdiv b)

/-- `len(str(n))`, after `str`'s int/str limit. -/
def lenStr (n : Int) : Py Int := do
  strLimit n.natAbs
  return (numDigits n.natAbs : Int) + (if n < 0 then 1 else 0)

/-- `-int(-10*len(str(M))//(3*L))`, the Taylor term count of `_ilog` and `_iexp`. -/
def taylorT (M L : Int) : Py Int := do
  let l ← lenStr M
  let q ← floorDiv (-10 * l) (3 * L)
  return -q

/-- `range(a-1, 0, -1)`: `a-1, a-2, ..., 1`. -/
def downFrom (a : Int) : List Int := ((List.range (a - 1).toNat).map (fun i : Nat => (i : Int) + 1)).reverse

/-! ## `_ilog` -/

/-- The loop condition of `_ilog`, _pydecimal.py:5840-5841:
`R <= L and abs(y) << L-R >= M or R > L and abs(y) >> R-L >= M`. -/
def ilogCond (M L y R : Int) : Bool :=
  (decide (R ≤ L) && decide ((y.natAbs : Int) * 2 ^ (L - R).toNat ≥ M)) ||
  (decide (R > L) && decide ((y.natAbs : Int) / 2 ^ (R - L).toNat ≥ M))

/-- The argument reduction of `_ilog`, _pydecimal.py:5837-5844 (`R` starts at 0). -/
def ilogLoop (M L : Int) : Nat → Int → Int → Py (Int × Int)
  | 0, _, _ => .error .modelFuel
  | k + 1, y, R =>
    if ilogCond M L y R then do
      -- y = _div_nearest((M*y) << 1, M + _sqrt_nearest(M*(M+_rshift_nearest(y, R)), M))
      let t ← pyRshiftNearest y R
      let s ← pySqrtNearest (M * (M + t)) M
      let y' ← pyDivNearest (M * y * 2) (M + s)
      ilogLoop M L k y' (R + 1)
    else .ok (y, R)

/-- Fuel for `ilogLoop`, proved enough for every `x > 0`, `M > 0` (`ilogLoop_ok`). -/
def ilogFuel (x M L : Int) : Nat := (L + 1).toNat + 2 ^ (L + 2).toNat * (x - M).natAbs + 2

/-- One Taylor term, `w = _div_nearest(M, k) - _div_nearest(yshift*w, M)`, _pydecimal.py:5851. -/
def taylorStep (M yshift w k : Int) : Py Int := do
  let a ← pyDivNearest M k
  let b ← pyDivNearest (yshift * w) M
  return a - b

/-- The Taylor part of `_ilog`, _pydecimal.py:5846-5853. -/
def ilogTaylor (M L y R : Int) : Py Int := do
  let T ← taylorT M L
  let yshift ← pyRshiftNearest y R
  let w ← pyDivNearest M T
  let w ← (downFrom T).foldlM (taylorStep M yshift) w
  pyDivNearest (w * y) M

/-- `_ilog(x, M, L)`, _pydecimal.py:5807-5853. -/
def pyIlog (x M : Int) (L : Int := 8) : Py Int := do
  let (y, R) ← ilogLoop M L (ilogFuel x M L) (x - M) 0
  ilogTaylor M L y R

/-! ## `_Log10Memoize` -/

/-- The state-and-exception monad of the `_log10_digits` cache. -/
abbrev MS := EStateM PyExc (List Char)

def liftMS {α : Type} (x : Py α) : MS α := fun s =>
  match x with
  | .ok a => .ok a s
  | .error e => .error e s

/-- `_Log10Memoize.__init__`, _pydecimal.py:5937-5938. -/
def log10Init : List Char := "23025850929940456840179914546843642076011014886".toList

/-- `int(s)` for a string over `'+'`, `'-'` and ASCII digits (the digit-string alphabet):
an optional sign, then at least one digit, else `ValueError('invalid literal ...')`; more than
4300 digits raise the int/str limit. -/
def pyIntOfStr (s : List Char) : Py Int :=
  let neg := decide (s.head? = some '-')
  let ds := if s.head? = some '-' ∨ s.head? = some '+' then s.tail else s
  if ds ≠ [] ∧ ds.all Char.isDigit then do
    intLimit ds.length
    return if neg then -(digitsValue ds : Int) else digitsValue ds
  else .error (.valueError "~invalid literal for int() with base 10")

/-- `str(n)` as characters, after the int/str limit. -/
def pyStrInt (n : Int) : Py (List Char) := do
  strLimit n.natAbs
  return (if n < 0 then ['-'] else []) ++ Nat.toDigits 10 n.natAbs

/-- The `while True` loop of `getdigits`, _pydecimal.py:5956-5962: `extra = 3, 6, 9, ...` until
one of the last `extra` digits of `str(_div_nearest(_ilog(10*M, M), 100))`,
`M = 10**(p+extra+2)`, is non-zero. -/
def getdigitsLoop (p : Int) : Nat → Int → Py (List Char)
  | 0, _ => .error .modelFuel
  | k + 1, extra => do
    let M := (10 : Int) ^ (p + extra + 2).toNat
    let il ← pyIlog (10 * M) M
    let v ← pyDivNearest il 100
    let digits ← pyStrInt v
    -- if digits[-extra:] != '0'*extra: break
    if digits.drop (digits.length - extra.toNat) ≠ List.replicate extra.toNat '0' then .ok digits
    else getdigitsLoop p k (extra + 3)

/-- `_Log10Memoize.getdigits(p)`, _pydecimal.py:5940-5966, on the cached string. -/
def getdigits (p : Int) : MS Int := do
  if p < 0 then throw (.valueError "p should be nonnegative")
  let st ← get
  if p ≥ st.length then
    let digits ← liftMS (getdigitsLoop p 1500 3)
    -- self.digits = digits.rstrip('0')[:-1]
    set (rstripZeros digits).dropLast
  let st ← get
  liftMS (pyIntOfStr (st.take (p + 1).toNat))

/-! ## `_dlog10`, `_dlog` -/

/-- `f = e+l - (e+l >= 1)` with `l = len(str(c))`, _pydecimal.py:5868-5869 and :5901-5902. -/
def dlogF (c e : Int) : Py Int := do
  let l ← lenStr c
  return e + l - (if e + l ≥ 1 then 1 else 0)

/-- `c *= 10**k` or `c = _div_nearest(c, 10**-k)`, _pydecimal.py:5873-5877 and :5906-5910. -/
def dlogScale (c k : Int) : Py Int :=
  if k ≥ 0 then .ok (c * 10 ^ k.toNat) else pyDivNearest c (10 ^ (-k).toNat)

/-- `_dlog10(c, e, p)`, _pydecimal.py:5855-5887. -/
def pyDlog10 (c e p0 : Int) : MS Int := do
  let p := p0 + 2
  let f ← liftMS (dlogF c e)
  let (logD, logTenpower) ← if p > 0 then do
      let M : Int := 10 ^ p.toNat
      let c' ← liftMS (dlogScale c (e + p - f))
      let logD ← liftMS (pyIlog c' M)
      let log10 ← getdigits p
      let logD ← liftMS (pyDivNearest (logD * M) log10)
      pure (logD, f * M)
    else do
      let ltp ← liftMS (pyDivNearest f (10 ^ (-p).toNat))
      pure (0, ltp)
  liftMS (pyDivNearest (logTenpower + logD) 100)

/-- `log_d` of `_dlog`, _pydecimal.py:5905-5916: `_ilog` on the rescaled `c` for `p > 0`, else 0. -/
def dlogD (c e p f : Int) : Py Int :=
  if p > 0 then do
    let c' ← dlogScale c (e + p - f)
    pyIlog c' (10 ^ p.toNat)
  else pure 0

/-- `_dlog(c, e, p)`, _pydecimal.py:5889-5931. -/
def pyDlog (c e p0 : Int) : MS Int := do
  let p := p0 + 2
  let f ← liftMS (dlogF c e)
  let logD ← liftMS (dlogD c e p f)
  let fLogTen ← if f ≠ 0 then do
      let extra := (← liftMS (lenStr (f.natAbs : Int))) - 1
      if p + extra ≥ 0 then do
        let d ← getdigits (p + extra)
        liftMS (pyDivNearest (f * d) (10 ^ extra.toNat))
      else pure 0
    else pure 0
  liftMS (pyDivNearest (fLogTen + logD) 100)

/-! ## `_iexp`, `_dexp` -/

/-- `_iexp(x, M, L)`, _pydecimal.py:5970-6005. -/
def pyIexp (x M : Int) (L : Int := 8) : Py Int := do
  -- R = _nbits((x<<L)//M)
  if L < 0 then throw (.valueError "negative shift count")
  let q ← floorDiv (x * 2 ^ L.toNat) M
  let R : Nat := bitLen q.natAbs
  let T ← taylorT M L
  let y ← pyDivNearest x T
  let Mshift := M * 2 ^ R
  let y ← (downFrom T).foldlM (fun y i => pyDivNearest (x * (Mshift + y)) (Mshift * i)) y
  let y ← ((List.range R).reverse).foldlM (fun y k =>
    let Ms := M * 2 ^ (k + 2)
    pyDivNearest (y * (y + Ms)) Ms) y
  return M + y

/-- `_dexp(c, e, p)`, _pydecimal.py:6007-6041. -/
def pyDexp (c e p0 : Int) : MS (Int × Int) := do
  let p := p0 + 2
  let l ← liftMS (lenStr c)
  let extra := max 0 (e + l - 1)
  let q := p + extra
  let shift := e + q
  let cshift ← if shift ≥ 0 then pure (c * 10 ^ shift.toNat)
    else liftMS (floorDiv c (10 ^ (-shift).toNat))
  let lg ← getdigits q
  -- quot, rem = divmod(cshift, lg)
  if lg = 0 then throw (.zeroDivisionError zeroDivMsg)
  let quot := cshift.fdiv lg
  let rem := cshift.fmod lg
  let rem ← liftMS (pyDivNearest rem (10 ^ extra.toNat))
  let Mp ← liftMS (pow10 p)
  let ie ← liftMS (pyIexp rem Mp)
  let d ← liftMS (pyDivNearest ie 1000)
  return (d, quot - p + 3)

/-! ## `_dpower` -/

/-- `_dpower(xc, xe, yc, ye, p)`, _pydecimal.py:6043-6083. -/
def pyDpower (xc xe yc ye p : Int) : MS (Int × Int) := do
  -- b = len(str(abs(yc))) + ye
  let b := (← liftMS (lenStr (yc.natAbs : Int))) + ye
  let lxc ← pyDlog xc xe (p + b + 1)
  let shift := ye - b
  let pc ← if shift ≥ 0 then pure (lxc * yc * 10 ^ shift.toNat)
    else liftMS (pyDivNearest (lxc * yc) (10 ^ (-shift).toNat))
  if pc = 0 then
    let lx ← liftMS (lenStr xc)
    if decide (lx + xe ≥ 1) = decide (yc > 0) then
      return ((← liftMS (pow10 (p - 1))) + 1, 1 - p)
    else
      return ((← liftMS (pow10 p)) - 1, -p)
  else
    let (coeff, ex) ← pyDexp pc (-(p + 1)) (p + 1)
    let coeff ← liftMS (pyDivNearest coeff 10)
    return (coeff, ex + 1)

end PyLean.Decimal
