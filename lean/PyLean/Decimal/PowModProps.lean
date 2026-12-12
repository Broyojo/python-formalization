import PyLean.Decimal.PowProps
import PyLean.Decimal.SqrtProps

/-!
`Decimal._power_modulo` (_pydecimal.py:2019-2102), three-argument `pow`, for every operand.

The value is stated in primitive terms: for integral `a`, `b`, `m` with integer values
`A`, `B`, `M` (magnitudes), the result is `A**B % M` with the sign of `a` for an odd `B`
(`A**B % M` as Lean's `Nat` power and remainder, independent of the source's repeated squaring
and of the `pow(base, 10, modulo)` loop over the exponent's trailing zeros).
-/

namespace PyLean.Decimal

open PyLean

/-- The magnitude of the integer an integral `co * 10**e` stands for. -/
def intVal (co : Nat) (e : Int) : Nat := if 0 ≤ e then co * 10 ^ e.toNat else co / 10 ^ (-e).toNat

/-- `context._raise_error(InvalidOperation, msg, x)`: the flag, the trap raising
`InvalidOperation(msg)`, else the value `v`. -/
def invalidOutV (c : Ctx) (msg : String) (fl : List Signal) (v : Dec) : Py (Dec × List Signal) :=
  if Signal.invalidOperation ∈ c.traps then .error (.named "InvalidOperation" msg)
  else .ok (v, addFlag .invalidOperation fl)

/-! ## The statement -/

/-- The integral case of `_power_modulo`, in source order (:2054-2102). -/
def powModSpec (c : Ctx) (fl : List Signal) (as : Bool) (aco : Nat) (ae : Int) (bs : Bool) (bco : Nat)
    (be : Int) (mco : Nat) (me : Int) : Py (Dec × List Signal) :=
  if maxStrDigits < numDigits bco then .error (.valueError (limitToIntMsg (numDigits bco)))
  else if bs ∧ bco ≠ 0 then invalidOut c powModMsg2 fl
  else if mco = 0 then invalidOut c powModMsg3 fl
  else if me + numDigits mco - 1 ≥ c.prec then invalidOut c powModMsg4 fl
  else if bco = 0 ∧ aco = 0 then invalidOut c powModMsg5 fl
  else
    let A := intVal aco ae
    let B := intVal bco be
    let M := intVal mco me
    let Lm := if 0 ≤ me then numDigits mco else numDigits M
    let La := if 0 ≤ ae then numDigits aco else numDigits A
    let Lb := if 0 ≤ be then numDigits bco else numDigits B
    let r := A ^ B % M
    if maxStrDigits < Lm then .error (.valueError (limitToIntMsg Lm))
    else if maxStrDigits < La then .error (.valueError (limitToIntMsg La))
    else if maxStrDigits < Lb then .error (.valueError (limitToIntMsg Lb))
    else if maxStrDigits < numDigits r then .error (.valueError limitToStrMsg)
    else .ok (.fin (if B % 2 = 0 then false else as) r 0, fl)

/-- `Decimal._power_modulo(other, modulo)` after `_convert_other` of `other` and `modulo`
(their `NotImplemented` is `none`: `powerModulo`), for every context and operands:

* NaNs in source order: the first sNaN among `self, other, modulo` gives
  `_raise_error(InvalidOperation, 'sNaN', x)` (the flag; trapped, `InvalidOperation('sNaN')`;
  else `x`'s quiet NaN), else the first quiet NaN, unchanged, without flags;
* not all three integral (infinities included): InvalidOperation with
  'pow() 3rd argument not allowed unless all arguments are integers';
* all integral: `other < 0` first converts `int(other._int)` (int/str limit), then in order
  'pow() 2nd argument cannot be negative when 3rd argument specified', 'pow() 3rd argument
  cannot be 0', 'insufficient precision: ...' (`modulo.adjusted() >= prec`), 'at least one of
  ... 0**0 is not defined'; otherwise, with `A`, `B`, `M` the magnitudes of the three integers,
  `int(modulo)`, `_WorkRep` of both integral values and `str()` of the result each check the
  int/str limit, and the result is `A**B % M` at exponent 0, negative exactly when `self` is and
  `B` is odd, without flags.

The message `'sNaN'` and the four others are exact (the model raised a generic
InvalidOperation before). OPEN: not yet proven (registry entry `decimal-power-modulo-exact`). -/
def PowerModuloExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal),
    (∀ a b m : Dec, isnan a = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c a)) ∧
    (∀ a b m : Dec, isnan a ≠ 2 → isnan b = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c b)) ∧
    (∀ a b m : Dec, isnan a ≠ 2 → isnan b ≠ 2 → isnan m = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c m)) ∧
    (∀ a b m : Dec, isnan a = 1 → isnan b ≠ 2 → isnan m ≠ 2 →
      (powerModuloD c a b m).run fl = .ok (quietOf c a, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 1 → isnan m ≠ 2 →
      (powerModuloD c a b m).run fl = .ok (quietOf c b, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 0 → isnan m = 1 →
      (powerModuloD c a b m).run fl = .ok (quietOf c m, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 0 → isnan m = 0 →
      ¬ (isIntegerD a = true ∧ isIntegerD b = true ∧ isIntegerD m = true) →
      (powerModuloD c a b m).run fl = invalidOut c powModMsg1 fl) ∧
    (∀ as aco ae bs bco be ms mco me,
      isIntegerD (.fin as aco ae) = true → isIntegerD (.fin bs bco be) = true →
      isIntegerD (.fin ms mco me) = true →
      (powerModuloD c (.fin as aco ae) (.fin bs bco be) (.fin ms mco me)).run fl =
        powModSpec c fl as aco ae bs bco be mco me)

end PyLean.Decimal
