import PyLean.Decimal.CNewProps
import PyLean.Decimal.CMethodsProps
import PyLean.Decimal.ExactProps
import PyLean.Decimal.Props
import PyLean.Binary64.HashProps

/-!
`_decimal`'s rich comparison, hash and number-protocol slots (Modules/_decimal/_decimal.c,
CPython 3.15.2): `dec_richcompare` with `convert_op_cmp`, `numerator_as_decimal` and
`multiply_by_denominator` (:3410-3562, :5670-5726); `dec_hash` (:5935-5943) over `_dec_hash`
(`cHash`, Arith.lean); `nm_dec_as_long` (:4612-4618), `nm_nonzero` (:4621-4624) and `nm_mpd_qpow`
(:4665-4709).

Contexts are `CContext` objects (CContext.lean); a step that writes a context returns it beside its
result (`CR`, CNew.lean). `mpd_qcmp` is mirrored (libmpdec/mpdecimal.c:2331-2341) with `_mpd_cmp` as
`cmpVal`, whose tests it shares (equal to the numeric order `numOrder` by `cmpVal_exact`). `mpd_qpow` and `mpd_qpowmod` are parameters (`MpdOp2`, `MpdOp3`), as for
`Context.power` (CMethods.lean). `MPD_Malloc_error` and allocation failures are not modelled.
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## Operands of a comparison -/

/-- The six rich comparison operators (`Py_LT` ... `Py_GE`). -/
inductive COp where
  | lt | le | eq | ne | gt | ge
  deriving Repr, DecidableEq, Inhabited

/-- `op == Py_EQ || op == Py_NE`. -/
def COp.isEqNe : COp → Bool
  | .eq | .ne => true
  | _ => false

/-- The `switch (op)` of `dec_richcompare` (_decimal.c:5702-5721) on `r = -1, 0, 1`. -/
def COp.holds : COp → Ordering → Bool
  | .eq, o => o == .eq
  | .ne, o => o != .eq
  | .le, o => o != .gt
  | .ge, o => o != .lt
  | .lt, o => o == .lt
  | .gt, o => o == .gt

/-- What the last branch of `convert_op_cmp` sees of an operand (_decimal.c:3536-3553):
`PyObject_IsInstance(w, Rational)`, which runs `numbers.Rational`'s `__instancecheck__` and so can
raise; then `PyObject_GetAttrString(w, "numerator")` and `"denominator"`, which can raise or return
any object (`PyDec_FromLongExact` refuses one that is not an int). -/
structure RatView where
  isRational : Py Bool
  numerator : Py CVal
  denominator : Py CVal

/-- The right operand of `dec_richcompare`, by the checks of `convert_op_cmp` in their order
(_decimal.c:3500-3553): `PyDec_Check`, `PyLong_Check` (a bool included), `PyFloat_Check` (a
subclass is read by value), `PyComplex_Check` (`PyComplex_AsCComplex` returns `cval` directly for
one, Objects/complexobject.c:545-547, so the `c.real == -1.0 && PyErr_Occurred()` test at :3518
never fires), anything else. A complex under an ordering reaches the `Rational` check like any
other object, so it carries a `RatView` too. -/
inductive CCmpArg where
  | dec (d : Dec)
  | int (n : Int)
  | float (f : F64)
  | complex (re im : F64) (rv : RatView)
  | other (rv : RatView)

/-! ## The conversions -/

/-- `mpd_qmul(result, vv, denom, &maxctx, &status)` (libmpdec/mpdecimal.c:5998-6003: `_mpd_qmul` then `mpd_qfinalize`) with `vv` the finite `v` at exponent 0, then
`MPD(result)->exp = exp` (_decimal.c:3445-3453). Under `mpd_maxcontext` the product of two
integers is exact unless it has more than `MPD_MAX_PREC` digits, when it is rounded (`Inexact`,
`Rounded`; the overflow threshold `MPD_MAX_EMAX` lies past that) and only the status matters,
because the caller then raises. A quiet NaN denominator (`PyDec_FromLongExact` of an int past
`MPD_MAX_PREC` digits with `InvalidOperation` untrapped) propagates with no status; an infinite one
cannot come from an int. -/
def mulByDenom (s : Bool) (co : Nat) (e : Int) : Dec → Dec × Status
  | .fin t dn _ =>
    let p := co * dn
    (.fin (s != t) p e, if (numDigits p : Int) > mpdMaxPrec then [.inexact, .rounded] else [])
  | d => (d, [])

/-- `multiply_by_denominator(v, r, context)`, _decimal.c:3410-3468, for a finite `v = ±co·10^e`:
`denominator` read (its exception propagates), `PyDec_FromLongExact` (status into `context`),
the exact product `v·denominator` at `v`'s exponent, and `ValueError` when any status arose. -/
def cMultiplyByDenominator (c : CContext) (s : Bool) (co : Nat) (e : Int) (rv : RatView) : CR Dec :=
  match rv.denominator with
  | .error ex => (c, .error ex)
  | .ok tmp =>
    crBind (cFromLongExact c tmp) fun c denom =>
      let (r, st) := mulByDenom s co e denom
      if st.isEmpty then (c, .ok r)
      else (c, .error (.valueError "exact conversion for comparison failed"))

/-- `numerator_as_decimal(r, context)`, _decimal.c:3470-3484: `numerator` read, then
`PyDec_FromLongExact`. -/
def cNumeratorAsDecimal (c : CContext) (rv : RatView) : CR Dec :=
  match rv.numerator with
  | .error ex => (c, .error ex)
  | .ok tmp => cFromLongExact c tmp

/-- The float branch after the `MPD_Float_operation` decision: `ctx->status |=
MPD_Float_operation` (no trap consulted) and `PyDec_FromFloatExact` (_decimal.c:3512-3513,
3527-3528). -/
def cmpFloatTail (c : CContext) (v : Dec) (f : F64) : CR (Option (Dec × Dec)) :=
  let c := { c with status := orBits c.status [.notImplemented] }
  crBind (cFromFloatExact c (.float f)) fun c wd => (c, .ok (some (v, wd)))

/-- The `Rational` branch, _decimal.c:3536-3553: `PyObject_IsInstance` (raising, false:
`NotImplemented`, true), `numerator_as_decimal`, and for a finite `v` `multiply_by_denominator`;
a special `v` is compared with the numerator alone and the denominator is not read. -/
def cmpRatTail (c : CContext) (v : Dec) (rv : RatView) : CR (Option (Dec × Dec)) :=
  match rv.isRational with
  | .error ex => (c, .error ex)
  | .ok false => (c, .ok none)
  | .ok true =>
    crBind (cNumeratorAsDecimal c rv) fun c wd =>
      match v with
      | .fin s co e => crBind (cMultiplyByDenominator c s co e rv) fun c vd => (c, .ok (some (vd, wd)))
      | _ => (c, .ok (some (v, wd)))

/-- `convert_op_cmp(&vcmp, &wcmp, v, w, op, context)`, _decimal.c:3492-3562. `none` is
`NotImplemented`; an exception is `wcmp == NULL`. A float under an ordering first goes through
`dec_addstatus(context, MPD_Float_operation)` (merged, raising when trapped); under `==`/`!=` the
`&&` skips it. A complex under `==`/`!=` with `c.imag == 0.0` (C double equality: `-0.0` counts,
a NaN does not) is its real part as a float; with another imaginary part `NotImplemented`. -/
def cConvertOpCmp (c : CContext) (v : Dec) (w : CCmpArg) (op : COp) : CR (Option (Dec × Dec)) :=
  match w with
  | .dec d => (c, .ok (some (v, d)))
  | .int n => crBind (cFromLongExact c (.int n)) fun c wd => (c, .ok (some (v, wd)))
  | .float f =>
    if op.isEqNe then cmpFloatTail c v f
    else
      match addStatusR c [.notImplemented] () with
      | (c, .error ex) => (c, .error ex)
      | (c, .ok ()) => cmpFloatTail c v f
  | .complex re im rv =>
    if op.isEqNe then
      if F64.eq im (F64.zero false) then cmpFloatTail c v re else (c, .ok none)
    else cmpRatTail c v rv
  | .other rv => cmpRatTail c v rv

/-- `mpd_qcmp(a, b, &status)`, libmpdec/mpdecimal.c:2331-2341: a NaN on either side gives
`INT_MAX` (`none`) and `MPD_Invalid_operation`; otherwise `_mpd_cmp` (:2230-2276: infinities,
zero coefficients, signs, adjusted exponents, then the coefficients at the same adjusted
exponent), which is the same sequence of tests as `_pydecimal`'s `_cmp`, `cmpVal` (Arith.lean;
the exact numeric order by `cmpVal_exact`). -/
def mpdQcmp (a b : Dec) : Option Ordering × Status :=
  if nanKind a ≠ 0 ∨ nanKind b ≠ 0 then (none, [.invalidOperation]) else (some (cmpVal a b), [])

/-- The part of `dec_richcompare` after the conversion, _decimal.c:5686-5725: `mpd_issnan` of both
converted operands, `mpd_qcmp`; for `INT_MAX` the status is merged by `dec_addstatus` (raising when
trapped) only when an operand is a signaling NaN or the operator is an ordering, and the answer is
`op == Py_NE`; otherwise the `switch`. -/
def richFinish (c : CContext) (op : COp) (a b : Dec) : CR (Option Bool) :=
  let aSnan := nanKind a == 2
  let bSnan := nanKind b == 2
  match mpdQcmp a b with
  | (none, st) =>
    if aSnan || bSnan || !op.isEqNe then addStatusR c st (some (op == .ne))
    else (c, .ok (some (op == .ne)))
  | (some o, _) => (c, .ok (some (op.holds o)))

/-- `dec_richcompare(v, w, op)`, _decimal.c:5670-5726: `CURRENT_CONTEXT`, `CONVERT_BINOP_CMP`
(returning `NotImplemented` or the error), then `richFinish`. `none` is `NotImplemented`. -/
def cDecRichcompare (cur : CContext) (v : Dec) (op : COp) (w : CCmpArg) : CR (Option Bool) :=
  crBind (cConvertOpCmp cur v w op) fun c ab =>
    match ab with
    | none => (c, .ok none)
    | some (a, b) => richFinish c op a b

/-! ## Hash -/

/-- `_dec_hash` as the int the slot returns: `cHash` (Arith.lean, pinned by `HashConsistentC`),
with a quiet NaN's `PyObject_GenericHash(v)` (`Py_HashPointer`, Python/pyhash.c:143-146: the object
identity, never -1) as the parameter `idHash`. -/
def cDecHashVal (idHash : Int) (d : Dec) : Py Int :=
  match cHash d with
  | .ok (some h) => .ok h
  | .ok none => .ok idHash
  | .error e => .error e

/-- `dec_hash(op)`, _decimal.c:5935-5943: when the object's `hash` field is -1, `_dec_hash` is
computed and stored (-1 after an error, so the next call computes again); the field is returned
(with the exception set after an error). The new field value is returned beside the result. -/
def cDecHash (idHash : Int) (cache : Int) (d : Dec) : Int × Py Int :=
  if cache = -1 then
    match cDecHashVal idHash d with
    | .ok h => (h, .ok h)
    | .error e => (-1, .error e)
  else (cache, .ok cache)

/-! ## Number protocol -/

/-- `nm_dec_as_long(dec)`, _decimal.c:4612-4618 (`int(d)`): `CURRENT_CONTEXT`, then
`dec_as_long(dec, context, MPD_ROUND_DOWN)` (`cToInt .down`, Arith.lean; `mpd_qround_to_int` is
silent, so `dec_addstatus` of its status writes and raises nothing and the context is unused). -/
def cNmDecAsLong (_cur : CContext) (d : Dec) : Py Int := cToInt .down d

/-- `mpd_iszero`, libmpdec/mpdecimal.c:342-346 (`!mpd_isspecial(dec) && mpd_msword(dec) == 0`: a finite value with a zero coefficient). -/
def mpdIsZero : Dec → Bool
  | .fin _ c _ => c == 0
  | _ => false

/-- `nm_nonzero(v)`, _decimal.c:4621-4624 (`bool(d)`): `!mpd_iszero(MPD(v))`. -/
def cNmNonzero (d : Dec) : Bool := !mpdIsZero d

/-- `nm_mpd_qpow(base, exp, mod)`, _decimal.c:4665-4709 (`pow(base, exp[, mod])`, `mod` is
`Py_None` for two arguments: `none`): `CURRENT_CONTEXT`, `CONVERT_BINOP` (`NotImplemented` for an
operand that is not a Decimal or an int, the base checked first), then a `mod` other than `None`
through `convert_op(NOT_IMPL, ...)`; `mpd_qpow` without a modulus, `mpd_qpowmod` with one, under
the current context; `dec_addstatus`. `none` is `NotImplemented`. -/
def cNmPow (mpdPow : MpdOp2) (mpdPowmod : MpdOp3) (cur : CContext) (base exp : Arg)
    (mod : Option Arg) : CR (Option Dec) :=
  match convertOpNI base with
  | none => (cur, .ok none)
  | some a =>
    match convertOpNI exp with
    | none => (cur, .ok none)
    | some b =>
      match mod with
      | none =>
        let (r, st) := mpdPow cur a b
        addStatusR cur st (some r)
      | some m =>
        match convertOpNI m with
        | none => (cur, .ok none)
        | some cm =>
          let (r, st) := mpdPowmod cur a b cm
          addStatusR cur st (some r)

end PyLean.Decimal
