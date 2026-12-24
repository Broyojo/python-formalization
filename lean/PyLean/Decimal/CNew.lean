import PyLean.Decimal.CSignals
import PyLean.Decimal.CMethods
import PyLean.Decimal.FromExact

/-!
`_decimal`'s constructors (Modules/_decimal/_decimal.c:2208-3307, CPython 3.15.2): `Decimal()`,
`Context.create_decimal`, `Decimal.from_float`, `Decimal.from_number`,
`Context.create_decimal_from_float`, and the `PyDecType_From*` chain under them.

Each step writes its status into a context object through `dec_addstatus` (`addStatusR`), which
merges first and then raises the first trapped signal; the context written is returned beside the
result, also when the step raises (`CR`).

libmpdec enters in two ways. Under `mpd_maxcontext` (the `Exact` functions) C relies on two
facts, modelled concretely: a finite value is kept exactly with no `Inexact`/`Rounded`/`Clamped`
precisely when it is within the C limits (`InCLimits`, Basic.lean), and the other conditions
`mpd_qfinalize` may raise there (`Subnormal`, `Underflow`, `Overflow`) are either accompanied by
those or removed by `status &= MPD_Errors`; integer arithmetic on the small operands of
`PyDecType_FromFloatExact` is exact with no status. Under a user context, `mpd_qfinalize` is the
parameter `fin : MpdOp1` (CMethods.lean): it reads the context, never raises, and reports a status
word; the difftest instantiates it with `_pydecimal`'s `_fix`. The string parser is the concrete
`mpd_qset_string` of Parse.lean, with its NaN-payload limit `prec - clamp` made a parameter.

Objects: `CVal` is the argument as the C type checks see it, in their order; a class is an id
(`ClsId`, `decimalCls` for `Decimal`); a result is the argument itself (`NewDec.same`) or a new
object of the requested class (`PyDecType_New`). `MPD_Malloc_error` is not modelled (the
`mpd_qcopy` statuses are then 0).
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## Arguments and results -/

/-- An item of a tuple or list passed to `Decimal()`: itself a tuple or list (`PyTuple_Check ||
PyList_Check`; a list is copied by `PyList_AsTuple`, so later mutation is not seen), or another
object as `PyVal` sees it (`PyLong_Check` holds for an int and a bool, `PyLong_AsLong` reads the
value without calling `__index__`; a str by its code points). -/
inductive TItem where
  | val (v : PyVal)
  | seq (xs : List PyVal)
  deriving Repr, Inhabited

/-- The item as the sign and exponent checks see it: a tuple or list is neither an int nor a str. -/
def TItem.pv : TItem → PyVal
  | .val v => v
  | .seq _ => .other

/-- The argument of a constructor, by the C checks in their order (_decimal.c:3184-3210): absent
(`NULL`), a `Decimal` (`PyDec_Check`; `exact` is `PyDec_CheckExact`), a str (`PyUnicode_Check`,
subclasses included: the data is read directly, no `__str__`), an int (`PyLong_Check`, a bool
included, read without `__index__`), a tuple or list (its items), a float (`PyFloat_Check`, read by
`PyFloat_AsDouble`, which for a float subclass reads the value without `__float__`), anything else.
No class can be two of these (their layouts conflict). -/
inductive CVal where
  | absent
  | dec (d : Dec) (exact : Bool)
  | str (s : List Char)
  | int (n : Int)
  | seq (items : List TItem)
  | float (f : F64)
  | other
  deriving Inhabited

/-! ## Results -/

/-- A step's result together with the context object it wrote. -/
abbrev CR (α : Type) := CContext × Py α

def crBind {α β : Type} (r : CR α) (f : CContext → α → CR β) : CR β :=
  match r with
  | (c, .ok a) => f c a
  | (c, .error e) => (c, .error e)

/-- A constructor's result: the argument object itself (`Py_NewRef(v)`), or a new object of class
`cls` holding `d`. -/
inductive NewDec where
  | same
  | new (cls : ClsId) (d : Dec)
  deriving Repr, DecidableEq

/-- `PyDecType_New(state, type)`, _decimal.c:2208-2237: a new object of class `type` (an exact
`Decimal` through `PyObject_GC_New`, a subclass through its `tp_alloc`, which runs no Python code),
whose `mpd_t` the caller then sets (`hash = -1`, static data, value 0 until then: not visible). -/
def pyDecTypeNew (cls : ClsId) (d : Dec) : NewDec := .new cls d

def mapNew (cls : ClsId) (r : CR Dec) : CR NewDec :=
  crBind r fun c d => (c, .ok (pyDecTypeNew cls d))

/-! ## Status words -/

/-- `MPD_Errors`, libmpdec/mpdecimal.h:283-284: `MPD_IEEE_Invalid_operation|MPD_Division_by_zero`. -/
def mpdErrors : Status := orBits ieeeInvalid [.divisionByZero]

/-- What `mpd_seterror(dec, flags, status)` (libmpdec/mpdecimal.c:1091-1099) leaves in `dec`: the
positive quiet NaN without payload. -/
def nanPos : Dec := .nan false false 0

/-- `MPD(v)->digits`: the coefficient's digits; a NaN without payload and an infinity have 0
(`mpd_setspecial`, libmpdec/mpdecimal.c:1082-1089; `_mpd_fix_nan` resets a zero payload to 0). -/
def mpdDigits : Dec → Nat
  | .fin _ c _ => numDigits c
  | .inf _ => 0
  | .nan _ _ p => if p = 0 then 0 else numDigits p

def isNanDec : Dec → Bool
  | .nan .. => true
  | _ => false

/-! ## Strings -/

/-- `numeric_as_ascii(u, strip_ws, ignore_underscores)`, _decimal.c:2270-2323: with `strip_ws`,
leading and trailing `Py_UNICODE_ISSPACE` characters are dropped first; then each character is
skipped (an underscore, with `ignore_underscores`), copied (code points 1 to 127), written as `' '`
(any other Unicode space), or written as its ASCII digit (`Py_UNICODE_TODECIMAL`); any other
character, NUL included (0 is not in `0 < ch <= 127`), makes the whole result the empty string,
which `mpd_qset_string` refuses. The result never holds a NUL, so its C string is the whole text. -/
def numericAsAsciiG (stripWs ignoreUnderscores : Bool) (s : List Char) : List Char :=
  (go [] (if stripWs then strip s else s)).getD []
where
  go (acc : List Char) : List Char → Option (List Char)
    | [] => some acc.reverse
    | c :: cs =>
      if ignoreUnderscores && c == '_' then go acc cs
      else if 0 < c.toNat ∧ c.toNat ≤ 127 then go (c :: acc) cs
      else if isSpace c then go (' ' :: acc) cs
      else match digitVal c with
        | some d => go (Char.ofNat (48 + d) :: acc) cs
        | none => none

/-- The payload branches of `mpd_qset_string`, libmpdec/io.c:226-252, with the limit
`ctx->prec - ctx->clamp` (`(size_t)`; `prec >= 1`, `clamp` 0 or 1). -/
def mpdPayloadL (lim : Int) (neg sig : Bool) (r : List Char) : MpdParse :=
  if r = [] then .nan neg sig 0 0
  else match scanPayload r with
    | none => .syntax
    | some ds => if (ds.length : Int) > lim then .syntax
                 else .nan neg sig (digitsValue ds) ds.length

/-- `mpd_qset_string` after the sign, libmpdec/io.c:223-305, with the payload limit `lim`. -/
def mpdBodyL (lim : Int) (neg : Bool) (s : List Char) : MpdParse :=
  match strneq "nan".toList s false with
  | some r => mpdPayloadL lim neg false r
  | none =>
  match strneq "snan".toList s false with
  | some r => mpdPayloadL lim neg true r
  | none =>
  match strneq "inf".toList s false with
  | some r => if r = [] || (strneq "inity".toList r true).isSome then .inf neg else .syntax
  | none => mpdNumeric neg s

/-- `mpd_qset_string`'s parse, libmpdec/io.c:200-305, with the payload limit `lim`. -/
def mpdSetStringL (lim : Int) (s0 : List Char) : MpdParse :=
  let (neg, s) := expSign s0
  mpdBodyL lim neg s

/-- `mpd_qset_string(dec, s, ctx, &status)`, libmpdec/io.c:199-328, under a user context: a
conversion error is the positive NaN with `MPD_Conversion_syntax` (:325-327); a NaN without payload
(or an all-zero one) and an infinity return at once (:226-227, :232-233, :242-243, :248-249,
:256-259); a NaN payload of at most `prec - clamp` digits and a finite value go through
`mpd_qfinalize` (:322). -/
def mpdQsetString (fin : MpdOp1) (c : CContext) (s : List Char) : Dec × Status :=
  match mpdSetStringL (c.prec - c.clamp) s with
  | .syntax => (nanPos, [.conversionSyntax])
  | .inf neg => (.inf neg, [])
  | .nan neg sig p digits => if digits = 0 then (.nan neg sig 0, []) else fin c (.nan neg sig p)
  | .fin neg co _ e => fin c (.fin neg co e)

/-- `PyDecType_FromCString`, _decimal.c:2327-2346: `mpd_qset_string` under `CTX(context)`, then
`dec_addstatus`. -/
def cFromCString (fin : MpdOp1) (c : CContext) (s : List Char) : CR Dec :=
  let (d, st) := mpdQsetString fin c s
  addStatusR c st d

/-- `PyDecType_FromCStringExact`, _decimal.c:2351-2379: `mpd_qset_string` under `mpd_maxcontext`
(payload limit `MPD_MAX_PREC`, `clamp` 0); an inexact result (`Inexact|Rounded|Clamped`, exactly
outside `InCLimits`) becomes the NaN with `MPD_Invalid_operation` (`mpd_seterror`); `status &=
MPD_Errors`; `dec_addstatus`. -/
def cFromCStringExact (c : CContext) (s : List Char) : CR Dec :=
  let (d0, st0) : Dec × Status := match mpdSetStringL mpdMaxPrec s with
    | .syntax => (nanPos, [.conversionSyntax])
    | .inf neg => (.inf neg, [])
    | .nan neg sig p _ => (.nan neg sig p, [])
    | .fin neg co _ e => (.fin neg co e, [])
  let (d, st) := if decide (InCLimits d0) then (d0, st0) else (nanPos, orBits st0 [.invalidOperation])
  addStatusR c (andBits st mpdErrors) d

/-- `PyDecType_FromUnicode`, _decimal.c:2382-2397: `numeric_as_ascii(u, 0, 0)` (no stripping, no
underscores), then `PyDecType_FromCString`. -/
def cFromUnicode (fin : MpdOp1) (c : CContext) (u : List Char) : CR Dec :=
  cFromCString fin c (numericAsAsciiG false false u)

/-- `PyDecType_FromUnicodeExactWS`, _decimal.c:2402-2417: `numeric_as_ascii(u, 1, 1)`, then
`PyDecType_FromCStringExact`. -/
def cFromUnicodeExactWS (c : CContext) (u : List Char) : CR Dec :=
  cFromCStringExact c (numericAsAsciiG true true u)

/-! ## Integers -/

/-- `PyDecType_FromSsize`, _decimal.c:2441-2459: `mpd_qset_ssize` under `CTX(context)` (the exact
value, then `mpd_qfinalize`, libmpdec/mpdecimal.c:1103-1125, :1170-1177), `dec_addstatus`. -/
def cFromSsize (fin : MpdOp1) (c : CContext) (v : Int) : CR Dec :=
  let (d, st) := fin c (.fin (decide (v < 0)) v.natAbs 0)
  addStatusR c st d

/-- `PyDecType_FromSsizeExact`, _decimal.c:2462-2483: `mpd_qset_ssize` under `mpd_maxcontext` (an
`mpd_ssize_t` has at most 19 digits: exact, no status), `dec_addstatus`. -/
def cFromSsizeExact (c : CContext) (v : Int) : CR Dec :=
  addStatusR c [] (.fin (decide (v < 0)) v.natAbs 0)

/-- `dec_from_long` under a context (`mpd_qimport_u32/u16` or `mpd_qset_i64`, each ending in
`mpd_qfinalize`). -/
def decFromLongC (fin : MpdOp1) (c : CContext) (n : Int) : Dec × Status :=
  fin c (.fin (decide (n < 0)) n.natAbs 0)

/-- `PyDecType_FromLong`, _decimal.c:2533-2556: `PyLong_Check` (else
`TypeError('argument must be an integer')`), `dec_from_long` under `CTX(context)`,
`dec_addstatus`. -/
def cFromLong (fin : MpdOp1) (c : CContext) : CVal → CR Dec
  | .int n => let (d, st) := decFromLongC fin c n; addStatusR c st d
  | _ => (c, .error (.typeError "argument must be an integer"))

/-- `PyDecType_FromLongExact`, _decimal.c:2560-2591: `PyLong_Check`, `dec_from_long` under
`mpd_maxcontext`, an inexact result (exactly outside `InCLimits`: more than `MPD_MAX_PREC` digits)
becomes the NaN with `MPD_Invalid_operation`, `status &= MPD_Errors`, `dec_addstatus`. -/
def cFromLongExact (c : CContext) : CVal → CR Dec
  | .int n =>
    let d0 : Dec := .fin (decide (n < 0)) n.natAbs 0
    let (d, st) : Dec × Status := if decide (InCLimits d0) then (d0, []) else (nanPos, [.invalidOperation])
    addStatusR c (andBits st mpdErrors) d
  | _ => (c, .error (.typeError "argument must be an integer"))

/-! ## Floats -/

/-- `mpd_qmul` of two integers under `mpd_maxcontext`, as `PyDecType_FromFloatExact` uses it: the
operands have fewer than 760 digits, so the product is exact and raises nothing. -/
def mpdMulInt : Dec → Dec → Dec
  | .fin s a e, .fin t b f => .fin (s != t) (a * b) (e + f)
  | a, _ => a

/-- `mpd_set_sign(dec, sign)` then `MPD(dec)->exp = e` (libmpdec/mpdecimal.c:630-635). -/
def mpdSetSignExp (sign : Bool) (e : Int) : Dec → Dec
  | .fin _ co _ => .fin sign co e
  | d => d

/-- `PyDecType_FromFloatExact`, _decimal.c:2595-2715: an int goes to `PyDecType_FromLongExact`; a
non-float is `TypeError('argument must be int or float')`; `PyFloat_AsDouble` cannot fail on a
float; `sign = copysign(1.0, x) == 1.0 ? 0 : 1`; a NaN gives the positive NaN (whatever its sign),
an infinity the signed infinity; otherwise `n, d = abs(x).as_integer_ratio()` (the C functions
called directly, no override runs), `k = d.bit_length() - 1` through `PyLong_AsSsize_t`,
`dec = PyDecType_FromLongExact(n)`, `5**k` by `mpd_qset_uint`, `mpd_qset_ssize`, `mpd_qpow` under
`mpd_maxcontext` (exact: `5**1074` has 751 digits; no status), `dec_addstatus(context, status)`,
`mpd_qmul` (exact), `dec_addstatus` again, then the sign and `exp = -k`. -/
def cFromFloatExact (c : CContext) : CVal → CR Dec
  | .int n => cFromLongExact c (.int n)
  | .float f =>
    let sign := !(F64.eq (F64.copysign F64.one f) F64.one)
    if f.isNaN || f.isInf then
      (c, .ok (if f.isNaN then .nan false false 0 else .inf sign))
    else
      match float_as_integer_ratio (F64.abs f) with
      | .error e => (c, .error e)
      | .ok (n, d) =>
        match pyLongAsSsizeT (bitLen d.toNat) with
        | .error e => (c, .error e)
        | .ok bl =>
          let k := bl - 1
          crBind (cFromLongExact c (.int n)) fun c dn =>
            let p5 : Dec := .fin false (5 ^ k.toNat) 0
            crBind (addStatusR c [] ()) fun c _ =>
              let prod := mpdMulInt dn p5
              crBind (addStatusR c [] ()) fun c _ =>
                (c, .ok (mpdSetSignExp sign (-k) prod))
  | _ => (c, .error (.typeError "argument must be int or float"))

/-- `PyDecType_FromFloat`, _decimal.c:2717-2736: `PyDecType_FromFloatExact`, then `mpd_qfinalize`
under `CTX(context)` and `dec_addstatus`. -/
def cFromFloat (fin : MpdOp1) (c : CContext) (v : CVal) : CR Dec :=
  crBind (cFromFloatExact c v) fun c d =>
    let (r, st) := fin c d
    addStatusR c st r

/-! ## Decimals and sequences -/

/-- `PyDecType_FromDecimalExact`, _decimal.c:2739-2762: for `type` `Decimal` and an exact
`Decimal`, the argument itself; otherwise a new object of `type` with `mpd_qcopy` (status 0) and
`dec_addstatus`. -/
def cFromDecimalExact (cls : ClsId) (c : CContext) (d : Dec) (exact : Bool) : CR NewDec :=
  if cls == decimalCls && exact then (c, .ok .same)
  else addStatusR c [] (pyDecTypeNew cls d)

/-- `sequence_as_tuple(v, ex, mesg)`, _decimal.c:2764-2776: a tuple itself, a list as
`PyList_AsTuple` (the same items), anything else `ex(mesg)`. -/
def sequenceAsTuple {α : Type} (v : Option (List α)) (ex : PyExc) : Py (List α) :=
  match v with
  | some xs => .ok xs
  | none => .error ex

/-- `PyLong_AsLong` on an int (Objects/longobject.c, `PyErr_SetString` with a constant). -/
def pyLongAsLong (n : Int) : Py Int :=
  if n < -(2 ^ 63) ∨ n > 2 ^ 63 - 1 then .error (.overflowError "Python int too large to convert to C long")
  else .ok n

/-- The coefficient loop of `dectuple_as_str`, _decimal.c:2881-2903: each item must pass
`PyLong_Check`, `PyLong_AsLong` and `0 <= l <= 9`, in order, the first failure wins; an infinity's
digits are checked and then dropped. -/
def tupleDigits (isInf : Bool) : List PyVal → Py (List Char)
  | [] => .ok []
  | d :: ds => do
    let some v := d.asInt? | throw (.valueError "coefficient must be a tuple of digits")
    let l ← pyLongAsLong v
    if l < 0 ∨ l > 9 then throw (.valueError "coefficient must be a tuple of digits")
    let rest ← tupleDigits isInf ds
    return if isInf then rest else Char.ofNat (48 + l.toNat) :: rest

/-- `dectuple_as_str`, _decimal.c:2779-2925, on the items of the tuple: the length, the sign
(`PyLong_Check`, `PyLong_AsLong`, 0 or 1), the exponent (a str equal to `F`, `n` or `N`, compared by
code points; else `PyLong_Check` and `PyLong_AsSsize_t`), the coefficient (`sequence_as_tuple` with
`ValueError`), then the text: `+`/`-`, `Inf`/`NaN`/`sNaN` for a special, `0` for an empty
coefficient of a number, the digits, and `E` with `%lld` of the exponent for a number. -/
def dectupleAsStr (t : List TItem) : Py (List Char) := do
  if t.length ≠ 3 then throw (.valueError "argument must be a sequence of length 3")
  let some sv := t[0]!.pv.asInt? | throw (.valueError "sign must be an integer with the value 0 or 1")
  let sign ← pyLongAsLong sv
  if sign ≠ 0 ∧ sign ≠ 1 then throw (.valueError "sign must be an integer with the value 0 or 1")
  let (special, isInf, exp) ← (match t[2]!.pv with
    | .str s =>
      if s == "F" then pure ("Inf".toList, true, 0)
      else if s == "n" then pure ("NaN".toList, false, 0)
      else if s == "N" then pure ("sNaN".toList, false, 0)
      else throw (.valueError "string argument in the third position must be 'F', 'n' or 'N'")
    | v =>
      match v.asInt? with
      | none => throw (.valueError "exponent must be an integer")
      | some x => do
        let e ← pyLongAsSsizeT x
        pure ([], false, e) : Py (List Char × Bool × Int))
  let digits ← sequenceAsTuple (match t[1]! with | .seq xs => some xs | .val _ => none)
    (.valueError "coefficient must be a tuple of digits")
  let ds ← tupleDigits isInf digits
  let head := (if sign = 1 then '-' else '+') :: special
  let zero := if digits = [] ∧ special = [] then ['0'] else []
  let tail := if special = [] then 'E' :: (toString exp).toList else []
  return head ++ zero ++ ds ++ tail

/-- `PyDecType_FromSequence`, _decimal.c:2928-2952: `sequence_as_tuple` with
`TypeError('argument must be a tuple or list')`, `dectuple_as_str`, `PyDecType_FromCString`. -/
def cFromSequence (fin : MpdOp1) (c : CContext) (v : CVal) : CR Dec :=
  match sequenceAsTuple (match v with | .seq xs => some xs | _ => none)
      (.typeError "argument must be a tuple or list") with
  | .error e => (c, .error e)
  | .ok t =>
    match dectupleAsStr t with
    | .error e => (c, .error e)
    | .ok s => cFromCString fin c s

/-- `PyDecType_FromSequenceExact`, _decimal.c:2955-2979: the same with
`PyDecType_FromCStringExact`. -/
def cFromSequenceExact (c : CContext) (v : CVal) : CR Dec :=
  match sequenceAsTuple (match v with | .seq xs => some xs | _ => none)
      (.typeError "argument must be a tuple or list") with
  | .error e => (c, .error e)
  | .ok t =>
    match dectupleAsStr t with
    | .error e => (c, .error e)
    | .ok s => cFromCStringExact c s

/-! ## The dispatchers -/

/-- `dec_addstatus(context, MPD_Float_operation)` before a float is converted (`MPD_Float_operation`
is `notImplemented`, _decimal.c:196). -/
def floatOpStatus (c : CContext) : CR Unit := addStatusR c [.notImplemented] ()

/-- `PyDecType_FromObjectExact`, _decimal.c:3181-3212: absent is `PyDecType_FromSsizeExact(0)`; a
`Decimal`, str, int, tuple or list, float (after `MPD_Float_operation`), each to its function; else
`TypeError('conversion from %s to Decimal is not supported')` (the type name formatted). -/
def cFromObjectExact (cls : ClsId) (c : CContext) : CVal → CR NewDec
  | .absent => mapNew cls (cFromSsizeExact c 0)
  | .dec d ex => cFromDecimalExact cls c d ex
  | .str s => mapNew cls (cFromUnicodeExactWS c s)
  | .int n => mapNew cls (cFromLongExact c (.int n))
  | .seq t => mapNew cls (cFromSequenceExact c (.seq t))
  | .float f => crBind (floatOpStatus c) fun c _ => mapNew cls (cFromFloatExact c (.float f))
  | .other => (c, .error convNotSupported)

/-- `dec_apply(v, context)`, _decimal.c:3151-3176: `mpd_qcopy` (status 0) and `dec_addstatus`,
then `mpd_qfinalize` under `CTX(context)` and `dec_addstatus`. -/
def decApplyC (fin : MpdOp1) (c : CContext) (d : Dec) : CR Dec :=
  crBind (addStatusR c [] d) fun c d =>
    let (r, st) := fin c d
    addStatusR c st r

/-- `PyDec_FromObject`, _decimal.c:3216-3262 (`create_decimal`): absent is
`PyDec_FromSsize(0)`; a `Decimal` NaN with more payload digits than `prec - clamp` signals
`MPD_Conversion_syntax` and gives the positive NaN, another `Decimal` goes through `dec_apply`; a str,
int, tuple or list, float (after `MPD_Float_operation`) to the context-rounding functions; else the
`TypeError`. -/
def cFromObject (fin : MpdOp1) (c : CContext) : CVal → CR Dec
  | .absent => cFromSsize fin c 0
  | .dec d _ =>
    if isNanDec d && decide ((mpdDigits d : Int) > c.prec - c.clamp) then
      crBind (addStatusR c [.conversionSyntax] ()) fun c _ => (c, .ok nanPos)
    else decApplyC fin c d
  | .str s => cFromUnicode fin c s
  | .int n => cFromLong fin c (.int n)
  | .seq t => cFromSequence fin c (.seq t)
  | .float f => crBind (floatOpStatus c) fun c _ => cFromFloat fin c (.float f)
  | .other => (c, .error convNotSupported)

/-- `PyDecType_FromNumberExact`, _decimal.c:3059-3083: a `Decimal`, an int, or a float (after
`MPD_Float_operation`); anything else is the `TypeError` (a str and a tuple included). `v` is never
`NULL` (the argument is required). -/
def cFromNumberExact (cls : ClsId) (c : CContext) : CVal → CR NewDec
  | .dec d ex => cFromDecimalExact cls c d ex
  | .int n => mapNew cls (cFromLongExact c (.int n))
  | .float f => crBind (floatOpStatus c) fun c _ => mapNew cls (cFromFloatExact c (.float f))
  | _ => (c, .error convNotSupported)

/-! ## The Python entry points -/

/-- `dec_new_impl`, _decimal.c:3279-3287 (`Decimal(value, context)`): `CONTEXT_CHECK_VA` (`None`
is the current context `cur`; a non-context is `TypeError('optional argument must be a
context')`), then `PyDecType_FromObjectExact(type, value, context)`. -/
def cDecNew (cls : ClsId) (cur : CContext) (value : CVal) (context : CtxSel) : CR NewDec :=
  match contextCheckVA cur context with
  | .error e => (cur, .error e)
  | .ok c => cFromObjectExact cls c value

/-- `_decimal_Context_create_decimal_impl`, _decimal.c:3302-3307: `PyDec_FromObject(num, self)`. -/
def cCreateDecimal (fin : MpdOp1) (self : CContext) (num : CVal) : CR Dec := cFromObject fin self num

/-- `_decimal_Context_create_decimal_from_float_impl`, _decimal.c:3140-3148:
`PyDec_FromFloat(f, self)`. -/
def cCreateDecimalFromFloat (fin : MpdOp1) (self : CContext) (f : CVal) : CR Dec := cFromFloat fin self f

/-- What a classmethod returns: a `Decimal` (for `cls` `Decimal`), or what calling the subclass on
it returned (`PyObject_CallFunctionObjArgs(type, result, NULL)`: any Python code, which may raise;
`call` here). -/
inductive ClsOut (β : Type) where
  | dec (r : NewDec)
  | sub (r : β)

/-- `_decimal_Decimal_from_float_impl`, _decimal.c:3037-3054: the current context (`cur`),
`PyDecType_FromFloatExact(Decimal, pyfloat, context)`, then for a subclass `type(result)`. -/
def cDecFromFloat {β : Type} (call : NewDec → Py β) (type : ClsId) (cur : CContext) (v : CVal) :
    CR (ClsOut β) :=
  crBind (mapNew decimalCls (cFromFloatExact cur v)) fun c r =>
    if type == decimalCls then (c, .ok (.dec r)) else (c, ClsOut.sub <$> call r)

/-- `_decimal_Decimal_from_number_impl`, _decimal.c:3105-3122: the current context,
`PyDecType_FromNumberExact(Decimal, cls, number, context)`, then for a subclass `type(result)`. -/
def cDecFromNumber {β : Type} (call : NewDec → Py β) (type : ClsId) (cur : CContext) (v : CVal) :
    CR (ClsOut β) :=
  crBind (cFromNumberExact decimalCls cur v) fun c r =>
    if type == decimalCls then (c, .ok (.dec r)) else (c, ClsOut.sub <$> call r)

/-! ## `imag`, `repr` -/

/-- The fields of an `mpd_t` (libmpdec/mpdecimal.h:353-360) that `_dec_settriple` touches. The
`uint8_t flags` is split in two: `mem`, the memory bits `MPD_STATIC|MPD_DATAFLAGS` (:346-350, not
visible from Python), and `sgn`, the low bits `MPD_NEG|MPD_INF|MPD_NAN|MPD_SNAN` (:340-345). `data`
holds the coefficient words, least significant first, base `MPD_RADIX` = 10**19 (`CONFIG_64`,
:141-142); only the first `len` count. -/
structure MpdWords where
  mem : Nat
  sgn : Nat
  exp : Int
  digits : Nat
  len : Nat
  data : List Nat
  deriving Repr, DecidableEq

/-- The coefficient of the words `ws`, least significant first, base `MPD_RADIX`. -/
def wordsValue : List Nat → Nat
  | [] => 0
  | w :: ws => w + 10 ^ 19 * wordsValue ws

/-- The value of an `mpd_t` whose low flag bits are `MPD_POS` (0) or `MPD_NEG` (1), the only ones
`_dec_settriple` is called with (:5167, :6022): the sign, the first `len` words, the exponent. -/
def MpdWords.toDec (m : MpdWords) : Dec := .fin (m.sgn == 1) (wordsValue (m.data.take m.len)) m.exp

/-- `mpd_set_flags(result, flags)`, libmpdec/mpdecimal.c:738-743: the memory bits are kept and the
low bits replaced by `flags`. -/
def mpdSetFlags (m : MpdWords) (f : Nat) : MpdWords := { m with sgn := f }

/-- `mpd_setdigits(result)`, libmpdec/mpdecimal.c:622-627: `mpd_word_digits` of the most significant
word (`data[len-1]`; 1 for a zero word) plus `(len-1) * MPD_RDIGITS`. -/
def mpdSetdigits (m : MpdWords) : MpdWords :=
  { m with digits := numDigits (m.data.getD (m.len - 1) 0) + (m.len - 1) * 19 }

/-- `_dec_settriple(dec, sign, v, exp)`, _decimal.c:2419-2438 (`CONFIG_64` branch, :2424-2426):
`data[0] = v`, `len = 1`, `mpd_set_flags(MPD(dec), sign)`, `exp = exp`, `mpd_setdigits`. `v` is a
`uint32_t`, so one word holds it. -/
def decSettriple (m : MpdWords) (sign v : Nat) (exp : Int) : MpdWords :=
  let m := { m with data := v :: m.data.drop 1 }
  let m := { m with len := 1 }
  let m := mpdSetFlags m sign
  let m := { m with exp := exp }
  mpdSetdigits m

/-- The `mpd_t` of a new object, `PyDecType_New`, _decimal.c:2225-2230: flags
`MPD_STATIC|MPD_STATIC_DATA` (16|32), exponent, digits and length 0, the static data (its contents
unset; `_Py_DEC_MINALLOC` = 4 words, :201, here zeros). -/
def freshMpd : MpdWords := { mem := 48, sgn := 0, exp := 0, digits := 0, len := 0, data := [0, 0, 0, 0] }

/-- `dec_imag`, _decimal.c:6011-6024: a new exact `Decimal` (`dec_alloc`) set by
`_dec_settriple(result, MPD_POS, 0, 0)`, whatever `self` is. -/
def cDecImag (_self : Dec) : NewDec := pyDecTypeNew decimalCls (decSettriple freshMpd 0 0 0).toDec

/-- `_dec_mpd_radix`, _decimal.c:5157-5169 (an excluded row, used here as the second caller of
`_dec_settriple`): a new exact `Decimal` set by `_dec_settriple(result, MPD_POS, 10, 0)`. -/
def cDecMpdRadix : Dec := (decSettriple freshMpd 0 10 0).toDec

/-- `unicode_fromascii(s, size)`, _decimal.c:3574-3586: `PyUnicode_New(size, 127)` and a copy of
the first `size` bytes, so the str has exactly those code points (embedded NULs included). -/
def unicodeFromAscii (s : List Char) (size : Nat) : List Char := s.take size

/-- `dec_str`, _decimal.c:3590-3608, through `unicode_fromascii` with `mpd_to_sci_size`'s length. -/
def cDecStrU (caps : Bool) (d : Dec) : List Char := unicodeFromAscii (toSci d caps) (toSci d caps).length

/-- `dec_repr`, _decimal.c:3611-3627: `mpd_to_sci` with the current context's capitals, formatted
by `PyUnicode_FromFormat("Decimal('%s')", cp)` (`%s` reads to the NUL, which `mpd_to_sci` writes
only at the end). -/
def cDecRepr (caps : Bool) (d : Dec) : List Char := "Decimal('".toList ++ toSci d caps ++ "')".toList

end PyLean.Decimal
