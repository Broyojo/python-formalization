import PyLean.Decimal.CCtxObjProps
import PyLean.Decimal.DecMisc
import PyLean.Decimal.EngExact
import PyLean.Decimal.ExactProps
import PyLean.Decimal.Exact4
import PyLean.Decimal.DelegateExact
import PyLean.Decimal.RoundTrip

/-!
`_decimal`'s `Decimal` and `Context` methods whose bodies are a wrapper around a libmpdec call
(Modules/_decimal/_decimal.c, CPython 3.15.2): the optional `context` argument
(`CONTEXT_CHECK_VA`), the implicit conversion of operands (`convert_op`), the `rounding` argument
(`getround`), the call, and `dec_addstatus`.

The libmpdec arithmetic (`mpd_qquantize`, `mpd_qround_to_int(x)`, `mpd_qdivmod`, `mpd_qpow`,
`mpd_qpowmod`, `mpd_qfinalize`) is a parameter of type `MpdOp1`/`MpdOp2`/...: it reads a work
context, never raises, and reports its conditions in a status word. Those functions live in
libmpdec, which is not in this project's inventory; these rows are the wrappers, and what the
theorems pin is what the wrapper does with any such operation. The difftest instantiates them
with the value models of `_pydecimal`, which `difftest/decimal_diff.py` checks against both twins.
The small libmpdec helpers that decide a result alone (`mpd_class`, `mpd_same_quantum`,
`mpd_qcopy_*`, `mpd_adjexp`, `mpd_to_sci`, `mpd_to_eng`) are mirrored and shown equal to
`_pydecimal`'s functions.

A `Decimal` method's `context` argument is `None` (the current context, `cur` here: what
`current_context` returns, CCtxObj.lean), a context, or another object. The context written to
(its flags) is returned beside the result; when the check refuses the argument nothing is written
and `cur` is returned.

`MPD_Malloc_error` (memory exhaustion) is not modelled: the status words of `mpd_qcopy_abs`,
`mpd_qcopy_negate` and `mpd_qcopy_sign` are then 0, and `dec_addstatus(context, 0)` writes and
raises nothing (_decimal.c:615-616).
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## The wrapper pieces -/

/-- The optional `context` argument of a `Decimal` method. -/
inductive CtxSel where
  | none
  | ctx (c : CContext)
  | other

/-- `CONTEXT_CHECK_VA`, _decimal.c:1783-1791: `None` is the current context, a non-context
raises. -/
def contextCheckVA (cur : CContext) : CtxSel → Py CContext
  | .none => .ok cur
  | .ctx c => .ok c
  | .other => .error (.typeError "optional argument must be a context")

/-- The `TypeError` of `convert_op` (`"conversion from %s to Decimal is not supported"`, the
type name formatted: `~`). -/
def convNotSupported : PyExc := .typeError "~conversion from type to Decimal is not supported"

/-- `convert_op(TYPE_ERR, ...)`, _decimal.c:3319-3344 (`CONVERT_OP_RAISE`, `CONVERT_BINOP_RAISE`):
a `Decimal` is taken as it is, an int exactly (`PyDec_FromLongExact`, `dec_from_long`, which no
int a machine can hold makes inexact), anything else is refused. -/
def convertOpRaise : Arg → Py Dec
  | .dec d => .ok d
  | .int n => cFromInt n
  | _ => .error convNotSupported

/-- `convert_op(NOT_IMPL, ...)` (`CONVERT_BINOP`): `none` is `NotImplemented`. -/
def convertOpNI : Arg → Option Dec
  | .dec d => some d
  | .int n => some (.fin (n < 0) n.natAbs 0)
  | _ => none

/-- `dec_addstatus(context, status)` and then the result `r`: the context with the status merged,
and `r` or the exception (`decAddStatus`, _decimal.c:610-639). -/
def addStatusR {α : Type} (c : CContext) (st : Status) (r : α) : CContext × Py α :=
  match decAddStatus c st with
  | (c', none) => (c', .ok r)
  | (c', some e) => (c', .error e)

/-- A libmpdec operation: it reads the work context, never raises, and reports a status word. -/
abbrev MpdOp1 := CContext → Dec → Dec × Status
abbrev MpdOp2 := CContext → Dec → Dec → Dec × Status
abbrev MpdOp2P := CContext → Dec → Dec → (Dec × Dec) × Status
abbrev MpdOp3 := CContext → Dec → Dec → Dec → Dec × Status

/-- `workctx = *CTX(context)`, then for a `rounding` other than `None` `getround` and
`mpd_qsetround` (whose failure is the unreachable `INTERNAL_ERROR_PTR`). -/
def workCtx (c : CContext) (rounding : CtxArg) : Py CContext :=
  match rounding with
  | .none => .ok c
  | r => (fun m => { c with round := m }) <$> getRound r

/-! ## libmpdec helpers that decide the result alone -/

/-- `mpd_adjexp`, libmpdec/mpdecimal.c:206-210: `exp + digits - 1` (a zero has one digit). -/
def mpdAdjexp : Dec → Int
  | .fin _ c e => e + numDigits c - 1
  | _ => 0

def mpdIsSpecial : Dec → Bool
  | .fin .. => false
  | _ => true

/-- `mpd_set_positive` after `mpd_qcopy` (`mpd_qcopy_abs`, libmpdec/mpdecimal.c:2084-2093). -/
def mpdCopyAbs : Dec → Dec
  | .fin _ c e => .fin false c e
  | .inf _ => .inf false
  | .nan _ s p => .nan false s p

/-- `_mpd_negate` after `mpd_qcopy` (`mpd_qcopy_negate`, libmpdec/mpdecimal.c:2098-2107). -/
def mpdCopyNegate : Dec → Dec
  | .fin n c e => .fin (!n) c e
  | .inf n => .inf (!n)
  | .nan n s p => .nan (!n) s p

def mpdSign : Dec → Bool
  | .fin n _ _ => n
  | .inf n => n
  | .nan n _ _ => n

/-- `mpd_qcopy_sign`, libmpdec/mpdecimal.c:2112-2122: `a` with the sign of `b`. -/
def mpdCopySign (a b : Dec) : Dec :=
  match a with
  | .fin _ c e => .fin (mpdSign b) c e
  | .inf _ => .inf (mpdSign b)
  | .nan _ s p => .nan (mpdSign b) s p

/-- `mpd_isnormal`, libmpdec/mpdecimal.c:355-363. -/
def mpdIsNormal (c : CContext) : Dec → Bool
  | .fin _ co e => co ≠ 0 && decide (e + numDigits co - 1 ≥ c.emin)
  | _ => false

/-- `mpd_class`, libmpdec/mpdecimal.c:2774-2801. -/
def mpdClass (d : Dec) (c : CContext) : String :=
  match d with
  | .nan _ s _ => if !s then "NaN" else "sNaN"
  | .inf n => if !n then "+Infinity" else "-Infinity"
  | .fin n co _ =>
    if !n then
      if co = 0 then "+Zero" else if mpdIsNormal c d then "+Normal" else "+Subnormal"
    else
      if co = 0 then "-Zero" else if mpdIsNormal c d then "-Normal" else "-Subnormal"

/-- `mpd_same_quantum`, Modules/_decimal/libmpdec/mpdecimal.c:7396-7405: for a special operand,
both NaN (`mpd_isnan`: quiet or signaling) or both infinite; otherwise equal exponents. -/
def mpdSameQuantum (a b : Dec) : Bool :=
  if mpdIsSpecial a || mpdIsSpecial b then
    (decide (nanKind a ≠ 0) && decide (nanKind b ≠ 0)) || (isInfinite a && isInfinite b)
  else expOf a == expOf b

/-! ## `Decimal` methods -/

/-- `_decimal_Decimal_adjusted_impl`, _decimal.c:5112-5126: 0 for a special value, else
`mpd_adjexp`. -/
def cAdjusted (self : Dec) : Int := if mpdIsSpecial self then 0 else mpdAdjexp self

/-- `_decimal_Decimal_copy_abs_impl`, _decimal.c:5201-5221, and `_decimal_Decimal_copy_negate_impl`,
:5232-5252: no context is read and the status (memory only) is not consulted otherwise. -/
def cDecCopyAbs (self : Dec) : Dec := mpdCopyAbs self
def cDecCopyNegate (self : Dec) : Dec := mpdCopyNegate self

/-- `_decimal_Decimal_number_class_impl`, _decimal.c:5310-5322. -/
def cDecNumberClass (cur : CContext) (self : Dec) (context : CtxSel) : Py String := do
  let c ← contextCheckVA cur context
  return mpdClass self c

/-- `_decimal_Decimal_to_eng_string_impl`, _decimal.c:5338-5360: `mpd_to_eng_size` with
`CtxCaps(context)`; libmpdec has no int/str limit. -/
def cDecToEngString (cur : CContext) (self : Dec) (context : CtxSel) : Py (List Char) := do
  let c ← contextCheckVA cur context
  return toEng self (c.capitals != 0)

/-- `_decimal_Decimal_copy_sign_impl`, _decimal.c:5432-5461: the context check, both operands
converted (`CONVERT_BINOP_RAISE`, `self` first), `mpd_qcopy_sign`. -/
def cDecCopySign (cur : CContext) (self : Dec) (other : Arg) (context : CtxSel) : Py Dec := do
  let _ ← contextCheckVA cur context
  let a ← convertOpRaise (.dec self)
  let b ← convertOpRaise other
  return mpdCopySign a b

/-- `_decimal_Decimal_same_quantum_impl`, _decimal.c:5474-5491: `CONTEXT_CHECK_VA`,
`CONVERT_BINOP_RAISE` (`self` first), `mpd_same_quantum` as a `bool`. -/
def cDecSameQuantum (cur : CContext) (self : Dec) (other : Arg) (context : CtxSel) : Py Bool := do
  let _ ← contextCheckVA cur context
  let a ← convertOpRaise (.dec self)
  let b ← convertOpRaise other
  return mpdSameQuantum a b

/-- `_decimal_Decimal_quantize_impl`, _decimal.c:5623-5666: the context check, the work context
with `rounding`, the operands, `mpd_qquantize` under the work context, `dec_addstatus` on the
context. -/
def cDecQuantize (mpdQuantize : MpdOp2) (cur : CContext) (self : Dec) (w : Arg) (rounding : CtxArg)
    (context : CtxSel) : CContext × Py Dec :=
  match contextCheckVA cur context with
  | .error e => (cur, .error e)
  | .ok c =>
    match workCtx c rounding with
    | .error e => (c, .error e)
    | .ok workctx =>
      match convertOpRaise (.dec self), convertOpRaise w with
      | .ok a, .ok b =>
        let (r, st) := mpdQuantize workctx a b
        addStatusR c st r
      | .error e, _ => (c, .error e)
      | .ok _, .error e => (c, .error e)

/-- `_decimal_Decimal_to_integral_value_impl`, _decimal.c:4106-4142 (`mpd_qround_to_int`), and
`_decimal_Decimal_to_integral_exact_impl`, :4173-4209 (`mpd_qround_to_intx`): the same body with
another libmpdec call. -/
def cDecToIntegralOp (mpdRound : MpdOp1) (cur : CContext) (self : Dec) (rounding : CtxArg)
    (context : CtxSel) : CContext × Py Dec :=
  match contextCheckVA cur context with
  | .error e => (cur, .error e)
  | .ok c =>
    match workCtx c rounding with
    | .error e => (c, .error e)
    | .ok workctx =>
      let (r, st) := mpdRound workctx self
      addStatusR c st r

def cDecToIntegralValue (mpdRoundToInt : MpdOp1) := cDecToIntegralOp mpdRoundToInt
def cDecToIntegralExact (mpdRoundToIntx : MpdOp1) := cDecToIntegralOp mpdRoundToIntx

/-- `_decimal_Decimal_to_integral_impl`, _decimal.c:4153-4160: `to_integral_value`. -/
def cDecToIntegral (mpdRoundToInt : MpdOp1) (cur : CContext) (self : Dec) (rounding : CtxArg)
    (context : CtxSel) : CContext × Py Dec :=
  cDecToIntegralValue mpdRoundToInt cur self rounding context

/-- `nm_mpd_qdivmod`, _decimal.c:4626-4662 (`divmod(v, w)`): `CURRENT_CONTEXT`, `CONVERT_BINOP`
(`NotImplemented` for an operand that is not a Decimal or an int), `mpd_qdivmod` under the
current context, `dec_addstatus`, then the pair (`_PyTuple_FromPairSteal`, new in 3.15, which
builds the same tuple as 3.14's `Py_BuildValue`). `none` is `NotImplemented`. -/
def cNmDivmod (mpdDivmodOp : MpdOp2P) (cur : CContext) (v w : Arg) : CContext × Py (Option (Dec × Dec)) :=
  match convertOpNI v with
  | none => (cur, .ok none)
  | some a =>
    match convertOpNI w with
    | none => (cur, .ok none)
    | some b =>
      let (qr, st) := mpdDivmodOp cur a b
      addStatusR cur st (some qr)

/-- `_decimal_Decimal_as_tuple_impl`, _decimal.c:4305-4398: the sign; for an infinity `'F'` and
`(0,)` ("decimal.py has non-compliant infinity payloads"); otherwise the exponent (`'n'`/`'N'` for
a NaN) and, when the coefficient has words (`x->len > 0`: any finite value, a zero included, and
a NaN with a payload), the digits of `mpd_to_sci` of the coefficient as an integer, else `()`. -/
def cAsTuple (self : Dec) : PyVal × List PyVal × PyVal :=
  let sign : PyVal := .int (if mpdSign self then 1 else 0)
  match self with
  | .inf _ => (sign, [.int 0], .str "F")
  | _ =>
    let expt : PyVal := match self with
      | .nan _ s _ => .str (if s then "N" else "n")
      | .fin _ _ e => .int e
      | .inf _ => .str "F"
    let (len, co) : Bool × Nat := match self with
      | .nan _ _ p => (p ≠ 0, p)
      | .fin _ c _ => (true, c)
      | .inf _ => (false, 0)
    let coeff : List PyVal :=
      if len then (toSci (.fin false co 0) true).map (fun ch => .int (ch.toNat - 48)) else []
    (sign, coeff, expt)

/-- `PyDec_AsFloat`, _decimal.c:4210-4241: a NaN gives `float("nan")` or `float("-nan")` (a
signaling one raises), anything else `float(dec_str(dec))`; `dec_str` spells with the current
context's `capitals` (`caps`). `self` is read through its slots: a subclass's `__str__` or
`__float__` is not called. -/
def cDecAsFloat (caps : Bool) (self : Dec) : Py F64 := do
  match self with
  | .nan neg s _ =>
    if s then throw (.valueError "cannot convert signaling NaN to float")
    PyFloat_FromString (.str (cps (if neg then "-nan".toList else "nan".toList)))
  | d => PyFloat_FromString (.str (cps (toSci d caps)))

/-- `_decimal_Decimal___complex___impl`, _decimal.c:5753-5772: `PyDec_AsFloat`, `PyFloat_AsDouble`
(which cannot fail on a float), `PyComplex_FromDoubles(x, 0)`. -/
def cDecComplex (caps : Bool) (self : Dec) : Py (F64 × F64) := do
  let x ← cDecAsFloat caps self
  return (x, F64.zero false)

/-- `_decimal_Decimal___reduce___impl`, _decimal.c:5951-5966: `(type(self), (dec_str(self),))`,
`dec_str` with the current context's `capitals`. -/
def cDecReduce (cls : ClsId) (caps : Bool) (self : Dec) : ClsId × List Char := (cls, toSci self caps)

/-! ## `Context` methods -/

/-- `_decimal_Context_divmod_impl`, _decimal.c:6689-6723: both operands converted (`TypeError`
otherwise), `mpd_qdivmod` under the context, `dec_addstatus`, the pair. -/
def cCtxDivmod (mpdDivmodOp : MpdOp2P) (c : CContext) (x y : Arg) : CContext × Py (Dec × Dec) :=
  match convertOpRaise x, convertOpRaise y with
  | .ok a, .ok b =>
    let (qr, st) := mpdDivmodOp c a b
    addStatusR c st qr
  | .error e, _ => (c, .error e)
  | .ok _, .error e => (c, .error e)

/-- `_decimal_Context_power_impl`, _decimal.c:6754-6799: `base` and `exp` converted, then `mod`
unless it is `None`; `mpd_qpow`, or `mpd_qpowmod` with a modulus; `dec_addstatus`. -/
def cCtxPower (mpdPow : MpdOp2) (mpdPowmod : MpdOp3) (c : CContext) (base exp : Arg) (mod : Option Arg) :
    CContext × Py Dec :=
  match convertOpRaise base, convertOpRaise exp with
  | .error e, _ => (c, .error e)
  | .ok _, .error e => (c, .error e)
  | .ok a, .ok b =>
    match mod with
    | none =>
      let (r, st) := mpdPow c a b
      addStatusR c st r
    | some m =>
      match convertOpRaise m with
      | .error e => (c, .error e)
      | .ok cm =>
        let (r, st) := mpdPowmod c a b cm
        addStatusR c st r

/-- `PyDec_Check(x)` for the two methods that take only a `Decimal`. -/
def decOnly : Arg → Py Dec
  | .dec d => .ok d
  | _ => .error (.typeError "argument must be a Decimal")

/-- `_decimal_Context_is_canonical_impl`, _decimal.c:6962-6975 (`mpd_iscanonical` is 1), and
`_decimal_Context_canonical_impl`, :7020-7033 (`x` itself). -/
def cCtxIsCanonical (x : Arg) : Py Bool := do
  let _ ← decOnly x
  return true
def cCtxCanonical (x : Arg) : Py Dec := decOnly x

/-- `_decimal_Context__apply_impl`, _decimal.c:6984-6996, and `dec_apply`, :3151-3176:
`mpd_qcopy` (memory status only, so its `dec_addstatus`, :3163-3167, merges and raises nothing
without an allocator model), then `mpd_qfinalize` under the context and `dec_addstatus`
(:3169-3173). -/
def cCtxApply (mpdFinalize : MpdOp1) (c : CContext) (x : Arg) : CContext × Py Dec :=
  match convertOpRaise x with
  | .error e => (c, .error e)
  | .ok a =>
    let (r, st) := mpdFinalize c a
    addStatusR c st r

/-- `_decimal_Context_copy_abs_impl`, _decimal.c:7041-7065; `_decimal_Context_copy_negate_impl`,
:7090-7114; `_decimal_Context_copy_decimal_impl`, :7073-7082 (`CONVERT_OP_RAISE` alone). -/
def cCtxCopyAbs (x : Arg) : Py Dec := do return mpdCopyAbs (← convertOpRaise x)
def cCtxCopyNegate (x : Arg) : Py Dec := do return mpdCopyNegate (← convertOpRaise x)
def cCtxCopyDecimal (x : Arg) : Py Dec := convertOpRaise x

/-- `_decimal_Context_number_class_impl`, _decimal.c:7158-7172. -/
def cCtxNumberClass (c : CContext) (x : Arg) : Py String := do
  return mpdClass (← convertOpRaise x) c

/-- `_decimal_Context_to_sci_string_impl`, _decimal.c:7180-7203, and `_to_eng_string_impl`,
:7211-7234: `mpd_to_sci_size` / `mpd_to_eng_size` with `CtxCaps(context)`. -/
def cCtxToSciString (c : CContext) (x : Arg) : Py (List Char) := do
  return toSci (← convertOpRaise x) (c.capitals != 0)
def cCtxToEngString (c : CContext) (x : Arg) : Py (List Char) := do
  return toEng (← convertOpRaise x) (c.capitals != 0)

/-- `_decimal_Context_copy_sign_impl`, _decimal.c:7274-7301, and `_decimal_Context_same_quantum_impl`,
:7446-7461: `CONVERT_BINOP_RAISE` (x first), then `mpd_qcopy_sign` / `mpd_same_quantum`. -/
def cCtxCopySign (x y : Arg) : Py Dec := do
  let a ← convertOpRaise x
  let b ← convertOpRaise y
  return mpdCopySign a b
def cCtxSameQuantum (x y : Arg) : Py Bool := do
  let a ← convertOpRaise x
  let b ← convertOpRaise y
  return mpdSameQuantum a b

end PyLean.Decimal
