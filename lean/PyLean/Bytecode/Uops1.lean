import PyLean.Bytecode.Stack
import PyLean.Binary64.Float
import PyLean.RangeSlice.Model

/-!
Step rules of `Python/bytecodes.c`, part 1: lines 146-1712 (constants, locals,
unary and binary operators and their specializations, subscripts, `raise`,
`return`, `yield`, `send`, exception handling, names).

Every `inst`/`op`/`macro` is one definition of the same name, in source order,
with the signature of the DSL. The citation on a definition is its line in
`Python/bytecodes.c`. A `macro` is the sequence of its uops. Reference counting,
`STAT_INC`, `QSBR_QUIESCENT_STATE` and free-threading locks are left out: they do
nothing on the default GIL build that Python can see.
-/

namespace PyLean.Bytecode.Uop

open PyLean.Bytecode

/-- Binary64 helpers (the `double` arithmetic of the float specializations). -/
def toF (b : UInt64) : Binary64.F64 := Binary64.F64.ofBits b.toNat
def ofF (x : Binary64.F64) : UInt64 := x.bits.toUInt64
def fadd (a b : UInt64) : UInt64 := ofF (Binary64.F64.add (toF a) (toF b))
def fsub (a b : UInt64) : UInt64 := ofF (Binary64.F64.sub (toF a) (toF b))
def fmul (a b : UInt64) : UInt64 := ofF (Binary64.F64.mul (toF a) (toF b))

/-- `COMPARISON_BIT(x, y)`, `Include/internal/pycore_code.h:523`. -/
def comparisonBit (ge le : Bool) : Nat :=
  1 <<< (2 * (if ge then 1 else 0) + (if le then 1 else 0))

/-- `_PyLong_IsNonNegativeCompact`: one digit of 30 bits and not negative. -/
def isNonNegCompact (i : Int) : Bool := 0 ≤ i && i < (2 : Int) ^ 30
/-- `_PyLong_IsCompact`: at most one digit. -/
def isCompact (i : Int) : Bool := -((2 : Int) ^ 30) < i && i < (2 : Int) ^ 30

/-- `Py_ARRAY_LENGTH(_Py_SINGLETON(strings).ascii)`. -/
def asciiLimit : Nat := 128

/-! ### Lines 146-253: no-ops, RESUME -/

/-- `Python/bytecodes.c:148`. -/
def NOP : M Unit := pure ()
/-- `:156`. -/
def NOT_TAKEN : M Unit := NOP
/-- `check_periodics`, `Python/ceval_macros.h:541-548`: with an event pending, the result of
`_Py_HandlePending`. Which handler runs is not modelled; whether it fails is `Rt.pendingExc`,
and the event is consumed either way. -/
def checkPeriodics : RM Unit := fun rt =>
  if rt.pendingExc == .null then .ok () rt
  else raiseVal rt.pendingExc { rt with pendingExc := .null }
/-- `:158-161`: `ERROR_IF(err != 0)` (`:160`) with nothing popped. -/
def _CHECK_PERIODIC : M Unit := BM.lift (checkPeriodics : RM Unit)
/-- `check_periodics_at_end`, `Python/ceval_macros.h:550-563`: as `check_periodics`, except that
nothing is handled when the code unit before this instruction is `LOAD_SPECIAL`
(`frame->instr_ptr[-1].op.code == LOAD_SPECIAL`), so that the `__enter__`/`__exit__` call of a
`with` block runs without an interrupt in between. -/
def checkPeriodicsAtEnd (e : Env) : BM Unit := fun r =>
  if r.rt.pendingExc == .null then .ok () r
  else
    let prev := ((e.P[r.frame.code]?).bind fun c => c.instrs[r.frame.instrPtr - 1]?).map (·.op)
    if r.frame.instrPtr != 0 && prev == some .LOAD_SPECIAL then .ok () r
    else RM.lift checkPeriodics r
/-- `:163-166`: `ERROR_IF(err != 0)` with nothing popped; it ends the `CALL` family's macros. -/
def _CHECK_PERIODIC_AT_END (e : Env) : M Unit := BM.lift (checkPeriodicsAtEnd e)
/-- `:168-173`: `check_periodics` unless the location bits of the oparg
(`oparg & RESUME_OPARG_LOCATION_MASK`, 7) are `RESUME_AFTER_YIELD_FROM` (2) or above
(`Include/internal/pycore_opcode_utils.h:86-92`), with `ERROR_IF(err != 0)` popping nothing. -/
def _CHECK_PERIODIC_IF_NOT_YIELD_FROM (e : Env) : M Unit :=
  if e.oparg &&& 7 < 2 then _CHECK_PERIODIC else pure ()
/-- `:175`. Rewriting `RESUME` to `RESUME_CHECK` is the quickening relation. -/
def _QUICKEN_RESUME : M Unit := pure ()
/-- `:179-200`. No monitoring tool is active in the model, so the code's instrumentation version
equals the global one and nothing is instrumented. -/
def _MAYBE_INSTRUMENT : M Unit := pure ()
/-- `:202`. Thread-local bytecode exists only on the free-threaded build. -/
def _LOAD_BYTECODE : M Unit := pure ()
/-- `:220-224`. -/
def RESUME (e : Env) : M Unit := do
  _LOAD_BYTECODE; _MAYBE_INSTRUMENT; _QUICKEN_RESUME; _CHECK_PERIODIC_IF_NOT_YIELD_FROM e
/-- `:230-243`: `DEOPT_IF(eval_breaker != version)`. With no monitoring tool the code's
instrumentation version is the global one, the version bits of `eval_breaker`, so the two differ
exactly when an event bit is set (`_PY_EVAL_EVENTS_MASK`). An event whose handlers succeed is
`pendingExc = .null`, and deopting to `RESUME`, which handles it and goes on, has the same effect
as not deopting, so the guard fails exactly when `pendingExc` is set. The Emscripten signal clock
and the free-threaded `tlbc_index` check are not on this build. -/
def _RESUME_CHECK : M Unit := BM.lift fun r => deoptIf (r.rt.pendingExc != .null) r
/-- `:226-228`: `unused/1 + _RESUME_CHECK`; a failed guard runs `RESUME` (dispatch's `withDeopt`). -/
def RESUME_CHECK : M Unit := _RESUME_CHECK
/-- `:245`: `_RESUME_CHECK + _JIT`, and `_JIT` does nothing with tier 2 not built. -/
def RESUME_CHECK_JIT : M Unit := RESUME_CHECK
/-- `:250-258`. Tools are the identity without a registered callback. -/
def _MONITOR_RESUME : M Unit := pure ()
/-- `:260-265`. -/
def INSTRUMENTED_RESUME (e : Env) : M Unit := do
  _LOAD_BYTECODE; _MAYBE_INSTRUMENT; _CHECK_PERIODIC_IF_NOT_YIELD_FROM e; _MONITOR_RESUME

/-! ### Lines 265-406: locals and constants -/

/-- `:271`. -/
def LOAD_FAST_CHECK (e : Env) : M Unit := stk 0 1 fun _ => do
  let v ← getLocal e.oparg
  if v == .null then
    let co ← getCode e.P
    let n := co.localsplusnames.getD e.oparg ""
    (formatExcCheckArg "UnboundLocalError" (unboundLocalMsg n) n : RM _)
  pure [v]

/-- `:283`. -/
def LOAD_FAST (e : Env) : M Unit := stk 0 1 fun _ => do pure [← getLocal e.oparg]
/-- `:288`. A borrow is a copy once refcounts are gone. -/
def LOAD_FAST_BORROW (e : Env) : M Unit := stk 0 1 fun _ => do pure [← getLocal e.oparg]
/-- `:293`. -/
def LOAD_FAST_AND_CLEAR (e : Env) : M Unit := stk 0 1 fun _ => do
  let v ← getLocal e.oparg
  setLocal e.oparg .null
  pure [v]
/-- `:298`. -/
def LOAD_FAST_LOAD_FAST (e : Env) : M Unit := stk 0 2 fun _ => do
  let v1 ← getLocal (e.oparg >>> 4)
  let v2 ← getLocal (e.oparg &&& 15)
  pure [v1, v2]
/-- `:305`. -/
def LOAD_FAST_BORROW_LOAD_FAST_BORROW (e : Env) : M Unit := stk 0 2 fun _ => do
  let v1 ← getLocal (e.oparg >>> 4)
  let v2 ← getLocal (e.oparg &&& 15)
  pure [v1, v2]

/-- `GETITEM(FRAME_CO_CONSTS, oparg)`. -/
def getConst (e : Env) : BM Val := do
  let co ← getCode e.P
  match co.consts[e.oparg]? with
  | some v => pure v
  | none => fault "const index out of range"

/-- `GETITEM(FRAME_CO_NAMES, i)`. -/
def getName (e : Env) (i : Nat) : BM String := do
  let co ← getCode e.P
  match co.names[i]? with
  | some v => pure v
  | none => fault "name index out of range"

/-- `:312`. -/
def LOAD_CONST (e : Env) : M Unit := stk 0 1 fun _ => do pure [← getConst e]
/-- `:317`. -/
def LOAD_SMALL_INT (e : Env) : M Unit := stk 0 1 fun _ => pure [.int e.oparg]
/-- `:323`. -/
def STORE_FAST (e : Env) : M Unit := stk 1 0 fun
  | [v] => do setLocal e.oparg v; pure []
  | _ => fault "arity"
/-- `:336`. -/
def STORE_FAST_LOAD_FAST (e : Env) : M Unit := stk 1 1 fun
  | [v] => do
    setLocal (e.oparg >>> 4) v
    pure [← getLocal (e.oparg &&& 15)]
  | _ => fault "arity"
/-- `:346`. -/
def STORE_FAST_STORE_FAST (e : Env) : M Unit := stk 2 0 fun
  | [v2, v1] => do
    setLocal (e.oparg >>> 4) v1
    setLocal (e.oparg &&& 15) v2
    pure []
  | _ => fault "arity"
/-- `:359`. -/
def POP_TOP : M Unit := stk 1 0 fun _ => pure []
/-- `:389`. -/
def PUSH_NULL : M Unit := stk 0 1 fun _ => pure [.null]
/-- `:393`. -/
def END_FOR : M Unit := stk 1 0 fun _ => pure []
/-- `:403`: `(iter, index_or_null -- )`. -/
def POP_ITER : M Unit := stk 2 0 fun _ => pure []
/-- `:409`. The `StopIteration` monitoring event has no effect without a tool. -/
def INSTRUMENTED_END_FOR : M Unit := stk 3 2 fun
  | [r, i, _] => pure [r, i]
  | _ => fault "arity"
/-- `:421`. -/
def INSTRUMENTED_POP_ITER : M Unit := stk 2 0 fun _ => pure []
/-- `:428`: `(receiver, index_or_null, value -- val)`. -/
def END_SEND : M Unit := stk 3 1 fun
  | [_, _, v] => pure [v]
  | _ => fault "arity"
/-- `:436`. -/
def INSTRUMENTED_END_SEND : M Unit := END_SEND

/-! ### Lines 455-595: unary operators and `TO_BOOL` -/

/-- `:451`: `_UNARY_NEGATIVE + POP_TOP`. `_UNARY_NEGATIVE` (`:453-461`) is `(value -- res, v)`
and leaves through `ERROR_NO_POP()` when `PyNumber_Negative` fails, so the operand stays on the
stack for the handler; `stkK` keeps it. The `POP_TOP` of `v` is folded in. -/
def UNARY_NEGATIVE (e : Env) : M Unit := stkK 1 1 fun
  | [v] => do pure [← e.om.negative e.ctx v]
  | _ => fault "arity"
/-- `:453-461`: `(value -- res, v)`. `PyNumber_Negative` of the borrowed operand; when it fails,
`ERROR_NO_POP()` leaves through `error` with `value` still on the stack (`stkK`); on success `res`
is pushed with the operand `v` above it, which the macro's `POP_TOP` then drops. -/
def _UNARY_NEGATIVE (e : Env) : M Unit := stkK 1 2 fun
  | [v] => do pure [← e.om.negative e.ctx v, v]
  | _ => fault "arity"
/-- `-x` on a C `double`: the sign bit flipped, NaN payload kept. -/
def fneg (x : UInt64) : UInt64 := x ^^^ 0x8000000000000000
/-- `:465-475`, tier 2 only: `assert(PyFloat_CheckExact(val_o))` (`:467`, the asserts are compiled
out; the model faults), `dres = -ob_fval` stored back into the operand (`:470-471`), `res = value`
and `v = PyStackRef_NULL` (`:472-473`). Nothing can fail. The operand object itself is reused, which
the optimizer only emits when it is uniquely referenced (`assert(_PyObject_IsUniquelyReferenced)`,
`:468`); floats are values in the model, so `res` is the negated value. -/
def _UNARY_NEGATIVE_FLOAT_INPLACE : M Unit := stk 1 2 fun
  | [.float x] => pure [.float (fneg x), .null]
  | _ => fault "_UNARY_NEGATIVE_FLOAT_INPLACE on a non-float"
/-- `:477`. -/
def UNARY_NOT : M Unit := stk 1 1 fun
  | [.bool b] => pure [.bool !b]
  | _ => fault "UNARY_NOT on a non-bool"
/-- `:493`. The counter is not modelled; rewriting is the quickening relation. -/
def _SPECIALIZE_TO_BOOL : M Unit := pure ()
/-- `:505`. -/
def _TO_BOOL (e : Env) : M Unit := stk 1 1 fun
  | [v] => do pure [.bool (← e.om.isTrue e.ctx v)]
  | _ => fault "arity"
/-- `:512`. -/
def TO_BOOL (e : Env) : M Unit := do _SPECIALIZE_TO_BOOL; _TO_BOOL e

/-- `:514`: `EXIT_IF(!PyStackRef_BoolCheck(value))`. -/
def TO_BOOL_BOOL : M Unit := guardTop 1 fun
  | [.bool _] => pure false
  | _ => pure true

/-- `PyList_CheckExact` on a value. -/
def notList (v : Val) : BM Bool := do return !(← (isExactList v : RM Bool))
/-- `PyTuple_CheckExact`. -/
def notTuple (v : Val) : BM Bool := do return !(← (isExactTuple v : RM Bool))
/-- `PyDict_CheckExact`. -/
def notDict (v : Val) : BM Bool := do return !(← (isExactDict v : RM Bool))
/-- `PySlice_Check`. -/
def notSlice (v : Val) : BM Bool := do
  match v with
  | .ref a =>
    match ← (getObj a : RM Obj) with
    | .slice .. => pure false
    | _ => pure true
  | _ => pure true
def notInt : Val → Bool
  | .int _ => false
  | _ => true
def notFloat : Val → Bool
  | .float _ => false
  | _ => true
def notStr : Val → Bool
  | .str _ => false
  | _ => true

/-- `:530`. -/
def _GUARD_NOS_LIST : M Unit := guardTop 2 fun
  | [nos, _] => notList nos
  | _ => fault "arity"
/-- `:535`. -/
def _GUARD_TOS_LIST : M Unit := guardTop 1 fun
  | [tos] => notList tos
  | _ => fault "arity"
/-- `:540`. -/
def _GUARD_TOS_SLICE : M Unit := guardTop 1 fun
  | [tos] => notSlice tos
  | _ => fault "arity"
/-- `:547`. -/
def _TO_BOOL_LIST : M Unit := stk 1 1 fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .list items => pure [.bool (items.size != 0)]
    | _ => fault "not a list"
  | _ => fault "not a list"
/-- `:545`. -/
def TO_BOOL_LIST : M Unit := do _GUARD_TOS_LIST; _TO_BOOL_LIST
/-- `:556`: `EXIT_IF(!PyStackRef_IsNone(value))`, then `False`. -/
def TO_BOOL_NONE : M Unit := stk 1 1 fun
  | [.none] => pure [.bool false]
  | _ => throw .deopt
/-- `:570`. -/
def _GUARD_NOS_UNICODE : M Unit := guardTop 2 fun
  | [nos, _] => pure (notStr nos)
  | _ => fault "arity"
/-- `:575`. -/
def _GUARD_TOS_UNICODE : M Unit := guardTop 1 fun
  | [v] => pure (notStr v)
  | _ => fault "arity"
/-- `:580`. -/
def _TO_BOOL_STR : M Unit := stk 1 1 fun
  | [.str s] => pure [.bool (s != "")]
  | _ => fault "not a str"
/-- `:588`. -/
def TO_BOOL_STR : M Unit := do _GUARD_TOS_UNICODE; _TO_BOOL_STR
/-- `_REPLACE_WITH_TRUE`, `:591-595`, `(value -- res, v)`: `True` with the value above it. -/
def _REPLACE_WITH_TRUE : M Unit := stk 1 2 fun
  | [v] => pure [.bool true, v]
  | _ => fault "arity"

/-- `Py_TYPE(v)->tp_version_tag` for types that have one. -/
def typeVersionOf (v : Val) : BM Nat := do
  match ← (typeOf v : RM Val) with
  | .ref a =>
    match ← (getObj a : RM Obj) with
    | .cls c => pure c.version
    | _ => pure 0
  | _ => pure 0

/-- `((PyTypeObject *)t)->tp_version_tag` of a type object `t`: a class's version; a builtin type
object, an immediate (`Val.cls`), reads as `0`, the convention of `typeVersionOf`. -/
def tpVersionTag (t : Val) : BM Nat := do
  match t with
  | .ref a =>
    match ← (getObj a : RM Obj) with
    | .cls c => pure c.version
    | _ => pure 0
  | _ => pure 0

/-- The version stored in the inline cache at position `i`. -/
def cacheNat (e : Env) (i : Nat) : Nat :=
  match e.cache[i]? with
  | some (.tagged n) => n
  | _ => 0

/-- `:2862`. -/
def _GUARD_TYPE_VERSION (e : Env) : M Unit := guardTop 1 fun
  | [o] => do return (← typeVersionOf o) != cacheNat e 0
  | _ => fault "arity"

/-- `TO_BOOL_ALWAYS_TRUE`, `:597-602`: `unused/1 + _RECORD_TOS_TYPE + _GUARD_TYPE_VERSION +
_REPLACE_WITH_TRUE + POP_TOP`; `_RECORD_TOS_TYPE` records for tier 2 only. Cache `[type_version]`. -/
def TO_BOOL_ALWAYS_TRUE (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; _REPLACE_WITH_TRUE; POP_TOP
/-- `:604`: `_UNARY_INVERT + POP_TOP`. `_UNARY_INVERT` (`:606-614`) leaves through
`ERROR_NO_POP()` when `PyNumber_Invert` fails, keeping the operand, as `UNARY_NEGATIVE`. -/
def UNARY_INVERT (e : Env) : M Unit := stkK 1 1 fun
  | [v] => do pure [← e.om.invert e.ctx v]
  | _ => fault "arity"
/-- `:606-614`: `(value -- res, v)`, `PyNumber_Invert` with `ERROR_NO_POP()` on failure, as
`_UNARY_NEGATIVE`. -/
def _UNARY_INVERT (e : Env) : M Unit := stkK 1 2 fun
  | [v] => do pure [← e.om.invert e.ctx v, v]
  | _ => fault "arity"

/-! ### Lines 615-890: `BINARY_OP` specializations

On 3.15 the arithmetic uops are `(left, right -- res, l, r)`, and each macro ends in two
`_POP_TOP_INT`, `_POP_TOP_FLOAT` or `_POP_TOP_UNICODE`. Those pops only drop an exact `int`,
`float` or `str`, so the model folds them into the uop's `stk 2 1`. The failure these uops can
take with the inputs kept is `PyFloat_FromDouble` or the concatenation running out of memory,
which is not modelled. -/

/-- `_PyLong_CheckExactAndCompact`, `Include/internal/pycore_long.h:344`, negated: an exact
`int` of at most one digit is what both int guards ask for on 3.15. -/
def notCompactInt : Val → Bool
  | .int i => !isCompact i
  | _ => true
/-- `:635`. -/
def _GUARD_NOS_INT : M Unit := guardTop 2 fun
  | [l, _] => pure (notCompactInt l)
  | _ => fault "arity"
/-- `:640`. -/
def _GUARD_TOS_INT : M Unit := guardTop 1 fun
  | [v] => pure (notCompactInt v)
  | _ => fault "arity"
/-- `:645-649`: `assert(Py_TYPE(left_o) == &PyLong_Type)` (the optimizer emits it only for a value
it knows to be an exact int; the model faults on anything else), then
`EXIT_IF(!_PyLong_IsCompact(left_o))`. -/
def _GUARD_NOS_OVERFLOWED : M Unit := guardTop 2 fun
  | [.int l, _] => pure !(isCompact l)
  | [_, _] => fault "_GUARD_NOS_OVERFLOWED on a non-int"
  | _ => fault "arity"
/-- `:651-655`: as `_GUARD_NOS_OVERFLOWED`, on the top of the stack. -/
def _GUARD_TOS_OVERFLOWED : M Unit := guardTop 1 fun
  | [.int v] => pure !(isCompact v)
  | [_] => fault "_GUARD_TOS_OVERFLOWED on a non-int"
  | _ => fault "arity"
/-- `:369`: `assert(PyLong_CheckExact(value))` and a close, which has no effect the model
can see. -/
def _POP_TOP_INT : M Unit := stk 1 0 fun
  | [.int _] => pure []
  | _ => fault "_POP_TOP_INT on a non-int"
/-- `:379`: as `_POP_TOP_INT`, for an exact `str`. -/
def _POP_TOP_UNICODE : M Unit := stk 1 0 fun
  | [.str _] => pure []
  | _ => fault "_POP_TOP_UNICODE on a non-str"
/-- `:519`: `(value -- res, v)`. `_PyLong_IsZero` tests the sign bits, which are zero only for
`0`. -/
def _TO_BOOL_INT : M Unit := stk 1 2 fun
  | [.int i] => pure [.bool (i != 0), .int i]
  | _ => fault "_TO_BOOL_INT on a non-int"
/-- `:527`: `_GUARD_TOS_INT + unused/1 + unused/2 + _TO_BOOL_INT + _POP_TOP_INT`. Since 3.15 the
guard is `_GUARD_TOS_INT`, so an int of more than one digit exits to `TO_BOOL`. -/
def TO_BOOL_INT : M Unit := do _GUARD_TOS_INT; _TO_BOOL_INT; _POP_TOP_INT
/-- `medium_from_stwodigits`, `Objects/longobject.c:328-336`, as the fast paths see it: a
result outside `is_medium_int` (:53-58) comes back as `PyStackRef_NULL`, and the caller's
`EXIT_IF(PyStackRef_IsNull(res))` sends the instruction to its generic form. The
allocation failure on the same path is not modelled. -/
def compactResult (x : Int) : BM (List Val) := if isCompact x then pure [.int x] else throw .deopt
/-- `:657`, `_PyCompactLong_Multiply`. -/
def _BINARY_OP_MULTIPLY_INT : M Unit := stk 2 1 fun
  | [.int l, .int r] => compactResult (l * r)
  | _ => fault "not ints"
/-- `:672`, `_PyCompactLong_Add`. -/
def _BINARY_OP_ADD_INT : M Unit := stk 2 1 fun
  | [.int l, .int r] => compactResult (l + r)
  | _ => fault "not ints"
/-- `:687`, `_PyCompactLong_Subtract`. -/
def _BINARY_OP_SUBTRACT_INT : M Unit := stk 2 1 fun
  | [.int l, .int r] => compactResult (l - r)
  | _ => fault "not ints"
/-- `:702`. -/
def BINARY_OP_MULTIPLY_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_INT; _BINARY_OP_MULTIPLY_INT
/-- `:705`. -/
def BINARY_OP_ADD_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_INT; _BINARY_OP_ADD_INT
/-- `:708`. -/
def BINARY_OP_SUBTRACT_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_INT; _BINARY_OP_SUBTRACT_INT
/-- `_PY_IS_SMALL_INT(val)`, `Include/internal/pycore_long.h:67-68`, with `_PY_NSMALLNEGINTS` 5 and
`_PY_NSMALLPOSINTS` 1025 (`Include/internal/pycore_runtime_structs.h:97-98`). -/
def isSmallInt (x : Int) : Bool := -5 ≤ x && x < 1025
/-- The one-digit test of `INT_INPLACE_OP`, `Python/ceval_macros.h:663-665`:
`(twodigits)((stwodigits)result) + PyLong_MASK < (twodigits)PyLong_MASK + PyLong_BASE`, in 64-bit
unsigned arithmetic, `PyLong_SHIFT` being 30. -/
def oneDigit (x : Int) : Bool :=
  (x % 18446744073709551616 + 1073741823) % 18446744073709551616 < 1073741823 + 1073741824
/-- `INT_INPLACE_OP(left, right, TARGET, OP, FUNC)`, `Python/ceval_macros.h:650-679`, then the uop's
`EXIT_IF(PyStackRef_IsNull(_int_inplace_res))`, `l = left`, `r = right` (`:714-721` and the five
like it). `right` says whether `TARGET` is `right`. `imm` is `_Py_IsImmortal(target_o)` (`:654`),
a fact about the reference count that the model does not track (small ints are immortal; whether
any other int is depends on its history), so it is a parameter: the uops are stated for both
answers. When the target is not immortal, the result `left_val OP right_val` (a `Py_ssize_t`; the
operands are compact, so it cannot overflow) is not a small int and fits one digit, the target
object is overwritten with the result (`:667-671`) and `_int_inplace_res` is a new reference to it:
the slot that held the target now reads the result. Otherwise `FUNC` (`_PyCompactLong_Add` etc.)
runs (`:675-679`), whose `NULL` for a result that is not medium exits (`compactResult`). The
operands are compact exact ints by the guards the optimizer put before it; anything else is the
asserts (`:658-661` read `_PyLong_CompactValue`), and the model faults. -/
def intInplaceBody (op : Int → Int → Int) (right imm : Bool) : List Val → BM (List Val)
  | [.int l, .int r] => do
    let result := op l r
    if !imm && !isSmallInt result && oneDigit result then
      pure [.int result, .int (if right then l else result), .int (if right then result else r)]
    else
      let res ← compactResult result
      pure (res ++ [.int l, .int r])
  | _ => fault "INT_INPLACE_OP on non-ints"
/-- `:714-721`, tier 2. -/
def _BINARY_OP_ADD_INT_INPLACE (imm : Bool) : M Unit := stk 2 3 (intInplaceBody (· + ·) false imm)
/-- `:723-730`, tier 2. -/
def _BINARY_OP_SUBTRACT_INT_INPLACE (imm : Bool) : M Unit := stk 2 3 (intInplaceBody (· - ·) false imm)
/-- `:732-739`, tier 2. -/
def _BINARY_OP_MULTIPLY_INT_INPLACE (imm : Bool) : M Unit := stk 2 3 (intInplaceBody (· * ·) false imm)
/-- `:741-748`, tier 2. -/
def _BINARY_OP_ADD_INT_INPLACE_RIGHT (imm : Bool) : M Unit := stk 2 3 (intInplaceBody (· + ·) true imm)
/-- `:750-757`, tier 2. -/
def _BINARY_OP_SUBTRACT_INT_INPLACE_RIGHT (imm : Bool) : M Unit :=
  stk 2 3 (intInplaceBody (· - ·) true imm)
/-- `:759-766`, tier 2. -/
def _BINARY_OP_MULTIPLY_INT_INPLACE_RIGHT (imm : Bool) : M Unit :=
  stk 2 3 (intInplaceBody (· * ·) true imm)
/-- `:768`. -/
def _GUARD_NOS_FLOAT : M Unit := guardTop 2 fun
  | [l, _] => pure (notFloat l)
  | _ => fault "arity"
/-- `:773`. -/
def _GUARD_TOS_FLOAT : M Unit := guardTop 1 fun
  | [v] => pure (notFloat v)
  | _ => fault "arity"
/-- `:778`. -/
def _BINARY_OP_MULTIPLY_FLOAT : M Unit := stk 2 1 fun
  | [.float l, .float r] => pure [.float (fmul l r)]
  | _ => fault "not floats"
/-- `:798`. -/
def _BINARY_OP_ADD_FLOAT : M Unit := stk 2 1 fun
  | [.float l, .float r] => pure [.float (fadd l r)]
  | _ => fault "not floats"
/-- `:818`. -/
def _BINARY_OP_SUBTRACT_FLOAT : M Unit := stk 2 1 fun
  | [.float l, .float r] => pure [.float (fsub l r)]
  | _ => fault "not floats"
/-- `:838`. -/
def BINARY_OP_MULTIPLY_FLOAT : M Unit := do _GUARD_TOS_FLOAT; _GUARD_NOS_FLOAT; _BINARY_OP_MULTIPLY_FLOAT
/-- `:840`. -/
def BINARY_OP_ADD_FLOAT : M Unit := do _GUARD_TOS_FLOAT; _GUARD_NOS_FLOAT; _BINARY_OP_ADD_FLOAT
/-- `:842`. -/
def BINARY_OP_SUBTRACT_FLOAT : M Unit := do _GUARD_TOS_FLOAT; _GUARD_NOS_FLOAT; _BINARY_OP_SUBTRACT_FLOAT
/-- `FLOAT_INPLACE_OP(left, right, TARGET, OP)`, `Python/ceval_macros.h:599-613`, and the uop's
outputs: `_dres = left OP right` in `double` arithmetic is stored into `TARGET` (`:608-612`). For
`TARGET` = `left` (`right = false`, `:849-872`) the outputs are `res = left`, `l = NULL`,
`r = right`; for `TARGET` = `right` (`:874-897`) `res = right`, `l = left`, `r = NULL`. The
optimizer emits these only for a uniquely referenced target (`assert` at `:605-606`), and floats
are values in the model, so `res` carries the result. Non-floats are the asserts (`:603-604`). -/
def floatInplaceBody (f : UInt64 → UInt64 → UInt64) (right : Bool) : List Val → BM (List Val)
  | [.float l, .float r] =>
    pure (if right then [.float (f l r), .float l, .null] else [.float (f l r), .null, .float r])
  | _ => fault "FLOAT_INPLACE_OP on non-floats"
/-- `:849-855`, tier 2. -/
def _BINARY_OP_ADD_FLOAT_INPLACE : M Unit := stk 2 3 (floatInplaceBody fadd false)
/-- `:857-863`, tier 2. -/
def _BINARY_OP_SUBTRACT_FLOAT_INPLACE : M Unit := stk 2 3 (floatInplaceBody fsub false)
/-- `:865-871`, tier 2. -/
def _BINARY_OP_MULTIPLY_FLOAT_INPLACE : M Unit := stk 2 3 (floatInplaceBody fmul false)
/-- `:874-880`, tier 2. -/
def _BINARY_OP_ADD_FLOAT_INPLACE_RIGHT : M Unit := stk 2 3 (floatInplaceBody fadd true)
/-- `:882-888`, tier 2. -/
def _BINARY_OP_MULTIPLY_FLOAT_INPLACE_RIGHT : M Unit := stk 2 3 (floatInplaceBody fmul true)
/-- `:890-896`, tier 2. -/
def _BINARY_OP_SUBTRACT_FLOAT_INPLACE_RIGHT : M Unit := stk 2 3 (floatInplaceBody fsub true)

/-- `left / right` on two `double`s. -/
def fdiv (a b : UInt64) : UInt64 := ofF (Binary64.F64.div (toF a) (toF b))
/-- The division of the tier-2 float uops: `divisor == 0.0` (true for both signed zeros, false for
a NaN) sets `ZeroDivisionError("float division by zero")` (`Python/bytecodes.c:907-911`, and the
same literal in `FLOAT_INPLACE_DIVOP`, `Python/ceval_macros.h:628-633`); otherwise the quotient.
`float_div` (`Objects/floatobject.c:572-584`), which the generic `BINARY_OP` runs, says
`"division by zero"`. -/
def truedivCore (a b : UInt64) : Except String UInt64 :=
  if Binary64.F64.eq (toF b) Binary64.d0 then .error "float division by zero" else .ok (fdiv a b)
/-- `:900-921`, tier 2: on a zero divisor the exception and `ERROR_NO_POP()` (`:910`), both operands
kept (`stkK`); otherwise `PyFloat_FromDouble` of the quotient (its allocation failure is not
modelled) with `l = left`, `r = right`. -/
def _BINARY_OP_TRUEDIV_FLOAT : M Unit := stkK 2 3 fun
  | [.float l, .float r] =>
    match truedivCore l r with
    | .error m => raiseS "ZeroDivisionError" m
    | .ok d => pure [.float d, .float l, .float r]
  | _ => fault "_BINARY_OP_TRUEDIV_FLOAT on non-floats"
/-- `FLOAT_INPLACE_DIVOP(left, right, TARGET)`, `Python/ceval_macros.h:617-637`, and the uop's
`if (_divop_err) ERROR_NO_POP()`: on a zero divisor the macro breaks out before writing the target
and the operands stay; otherwise the quotient is written into the target and the outputs are as in
`floatInplaceBody`. -/
def floatInplaceDivBody (right : Bool) : List Val → BM (List Val)
  | [.float l, .float r] =>
    match truedivCore l r with
    | .error m => raiseS "ZeroDivisionError" m
    | .ok d => pure (if right then [.float d, .float l, .null] else [.float d, .null, .float r])
  | _ => fault "FLOAT_INPLACE_DIVOP on non-floats"
/-- `:923-932`, tier 2. -/
def _BINARY_OP_TRUEDIV_FLOAT_INPLACE : M Unit := stkK 2 3 (floatInplaceDivBody false)
/-- `:934-943`, tier 2. -/
def _BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT : M Unit := stkK 2 3 (floatInplaceDivBody true)
/-- `:945`. -/
def _BINARY_OP_ADD_UNICODE : M Unit := stk 2 1 fun
  | [.str l, .str r] => pure [.str (l ++ r)]
  | _ => fault "not strs"
/-- `:962`. -/
def BINARY_OP_ADD_UNICODE : M Unit := do _GUARD_TOS_UNICODE; _GUARD_NOS_UNICODE; _BINARY_OP_ADD_UNICODE
/-- `:968`: `left = left + right`. On 3.15 this no longer folds the `STORE_FAST` in: it
writes `NULL` to the target local and leaves the result for the `STORE_FAST` that follows. -/
def _BINARY_OP_INPLACE_ADD_UNICODE (e : Env) : M Unit := do
  let nextIdx ← BM.lift getNext
  let nextOparg ← BM.lift do
    let co ← getCode e.P
    pure ((co.instrs[nextIdx]?.map (·.arg)).getD 0)
  let ins ← peekN 2
  match ins with
  | [.str l, .str r] =>
    let cur ← BM.lift (getLocal nextOparg)
    BM.lift (deoptIf (cur != .str l))
    stk 2 1 fun _ => do
      setLocal nextOparg .null
      pure [.str (l ++ r)]
  | _ => fault "not strs"
/-- `:1069`. -/
def BINARY_OP_INPLACE_ADD_UNICODE (e : Env) : M Unit := do
  _GUARD_TOS_UNICODE; _GUARD_NOS_UNICODE; _BINARY_OP_INPLACE_ADD_UNICODE e

/-- A `_PyBinaryOpSpecializationDescr` from `Python/specialize.c:2282-2311`:
`cache[0]` names the action. Guard and action on two values. -/
structure ExtendDescr where
  guard : Val → Val → Bool
  action : Val → Val → Val

/-- `_GUARD_BINARY_OP_EXTEND`/`_BINARY_OP_EXTEND` are parameterized by `d`. The
descriptors themselves are in `Specialize.lean`. -/
def _GUARD_BINARY_OP_EXTEND (d : ExtendDescr) : M Unit := guardTop 2 fun
  | [l, r] => pure !(d.guard l r)
  | _ => fault "arity"
/-- `:1039`. -/
def _BINARY_OP_EXTEND (d : ExtendDescr) : M Unit := stk 2 1 fun
  | [l, r] => pure [d.action l r]
  | _ => fault "arity"
/-- `:1066`. -/
def BINARY_OP_EXTEND (d : ExtendDescr) : M Unit := do _GUARD_BINARY_OP_EXTEND d; _BINARY_OP_EXTEND d

/-- `_PyBuildSlice_ConsumeRefs(start, stop)`. -/
def buildSlice2 (start stop : Val) : RM Val := alloc (.slice start stop .none)

/-- `_PyEval_SliceIndexNotNone(v, &i)`, `Python/ceval.c:2957-2979`: an exact compact int is its
value (`:2962-2965`); a value whose type has `nb_index` is `PyNumber_AsSsize_t(v, NULL)`, clamped,
whose `__index__` may run any code or raise (`:2966-2970`); anything else is `TypeError` (`:2971-2976`). -/
def sliceIndexNotNone (e : Env) (v : Val) : RM Int := do
  if let .int i := v then
    if isCompact i then return i
  if ← e.om.hasIndex v then e.om.asSsize e.ctx v
  else typeError "slice indices must be integers or have an __index__ method"

/-- `_PyEval_SliceIndex(v, &i)`, `Python/ceval.c:2948-2955`: `None` leaves `*pi`, here `dflt`. -/
def evalSliceIndex (e : Env) (v : Val) (dflt : Int) : RM Int :=
  if v == .none then pure dflt else sliceIndexNotNone e v

/-- `PySlice_AdjustIndices(length, &start, &stop, 1)`, `Objects/sliceobject.c:264-304`, with step 1:
the adjusted `(start, stop)`. -/
def adjust1 (length start stop : Int) : Int × Int :=
  let start := if start < 0 then (if start + length < 0 then 0 else start + length)
    else if start ≥ length then length else start
  let stop := if stop < 0 then (if stop + length < 0 then 0 else stop + length)
    else if stop ≥ length then length else stop
  (start, stop)

/-- The items `[lo, hi)` of an array (`list_slice_lock_held`'s copy loop, `PyTuple_FromArray`):
nothing when `hi ≤ lo`. -/
def sliceItems (items : Array Val) (lo hi : Int) : List Val :=
  (List.range (hi - lo).toNat).map fun i => items.getD (lo.toNat + i) .null

/-- `_PyList_BinarySlice`, `Objects/listobject.c:740-762`: both indices are converted first (their
`__index__` may change the list), then the list's size is read and the indices adjusted, then
`list_slice_lock_held` (`:716-738`) copies `[istart, istop)` into a new list. -/
def listBinarySlice (e : Env) (c s t : Val) : RM Val := do
  let istart ← evalSliceIndex e s 0
  let istop ← evalSliceIndex e t PyLean.ssizeMax
  match c with
  | .ref a =>
    match ← getObj a with
    | .list items =>
      let (lo, hi) := adjust1 items.size istart istop
      mkList (sliceItems items lo hi)
    | _ => fault "not a list"
  | _ => fault "not a list"

/-- `_PyEval_UnpackIndices(start, stop, len, &istart, &istop)`, `Python/ceval.c:2981-2999`; the
`len < 0` refusal (`:2986-2988`) cannot happen for a sequence. -/
def unpackIndices (e : Env) (s t : Val) (len : Int) : RM (Int × Int) := do
  let istart ← evalSliceIndex e s 0
  let istop ← evalSliceIndex e t PyLean.ssizeMax
  pure (adjust1 len istart istop)

/-- `_PyTuple_BinarySlice`, `Objects/tupleobject.c:534-551`: the whole tuple is the tuple itself;
otherwise a new tuple of `[istart, max istart istop)`. -/
def tupleBinarySlice (e : Env) (c : Val) (items : Array Val) (s t : Val) : RM Val := do
  let (lo, hi) ← unpackIndices e s t items.size
  if lo == 0 && hi == items.size then return c
  let hi := if hi < lo then lo else hi
  mkTuple (sliceItems items lo hi)

/-- `_PyUnicode_BinarySlice`, `Objects/unicodeobject.c:12375-12385`, then `PyUnicode_Substring`
(`:12387-12419`): the whole string is itself; after the step-1 adjustment neither index is negative,
so the `IndexError` of `:12400-12403` cannot happen; `start ≥ length` or `end < start` is `''`. -/
def unicodeBinarySlice (e : Env) (str : String) (s t : Val) : RM Val := do
  let cs := str.toList
  let (lo, hi) ← unpackIndices e s t cs.length
  let hi := min hi cs.length
  if lo == 0 && hi == cs.length then return .str str
  if lo < 0 || hi < 0 then raiseS "IndexError" "string index out of range"
  if lo ≥ cs.length || hi < lo then return .str ""
  pure (.str (String.ofList ((cs.drop lo.toNat).take (hi - lo).toNat)))

/-- `:1072`: placeholder upstream as well. -/
def _SPECIALIZE_BINARY_SLICE : M Unit := pure ()
/-- `:1079-1106`: an exact list, tuple or str takes its own fast path; anything else gets
`PyObject_GetItem(container, slice(start, stop, None))`. All three inputs are popped on success
and on failure. -/
def _BINARY_SLICE (e : Env) : M Unit := stk 3 1 fun
  | [c, s, t] => do
    if ← (isExactList c : RM Bool) then
      return [← (listBinarySlice e c s t : RM Val)]
    match ← (exactTupleItems? c : RM _) with
    | some items => return [← (tupleBinarySlice e c items s t : RM Val)]
    | none =>
      match c with
      | .str str => return [← (unicodeBinarySlice e str s t : RM Val)]
      | _ =>
        let sl ← (buildSlice2 s t : RM Val)
        pure [← e.om.getItem e.ctx c sl]
  | _ => fault "arity"
/-- `:1108`. -/
def BINARY_SLICE (e : Env) : M Unit := do _SPECIALIZE_BINARY_SLICE; _BINARY_SLICE e
/-- `:1110`. -/
def _SPECIALIZE_STORE_SLICE : M Unit := pure ()
/-- `:1117`. -/
def _STORE_SLICE (e : Env) : M Unit := stk 4 0 fun
  | [v, c, s, t] => do
    let sl ← (buildSlice2 s t : RM Val)
    e.om.setItem e.ctx c sl v
    pure []
  | _ => fault "arity"
/-- `:1132`. -/
def STORE_SLICE (e : Env) : M Unit := do _SPECIALIZE_STORE_SLICE; _STORE_SLICE e

/-- `:1137`. Since 3.15 this takes a negative index too, after `_GUARD_TOS_INT` has made
it compact: `index += PyList_GET_SIZE(list)`, then the bounds check. -/
def _BINARY_OP_SUBSCR_LIST_INT : M Unit := stk 2 1 fun
  | [.ref a, .int sub] => do
    match ← (getObj a : RM Obj) with
    | .list items =>
      let index : Int := if sub < 0 then sub + items.size else sub
      if index < 0 then throw .deopt
      match items[index.toNat]? with
      | some v => pure [v]
      | none => throw .deopt
    | _ => fault "not a list"
  | _ => fault "not list[int]"
/-- `:1134`. -/
def BINARY_OP_SUBSCR_LIST_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_LIST; _BINARY_OP_SUBSCR_LIST_INT
/-- `PySlice_Unpack` (`Objects/sliceobject.c:219-262`) of a slice object: the step first (`None` is
1, `:228-229`; otherwise `_PyEval_SliceIndex`, `:232`, whose `__index__` may run code or raise; zero is
`ValueError('slice step cannot be zero')`, `:233-237`; below `-PY_SSIZE_T_MAX` it becomes
`-PY_SSIZE_T_MAX`, `:243-244`), then the start (`None` is `PY_SSIZE_T_MAX` for a negative step and 0
otherwise, `:247-252`), then the stop (`None` is `PY_SSIZE_T_MIN` or `PY_SSIZE_T_MAX`, `:254-259`). -/
def sliceUnpack (e : Env) (sl : Val) : RM (Int × Int × Int) := do
  match sl with
  | .ref a =>
    match ← getObj a with
    | .slice rstart rstop rstep =>
      let step ← if rstep == .none then pure 1 else do
        let st ← evalSliceIndex e rstep 1
        if st == 0 then valueError "slice step cannot be zero"
        pure (if st < -PyLean.ssizeMax then -PyLean.ssizeMax else st)
      let start ← if rstart == .none then pure (if step < 0 then PyLean.ssizeMax else 0)
        else evalSliceIndex e rstart 0
      let stop ← if rstop == .none then pure (if step < 0 then PyLean.ssizeMin else PyLean.ssizeMax)
        else evalSliceIndex e rstop 0
      pure (start, stop, step)
    | _ => fault "PySlice_Unpack of a non-slice"
  | _ => fault "PySlice_Unpack of a non-slice"

/-- `list_slice_step_lock_held` (`Objects/listobject.c:3654-3672`): `len` items from `start`, the
cursor a `size_t` advanced by `(size_t)step` (`RangeSlice.toU`). -/
def sliceStepItems (items : Array Val) (start step len : Int) : List Val :=
  (List.range len.toNat).map fun (i : Nat) =>
    items.getD (PyLean.RangeSlice.toU (PyLean.RangeSlice.toU start + (i : Int) * PyLean.RangeSlice.toU step)).toNat .null

/-- `list_slice_wrap` (`Objects/listobject.c:3674-3692`): `Py_SIZE(aa)` is read now, after the
conversions of `PySlice_Unpack`, and `PySlice_AdjustIndices` (`RangeSlice.adjustIndices`,
`Objects/sliceobject.c:264-304`) adjusts; no item is a new empty list (`:3680-3682`), step 1 is
`list_slice_lock_held(aa, start, stop)` (`:3683-3685`, `:716-738`: the items `[start, stop)`), any
other step `list_slice_step_lock_held` (`:3686-3688`). -/
def listSliceWrap (l : Val) (start stop step : Int) : RM Val := do
  match l with
  | .ref a =>
    match ← getObj a with
    | .list items =>
      let (start, stop, len) := PyLean.RangeSlice.adjustIndices items.size start stop step
      if len ≤ 0 then mkList []
      else if step == 1 then mkList (sliceItems items start stop)
      else mkList (sliceStepItems items start step len)
    | _ => fault "list_slice_wrap of a non-list"
  | _ => fault "list_slice_wrap of a non-list"

/-- `_PyList_SliceSubscript` (`Objects/listobject.c:3705-3709`), which is `list_slice_subscript`
(`:3694-3703`): `PySlice_Unpack`, whose failure is the result (`:3699-3701`), then `list_slice_wrap`. -/
def listSliceSubscript (e : Env) (l sl : Val) : RM Val := do
  let (start, stop, step) ← sliceUnpack e sl
  listSliceWrap l start stop step

/-- `:1167-1183`: `(list_st, sub_st -- res, ls, ss)`. `_PyList_SliceSubscript(list, sub)` (`:1174`);
when it fails, `ERROR_NO_POP()` (`:1176-1178`) leaves with both operands on the stack (`stkK`);
otherwise the new list is pushed with the two operands above it, which the macro's two `POP_TOP`s
drop. -/
def _BINARY_OP_SUBSCR_LIST_SLICE (e : Env) : M Unit := stkK 2 3 fun
  | [l, s] => do pure [← (listSliceSubscript e l s : RM Val), l, s]
  | _ => fault "arity"
/-- `:1164-1165`: `_GUARD_TOS_SLICE + _GUARD_NOS_LIST + unused/5 + _BINARY_OP_SUBSCR_LIST_SLICE +
POP_TOP + POP_TOP`. -/
def BINARY_OP_SUBSCR_LIST_SLICE (e : Env) : M Unit := do
  _GUARD_TOS_SLICE; _GUARD_NOS_LIST; _BINARY_OP_SUBSCR_LIST_SLICE e; POP_TOP; POP_TOP
/-- `:564`: `PyUnicode_CheckExact` and `PyUnicode_IS_COMPACT_ASCII`. -/
def _GUARD_NOS_COMPACT_ASCII : M Unit := guardTop 2 fun
  | [.str s, _] => pure (s.toList.any fun c => asciiLimit ≤ c.toNat)
  | [_, _] => pure true
  | _ => fault "arity"
/-- `:1188`: the guard has already made every character ASCII. -/
def _BINARY_OP_SUBSCR_STR_INT : M Unit := stk 2 1 fun
  | [.str s, .int sub] => do
    if !isNonNegCompact sub then throw .deopt
    match s.toList[sub.toNat]? with
    | none => throw .deopt
    | some c => pure [.str (String.singleton c)]
  | _ => fault "not str[int]"
/-- `:1185`. -/
def BINARY_OP_SUBSCR_STR_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_COMPACT_ASCII; _BINARY_OP_SUBSCR_STR_INT
/-- `:1210`: any str, with the ASCII test on the character read. -/
def _BINARY_OP_SUBSCR_USTR_INT : M Unit := stk 2 1 fun
  | [.str s, .int sub] => do
    if !isNonNegCompact sub then throw .deopt
    match s.toList[sub.toNat]? with
    | none => throw .deopt
    | some c =>
      if asciiLimit ≤ c.toNat then throw .deopt
      pure [.str (String.singleton c)]
  | _ => fault "not str[int]"
/-- `:1207`. -/
def BINARY_OP_SUBSCR_USTR_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_UNICODE; _BINARY_OP_SUBSCR_USTR_INT
/-- `:1230`. -/
def _GUARD_NOS_TUPLE : M Unit := guardTop 2 fun
  | [nos, _] => notTuple nos
  | _ => fault "arity"
/-- `:1235`. -/
def _GUARD_TOS_TUPLE : M Unit := guardTop 1 fun
  | [tos] => notTuple tos
  | _ => fault "arity"
/-- `:1250`: `EXIT_IF(!_PyLong_IsNonNegativeCompact(sub))`, then `EXIT_IF(index >=
PyTuple_GET_SIZE(tuple))`. -/
def _GUARD_BINARY_OP_SUBSCR_TUPLE_INT_BOUNDS : M Unit := guardTop 2 fun
  | [.ref a, .int sub] => do
    if !isNonNegCompact sub then return true
    match ← (getObj a : RM Obj) with
    | .tuple items => pure (items.size ≤ sub.toNat)
    | _ => fault "not a tuple"
  | _ => fault "not tuple[int]"
/-- `:1263`: the bounds were checked by the guard above, so the read has no exit; an index
outside them is the `assert(res_o != NULL)`. -/
def _BINARY_OP_SUBSCR_TUPLE_INT : M Unit := stk 2 1 fun
  | [.ref a, .int sub] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      match items[sub.toNat]? with
      | some v => pure [v]
      | none => fault "tuple index past the guard"
    | _ => fault "not a tuple"
  | _ => fault "not tuple[int]"
/-- `:1240`. -/
def BINARY_OP_SUBSCR_TUPLE_INT : M Unit := do
  _GUARD_TOS_INT; _GUARD_NOS_TUPLE; _GUARD_BINARY_OP_SUBSCR_TUPLE_INT_BOUNDS; _BINARY_OP_SUBSCR_TUPLE_INT
/-! ### Lines 1280-1339: the dict guards and subscripts

3.15 selects the dict forms by slot (`Python/specialize.c:1614-1618`, `:2458-2462`): any type whose
`mp_subscript` is `_PyDict_Subscript` (dict, frozendict, and a subclass of either that does not
override `__getitem__`) or whose `mp_ass_subscript` is `_PyDict_StoreSubscript` (dict, and a dict
subclass that overrides neither `__setitem__` nor `__delitem__`). A subclass instance is an `inst`
whose `base` is its dict storage. -/

/-- The builtin types the model has whose own `tp_dict` holds `name` among the subscript dunders
(`list_methods`, `dict_methods`, the slot wrappers of `tp_as_mapping`, `Objects/*.c`). -/
def builtinSubscriptDunder (tp name : String) : Bool :=
  match name with
  | "__getitem__" => ["dict", "frozendict", "list", "tuple", "str", "bytes", "range"].contains tp
  | "__setitem__" | "__delitem__" => ["dict", "list"].contains tp
  | _ => false

/-- `find_name_in_mro(type, name)` as `update_one_slot` (`Objects/typeobject.c`) uses it to fill a
slot: the first class in the MRO whose dict holds `name`, a builtin one answering with its own
descriptor (`.methDescr`), a class defined in Python with what its dict stores. Reads only. -/
def mroDefinition (tp : Val) (name : String) : RM (Option Val) := do
  let rec go : List Val → RM (Option Val)
    | [] => pure none
    | .cls n :: rest => if builtinSubscriptDunder n name then pure (some (.methDescr n name)) else go rest
    | .ref a :: rest => do
      match ← getObj a with
      | .cls c =>
        match ← dictGetStr (.ref c.dict) name with
        | some v => pure (some v)
        | none => go rest
      | _ => go rest
    | _ :: rest => go rest
  go (← mroOf tp)

/-- The slot a dunder fills is the builtin's own function exactly when the definition the MRO
finds is that builtin's descriptor for the same name (`update_one_slot`: a slot wrapper or a
`METH_COEXIST` method of the base whose function is the slot's); anything a Python class stores
makes it the generic `slot_*` function. -/
def slotFromDict (tp name : String) (d : Option Val) : Bool :=
  match d with
  | some (.methDescr t n) => t == tp && n == name
  | _ => false

/-- The dict storage of a subclass instance, and whether it is a frozendict: `some (base, frozen)`. -/
def anyDictBase (i : InstObj) : RM (Option (Val × Bool)) := do
  match i.base with
  | .ref b =>
    match ← getObj b with
    | .dict _ => pure (some (i.base, false))
    | .frozenDict _ => pure (some (i.base, true))
    | _ => pure none
  | _ => pure none

/-- `Py_TYPE(o)->tp_as_mapping && Py_TYPE(o)->tp_as_mapping->mp_subscript == _PyDict_Subscript`:
an exact dict or frozendict (`dict_as_mapping`, `Objects/dictobject.c:3805-3809`;
`frozendict_as_mapping`, `:8318-8321`), or an instance of a subclass of either whose `__getitem__`
still resolves to the base's. -/
def mpSubscriptIsDict (v : Val) : RM Bool := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .dict _ | .frozenDict _ => pure true
    | .inst i =>
      match ← anyDictBase i with
      | some (_, frozen) =>
        let d ← mroDefinition i.cls "__getitem__"
        pure (slotFromDict (if frozen then "frozendict" else "dict") "__getitem__" d)
      | none => pure false
    | _ => pure false
  | _ => pure false

/-- `Py_TYPE(o)->tp_as_mapping && Py_TYPE(o)->tp_as_mapping->mp_ass_subscript ==
_PyDict_StoreSubscript`: an exact dict, or an instance of a dict subclass whose `__setitem__` and
`__delitem__` (the two dunders of the one `mp_ass_subscript` slot) both still resolve to dict's. A
frozendict has no `mp_ass_subscript` (`:8318-8321`), nor has a subclass of it unless it defines one
of the two, which makes it `slot_mp_ass_subscript`. -/
def mpAssSubscriptIsDict (v : Val) : RM Bool := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .dict _ => pure true
    | .inst i =>
      match ← anyDictBase i with
      | some (_, false) =>
        let ds ← mroDefinition i.cls "__setitem__"
        let dd ← mroDefinition i.cls "__delitem__"
        pure (slotFromDict "dict" "__setitem__" ds && slotFromDict "dict" "__delitem__" dd)
      | _ => pure false
    | _ => pure false
  | _ => pure false

/-- `PyAnyDict_CheckExact` (`Include/cpython/dictobject.h:39-41`): an exact dict or frozendict. -/
def isExactAnyDict (v : Val) : RM Bool := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .dict _ | .frozenDict _ => pure true
    | _ => pure false
  | _ => pure false

/-- `:1280-1284`: `DEOPT_IF(!Py_TYPE(o)->tp_as_mapping)`, then `DEOPT_IF(mp_subscript !=
_PyDict_Subscript)`, on the second value. -/
def _GUARD_NOS_DICT_SUBSCRIPT : M Unit := guardTop 2 fun
  | [nos, _] => do return !(← (mpSubscriptIsDict nos : RM Bool))
  | _ => fault "arity"
/-- `:1286-1290`: the same for `mp_ass_subscript != _PyDict_StoreSubscript`. The signature names
three values, and `nos` is the second from the top. -/
def _GUARD_NOS_DICT_STORE_SUBSCRIPT : M Unit := guardTop 2 fun
  | [nos, _] => do return !(← (mpAssSubscriptIsDict nos : RM Bool))
  | _ => fault "arity"
/-- `:1292-1295`: `EXIT_IF(!PyAnyDict_CheckExact(o))`. -/
def _GUARD_TOS_ANY_DICT : M Unit := guardTop 1 fun
  | [tos] => do return !(← (isExactAnyDict tos : RM Bool))
  | _ => fault "arity"
/-- `:1297-1300`: `EXIT_IF(!PyDict_CheckExact(o))`. -/
def _GUARD_TOS_DICT : M Unit := guardTop 1 fun
  | [tos] => notDict tos
  | _ => fault "arity"
/-- `:1302-1305`: `EXIT_IF(!PyFrozenDict_CheckExact(o))`. -/
def _GUARD_TOS_FROZENDICT : M Unit := guardTop 1 fun
  | [tos] => do return !(← (isExactFrozenDict tos : RM Bool))
  | _ => fault "arity"

/-- The dict object `_PyDict_*` reads for `self`: `self` for a dict or frozendict, the storage of a
subclass instance; and whether it is a frozendict (`PyFrozenDict_Check(self)`, a subclass included).
Only what the guards admit reaches it, so anything else is the `assert` that the guard implies. -/
def anyDictStorage (v : Val) : RM (Val × Bool) := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .dict _ => pure (v, false)
    | .frozenDict _ => pure (v, true)
    | .inst i =>
      match ← anyDictBase i with
      | some r => pure r
      | none => fault "not a dict"
    | _ => fault "not a dict"
  | _ => fault "not a dict"

/-- The table of the frozendict at `st`. -/
def getFrozen (st : Val) : RM DictObj := do
  match st with
  | .ref a =>
    match ← getObj a with
    | .frozenDict d => pure d
    | _ => fault "expected a frozendict"
  | _ => fault "expected a frozendict"

/-- The table of the dict (`frozen = false`) or frozendict storage `st`. -/
def anyReader (st : Val) (frozen : Bool) : RM DictObj := if frozen then getFrozen st else getDict st

/-- `_Py_dict_lookup(mp, key, hash, &value)` (`Objects/dictobject.c:1328-1391`, reached through
`_Py_dict_lookup_threadsafe`, `:1725-1731` on the GIL build), the value or `none` (`DKIX_EMPTY`):
the live lookup `dictFindLive` over the index table of the dict or frozendict at `st` with
`PyObject_RichCompareBool(startkey, key, Py_EQ)` (`eqBool`, stored key first; a frozendict goes
through the same code, and as no comparison can change it, its restart check always passes), then
the value of the found entry in the table as the lookup left it (`:1382-1387`). -/
def anyDictLookup (om : ObjModel) (ctx : Ctx) (st : Val) (frozen : Bool) (key : Val) (h : Int) : RM (Option Val) := do
  match ← dictFindLive (anyReader st frozen) (fun k => eqBool om ctx k key) key h dictRestartFuel with
  | some i => pure ((← anyReader st frozen).entries[i]?.map (·.value))
  | none => pure none

/-- `_PyDict_SubscriptKnownHash` (`Objects/dictobject.c:3755-3783`): the lookup, whose error is the
result (`:3763-3764`); a found value is the result (`:3782`); a missing key on anything but an exact
dict or frozendict (`!PyAnyDict_CheckExact`, `:3766`) looks up `__missing__` on the type
(`_PyObject_LookupSpecial`, `:3769-3770`, the object model's `lookupSpecial`, which binds a
descriptor and whose error propagates, `:3776-3777`) and returns its call with the key
(`:3771-3774`; a method found unbound gets `self` first, the same call as the bound method C makes);
otherwise `KeyError(key)` (`_PyErr_SetKeyError`, `:3779`, the key as the single argument whatever it
is, a tuple included). -/
def dictSubscriptKnownHash (om : ObjModel) (ctx : Ctx) (self key : Val) (h : Int) : RM Val := do
  let (st, frozen) ← anyDictStorage self
  match ← anyDictLookup om ctx st frozen key h with
  | some v => pure v
  | none =>
    if !(← isExactAnyDict self) then
      match ← om.lookupSpecial ctx self "__missing__" with
      | some (m, s) => return ← om.call ctx m (if s == .null then [key] else [s, key]) []
      | none => pure ()
    raiseVal (← newExc (.cls "KeyError") [key])

/-- `_PyDict_Subscript` (`Objects/dictobject.c:3785-3794`): `_PyObject_HashFast(key)`; a failure goes
through `dict_unhashable_type(self, key)` (`:3789-3791`), whose message names a frozendict for a
frozendict or an instance of a subclass of one (`PyFrozenDict_Check`, `:2452-2457`); then
`_PyDict_SubscriptKnownHash`. -/
def dictSubscript (om : ObjModel) (ctx : Ctx) (self key : Val) : RM Val := do
  let (_, frozen) ← anyDictStorage self
  let h ← hashFor om ctx (if frozen then "frozendict key" else "dict key") key
  dictSubscriptKnownHash om ctx self key h

/-- `:1311-1324`, tier 2 (`_BINARY_OP_SUBSCR_DICT` with a constant key whose hash the optimizer
computed, `Python/optimizer_bytecodes.c:631-644`, `optimize_dict_known_hash`,
`Python/optimizer_analysis.c:370-394`): `_PyDict_SubscriptKnownHash(dict, sub, hash)` (`:1316`), no
hash call; `ERROR_NO_POP` on failure (`:1317-1319`), else the value with both operands above it. -/
def _BINARY_OP_SUBSCR_DICT_KNOWN_HASH (e : Env) (hash : Int) : M Unit := stkK 2 3 fun
  | [d, sub] => do pure [← (dictSubscriptKnownHash e.om e.ctx d sub hash : RM Val), d, sub]
  | _ => fault "arity"
/-- `:1326-1339`: `_PyDict_Subscript(dict, sub)` (`:1331`); `ERROR_NO_POP` when it fails
(`:1332-1334`), so the operands stay (`stkK`); else the value with both operands above it. -/
def _BINARY_OP_SUBSCR_DICT (e : Env) : M Unit := stkK 2 3 fun
  | [d, sub] => do pure [← (dictSubscript e.om e.ctx d sub : RM Val), d, sub]
  | _ => fault "arity"
/-- `:1307-1309`: `_RECORD_NOS_TYPE + _GUARD_NOS_DICT_SUBSCRIPT + unused/5 + _BINARY_OP_SUBSCR_DICT +
POP_TOP + POP_TOP`; `_RECORD_NOS_TYPE` only records for tier 2. -/
def BINARY_OP_SUBSCR_DICT (e : Env) : M Unit := do
  _GUARD_NOS_DICT_SUBSCRIPT; _BINARY_OP_SUBSCR_DICT e; POP_TOP; POP_TOP

/-! ### Frame switching -/

/-- `_Py_EnterRecursivePy`, `Python/ceval_macros.h:426`, with the raising half of
`_Py_CheckRecursiveCallPy`, `Python/ceval.c:1026`. -/
def enterRecursivePy : RM Unit := fun rt =>
  let rem := rt.pyRecursionRemaining
  let rt' := { rt with pyRecursionRemaining := rem - 1 }
  if rem ≤ 0 then
    raiseS "RecursionError" "maximum recursion depth exceeded" rt'
  else .ok () rt'

/-- `_Py_LeaveRecursiveCallPy`, `Python/ceval_macros.h:431`. -/
def leaveRecursivePy : RM Unit := fun rt =>
  .ok () { rt with pyRecursionRemaining := rt.pyRecursionRemaining + 1 }

/-- Make `nf` the current frame; the old one goes on the `previous` chain with
its stack saved. -/
def enterFrame (nf : Frame) : M Unit := fun s =>
  let cur := { s.regs.frame with stack := s.stack }
  .ok () { regs := { s.regs with frame := nf, prev := cur :: s.regs.prev }, stack := nf.stack }

/-- `frame = frame->previous`, `RELOAD_STACK()`. -/
def popToPrevious : M Unit := fun s =>
  match s.regs.prev with
  | f :: rest => .ok () { regs := { s.regs with frame := f, prev := rest }, stack := f.stack }
  | [] => .error (.fault "no previous frame") s

/-- `LOAD_IP(off)`, `Python/ceval_macros.h:440`. -/
def loadIp (off : Nat) : BM Unit := fun r => .ok () { r with next := r.frame.instrPtr + off }

/-- `label(start_frame)`, `:6579`. -/
def startFrame : M Unit := do
  let checked : RM Unit := tryExc enterRecursivePy fun v => throw (.exitUnwind v)
  BM.lift checked
  let ip := (← BM.lift getFrame).instrPtr
  BM.lift (setNext ip)

/-- `DISPATCH_INLINED(new_frame)`, `Python/ceval_macros.h:222-230`. -/
def dispatchInlined {α : Type} (nf : Frame) : M α := do
  enterFrame nf
  startFrame
  throw .dispatch

/-- `:4628`. Note the absence of any recursion check: a macro has to carry
`_CHECK_RECURSION_REMAINING` itself. `SEND_GEN`, `FOR_ITER_GEN`, `CALL_EX_PY`,
`CALL_KW_BOUND_METHOD` and `LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN` do not. -/
def _PUSH_FRAME (nf : Frame) : M Unit := do
  enterFrame nf
  BM.lift (do
    let dec : RM Unit := fun rt =>
      .ok () { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 }
    dec
    loadIp 0)

/-- `frame->return_offset = n`. -/
def setReturnOffset (n : Nat) : BM Unit := modifyFrame fun f => { f with returnOffset := n }

/-- `:6136`, `_SAVE_RETURN_OFFSET`. -/
def _SAVE_RETURN_OFFSET (e : Env) : BM Unit := do setReturnOffset ((← getNext) - e.this)

/-- The plain form of an instrumented opcode (`_PyOpcode_Deopt` keeps those as
they are, but they have the same size and stack effect). -/
def uninstr : Op → Op
  | .INSTRUMENTED_END_FOR => .END_FOR
  | .INSTRUMENTED_POP_ITER => .POP_ITER
  | .INSTRUMENTED_END_SEND => .END_SEND
  | .INSTRUMENTED_FOR_ITER => .FOR_ITER
  | .INSTRUMENTED_INSTRUCTION => .NOP
  | .INSTRUMENTED_JUMP_FORWARD => .JUMP_FORWARD
  | .INSTRUMENTED_NOT_TAKEN => .NOT_TAKEN
  | .INSTRUMENTED_POP_JUMP_IF_TRUE => .POP_JUMP_IF_TRUE
  | .INSTRUMENTED_POP_JUMP_IF_FALSE => .POP_JUMP_IF_FALSE
  | .INSTRUMENTED_POP_JUMP_IF_NONE => .POP_JUMP_IF_NONE
  | .INSTRUMENTED_POP_JUMP_IF_NOT_NONE => .POP_JUMP_IF_NOT_NONE
  | .INSTRUMENTED_RESUME => .RESUME
  | .INSTRUMENTED_RETURN_VALUE => .RETURN_VALUE
  | .INSTRUMENTED_YIELD_VALUE => .YIELD_VALUE
  | .INSTRUMENTED_END_ASYNC_FOR => .END_ASYNC_FOR
  | .INSTRUMENTED_LOAD_SUPER_ATTR => .LOAD_SUPER_ATTR
  | .INSTRUMENTED_CALL => .CALL
  | .INSTRUMENTED_CALL_KW => .CALL_KW
  | .INSTRUMENTED_CALL_FUNCTION_EX => .CALL_FUNCTION_EX
  | .INSTRUMENTED_JUMP_BACKWARD => .JUMP_BACKWARD
  | .INSTRUMENTED_LINE => .NOP
  | o => o

/-- `INSTRUCTION_SIZE`: the code units of the current instruction. -/
def instrSize (o : Op) : Nat := 1 + (uninstr o).deopt.caches

/-- `:4592`: no PEP 523 frame evaluator is installed in the model. -/
def _CHECK_PEP_523 : M Unit := pure ()

/-- `_PyThreadState_HasStackSpace`. -/
def hasStackSpace : BM Bool := fun r => .ok r.rt.stackSpace r

/-- `:1341`: `(container, unused -- container, unused, getitem)`. `ht->_spec_cache` belongs to the
container's type, and `PyType_Modified` empties it (`Objects/typeobject.c:1274`). The model keeps
it on the instruction: `cache[1]` is the function, `cache[0]` its version, and `cache[2]` the
version of the type it was filled for. Any other type version stands for a cache that is empty,
which exits, or that holds that other type's `__getitem__`, which the generic form then calls. -/
def _BINARY_OP_SUBSCR_CHECK_FUNC (e : Env) : M Val := do
  let ins ← peekN 2
  match ins with
  | [container, _] => BM.lift do
    let tp ← (typeOf container : RM Val)
    let heap ← match tp with
      | .ref _ => pure true
      | _ => pure false
    deoptIf !heap
    deoptIf ((← typeVersionOf container) != cacheNat e 2)
    let g := (e.cache[1]?).getD .null
    deoptIf (g == .null)
    let fo ← (getFunc g : RM FuncObj)
    deoptIf (fo.version != cacheNat e 0)
    deoptIf !(← hasStackSpace)
    pure g
  | _ => fault "arity"

/-- `:1356`: `(container, sub, getitem -- new_frame)`. -/
def _BINARY_OP_SUBSCR_INIT_CALL (e : Env) (getitem : Val) : M Frame := do
  let ins ← popN 2
  match ins with
  | [container, sub] => BM.lift do
    let func ← (getFunc getitem : RM FuncObj)
    let co ← (getCodeR e.P func.code : RM Code)
    let nf := frameInitialize co func.code func getitem .null
    setReturnOffset (instrSize e.opcode)
    pure { nf with fast := (nf.fast.setIfInBounds 0 container).setIfInBounds 1 sub }
  | _ => fault "arity"

/-- `:1366`. -/
def BINARY_OP_SUBSCR_GETITEM (e : Env) : M Unit := do
  _CHECK_PEP_523
  let g ← _BINARY_OP_SUBSCR_CHECK_FUNC e
  let nf ← _BINARY_OP_SUBSCR_INIT_CALL e g
  _PUSH_FRAME nf

/-- `_PyList_AppendTakeRef`. -/
def listAppend (l v : Val) : RM Unit := do
  match l with
  | .ref a =>
    match ← getObj a with
    | .list items => setObj a (.list (items.push v))
    | _ => fault "not a list"
  | _ => fault "not a list"

/-- `:1374-1378`. A failed append pops only `v` (`pop_1_error`, `generated_cases.c.h:8221`). -/
def LIST_APPEND (e : Env) : M Unit := stkE (e.oparg + 1) e.oparg 1 fun ins => do
  let v := ins.getLastD .null
  let rest := ins.dropLast
  (listAppend (rest.headD .null) v : RM Unit)
  pure rest
/-- `%T` of `PyUnicode_FromFormat` (`_PyType_GetFullyQualifiedName`, `Objects/typeobject.c`): the
qualified name, without the module for `builtins` and `__main__`. The model's classes all live in
`__main__`, so this is the class's `__qualname__`, and the name of a builtin type. -/
def typeFullName (v : Val) : RM String := do
  match ← typeOf v with
  | .ref a =>
    match ← getObj a with
    | .cls c => pure c.qualname
    | _ => fault "not a type"
  | t => typeNameOf t

/-- `PySet_CheckExact`. -/
def isExactSet : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .set false _ => pure true
    | _ => pure false
  | _ => pure false

/-- `:1380-1392`. Since 3.15 (gh-154902: user code can rebind `__conditional_annotations__`) the
target is checked first: anything but an exact set raises `TypeError("'%T' object is not a set")`
with both operands popped (`PyStackRef_CLOSE(v); ERROR_IF(true)`). `%T` is the qualified type name,
which for the model's builtin types and `__main__` classes is the `__qualname__`. Either failure
pops `v` alone: the not-a-set path does `stack_pointer += -1` then `goto error`
(`generated_cases.c.h:11384-11389`) and a failed `_PySet_AddTakeRef` is `pop_1_error` (`:11396`), so
the set and the items below it stay for the comprehension's cleanup handler
(`Python/codegen.c:4946-4950`). -/
def SET_ADD (e : Env) : M Unit := stkE (e.oparg + 1) e.oparg 1 fun ins => do
  let v := ins.getLastD .null
  let rest := ins.dropLast
  let set := rest.headD .null
  if !(← (isExactSet set : RM Bool)) then
    (typeError s!"'{← typeFullName set}' object is not a set" : RM Unit)
  (setAdd e.om e.ctx set v : RM Unit)
  pure rest
/-- `:1399`. -/
def _SPECIALIZE_STORE_SUBSCR : M Unit := pure ()
/-- `:1411`. -/
def _STORE_SUBSCR (e : Env) : M Unit := stk 3 0 fun
  | [v, c, sub] => do e.om.setItem e.ctx c sub v; pure []
  | _ => fault "arity"
/-- `:1418`. -/
def STORE_SUBSCR (e : Env) : M Unit := do _SPECIALIZE_STORE_SUBSCR; _STORE_SUBSCR e
/-- `:1423`. -/
def _STORE_SUBSCR_LIST_INT : M Unit := stk 3 0 fun
  | [v, .ref a, .int sub] => do
    match ← (getObj a : RM Obj) with
    | .list items =>
      -- 3.15 counts a negative index from the end, as `list_ass_subscript` does.
      let index := if sub < 0 then sub + items.size else sub
      if index < 0 || items.size ≤ index then throw .deopt
      (setObj a (.list (items.setIfInBounds index.toNat v)) : RM Unit)
      pure []
    | _ => fault "not a list"
  | _ => fault "not list[int]"
/-- `:1420`. -/
def STORE_SUBSCR_LIST_INT : M Unit := do _GUARD_TOS_INT; _GUARD_NOS_LIST; _STORE_SUBSCR_LIST_INT
/-- `setitem_take2_lock_held_known_hash` (`Objects/dictobject.c:2733-2746`), the body of
`_PyDict_SetItem_Take2_KnownHash` (`:2772-2780`, the critical section is the GIL build's no-op):
`insert_to_emptydict` (`:2741-2743`) or `insertdict` (`:2745`), i.e. `dictInsertKnownHash`. `st` is
the dict storage. -/
def dictInsertKnown (om : ObjModel) (ctx : Ctx) (st key v : Val) (h : Int) : RM Unit :=
  dictInsertKnownHash om ctx st key v h

/-- `_PyDict_SetItem_Take2_KnownHash` on `self`, a dict or an instance of a dict subclass (the
guard), whose storage is written (in C the storage is the object itself, so finding it is no step). -/
def dictSetItemKnownHash (om : ObjModel) (ctx : Ctx) (self key v : Val) (h : Int) : RM Unit := do
  let (st, _) ← anyDictStorage self
  dictInsertKnown om ctx st key v h

/-- `_PyDict_SetItem_Take2` (`Objects/dictobject.c:2762-2770`), i.e. `setitem_take2_lock_held`
(`:2748-2760`): `_PyObject_HashFast(key)`, a failure going through `dict_unhashable_type(mp, key)`
(`:2752-2753`; a dict, so the message says `dict key`), then the known-hash insertion. -/
def dictSetItemTake2 (om : ObjModel) (ctx : Ctx) (self key v : Val) : RM Unit := do
  let (st, _) ← anyDictStorage self
  let h ← hashFor om ctx "dict key" key
  dictInsertKnown om ctx st key v h

/-- `:1458-1471`: `(value, dict_st, sub -- st)`. `_PyDict_SetItem_Take2(dict, sub, value)`
(`:1462-1464`) consumes `sub` and `value`; on failure `dict_st` is closed and `ERROR_IF(1)`
(`:1465-1468`), so all three are popped (`stk`); on success the dict is pushed back as `st`, which
the macro's `POP_TOP` drops. -/
def _STORE_SUBSCR_DICT (e : Env) : M Unit := stk 3 1 fun
  | [v, d, sub] => do (dictSetItemTake2 e.om e.ctx d sub v : RM Unit); pure [d]
  | _ => fault "arity"
/-- `:1473-1488`, tier 2 (`_STORE_SUBSCR_DICT` with a constant key, `Python/optimizer_bytecodes.c:193-201`):
`_PyDict_SetItem_Take2_KnownHash(dict, sub, value, hash)` (`:1477-1480`), no hash call; the same
exits. -/
def _STORE_SUBSCR_DICT_KNOWN_HASH (e : Env) (hash : Int) : M Unit := stk 3 1 fun
  | [v, d, sub] => do (dictSetItemKnownHash e.om e.ctx d sub v hash : RM Unit); pure [d]
  | _ => fault "arity"
/-- `:1454-1456`: `_RECORD_NOS_TYPE + _GUARD_NOS_DICT_STORE_SUBSCRIPT + unused/1 + _STORE_SUBSCR_DICT
+ POP_TOP`. -/
def STORE_SUBSCR_DICT (e : Env) : M Unit := do
  _GUARD_NOS_DICT_STORE_SUBSCRIPT; _STORE_SUBSCR_DICT e; POP_TOP
/-- `:1490`. -/
def DELETE_SUBSCR (e : Env) : M Unit := stk 2 0 fun
  | [c, sub] => do e.om.delItem e.ctx c sub; pure []
  | _ => fault "arity"
/-- `:1498-1509`: `_CALL_INTRINSIC_1 + POP_TOP`; since 3.15 a failing intrinsic leaves through
`ERROR_NO_POP` with the operand kept. -/
def CALL_INTRINSIC_1 (e : Env) : M Unit := stkK 1 1 fun
  | [v] => do
    let f ← getFrame
    pure [← e.om.intrinsic1 e.ctx f e.oparg v]
  | _ => fault "arity"
/-- `:1511-1529`: `_CALL_INTRINSIC_2 + POP_TOP + POP_TOP`, `func(tstate, value2, value1)` with
`value2` the deeper operand; `ERROR_NO_POP` on failure. -/
def CALL_INTRINSIC_2 (e : Env) : M Unit := stkK 2 1 fun
  | [v2, v1] => do
    let f ← getFrame
    pure [← e.om.intrinsic2 e.ctx f e.oparg v2 v1]
  | _ => fault "arity"
/-- `:1531`. -/
def RAISE_VARARGS (e : Env) : M Unit := stk e.oparg 0 fun args => do
  let cause := if e.oparg == 2 then args.getD 1 .null else .null
  let exc := if e.oparg > 0 then args.getD 0 .null else .null
  (doRaise e.om e.ctx exc cause : RM Unit)
  -- `do_raise` always leaves through an exception
  fault "do_raise returned"
/-- `:1544`. -/
def INTERPRETER_EXIT : M Unit := do
  let ins ← popN 1
  throw (.leave (ins.headD .null))

/-! ### Lines 1202-1426: return, yield, send -/

def getGen (g : Addr) : RM GenObj := do
  match ← getObj g with
  | .gen o => pure o
  | _ => fault "not a generator"

/-- `_PyGen_GetGeneratorFromFrame`. -/
def frameGen : BM Addr := do
  match (← getFrame).owner with
  | .generator g => pure g
  | _ => fault "not a generator frame"

/-- `gen->gi_exc_state.previous_item = tstate->exc_info; tstate->exc_info = ...`:
the generator's item goes on top of the chain. -/
def pushExcState (g : GenObj) : RM Unit := fun rt =>
  .ok () { rt with excInfo := g.excValue :: rt.excInfo }

/-- The inverse: the item comes off the chain and back into the generator. -/
def popExcState : RM Val := fun rt =>
  match rt.excInfo with
  | v :: rest => .ok v { rt with excInfo := rest }
  | [] => .error (.fault "exc_info underflow") rt

/-- `clear_gen_frame`, `Python/ceval.c:2000-2016`. -/
def clearGenFrame (g : Addr) : RM Unit := do
  let o ← getGen g
  let _ ← popExcState
  setObj g (.gen { o with frameState := 5, excValue := .null,
                          frame := { o.frame with fast := #[], stack := [] } })

/-- `_PyEval_FrameClearAndPop`, `Python/ceval.c:2018-2030`, on the dying frame. The call to
`_PyThreadState_UpdateLastProfiledFrame` is for the remote profiler, which the model has
no notion of. -/
def frameClearAndPop (dying : Frame) : RM Unit :=
  match dying.owner with
  | .generator g => clearGenFrame g
  | _ => pure ()

/-- `:1591`: `_MAKE_HEAP_SAFE + _RETURN_VALUE` (`:1573`). `_MAKE_HEAP_SAFE` only changes the
reference count, which the model does not have. -/
def RETURN_VALUE : M Unit := do
  let ins ← popN 1
  let retval := ins.headD .null
  let dying ← BM.lift getFrame
  BM.lift (leaveRecursivePy : RM Unit)
  popToPrevious
  BM.lift (frameClearAndPop dying : RM Unit)
  BM.lift do loadIp (← getFrame).returnOffset
  pushAll [retval]

/-- `:1595`. -/
def _RETURN_VALUE_EVENT : M Unit := pure ()
/-- `:1602`. -/
def INSTRUMENTED_RETURN_VALUE : M Unit := do _RETURN_VALUE_EVENT; RETURN_VALUE

/-- `:1607`. -/
def GET_AITER (e : Env) : M Unit := stk 1 1 fun
  | [o] => do pure [← e.om.getAIter e.ctx o]
  | _ => fault "arity"
/-- `:1643`. -/
def GET_ANEXT (e : Env) : M Unit := stkK 1 2 fun
  | [a] => do pure [a, ← e.om.getANext e.ctx a]
  | _ => fault "arity"
/-- `:1651-1656`: `_PyEval_GetAwaitable`, then `iterable` closed before `ERROR_IF`. -/
def GET_AWAITABLE (e : Env) : M Unit := stk 1 1 fun
  | [o] => do pure [← e.om.getAwaitable e.ctx o e.oparg]
  | _ => fault "arity"
/-- `:1664-1674`: the adaptive counter and `_Py_Specialize_Send`, the quickening relation. -/
def _SPECIALIZE_SEND : M Unit := pure ()

/-- Exact `generator` or `coroutine` object with `gi_frame_state < FRAME_EXECUTING`:
the test of `gen_try_set_executing` (`Python/ceval_macros.h:569-594`) shared by `_SEND`,
`_SEND_GEN_FRAME` and `_FOR_ITER_GEN_FRAME`. -/
def resumableGen (allowCoro : Bool) : Val → RM (Option (Addr × GenObj))
  | .ref a => do
    match ← getObj a with
    | .gen g =>
      if (g.kind == .gen || (allowCoro && g.kind == .coro)) && g.frameState < 4 then
        pure (some (a, g))
      else pure none
    | _ => pure none
  | _ => pure none

/-- `Python/bytecodes.c:1683-1689` of `_SEND` and the same code in `_SEND_GEN_FRAME` (`:1729-1733`)
and `_FOR_ITER_GEN_FRAME` (`:4108-4111`): push `v` onto the generator frame's stack and put the
generator's exception state on top of the chain; `frameState := 4` is the
`gi_frame_state = FRAME_EXECUTING` of `gen_try_set_executing` (`Python/ceval_macros.h:590`), which
`resumableGen` tested. -/
def genEnter (a : Addr) (g : GenObj) (v : Val) : RM Frame := do
  let gf := { g.frame with stack := v :: g.frame.stack }
  setObj a (.gen { g with frameState := 4, frame := gf })
  pushExcState g
  pure gf

/-- `_PyGen_FetchStopIterationValue` after a failed send: `some value`, or
re-raise. `Objects/genobject.c`. -/
def fetchStopIterationValue (exc : Val) : RM Val := do
  if ← givenMatches exc 8 (.cls "StopIteration") then
    return (← excData exc).value
  else throw (.exc exc)

/-- `tp_iternext`, with the `_PyErr_Occurred`/`StopIteration` handling of
`_PyForIter_VirtualIteratorNext`, `Python/ceval.c:3725-3738`: `none` means the iterator ended
normally. On 3.15 there is no `tp_iternext == NULL` test any more. A value in this slot came
from `tp_iter` and `GET_ITER`, so the slot is set: a class that drops `__next__` afterwards
inherits `_PyObject_NextNotImplemented`, which is a `TypeError`, not a NULL call. -/
def iterStep (e : Env) (it : Val) : RM (Option Val) :=
  tryExc (e.om.iterNext e.ctx it) fun exc => do
    if ← givenMatches exc 8 (.cls "StopIteration") then pure none else throw (.exc exc)

/-- `tp->_tp_iteritem != NULL`. The slot is set on `PyList_Type`, `PyTuple_Type`,
`PyUnicode_Type` and `PyBytes_Type` and `inherit_slots` does not copy it, so a subclass has
none: subclasses are `.inst` here, and take the iterator path. -/
def hasIterItem : Val → RM Bool
  | .str _ | .bytes _ => pure true
  | .ref a => do
    match ← getObj a with
    | .list _ | .tuple _ => pure true
    | _ => pure false
  | _ => pure false

/-- `Py_TYPE(iter)->_tp_iteritem(iter, i)`, at `Objects/listobject.c:3937`,
`tupleobject.c:890`, `unicodeobject.c:14052` and `bytesobject.c:3218`: the item and the next
index, or `none` at the end. A list is read afresh each time, so it may grow or shrink during
the loop. The negative index of `unicode_char` failing to allocate is not modelled. -/
def iterItem (iter : Val) (i : Nat) : RM (Option (Val × Nat)) :=
  let next (v? : Option Val) : RM (Option (Val × Nat)) := pure (v?.map fun v => (v, i + 1))
  match iter with
  | .str s => next ((s.toList[i]?).map fun c => .str (String.singleton c))
  | .bytes b => next ((b[i]?).map fun x => .int x.toNat)
  | .ref a => do
    match ← getObj a with
    | .list items | .tuple items => next items[i]?
    | _ => fault "no _tp_iteritem"
  | _ => fault "no _tp_iteritem"

/-- `_PyForIter_VirtualIteratorNext`, `Python/ceval.c:3709-3739`: the next item with the new
`index_or_null`, or `none` when the iteration ended normally. -/
def virtualNext (e : Env) (iter index : Val) : RM (Option (Val × Val)) :=
  match index with
  | .tagged i => do
    match ← iterItem iter i with
    | some (v, i') => pure (some (v, .tagged i'))
    | none => pure none
  | _ => do
    match ← iterStep e iter with
    | some v => pure (some (v, index))
    | none => pure none

/-- `PyIter_Send`, `Objects/abstract.c:2930-2953`, as `_PyIter_Send` returns it: the value and
whether it is `PYGEN_RETURN`. A type with `am_send` (generators, coroutines, async generators and
their `asend` awaitables) answers through it, its exception being `PYGEN_ERROR`. The receiver of a virtual iterator is the sequence itself, so a
non-`None` value looks up `send` on the list. -/
def iterSend (e : Env) (receiver v : Val) : RM (Val × Bool) := do
  if ← e.om.hasAmSend receiver then return ← e.om.amSend e.ctx receiver v
  let isIt ← e.om.isIterator receiver
  let attempt : RM (Option Val) :=
    if v == .none && isIt then e.om.iterNext e.ctx receiver
    else do
      let (m, slf) ← e.om.getMethod e.ctx receiver "send"
      let args := if slf == .null then [v] else [slf, v]
      some <$> e.om.call e.ctx m args []
  tryExc
    (do
      match ← attempt with
      | some x => pure (x, false)
      | none => pure (.none, true))
    fun exc => do pure (← fetchStopIterationValue exc, true)

/-- `:1676`: `(receiver, null_or_index, v -- receiver, null_or_index, retval)`. -/
def _SEND (e : Env) : M Unit := do
  let ins ← peekN 3
  match ins with
  | [receiver, nullOrIndex, v] =>
    match ← BM.lift ((resumableGen true receiver : RM _) : BM _) with
    | some (a, g) =>
      let _ ← popN 1
      let gf ← BM.lift ((genEnter a g v : RM Frame) : BM Frame)
      BM.lift (setReturnOffset (instrSize e.opcode + e.oparg))
      dispatchInlined gf
    | none =>
      if nullOrIndex != .null && v == .none then
        match ← BM.lift ((virtualNext e receiver nullOrIndex : RM _) : BM _) with
        | none =>
          -- `v` stays on the stack, and it is `None`, as the value of the `yield from`
          BM.lift (jumpBy e.oparg)
          throw .dispatch
        | some (item, index') =>
          let _ ← popN 2
          pushAll [index', item]
      else
        stkK 3 3 fun _ => do
          let (val, returned) ← (iterSend e receiver v : RM _)
          if returned then jumpBy e.oparg
          pure [receiver, nullOrIndex, val]
  | _ => fault "arity"

/-- `:1722`. -/
def SEND (e : Env) : M Unit := do _SPECIALIZE_SEND; _SEND e

/-- `:1724`: `(receiver, null, v -- receiver, null, gen_frame)`. -/
def _SEND_GEN_FRAME (e : Env) : M Frame := do
  let ins ← peekN 3
  match ins with
  | [receiver, _, v] =>
    let r ← BM.lift ((resumableGen true receiver : RM _) : BM _)
    match r with
    | some (a, g) =>
      let _ ← popN 1
      BM.lift do
        let gf ← (genEnter a g v : RM Frame)
        setReturnOffset (instrSize e.opcode + e.oparg)
        pure gf
    | none => throw .deopt
  | _ => fault "arity"

/-- `:1740`. -/
def SEND_GEN (e : Env) : M Unit := do
  _CHECK_PEP_523
  let gf ← _SEND_GEN_FRAME e
  _PUSH_FRAME gf

/-- `:1747`. -/
def _GUARD_TOS_IS_NONE : M Unit := guardTop 1 fun
  | [v] => pure (v != .none)
  | _ => fault "arity"
/-- `:1753`. -/
def _GUARD_NOS_NOT_NULL : M Unit := guardTop 2 fun
  | [n, _] => pure (n == .null)
  | _ => fault "arity"
/-- `:1757`. An index that went negative is the allocation failure of `unicode_iteritem`,
which `iterItem` does not model. At the end `next = none` and the jump leaves the stack as
`_SEND` leaves it. -/
def _SEND_VIRTUAL (e : Env) : M Unit := do
  let ins ← peekN 3
  match ins with
  | [iter, .tagged i, _] =>
    match ← BM.lift ((iterItem iter i : RM _) : BM _) with
    | none =>
      BM.lift (jumpBy e.oparg)
      throw .dispatch
    | some (item, i') =>
      let _ ← popN 2
      pushAll [.tagged i', item]
  | _ => fault "SEND_VIRTUAL without a tagged index"
/-- `:1795`. -/
def SEND_VIRTUAL (e : Env) : M Unit := do _GUARD_TOS_IS_NONE; _GUARD_NOS_NOT_NULL; _SEND_VIRTUAL e
/-- `:1801-1804`: exits unless the receiver is exactly an `async_generator_asend`
(`PyAsyncGenASend_CheckExact`). -/
def _GUARD_3OS_ASYNC_GEN_ASEND : M Unit := guardTop 3 fun
  | [it, _, _] => do
    match it with
    | .ref a =>
      match ← (getObj a : RM Obj) with
      | .asend .. => pure false
      | _ => pure true
    | _ => pure true
  | _ => fault "arity"
/-- `:1806-1825`: `(iter, null_in, v -- asend, null_out, retval)`, `_PyAsyncGenASend_Send(iter, v)`
(the `am_send` of the type the guard checked), `ERROR_NO_POP` on `PYGEN_ERROR`; the value replaces
`v`, and `PYGEN_RETURN` jumps by `oparg`. -/
def _SEND_ASYNC_GEN (e : Env) : M Unit := stkK 3 3 fun
  | [it, n, v] => do
    let (r, ret) ← (e.om.amSend e.ctx it v : RM _)
    if ret then jumpBy e.oparg
    pure [it, n, r]
  | _ => fault "arity"
/-- `:1827-1830`. -/
def SEND_ASYNC_GEN (e : Env) : M Unit := do _GUARD_3OS_ASYNC_GEN_ASEND; _SEND_ASYNC_GEN e

/-- `:1889`: `_MAKE_HEAP_SAFE + _YIELD_VALUE` (`:1851`). -/
def YIELD_VALUE (e : Env) : M Unit := do
  let ins ← popN 1
  let retval := ins.headD .null
  let s ← (get : M St)
  let gaddr ← BM.lift frameGen
  let f := s.regs.frame
  let f := { f with instrPtr := f.instrPtr + 1, stack := s.stack }
  let g ← BM.lift ((getGen gaddr : RM _) : BM _)
  let ev ← BM.lift ((popExcState : RM Val) : BM Val)
  BM.lift ((setObj gaddr (.gen { g with frameState := 1 + (e.oparg : Int), excValue := ev,
                                        frame := f }) : RM Unit) : BM Unit)
  BM.lift (leaveRecursivePy : RM Unit)
  popToPrevious
  BM.lift (loadIp 2)
  pushAll [retval]

/-- `:1893-1904`: `_Py_call_instrumentation_arg(PY_MONITORING_EVENT_PY_YIELD)`, the identity without
a registered callback (no tool is active in the model). -/
def _YIELD_VALUE_EVENT : M Unit := pure ()
/-- `:1906`. -/
def INSTRUMENTED_YIELD_VALUE (e : Env) : M Unit := do _YIELD_VALUE_EVENT; YIELD_VALUE e

/-- `tstate->exc_info->exc_value = v`. -/
def setExcInfoTop (v : Val) : RM Unit := fun rt =>
  match rt.excInfo with
  | _ :: rest => .ok () { rt with excInfo := v :: rest }
  | [] => .ok () { rt with excInfo := [v] }

def getExcInfoTop : RM Val := fun rt => .ok (rt.excInfo.headD .null) rt

/-- `:1911`. -/
def POP_EXCEPT : M Unit := stk 1 0 fun
  | [v] => do
    (setExcInfoTop (if v == .none then .null else v) : RM Unit)
    pure []
  | _ => fault "arity"

/-- `:1918`. -/
def RERAISE (e : Env) : M Unit := do
  let ins ← popN 1
  let exc := ins.headD .null
  if e.oparg != 0 then
    let vals ← peekN e.oparg
    match vals.head? with
    | some (.tagged n) => BM.lift (modifyFrame fun f => { f with instrPtr := n })
    | _ => fault "lasti is not a tagged int"
  throw (.unwind exc)

/-- `:1931`. -/
def _END_ASYNC_FOR : M Unit := do
  let ins ← peekN 2
  match ins with
  | [_, exc] =>
    if ← BM.lift ((givenMatches exc 8 (.cls "StopAsyncIteration") : RM Bool) : BM Bool) then
      let _ ← popN 2
      pure ()
    else
      let _ ← popN 2
      throw (.unwind exc)
  | _ => fault "arity"
/-- `:1949`. -/
def _MONITOR_END_ASYNC_FOR : M Unit := pure ()
/-- `:1954`. -/
def INSTRUMENTED_END_ASYNC_FOR : M Unit := do _MONITOR_END_ASYNC_FOR; _END_ASYNC_FOR
/-- `:1958`. -/
def END_ASYNC_FOR : M Unit := _END_ASYNC_FOR

/-- `:1960`: `(sub_iter, null_in, last_sent_val, exc_value_st -- none, null_out, value)`. -/
def CLEANUP_THROW : M Unit := do
  let ins ← peekN 4
  match ins with
  | [_, nullIn, _, exc] =>
    if ← BM.lift ((givenMatches exc 8 (.cls "StopIteration") : RM Bool) : BM Bool) then
      let d ← BM.lift ((excData exc : RM _) : BM _)
      stk 4 3 fun _ => pure [.none, nullIn, d.value]
    else
      let _ ← popN 4
      throw (.unwind exc)
  | _ => fault "arity"

/-- `:1980`, `_common_constants` of `Lib/opcode.py:42-47`, in the order of `CONSTANT_*` in
`Include/internal/pycore_opcode_utils.h:71-82`. -/
def LOAD_COMMON_CONSTANT (e : Env) : M Unit := stk 0 1 fun _ =>
  match e.oparg with
  | 0 => pure [.cls "AssertionError"]
  | 1 => pure [.cls "NotImplementedError"]
  | 2 => pure [.cls "tuple"]
  | 3 => pure [.builtin "all"]
  | 4 => pure [.builtin "any"]
  | 5 => pure [.cls "list"]
  | 6 => pure [.cls "set"]
  | 7 => pure [.none]
  | 8 => pure [.str ""]
  | 9 => pure [.bool true]
  | 10 => pure [.bool false]
  | 11 => pure [.int (-1)]
  | _ => fault "common constant"

/-- `PyMapping_GetOptionalItem` (`Objects/abstract.c:208-225`) with a str key: an exact dict or an
exact frozendict (`PyAnyDict_CheckExact`, `:211-213`) is looked up by `PyDict_GetItemRef`, nothing
called; anything else is `PyObject_GetItem` with `KeyError` meaning absent (`:215-224`). -/
def optItem (e : Env) (o : Val) (n : String) : RM (Option Val) := do
  if ← isExactDict o then dictGetStr o n
  else if ← isExactFrozenDict o then frozenGetStr o n
  else getOptionalItem e.om e.ctx o (.str n)

/-- `:1986`. -/
def LOAD_BUILD_CLASS (e : Env) : M Unit := stk 0 1 fun _ => do
  let f ← getFrame
  match ← (optItem e f.builtins "__build_class__" : RM _) with
  | some b => pure [b]
  | none => (raiseS "NameError" "__build_class__ not found" : RM _)

/-- `:1998-2016`. `%R` of the name is `repr` of an exact str (`reprName`). -/
def STORE_NAME (e : Env) : M Unit := stk 1 0 fun
  | [v] => do
    let name ← getName e e.oparg
    let ns := (← getFrame).locals
    if ns == .null then
      (raiseS "SystemError" s!"no locals found when storing {reprName name}" : RM _)
    if ← (isExactDict ns : RM Bool) then (dictSetStr ns name v : RM Unit)
    else e.om.setItem e.ctx ns (.str name) v
    pure []
  | _ => fault "arity"

/-- `:2018-2035`: any exception from `PyObject_DelItem`, not only `KeyError`, is replaced by the
`NameError` (`_PyEval_FormatExcCheckArg` clears it first, `Python/errors.c` `_PyErr_FormatV`). -/
def DELETE_NAME (e : Env) : M Unit := stk 0 0 fun _ => do
  let name ← getName e e.oparg
  let ns := (← getFrame).locals
  if ns == .null then
    (raiseS "SystemError" s!"no locals when deleting {reprName name}" : RM _)
  let del : RM Unit := tryExc (e.om.delItem e.ctx ns (.str name))
    fun _ => formatExcCheckArg "NameError" (nameErrorMsg name) name
  del
  pure []

/-- `:2043`. -/
def _SPECIALIZE_UNPACK_SEQUENCE : M Unit := pure ()
/-- `:2057-2062`. -/
def _UNPACK_SEQUENCE (e : Env) : M Unit := stk 1 e.oparg fun
  | [seq] => do
    let l ← (unpackIterable e.om e.ctx seq e.oparg none : RM _)
    pure l.reverse
  | _ => fault "arity"
/-- `:2064`. -/
def UNPACK_SEQUENCE (e : Env) : M Unit := do _SPECIALIZE_UNPACK_SEQUENCE; _UNPACK_SEQUENCE e
/-- `:2069-2078`: `EXIT_IF(PyTuple_GET_SIZE(seq_o) != 2)`, then `val0` is item 0 and `val1` item 1,
in the order `(seq -- val1, val0)`. -/
def _UNPACK_SEQUENCE_TWO_TUPLE : M Unit := stk 1 2 fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      if items.size != 2 then throw .deopt
      pure [items.getD 1 .null, items.getD 0 .null]
    | _ => fault "not a tuple"
  | _ => fault "not a tuple"
/-- `:2066-2067`. -/
def UNPACK_SEQUENCE_TWO_TUPLE : M Unit := do _GUARD_TOS_TUPLE; _UNPACK_SEQUENCE_TWO_TUPLE
/-- `:2102-2112`. -/
def _UNPACK_SEQUENCE_TUPLE (e : Env) : M Unit := stk 1 e.oparg fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      if items.size != e.oparg then throw .deopt
      pure items.toList.reverse
    | _ => fault "not a tuple"
  | _ => fault "not a tuple"
/-- `:2099-2100`. -/
def UNPACK_SEQUENCE_TUPLE (e : Env) : M Unit := do _GUARD_TOS_TUPLE; _UNPACK_SEQUENCE_TUPLE e
/-- `:2080-2087`, a tier-2 uop the optimizer puts in place of `_UNPACK_SEQUENCE_TWO_TUPLE` when the
operand is a uniquely referenced tuple it knows to have two items (`Python/optimizer_bytecodes.c:
2133-2139`): no check; item 0 on top, item 1 below (`(seq -- val1, val0)`); the tuple's references
are stolen and the tuple itself freed (`_PyStolenTuple_Free`). Anything but a 2-tuple is undefined
behaviour, which the optimizer never produces. -/
def _UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE : M Unit := stk 1 2 fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      if items.size = 2 then pure [items.getD 1 .null, items.getD 0 .null]
      else fault "not a 2-tuple"
    | _ => fault "not a tuple"
  | _ => fault "not a tuple"
/-- `:2089-2097`, as `_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE` for a tuple of three items, which the
optimizer emits for `_UNPACK_SEQUENCE_TUPLE` (`Python/optimizer_bytecodes.c:2141-2143`):
`(seq -- val2, val1, val0)`, item 0 on top. -/
def _UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE : M Unit := stk 1 3 fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      if items.size = 3 then pure [items.getD 2 .null, items.getD 1 .null, items.getD 0 .null]
      else fault "not a 3-tuple"
    | _ => fault "not a tuple"
  | _ => fault "not a tuple"
/-- `:2114-2126`, as `_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE` for a tuple of `oparg` items
(`Python/optimizer_bytecodes.c:2144-2146`; exactness, size and uniqueness are `assert`ed, `:2116-2118`): the
loop of `:2121-2123` writes item `oparg - 1` first (lowest), item 0 last (on top). -/
def _UNPACK_SEQUENCE_UNIQUE_TUPLE (e : Env) : M Unit := stk 1 e.oparg fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .tuple items =>
      if items.size = e.oparg then pure items.toList.reverse
      else fault "tuple size is not oparg"
    | _ => fault "not a tuple"
  | _ => fault "not a tuple"
/-- `:2131-2146`. -/
def _UNPACK_SEQUENCE_LIST (e : Env) : M Unit := stk 1 e.oparg fun
  | [.ref a] => do
    match ← (getObj a : RM Obj) with
    | .list items =>
      if items.size != e.oparg then throw .deopt
      pure items.toList.reverse
    | _ => fault "not a list"
  | _ => fault "not a list"
/-- `:2128-2129`. -/
def UNPACK_SEQUENCE_LIST (e : Env) : M Unit := do _GUARD_TOS_LIST; _UNPACK_SEQUENCE_LIST e
/-- `:2148-2153`. -/
def UNPACK_EX (e : Env) : M Unit :=
  stk 1 ((e.oparg &&& 255) + 1 + (e.oparg >>> 8)) fun
    | [seq] => do
      let l ← (unpackIterable e.om e.ctx seq (e.oparg &&& 255) (some (e.oparg >>> 8)) : RM _)
      pure l.reverse
    | _ => fault "arity"

/-- `:2161`. -/
def _SPECIALIZE_STORE_ATTR : M Unit := pure ()
/-- `:2174`. -/
def _STORE_ATTR (e : Env) : M Unit := stk 2 0 fun
  | [v, owner] => do
    let name ← getName e e.oparg
    e.om.setAttr e.ctx owner name v
    pure []
  | _ => fault "arity"
/-- `:2182`. -/
def STORE_ATTR (e : Env) : M Unit := do _SPECIALIZE_STORE_ATTR; _STORE_ATTR e
/-- `:2184`. -/
def DELETE_ATTR (e : Env) : M Unit := stk 1 0 fun
  | [owner] => do
    let name ← getName e e.oparg
    e.om.delAttr e.ctx owner name
    pure []
  | _ => fault "arity"
/-- The storage of a `PyAnyDict_Check` object (the globals, which `exec` requires to be a dict or a
frozendict, `Python/bltinmodule.c:1211-1216`): an exact dict or frozendict is itself, an instance of
a dict or frozendict subclass reads the dict or frozendict it carries (`InstObj.base`), with no
`__getitem__`, `__missing__`, `__setitem__` or `__delitem__` called. -/
def dictStorage (dv : Val) : RM Val := do
  match dv with
  | .ref a =>
    match ← getObj a with
    | .dict _ => pure dv
    | .frozenDict _ => pure dv
    | .inst i => pure i.base
    | _ => fault "expected a dict"
  | _ => fault "expected a dict"

/-- `PyDict_SetItem(op, name, v)` (`Objects/dictobject.c:2788-2806`) for a str key: a frozendict or
an instance of a frozendict subclass (`!PyDict_Check(op)` and `PyFrozenDict_Check(op)`, `:2794-2797`)
raises `TypeError('frozendict object does not support item assignment')` (the macro
`frozendict_does_not_support`, `:2728-2730`) before anything else; a dict or dict subclass instance
stores into its dict storage, with no `__setitem__` called (`:2804-2805`). -/
def dictCheckSetStr (dv : Val) (name : String) (v : Val) : RM Unit := do
  let st ← dictStorage dv
  if ← isExactFrozenDict st then typeError "frozendict object does not support item assignment"
  dictSetStr st name v

/-- `:2191-2196`: `PyDict_SetItem(GLOBALS(), name, v)` (`dictCheckSetStr`); the value is popped
whether it succeeds or raises (`PyStackRef_CLOSE(v)` before `ERROR_IF(err)`, `:2194-2195`). -/
def STORE_GLOBAL (e : Env) : M Unit := stk 1 0 fun
  | [v] => do
    let name ← getName e e.oparg
    (dictCheckSetStr (← getFrame).globals name v : RM Unit)
    pure []
  | _ => fault "arity"
/-- `PyDict_GetItemRef(op, name, &v)` (`Objects/dictobject.c:2564-2581`, `PyAnyDict_Check`) for a str
key on a dict, a frozendict, or an instance of a subclass of either: the storage is read, nothing
called. The hash of an exact str cannot fail. -/
def dictCheckGetStr (dv : Val) (name : String) : RM (Option Val) := do
  let st ← dictStorage dv
  if ← isExactFrozenDict st then frozenGetStr st name else dictGetStr st name

/-- `PyDict_Pop(op, name, NULL)` (`pop_lock_held`, `Objects/dictobject.c:3277-3311`, under
`PyDict_Pop`, `:3313-3322`) for a str key: a frozendict or an instance of a frozendict subclass
raises `TypeError('frozendict object does not support item deletion')` (`:3280-3291`) whether or
not the key is there; a dict or dict subclass instance pops from its dict storage, `false` when
absent (the `ma_used == 0` shortcut, `:3295-3300`, gives the same). -/
def dictCheckPopStr (dv : Val) (name : String) : RM Bool := do
  let st ← dictStorage dv
  if ← isExactFrozenDict st then typeError "frozendict object does not support item deletion"
  dictPopStr st name

/-- `:2198-2210`: `PyDict_Pop(GLOBALS(), name, NULL)` (`dictCheckPopStr`); its exception exits with
the stack unchanged (`err < 0`, `:2202-2204`), an absent name raises `NameError` (`:2205-2209`). -/
def DELETE_GLOBAL (e : Env) : M Unit := stk 0 0 fun _ => do
  let name ← getName e e.oparg
  let found ← (dictCheckPopStr (← getFrame).globals name : RM Bool)
  if !found then (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM _)
  pure []
/-- `:2212-2220`. -/
def LOAD_LOCALS : M Unit := stk 0 1 fun _ => do
  let l := (← getFrame).locals
  if l == .null then (raiseS "SystemError" "no locals found" : RM _)
  pure [l]

/-- `if (PyLazyImport_CheckExact(v)) v = _PyLazyImport_Reify(tstate, v, name, namespace)`: a lazy
import placeholder found in `namespace` is resolved (`Python/ceval.c:3636-3642`, `:3702-3705`,
`Python/bytecodes.c:2227-2232`); any other value is itself. -/
def reifyIfLazy (e : Env) (v : Val) (name : String) (ns : Val) : RM Val := do
  if ← e.om.isLazyImport v then e.om.lazyReify e.ctx v name ns else pure v

/-- `_PyEval_LoadGlobalStackRef`, `Python/ceval.c:3597-3643`: globals, then builtins, then
`NameError`; a lazy import placeholder found is resolved against the namespace it was found in.
The exact-dict path `_PyDict_LoadGlobalStackRef` (`Objects/dictobject.c:2668-2692`, returning the
namespace that had the name) gives the same answers as `PyMapping_GetOptionalItem` on exact dicts,
so one route is modelled. -/
def loadGlobal (e : Env) (name : String) : BM Val := do
  let f ← getFrame
  match ← (optItem e f.globals name : RM _) with
  | some v => (reifyIfLazy e v name f.globals : RM _)
  | none =>
    match ← (optItem e f.builtins name : RM _) with
    | some v => (reifyIfLazy e v name f.builtins : RM _)
    | none => (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM _)

/-- `:2222-2242`: `_PyMapping_GetOptionalItem2` on the namespace below (a dict lookup for an exact
dict, `__getitem__` with `KeyError` meaning absent otherwise); a lazy import placeholder found is
resolved (`:2227-2232`); the input is popped on every exit; a miss is `_PyEval_LoadGlobalStackRef`. -/
def LOAD_FROM_DICT_OR_GLOBALS (e : Env) : M Unit := stk 1 1 fun
  | [m] => do
    let name ← getName e e.oparg
    match ← (optItem e m name : RM _) with
    | some v => pure [← (reifyIfLazy e v name m : RM _)]
    | none => pure [← loadGlobal e name]
  | _ => fault "arity"

/-- `_PyEval_LoadName`, `Python/ceval.c:3669-3707`: the locals with `PyMapping_GetOptionalItem`
(`:3679`), the globals with `PyDict_GetItemRef` (`:3686`, so a dict subclass's `__missing__` and
`__getitem__` are not called), the builtins with `PyMapping_GetOptionalItem` (`:3693`), then
`NameError`; the value found is resolved if it is a lazy import placeholder (`:3702-3705`). -/
def loadName (e : Env) (name : String) : BM Val := do
  let f ← getFrame
  if f.locals == .null then (raiseS "SystemError" "no locals found" : RM _)
  match ← (optItem e f.locals name : RM _) with
  | some v => (reifyIfLazy e v name f.locals : RM _)
  | none =>
    match ← (dictCheckGetStr f.globals name : RM _) with
    | some v => (reifyIfLazy e v name f.globals : RM _)
    | none =>
      match ← (optItem e f.builtins name : RM _) with
      | some v => (reifyIfLazy e v name f.builtins : RM _)
      | none => (formatExcCheckArg "NameError" (nameErrorMsg name) name : RM _)

/-- `:2244-2249`. -/
def LOAD_NAME (e : Env) : M Unit := stk 0 1 fun _ => do
  let name ← getName e e.oparg
  pure [← loadName e name]
/-- `:2256`. -/
def _SPECIALIZE_LOAD_GLOBAL : M Unit := pure ()
/-- `:2270`. -/
def _LOAD_GLOBAL (e : Env) : M Unit := stk 0 1 fun _ => do
  let name ← getName e (e.oparg >>> 1)
  pure [← loadGlobal e name]
/-- `:2277`. -/
def _PUSH_NULL_CONDITIONAL (e : Env) : M Unit :=
  stk 0 (e.oparg &&& 1) fun _ => pure (List.replicate (e.oparg &&& 1) .null)
/-- `:2283`. -/
def LOAD_GLOBAL (e : Env) : M Unit := do _SPECIALIZE_LOAD_GLOBAL; _LOAD_GLOBAL e; _PUSH_NULL_CONDITIONAL e

/-- `:2291-2297`: exits unless the globals are an exact dict whose keys have the cached version. -/
def _GUARD_GLOBALS_VERSION (e : Env) : M Unit := guardTop 0 fun _ => do
  let g := (← getFrame).globals
  if !(← (isExactDict g : RM Bool)) then return true
  let d ← (getDict g : RM _)
  return d.version != cacheNat e 0

/-- `entries[index].me_value` under `dk_version == version`; a `NULL` value exits
(`EXIT_IF(attr_o == NULL)` in `_LOAD_ATTR_MODULE`, `Python/bytecodes.c:2929`; `DEOPT_IF` in `_LOAD_GLOBAL_MODULE`, `:2309`). -/
def dictSlot (dv : Val) (version index : Nat) : BM Val := do
  deoptIf !(← (isExactDict dv : RM Bool))
  let d ← (getDict dv : RM _)
  deoptIf (d.version != version)
  match d.entries[index]? with
  | some en => if en.value == .null then throw .deopt else pure en.value
  | none => throw .deopt

/-- `:2299-2317`, cache `[globals keys version, index]` (the `unused/1` word is not decoded): exits
unless the globals are an exact dict with that keys version and a non-`NULL` value at the index;
no lazy-import check (the specializer refuses a lazy value, `Python/specialize.c:1371-1373`). -/
def _LOAD_GLOBAL_MODULE (e : Env) : M Unit := stk 0 1 fun _ => do
  pure [← dictSlot (← getFrame).globals (cacheNat e 0) (cacheNat e 1)]
/-- `:2319-2336`, cache `[globals version, builtins keys version, index]`: the same exits on the
builtins. -/
def _LOAD_GLOBAL_BUILTINS (e : Env) : M Unit := stk 0 1 fun _ => do
  pure [← dictSlot (← getFrame).builtins (cacheNat e 1) (cacheNat e 2)]
/-- `_GUARD_BUILTINS_IS_CANONICAL`, `:2338-2340`, a tier-2 guard (`Python/optimizer_bytecodes.c:2527`):
`DEOPT_IF(BUILTINS() != tstate->interp->builtins)`, the frame's `f_builtins` (`BUILTINS()`,
`Python/ceval_macros.h:326`) against the interpreter's builtins dict, by identity. -/
def _GUARD_BUILTINS_IS_CANONICAL : M Unit := guardTop 0 fun _ => do
  let f ← getFrame
  let rt ← (readRt : RM Rt)
  return f.builtins != rt.builtinsDict
/-- `:2342-2346`: the counter word, a `NOP`, `_LOAD_GLOBAL_MODULE`, `_PUSH_NULL_CONDITIONAL`. -/
def LOAD_GLOBAL_MODULE (e : Env) : M Unit := do _LOAD_GLOBAL_MODULE e; _PUSH_NULL_CONDITIONAL e
/-- `:2348-2352`. -/
def LOAD_GLOBAL_BUILTIN (e : Env) : M Unit := do
  _GUARD_GLOBALS_VERSION e; _LOAD_GLOBAL_BUILTINS e; _PUSH_NULL_CONDITIONAL e

end PyLean.Bytecode.Uop
