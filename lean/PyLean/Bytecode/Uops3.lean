import PyLean.Bytecode.Uops2

/-!
Step rules of `Python/bytecodes.c`, part 3: lines 3121-5210 (`FOR_ITER`, `with`,
method loads, the `CALL` families, function objects, `COPY`/`SWAP`/`BINARY_OP`).
Conventions as in `Uops1.lean`.
-/

namespace PyLean.Bytecode.Uop

open PyLean.Bytecode

/-! ### Lines 3134-3494: `FOR_ITER` -/

/-- `tstate->py_recursion_remaining`. -/
def getRecursionRemaining : RM Int := fun rt => .ok rt.pyRecursionRemaining rt
/-- `tstate->py_recursion_remaining--`. -/
def decRecursionRemaining : RM Unit := fun rt =>
  .ok () { rt with pyRecursionRemaining := rt.pyRecursionRemaining - 1 }

/-- `:3798`. -/
def _SPECIALIZE_FOR_ITER : M Unit := pure ()

/-- `:3810`: `(iter, null_or_index -- iter, null_or_index, next)`. On exhaustion both slots
stay and the jump skips `END_FOR`, so the `POP_ITER` at the target takes them. -/
def _FOR_ITER (e : Env) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, index] =>
    match ← BM.lift ((virtualNext e iter index : RM _) : BM _) with
    | some (v, index') =>
      let _ ← popN 1
      pushAll [index', v]
    | none =>
      BM.lift (jumpBy (e.oparg + 1))
      throw .dispatch
  | _ => fault "arity"
/-- `:3823`. -/
def FOR_ITER (e : Env) : M Unit := do _SPECIALIZE_FOR_ITER; _FOR_ITER e
/-- `:3913`. -/
def INSTRUMENTED_FOR_ITER (e : Env) : M Unit := _FOR_ITER e

/-- `:3868`. -/
def _GUARD_TOS_NOT_NULL : M Unit := guardTop 1 fun
  | [n] => pure (n == .null)
  | _ => fault "arity"
/-- `:3872`. The index stays out of `iterItem` until the end of the sequence. -/
def _FOR_ITER_VIRTUAL (e : Env) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, .tagged i] =>
    match ← BM.lift ((iterItem iter i : RM _) : BM _) with
    | some (v, i') =>
      let _ ← popN 1
      pushAll [.tagged i', v]
    | none =>
      BM.lift (jumpBy (e.oparg + 1))
      throw .dispatch
  | _ => fault "FOR_ITER_VIRTUAL without a tagged index"
/-- `:3890`. -/
def FOR_ITER_VIRTUAL (e : Env) : M Unit := do _GUARD_TOS_NOT_NULL; _FOR_ITER_VIRTUAL e

/-- The size of the exact sequence under `FOR_ITER_LIST`/`FOR_ITER_TUPLE`. -/
def seqItems : Val → BM (Array Val)
  | .ref a => do
    match ← (getObj a : RM Obj) with
    | .list items | .tuple items => pure items
    | _ => fault "not a sequence"
  | _ => fault "not a sequence"

/-- The tagged index the guards of these forms assert. -/
def taggedIndex : Val → BM Nat
  | .tagged i => pure i
  | _ => fault "not a tagged index"

/-- `:3927`: `Py_TYPE(iter_o) != &PyList_Type` deopts. -/
def _ITER_CHECK_LIST : M Unit := guardTop 2 fun
  | [it, _] => notList it
  | _ => fault "arity"

/-- `:3936` and `:4018`: at the end the slot becomes `PyStackRef_TagInt(-1)`, which only
`POP_ITER` at the jump target sees, and it discards the slot, so the model leaves it alone. -/
def iterJumpSeq (e : Env) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, index] =>
    let items ← BM.lift (seqItems iter)
    let i ← BM.lift (taggedIndex index)
    if items.size ≤ i then
      BM.lift (jumpBy (e.oparg + 1))
      throw .dispatch
  | _ => fault "arity"

/-- `:3964` and `:4038`: `(iter, null_or_index -- iter, null_or_index, next)`. -/
def iterNextSeq : M Unit := stk 2 3 fun
  | [iter, index] => do
    let items ← seqItems iter
    let i ← taggedIndex index
    pure [iter, .tagged (i + 1), items.getD i .null]
  | _ => fault "arity"

/-- `:3936`. -/
def _ITER_JUMP_LIST (e : Env) : M Unit := iterJumpSeq e
/-- `:3964`. -/
def _ITER_NEXT_LIST : M Unit := iterNextSeq
/-- `:4006`. -/
def FOR_ITER_LIST (e : Env) : M Unit := do _ITER_CHECK_LIST; _ITER_JUMP_LIST e; _ITER_NEXT_LIST

/-- `:4012`. -/
def _ITER_CHECK_TUPLE : M Unit := guardTop 2 fun
  | [it, _] => notTuple it
  | _ => fault "arity"
/-- `:4018`. -/
def _ITER_JUMP_TUPLE (e : Env) : M Unit := iterJumpSeq e
/-- `:4038`. -/
def _ITER_NEXT_TUPLE : M Unit := iterNextSeq
/-- `:4047`. -/
def FOR_ITER_TUPLE (e : Env) : M Unit := do _ITER_CHECK_TUPLE; _ITER_JUMP_TUPLE e; _ITER_NEXT_TUPLE

/-- `:4053`. -/
def _ITER_CHECK_RANGE : M Unit := guardTop 2 fun
  | [.ref a, _] => do
    match ← (getObj a : RM Obj) with
    | .rangeIter .. => pure false
    | _ => pure true
  | [_, _] => pure true
  | _ => fault "arity"

/-- `:4061`. -/
def _ITER_JUMP_RANGE (e : Env) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [.ref a, _] =>
    match ← BM.lift ((getObj a : RM Obj) : BM Obj) with
    | .rangeIter _ _ len =>
      if len ≤ 0 then
        BM.lift (jumpBy (e.oparg + 1))
        throw .dispatch
    | _ => fault "not a range iterator"
  | _ => fault "not a range iterator"

/-- `:4082`. -/
def _ITER_NEXT_RANGE : M Unit := stk 2 3 fun
  | [.ref a, index] => do
    match ← (getObj a : RM Obj) with
    | .rangeIter start step len =>
      (setObj a (.rangeIter (start + step) step (len - 1)) : RM Unit)
      pure [.ref a, index, .int start]
    | _ => fault "not a range iterator"
  | _ => fault "not a range iterator"

/-- `:4097`. -/
def FOR_ITER_RANGE (e : Env) : M Unit := do _ITER_CHECK_RANGE; _ITER_JUMP_RANGE e; _ITER_NEXT_RANGE

/-- `:4103`: `(iter, null -- iter, null, gen_frame)`. -/
def _FOR_ITER_GEN_FRAME (e : Env) : M Frame := do
  let ins ← peekN 2
  let r ← BM.lift ((resumableGen false (ins.headD .null) : RM _) : BM _)
  match r with
  | some (a, g) =>
    BM.lift do
      let gf ← (genEnter a g .none : RM Frame)
      setReturnOffset (instrSize e.opcode + e.oparg)
      pure gf
  | none => throw .deopt

/-- `:4118-4123`; `_RECORD_NOS_GEN_FUNC` only records for the tier-2 trace. -/
def FOR_ITER_GEN (e : Env) : M Unit := do
  _CHECK_PEP_523
  let gf ← _FOR_ITER_GEN_FRAME e
  _PUSH_FRAME gf

/-! ### Lines 3496-3592: `with` and exceptions -/

/-- `_Py_SpecialMethods[oparg].name`, `Python/ceval.c:375`. -/
def specialName : Nat → String
  | 0 => "__enter__"
  | 1 => "__exit__"
  | 2 => "__aenter__"
  | _ => "__aexit__"

/-- `_Py_SpecialMethods[oparg].error`, `.error_suggestion`, `Python/ceval.c:375-422`. -/
def specialError (oparg : Nat) (t : String) (suggest : Bool) : String :=
  match oparg, suggest with
  | 0, false => s!"'{t}' object does not support the context manager protocol (missed __enter__ method)"
  | 0, true => s!"'{t}' object does not support the context manager protocol (missed __enter__ method) but it supports the asynchronous context manager protocol. Did you mean to use 'async with'?"
  | 1, false => s!"'{t}' object does not support the context manager protocol (missed __exit__ method)"
  | 1, true => s!"'{t}' object does not support the context manager protocol (missed __exit__ method) but it supports the asynchronous context manager protocol. Did you mean to use 'async with'?"
  | 2, false => s!"'{t}' object does not support the asynchronous context manager protocol (missed __aenter__ method)"
  | 2, true => s!"'{t}' object does not support the asynchronous context manager protocol (missed __aenter__ method) but it supports the context manager protocol. Did you mean to use 'with'?"
  | _, false => s!"'{t}' object does not support the asynchronous context manager protocol (missed __aexit__ method)"
  | _, true => s!"'{t}' object does not support the asynchronous context manager protocol (missed __aexit__ method) but it supports the context manager protocol. Did you mean to use 'with'?"

/-- `Py_TYPE(r)->tp_descr_get != NULL`: functions, bound methods (`method_descr_get`,
`Objects/classobject.c:333`), `staticmethod`, `classmethod`, `property`, method descriptors, and
instances of a class that defines `__get__` (`slot_tp_descr_get`); not an `int`, a builtin function
(`builtin_function_or_method` has no `tp_descr_get`), a type object, or other plain values. -/
def hasDescrGet (e : Env) (r : Val) : RM Bool :=
  match r with
  | .methDescr .. => pure true
  | .ref a => do
    match ← getObj a with
    | .func _ | .method .. | .staticMethod _ | .classMethod _ | .property .. => pure true
    | .inst _ => return (← e.om.typeLookup (← typeOf r) "__get__").isSome
    | _ => pure false
  | _ => pure false

/-- `type_has_special_method`, `Python/ceval.c:3742-3749`: `_PyType_Lookup` finds the name and
what it finds has `tp_descr_get`, so `__aenter__ = 1` or `__aexit__ = len` does not count. -/
def typeHasSpecial (e : Env) (tp : Val) (name : String) : RM Bool := do
  match ← e.om.typeLookup tp name with
  | some r => hasDescrGet e r
  | none => pure false

/-- `_PyEval_SpecialMethodCanSuggest`, `Python/ceval.c:3751-3768`. -/
def specialCanSuggest (e : Env) (self : Val) (oparg : Nat) : RM Bool := do
  let tp ← typeOf self
  if oparg ≤ 1 then
    return (← typeHasSpecial e tp "__aenter__") && (← typeHasSpecial e tp "__aexit__")
  else
    return (← typeHasSpecial e tp "__enter__") && (← typeHasSpecial e tp "__exit__")

/-- `:4148-4151`: `_INSERT_NULL + _LOAD_SPECIAL` (`:4131-4146`). `_PyObject_LookupSpecialMethod`
(`lookupSpecial`) gives the method and `self` (or a bound result and `NULL`); not found, the error
is `_Py_SpecialMethods[oparg].error` or `.error_suggestion` (`_PyEval_SpecialMethodCanSuggest`) with
`%T` of the owner, its fully qualified name (`typeFullName`: the `__qualname__` of a `__main__`
class), raised with `ERROR_NO_POP`. C leaves `NULL, owner` in the two slots then, the model `owner`
alone; the unwinding to the handler's depth, below both, pops them either way. -/
def LOAD_SPECIAL (e : Env) : M Unit := stkK 1 2 fun
  | [owner] => do
    match ← e.om.lookupSpecial e.ctx owner (specialName e.oparg) with
    | some (m, s) => pure [m, s]
    | none =>
      let sug ← (specialCanSuggest e owner e.oparg : RM Bool)
      let t ← (typeFullName owner : RM String)
      (typeError (specialError e.oparg t sug) : RM _)
  | _ => fault "arity"

/-- `:4153-4187`: `(exit_func, exit_self, lasti, unused, val -- ..., res)`: `exit_func` called with
`exit_self` (when not `NULL`), `type(val)`, `val` and `PyException_GetTraceback(val)` or `None`; the
result is pushed above the five, which stay, and an error leaves them (`ERROR_IF` with no inputs
consumed). -/
def WITH_EXCEPT_START (e : Env) : M Unit := do
  let ins ← peekN 5
  match ins with
  | [exitFunc, exitSelf, _, _, val] =>
    let res ← BM.lift do
      let exc ← (typeOf val : RM Val)
      let tb := (← (excData val : RM ExcData)).traceback
      let tb := if tb == .null then .none else tb
      let args := if exitSelf != .null then [exitSelf, exc, val, tb] else [exc, val, tb]
      e.om.call e.ctx exitFunc args []
    pushAll [res]
  | _ => fault "arity"

/-- `:4213`. -/
def PUSH_EXC_INFO : M Unit := stk 1 2 fun
  | [exc] => do
    let cur ← (getExcInfoTop : RM Val)
    (setExcInfoTop exc : RM Unit)
    pure [if cur != .null then cur else .none, exc]
  | _ => fault "arity"

/-! ### Lines 3594-3695: method loads -/

/-- `_GUARD_DORV_VALUES_INST_ATTR_FROM_DICT`, `:4228-4233`: exit unless the owner's inline values are
valid. The assert `Py_TPFLAGS_INLINE_VALUES` (`:4230`) holds under the type-version guard; on a
value that is no instance the machine exits. -/
def _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT : M Unit := guardTop 1 fun
  | [o] => do
    match ← (instOf o : RM _) with
    | some (_, i) => pure !i.valid
    | none => pure true
  | _ => fault "arity"

/-- `_GUARD_KEYS_VERSION`, `:4235-4240`: exit unless `ht_cached_keys->dk_version` of the owner's type is
the cached `keys_version` (cache position 1). The type is a heap type under the type-version guard;
on any other type the machine exits. -/
def _GUARD_KEYS_VERSION (e : Env) : M Unit := guardTop 1 fun
  | [o] => do
    match ← (classRec (← typeOf o) : RM _) with
    | some (_, c) => pure (c.keysVersion != cacheNat e 1)
    | none => pure true
  | _ => fault "arity"

/-- `_LOAD_ATTR_METHOD_WITH_VALUES`, `:4242-4251`, `(descr/4, owner -- attr, self)`: the cached method
(cache position 2) with the owner above it as `self`. -/
def _LOAD_ATTR_METHOD_WITH_VALUES (e : Env) : M Unit := stk 1 2 fun
  | [o] => pure [(e.cache[2]?).getD .null, o]
  | _ => fault "arity"
/-- `LOAD_ATTR_METHOD_WITH_VALUES`, `:4253-4259`: `unused/1 + _RECORD_TOS_TYPE + _GUARD_TYPE_VERSION +
_GUARD_DORV_VALUES_INST_ATTR_FROM_DICT + _GUARD_KEYS_VERSION + _LOAD_ATTR_METHOD_WITH_VALUES`. Cache
`[type_version, keys_version, descr]`. -/
def LOAD_ATTR_METHOD_WITH_VALUES (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT; _GUARD_KEYS_VERSION e
  _LOAD_ATTR_METHOD_WITH_VALUES e
/-- `:4261`. -/
def _LOAD_ATTR_METHOD_NO_DICT (e : Env) : M Unit := stk 1 2 fun
  | [o] => pure [(e.cache[1]?).getD .null, o]
  | _ => fault "arity"
/-- `:4272`. -/
def LOAD_ATTR_METHOD_NO_DICT (e : Env) : M Unit := do _GUARD_TYPE_VERSION e; _LOAD_ATTR_METHOD_NO_DICT e
/-- `_LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES`, `:4279-4285`, `(descr/4, owner -- attr)`: the owner is
replaced by the cached class attribute (cache position 2). -/
def _LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES (e : Env) : M Unit := stk 1 1 fun
  | [_] => pure [(e.cache[2]?).getD .null]
  | _ => fault "arity"
/-- `LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES`, `:4287-4293`: the guards of `LOAD_ATTR_METHOD_WITH_VALUES`,
then `_LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES`. Cache `[type_version, keys_version, descr]`. -/
def LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _GUARD_DORV_VALUES_INST_ATTR_FROM_DICT; _GUARD_KEYS_VERSION e
  _LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES e
/-- `:4295`. -/
def _LOAD_ATTR_NONDESCRIPTOR_NO_DICT (e : Env) : M Unit := stk 1 1 fun _ => pure [(e.cache[1]?).getD .null]
/-- `:4304`. -/
def LOAD_ATTR_NONDESCRIPTOR_NO_DICT (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _LOAD_ATTR_NONDESCRIPTOR_NO_DICT e
/-- `:4311`: the dict must not have been created yet. -/
def _CHECK_ATTR_METHOD_LAZY_DICT : M Unit := guardTop 1 fun
  | [o] => do
    match ← (instOf o : RM _) with
    | some (_, i) => pure (i.dict != .null)
    | none => pure true
  | _ => fault "arity"
/-- `:4318`. -/
def _LOAD_ATTR_METHOD_LAZY_DICT (e : Env) : M Unit := stk 1 2 fun
  | [o] => pure [(e.cache[1]?).getD .null, o]
  | _ => fault "arity"
/-- `:4328`. -/
def LOAD_ATTR_METHOD_LAZY_DICT (e : Env) : M Unit := do
  _GUARD_TYPE_VERSION e; _CHECK_ATTR_METHOD_LAZY_DICT; _LOAD_ATTR_METHOD_LAZY_DICT e

/-! ### Lines 3722-4050: `CALL` -/

/-- `:4361`. -/
def _SPECIALIZE_CALL : M Unit := pure ()

/-- `Py_TYPE(callable) == &PyMethod_Type`: `(im_func, im_self)`. -/
def methodParts : Val → RM (Option (Val × Val))
  | .ref a => do
    match ← getObj a with
    | .method f s => pure (some (f, s))
    | _ => pure none
  | _ => pure none

/-- `:4373`. -/
def _MAYBE_EXPAND_METHOD (e : Env) : M Unit := stk (e.oparg + 2) (e.oparg + 2) fun
  | callable :: self :: args => do
    match ← (methodParts callable : RM _) with
    | some (f, s) => if self == .null then pure (f :: s :: args) else pure (callable :: self :: args)
    | none => pure (callable :: self :: args)
  | _ => fault "arity"

/-- `self_or_null` + args as one array, `:4390-4395`. -/
def withSelf (self : Val) (args : List Val) : List Val :=
  if self != .null then self :: args else args

/-- `_PyEvalFramePushAndInit` from a call site, with the keyword objects of `kwnames`. -/
def pushInitV (e : Env) (callable : Val) (args : List Val) (kw : List Val) : BM Frame := do
  let func ← (getFunc callable : RM _)
  let co ← (getCodeR e.P func.code : RM _)
  (framePushAndInit e.P (kwHooksOf e.om e.ctx) callable (localsFor co func) args kw : RM _)

/-- `_PyEvalFramePushAndInit` from a call site whose `kwnames` is a tuple of exact `str`
(`CALL`, `CALL_KW`: the compiler's constant tuple). -/
def pushInit (e : Env) (callable : Val) (args : List Val) (kw : List String) : BM Frame :=
  pushInitV e callable args (kw.map Val.str)

/-- `:4386`. -/
def _DO_CALL (e : Env) : M Unit := do
  let ins ← peekN (e.oparg + 2)
  match ins with
  | callable :: self :: args =>
    if ← BM.lift ((isFunction callable : RM Bool) : BM Bool) then
      let _ ← popN (e.oparg + 2)
      let nf ← BM.lift (pushInit e callable (withSelf self args) [])
      BM.lift (setReturnOffset (instrSize e.opcode))
      dispatchInlined nf
    else
      stk (e.oparg + 2) 1 fun _ => do
        pure [← e.om.call e.ctx callable (withSelf self args) []]
  | _ => fault "arity"

/-- `:4436`. -/
def _MONITOR_CALL : M Unit := pure ()
/-- `:4457`. -/
def CALL (e : Env) : M Unit := do _SPECIALIZE_CALL; _MAYBE_EXPAND_METHOD e; _DO_CALL e; _CHECK_PERIODIC_AT_END e
/-- `:4458`. -/
def INSTRUMENTED_CALL (e : Env) : M Unit := do
  _MAYBE_EXPAND_METHOD e; _MONITOR_CALL; _DO_CALL e; _CHECK_PERIODIC_AT_END e

/-- `:4460`. -/
def _PY_FRAME_GENERAL (e : Env) : M Frame := do
  let ins ← popN (e.oparg + 2)
  match ins with
  | callable :: self :: args => BM.lift (pushInit e callable (withSelf self args) [])
  | _ => fault "arity"

/-- `func_version` of the function at depth `d` below the top. -/
def funcVersionAt (d : Nat) (e : Env) (bad : Val → BM Bool) : M Unit :=
  guardTop (d + 1) fun
    | c :: _ => do
      if ← bad c then pure true
      else
        let f ← (getFunc c : RM _)
        pure (f.version != cacheNat e 0)
    | _ => fault "arity"

/-- `:4485`. -/
def _CHECK_FUNCTION_VERSION (e : Env) : M Unit :=
  funcVersionAt (e.oparg + 1) e fun c => do return !(← (isFunction c : RM Bool))
/-- `:4492`: tier 2 only; the same check. -/
def _CHECK_FUNCTION_VERSION_INLINE (e : Env) : M Unit := _CHECK_FUNCTION_VERSION e

/-- `:4611`. -/
def _CHECK_RECURSION_REMAINING : M Unit := guardTop 0 fun _ => do
  pure ((← (getRecursionRemaining : RM Int)) ≤ 1)

/-- `:4498`. -/
def CALL_PY_GENERAL (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_FUNCTION_VERSION e
  _CHECK_RECURSION_REMAINING
  let nf ← _PY_FRAME_GENERAL e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-- `:4508`. -/
def _CHECK_METHOD_VERSION (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: n :: _ => do
    match ← (methodParts c : RM _) with
    | some (f, _) =>
      if !(← (isFunction f : RM Bool)) then pure true
      else
        let fo ← (getFunc f : RM _)
        pure (fo.version != cacheNat e 0 || n != .null)
    | none => pure true
  | _ => fault "arity"

/-- `:4518`. -/
def _EXPAND_METHOD (e : Env) : M Unit := stk (e.oparg + 2) (e.oparg + 2) fun
  | c :: _ :: args => do
    match ← (methodParts c : RM _) with
    | some (f, s) => pure (f :: s :: args)
    | none => fault "not a method"
  | _ => fault "arity"

/-- `:4529`. -/
def CALL_BOUND_METHOD_GENERAL (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_METHOD_VERSION e
  _EXPAND_METHOD e
  _CHECK_RECURSION_REMAINING
  let nf ← _PY_FRAME_GENERAL e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-- `:4541-4545`: exits when `PyFunction_Check(callable)` (exact type) or `Py_TYPE(callable) ==
&PyMethod_Type`. -/
def _CHECK_IS_NOT_PY_CALLABLE (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: _ => do
    if ← (isFunction c : RM Bool) then pure true
    else return (← (methodParts c : RM _)).isSome
  | _ => fault "arity"

/-- The common shape of every non-Python call: `:4547`, and the `_CALL_BUILTIN_*`
and `_CALL_METHOD_DESCRIPTOR_*` bodies once the guards have passed. -/
def callNonPy (e : Env) : M Unit := stk (e.oparg + 2) 1 fun
  | callable :: self :: args => do
    pure [← e.om.call e.ctx callable (withSelf self args) []]
  | _ => fault "arity"

/-- `:4547-4567`: `_Py_VectorCall_StackRefSteal(callable, [self] + args, NULL)` (`Python/ceval.c:729-765`,
whose stack conversion fails only on memory exhaustion), `ERROR_IF` popping the operands. -/
def _CALL_NON_PY_GENERAL (e : Env) : M Unit := callNonPy e
/-- `:4569-4575`; `_RECORD_CALLABLE` is tier 2 only. -/
def CALL_NON_PY_GENERAL (e : Env) : M Unit := do
  _CHECK_IS_NOT_PY_CALLABLE e; _CALL_NON_PY_GENERAL e; _CHECK_PERIODIC_AT_END e

/-- `:4577`. -/
def _CHECK_CALL_BOUND_METHOD_EXACT_ARGS (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: n :: _ => do
    if n != .null then pure true
    else return (← (methodParts c : RM _)).isNone
  | _ => fault "arity"
/-- `:4582`. -/
def _INIT_CALL_BOUND_METHOD_EXACT_ARGS (e : Env) : M Unit := _EXPAND_METHOD e

/-- `:4596`. -/
def _CHECK_FUNCTION_EXACT_ARGS (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: s :: _ => do
    let f ← (getFunc c : RM _)
    let co ← (getCodeR e.P f.code : RM _)
    pure (co.argcount != e.oparg + (if s != .null then 1 else 0))
  | _ => fault "arity"
/-- `:4604`. -/
def _CHECK_STACK_SPACE : M Unit := guardTop 0 fun _ => do return !(← hasStackSpace)

/-- `:4615`. -/
def _INIT_CALL_PY_EXACT_ARGS (e : Env) : M Frame := do
  let ins ← popN (e.oparg + 2)
  match ins with
  | callable :: self :: args => BM.lift do
    let func ← (getFunc callable : RM _)
    let co ← (getCodeR e.P func.code : RM _)
    let nf := frameInitialize co func.code func callable .null
    let fast := (withSelf self args).zipIdx.foldl (fun f p => f.setIfInBounds p.2 p.1) nf.fast
    pure { nf with fast := fast }
  | _ => fault "arity"

/-- `:4644`. -/
def CALL_BOUND_METHOD_EXACT_ARGS (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_CALL_BOUND_METHOD_EXACT_ARGS e
  _INIT_CALL_BOUND_METHOD_EXACT_ARGS e
  _CHECK_FUNCTION_VERSION e
  _CHECK_FUNCTION_EXACT_ARGS e
  _CHECK_STACK_SPACE
  _CHECK_RECURSION_REMAINING
  let nf ← _INIT_CALL_PY_EXACT_ARGS e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-- `:4659`. -/
def CALL_PY_EXACT_ARGS (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_FUNCTION_VERSION e
  _CHECK_FUNCTION_EXACT_ARGS e
  _CHECK_STACK_SPACE
  _CHECK_RECURSION_REMAINING
  let nf ← _INIT_CALL_PY_EXACT_ARGS e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf

/-! ### Lines 4052-4372: calls of known builtins -/

/-- `:4671-4673`. -/
def _GUARD_NOS_NULL : M Unit := guardTop 2 fun
  | [n, _] => pure (n != .null)
  | _ => fault "arity"
/-- Guards on the callable below `self_or_null` and one argument. -/
def guardCallable (w : Val) : M Unit := guardTop 3 fun
  | [c, _, _] => pure (c != w)
  | _ => fault "arity"
/-- `:4679-4682`. -/
def _GUARD_CALLABLE_TYPE_1 : M Unit := guardCallable (.cls "type")
/-- `:4684-4692`: `Py_TYPE(arg)`; the `POP_TOP` of the macro is folded in. -/
def _CALL_TYPE_1 : M Unit := stk 3 1 fun
  | [_, _, a] => do pure [← (typeOf a : RM Val)]
  | _ => fault "arity"
/-- `:4694-4700`. -/
def CALL_TYPE_1 : M Unit := do _GUARD_NOS_NULL; _GUARD_CALLABLE_TYPE_1; _CALL_TYPE_1
/-- `:4702-4705`. -/
def _GUARD_CALLABLE_STR_1 : M Unit := guardCallable (.cls "str")
/-- `:4707-4719`: `PyObject_Str(arg)`, `ERROR_NO_POP` on failure; the `POP_TOP` of the macro is
folded in. -/
def _CALL_STR_1 (e : Env) : M Unit := stkK 3 1 fun
  | [_, _, a] => do pure [← e.om.str e.ctx a]
  | _ => fault "arity"
/-- `:4721-4728`. -/
def CALL_STR_1 (e : Env) : M Unit := do _GUARD_NOS_NULL; _GUARD_CALLABLE_STR_1; _CALL_STR_1 e; _CHECK_PERIODIC_AT_END e
/-- `:4730-4733`. -/
def _GUARD_CALLABLE_TUPLE_1 : M Unit := guardCallable (.cls "tuple")
/-- `:4735-4747`: `PySequence_Tuple(arg)`, which is what calling `tuple` with one argument runs
(`tuple_vectorcall`), `ERROR_NO_POP` on failure; the `POP_TOP` of the macro is folded in. -/
def _CALL_TUPLE_1 (e : Env) : M Unit := stkK 3 1 fun
  | [c, _, a] => do pure [← e.om.call e.ctx c [a] []]
  | _ => fault "arity"
/-- `:4749-4756`. -/
def CALL_TUPLE_1 (e : Env) : M Unit := do _GUARD_NOS_NULL; _GUARD_CALLABLE_TUPLE_1; _CALL_TUPLE_1 e; _CHECK_PERIODIC_AT_END e

/-- `:4758`: split off `_CHECK_AND_ALLOCATE_OBJECT` of 3.14, so that
`_CHECK_RECURSION_REMAINING` can run before anything is allocated. -/
def _CHECK_OBJECT (e : Env) : M Unit := guardTop (e.oparg + 2) fun
  | c :: n :: _ => do
    if n != .null then return true
    match ← (classVersion c : RM _) with
    | none => pure true
    | some v => pure (v != cacheNat e 0)
  | _ => fault "arity"

/-- `:4766-4788`: `(callable, self_or_null, args -- init, self, args)`. `init` is
`cls->_spec_cache.init`, which lives on the type: `_PyType_CacheInitForSpecialization` stores it
under the version `_CHECK_OBJECT` has just matched, and `type_modified` clears it and drops the
version (`Objects/typeobject.c`), so under that version it is the `__init__` that `_PyType_Lookup`
finds. The model reads it that way rather than from the instruction's cache, whose object
reference would belong to the profiling run of the `quick` difftest. Note that nothing here looks
at `Py_TPFLAGS_IS_ABSTRACT`: `bytecode-call-alloc-abstract`. -/
def _ALLOCATE_OBJECT (e : Env) : M Unit := stkK (e.oparg + 2) (e.oparg + 2) fun
  | c :: _ :: args => do
    let some init ← (e.om.typeLookup c "__init__" : RM _) | fault "_spec_cache.init is NULL"
    deoptIf !(← hasStackSpace)
    let self ← (allocInstance c : RM Val)
    pure (init :: self :: args)
  | _ => fault "arity"

/-- The `_Py_InitCleanup` shim of `Python/specialize.c`: reserved `Program` index 1. -/
def initCleanupIdx : Nat := 1

/-- `:4790-4813`. C pushes the `_Py_InitCleanup` shim on the data stack first, without making it
the current frame, then `_PyEvalFramePushAndInit` builds `__init__`'s frame on top of it; when
that fails (`:4803-4806`) the shim is popped again (`_PyEval_FrameClearAndPop`) and the error is
raised in the caller with the operands consumed (`SYNC_SP` before `ERROR_NO_POP`), before
`return_offset` is set and before the recursion counter is touched. Building the frame is
heap-only here, so the model builds it first and enters the shim only on success, which leaves
the same state on both paths. -/
def _CREATE_INIT_FRAME (e : Env) : M Frame := do
  let ins ← popN (e.oparg + 2)
  match ins with
  | init :: self :: args => do
    let nf ← BM.lift do
      (framePushAndInit e.P (kwHooksOf e.om e.ctx) init .null (self :: args) [] : RM _)
    -- `frame->return_offset` belongs to the caller
    BM.lift (setReturnOffset (1 + 3))
    let shim : Frame := { code := initCleanupIdx, stack := [self], owner := .thread }
    enterFrame shim
    BM.lift (decRecursionRemaining : RM Unit)
    pure nf
  | _ => fault "arity"

/-- `:4815`. -/
def CALL_ALLOC_AND_ENTER_INIT (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_OBJECT e
  _CHECK_RECURSION_REMAINING
  _ALLOCATE_OBJECT e
  let nf ← _CREATE_INIT_FRAME e
  _PUSH_FRAME nf

/-- `:4825-4833`: anything but `None` raises `TypeError("__init__() should return None, not
'%.200s'")` with its type's `tp_name`, `ERROR_NO_POP`. -/
def EXIT_INIT_CHECK : M Unit := stkK 1 0 fun
  | [v] => do
    if v != .none then
      let t ← (tpName v : RM String)
      (typeError s!"__init__() should return None, not '{trunc200 t}'" : RM _)
    pure []
  | _ => fault "arity"

/-- `(callable, self_or_null, args)` split, for guards of the builtin calls. -/
def builtinGuard (e : Env) (bad : Val → List Val → BM Bool) : M Unit :=
  guardTop (e.oparg + 2) fun
    | c :: s :: args => bad c (withSelf s args)
    | _ => fault "arity"

/-- `:4835-4840`: exits unless the callable is a type (`PyType_Check`) with `tp_vectorcall`. -/
def _GUARD_CALLABLE_BUILTIN_CLASS (e : Env) : M Unit := builtinGuard e fun c _ => do
  if !(← (isType c : RM Bool)) then return true
  return !(e.om.hasTypeVectorcall (← (readRt : RM Rt)) c)
/-- `:4842-4860`: `_Py_CallBuiltinClass_StackRef` (`Python/ceval.c:912-926`), `tp_vectorcall(tp, args,
total_args)`, `ERROR_NO_POP` on failure; on success the result replaces the callable and the
`_POP_TOP_OPARG + POP_TOP` of the macro drop the rest, folded in here. The conversion of the
stackrefs (`STACKREFS_TO_PYOBJECTS`) fails only when `PyMem_Malloc` does, which is not modelled. -/
def _CALL_BUILTIN_CLASS (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do pure [← e.om.typeVectorcall e.ctx c (withSelf s args)]
  | _ => fault "arity"
/-- `:4862-4870`. -/
def CALL_BUILTIN_CLASS (e : Env) : M Unit := do
  _GUARD_CALLABLE_BUILTIN_CLASS e; _CALL_BUILTIN_CLASS e; _CHECK_PERIODIC_AT_END e

/-- The guard of the `CALL_BUILTIN_*` forms: exits unless the callable is exactly a
`builtin_function_or_method` (`PyCFunction_CheckExact`) whose `ml_flags` are `flags`, and (for
`METH_O`) the argument count with `self` is `arity`. -/
def cfuncGuard (e : Env) (flags : Nat) (arity : Option Nat) : M Unit := builtinGuard e fun c args => do
  match e.om.cfuncOf (← (readRt : RM Rt)) c with
  | none => pure true
  | some (fl, _) =>
    if fl != flags then pure true
    else match arity with
      | some n => pure (args.length != n)
      | none => pure false

/-- `:5130-5132`: exits when `_Py_ReachedRecursionLimit(tstate)`, the C stack check. -/
def _CHECK_RECURSION_LIMIT : M Unit := guardTop 0 fun _ => do
  return (← (readRt : RM Rt)).cRecursionReached

/-- `PyCFunction_GET_SELF` of a callable the guard accepted. -/
def cfuncSelf (e : Env) (c : Val) : BM Val := do
  match e.om.cfuncOf (← (readRt : RM Rt)) c with
  | some (_, m) => pure m
  | none => fault "not a builtin function"

/-- `:4872-4881`. -/
def _GUARD_CALLABLE_BUILTIN_O (e : Env) : M Unit := cfuncGuard e methO (some 1)
/-- `:4883-4903`: `cfunc(PyCFunction_GET_SELF(callable), args[0])` with `args[0]` the one argument
(`self_or_null` when it is set), `ERROR_NO_POP` on failure; `_Py_LeaveRecursiveCallTstate` is a
no-op on 3.15 (`Include/internal/pycore_ceval.h:243-245`). The two `POP_TOP`s of the macro are
folded in. -/
def _CALL_BUILTIN_O (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do
    match withSelf s args with
    | [a] => pure [← e.om.mlMeth e.ctx c (← cfuncSelf e c) [a]]
    | _ => fault "METH_O with other than one argument"
  | _ => fault "arity"
/-- `:4905-4914`. -/
def CALL_BUILTIN_O (e : Env) : M Unit := do
  _GUARD_CALLABLE_BUILTIN_O e; _CHECK_RECURSION_LIMIT; _CALL_BUILTIN_O e; _CHECK_PERIODIC_AT_END e
/-- `:4916-4920`. -/
def _GUARD_CALLABLE_BUILTIN_FAST (e : Env) : M Unit := cfuncGuard e methFastcall none
/-- `:4922-4942`: `_Py_BuiltinCallFast_StackRef` (`Python/ceval.c:827-847`),
`cfunc(PyCFunction_GET_SELF(callable), args, total_args)`, `ERROR_NO_POP` on failure; no recursion
check. -/
def _CALL_BUILTIN_FAST (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do pure [← e.om.mlMeth e.ctx c (← cfuncSelf e c) (withSelf s args)]
  | _ => fault "arity"
/-- `:4944-4952`. -/
def CALL_BUILTIN_FAST (e : Env) : M Unit := do
  _GUARD_CALLABLE_BUILTIN_FAST e; _CALL_BUILTIN_FAST e; _CHECK_PERIODIC_AT_END e
/-- `:4954-4958`. -/
def _GUARD_CALLABLE_BUILTIN_FAST_WITH_KEYWORDS (e : Env) : M Unit :=
  cfuncGuard e (methFastcall ||| methKeywords) none
/-- `:4960-4976`: `_Py_BuiltinCallFastWithKeywords_StackRef` (`Python/ceval.c:850-867`),
`cfunc(self, args, total_args, NULL)`. -/
def _CALL_BUILTIN_FAST_WITH_KEYWORDS (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do pure [← e.om.mlMeth e.ctx c (← cfuncSelf e c) (withSelf s args)]
  | _ => fault "arity"
/-- `:4978-4986`. -/
def CALL_BUILTIN_FAST_WITH_KEYWORDS (e : Env) : M Unit := do
  _GUARD_CALLABLE_BUILTIN_FAST_WITH_KEYWORDS e; _CALL_BUILTIN_FAST_WITH_KEYWORDS e
  _CHECK_PERIODIC_AT_END e
/-- `:4997-5001`: `callable_cache.len`, the builtin `len`. -/
def _GUARD_CALLABLE_LEN : M Unit := guardCallable (.builtin "len")
/-- `:5003-5020`: `PyObject_Length(arg)` as an int, `ERROR_NO_POP` on failure; the two `POP_TOP`s of
the macro are folded in. -/
def _CALL_LEN (e : Env) : M Unit := stkK 3 1 fun
  | [_, _, a] => do pure [.int (← e.om.length e.ctx a)]
  | _ => fault "arity"
/-- `:4988-4995`. -/
def CALL_LEN (e : Env) : M Unit := do _GUARD_NOS_NULL; _GUARD_CALLABLE_LEN; _CALL_LEN e
/-- `:4675-4677`: `(null, unused, unused -- ...)`. -/
def _GUARD_THIRD_NULL : M Unit := guardTop 3 fun
  | [n, _, _] => pure (n != .null)
  | _ => fault "arity"
/-- `:5022-5026`. -/
def _GUARD_CALLABLE_ISINSTANCE : M Unit := guardTop 4 fun
  | [c, _, _, _] => pure (c != .builtin "isinstance")
  | _ => fault "arity"
/-- `:5028-5044`: `(callable, null, instance, cls -- res)`, `PyObject_IsInstance`, `ERROR_NO_POP` on
failure. -/
def _CALL_ISINSTANCE (e : Env) : M Unit := stkK 4 1 fun
  | [_, _, i, c] => do pure [.bool (← e.om.isInstance e.ctx i c)]
  | _ => fault "arity"
/-- `:5046-5051`. -/
def CALL_ISINSTANCE (e : Env) : M Unit := do
  _GUARD_THIRD_NULL; _GUARD_CALLABLE_ISINSTANCE; _CALL_ISINSTANCE e
/-- `:5063-5067`. -/
def _GUARD_CALLABLE_LIST_APPEND : M Unit := guardCallable (.methDescr "list" "append")
/-- `:5069-5090`: `(callable, self, arg -- none, c, s)`, and the two `POP_TOP` of the macro. It
leaves `None` for the `POP_TOP` that follows in the bytecode, which 3.14 skipped. -/
def _CALL_LIST_APPEND : M Unit := stk 3 1 fun
  | [_, s, a] => do
    (listAppend s a : RM Unit)
    pure [.none]
  | _ => fault "arity"
/-- `:5053-5061`. -/
def CALL_LIST_APPEND : M Unit := do
  _GUARD_CALLABLE_LIST_APPEND; _GUARD_NOS_NOT_NULL; _GUARD_NOS_LIST; _CALL_LIST_APPEND

/-- The guard of the `CALL_METHOD_DESCRIPTOR_*` forms: exits unless the callable's type is exactly
`PyMethodDescr_Type`, its `ml_flags` are `flags`, the argument count with `self` passes `arity`, and
the first argument (`self`) has exactly the descriptor's `d_type` (`Py_IS_TYPE`, identity of the type
object, not its name). -/
def methDescrGuard (e : Env) (flags : Nat) (arity : Nat → Bool) : M Unit :=
  builtinGuard e fun c args => do
    match e.om.methDescrOf (← (readRt : RM Rt)) c with
    | none => pure true
    | some (fl, dt) =>
      if fl != flags then pure true
      else if !(arity args.length) then pure true
      else
        match args with
        | self :: _ => return (← (typeOf self : RM Val)) != dt
        | [] => fault "no self"

/-- `:5090-5103`. -/
def _GUARD_CALLABLE_METHOD_DESCRIPTOR_O (e : Env) : M Unit := methDescrGuard e methO (· == 2)
/-- `:5105-5128`: `ml_meth(arguments[0], arguments[1])`, `ERROR_NO_POP` on failure; the three
`POP_TOP`s of the macro are folded in. -/
def _CALL_METHOD_DESCRIPTOR_O (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do
    match withSelf s args with
    | [self, a] => pure [← e.om.mlMeth e.ctx c self [a]]
    | _ => fault "METH_O descriptor with other than two arguments"
  | _ => fault "arity"
/-- `:5134-5151`, tier 2 only: `(callable, args[2], cfunc/4 -- res, c, s, a)`, the optimizer having
put `self` in the `self_or_null` slot and counted it in `oparg`; `cfunc` is the `ml_meth` read at
trace time, the operand standing for it here being the descriptor it was read from. -/
def _CALL_METHOD_DESCRIPTOR_O_INLINE (e : Env) (cfunc : Val) : M Unit := stkK (e.oparg + 1) 1 fun
  | _ :: [self, a] => do pure [← e.om.mlMeth e.ctx cfunc self [a]]
  | _ => fault "oparg is 2"
/-- `:5153-5163`. -/
def CALL_METHOD_DESCRIPTOR_O (e : Env) : M Unit := do
  _GUARD_CALLABLE_METHOD_DESCRIPTOR_O e; _CHECK_RECURSION_LIMIT; _CALL_METHOD_DESCRIPTOR_O e
  _CHECK_PERIODIC_AT_END e
/-- `:5165-5179`. -/
def _GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS (e : Env) : M Unit :=
  methDescrGuard e (methFastcall ||| methKeywords) (· != 0)
/-- `:5181-5208`: `_PyCallMethodDescriptorFastWithKeywords_StackRef` (`Python/ceval.c:891-909`),
`cfunc(self, args + 1, total_args - 1, NULL)`. -/
def _CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do
    match withSelf s args with
    | self :: rest => pure [← e.om.mlMeth e.ctx c self rest]
    | [] => fault "no self"
  | _ => fault "arity"
/-- `:5210-5227`, tier 2 only: `(callable, self_st, args[oparg], cfunc/4 -- ...)`, `self` in the
`self_or_null` slot and not counted in `oparg`. -/
def _CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS_INLINE (e : Env) (cfunc : Val) : M Unit :=
  stkK (e.oparg + 2) 1 fun
    | _ :: self :: args => do pure [← e.om.mlMeth e.ctx cfunc self args]
    | _ => fault "arity"
/-- `:5229-5237`. -/
def CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS (e : Env) : M Unit := do
  _GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS e; _CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS e
  _CHECK_PERIODIC_AT_END e
/-- `:5239-5252`. -/
def _GUARD_CALLABLE_METHOD_DESCRIPTOR_NOARGS (e : Env) : M Unit := methDescrGuard e methNoArgs (· == 1)
/-- `:5254-5276`: `ml_meth(self, NULL)`. -/
def _CALL_METHOD_DESCRIPTOR_NOARGS (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do
    match withSelf s args with
    | [self] => pure [← e.om.mlMeth e.ctx c self []]
    | _ => fault "METH_NOARGS descriptor with other than one argument"
  | _ => fault "arity"
/-- `:5278-5294`, tier 2 only: `(callable, args[1], cfunc/4 -- res, c, s)`. -/
def _CALL_METHOD_DESCRIPTOR_NOARGS_INLINE (e : Env) (cfunc : Val) : M Unit := stkK (e.oparg + 1) 1 fun
  | _ :: [self] => do pure [← e.om.mlMeth e.ctx cfunc self []]
  | _ => fault "oparg is 1"
/-- `:5296-5305`. -/
def CALL_METHOD_DESCRIPTOR_NOARGS (e : Env) : M Unit := do
  _GUARD_CALLABLE_METHOD_DESCRIPTOR_NOARGS e; _CHECK_RECURSION_LIMIT; _CALL_METHOD_DESCRIPTOR_NOARGS e
  _CHECK_PERIODIC_AT_END e
/-- `:5307-5321`. -/
def _GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST (e : Env) : M Unit := methDescrGuard e methFastcall (· != 0)
/-- `:5323-5350`: `_PyCallMethodDescriptorFast_StackRef` (`Python/ceval.c:870-888`),
`cfunc(self, args + 1, total_args - 1)`. -/
def _CALL_METHOD_DESCRIPTOR_FAST (e : Env) : M Unit := stkK (e.oparg + 2) 1 fun
  | c :: s :: args => do
    match withSelf s args with
    | self :: rest => pure [← e.om.mlMeth e.ctx c self rest]
    | [] => fault "no self"
  | _ => fault "arity"
/-- `:5352-5370`, tier 2 only. -/
def _CALL_METHOD_DESCRIPTOR_FAST_INLINE (e : Env) (cfunc : Val) : M Unit := stkK (e.oparg + 2) 1 fun
  | _ :: self :: args => do pure [← e.om.mlMeth e.ctx cfunc self args]
  | _ => fault "arity"
/-- `:5372-5379`. -/
def CALL_METHOD_DESCRIPTOR_FAST (e : Env) : M Unit := do
  _GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST e; _CALL_METHOD_DESCRIPTOR_FAST e; _CHECK_PERIODIC_AT_END e

/-! ### Lines 4591-4840: `CALL_KW` -/

/-- `:5388`. -/
def _MONITOR_CALL_KW : M Unit := pure ()
/-- `:5407`. -/
def _MAYBE_EXPAND_METHOD_KW (e : Env) : M Unit := stk (e.oparg + 3) (e.oparg + 3) fun
  | callable :: self :: rest => do
    match ← (methodParts callable : RM _) with
    | some (f, s) => if self == .null then pure (f :: s :: rest) else pure (callable :: self :: rest)
    | none => pure (callable :: self :: rest)
  | _ => fault "arity"

/-- The names in a `kwnames` tuple. -/
def kwNames (t : Val) : RM (List String) := do
  let items ← tupleItems t
  pure (items.toList.map fun
    | .str s => s
    | _ => "")

/-- `:5419`. -/
def _DO_CALL_KW (e : Env) : M Unit := do
  let ins ← peekN (e.oparg + 3)
  match ins with
  | callable :: self :: rest =>
    let args := rest.dropLast
    let kwv := rest.getLastD .null
    let kw ← BM.lift ((kwNames kwv : RM _) : BM _)
    if ← BM.lift ((isFunction callable : RM Bool) : BM Bool) then
      let _ ← popN (e.oparg + 3)
      let nf ← BM.lift (pushInit e callable (withSelf self args) kw)
      BM.lift (setReturnOffset (instrSize e.opcode))
      dispatchInlined nf
    else
      stk (e.oparg + 3) 1 fun _ => do
        pure [← e.om.call e.ctx callable (withSelf self args) kw]
  | _ => fault "arity"

/-- `:5474`. -/
def _PY_FRAME_KW (e : Env) : M Frame := do
  let ins ← popN (e.oparg + 3)
  match ins with
  | callable :: self :: rest =>
    let args := rest.dropLast
    let kw ← BM.lift ((kwNames (rest.getLastD .null) : RM _) : BM _)
    BM.lift (pushInit e callable (withSelf self args) kw)
  | _ => fault "arity"

/-- `:5504`. -/
def _CHECK_FUNCTION_VERSION_KW (e : Env) : M Unit :=
  funcVersionAt (e.oparg + 2) e fun c => do return !(← (isFunction c : RM Bool))
/-- `:5511`. -/
def CALL_KW_PY (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_FUNCTION_VERSION_KW e
  _CHECK_RECURSION_REMAINING
  let nf ← _PY_FRAME_KW e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf
/-- `:5521`. -/
def _CHECK_METHOD_VERSION_KW (e : Env) : M Unit := guardTop (e.oparg + 3) fun
  | c :: n :: _ => do
    match ← (methodParts c : RM _) with
    | some (f, _) =>
      if !(← (isFunction f : RM Bool)) then pure true
      else
        let fo ← (getFunc f : RM _)
        pure (fo.version != cacheNat e 0 || n != .null)
    | none => pure true
  | _ => fault "arity"
/-- `:5531`. -/
def _EXPAND_METHOD_KW (e : Env) : M Unit := stk (e.oparg + 3) (e.oparg + 3) fun
  | c :: _ :: rest => do
    match ← (methodParts c : RM _) with
    | some (f, s) => pure (f :: s :: rest)
    | none => fault "not a method"
  | _ => fault "arity"
/-- `:5542`. -/
def CALL_KW_BOUND_METHOD (e : Env) : M Unit := do
  _CHECK_PEP_523
  _CHECK_METHOD_VERSION_KW e
  _EXPAND_METHOD_KW e
  let nf ← _PY_FRAME_KW e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf
/-- `:5553`. -/
def _SPECIALIZE_CALL_KW : M Unit := pure ()
/-- `:5565`. -/
def CALL_KW (e : Env) : M Unit := do _SPECIALIZE_CALL_KW; _MAYBE_EXPAND_METHOD_KW e; _DO_CALL_KW e
/-- `:5571`. -/
def INSTRUMENTED_CALL_KW (e : Env) : M Unit := do _MAYBE_EXPAND_METHOD_KW e; _MONITOR_CALL_KW; _DO_CALL_KW e
/-- `:5578-5582`, as `_CHECK_IS_NOT_PY_CALLABLE`. -/
def _CHECK_IS_NOT_PY_CALLABLE_KW (e : Env) : M Unit := guardTop (e.oparg + 3) fun
  | c :: _ => do
    if ← (isFunction c : RM Bool) then pure true
    else return (← (methodParts c : RM _)).isSome
  | _ => fault "arity"
/-- `:5585-5606`: `_Py_VectorCall_StackRefSteal(callable, [self] + args, kwnames)`, `ERROR_IF`. -/
def _CALL_KW_NON_PY (e : Env) : M Unit := stk (e.oparg + 3) 1 fun
  | callable :: self :: rest => do
    let kw ← (kwNames (rest.getLastD .null) : RM _)
    pure [← e.om.call e.ctx callable (withSelf self rest.dropLast) kw]
  | _ => fault "arity"
/-- `:5608-5613`. -/
def CALL_KW_NON_PY (e : Env) : M Unit := do
  _CHECK_IS_NOT_PY_CALLABLE_KW e; _CALL_KW_NON_PY e; _CHECK_PERIODIC_AT_END e

/-! ### Lines 4841-5087: `CALL_FUNCTION_EX`, functions, formatting -/

/-- `_Py_Check_ArgsIterable`, `Python/ceval.c:3402-3412`. `func` is unused since 3.15. -/
def checkArgsIterable (e : Env) (_func args : Val) : RM Unit := do
  if !(← e.om.isIterable args) then
    typeError s!"Value after * must be an iterable, not {trunc200 (← tpName args)}"

/-- `:5620`. -/
def _MAKE_CALLARGS_A_TUPLE (e : Env) : M Unit := stkK 4 4 fun
  | [f, n, ca, kw] => do
    if ← (isExactTuple ca : RM Bool) then pure [f, n, ca, kw]
    else
      (checkArgsIterable e f ca : RM Unit)
      let t ← e.om.call e.ctx (.cls "tuple") [ca] []
      pure [f, n, t, kw]
  | _ => fault "arity"

/-- The keyword name a `_PyStack_UnpackDict` key stands for, when its type has
`Py_TPFLAGS_UNICODE_SUBCLASS` (`Objects/call.c:1059-1061`): an exact `str`, or an instance of a
`str` subclass, whose `str` payload is `base`. `none` for every other key. -/
def kwKeyName (rt : Rt) : Val → Option String
  | .str s => some s
  | .ref a =>
    match rt.heap[a]? with
    | some (.inst i) =>
      match i.base with
      | .str s => some s
      | _ => none
    | _ => none
  | _ => none

/-- `_PyStack_UnpackDict` (`Objects/call.c:1013-1080`): the key objects (the new `kwnames`
tuple) and values of a kwargs dict, in `PyDict_Next` order. `keys_are_strings &=
Py_TYPE(key)->tp_flags` over every key, checked once after the loop (`:1059-1078`): any key whose
type lacks `Py_TPFLAGS_UNICODE_SUBCLASS` gives `TypeError("keywords must be strings")`. The loop
runs no Python code; a `str` subclass key stays the object it is. -/
def unpackKwargs : Val → RM (List Val × List Val)
  | .null => pure ([], [])
  | dv => do
    let d ← getDict dv
    let rt ← get
    if d.entries.toList.all fun en => (kwKeyName rt en.key).isSome then
      pure (d.entries.toList.map (·.key), d.entries.toList.map (·.value))
    else typeError "keywords must be strings"

/-- `:5637`. -/
def _DO_CALL_FUNCTION_EX (e : Env) : M Unit := do
  let ins ← peekN 4
  match ins with
  | [func, _, callargs, kwargs] =>
    if ← BM.lift ((isFunction func : RM Bool) : BM Bool) then
      let _ ← popN 4
      let nf ← BM.lift do
        let (kw, kwvals) ← (unpackKwargs kwargs : RM _)
        let pos ← (tupleItems callargs : RM _)
        pushInitV e func (pos.toList ++ kwvals) kw
      BM.lift (setReturnOffset (instrSize e.opcode))
      dispatchInlined nf
    else
      -- `PyObject_Call(func, callargs, kwargs)` (`:5706`)
      stk 4 1 fun _ => do pure [← e.om.callDict e.ctx func callargs kwargs]
  | _ => fault "arity"

/-- `:5728`. -/
def CALL_FUNCTION_EX (e : Env) : M Unit := do
  _MAKE_CALLARGS_A_TUPLE e; _DO_CALL_FUNCTION_EX e; _CHECK_PERIODIC_AT_END e
/-- `:5801`. -/
def INSTRUMENTED_CALL_FUNCTION_EX (e : Env) : M Unit := CALL_FUNCTION_EX e
/-- `:5734`. -/
def _CHECK_IS_PY_CALLABLE_EX : M Unit := guardTop 4 fun
  | [f, _, _, _] => do return !(← (isFunction f : RM Bool))
  | _ => fault "arity"
/-- `:5740`: `(func_st, null, callargs_st, kwargs_st -- ex_frame)`. -/
def _PY_FRAME_EX (e : Env) : M Frame := do
  let ins ← popN 4
  match ins with
  | [func, _, callargs, kwargs] => BM.lift do
    let (kw, kwvals) ← (unpackKwargs kwargs : RM _)
    let pos ← (tupleItems callargs : RM _)
    pushInitV e func (pos.toList ++ kwvals) kw
  | _ => fault "arity"
/-- The uops of `CALL_EX_PY` after `_MAKE_CALLARGS_A_TUPLE` (`:5763-5771`). -/
def CALL_EX_PY_TAIL (e : Env) : M Unit := do
  _CHECK_IS_PY_CALLABLE_EX
  let nf ← _PY_FRAME_EX e
  BM.lift (_SAVE_RETURN_OFFSET e)
  _PUSH_FRAME nf
/-- `:5763`. No `_CHECK_RECURSION_REMAINING` here either: python/cpython#155151. -/
def CALL_EX_PY (e : Env) : M Unit := do
  _CHECK_PEP_523
  _MAKE_CALLARGS_A_TUPLE e
  CALL_EX_PY_TAIL e
/-- `:5773-5776`: exits when `Py_TYPE(func) == &PyFunction_Type` and its `vectorcall ==
_PyFunction_Vectorcall`, which every function of the model has (`PyFunction_SetVectorcall` is C API
only). -/
def _CHECK_IS_NOT_PY_CALLABLE_EX : M Unit := guardTop 4 fun
  | [f, _, _, _] => (isFunction f : RM Bool)
  | _ => fault "arity"
/-- `:5778-5792`: `PyObject_Call(func, callargs, kwargs)`, `ERROR_IF`. -/
def _CALL_FUNCTION_EX_NON_PY_GENERAL (e : Env) : M Unit := stk 4 1 fun
  | [func, _, callargs, kwargs] => do pure [← e.om.callDict e.ctx func callargs kwargs]
  | _ => fault "arity"
/-- `:5794-5799`. -/
def CALL_EX_NON_PY_GENERAL (e : Env) : M Unit := do
  _CHECK_IS_NOT_PY_CALLABLE_EX; _MAKE_CALLARGS_A_TUPLE e; _CALL_FUNCTION_EX_NON_PY_GENERAL e
  _CHECK_PERIODIC_AT_END e

/-- `_PyDict_LoadBuiltinsFromGlobals(globals)` (`Objects/dictobject.c:2695-2726`): `globals` is a
dict, a frozendict or an instance of a subclass of either (`PyAnyDict_Check`, `:2697`), and
`__builtins__` is looked up in its storage (`_Py_dict_lookup_threadsafe_stackref`, `:2711`, the
lookup of `dictCheckGetStr`, which may call a colliding key's `__eq__` and so raise, `DKIX_ERROR`,
`:2712-2714`); absent, the builtins are `PyEval_GetBuiltins()` (`:2715-2717`), the `f_builtins` of
the current frame (`_PyEval_GetBuiltins`, `Python/ceval.c:2633-2640`), passed as `cur`; a module is
replaced by its dict (`PyModule_Check`, `:2719-2722`); any other object is the builtins itself. -/
def loadBuiltinsFromGlobals (globals cur : Val) : RM Val := do
  match ← dictCheckGetStr globals "__builtins__" with
  | none => pure cur
  | some b =>
    match b with
    | .ref a =>
      match ← getObj a with
      | .module _ d => pure (.ref d)
      | _ => pure b
    | _ => pure b

/-- `CO_HAS_DOCSTRING`, `Include/cpython/code.h:150`. -/
def coHasDocstring : Nat := 0x4000000

/-- The docstring `PyFunction_NewWithQualName` takes (`Objects/funcobject.c:175-188`): with
`CO_HAS_DOCSTRING`, `co_consts[0]` when it is a str (`PyUnicode_Check`; the constants of a code
object are exact) and `None` otherwise; without it `None`. With the flag and no constant
`PyTuple_GetItem` returns `NULL` (only `assert`ed against), which no compiler produces. -/
def codeDoc (co : Code) : RM Val :=
  if co.flags &&& coHasDocstring != 0 then
    match co.consts[0]? with
    | some (Val.str s) => pure (Val.str s)
    | some _ => pure .none
    | none => fault "CO_HAS_DOCSTRING without a constant"
  else pure .none

/-- `PyFunction_New(code, globals)` (`Objects/funcobject.c:376-379`), which is
`PyFunction_NewWithQualName(code, globals, NULL)` (`:157-249`): name and qualname from the code
object (`:167-174`), the docstring (`codeDoc`, `:175-188`), then `PyDict_GetItemRef(globals,
"__name__")` for `__module__` (`:190-195`, `.null` when absent, its error the `NULL` return), then
`_PyDict_LoadBuiltinsFromGlobals(globals)` (`:197-200`, `loadBuiltinsFromGlobals`, `cur` the current
frame's builtins), then the object with no defaults, kwdefaults, closure, annotations, annotate or
type params and `func_version = FUNC_VERSION_UNSET` (0, `Include/internal/pycore_function.h:18`)
(`:209-225`). The function-watcher event (`handle_func_event`, `:237`) reaches only C-API watchers. The allocation failure
(`:202-205`) is not modelled. -/
def funcNew (P : Program) (i : Nat) (globals cur : Val) : RM Val := do
  let co ← getCodeR P i
  let doc ← codeDoc co
  let module := (← dictCheckGetStr globals "__name__").getD .null
  let builtins ← loadBuiltinsFromGlobals globals cur
  alloc (.func { code := i, globals := globals, builtins := builtins, name := co.name,
                 qualname := co.qualname, doc := doc, module := module, version := 0 })

/-- `_PyFunction_SetVersion(func, version)` (`Objects/funcobject.c:319-332`): sets `func_version`
(the version cache slot it also fills, `:326-331`, is a lookup cache with no other effect). -/
def setFuncVersion (fv : Val) (v : Nat) : RM Unit := do
  match fv with
  | .ref a =>
    match ← getObj a with
    | .func f => setObj a (.func { f with version := v })
    | _ => fault "not a function"
  | _ => fault "not a function"

/-- `:5807-5822`: `(codeobj_st -- func, co)`. `PyFunction_New(codeobj, GLOBALS())` (`funcNew`, with
the current frame's builtins for `PyEval_GetBuiltins()`), `ERROR_NO_POP` when it fails (the code
object stays), then `_PyFunction_SetVersion` with `co_version` (`:5819-5820`); the function is
pushed below the code object. -/
def _MAKE_FUNCTION (e : Env) : M Unit := stkK 1 2 fun
  | [.code i] => do
    let f ← getFrame
    let fv ← (funcNew e.P i f.globals f.builtins : RM Val)
    let co ← (getCodeR e.P i : RM _)
    (setFuncVersion fv co.version : RM Unit)
    pure [fv, .code i]
  | _ => fault "MAKE_FUNCTION without a code object"

/-- `:5824`: `_MAKE_FUNCTION + POP_TOP`. -/
def MAKE_FUNCTION (e : Env) : M Unit := do _MAKE_FUNCTION e; POP_TOP

/-- `MAKE_FUNCTION_DEFAULTS` 0x01, `_KWDEFAULTS` 0x02, `_ANNOTATIONS` 0x04, `_CLOSURE` 0x08,
`_ANNOTATE` 0x10 (`Include/internal/pycore_opcode_utils.h:64-68`) select the field
`_Py_FunctionAttributeOffsets[oparg]` names (`Python/ceval.c:426-432`); every other index of that
table is `0` (only `assert`ed against, then `*ptr = attr` writes into the object header), or past
its end, and no compiler emits it. -/
def setFuncAttr (oparg : Nat) (attr : Val) (f : FuncObj) : RM FuncObj :=
  match oparg with
  | 0x01 => pure { f with defaults := attr }
  | 0x02 => pure { f with kwdefaults := attr }
  | 0x04 => pure { f with annotations := attr }
  | 0x08 => pure { f with closure := attr }
  | 0x10 => pure { f with annotate := attr }
  | _ => fault "_Py_FunctionAttributeOffsets has no entry for this oparg"

/-- `:5826-5837`: `(attr_st, func_in -- func_out)`, the field selected by `oparg` set to `attr` in
place (`*ptr = attr`, `:5836`; the field is `NULL` before, `assert`ed at `:5835`), the same function
pushed back. `func` is a function (`assert(PyFunction_Check(func))`, `:5831`). -/
def SET_FUNCTION_ATTRIBUTE (e : Env) : M Unit := stk 2 1 fun
  | [attr, .ref a] => do
    match ← (getObj a : RM Obj) with
    | .func f =>
      let f' ← (setFuncAttr e.oparg attr f : RM FuncObj)
      (setObj a (.func f') : RM Unit)
      pure [.ref a]
    | _ => fault "not a function"
  | _ => fault "not a function"

/-- `_PyFrame_IsIncomplete`, `Include/internal/pycore_interpframe.h:259-268`: a frame not owned by a
generator whose `instr_ptr` is before `_co_firsttraceable`, the first `RESUME` that is not
`RESUME_AT_GEN_EXPR_START` (`Objects/codeobject.c:576-585`; the location mask is 7 and that location
is 4, `Include/internal/pycore_opcode_utils.h:90-92`). -/
def _root_.PyLean.Bytecode.frameIncomplete (P : Program) (f : Frame) : Bool :=
  match f.owner with
  | .interpreter => true
  | .generator _ => false
  | .thread =>
    let instrs := ((P[f.code]?).map (·.instrs)).getD #[]
    let first := (instrs.toList.findIdx? fun i => i.op.deopt == .RESUME && i.arg &&& 7 != 4).getD instrs.size
    f.instrPtr < first

/-- `_Py_MakeCoro`'s choice of type, `Objects/genobject.c:1120-1140`: the three flags are masked
and compared with `==`, so exactly `CO_GENERATOR` makes a generator, exactly `CO_ASYNC_GENERATOR` an
async generator, and anything else a coroutine (`assert(coro_flags)` and
`assert (coro_flags == CO_COROUTINE)` are compiled out of a release build, so no flags or two of them,
reachable through `code.replace(co_flags=...)`, make a coroutine too). -/
def genKindOfFlags (flags : Nat) : GenKind :=
  let coroFlags := flags &&& (coGenerator ||| coCoroutine ||| coAsyncGenerator)
  if coroFlags == coGenerator then .gen
  else if coroFlags == coAsyncGenerator then .asyncGen
  else .coro

/-- The first loop of `_PyCoro_ComputeOrigin` (`Objects/genobject.c:1544-1549`) over the frames
`current_frame`, `_PyFrame_GetFirstComplete(frame->previous)`, ... (`frames`, the complete frames of
the chain in order): count up to `origin_depth` of them. -/
def crOriginCount (originDepth : Nat) : List Frame → Nat → Nat
  | [], frameCount => frameCount
  | _ :: rest, frameCount =>
    if frameCount < originDepth then crOriginCount originDepth rest (frameCount + 1) else frameCount

/-- The second loop (`:1555-1567`): one `(code, lasti)` for each of the first `frame_count` frames. -/
def crOriginCollect (frameCount : Nat) : List Frame → Nat → List (Nat × Nat)
  | [], _ => []
  | f :: rest, i => if i < frameCount then (f.code, f.instrPtr) :: crOriginCollect frameCount rest (i + 1) else []

/-- `_PyFrame_GetFirstComplete` applied along `previous` (`Include/internal/pycore_interpframe.h:270-277`):
the complete frames of a chain, in order. -/
def completeFrames (P : Program) (frames : List Frame) : List Frame :=
  frames.filter fun f => !frameIncomplete P f

/-- `_PyCoro_ComputeOrigin(origin_depth, _PyFrame_GetFirstComplete(frame->previous))`
(`Objects/genobject.c:1150-1154`, `:1540-1570`) for the chain `prev` below the current frame. The
`PyTuple_New` and `Py_BuildValue` allocation failures are not modelled. -/
def computeCrOrigin (P : Program) (originDepth : Nat) (prev : List Frame) : List (Nat × Nat) :=
  let frames := completeFrames P prev
  crOriginCollect (crOriginCount originDepth frames 0) frames 0

/-- `cr_origin_or_finalizer` as `_Py_MakeCoro` leaves it (`:1122-1160`): NULL for a generator and an
async generator (`ag_origin_or_finalizer = NULL`), NULL for a coroutine when
`coroutine_origin_tracking_depth` is 0, else the computed origin. -/
def makeCoroOrigin (P : Program) (kind : GenKind) (originDepth : Nat) (prev : List Frame) :
    Option (List (Nat × Nat)) :=
  match kind with
  | .coro => if originDepth == 0 then none else some (computeCrOrigin P originDepth prev)
  | _ => none

/-- `:5839`. -/
def RETURN_GENERATOR (e : Env) : M Unit := do
  let s ← (get : M St)
  let f := s.regs.frame
  let (gen) ← BM.lift do
    let func ← (getFunc f.funcobj : RM _)
    let co ← getCode e.P
    let kind := genKindOfFlags co.flags
    let origin := makeCoroOrigin e.P kind s.regs.rt.coroOriginDepth s.regs.prev
    let gv ← (alloc (.gen { kind := kind, name := func.name, qualname := func.qualname,
                            origin := origin }) : RM Val)
    match gv with
    | .ref a =>
      let gf := { f with instrPtr := f.instrPtr + 1, owner := .generator a, stack := s.stack }
      (setObj a (.gen { kind := kind, frame := gf, frameState := 0,
                        name := func.name, qualname := func.qualname, origin := origin }) : RM Unit)
      pure gv
    | _ => fault "alloc"
  BM.lift (leaveRecursivePy : RM Unit)
  popToPrevious
  BM.lift do loadIp (← getFrame).returnOffset
  pushAll [gen]

/-- `:5863`. -/
def BUILD_SLICE (e : Env) : M Unit := stk e.oparg 1 fun args => do
  let start := args.getD 0 .null
  let stop := args.getD 1 .null
  let step := if e.oparg == 3 then args.getD 2 .null else .none
  pure [← (alloc (.slice start stop step) : RM Val)]
/-- `:5873`. -/
def CONVERT_VALUE (e : Env) : M Unit := stk 1 1 fun
  | [v] => do
    match e.oparg with
    | 1 => pure [← e.om.str e.ctx v]
    | 2 => pure [← e.om.repr e.ctx v]
    | 3 => pure [← e.om.ascii e.ctx v]
    | _ => fault "bad conversion"
  | _ => fault "arity"
/-- `:5883`. -/
def FORMAT_SIMPLE (e : Env) : M Unit := stk 1 1 fun
  | [.str s] => pure [.str s]
  | [v] => do pure [← e.om.format e.ctx v .null]
  | _ => fault "arity"
/-- `:5899`. -/
def FORMAT_WITH_SPEC (e : Env) : M Unit := stk 2 1 fun
  | [v, f] => do pure [← e.om.format e.ctx v f]
  | _ => fault "arity"
/-- `:5906`. -/
def COPY (e : Env) : M Unit := stk e.oparg (e.oparg + 1) fun ins => pure (ins ++ [ins.headD .null])
/-- `:5910`. -/
def _SPECIALIZE_BINARY_OP : M Unit := pure ()
/-- `:5924`: `(lhs, rhs -- res, l, r)`, `ERROR_NO_POP` on failure. The `POP_TOP + POP_TOP` of the
macro are folded into the `stkK`, since popping has no effect without a finalizer model. -/
def _BINARY_OP (e : Env) : M Unit := stkK 2 1 fun
  | [l, r] => do pure [← e.om.binaryOp e.ctx e.oparg l r]
  | _ => fault "arity"
/-- `:5940`. -/
def BINARY_OP (e : Env) : M Unit := do _SPECIALIZE_BINARY_OP; _BINARY_OP e
/-- `:5942`. -/
def SWAP (e : Env) : M Unit := stk e.oparg e.oparg fun
  | [] => fault "SWAP 0"
  | b :: rest => pure (rest.getLastD b :: rest.dropLast ++ [b])

/-- Lines 5132-5192: without a registered tool every instrumented jump is the
plain one. -/
def INSTRUMENTED_JUMP_FORWARD (e : Env) : M Unit := JUMP_FORWARD e
/-- `:5996`. -/
def _MONITOR_JUMP_BACKWARD (e : Env) : M Unit := JUMP_BACKWARD_NO_INTERRUPT e
/-- `:6000`. -/
def INSTRUMENTED_NOT_TAKEN : M Unit := NOP
/-- `:6005`. -/
def INSTRUMENTED_JUMP_BACKWARD (e : Env) : M Unit := do _CHECK_PERIODIC; _MONITOR_JUMP_BACKWARD e
/-- `:6010`. -/
def INSTRUMENTED_POP_JUMP_IF_TRUE (e : Env) : M Unit := POP_JUMP_IF_TRUE e
/-- `:6020`. -/
def INSTRUMENTED_POP_JUMP_IF_FALSE (e : Env) : M Unit := POP_JUMP_IF_FALSE e
/-- `:6030`. -/
def INSTRUMENTED_POP_JUMP_IF_NONE (e : Env) : M Unit := POP_JUMP_IF_NONE e
/-- `:6042`. -/
def INSTRUMENTED_POP_JUMP_IF_NOT_NONE (e : Env) : M Unit := POP_JUMP_IF_NOT_NONE e

end PyLean.Bytecode.Uop
