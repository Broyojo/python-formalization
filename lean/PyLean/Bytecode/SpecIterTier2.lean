import PyLean.Bytecode.SpecForIter
import PyLean.Bytecode.SpecMisc
import PyLean.Bytecode.SpecGen
import PyLean.Bytecode.SpecCall
import PyLean.Bytecode.Props

/-!
The iteration uops of `Python/bytecodes.c` that the 3.15.2 rows still lacked: `FOR_ITER_VIRTUAL`
and `SEND_VIRTUAL` (tier 1), the tier-2 replacements the trace translator puts in their place
(`_FOR_ITER_TIER_TWO`, `_FOR_ITER_VIRTUAL_TIER_TWO`, `_SEND_VIRTUAL_TIER_TWO`,
`_GUARD_NOT_EXHAUSTED_*`, `_ITER_NEXT_LIST_TIER_TWO`), the uops the optimizer adds
(`_GET_ITER_TRAD`, `_GUARD_TYPE_ITER`, `_ITER_NEXT_INLINE`), and `FOR_ITER_GEN`.

How a tier-2 uop leaves a trace. `EXIT_IF(true)` leaves with the stack as the uop found it, and
the side exit (`_EXIT_TRACE`, `:6145-6163`, to a cold exit, `_COLD_EXIT`, `:6263-6304`) resumes
tier 1 at code unit `exit->target` of the frame's bytecode (`GOTO_TIER_ONE(target)`). The
translator (`_PyJit_translate_single_bytecode_to_trace`, `Python/optimizer.c:729-734`) gives every
uop of an instruction the instruction's own offset as its target, so an exit there restarts that instruction
from the state before it: the model's `.deopt`, which dispatch (`withDeopt`) answers by running the
generic form. Two kinds of uop get another target:

* the `OPARG_REPLACED` uops listed in `is_for_iter_test` (`Python/optimizer.c:507-514`:
  `_GUARD_NOT_EXHAUSTED_RANGE`, `_LIST`, `_TUPLE`, `_FOR_ITER_TIER_TWO`, `_ITER_NEXT_INLINE`)
  get `target = jump_target + 1` (`:994-1022`, the assignment at `:1018-1020`), the code unit after the `END_FOR` the loop
  jumps to, where `next_inst + orig_oparg + extended_arg` is `jump_target`: for an instruction
  with at most one `EXTENDED_ARG` that is `next_instr + oparg + 1`, the place tier-1 `FOR_ITER`'s
  `JUMPBY(oparg + 1)` reaches. `traceExit target` below is that exit.
* `_ITER_NEXT_INLINE` is added by the optimizer (`Python/optimizer_bytecodes.c:1474`) and inherits
  the target of the `_FOR_ITER_TIER_TWO` it follows; `_GUARD_TYPE_ITER` takes the target of the
  `_RECORD_NOS_TYPE` before it (`:1468-1472`), the `FOR_ITER` instruction itself.

`_FOR_ITER_VIRTUAL_TIER_TWO` and `_SEND_VIRTUAL_TIER_TWO` are `OPARG_REPLACED` but not in
`is_for_iter_test`, so their target stays the instruction, although the comment in
`_FOR_ITER_VIRTUAL_TIER_TWO` (`:3906`) says the translator sets it past `END_FOR`: the exhausted
case exits to `FOR_ITER`/`SEND`, which reads the same exhausted slot again and jumps. The read is
`_tp_iteritem` on an exact list, tuple, str or bytes at the same index with nothing run in
between, so the second answer is the first, and only the place of the jump moves.

None of the tier-2 uops can run on the pod's interpreter (built without
`--enable-experimental-jit`, so `_Py_TIER2` is undefined and no trace is ever built); each theorem
ties the uop to the tier-1 behaviour the trace stands for, which the difftest covers.
-/

namespace PyLean.Bytecode.Uop

open PyLean.Bytecode

/-- The side exit of a uop whose exit target is the code unit `target` of the frame's bytecode:
the trace is left with the stack as it is and tier 1 resumes at `target` (`_EXIT_TRACE`,
`Python/bytecodes.c:6145-6163`, then `_COLD_EXIT`, `:6263-6304`, `GOTO_TIER_ONE(target)`). A cold
exit that starts recording a new trace (`GOTO_TIER_ONE_CONTINUE_TRACING(target)`, `:6299`) also
resumes at `target`; recording does not change what tier 1 computes. -/
def traceExit {α : Type} (target : Nat) : M α := do
  BM.lift (setNext target)
  throw .dispatch

/-- The exit target the translator gives the `is_for_iter_test` uops of a `FOR_ITER` whose
`next_instr` is `next` (`Python/optimizer.c:1007-1021`): `jump_target + 1`, the code unit after
the `END_FOR` (for an instruction with at most one `EXTENDED_ARG`). -/
def forIterExitTarget (next oparg : Nat) : Nat := next + oparg + 1

/-- `:3776-3782`: `(iterable -- iter, index_or_null)`. `PyObject_GetIter` of the iterable, which
is then closed; `ERROR_IF(iter_o == NULL)` leaves with the iterable popped; on success the
iterator with `NULL` above it. -/
def _GET_ITER_TRAD (e : Env) : M Unit := stk 1 2 fun
  | [o] => do pure [← e.om.getIter e.ctx o, .null]
  | _ => fault "arity"

/-- `:3825-3836`: `_PyForIter_VirtualIteratorNext` as in `_FOR_ITER`; an error leaves through
`ERROR_NO_POP` with both slots kept; the end of the iteration is `EXIT_IF(true)` (`:3833`) to the
uop's target instead of `JUMPBY(oparg + 1)`. -/
def _FOR_ITER_TIER_TWO (e : Env) (target : Nat) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, index] =>
    match ← BM.lift ((virtualNext e iter index : RM _) : BM _) with
    | some (v, index') =>
      let _ ← popN 1
      pushAll [index', v]
    | none => traceExit target
  | _ => fault "arity"

/-- `:3838-3841`: `EXIT_IF(Py_TYPE(iter_o) != (PyTypeObject *)expected_type)`. Its target is the
`FOR_ITER` instruction (`Python/optimizer_bytecodes.c:1468-1472`), so the exit is `.deopt`. -/
def _GUARD_TYPE_ITER (expected : Val) : M Unit := guardTop 2 fun
  | [it, _] => do return (← (typeOf it : RM Val)) != expected
  | _ => fault "arity"

/-- `:3846-3856`: the item of `iternext_v(iter)`, or `none` when it returned `NULL` with nothing
set or with a `StopIteration` (cleared after `_PyEval_MonitorRaise`, which does nothing without a
monitoring tool); any other exception propagates. -/
def iterStepWith (fn : Val → RM (Option Val)) (it : Val) : RM (Option Val) :=
  tryExc (fn it) fun exc => do
    if ← givenMatches exc 8 (.cls "StopIteration") then pure none else throw (.exc exc)

/-- `:3843-3861`: `(iter, null_or_index -- iter, null_or_index, next)`. `iternext_fn` is the
`tp_iternext` the optimizer read from the iterator's type when it built the trace
(`Python/optimizer_bytecodes.c:1463-1474`); `ERROR_NO_POP` on an error, `EXIT_IF(true)` (`:3857`)
to the target past `END_FOR` at the end, and the item pushed otherwise. The index slot is not
touched. -/
def _ITER_NEXT_INLINE (fn : Val → RM (Option Val)) (target : Nat) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, _] =>
    match ← BM.lift ((iterStepWith fn iter : RM _) : BM _) with
    | some v => pushAll [v]
    | none => traceExit target
  | _ => fault "arity"

/-- `:3863-3866`: `EXIT_IF(Py_TYPE(iter_o)->_tp_iteritem == NULL)`. -/
def _GUARD_NOS_ITER_VIRTUAL : M Unit := guardTop 2 fun
  | [it, _] => do return !(← (hasIterItem it : RM Bool))
  | _ => fault "arity"

/-- `:3895-3911`: `_FOR_ITER_VIRTUAL` with the end of the sequence an `EXIT_IF(true)` (`:3907`)
whose target is the instruction (see the module docstring): `.deopt`. -/
def _FOR_ITER_VIRTUAL_TIER_TWO : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, .tagged i] =>
    match ← BM.lift ((iterItem iter i : RM _) : BM _) with
    | some (v, i') =>
      let _ ← popN 1
      pushAll [.tagged i', v]
    | none => throw .deopt
  | _ => fault "FOR_ITER_VIRTUAL without a tagged index"

/-- `:1777-1793`: `_SEND_VIRTUAL` with the end of the sequence an `EXIT_IF(true)` (`:1788`)
whose target is the `SEND` instruction: `.deopt`. `CALL_TP_ITERITEM_NO_ESCAPE` is the same
`_tp_iteritem` call. -/
def _SEND_VIRTUAL_TIER_TWO : M Unit := do
  let ins ← peekN 3
  match ins with
  | [iter, .tagged i, _] =>
    match ← BM.lift ((iterItem iter i : RM _) : BM _) with
    | none => throw .deopt
    | some (item, i') =>
      let _ ← popN 2
      pushAll [.tagged i', item]
  | _ => fault "SEND_VIRTUAL without a tagged index"

/-- `:3956-3962` and `:4032-4036` (the build is not free-threaded):
`EXIT_IF((size_t)index >= (size_t)Py_SIZE(seq))`, to the target past `END_FOR`. -/
def guardNotExhaustedSeq (target : Nat) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [iter, index] =>
    let items ← BM.lift (seqItems iter)
    let i ← BM.lift (taggedIndex index)
    if items.size ≤ i then traceExit target
  | _ => fault "arity"

/-- `:3956-3962`. -/
def _GUARD_NOT_EXHAUSTED_LIST (target : Nat) : M Unit := guardNotExhaustedSeq target
/-- `:4032-4036`. -/
def _GUARD_NOT_EXHAUSTED_TUPLE (target : Nat) : M Unit := guardNotExhaustedSeq target

/-- `:3988-4004` (not free-threaded): `assert(index < PyList_GET_SIZE(list_o))`, the item at the
index and the index plus one. -/
def _ITER_NEXT_LIST_TIER_TWO : M Unit := stk 2 3 fun
  | [iter, index] => do
    let items ← seqItems iter
    let i ← taggedIndex index
    match items[i]? with
    | some v => pure [iter, .tagged (i + 1), v]
    | none => fault "_ITER_NEXT_LIST_TIER_TWO past the end"
  | _ => fault "arity"

/-- `:4076-4080`: `EXIT_IF(r->len <= 0)`, to the target past `END_FOR`. -/
def _GUARD_NOT_EXHAUSTED_RANGE (target : Nat) : M Unit := do
  let ins ← peekN 2
  match ins with
  | [.ref a, _] =>
    match ← BM.lift ((getObj a : RM Obj) : BM Obj) with
    | .rangeIter _ _ len => if len ≤ 0 then traceExit target
    | _ => fault "not a range iterator"
  | _ => fault "not a range iterator"

end PyLean.Bytecode.Uop

namespace PyLean.Bytecode

open Uop

/-! ## `_GET_ITER_TRAD` -/

/-- `_GET_ITER_TRAD` (`Python/bytecodes.c:3776-3782`, tier 2), for every object model and value:
`PyObject_GetIter`'s iterator replaces the iterable with `NULL` above it, and its exception
propagates with the iterable popped. The optimizer puts it in place of `_GET_ITER` only for a type
with no `_tp_iteritem`, a `tp_iter` that is set and not `PyObject_SelfIter`, and
`Py_TPFLAGS_IMMUTABLETYPE` (`Python/optimizer_bytecodes.c:1427-1440`); a coroutine has no
`tp_iter`, so it is never one. On every such live value it gives what `_GET_ITER` gives, for every
oparg. -/
def GetIterTradRules : Prop := ∀ (e : Env) (regs : Regs) (v : Val) (rest : List Val),
  (∀ it rt, e.om.getIter e.ctx v regs.rt = .ok it rt →
    _GET_ITER_TRAD e ⟨regs, v :: rest⟩ = .ok () ⟨{ regs with rt := rt }, .null :: it :: rest⟩) ∧
  (∀ x rt, e.om.getIter e.ctx v regs.rt = .error x rt →
    _GET_ITER_TRAD e ⟨regs, v :: rest⟩ = .error x ⟨{ regs with rt := rt }, rest⟩) ∧
  (∀ c : Code, e.P[regs.frame.code]? = some c → Live regs.rt v → ¬ IterItemType regs.rt v →
    isSelfIter v regs.rt = .ok false regs.rt → ¬ IsCoro regs.rt v →
    _GET_ITER_TRAD e ⟨regs, v :: rest⟩ = _GET_ITER e ⟨regs, v :: rest⟩)

theorem getIterTradRules_proven : GetIterTradRules := by
  intro e regs v rest
  refine ⟨fun it rt h => ?_, fun x rt h => ?_, fun c hc hl hni hs hnc => ?_⟩
  · bc_simp [_GET_ITER_TRAD, h]
  · bc_simp [_GET_ITER_TRAD, h]
  · have hcode : getCode e.P regs = .ok c regs := by simp [getCode, hc]
    have hi := hasIterItem_false regs.rt v hl hni
    obtain ⟨k, hk, hk'⟩ := genKindOf_notCoro regs.rt v hl hnc
    have hb : (k == some GenKind.coro) = false := by simpa using hk'
    cases hg : e.om.getIter e.ctx v regs.rt with
    | ok it rt =>
      by_cases hz : fixupGetIter e.oparg c.flags = 0
      · have h0' : (fixupGetIter e.oparg c.flags != 0) = false := by simp [hz]
        bc_simp [_GET_ITER_TRAD, _GET_ITER, getIterStack, hcode, hi, hs, h0', hg]
      · have h0' : (fixupGetIter e.oparg c.flags != 0) = true := by simpa using hz
        bc_simp [_GET_ITER_TRAD, _GET_ITER, getIterStack, hcode, hi, hs, h0', hk, hb, hk', hg]
    | error x rt =>
      by_cases hz : fixupGetIter e.oparg c.flags = 0
      · have h0' : (fixupGetIter e.oparg c.flags != 0) = false := by simp [hz]
        bc_simp [_GET_ITER_TRAD, _GET_ITER, getIterStack, hcode, hi, hs, h0', hg]
      · have h0' : (fixupGetIter e.oparg c.flags != 0) = true := by simpa using hz
        bc_simp [_GET_ITER_TRAD, _GET_ITER, getIterStack, hcode, hi, hs, h0', hk, hb, hk', hg]

/-! ## `_FOR_ITER_TIER_TWO`, `_GUARD_TYPE_ITER`, `_ITER_NEXT_INLINE` -/

/-- `_FOR_ITER_TIER_TWO` (`Python/bytecodes.c:3825-3836`, tier 2), with the exit target the
translator gives it (the code unit after `END_FOR`, `forIterExitTarget`), is `_FOR_ITER` on every
state and for every object model: the same `_PyForIter_VirtualIteratorNext` call, the item pushed
with the new index, an error kept on the stack, and at the end the exit resumes tier 1 exactly
where `JUMPBY(oparg + 1)` goes, with both slots left for `POP_ITER`. -/
def ForIterTierTwo : Prop := ∀ (e : Env) (s : St),
  _FOR_ITER_TIER_TWO e (forIterExitTarget s.regs.next e.oparg) s = _FOR_ITER e s

theorem forIterTierTwo_proven : ForIterTierTwo := by
  intro e s
  obtain ⟨regs, stack⟩ := s
  match stack with
  | [] => bc_simp [_FOR_ITER_TIER_TWO, _FOR_ITER]
  | [_] => bc_simp [_FOR_ITER_TIER_TWO, _FOR_ITER]
  | index :: iter :: rest =>
    cases h : virtualNext e iter index regs.rt with
    | ok r rt =>
      cases r with
      | none =>
        have ht : ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat = forIterExitTarget regs.next e.oparg := by
          simp [forIterExitTarget]; omega
        bc_simp [_FOR_ITER_TIER_TWO, _FOR_ITER, h, traceExit, setNext, jumpBy, ht]
      | some p => obtain ⟨v, i'⟩ := p; bc_simp [_FOR_ITER_TIER_TWO, _FOR_ITER, h]
    | error x rt => bc_simp [_FOR_ITER_TIER_TWO, _FOR_ITER, h]

/-- What `GET_ITER` leaves under an iterator object: `NULL` in the index slot. -/
abbrev NullSlot (s : St) : Prop := ∃ it rest, s.stack = .null :: it :: rest

/-- `_ITER_NEXT_INLINE fn` and `_GUARD_TYPE_ITER T` (`Python/bytecodes.c:3838-3861`, tier 2). The
optimizer replaces `_FOR_ITER_TIER_TWO` by `_ITER_NEXT_INLINE` when the iterator's type `T` has a
C `tp_iternext` (not `slot_tp_iternext`) and is not a generator, with `fn` that type's
`tp_iternext`, watching the type so that a change to it invalidates the trace; when `T` is only
the probable type it puts `_GUARD_TYPE_ITER T` first (`Python/optimizer_bytecodes.c:1456-1477`).
For every object model and every stack `GET_ITER` leaves under an iterator object (`NULL` in the
slot): `_ITER_NEXT_INLINE fn`, with `fn` the iterator's `tp_iternext` and the exit target past
`END_FOR`, gives exactly what `FOR_ITER` gives (the item pushed with the slot unchanged,
`StopIteration` or a bare `NULL` ending the loop past `END_FOR` with both slots kept, any other
exception propagating with them kept, `ERROR_NO_POP`); `_GUARD_TYPE_ITER T` passes changing nothing
when the iterator's type is `T` and otherwise exits with the state unchanged, so that dispatch runs
`FOR_ITER`; and the pair is `FOR_ITER` either way. -/
def IterNextInlineRules : Prop := ∀ (e : Env) (regs : Regs) (it : Val) (rest : List Val) (T T' : Val)
    (fn : Val → RM (Option Val)),
  typeOf it regs.rt = .ok T' regs.rt → fn it = e.om.iterNext e.ctx it →
  _ITER_NEXT_INLINE fn (forIterExitTarget regs.next e.oparg) ⟨regs, .null :: it :: rest⟩ =
    FOR_ITER e ⟨regs, .null :: it :: rest⟩ ∧
  (T' = T →
    _GUARD_TYPE_ITER T ⟨regs, .null :: it :: rest⟩ = .ok () ⟨regs, .null :: it :: rest⟩ ∧
    (do _GUARD_TYPE_ITER T; _ITER_NEXT_INLINE fn (forIterExitTarget regs.next e.oparg))
        ⟨regs, .null :: it :: rest⟩ = FOR_ITER e ⟨regs, .null :: it :: rest⟩) ∧
  (T' ≠ T →
    _GUARD_TYPE_ITER T ⟨regs, .null :: it :: rest⟩ = .error .deopt ⟨regs, .null :: it :: rest⟩ ∧
    withDeopt (do _GUARD_TYPE_ITER T; _ITER_NEXT_INLINE fn (forIterExitTarget regs.next e.oparg))
        (FOR_ITER e) ⟨regs, .null :: it :: rest⟩ = FOR_ITER e ⟨regs, .null :: it :: rest⟩)

theorem iterNextInlineRules_proven : IterNextInlineRules := by
  intro e regs it rest T T' fn hty hfn
  have hstep : iterStepWith fn it = iterStep e it := by simp [iterStepWith, iterStep, hfn]
  have hin : _ITER_NEXT_INLINE fn (forIterExitTarget regs.next e.oparg) ⟨regs, .null :: it :: rest⟩ =
      FOR_ITER e ⟨regs, .null :: it :: rest⟩ := by
    cases h : iterStep e it regs.rt with
    | ok r rt =>
      cases r with
      | none =>
        have ht : ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat = forIterExitTarget regs.next e.oparg := by
          simp [forIterExitTarget]; omega
        bc_simp [_ITER_NEXT_INLINE, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, virtualNext, hstep, h,
          traceExit, setNext, jumpBy, ht]
      | some v => bc_simp [_ITER_NEXT_INLINE, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, virtualNext, hstep, h]
    | error x rt =>
      bc_simp [_ITER_NEXT_INLINE, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, virtualNext, hstep, h]
  refine ⟨hin, fun hT => ?_, fun hT => ?_⟩
  · subst hT
    have hg : _GUARD_TYPE_ITER T' ⟨regs, .null :: it :: rest⟩ = .ok () ⟨regs, .null :: it :: rest⟩ := by
      bc_simp [_GUARD_TYPE_ITER, hty]
    exact ⟨hg, by simp only [bind, EStateM.bind, hg]; exact hin⟩
  · have hne : (T' != T) = true := by simpa using hT
    have hg : _GUARD_TYPE_ITER T ⟨regs, .null :: it :: rest⟩ = .error .deopt ⟨regs, .null :: it :: rest⟩ := by
      bc_simp [_GUARD_TYPE_ITER, hty, hne]
    refine ⟨hg, withDeopt_of (s' := ⟨regs, .null :: it :: rest⟩) ?_⟩
    simp only [bind, EStateM.bind, hg]

/-! ## `_GUARD_NOS_ITER_VIRTUAL` -/

/-- `_GUARD_NOS_ITER_VIRTUAL` (`Python/bytecodes.c:3863-3866`): for every live value under the
top, it exits with the stack unchanged exactly when that value's type has no `_tp_iteritem` (it is
not an exact list, tuple, str or bytes; a subclass of one has none), and passes changing nothing
otherwise. -/
def GuardNosIterVirtual : Prop := ∀ (regs : Regs) (it x : Val) (rest : List Val), Live regs.rt it →
  (IterItemType regs.rt it → _GUARD_NOS_ITER_VIRTUAL ⟨regs, x :: it :: rest⟩ = .ok () ⟨regs, x :: it :: rest⟩) ∧
  (¬ IterItemType regs.rt it →
    _GUARD_NOS_ITER_VIRTUAL ⟨regs, x :: it :: rest⟩ = .error .deopt ⟨regs, x :: it :: rest⟩)

theorem guardNosIterVirtual_proven : GuardNosIterVirtual := by
  intro regs it x rest hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hi := hasIterItem_true regs.rt it h
    bc_simp [_GUARD_NOS_ITER_VIRTUAL, hi]
  · have hi := hasIterItem_false regs.rt it hl h
    bc_simp [_GUARD_NOS_ITER_VIRTUAL, hi]

/-! ## `FOR_ITER_VIRTUAL` and `_FOR_ITER_VIRTUAL_TIER_TWO` -/

/-- What `FOR_ITER_VIRTUAL` (`Python/bytecodes.c:3890-3893`: `_GUARD_TOS_NOT_NULL`, `:3868-3870`,
+ `_FOR_ITER_VIRTUAL`, `:3872-3888`) does, stated of a candidate body `fv` itself and not through
dispatch, for every object model on the two forms `GET_ITER` leaves in the index slot:
* with a tagged index `i` it does not exit: when `_tp_iteritem(iter, i)` (read afresh, so a list
  that grew or shrank is seen as it is now) gives an item and the next index, the item is pushed and
  the next index tagged in the slot; when it gives none, the body jumps by `oparg + 1` (past
  `END_FOR`) with both slots kept for `POP_ITER`; and it gives what `FOR_ITER` gives;
* with `NULL` in the slot (an iterator object) it exits with the state unchanged.
`ForIterVirtualBody FOR_ITER_VIRTUAL` is the claim about the model; `forIterVirtual_alwaysExit_rejected`
shows a body that always exits fails it. The negative index of `_tp_iteritem` (`ERROR_NO_POP`,
`:3879-3881`) comes only from `unicode_iteritem` failing to allocate the one-character string, a
`MemoryError` the model does not have. -/
def ForIterVirtualBody (fv : Env → M Unit) : Prop := ∀ (e : Env) (regs : Regs) (it : Val) (rest : List Val),
  (∀ i item i' rt, iterItem it i regs.rt = .ok (some (item, i')) rt →
    fv e ⟨regs, .tagged i :: it :: rest⟩ = .ok () ⟨{ regs with rt := rt }, item :: .tagged i' :: it :: rest⟩) ∧
  (∀ i rt, iterItem it i regs.rt = .ok none rt →
    fv e ⟨regs, .tagged i :: it :: rest⟩ =
      .error .dispatch ⟨{ regs with rt := rt, next := ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat },
        .tagged i :: it :: rest⟩) ∧
  (∀ i, fv e ⟨regs, .tagged i :: it :: rest⟩ = FOR_ITER e ⟨regs, .tagged i :: it :: rest⟩) ∧
  fv e ⟨regs, .null :: it :: rest⟩ = .error .deopt ⟨regs, .null :: it :: rest⟩

/-- `FOR_ITER_VIRTUAL` (`Python/bytecodes.c:3868-3893`) and its tier-2 form
`_FOR_ITER_VIRTUAL_TIER_TWO` (`:3895-3911`), for every object model:
* the body itself has the behaviour `ForIterVirtualBody` states (no exit with a tagged index: the
  item and the next index pushed, or the jump past `END_FOR`; an exit with `NULL`);
* `_GUARD_TOS_NOT_NULL` passes unchanged on a tagged index and exits unchanged on `NULL`, and
  dispatch then runs `FOR_ITER`;
* `_FOR_ITER_VIRTUAL_TIER_TWO` with a tagged index pushes the same item and index as
  `FOR_ITER`, and at the end exits to the instruction with the state unchanged, so that `FOR_ITER`
  there gives the same jump. -/
def ForIterVirtualRules : Prop := ForIterVirtualBody FOR_ITER_VIRTUAL ∧
  ∀ (e : Env) (regs : Regs) (it : Val) (rest : List Val),
  (∀ i, _GUARD_TOS_NOT_NULL ⟨regs, .tagged i :: it :: rest⟩ = .ok () ⟨regs, .tagged i :: it :: rest⟩) ∧
  (_GUARD_TOS_NOT_NULL ⟨regs, .null :: it :: rest⟩ = .error .deopt ⟨regs, .null :: it :: rest⟩ ∧
    execOp e .FOR_ITER_VIRTUAL ⟨regs, .null :: it :: rest⟩ = FOR_ITER e ⟨regs, .null :: it :: rest⟩) ∧
  (∀ i rt, iterItem it i regs.rt = .ok none rt →
    _FOR_ITER_VIRTUAL_TIER_TWO ⟨regs, .tagged i :: it :: rest⟩ = .error .deopt ⟨{ regs with rt := rt }, .tagged i :: it :: rest⟩) ∧
  (∀ i, (∀ rt, iterItem it i regs.rt ≠ .ok none rt) →
    _FOR_ITER_VIRTUAL_TIER_TWO ⟨regs, .tagged i :: it :: rest⟩ = FOR_ITER e ⟨regs, .tagged i :: it :: rest⟩) ∧
  (∀ i, iterItem it i regs.rt = .ok none regs.rt →
    withDeopt _FOR_ITER_VIRTUAL_TIER_TWO (FOR_ITER e) ⟨regs, .tagged i :: it :: rest⟩ =
      FOR_ITER e ⟨regs, .tagged i :: it :: rest⟩)

theorem forIterVirtualRules_proven : ForIterVirtualRules := by
  refine ⟨fun e regs it rest => ?_, fun e regs it rest => ?_⟩
  · refine ⟨fun i item i' rt h => ?_, fun i rt h => ?_, fun i => ?_, ?_⟩
    · bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL, _FOR_ITER_VIRTUAL, h]
    · bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL, _FOR_ITER_VIRTUAL, h, jumpBy]
    · cases h : iterItem it i regs.rt with
      | ok r rt =>
        cases r with
        | none =>
          bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL, _FOR_ITER_VIRTUAL, FOR_ITER, _SPECIALIZE_FOR_ITER,
            _FOR_ITER, virtualNext, h]
        | some p =>
          obtain ⟨v, i'⟩ := p
          bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL, _FOR_ITER_VIRTUAL, FOR_ITER, _SPECIALIZE_FOR_ITER,
            _FOR_ITER, virtualNext, h]
      | error x rt =>
        bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL, _FOR_ITER_VIRTUAL, FOR_ITER, _SPECIALIZE_FOR_ITER,
          _FOR_ITER, virtualNext, h]
    · bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL]
  · refine ⟨fun i => ?_, ⟨?_, ?_⟩, fun i rt h => ?_, fun i hn => ?_, fun i h => ?_⟩
    · bc_simp [_GUARD_TOS_NOT_NULL]
    · bc_simp [_GUARD_TOS_NOT_NULL]
    · simp only [execOp]
      exact withDeopt_of (s' := ⟨regs, .null :: it :: rest⟩) (by bc_simp [FOR_ITER_VIRTUAL, _GUARD_TOS_NOT_NULL])
    · bc_simp [_FOR_ITER_VIRTUAL_TIER_TWO, h]
    · cases h : iterItem it i regs.rt with
      | ok r rt =>
        cases r with
        | none => exact absurd h (hn rt)
        | some p =>
          obtain ⟨v, i'⟩ := p
          bc_simp [_FOR_ITER_VIRTUAL_TIER_TWO, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, virtualNext, h]
      | error x rt =>
        bc_simp [_FOR_ITER_VIRTUAL_TIER_TWO, FOR_ITER, _SPECIALIZE_FOR_ITER, _FOR_ITER, virtualNext, h]
    · exact withDeopt_of (s' := ⟨regs, .tagged i :: it :: rest⟩) (by bc_simp [_FOR_ITER_VIRTUAL_TIER_TWO, h])

/-! ## `SEND_VIRTUAL` and `_SEND_VIRTUAL_TIER_TWO` -/

theorem resumableGen_iterItem (rt : Rt) (v : Val) (h : IterItemType rt v) (allowCoro : Bool) :
    resumableGen allowCoro v rt = .ok none rt := by
  rcases h with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨a, items, rfl, ho | ho⟩
  · simp [resumableGen, pure, EStateM.pure]
  · simp [resumableGen, pure, EStateM.pure]
  · simp [resumableGen, getObj, ho, bind, EStateM.bind, pure, EStateM.pure]
  · simp [resumableGen, getObj, ho, bind, EStateM.bind, pure, EStateM.pure]

/-- What `SEND_VIRTUAL` (`Python/bytecodes.c:1795-1799`: `_GUARD_TOS_IS_NONE`, `:1747-1749`, +
`_GUARD_NOS_NOT_NULL`, `:1753-1755`, + `_SEND_VIRTUAL`, `:1757-1775`) does, stated of a candidate
guard `g` (for `_GUARD_TOS_IS_NONE`) and body `sv` themselves and not through dispatch, for every
object model, on the stacks of a `yield from` whose receiver `GET_ITER` gave a tagged index:
* the guard passes with the state unchanged when the sent value is `None`, and exits with it
  unchanged otherwise;
* sending `None` over a tagged index `i` the body does not exit: when `_tp_iteritem(iter, i)` gives
  an item and the next index, the `None` is replaced by the item and the next index tagged in the
  slot; when it gives none, the body jumps by `oparg` (to `END_SEND`) with the `None` left as the
  value of the `yield from`; and on an exact list, tuple, str or bytes (the receivers with
  `_tp_iteritem`) it gives what `SEND` gives;
* sending anything but `None` the body exits with the state unchanged, and so it does with `NULL`
  in the slot.
`SendVirtualBody SEND_VIRTUAL _GUARD_TOS_IS_NONE` is the claim about the model;
`sendVirtual_alwaysExit_rejected` and `guardTosIsNone_alwaysExit_rejected` show that a body or a
guard that always exits fails it. The negative index of `_tp_iteritem` (`ERROR_NO_POP`,
`:1764-1766`) is `unicode_iteritem`'s `MemoryError`, which the model does not have. -/
def SendVirtualBody (sv : Env → M Unit) (g : M Unit) : Prop := ∀ (e : Env) (regs : Regs) (r v : Val) (rest : List Val),
  (∀ st, g ⟨regs, .none :: st⟩ = .ok () ⟨regs, .none :: st⟩) ∧
  (∀ st, v ≠ .none → g ⟨regs, v :: st⟩ = .error .deopt ⟨regs, v :: st⟩) ∧
  (∀ i item i' rt, iterItem r i regs.rt = .ok (some (item, i')) rt →
    sv e ⟨regs, .none :: .tagged i :: r :: rest⟩ = .ok () ⟨{ regs with rt := rt }, item :: .tagged i' :: r :: rest⟩) ∧
  (∀ i rt, iterItem r i regs.rt = .ok none rt →
    sv e ⟨regs, .none :: .tagged i :: r :: rest⟩ =
      .error .dispatch ⟨{ regs with rt := rt, next := ((regs.next : Int) + (e.oparg : Int)).toNat },
        .none :: .tagged i :: r :: rest⟩) ∧
  (∀ i, IterItemType regs.rt r →
    sv e ⟨regs, .none :: .tagged i :: r :: rest⟩ = SEND e ⟨regs, .none :: .tagged i :: r :: rest⟩) ∧
  (∀ n, v ≠ .none → sv e ⟨regs, v :: n :: r :: rest⟩ = .error .deopt ⟨regs, v :: n :: r :: rest⟩) ∧
  sv e ⟨regs, .none :: .null :: r :: rest⟩ = .error .deopt ⟨regs, .none :: .null :: r :: rest⟩

/-- `SEND_VIRTUAL` (`Python/bytecodes.c:1747-1799`) and its tier-2 form `_SEND_VIRTUAL_TIER_TWO`
(`:1777-1793`), for every object model:
* the guard and the body themselves have the behaviour `SendVirtualBody` states (the guard passes
  on `None` and exits otherwise; no exit sending `None` over a tagged index: the item replaces the
  `None` with the next index tagged, or the jump by `oparg` with the `None` left; an exit on a
  non-`None` value or `NULL` in the slot);
* when it exits, sending anything but `None` or with `NULL` in the slot, dispatch runs `SEND`
  (which calls the receiver's `send` method);
* `_SEND_VIRTUAL_TIER_TWO` pushes the same item and index as `SEND`, and at the end exits
  (`EXIT_IF(true)`, `:1788`) to the `SEND` instruction with the state unchanged, which then jumps. -/
def SendVirtualRules : Prop := SendVirtualBody SEND_VIRTUAL _GUARD_TOS_IS_NONE ∧
  ∀ (e : Env) (regs : Regs) (r v : Val) (rest : List Val),
  (∀ n, v ≠ .none →
    execOp e .SEND_VIRTUAL ⟨regs, v :: n :: r :: rest⟩ = SEND e ⟨regs, v :: n :: r :: rest⟩) ∧
  (execOp e .SEND_VIRTUAL ⟨regs, .none :: .null :: r :: rest⟩ = SEND e ⟨regs, .none :: .null :: r :: rest⟩) ∧
  (∀ i rt, iterItem r i regs.rt = .ok none rt →
    _SEND_VIRTUAL_TIER_TWO ⟨regs, .none :: .tagged i :: r :: rest⟩ =
      .error .deopt ⟨{ regs with rt := rt }, .none :: .tagged i :: r :: rest⟩) ∧
  (∀ i, IterItemType regs.rt r → (∀ rt, iterItem r i regs.rt ≠ .ok none rt) →
    _SEND_VIRTUAL_TIER_TWO ⟨regs, .none :: .tagged i :: r :: rest⟩ = SEND e ⟨regs, .none :: .tagged i :: r :: rest⟩)

theorem sendVirtualRules_proven : SendVirtualRules := by
  refine ⟨fun e regs r v rest => ?_, fun e regs r v rest => ?_⟩
  · refine ⟨fun st => ?_, fun st hv => ?_, fun i item i' rt h => ?_, fun i rt h => ?_, fun i hit => ?_,
      fun n hv => ?_, ?_⟩
    · bc_simp [_GUARD_TOS_IS_NONE]
    · have hb : (v != .none) = true := by simpa using hv
      bc_simp [_GUARD_TOS_IS_NONE, hb]
    · bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL, _SEND_VIRTUAL, h]
    · bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL, _SEND_VIRTUAL, h, jumpBy]
    · have hres := resumableGen_iterItem regs.rt r hit true
      cases h : iterItem r i regs.rt with
      | ok x rt =>
        cases x with
        | none =>
          bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL, _SEND_VIRTUAL, SEND, _SPECIALIZE_SEND,
            _SEND, hres, virtualNext, h]
        | some p =>
          obtain ⟨item, i'⟩ := p
          bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL, _SEND_VIRTUAL, SEND, _SPECIALIZE_SEND,
            _SEND, hres, virtualNext, h]
      | error x rt =>
        bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL, _SEND_VIRTUAL, SEND, _SPECIALIZE_SEND,
          _SEND, hres, virtualNext, h]
    · have hb : (v != .none) = true := by simpa using hv
      bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, hb]
    · bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL]
  · refine ⟨fun n hv => ?_, ?_, fun i rt h => ?_, fun i hit hn => ?_⟩
    · have hb : (v != .none) = true := by simpa using hv
      simp only [execOp]
      exact withDeopt_of (s' := ⟨regs, v :: n :: r :: rest⟩) (by bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, hb])
    · simp only [execOp]
      exact withDeopt_of (s' := ⟨regs, .none :: .null :: r :: rest⟩)
        (by bc_simp [SEND_VIRTUAL, _GUARD_TOS_IS_NONE, _GUARD_NOS_NOT_NULL])
    · bc_simp [_SEND_VIRTUAL_TIER_TWO, h]
    · have hres := resumableGen_iterItem regs.rt r hit true
      cases h : iterItem r i regs.rt with
      | ok x rt =>
        cases x with
        | none => exact absurd h (hn rt)
        | some p =>
          obtain ⟨item, i'⟩ := p
          bc_simp [_SEND_VIRTUAL_TIER_TWO, SEND, _SPECIALIZE_SEND, _SEND, hres, virtualNext, h]
      | error x rt =>
        bc_simp [_SEND_VIRTUAL_TIER_TWO, SEND, _SPECIALIZE_SEND, _SEND, hres, virtualNext, h]

/-! ### Wrong bodies the two statements reject -/

/-- A one-item list at address 0, for the rejection witnesses below. -/
def oneItemRegs : Regs := { rt := { heap := #[.list #[.none]] } }

/-- Any environment: the rejections hold for every object model. -/
def virtualEnv : Env :=
  { P := #[{}, {}, {}], om := Proto.mkOM #[] 0, ctx := ⟨fun _ _ => throw .fuel⟩,
    opcode := .FOR_ITER_VIRTUAL, oparg := 0, this := 0 }

theorem iterItem_oneItem : iterItem (.ref 0) 0 oneItemRegs.rt = .ok (some (.none, 1)) oneItemRegs.rt := by
  simp [iterItem, oneItemRegs, getObj, bind, EStateM.bind, pure, EStateM.pure]

/-- A `FOR_ITER_VIRTUAL` body that always exits (`fun _ s => .error .deopt s`) fails
`ForIterVirtualBody`: on a one-item list with index 0 the body must push the item. -/
theorem forIterVirtual_alwaysExit_rejected :
    ¬ ForIterVirtualBody (fun _ s => .error .deopt s) := by
  intro h
  have := (h virtualEnv oneItemRegs (.ref 0) []).1 0 .none 1 oneItemRegs.rt iterItem_oneItem
  cases this

/-- A `SEND_VIRTUAL` body that always exits fails `SendVirtualBody`. -/
theorem sendVirtual_alwaysExit_rejected :
    ¬ SendVirtualBody (fun _ s => .error .deopt s) _GUARD_TOS_IS_NONE := by
  intro h
  have := (h virtualEnv oneItemRegs (.ref 0) .none []).2.2.1 0 .none 1 oneItemRegs.rt iterItem_oneItem
  cases this

/-- A `_GUARD_TOS_IS_NONE` that always exits fails `SendVirtualBody` (it must pass on `None`), and so
does one that never exits (it must exit on `True`). -/
theorem guardTosIsNone_alwaysExit_rejected :
    ¬ SendVirtualBody SEND_VIRTUAL (fun s => .error .deopt s) ∧
    ¬ SendVirtualBody SEND_VIRTUAL (fun s => .ok () s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (h virtualEnv oneItemRegs (.ref 0) .none []).1 []
    cases this
  · have := (h virtualEnv oneItemRegs (.ref 0) (.bool true) []).2.1 [] (by intro h; cases h)
    cases this

/-! ## `_GUARD_NOT_EXHAUSTED_*` and `_ITER_NEXT_LIST_TIER_TWO` -/

/-- The tier-2 forms of `FOR_ITER_LIST`, `FOR_ITER_TUPLE` and `FOR_ITER_RANGE`
(`Python/bytecodes.c:3956-3962`, `:3988-4004`, `:4032-4036`, `:4076-4080`): the translator replaces
`_ITER_JUMP_LIST`/`_TUPLE`/`_RANGE` by `_GUARD_NOT_EXHAUSTED_LIST`/`_TUPLE`/`_RANGE` and
`_ITER_NEXT_LIST` by `_ITER_NEXT_LIST_TIER_TWO` (`Python/optimizer.c:493-505`), and gives the
guards the exit target past `END_FOR`. With that target each guard is the jump uop it replaces on
every state: it passes changing nothing while the index is inside the sequence (the range has items
left), and at the end resumes tier 1 where `JUMPBY(oparg + 1)` goes, both slots left for
`POP_ITER` (tier 1 also writes `PyStackRef_TagInt(-1)` into the slot first, which `POP_ITER`
discards unread). `_ITER_NEXT_LIST_TIER_TWO`, on a list with a tagged index inside it (its
assert, which the guard before it establishes), pushes the item at the index and tags the next
index; so the trace's guard + next is `FOR_ITER_LIST`'s jump + next on every live stack. -/
def NotExhaustedRules : Prop := ∀ (e : Env) (s : St),
  _GUARD_NOT_EXHAUSTED_LIST (forIterExitTarget s.regs.next e.oparg) s = _ITER_JUMP_LIST e s ∧
  _GUARD_NOT_EXHAUSTED_TUPLE (forIterExitTarget s.regs.next e.oparg) s = _ITER_JUMP_TUPLE e s ∧
  _GUARD_NOT_EXHAUSTED_RANGE (forIterExitTarget s.regs.next e.oparg) s = _ITER_JUMP_RANGE e s ∧
  (∀ a items i rest, s.stack = .tagged i :: .ref a :: rest → s.regs.rt.heap[a]? = some (.list items) →
    ∀ h : i < items.size,
      _ITER_NEXT_LIST_TIER_TWO s = .ok () ⟨s.regs, items[i] :: .tagged (i + 1) :: .ref a :: rest⟩) ∧
  (do _GUARD_NOT_EXHAUSTED_LIST (forIterExitTarget s.regs.next e.oparg); _ITER_NEXT_LIST_TIER_TWO) s =
    (do _ITER_JUMP_LIST e; _ITER_NEXT_LIST) s

theorem seqItems_pres {v : Val} {r r' : Regs} {x : Array Val} (h : seqItems v r = .ok x r') : r = r' := by
  cases v with
  | ref a =>
    cases ho : r.rt.heap[a]? with
    | none =>
      simp [seqItems, getObj, ho, bind, EStateM.bind, RM.lift, liftM, monadLift, MonadLift.monadLift, fault,
        throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw] at h
    | some o =>
      cases o <;>
        simp [seqItems, getObj, ho, bind, EStateM.bind, RM.lift, liftM, monadLift, MonadLift.monadLift, fault,
          throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw, pure, EStateM.pure] at h <;>
        exact h.2
  | _ =>
    simp [seqItems, fault, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw] at h

theorem taggedIndex_pres {v : Val} {r r' : Regs} {i : Nat} (h : taggedIndex v r = .ok i r') : r = r' := by
  cases v <;>
    simp [taggedIndex, fault, throw, throwThe, MonadExcept.throw, EStateM.throw, MonadExceptOf.throw, pure,
      EStateM.pure] at h
  exact h.2

theorem guardNotExhaustedSeq_eq (e : Env) (s : St) :
    guardNotExhaustedSeq (forIterExitTarget s.regs.next e.oparg) s = iterJumpSeq e s := by
  obtain ⟨regs, stack⟩ := s
  match stack with
  | [] => bc_simp [guardNotExhaustedSeq, iterJumpSeq]
  | [_] => bc_simp [guardNotExhaustedSeq, iterJumpSeq]
  | index :: iter :: rest =>
    have ht : ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat = forIterExitTarget regs.next e.oparg := by
      simp [forIterExitTarget]; omega
    cases h1 : seqItems iter regs with
    | ok items r1 =>
      have hr1 := seqItems_pres h1; subst hr1
      cases h2 : taggedIndex index regs with
      | ok i r2 =>
        have hr2 := taggedIndex_pres h2; subst hr2
        by_cases hle : items.size ≤ i
        · bc_simp [guardNotExhaustedSeq, iterJumpSeq, h1, h2, hle, traceExit, setNext, jumpBy, ht]
        · bc_simp [guardNotExhaustedSeq, iterJumpSeq, h1, h2, hle]
      | error x r2 => bc_simp [guardNotExhaustedSeq, iterJumpSeq, h1, h2]
    | error x r1 => bc_simp [guardNotExhaustedSeq, iterJumpSeq, h1]

theorem notExhaustedRules_proven : NotExhaustedRules := by
  intro e s
  have hl := guardNotExhaustedSeq_eq e s
  refine ⟨hl, hl, ?_, fun a items i rest hs ha hi => ?_, ?_⟩
  · obtain ⟨regs, stack⟩ := s
    match stack with
    | [] => bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE]
    | [_] => bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE]
    | index :: iter :: rest =>
      have ht : ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat = forIterExitTarget regs.next e.oparg := by
        simp [forIterExitTarget]; omega
      cases iter with
      | ref a =>
        cases ho : regs.rt.heap[a]? with
        | none => bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE, ho]
        | some o =>
          cases o <;> try bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE, ho]
          rename_i start step len
          by_cases hle : len ≤ 0
          · bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE, ho, hle, traceExit, setNext, jumpBy, ht]
          · bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE, ho, hle]
      | _ => bc_simp [_GUARD_NOT_EXHAUSTED_RANGE, _ITER_JUMP_RANGE]
  · obtain ⟨regs, stack⟩ := s
    simp only at hs ha
    subst hs
    have hsi := seqItems_ok (regs := regs) ha (Or.inl rfl)
    have hget : items[i]? = some items[i] := by simp [hi]
    bc_simp [_ITER_NEXT_LIST_TIER_TWO, hsi, taggedIndex, hget]
  · obtain ⟨regs, stack⟩ := s
    match stack with
    | [] => bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq]
    | [_] => bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq]
    | index :: iter :: rest =>
      have ht : ((regs.next : Int) + ((e.oparg : Int) + 1)).toNat = forIterExitTarget regs.next e.oparg := by
        simp [forIterExitTarget]; omega
      cases h1 : seqItems iter regs with
      | error x r1 =>
        bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq, h1]
      | ok items r1 =>
        have hr1 := seqItems_pres h1; subst hr1
        cases h2 : taggedIndex index regs with
        | error x r2 =>
          bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq, h1, h2]
        | ok i r2 =>
          have hr2 := taggedIndex_pres h2; subst hr2
          by_cases hle : items.size ≤ i
          · bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq, h1, h2, hle,
              traceExit, setNext, jumpBy, ht]
          · have hlt : i < items.size := by omega
            have hget : items[i]? = some items[i] := by simp [hlt]
            bc_simp [_GUARD_NOT_EXHAUSTED_LIST, guardNotExhaustedSeq, _ITER_JUMP_LIST, iterJumpSeq, h1, h2, hle,
              _ITER_NEXT_LIST_TIER_TWO, _ITER_NEXT_LIST, iterNextSeq, hget, Array.getD_eq_getD_getElem?]

/-! ## `FOR_ITER_GEN` -/

/-- An object model whose `tp_iternext` on a generator enforces the recursion limit, as
`gen_iternext` does in CPython: it resumes the frame through `_PyEval_EvalFrame`, whose
`start_frame` calls `_Py_EnterRecursivePy` (`Python/bytecodes.c:6580`), so with the budget spent
it raises `RecursionError`. -/
def genRecOM : ObjModel :=
  { Proto.mkOM #[] 0 with
    iterNext := fun _ _ rt =>
      if rt.pyRecursionRemaining ≤ 0 then .error (.exc (.str "RecursionError")) rt else .ok none rt }

def forGenEnv : Env :=
  { P := #[{}, {}, {}], om := genRecOM, ctx := ⟨fun _ _ => throw .fuel⟩,
    opcode := .FOR_ITER_GEN, oparg := 0, this := 0 }

/-- `for x in g` on a suspended generator with the recursion budget spent. -/
def forGenSt : St :=
  { regs := { rt := { heap := #[.gen susp], pyRecursionRemaining := 0 } }, stack := [.null, .ref 0] }

/-- `FOR_ITER_GEN` (`Python/bytecodes.c:4103-4123`: `_CHECK_PEP_523` + `_FOR_ITER_GEN_FRAME` +
`_PUSH_FRAME`) steps as the generic `FOR_ITER` wherever the generic path's `tp_iternext` on a
generator enforces the recursion limit. It does not: `_FOR_ITER_GEN_FRAME` pushes `None` onto the
generator's frame, marks it `FRAME_EXECUTING` (`gen_try_set_executing`) and `_PUSH_FRAME` enters it
with no `_CHECK_RECURSION_REMAINING`, so on a resume the generic form stops with `RecursionError`
the specialized form proceeds. -/
def ForIterGenAgrees : Prop := ∀ (e : Env) (s : St),
  (∀ a g rt, rt.heap[a]? = some (.gen g) → g.kind = .gen → rt.pyRecursionRemaining ≤ 0 →
    ∃ x rt', e.om.iterNext e.ctx (.ref a) rt = .error (.exc x) rt') →
  completed (execOp e .FOR_ITER_GEN s) = completed (execOp e .FOR_ITER s)

theorem forIterGenAgrees_refuted : ¬ForIterGenAgrees := by
  intro h
  have hom : ∀ a g (rt : Rt), rt.heap[a]? = some (.gen g) → g.kind = .gen → rt.pyRecursionRemaining ≤ 0 →
      ∃ x rt', forGenEnv.om.iterNext forGenEnv.ctx (.ref a) rt = .error (.exc x) rt' := by
    intro a g rt _ _ hr
    exact ⟨.str "RecursionError", rt, by simp [forGenEnv, genRecOM, hr]⟩
  exact absurd (h forGenEnv forGenSt hom) (by decide)

end PyLean.Bytecode
