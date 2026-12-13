import PyLean.AsyncioFut.TaskHash

/-!
# The pure-Python `Task` (`Lib/asyncio/tasks.py`, CPython 3.15.2) over the world of `HModel.lean`

A `_PyTask` is a `_PyFuture` (`AF`, its future attributes) with the task attributes of `TK`
(`CW.tk`, same index). `super().cancel()`, `super().set_result()`, `super().set_exception()` and
`super().__del__()` are the `Future` methods of `HModel.lean` (`afCancel`, `afSetResult`,
`afSetException`, `afDel`), called directly (static `super()`); every other method call goes
through `type(o)` (`Ops.meth`), so a theorem over all `Ops` covers any override and any raising
or re-entrant user code (coroutines' `send`/`throw`, loops' `call_soon`/`is_running`/`get_debug`,
futures' `done`/`cancel`/`result`/`add_done_callback`, `__str__`, `__repr__`, `__bool__`).

**Evaluation order.** `o.m(args)` is `Ops.meth o m args`: the method lookup and the call happen
together, after the arguments. In this file every such argument is a read of one of the task's own
instance attributes (`self._context`, `self._cancel_message`) or a bound method of the task
(`self.__step`), which runs no code and cannot fail, so the order is unobservable unless the
lookup itself runs code that rebinds those attributes (a `__getattribute__` or a `cancel`
property on a future class, out of scope).

**C helpers called by the Python task.** With `_asyncio` built (CPython's configuration),
`futures.future_add_to_awaited_by`/`future_discard_from_awaited_by` are the C functions
(`futures.py:478-486`), which do nothing unless both arguments are C `Future`s/`Task`s
(`Modules/_asynciomodule.c:4162-4177, 4189-4204`, `TaskOrFuture_Check` at `:95-99`, a type check
that runs no code); `self` is a `_PyTask`, so the model does nothing there. `events.get_running_loop`
is the C function (`events.py:857-869`; `_asynciomodule.c:3684-3697`).

**Scope.** One thread. Classes are modelled by identity, except that keys hash and compare as
`TaskHash.lean` describes (`int`/`bool` by value with `True == 1`, `str`, `tuple`, `frozenset`,
and `K` with user `__hash__`/`__eq__`; the probe sequences (which may revisit an entry) and iteration orders of the hash tables are the
world's, `CW.pseq`/`CW.irank`, and every theorem holds for all of them).
`tasks._task_name_counter` is the original `itertools.count(1).__next__`. Implicit exception
chaining (`__context__`) and tracebacks are not modelled.
-/

namespace PyLean.AsyncioFut.H

def getTK (i : Nat) : M TK := fun w => (w, .ok (w.tk i))
def modTK (i : Nat) (g : TK → TK) : M Unit := fun w => ({ w with tk := upd w.tk i (g (w.tk i)) }, .ok ())

/-- The class of an exception object. -/
def excCls (w : CW) : V → Option ECls
  | .exc j => some (w.ex j).cls
  | _ => none

/-- `exc.value` of a `StopIteration`: its first argument, or `None` (`StopIteration_init`,
`Objects/exceptions.c`). -/
def stopValue (w : CW) (e : V) : V :=
  match e with
  | .exc j => match (w.ex j).args with
    | a :: _ => a
    | [] => .none
  | _ => .none

/-- `coroutines.iscoroutine(o)` (`coroutines.py:41-54`): an instance of `types.CoroutineType` or
of a `collections.abc.Coroutine` (the type cache it fills does not change the answer); a
group-8 object `V.o8 k co` is one when `co` (the difftest's `C8`). -/
def isCoroutine : V → Bool
  | .coro _ | .wrapAw .. => true
  | .frame _ g => !g
  | .o8 _ co => co
  | _ => false

/-- `inspect.isgenerator(o)`: `isinstance(o, types.GeneratorType)`. -/
def isGen : V → Bool
  | .gen _ => true
  | _ => false

/-- `isinstance(o, contextvars.Context)`. -/
def isCtx : V → Bool
  | .ctx _ => true
  | _ => false

/-! ## `_current_tasks` (a `dict`), `_scheduled_tasks` (a `WeakSet`), `_eager_tasks` (a `set`) -/

section Tables
variable (P : Ops)

/-- The value of entry `i` of `_current_tasks` now. -/
def curVal (w : CW) (i : Nat) : V :=
  match w.cur[i]? with
  | some e => e.2
  | none => .none

/-- `_current_tasks.get(loop)` (`dict_get_impl`, `Objects/dictobject.c:4749-4769`): hash the key
(`TypeError("cannot use '<type>' as a dict key (...)")` on a hash `TypeError`), look it up
(`_Py_dict_lookup`, `:1328-1391`, `compare_generic`, `:1182-1207`): the lookup returns the index
of the entry found, and the value is read from that entry after the lookup, so after every
`__eq__` it ran (`*value_addr = DK_ENTRIES(dk)[ix].me_value`, `:1383`); `None` when none is
found. (An `__eq__` that removes the entry is out of scope (2), `TaskHash.lean`.) -/
def curGet (k : V) : M V := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) with
  | some p => do pure (curVal (← getW) p.1)
  | none => pure .none

/-- `_current_tasks[loop] = task` (`setitem_take2_lock_held`, `Objects/dictobject.c:2749-2760`;
`insertdict`, `:2001-2049`): hash, look up; a found entry keeps its key and takes the value
(`replace_value`), else the pair is inserted (a new layout). -/
def curSet (k v : V) : M Unit := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) with
  | some p => modW fun w => { w with cur := w.cur.set p.1 (p.2.1, v) }
  | none => modW fun w => { w with cur := w.cur ++ [(k, v)], lay := w.lay + 1 }

/-- `del _current_tasks[loop]` (`PyDict_DelItem`, `Objects/dictobject.c:2926-2936`): hash, look
up; `KeyError(loop)` when absent, else the entry is removed. -/
def curDel (k : V) : M Unit := do
  let h ← keyHash "dict key" (qualTypeName (← getW) k) k
  let w ← getW
  match ← probe Prod.fst true (cmpBool P cmpFuel) k (cands w .cur Prod.fst h w.cur) with
  | some p => modW fun w => { w with cur := w.cur.eraseIdx p.1, lay := w.lay + 1 }
  | none => raise (← newExc { cls := .keyE, args := [k] })

/-- `ref(item)` (`Objects/weakrefobject.c:414-419`): `TypeError` for a type without weak
references. -/
def refChk (o : V) : M Unit := do
  let w ← getW
  if !weakrefable o then raiseNew .typeE s!"cannot create weak reference to '{typeName w o}' object"
  else pure ()

/-- **`_register_task`** (`tasks.py:1083-1085`): `_scheduled_tasks.add(task)`, i.e.
`self.data.add(ref(item, self._remove))` (`Lib/_weakrefset.py:45-46`): `ref(item)`, then `set.add`
of the reference (`set_add_key`, `Objects/setobject.c:601-609`; `set_add_entry`, `:253-343`),
whose hash is the referent's (`TypeError("cannot use 'weakref.ReferenceType' as a set element
(...)")`) and whose comparisons compare the referents with no identity shortcut (`weakCmp`). -/
def registerTask (t : V) : M Unit := do
  refChk t
  let h ← keyHash "set element" "weakref.ReferenceType" t
  let w ← getW
  match ← probe id false (weakCmp P) t (cands w .sched id h w.sched) with
  | some _ => pure ()
  | none => modW fun w => { w with sched := w.sched ++ [t], lay := w.lay + 1 }

/-- **`_unregister_task`** (`tasks.py:1118-1120`): `_scheduled_tasks.discard(task)`, i.e.
`self.data.discard(ref(item))` (`Lib/_weakrefset.py:67-68`; `set_discard_key`,
`Objects/setobject.c:623-631`; `set_discard_entry`, `:580-598`). A reference is not a `set`, so
`set.discard`'s retry of `:2688-2697` does not apply. -/
def unregisterTask (t : V) : M Unit := do
  refChk t
  let h ← keyHash "set element" "weakref.ReferenceType" t
  let w ← getW
  match ← probe id false (weakCmp P) t (cands w .sched id h w.sched) with
  | some p => modW fun w => { w with sched := w.sched.eraseIdx p.1, lay := w.lay + 1 }
  | none => pure ()

/-- `set.add(o)` on a table holding `xs` (`set_add_key`, `Objects/setobject.c:601-609`;
`set_add_entry`, `:253-343`): hash (`TypeError("cannot use '<type>' as a set element (...)")`),
look up (identity, then `PyObject_RichCompareBool`); `some` of the new members when `o` is new. -/
def setAdd (t : Tbl) (xs : List V) (o : V) : M (Option (List V)) := do
  let h ← keyHash "set element" (qualTypeName (← getW) o) o
  let w ← getW
  match ← probe id true (cmpBool P cmpFuel) o (cands w t id h xs) with
  | some _ => pure none
  | none => pure (some (xs ++ [o]))

/-- **`_register_eager_task`** (`tasks.py:1088-1090`): `_eager_tasks.add(task)`. -/
def registerEager (t : V) : M Unit := do
  match ← setAdd P .eager (← getW).eager t with
  | some xs => modW fun w => { w with eager := xs, lay := w.lay + 1 }
  | none => pure ()

/-- **`_unregister_eager_task`** (`tasks.py:1123-1125`): `_eager_tasks.discard(task)`
(`set_discard_impl`, `Objects/setobject.c:2680-2700`). A `set` argument fails to hash with
`TypeError` in `set_discard_key` (`:623-631`, before any lookup or user code), which is cleared,
and the set itself is looked up with the hash of the equal `frozenset` (`:2688-2697`). -/
def unregisterEager (t : V) : M Unit := do
  let w ← getW
  let h ← match t with
    | .set i => match setContentsHash w (w.sets i) with
      | .ok h => pure h
      | .error _ => fuel
    | _ => keyHash "set element" (qualTypeName w t) t
  let w ← getW
  match ← probe id true (cmpBool P cmpFuel) t (cands w .eager id h w.eager) with
  | some p => modW fun w => { w with eager := w.eager.eraseIdx p.1, lay := w.lay + 1 }
  | none => pure ()

end Tables

/-- `set()`: a new empty `set`, by its index. -/
def allocSet : M Nat :=
  fun w => ({ w with sets := upd w.sets w.nset [], nset := w.nset + 1 }, .ok w.nset)

/-- A new `set` holding `xs`. -/
def newSetOf (xs : List V) : M V :=
  fun w => ({ w with sets := upd w.sets w.nset xs, nset := w.nset + 1 }, .ok (.set w.nset))

/-- `events.get_running_loop()` (the C function, `_asynciomodule.c:3684-3697`). -/
def getRunningLoop : M V := do
  let w ← getW
  if w.running = .none then raiseNew .runtime "no running event loop" else pure w.running

/-- `Context.run(f)` (`Python/context.c:787-812`): entering a context that is already entered
raises `RuntimeError('cannot enter context: <Context> is already entered')`
(`:234-256`); the context is exited whatever `f` does (`:268-293`). Any other object has no
`run`. -/
def ctxRun {α} (c : V) (body : M α) : M α := do
  match c with
  | .ctx k =>
    if k ∈ (← getW).ctxOn then
      raiseNew .runtime "~cannot enter context: <_contextvars.Context object at 0x"
    else do
      modW fun w => { w with ctxOn := k :: w.ctxOn }
      let r ← capture body
      modW fun w => { w with ctxOn := w.ctxOn.erase k }
      rethrow r
  | o => attrErr o "run"

section Task
variable (P : Ops)

/-- `str(o)` (`PyObject_Str`, `Objects/object.c:801-838`): an exact `str` is returned as is;
otherwise `type(o).__str__(o)`, whose result must be a `str`. -/
def pyStr (o : V) : M String := do
  match o with
  | .str s => pure s
  | _ => do
    let r ← P.meth o .toStr []
    match r with
    | .str s => pure s
    | r => do
      let w ← getW
      raiseNew .typeE s!"{qualTypeName w o}.__str__() must return a str, not {qualTypeName w r}"

/-- `getattr(o, a, None)`: `None` on `AttributeError`, any other exception propagates. -/
def getattrD (o : V) (a : Attr) : M V := do
  match ← capture (P.getA o a) with
  | .ok v => pure v
  | .error e => if ← isAttrErr e then pure .none else raise e

/-- **`Future.__init__(loop=loop)`** (`futures.py:75-93`), as `super().__init__` of `Task`. -/
def afInit (i : Nat) (loop : V) : M Unit := do
  let x ← getAF i
  if x.loop ≠ .none then raiseNew .runtime s!"{x.name} object is already initialized"
  else do
    let l ← if loop = .none then P.getEventLoop else pure loop
    modAF i fun y => { y with loop := l }
    let r ← newCbl
    modAF i fun y => { y with cbs := some r }
    let dbg ← P.meth (← getAF i).loop .getDebug []
    if ← P.truth dbg then do
      let st := (← getW).dbgStack
      modAF i fun y => { y with srcTb := st }
    else pure ()

/-- **`_enter_task`** (`tasks.py:1093-1098`). -/
def enterTask (loop task : V) : M Unit := do
  let c ← curGet P loop
  if c ≠ .none then do
    let rt ← P.repr task
    let rc ← P.repr c
    raiseNew .runtime s!"Cannot enter into task {rt} while another task {rc} is being executed."
  else curSet P loop task

/-- **`_leave_task`** (`tasks.py:1101-1106`). -/
def leaveTask (loop task : V) : M Unit := do
  let c ← curGet P loop
  if c ≠ task then do
    let rt ← P.repr task
    let rc ← P.repr c
    raiseNew .runtime s!"Leaving task {rt} does not match the current task {rc}."
  else curDel P loop

/-- **`_swap_current_task`** (`tasks.py:1109-1115`). -/
def swapTask (loop task : V) : M V := do
  let prev ← curGet P loop
  if task = .none then curDel P loop else curSet P loop task
  pure prev

end Task

section Task2
variable (P : Ops)

/-- `self._loop.call_soon(self.__step, *args, context=self._context)`. -/
def callSoonStep (i : Nat) (args : List V) : M Unit := do
  let x ← getAF i
  let t ← getTK i
  let _ ← P.meth x.loop .callSoon ((.bound (.afut i) .step) :: args ++ [t.ctx])
  pure ()

/-- `new_exc = RuntimeError(msg)` then `call_soon(self.__step, new_exc, ...)`. -/
def stepSoonErr (i : Nat) (msg : String) : M Unit := do
  let e ← newExc { cls := .runtime, args := [.str msg] }
  callSoonStep P i [e]

/-- The `else:` branch of **`Task.__step_run_and_handle_result`** (`tasks.py:317-364`): what the
task does with the object the coroutine yielded. -/
def handleResult (i : Nat) (result : V) : M Unit := do
  let blocking ← getattrD P result .blocking
  if blocking ≠ .none then do
    let rl ← getLoopH P result
    let x ← getAF i
    if rl ≠ x.loop then do
      let rs ← P.repr (.afut i)
      let rr ← P.repr result
      stepSoonErr P i s!"Task {rs} got Future {rr} attached to a different loop"
    else if ← P.truth blocking then do
      if result = .afut i then do
        let rs ← P.repr (.afut i)
        stepSoonErr P i s!"Task cannot await on itself: {rs}"
      else do
        P.setA result .blocking (.bool false)
        let t ← getTK i
        let _ ← P.meth result .addDoneCallback [.bound (.afut i) .wakeup, t.ctx]
        modTK i fun t => { t with waiter := result }
        if (← getTK i).mustCancel then do
          let t ← getTK i
          let m := (← getAF i).cancelMsg
          if ← P.truth (← P.meth t.waiter .cancel [m]) then
            modTK i fun t => { t with mustCancel := false }
          else pure ()
        else pure ()
    else do
      let rs ← P.repr (.afut i)
      let rr ← P.repr result
      stepSoonErr P i s!"yield was used instead of yield from in task {rs} with {rr}"
  else if result = .none then callSoonStep P i []
  else if isGen result then do
    let rs ← P.repr (.afut i)
    let rr ← P.repr result
    stepSoonErr P i s!"yield was used instead of yield from for generator in task {rs} with {rr}"
  else do
    let rr ← P.repr result
    stepSoonErr P i s!"Task got bad yield: {rr}"

/-- **`Task.__step_run_and_handle_result(exc)`** (`tasks.py:292-366`); `exc = None` is `.none`. -/
def stepRun (i : Nat) (exc : V) : M Unit := do
  let coro := (← getTK i).coro
  let r ← capture (if exc = .none then P.meth coro .send [.none] else P.meth coro .throw [exc])
  match r with
  | .ok result => handleResult P i result
  | .error e => do
    let w ← getW
    match excCls w e with
    | some .stopIteration =>
      if (← getTK i).mustCancel then do
        modTK i fun t => { t with mustCancel := false }
        let m := (← getAF i).cancelMsg
        let _ ← afCancel P i m
        pure ()
      else do
        let _ ← afSetResult P i (stopValue w e)
        pure ()
    | some .cancelled => do
      modAF i fun y => { y with cancelledExc := e }
      let _ ← afCancel P i .none
      pure ()
    | some .keyboard | some .systemExit => do
      let _ ← afSetException P i e
      raise e
    | _ => do
      let _ ← afSetException P i e
      pure ()

/-- `isinstance(exc, exceptions.CancelledError)`. -/
def isCancelledV (w : CW) (e : V) : Bool := excCls w e == some .cancelled

/-- **`Task.__step(exc)`** (`tasks.py:275-290`). -/
def taskStep (i : Nat) (exc : V) : M Unit := do
  if ← P.truth (← P.meth (.afut i) .done []) then do
    let rs ← P.repr (.afut i)
    let re ← P.repr exc
    raiseNew .invalidState s!"__step(): already done: {rs}, {re}"
  else do
    let exc ← if (← getTK i).mustCancel then do
        let w ← getW
        let e ← if isCancelledV w exc then pure exc else P.meth (.afut i) .makeCancelledError []
        modTK i fun t => { t with mustCancel := false }
        pure e
      else pure exc
    modTK i fun t => { t with waiter := .none }
    enterTask P (← getAF i).loop (.afut i)
    let r ← capture (stepRun P i exc)
    leaveTask P (← getAF i).loop (.afut i)
    rethrow r

/-- **`Task.__wakeup(future)`** (`tasks.py:368-383`). -/
def taskWakeup (i : Nat) (fut : V) : M Unit := do
  match ← capture (P.meth fut .result []) with
  | .error e => taskStep P i e
  | .ok _ => taskStep P i .none

/-- **`Task.__eager_start`** (`tasks.py:256-273`). -/
def eagerStart (i : Nat) : M Unit := do
  let prev ← swapTask P (← getAF i).loop (.afut i)
  let r1 ← capture (do
    registerEager P (.afut i)
    let r2 ← capture (do
      let t ← getTK i
      ctxRun t.ctx (stepRun P i .none))
    unregisterEager P (.afut i)
    rethrow r2)
  let r3 ← capture (do
    let cur ← swapTask P (← getAF i).loop prev
    assertT (cur = .afut i))
  if ← P.truth (← P.meth (.afut i) .done []) then modTK i fun t => { t with coro := .none }
  else registerTask P (.afut i)
  rethrow r3
  rethrow r1

/-- **`Task.__init__(coro, *, loop, name, context, eager_start)`** (`tasks.py:84-122`). -/
def taskInit (i : Nat) (coro loop name context eager : V) : M Unit := do
  afInit P i loop
  if !(← getAF i).srcTb.isEmpty then modAF i fun y => { y with srcTb := y.srcTb.dropLast }
  else pure ()
  if !isCoroutine coro then do
    modTK i fun t => { t with logDestroy := false }
    let r ← P.repr coro
    raiseNew .typeE s!"a coroutine was expected, got {r}"
  else do
    let nm ← if name = .none then do
        let n := (← getW).nameCtr
        modW fun w => { w with nameCtr := w.nameCtr + 1 }
        pure (V.str s!"Task-{n}")
      else do pure (V.str (← pyStr P name))
    modTK i fun t => { t with name := nm }
    modTK i fun t => { t with ncancel := 0 }
    modTK i fun t => { t with mustCancel := false }
    modTK i fun t => { t with waiter := .none }
    modTK i fun t => { t with coro := coro }
    if context = .none then do
      let c ← newCtx
      modTK i fun t => { t with ctx := c }
    else if !isCtx context then do
      modTK i fun t => { t with logDestroy := false }
      let w ← getW
      raiseNew .typeE s!"a contextvars.Context was expected, got {typeName w context}"
    else modTK i fun t => { t with ctx := context }
    let go ← if ← P.truth eager then do P.truth (← P.meth (← getAF i).loop .isRunning [])
      else pure false
    if go then do
      match ← capture (eagerStart P i) with
      | .ok _ => pure ()
      | .error e => do
        modTK i fun t => { t with logDestroy := false }
        raise e
    else do
      callSoonStep P i []
      registerTask P (.afut i)

/-- **`Task.__del__`** (`tasks.py:124-133`). -/
def taskDel (i : Nat) : M V := do
  let x ← getAF i
  let t ← getTK i
  if x.st = .pending ∧ t.logDestroy then do
    let ctx := V.tdctx (.afut i) (if x.srcTb.isEmpty then none else some x.srcTb)
    let _ ← P.meth (← getAF i).loop .callExceptionHandler [ctx]
    pure ()
  else pure ()
  afDel P i

/-- **`Task.set_name`** (`tasks.py:149-150`). -/
def taskSetName (i : Nat) (value : V) : M V := do
  let s ← pyStr P value
  modTK i fun t => { t with name := .str s }
  pure .none

/-- **`Task.cancel(msg)`** (`tasks.py:192-232`). `self._log_traceback = False` is the property
setter of `futures.py:120-124` with a false value: it clears the flag and runs no code. -/
def taskCancel (i : Nat) (msg : V) : M V := do
  modAF i fun y => { y with logTb := false }
  if ← P.truth (← P.meth (.afut i) .done []) then pure (.bool false)
  else do
    modTK i fun t => { t with ncancel := t.ncancel + 1 }
    let t ← getTK i
    let r ← if t.waiter ≠ .none then do P.truth (← P.meth t.waiter .cancel [msg]) else pure false
    if r then pure (.bool true)
    else do
      modTK i fun t => { t with mustCancel := true }
      modAF i fun y => { y with cancelMsg := msg }
      pure (.bool true)

/-- **`current_task(loop)`** (`tasks.py:37-41`). -/
def currentTask (loop : V) : M V := do
  let loop ← if loop = .none then getRunningLoop else pure loop
  curGet P loop

/-- The set comprehension of `all_tasks` (`tasks.py:52-53`) over the candidates `ts`, adding to
the new set `j`: for each, `futures._get_loop(t) is loop`, then (only then) `not t.done()`, then
`SET_ADD` (`setAdd`). -/
def allLoop (loop : V) (j : Nat) : List V → M Unit
  | [] => pure ()
  | t :: ts => do
    let l ← getLoopH P t
    let keep ← if l = loop then do pure !(← P.truth (← P.meth t .done [])) else pure false
    if keep then do
      match ← setAdd P .res ((← getW).sets j) t with
      | some xs => modW fun w => { w with sets := upd w.sets j xs, lay := w.lay + 1 }
      | none => pure ()
    else pure ()
    allLoop loop j ts

/-- The `n`-th iteration of a set holding `xs` visits them in the order of `irank n`. -/
def iterOrder (w : CW) (n : Nat) (xs : List V) : List V := sortBy (w.irank n) xs

/-- **`all_tasks(loop)`** (`tasks.py:44-53`): `list(_eager_tasks)` is taken first (an iteration of
the `set`), then the set comprehension builds a new `set` (`BUILD_SET`) and iterates
`itertools.chain(_scheduled_tasks, eager_tasks)`: the `WeakSet` iterates over a copy of its `set`
of references taken when that iteration starts (`Lib/_weakrefset.py:24-30`), at the chain's first
`next`, when no user code has run since (an iteration of the copy), then the list. -/
def allTasks (loop : V) : M V := do
  let loop ← if loop = .none then getRunningLoop else pure loop
  let w ← getW
  let eagerL := iterOrder w w.nit w.eager
  modW fun w => { w with nit := w.nit + 1 }
  let j ← allocSet
  let w ← getW
  let schedL := iterOrder w w.nit w.sched
  modW fun w => { w with nit := w.nit + 1 }
  allLoop P loop j (schedL ++ eagerL)
  pure (.set j)

/-- **`create_task(coro, **kwargs)`** (`tasks.py:398-404`). -/
def createTask (coro : V) (kws : List (String × V)) : M V := do
  let loop ← getRunningLoop
  P.meth loop (.createTask (kws.map (·.1))) (coro :: kws.map (·.2))

end Task2

/-- **`Task.uncancel`** (`tasks.py:242-254`). -/
def taskUncancel (i : Nat) : M V := do
  if (← getTK i).ncancel > 0 then do
    modTK i fun t => { t with ncancel := t.ncancel - 1 }
    if (← getTK i).ncancel = 0 then modTK i fun t => { t with mustCancel := false } else pure ()
  else pure ()
  pure (.int (← getTK i).ncancel)

/-- **`Task.set_result`/`set_exception`** (`tasks.py:152-156`). -/
def taskSetResult : M V := raiseNew .runtime "Task does not support set_result operation"
def taskSetException : M V := raiseNew .runtime "Task does not support set_exception operation"

end PyLean.AsyncioFut.H
