import PyLean.Core
import PyLean.MathInt.FltLog
import PyLean.UnicodeObj.Repr

/-!
# The rest of `Lib/asyncio/futures.py` (CPython 3.15.2): Future accessors and the module helpers

This file models the `futures.py` rows that `Model.lean` does not: `Future.__repr__`,
`__del__`, the `_log_traceback` property, `_asyncio_awaited_by`, `get_loop`,
`_make_cancelled_error`, `cancel`, `cancelled`, `done`, `exception`, and the module functions
`_get_loop`, `_set_result_unless_cancelled`, `_convert_future_exc`,
`_set_concurrent_future_state`, `_copy_future_state`, `_chain_future` (with its three nested
functions), `wrap_future`, `future_add_to_awaited_by` and `future_discard_from_awaited_by`.

**Objects.** A world `CW` holds pure-Python asyncio futures (`asyncio.futures._PyFuture`,
`CW.af`), `concurrent.futures.Future`s (`CW.cf`), event loops (`CW.lp`), exception objects
(`CW.ex`, so that an exception has an identity), sets (`CW.sets`), the running loop
(`events._get_running_loop()`), the calls made to user callables and a counter of messages
`concurrent.futures`' `LOGGER` emitted.

**Dispatch is a parameter.** Every place where the source calls a method or reads an attribute
of an argument (`fut.cancelled()`, `source._get_snapshot()`, `self._make_cancelled_error()`,
`loop.call_soon(...)`, `bool(x)`, `repr(x)`) goes through an `Ops` record: `Ops.meth o m args`
is `o.m(*args)` looked up on `type(o)`, `Ops.getA`/`Ops.setA` are attribute access, `Ops.truth`
is `bool(o)` (it may run `__bool__`), `Ops.callF` calls any callable, and so on. Each is a
fallible state transformer: it may raise, and it may change any part of the world (re-entrant
user code). The theorems quantify over every `Ops`. `ops0` is the concrete dispatch of the
classes above (the classes of CPython, with no user subclass overriding anything); it is used by
the concrete theorems and by the difftest. Type tests the source performs (`isinstance`,
`hasattr(obj.__class__, ...)`, `type(exc) is ...`) are fixed by the object's class: they run
no user code once classes are modelled by identity (no metaclass `__instancecheck__`).

**`ops0` loops.** A loop is a `BaseEventLoop` without debug: `call_soon` and
`call_soon_threadsafe` raise `RuntimeError('Event loop is closed')` on a closed loop and
otherwise append a handle `(callback, args, context)` to `_ready`
(`Lib/asyncio/base_events.py:822-839, 851-856, 875-887, 553-555`); `create_future()` returns a
`_PyFuture` bound to it (the difftest's loop does that; `BaseEventLoop.create_future` returns the
C `Future`); `call_exception_handler` records its context.

**Scope.** One thread. Assertions are on (no `-O`). Tracebacks are only copied, never created:
`ExcR.tb` is what `__traceback__` holds. `asyncio.CancelledError` is the only modelled
`BaseException` that is not an `Exception`. `concurrent.futures.Future._waiters` is empty (no
`wait()`/`as_completed()` in progress), so its `waiter.add_*` loops do nothing; its
`threading.Condition` is uncontended. Message strings that embed an object's `repr` with an
address start with `~` and give the fixed prefix (the difftest compares prefixes).
-/

namespace PyLean.AsyncioFut.H

/-- Exception classes. `user n` is a user `Exception` subclass; `cancelled` is
`asyncio.CancelledError` (a `BaseException`, `Lib/asyncio/exceptions.py:10-11`); `cfCancelled`
and `cfInvalidState` are `concurrent.futures.CancelledError`/`InvalidStateError`
(`Lib/concurrent/futures/_base.py:43-51`). -/
inductive ECls where
  | cancelled
  | invalidState
  | runtime
  | valueE
  | attribute
  | typeE
  | assertion
  | indexE
  | keyE
  | cfCancelled
  | cfInvalidState
  /-- A user subclass of `concurrent.futures.CancelledError` (`class CancelledErrorSub(...)`). -/
  | cfCancelledSub
  | stopIteration
  /-- `OverflowError` (`int()` of an infinite float). -/
  | overflow
  /-- `KeyboardInterrupt` and `SystemExit`: `BaseException`s that are not `Exception`s
  (`tasks.py:312-314` re-raises them). -/
  | keyboard
  | systemExit
  /-- `TimeoutError` (an `OSError` subclass, an `Exception`; `timeouts.py:115`, `tasks.py:493`). -/
  | timeoutE
  /-- `StopAsyncIteration` (an `Exception`; `tasks.py:599`). -/
  | stopAsyncIteration
  | user (n : Nat)
  | modelFuel
  deriving Repr, DecidableEq, Inhabited

def ECls.name : ECls → String
  | .cancelled => "CancelledError"
  | .invalidState => "InvalidStateError"
  | .runtime => "RuntimeError"
  | .valueE => "ValueError"
  | .attribute => "AttributeError"
  | .typeE => "TypeError"
  | .assertion => "AssertionError"
  | .indexE => "IndexError"
  | .keyE => "KeyError"
  | .cfCancelled => "CancelledError"
  | .cfInvalidState => "InvalidStateError"
  | .cfCancelledSub => "CancelledErrorSub"
  | .stopIteration => "StopIteration"
  | .overflow => "OverflowError"
  | .keyboard => "KeyboardInterrupt"
  | .systemExit => "SystemExit"
  | .timeoutE => "TimeoutError"
  | .stopAsyncIteration => "StopAsyncIteration"
  | .user n => s!"U{n}"
  | .modelFuel => "<model fuel exhausted>"

/-- The difftest's key for a class (the two `concurrent.futures` classes share their
`__name__` with the asyncio ones). -/
def ECls.key : ECls → String
  | .cfCancelled => "cf.CancelledError"
  | .cfInvalidState => "cf.InvalidStateError"
  | c => c.name

/-- `isinstance(e, Exception)`: every modelled class except `asyncio.CancelledError`,
`KeyboardInterrupt`, `SystemExit` (and the model's fuel marker). -/
def ECls.isException : ECls → Bool
  | .cancelled | .keyboard | .systemExit | .modelFuel => false
  | _ => true

/-- Methods the source calls on its arguments. -/
inductive Meth where
  | cancelled
  | done
  | cancel
  | result
  | exception
  | setResult
  | setException
  | setRunningOrNotifyCancel
  | getSnapshot
  | addDoneCallback
  | getLoop
  | makeCancelledError
  /-- `self.__schedule_callbacks()`, i.e. `_Future__schedule_callbacks`. -/
  | scheduleCallbacks
  | callSoon
  | callSoonThreadsafe
  | isClosed
  | createFuture
  | callExceptionHandler
  | add
  | discard
  /-- Task methods (`tasks.py`): `self.__step` and `self.__wakeup` (name-mangled
  `_Task__step`, `_Task__wakeup`), `uncancel`, `cancelling`. -/
  | step
  | wakeup
  | uncancel
  | cancelling
  /-- A coroutine's `send` and `throw`. -/
  | send
  | throw
  /-- `type(o).__str__(o)` (what `str(o)` calls, `Objects/object.c:801-838`). -/
  | toStr
  /-- Loop methods: `is_running()`, `get_debug()`, `create_task(coro, **kwargs)` with the
  keyword names (the values follow the coroutine in the argument list). -/
  | isRunning
  | getDebug
  | createTask (kws : List String)
  /-- `type(o).__eq__(o, other)`, the rich-comparison slot (`slot_tp_richcompare`) of the
  difftest's key class `K` (`TaskHash.lean`). -/
  | eq
  /-- A coroutine's `close()`. -/
  | close
  /-- `type(o).__await__(o)` with the checks of `_PyCoro_GetAwaitableIter` on its result
  (`Objects/genobject.c`): what `await o` does first for an object that is not a coroutine. -/
  | await_
  /-- `loop.call_later(delay, callback, *args)` (`Lib/asyncio/base_events.py`). -/
  | callLater
  /-- `fut.remove_done_callback(fn)` (`Lib/asyncio/futures.py:244-257`). -/
  | removeDoneCallback
  /-- `o <= other`: the whole rich comparison `PyObject_RichCompare(o, other, Py_LE)`
  (`Objects/object.c`), both reflected attempts and its `TypeError`, for an `o` that is not an
  `int`, `bool` or `float`. -/
  | le
  /-- `PyFloat_AsDouble(o)` (`Objects/floatobject.c`) for an `o` that is not an `int`, `bool` or
  `float`: `__float__`, then `__index__`, else `TypeError`; the result is a `float`. -/
  | asDouble
  /-- What `await`'s `SEND` does to resume an iterator that is not a generator or coroutine object
  with `None` (`PyIter_Send`, `Objects/abstract.c:2931-2953`): `type(it).__next__(it)` when the
  type has `tp_iternext`, else `it.send(None)`. -/
  | next
  /-- `loop.time()` (`Lib/asyncio/base_events.py`). -/
  | time
  /-- `loop.call_at(when, callback, *args)` (`Lib/asyncio/base_events.py:804-820`). -/
  | callAt
  /-- `o + other`: the whole binary protocol `PyNumber_Add(o, other)` (`Objects/abstract.c`), for
  a pair the model does not add itself (see `addV`, `TaskG6Model.lean`). -/
  | plus
  /-- `Timeout._on_timeout` (`timeouts.py:126-131`), the method `reschedule` binds
  (`self._on_timeout`). -/
  | onTimeout
  /-- `o(*args, **kw)` with keyword names `kws` (the last `kws.length` arguments are their values;
  `type(o).__call__`, `_PyObject_Call`). -/
  | callKw (kws : List String)
  /-- `_AsCompletedIterator._handle_completion` and `_handle_timeout` (`tasks.py:611-625`), the
  methods `__init__` binds (`self._handle_completion`, `self._handle_timeout`). -/
  | handleCompletion
  | handleTimeout
  /-- `it.__anext__()` (`tasks.py:597-602`). -/
  | anext
  /-- `get_name()` (`tasks.py:146-147`). -/
  | getName
  /-- `get_stack(limit=...)` (`tasks.py:158-179`), the keyword `limit` as its one argument. -/
  | getStack
  deriving Repr, DecidableEq, Inhabited

def Meth.pyName : Meth → String
  | .cancelled => "cancelled"
  | .done => "done"
  | .cancel => "cancel"
  | .result => "result"
  | .exception => "exception"
  | .setResult => "set_result"
  | .setException => "set_exception"
  | .setRunningOrNotifyCancel => "set_running_or_notify_cancel"
  | .getSnapshot => "_get_snapshot"
  | .addDoneCallback => "add_done_callback"
  | .getLoop => "get_loop"
  | .makeCancelledError => "_make_cancelled_error"
  | .scheduleCallbacks => "_Future__schedule_callbacks"
  | .callSoon => "call_soon"
  | .callSoonThreadsafe => "call_soon_threadsafe"
  | .isClosed => "is_closed"
  | .createFuture => "create_future"
  | .callExceptionHandler => "call_exception_handler"
  | .add => "add"
  | .discard => "discard"
  | .step => "_Task__step"
  | .wakeup => "_Task__wakeup"
  | .uncancel => "uncancel"
  | .cancelling => "cancelling"
  | .send => "send"
  | .throw => "throw"
  | .toStr => "__str__"
  | .isRunning => "is_running"
  | .getDebug => "get_debug"
  | .createTask _ => "create_task"
  | .eq => "__eq__"
  | .close => "close"
  | .await_ => "__await__"
  | .callLater => "call_later"
  | .removeDoneCallback => "remove_done_callback"
  | .le => "__le__"
  | .asDouble => "__float__"
  | .next => "__next__"
  | .time => "time"
  | .callAt => "call_at"
  | .plus => "__add__"
  | .onTimeout => "_on_timeout"
  | .callKw _ => "__call__"
  | .handleCompletion => "_handle_completion"
  | .handleTimeout => "_handle_timeout"
  | .anext => "__anext__"
  | .getName => "get_name"
  | .getStack => "get_stack"

/-- Attributes the source reads or writes on its arguments. -/
inductive Attr where
  | getLoop
  | loop
  | blocking
  | awaitedBy
  | cancel
  | callSoonThreadsafe
  /-- `throw`, looked up by `_gen_throw` on an iterator an `await` delegates to
  (`Objects/genobject.c:690-700`). -/
  | throw
  /-- `_log_destroy_pending` (`tasks.py:82`), written by `gather` (`tasks.py:915`). -/
  | logDestroy
  /-- `_cancel_message` (`futures.py:55`), read by `gather`'s `_done_callback`. -/
  | cancelMessage
  /-- `_cancel_requested` (`tasks.py:774`), read by `gather`'s `_done_callback`. -/
  | cancelRequested
  deriving Repr, DecidableEq, Inhabited

def Attr.pyName : Attr → String
  | .getLoop => "get_loop"
  | .loop => "_loop"
  | .blocking => "_asyncio_future_blocking"
  | .awaitedBy => "_Future__asyncio_awaited_by"
  | .cancel => "cancel"
  | .callSoonThreadsafe => "call_soon_threadsafe"
  | .throw => "throw"
  | .logDestroy => "_log_destroy_pending"
  | .cancelMessage => "_cancel_message"
  | .cancelRequested => "_cancel_requested"

/-- Python objects. Futures, loops, exceptions, sets and contexts are references into the world
(identity); `ucb k` is the user callable `CB(k)`; `duck k` an instance of a user class that
declares `_asyncio_future_blocking` (a duck-typed future); the closures of `_chain_future`
carry the variables they close over; `ehctx` is the dict `Future.__del__` builds. -/
inductive V where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (s : String)
  | afut (i : Nat)
  | cfut (i : Nat)
  | loop (i : Nat)
  | exc (i : Nat)
  | set (i : Nat)
  | fset (i : Nat)
  | ctx (i : Nat)
  | ucb (k : Nat)
  | duck (k : Nat)
  /-- `_call_check_cancel` (`futures.py:394-399`), closing over `source` and `source_loop`. -/
  | checkCancel (src srcLoop : V)
  /-- `_call_set_state` (`futures.py:401-410`), closing over `destination` and `dest_loop`. -/
  | callSetState (dst dstLoop : V)
  /-- `_set_state` (`futures.py:388-392`), no free variables. -/
  | setStateFn
  /-- A bound method `o.m`. -/
  | bound (o : V) (m : Meth)
  | tup4 (a b c d : V)
  /-- `{'message': msg, 'exception': exc, 'future': fut[, 'source_traceback': tb]}`. -/
  | ehctx (msg : String) (exc fut : V) (tb : Option (List (String × Int)))
  /-- A `traceback.StackSummary` of `(filename, lineno)` frames (the `'source_traceback'` value
  of an `ehctx`). -/
  | stack (fr : List (String × Int))
  /-- A coroutine object (an instance of a class that implements
  `collections.abc.Coroutine`; the difftest's `Co(k)`). -/
  | coro (k : Nat)
  /-- A generator object (`types.GeneratorType`; the difftest's `g()`). -/
  | gen (k : Nat)
  /-- `{'task': t, 'message': 'Task was destroyed but it is pending!'[, 'source_traceback': tb]}`
  (`Task.__del__`, `tasks.py:126-131`). -/
  | tdctx (t : V) (tb : Option (List (String × Int)))
  /-- An instance `K(k)` of a user class whose `__hash__` and `__eq__` are user code
  (`CW.uh`, `Meth.eq`; see `TaskHash.lean`). -/
  | ukey (k : Nat)
  /-- `NotImplemented`. -/
  | notImpl
  /-- A `list` object, by identity (its current elements are `CW.lists i`). -/
  | lst (i : Nat)
  /-- An instance `Aw(k)` of the difftest's user class that defines `__await__` (so
  `inspect.isawaitable` is true, through `collections.abc.Awaitable`) and is neither a future nor
  a coroutine. -/
  | awt (k : Nat)
  /-- The coroutine object `_wrap_awaitable(aw)` that `ensure_future` creates (`tasks.py:747-750`),
  the `n`-th one made (`CW.nwrap`, identity). -/
  | wrapAw (aw : V) (n : Nat)
  /-- A `float` (exact binary64, `Binary64/Model.lean`). -/
  | flt (x : PyLean.Binary64.F64)
  /-- A generator or coroutine object whose frame the model runs (`TaskG3Model.lean`): frame `n`
  of `CW.frames`; `g` says it is a generator (`__sleep0()`, `Future.__await__()`), else a
  coroutine (`sleep(...)`, `_cancel_and_wait(...)`). -/
  | frame (n : Nat) (g : Bool)
  /-- An `asyncio.TimerHandle` (`Lib/asyncio/events.py`), `CW.timers n`. -/
  | timer (n : Nat)
  /-- The function object `futures._set_result_unless_cancelled`. -/
  | srUnlessFn
  /-- `functools.partial(_release_waiter, waiter)`, the `n`-th partial object made (`CW.npart`,
  identity). -/
  | partialRW (waiter : V) (n : Nat)
  /-- The function object `tasks._release_waiter`. -/
  | releaseWaiterFn
  /-- A 2-tuple `(a, b)`. -/
  | tup2 (a b : V)
  /-- The closure `_on_completion` that the `n`-th call of `tasks._wait` defines
  (`tasks.py:510-521`), its cells `CW.wcl n`. -/
  | onCompl (n : Nat)
  /-- The closures `shield` call `n` defines (`tasks.py:987-1008`), cells `CW.scl n`:
  `_inner_done_callback`, `_outer_done_callback`, `_clear_awaited_by_callback`. -/
  | shInner (n : Nat)
  | shOuter (n : Nat)
  | shClear (n : Nat)
  /-- The closure `_done_callback` that `gather` call `n` defines (`tasks.py:838-897`), cells
  `CW.gcl n`. -/
  | gDone (n : Nat)
  /-- An `asyncio.timeouts.Timeout` instance, `CW.tos n` (`timeouts.py:25-141`). -/
  | tmo (n : Nat)
  /-- The closure `callback` that `run_coroutine_threadsafe` call `n` defines
  (`tasks.py:1027-1035`), cells `CW.rcl n`. -/
  | rctsCb (n : Nat)
  /-- The closure `factory` that `create_eager_task_factory` call `n` defines
  (`tasks.py:1062-1064`), its cell `custom_task_constructor` `CW.ecl n`. -/
  | eagerFac (n : Nat)
  /-- An `asyncio.tasks._AsCompletedIterator` instance, `CW.acs n` (`tasks.py:567-639`). -/
  | aci (n : Nat)
  /-- An object of `tasks.py` group 8 (`TaskG8Model.lean`) whose attribute lookups are given by
  `CW.o8 k`: the difftest's scripted classes `O8`/`C8` (`co`: a `collections.abc.Coroutine`
  subclass) and the real frame, code, traceback and globals objects it hands to the model. -/
  | o8 (k : Nat) (co : Bool)
  /-- The difftest's file object `FileW(k)` (`TaskG8Model.lean`): `write(s)` records `s` or raises. -/
  | fobj (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `_PENDING`, `_CANCELLED`, `_FINISHED` (`Lib/asyncio/base_futures.py:8-10`). -/
inductive FS where
  | pending
  | cancelled
  | finished
  deriving Repr, DecidableEq, Inhabited

def FS.name : FS → String
  | .pending => "PENDING"
  | .cancelled => "CANCELLED"
  | .finished => "FINISHED"

def FS.lower : FS → String
  | .pending => "pending"
  | .cancelled => "cancelled"
  | .finished => "finished"

/-- A `_PyFuture`'s attributes (`futures.py:50-73` class defaults, `:82-93` `__init__`).
`cbs` is the list object `_callbacks` is bound to, by identity (an index into `CW.cbl`, whose
contents are that list's current elements); `cbs = none` is a missing `_callbacks` (a future
`__init__` never ran on, or one whose attribute was deleted); `srcTb` is
`_source_traceback` as `(filename, lineno)` frames (`None` and `[]` are both falsy). -/
structure AF where
  name : String := "Future"
  loop : V := .none
  st : FS := .pending
  result : V := .none
  exc : V := .none
  excTb : V := .none
  cancelMsg : V := .none
  cancelledExc : V := .none
  logTb : Bool := false
  cbs : Option Nat := none
  srcTb : List (String × Int) := []
  blocking : V := .bool false
  awaitedBy : V := .none
  deriving Repr, Inhabited

/-- `concurrent.futures` states (`Lib/concurrent/futures/_base.py:20-26`). -/
inductive CSt where
  | pending
  | running
  | cancelled
  | notified
  | finished
  deriving Repr, DecidableEq, Inhabited

def CSt.name : CSt → String
  | .pending => "PENDING"
  | .running => "RUNNING"
  | .cancelled => "CANCELLED"
  | .notified => "CANCELLED_AND_NOTIFIED"
  | .finished => "FINISHED"

/-- A `concurrent.futures.Future` (`_base.py:323-330`). -/
structure CF where
  st : CSt := .pending
  result : V := .none
  exc : V := .none
  cbs : List V := []
  deriving Repr, Inhabited

/-- A handle in `_ready`: callback, positional arguments, context; `ts` for
`call_soon_threadsafe`. -/
structure Hd where
  fn : V
  args : List V
  ctx : V
  ts : Bool
  deriving Repr, DecidableEq, Inhabited

/-- `noCst`: the loop's class has no `call_soon_threadsafe` (the lookup raises `AttributeError`;
the difftest's `HLoopBase`). -/
structure Loop where
  closed : Bool := false
  noCst : Bool := false
  /-- `_timer_cancelled_count` (`base_events.py`). -/
  tcc : Nat := 0
  ready : List Hd := []
  handled : List V := []
  deriving Repr, Inhabited

/-- An exception object: class, `args`, `__traceback__`, `__cause__` (= `__context__` where the
source sets both), and the difftest's identity tag. -/
structure ExcR where
  cls : ECls
  args : List V := []
  tb : V := .none
  cause : V := .none
  tag : Option Nat := none
  /-- `__context__` where this group's source sets it apart from `__cause__`
  (`timeouts.py:138-139`, `te.__context__ = te.__cause__ = ...`, `exc_val.__context__ = te`; and
  `raise ... from x` inside the handler of `x`, which sets both). Implicit chaining elsewhere is
  not modelled (`TaskG3Model.lean` scope). -/
  ctx : V := .none
  deriving Repr, Inhabited

def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by
  simp [upd]
@[simp] theorem upd_ne {α : Type} (f : Nat → α) (i j : Nat) (x : α) (h : j ≠ i) :
    upd f i x j = f j := by simp [upd, h]

/-- `Repr.indent` (`Lib/reprlib.py:68`, the `indent` keyword of `:51-55`): `None`, an `int` or a `str`. -/
inductive RIndent where
  | none
  | int (k : Int)
  | str (s : String)
  deriving Repr, DecidableEq, Inhabited

/-- The attributes of `reprlib.aRepr`, the `Repr` instance whose bound method is
`reprlib.repr` (`Lib/reprlib.py:229-230`); defaults from `Repr.__init__` (`:51-68`). Scope: they hold
`int`s, a `str` fill value and an `int`/`str`/`None` indent (other types raise `TypeError` in
CPython and are not modelled), and no instance attribute named `repr_*` is added. -/
structure RCfg where
  maxlevel : Int := 6
  maxtuple : Int := 6
  maxset : Int := 6
  maxfrozenset : Int := 6
  maxdict : Int := 4
  maxstring : Int := 30
  maxlong : Int := 40
  maxother : Int := 30
  fillvalue : String := "..."
  indent : RIndent := .none
  deriving Repr, DecidableEq, Inhabited

/-- What the difftest's `CB(k)` does when `_format_callback_source` asks it for `__qualname__`
(`format_helpers.py:57`, `hasattr(func, '__qualname__')`; `CB` instances have none, so the
lookup reaches the class's `__getattr__`): an operation on `fut._callbacks` of a future, then
`AttributeError`. `clear`/`pop` mutate the list object in place (`list.clear()`, `list.pop()`);
`del` deletes the attribute (`del fut._callbacks`); `rebind` binds it to a new empty list
(`fut._callbacks = []`). -/
inductive CbMut where
  | clear
  | pop
  | del
  | rebind
  deriving Repr, DecidableEq, Inhabited

/-- A `_PyTask`'s own attributes (`tasks.py:84-122`), kept beside its future attributes (`AF`,
same index). `isTask` says the object's class is the difftest's `Task` subclass (see
`TaskModel.lean`); `logDestroy` is `_log_destroy_pending` (class default `True`, `tasks.py:82`).
Scope: the attributes `__init__` sets hold values of these types (a user who assigns a non-`bool`
to `_must_cancel` or a non-`int` to `_num_cancels_requested` is out of scope); an object made by
`Task.__new__` without `__init__` (where they are missing) is out of scope. -/
structure TK where
  isTask : Bool := false
  /-- The difftest's group-8 class `T8` (`TaskG8Model.lean`): a `_PyTask` subclass named `Task` with no
  override, so `repr` is `Task.__repr__`. -/
  py8 : Bool := false
  logDestroy : Bool := true
  name : V := .none
  ncancel : Int := 0
  mustCancel : Bool := false
  waiter : V := .none
  coro : V := .none
  ctx : V := .none
  deriving Repr, Inhabited

/-- One answer of the difftest's scripted coroutine `Co(k)` to `send`/`throw` (`TaskOps.lean`):
yield a value, return one (`StopIteration(v)`), raise a fresh exception, re-raise the thrown
exception (on `send`: yield `None`), or first call `o.m(*args)` (re-entrant user code). -/
inductive CoStep where
  | yld (v : V)
  /-- `v._asyncio_future_blocking = True`, then yield `v` (what `Future.__await__` does). -/
  | yldBlk (v : V)
  | ret (v : V)
  | raiseC (c : ECls)
  | rethrow
  | act (o : V) (m : Meth) (args : List V) (next : CoStep)
  deriving Repr, Inhabited

/-- What `K(k).__hash__()` does (`slot_tp_hash`, `Objects/typeobject.c:11004-11039`): return an
`int`, raise an exception of class `c` with the one argument `msg`, or return a non-`int`. -/
inductive UH where
  | ok (h : Int)
  | err (c : ECls) (msg : String)
  | nonInt
  /-- Return `hash(v)` (`return hash(v)` in the body). -/
  | of (v : V)
  deriving Repr, Inhabited

/-- The hash tables of `tasks.py` the model searches: `_current_tasks` (a `dict`),
`_scheduled_tasks.data` (the `set` of weak references inside the `WeakSet`), `_eager_tasks` (a
`set`), the new `set`s `all_tasks` and `wait` build, and `gather`'s `dict`s. -/
inductive Tbl where
  | cur
  | sched
  | eager
  | res
  /-- The `dict` `arg_to_fut` of `gather` call `n` (`tasks.py:899`). -/
  | gat (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- What the difftest's `K(k).__eq__(other)` does (only `opsT` reads it): return `r`, raise a
fresh exception of class `c`, return `self is other`, return `rs[i]` at its `i`-th call (counting
the calls of `K(k).__eq__` logged so far; the last item once past the end, `False` if empty), or
`_current_tasks[self] = v` when `self` is a key of `_current_tasks` by identity (`any(x is self for
x in _current_tasks)`, no user code) and then return `r`. -/
inductive KEq where
  | ret (r : V)
  | raiseE (c : ECls)
  | ident
  | seq (rs : List V)
  | setCur (v r : V)
  deriving Repr, Inhabited

/-- The attributes `_GatheringFuture.__init__` adds (`tasks.py:770-774`); `isGF` says the object's
class is `tasks._GatheringFuture` (classes by identity). -/
structure GF where
  isGF : Bool := false
  /-- `_children`; `none` while the attribute is missing (an `__init__` that failed). -/
  children : Option V := none
  cancelReq : Bool := false
  deriving Repr, Inhabited

/-- The coroutine functions of `tasks.py` (and the generator `Future.__await__`) whose frames the
model runs, with the arguments of the call (`TaskG3Model.lean`). -/
inductive CoFn where
  /-- `__sleep0()` (`tasks.py:698-707`), a generator (`@types.coroutine`). -/
  | sleep0
  /-- `Future.__await__(fut)` (`futures.py:296-302`), a generator. -/
  | futAwait (fut : V)
  /-- `sleep(delay, result)` (`tasks.py:710-727`). -/
  | sleep (delay result : V)
  /-- `_cancel_and_wait(fut)` (`tasks.py:545-564`). -/
  | cancelAndWait (fut : V)
  /-- `wait(fs, timeout=timeout, return_when=rw)` (`tasks.py:414-441`). -/
  | wait (fs timeout rw : V)
  /-- `_wait(fs, timeout, return_when, loop)` (`tasks.py:497-542`). -/
  | waitI (fs timeout rw loop : V)
  /-- `wait_for(fut, timeout)` (`tasks.py:449-495`). -/
  | waitFor (fut timeout : V)
  /-- `Queue.get()` (`queues.py:172-201`) of the queue `_done` of `_AsCompletedIterator` `n`. -/
  | qGet (n : Nat)
  /-- `_AsCompletedIterator._wait_for_one(resolve)` (`tasks.py:627-639`) of iterator `n`. -/
  | acWait (n : Nat) (resolve : Bool)
  /-- `_AsCompletedIterator.__anext__()` (`tasks.py:597-602`) of iterator `n`. -/
  | acAnext (n : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Whether calling the function makes a generator (else a coroutine). -/
def CoFn.isGen : CoFn → Bool
  | .sleep0 | .futAwait _ => true
  | _ => false

/-- Where a frame is: not started, running (`FRAME_EXECUTING`), finished (`FRAME_COMPLETED`/
`FRAME_CLEARED`), or suspended at one of the function's `yield`/`await` points with the locals
still needed after it (`it` is the iterator an `await` delegates to). -/
inductive FrSt where
  | fresh
  | running
  | done
  /-- `__sleep0` at its `yield` (`tasks.py:707`). -/
  | s0Yield
  /-- `Future.__await__` at `yield self` (`futures.py:299`). -/
  | faYield (fut : V)
  /-- `sleep` in `await __sleep0()` (`tasks.py:713`), delegating to the generator `it`. -/
  | slZero (it result : V)
  /-- `sleep` in `return await future` (`tasks.py:725`), delegating to `it`, with `h` for the
  `finally`. -/
  | slFut (it h : V)
  /-- `_cancel_and_wait` in `await waiter` (`tasks.py:561`), delegating to `it`, with `fut`, `cb`
  and `cur_task` for the `finally`. -/
  | caw (it fut cb cur : V)
  /-- `wait` in `return await _wait(...)` (`tasks.py:441`), delegating to `it`. -/
  | wtAw (it : V)
  /-- `_wait` in `await waiter` (`tasks.py:527`), delegating to `it`, with `fs` for the `finally`
  and what follows, and the closure `_on_completion` (`V.onCompl n`), whose cells (`CW.wcl n`) are
  also `_wait`'s own `timeout_handle`, `waiter` and `cur_task` (cell variables, read through the
  cell at every use). -/
  | wtWait (it fs : V) (n : Nat)
  /-- `wait_for` in `await _cancel_and_wait(fut)` (`tasks.py:488`), delegating to `it`, with the
  `fut` that `ensure_future` returned. -/
  | wfCaw (it fut : V)
  /-- `wait_for` in `return await fut` inside `async with timeouts.timeout(timeout)`
  (`tasks.py:494-495`), delegating to `it`; `n` is the `Timeout` (`V.tmo n`) whose `__aexit__`
  the `async with` holds. -/
  | wfAw (it : V) (n : Nat)
  /-- `Queue.get` of iterator `n`'s queue in `await getter` (`queues.py:186`), delegating to `it`,
  with `getter` for the `except`. -/
  | qgAw (it getter : V) (n : Nat)
  /-- `_wait_for_one` of iterator `n` in `f = await self._done.get()` (`tasks.py:632`), delegating
  to `it`. -/
  | awAw (it : V) (n : Nat) (resolve : Bool)
  /-- `__anext__` in `return await self._wait_for_one()` (`tasks.py:602`), delegating to `it`. -/
  | anAw (it : V)
  deriving Repr, DecidableEq, Inhabited

structure Frame where
  fn : CoFn := .sleep0
  st : FrSt := .fresh
  deriving Repr, Inhabited

/-- An `asyncio.TimerHandle` (`events.py`): `_when`, `_callback`/`_args` (`None` after `cancel()`),
`_context`, `_cancelled`, `_scheduled`. -/
structure Timer where
  sched : Bool := false
  when : V := .none
  fn : V := .none
  args : Option (List V) := none
  ctx : V := .none
  cancelled : Bool := false
  loop : V := .none
  deriving Repr, Inhabited

/-- The cells of a `_wait` call's closure `_on_completion` (`tasks.py:497-520`): `counter` (the
one the closure rebinds, `nonlocal`), `return_when`, `timeout_handle`, `waiter`, `cur_task`. They
are `_wait`'s cell variables too (`LOAD_DEREF`/`STORE_DEREF` in both functions), and a cell can be
rebound from outside (`fn.__closure__[i].cell_contents = x`), so every use reads the cell. -/
structure WCl where
  counter : Int := 0
  rw : V := .none
  h : V := .none
  waiter : V := .none
  cur : V := .none
  deriving Repr, Inhabited

/-- The cells of a `shield` call's closures (`tasks.py:975-1016`): `inner`, `outer`, `cur_task`,
and the cells holding `_inner_done_callback` and `_clear_awaited_by_callback` (which
`_outer_done_callback` reads). -/
structure SCl where
  inner : V := .none
  outer : V := .none
  cur : V := .none
  innerCb : V := .none
  clearCb : V := .none
  deriving Repr, Inhabited

/-- The cells of a `gather` call's closure `_done_callback` (`tasks.py:838-904`): `nfinished`
(rebound by the closure, `nonlocal`), `nfuts`, `outer`, `children`, `return_exceptions`; and `cur`,
the closure's default argument `cur_task=cur_task` (`__defaults__`, evaluated at the `def`).
Scope: `nfinished`/`nfuts` hold `int`s. -/
structure GCl where
  nfinished : Int := 0
  nfuts : Int := 0
  outer : V := .none
  children : V := .none
  rexc : V := .none
  cur : V := .none
  deriving Repr, Inhabited

/-- `timeouts._State` (`timeouts.py:17-22`). -/
inductive TOSt where
  | created
  | entered
  | expiring
  | expired
  | exited
  deriving Repr, DecidableEq, Inhabited

/-- The member's `value` (`timeouts.py:18-22`). -/
def TOSt.value : TOSt → String
  | .created => "created"
  | .entered => "active"
  | .expiring => "expiring"
  | .expired => "expired"
  | .exited => "finished"

/-- A `Timeout`'s attributes (`timeouts.py:39-43, 92`): `_state`, `_timeout_handler`, `_task`,
`_when`, `_cancelling` (set by `__aenter__`; `none` before). Scope: `_state` holds a `_State`
member (a user who assigns anything else is out of scope). -/
structure TO where
  st : TOSt := .created
  handler : V := .none
  task : V := .none
  when : V := .none
  cancelling : Option V := none
  deriving Repr, Inhabited

/-- The cells of a `run_coroutine_threadsafe` call's closure `callback` (`tasks.py:1019-1039`):
`coro`, `loop`, `future` (cell variables of the call too, read through the cell at every use). -/
structure RCl where
  coro : V := .none
  loop : V := .none
  future : V := .none
  deriving Repr, Inhabited

/-- The `asyncio.Queue()` an `_AsCompletedIterator` holds as `_done` (`queues.py:45-56`, maxsize
`0`): `_queue` (the `deque` of items), `_getters` (a `deque` of futures), `_unfinished_tasks`, the
value of the `Event` `_finished`, and `_loop` (`_LoopBoundMixin`, `mixins.py:10-21`; `None` until
the first `_get_loop()`). `_putters` stays empty and `_is_shutdown` false (scope: the queue is
private to the iterator; no user code calls its methods). -/
structure AQ where
  items : List V := []
  getters : List V := []
  unf : Int := 0
  finished : Bool := true
  loop : V := .none
  /-- The `_getters` deque's `state` counter (`Modules/_collectionsmodule.c`: every append, pop
  and deletion changes it; `deque.remove` compares it after each `==`). -/
  gst : Nat := 0
  deriving Repr, Inhabited

/-- An `_AsCompletedIterator`'s attributes (`tasks.py:574-589`): `_done` (`q`), `_timeout_handle`,
`_cur_task`, `_todo` (a `set` object, `CW.sets`; `none` until `__init__` binds it) and
`_todo_left` (`none` until bound). Scope: user code does not rebind or delete these attributes
(it reaches the object only through the bound methods `__init__` hands out, and the methods it
calls), and `_todo_left` holds an `int`. -/
structure AC where
  q : AQ := {}
  th : V := .none
  cur : V := .none
  todo : Option Nat := none
  left : Option Int := none
  deriving Repr, Inhabited

/-- One answer of an attribute lookup on a group-8 object (`V.o8`): a value, or a fresh exception of
class `c` (an `AttributeError` makes `hasattr` false). -/
inductive AR where
  | val (v : V)
  | err (c : ECls)
  deriving Repr, Inhabited

/-- A group-8 object: its class name, whether its lookups are logged (the difftest's scripted
classes log every `__getattr__` call; real objects run no code), and for each attribute name the
answers of its successive lookups (the `j`-th lookup of that name gets item `j`, the last one
repeating). A name with no answers raises `AttributeError("'<cls>' object has no attribute
'<name>'")`. -/
structure O8 where
  cls : String := "O8"
  logged : Bool := true
  attrs : List (String × List AR) := []
  deriving Repr, Inhabited

structure CW where
  af : Nat → AF := fun _ => {}
  naf : Nat := 0
  cf : Nat → CF := fun _ => {}
  ncf : Nat := 0
  lp : Nat → Loop := fun _ => {}
  nlp : Nat := 0
  ex : Nat → ExcR := fun _ => { cls := .runtime }
  nex : Nat := 0
  sets : Nat → List V := fun _ => []
  nset : Nat := 0
  nctx : Nat := 0
  /-- `events._get_running_loop()`. -/
  running : V := .none
  /-- Calls of user callables `CB(k)`: `(k, argument)`. -/
  calls : List (Nat × V) := []
  /-- `CB(k)` raises a fresh exception of this class when called. -/
  raisers : List (Nat × ECls) := []
  /-- Messages `concurrent.futures._base.LOGGER` emitted (`exception`/`critical`). -/
  logged : Nat := 0
  /-- The `list` objects bound (now or once) to a future's `_callbacks`, by identity: their
  current elements, each a `(callback, context)` pair (`futures.py:242`). Scope: a callbacks
  list holds only such pairs. -/
  cbl : Nat → List (V × V) := fun _ => []
  ncbl : Nat := 0
  /-- `CB(k)`'s `__qualname__` hook (`CbMut`): `(k, (future, operation))`, the first entry for `k`
  counts. -/
  cbMut : List (Nat × (Nat × CbMut)) := []
  /-- `reprlib.recursive_repr`'s `repr_running` for `_future_repr` (future indices). -/
  reprOn : List Nat := []
  /-- `reprlib.aRepr`'s attributes (mutable module state). -/
  aRepr : RCfg := {}
  /-- `sys.get_int_max_str_digits()` (`0` is unlimited). -/
  maxStrDigits : Nat := 4300
  /-- The C library's `log10` (with the `errno` it leaves), which `math.log10` calls
  (`Modules/mathmodule.c:687-707`, `m_log10`). The platform is part of the world: every theorem
  quantifies over it, and the difftest uses the pod's (glibc's). The default is arbitrary. -/
  clog10 : PyLean.MathInt.CFun1 := fun x => (x, .zero)
  /-- Task attributes (`TK`) of future `i`. -/
  tk : Nat → TK := fun _ => {}
  /-- `tasks._current_tasks` (`tasks.py:1080`): `(loop, task)` pairs in insertion order. -/
  cur : List (V × V) := []
  /-- The members of `tasks._scheduled_tasks` (a `weakref.WeakSet`, `tasks.py:1075`) and of
  `tasks._eager_tasks` (a `set`, `:1076`), in the order they were added. This order is not an
  iteration order: an iteration is ordered by `irank` and a lookup by `pseq`. -/
  sched : List V := []
  eager : List V := []
  /-- `hash(o)` of a `str` (randomised per process) and of an object hashed by identity
  (`object.__hash__`, from its address). `int`, `bool`, `None`, `tuple` and `frozenset` hashes
  are computed (`TaskHash.lean`). -/
  hb : V → Int := fun _ => 0
  /-- `K(k).__hash__()`. Scope: it runs no other code (the data model requires a hash not to
  change during an object's lifetime, so CPython's cached entry hashes equal a recomputation). -/
  uh : Nat → UH := fun _ => .ok 0
  /-- The hash-table layout, which CPython derives from the hashes and the whole history of
  insertions, deletions and resizes and the model does not compute. `lay` counts the insertions
  into and deletions from the tables of `Tbl`; `pseq t lay h` is the sequence of slots a lookup of
  hash `h` in table `t` visits (`Objects/dictobject.c:1082-1121`, `Objects/setobject.c:221-249`),
  each named by the entry it holds: `(v, n)` is the `n`-th entry (in insertion order) whose key is
  `v`. The sequence may visit an entry more than once (the linear runs of `LINEAR_PROBES` and the
  perturbed jumps overlap) and in any order; it can change only at an insertion or a deletion (a
  deletion leaves a dummy slot, which a lookup skips, and renumbers the later copies of a key). A lookup visits
  the slots of `pseq` and then the entries of equal hash it did not name (`TaskHash.cands`).
  `irank n` ranks the members in the order of the `n`-th iteration of a set (`nit` counts the
  iterations). Every theorem quantifies over these, so it holds for every probe sequence and
  iteration order. -/
  lay : Nat := 0
  pseq : Tbl → Nat → Int → List (V × Nat) := fun _ _ _ => []
  nit : Nat := 0
  irank : Nat → V → Nat := fun _ _ => 0
  /-- The difftest's `K(k).__eq__` (`opsT` only) and its calls `(k, other)`. -/
  keq : Nat → KEq := fun _ => .ident
  eqLog : List (Nat × V) := []
  /-- The next value of `tasks._task_name_counter` (`itertools.count(1).__next__`, `tasks.py:34`). -/
  nameCtr : Nat := 1
  /-- What `format_helpers.extract_stack(sys._getframe(1))` returns in `Future.__init__` on a loop
  in debug mode (`futures.py:91-93`); the theorems quantify over it. -/
  dbgStack : List (String × Int) := []
  /-- The contexts that are entered (`ctx_entered`, `Python/context.c:234-256`). -/
  ctxOn : List Nat := []
  /-- The scripts of the difftest's coroutines `Co(k)` (only `TaskOps.lean` reads them). -/
  cos : Nat → List CoStep := fun _ => []
  /-- `list` objects (`V.lst`): their current elements. -/
  lists : Nat → List V := fun _ => []
  nlists : Nat := 0
  /-- `_GatheringFuture` attributes of future `i` (`GF`). -/
  gf : Nat → GF := fun _ => {}
  /-- How many `_wrap_awaitable` coroutine objects exist (`V.wrapAw`). -/
  nwrap : Nat := 0
  /-- The objects the difftest's `Co(k).close()` was called on, in order. -/
  closed : List V := []
  /-- Frames of `V.frame` objects. -/
  frames : Nat → Frame := fun _ => {}
  nframe : Nat := 0
  /-- `TimerHandle`s (`V.timer`). -/
  timers : Nat → Timer := fun _ => {}
  ntimer : Nat := 0
  /-- How many `functools.partial` objects exist (`V.partialRW`). -/
  npart : Nat := 0
  /-- `loop.time()` of the difftest's loops (`opsG3`), a `float`. -/
  clock : PyLean.Binary64.F64 := PyLean.Binary64.F64.zero false
  /-- Object identity of two equal values the model does not give an identity (an `int` outside
  the small-int cache, a `str`, a `float`, a tuple, a bound method, ...): `a is b` for such
  `a == b` (`pyIs`). Every theorem quantifies over it. -/
  isId : V → V → Bool := fun _ _ => true
  /-- The cells of the `_on_completion` closures (`V.onCompl`). -/
  wcl : Nat → WCl := fun _ => {}
  nwcl : Nat := 0
  /-- The cells of the `shield` closures (`V.shInner` and the others). -/
  scl : Nat → SCl := fun _ => {}
  nscl : Nat := 0
  /-- The cells of the `gather` closures (`V.gDone`). -/
  gcl : Nat → GCl := fun _ => {}
  ngcl : Nat := 0
  /-- `Timeout` objects (`V.tmo`). -/
  tos : Nat → TO := fun _ => {}
  ntos : Nat := 0
  /-- The cells of the `run_coroutine_threadsafe` closures (`V.rctsCb`). -/
  rcl : Nat → RCl := fun _ => {}
  nrcl : Nat := 0
  /-- The cell `custom_task_constructor` of the `create_eager_task_factory` closures
  (`V.eagerFac`). -/
  ecl : Nat → V := fun _ => .none
  necl : Nat := 0
  /-- `_AsCompletedIterator` objects (`V.aci`). -/
  acs : Nat → AC := fun _ => {}
  nacs : Nat := 0
  /-- Group-8 objects (`V.o8`) and the log of lookups on the logged ones, `(object, name)`. -/
  o8 : Nat → O8 := fun _ => {}
  galog : List (Nat × String) := []
  /-- `reprlib.recursive_repr`'s `repr_running` for `base_tasks._task_repr` (task indices). -/
  trOn : List Nat := []
  /-- `sys.stdout` and `sys.stderr`. -/
  sout : V := .none
  serr : V := .none
  /-- `FileW(k).write`: `wfail k = some (n, c)` makes its `n`-th call (from 0) raise `c()`;
  `wlog` holds the strings written, `(k, s)`, in order. -/
  wfail : Nat → Option (Nat × ECls) := fun _ => none
  wlog : List (Nat × String) := []
  /-- The world's `linecache` (the file system it reads, `Lib/linecache.py`): what
  `getline(filename, lineno, module_globals)` returns (a `str`) or the class of what it raises,
  and whether `checkcache(filename)` raises; `lclog` logs the calls' arguments in order. -/
  lcGet : V → V → V → Except ECls String := fun _ _ _ => .ok ""
  lcChk : V → Option ECls := fun _ => none
  lclog : List (List V) := []

instance : Inhabited CW := ⟨{}⟩

/-- Whether the model gives a value its own identity: references into the world (futures, loops,
exceptions, sets, contexts, lists, frames, timers, the difftest's objects, the coroutine objects
`_wrap_awaitable` makes, partial objects), the singletons `None`, `True`, `False`,
`NotImplemented`, and module-level functions. An `int`, `str`, `float`, tuple, `dict`, bound method or
closure value says nothing about which object holds it. -/
def hasIdentity : V → Bool
  | .int _ | .str _ | .flt _ | .bound .. | .tup4 .. | .tup2 .. | .ehctx .. | .stack _ | .tdctx ..
  | .checkCancel .. | .callSetState .. => false
  | _ => true

/-- `a is b` (`Py_Is`): for values with identity (`hasIdentity`), equality of the values; for
any other value, equality and `CW.isId` (equal `int`s or `str`s may be distinct objects; even
the small-int cache is not assumed, so every theorem holds for every identity relation). -/
def pyIs (w : CW) (a b : V) : Bool :=
  decide (a = b) && (hasIdentity a || w.isId a b)

/-! ### The state-and-exception monad (an exception is the raised object) -/

def M (α : Type) := CW → CW × Except V α

instance : Monad M where
  pure a := fun w => (w, .ok a)
  bind m k := fun w => match m w with
    | (w', .ok a) => k a w'
    | (w', .error e) => (w', .error e)

@[simp] theorem M.pure_run {α} (a : α) (w : CW) : (pure a : M α) w = (w, .ok a) := rfl
@[simp] theorem M.bind_run {α β} (m : M α) (k : α → M β) (w : CW) :
    (m >>= k) w = match m w with
      | (w', .ok a) => k a w'
      | (w', .error e) => (w', .error e) := rfl

def raise {α} (e : V) : M α := fun w => (w, .error e)
@[simp] theorem raise_run {α} (e : V) (w : CW) : (raise e : M α) w = (w, .error e) := rfl

def getW : M CW := fun w => (w, .ok w)
@[simp] theorem getW_run (w : CW) : getW w = (w, .ok w) := rfl
def modW (f : CW → CW) : M Unit := fun w => (f w, .ok ())
@[simp] theorem modW_run (f : CW → CW) (w : CW) : modW f w = (f w, .ok ()) := rfl

def capture {α} (m : M α) : M (Except V α) := fun w => let (w', r) := m w; (w', .ok r)
def rethrow {α} : Except V α → M α
  | .ok a => pure a
  | .error e => raise e

/-- Allocate an exception object. -/
def newExc (r : ExcR) : M V := fun w =>
  ({ w with ex := upd w.ex w.nex r, nex := w.nex + 1 }, .ok (.exc w.nex))

/-- `raise C(msg)` for a builtin class. -/
def raiseNew {α} (c : ECls) (msg : String) : M α := do raise (← newExc { cls := c, args := [.str msg] })
/-- `raise C()` (no arguments). -/
def raiseNew0 {α} (c : ECls) : M α := do raise (← newExc { cls := c })

/-- A `Py` result of a C helper as a world outcome: its `ValueError`/`OverflowError` is raised as a
new exception object (the only errors `math.log10` of a positive `int` and `int()` of a float
raise; anything else is unreachable here and exhausts the model's fuel). -/
def pyR {α} (r : Py α) : M α :=
  match r with
  | .ok a => pure a
  | .error (.valueError m) => raiseNew .valueE m
  | .error (.overflowError m) => raiseNew .overflow m
  | .error _ => raiseNew0 .modelFuel

def fuel {α} : M α := raiseNew0 .modelFuel

def getAF (i : Nat) : M AF := fun w => (w, .ok (w.af i))
def modAF (i : Nat) (g : AF → AF) : M Unit := fun w => ({ w with af := upd w.af i (g (w.af i)) }, .ok ())
def getCF (j : Nat) : M CF := fun w => (w, .ok (w.cf j))
def modCF (j : Nat) (g : CF → CF) : M Unit := fun w => ({ w with cf := upd w.cf j (g (w.cf j)) }, .ok ())
/-- The current elements of list object `r` (`CW.cbl`). -/
def getCbl (r : Nat) : M (List (V × V)) := fun w => (w, .ok (w.cbl r))
/-- An in-place change of list object `r`. -/
def modCbl (r : Nat) (g : List (V × V) → List (V × V)) : M Unit :=
  fun w => ({ w with cbl := upd w.cbl r (g (w.cbl r)) }, .ok ())
/-- `[]`: a new list object. -/
def newCbl : M Nat := fun w => ({ w with cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 }, .ok w.ncbl)
def getLp (l : Nat) : M Loop := fun w => (w, .ok (w.lp l))
def modLp (l : Nat) (g : Loop → Loop) : M Unit :=
  fun w => ({ w with lp := upd w.lp l (g (w.lp l)) }, .ok ())

/-- `contextvars.copy_context()`: a fresh context. -/
def newCtx : M V := fun w => ({ w with nctx := w.nctx + 1 }, .ok (.ctx w.nctx))
/-- `set()`. -/
def newSet : M V := fun w => ({ w with sets := upd w.sets w.nset [], nset := w.nset + 1 }, .ok (.set w.nset))
/-- `frozenset(xs)` for an already iterated `xs`. -/
def newFset (xs : List V) : M V :=
  fun w => ({ w with sets := upd w.sets w.nset xs, nset := w.nset + 1 }, .ok (.fset w.nset))

/-- `type(o).__name__`. -/
def typeName (w : CW) : V → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | .afut i => (w.af i).name
  | .cfut _ => "Future"
  | .loop _ => "HLoop"
  | .exc i => (w.ex i).cls.name
  | .set _ => "set"
  | .fset _ => "frozenset"
  | .ctx _ => "Context"
  | .ucb _ => "CB"
  | .duck _ => "Duck"
  | .checkCancel .. | .callSetState .. | .setStateFn => "function"
  | .bound .. => "method"
  | .tup4 .. => "tuple"
  | .ehctx .. => "dict"
  | .stack _ => "StackSummary"
  | .coro _ => "Co"
  | .gen _ => "generator"
  | .tdctx .. => "dict"
  | .ukey _ => "K"
  | .notImpl => "NotImplementedType"
  | .lst _ => "list"
  | .awt _ => "Aw"
  | .wrapAw .. => "coroutine"
  | .flt _ => "float"
  | .frame _ g => if g then "generator" else "coroutine"
  | .timer _ => "TimerHandle"
  | .srUnlessFn => "function"
  | .partialRW .. => "partial"
  | .releaseWaiterFn | .onCompl _ => "function"
  | .shInner _ | .shOuter _ | .shClear _ | .gDone _ => "function"
  | .tup2 .. => "tuple"
  | .tmo _ => "Timeout"
  | .rctsCb _ | .eagerFac _ => "function"
  | .aci _ => "_AsCompletedIterator"
  | .o8 k _ => (w.o8 k).cls
  | .fobj _ => "FileW"

/-- The message of a failed attribute lookup. -/
def attrMsg (ty name : String) : String := s!"'{ty}' object has no attribute '{name}'"

/-- The `AttributeError` of a failed attribute lookup. -/
def attrErr {α} (o : V) (name : String) : M α := do
  let w ← getW
  raiseNew .attribute (attrMsg (typeName w o) name)

/-- `isinstance(e, AttributeError)`. -/
def isAttrErr (e : V) : M Bool := do
  let w ← getW
  match e with
  | .exc i => pure ((w.ex i).cls = .attribute)
  | _ => pure false

/-- `isinstance(e, Exception)` (`except Exception:`). -/
def isExceptionObj (e : V) : M Bool := do
  let w ← getW
  match e with
  | .exc i => pure (w.ex i).cls.isException
  | _ => pure true

/-- Method and attribute dispatch, `bool()`, calls, iteration, `repr()`. See the module
docstring. -/
structure Ops where
  meth : V → Meth → List V → M V
  getA : V → Attr → M V
  setA : V → Attr → V → M Unit
  truth : V → M Bool
  callF : V → List V → M V
  /-- `a, b, c, d = o` -/
  unpack4 : V → M (V × V × V × V)
  /-- `list(o)` (iteration). -/
  iterL : V → M (List V)
  /-- `repr(o)`. -/
  repr : V → M String
  /-- `sorted(o)` (iteration and `__lt__` comparisons). -/
  sorted : V → M (List V)
  /-- `o[k]`. -/
  getItem : V → V → M V
  /-- `format_helpers._format_callback_source(o, ())` (`base_futures.py:30-31`). -/
  fmtCb : V → M String
  /-- `events.get_event_loop()`. -/
  getEventLoop : M V

/-- `raise o` (`raise self._make_cancelled_error()`): an object that is not an exception
raises `TypeError`. -/
def raiseObj {α} (o : V) : M α :=
  match o with
  | .exc _ => raise o
  | _ => raiseNew .typeE "exceptions must derive from BaseException"

/-! ## `Future` methods (`Lib/asyncio/futures.py`) -/

section Future
variable (P : Ops)

/-- One iteration of the `for` loop of `__schedule_callbacks` (`futures.py:182-183`):
`self._loop` is read again for every callback. -/
def schedEach (i : Nat) : List (V × V) → M Unit
  | [] => pure ()
  | (cb, ctx) :: rest => do
    let x ← getAF i
    let _ ← P.meth x.loop .callSoon [cb, .afut i, ctx]
    schedEach i rest

/-- **`Future.__schedule_callbacks`** (`futures.py:171-183`): `callbacks = self._callbacks[:]`
copies the elements of the list object; `self._callbacks[:] = []` empties that same object in
place (no code runs between the two reads of the attribute, so both reach list `r`). -/
def afSchedule (i : Nat) : M V := do
  let x ← getAF i
  match x.cbs with
  | none => attrErr (.afut i) "_callbacks"
  | some r => do
    let callbacks ← getCbl r
    if callbacks.isEmpty then pure .none
    else do
      modCbl r fun _ => []
      schedEach P i callbacks
      pure .none

/-- **`Future.cancel`** (`futures.py:156-169`). -/
def afCancel (i : Nat) (msg : V) : M V := do
  modAF i fun y => { y with logTb := false }
  let x ← getAF i
  if x.st ≠ .pending then pure (.bool false)
  else do
    modAF i fun y => { y with st := .cancelled }
    modAF i fun y => { y with cancelMsg := msg }
    let _ ← P.meth (.afut i) .scheduleCallbacks []
    pure (.bool true)

end Future

/-- **`Future.cancelled`** (`futures.py:185-187`). -/
def afCancelled (i : Nat) : M V := do
  let x ← getAF i
  pure (.bool (x.st = .cancelled))

/-- **`Future.done`** (`futures.py:191-197`). -/
def afDone (i : Nat) : M V := do
  let x ← getAF i
  pure (.bool (x.st ≠ .pending))

/-- **`Future.get_loop`** (`futures.py:132-137`). -/
def afGetLoop (i : Nat) : M V := do
  let x ← getAF i
  if x.loop = .none then raiseNew .runtime "Future object is not initialized."
  else pure x.loop

/-- **`Future._make_cancelled_error`** (`futures.py:139-154`). -/
def afMakeCancelledError (i : Nat) : M V := do
  let x ← getAF i
  if x.cancelledExc ≠ .none then do
    let exc := x.cancelledExc
    modAF i fun y => { y with cancelledExc := .none }
    pure exc
  else if x.cancelMsg = .none then newExc { cls := .cancelled }
  else newExc { cls := .cancelled, args := [x.cancelMsg] }

section Future2
variable (P : Ops)

/-- **`Future.exception`** (`futures.py:215-228`): `self._make_cancelled_error()` is looked up on
`type(self)` (`P.meth`). -/
def afException (i : Nat) : M V := do
  let x ← getAF i
  if x.st = .cancelled then raiseObj (← P.meth (.afut i) .makeCancelledError [])
  else if x.st ≠ .finished then raiseNew .invalidState "Exception is not set."
  else do
    modAF i fun y => { y with logTb := false }
    pure (← getAF i).exc

/-- `Future.result` (`futures.py:199-213`), for `ops0`. -/
def afResult (i : Nat) : M V := do
  let x ← getAF i
  if x.st = .cancelled then raiseObj (← P.meth (.afut i) .makeCancelledError [])
  else if x.st ≠ .finished then raiseNew .invalidState "Result is not ready."
  else do
    modAF i fun y => { y with logTb := false }
    let y ← getAF i
    match y.exc with
    | .none => pure y.result
    | .exc j => do
      modW fun w => { w with ex := upd w.ex j { w.ex j with tb := y.excTb } }
      raise (.exc j)
    | o => attrErr o "with_traceback"

/-- **`Future._log_traceback` setter** (`futures.py:120-124`). -/
def afSetLogTb (i : Nat) (val : V) : M V := do
  if ← P.truth val then raiseNew .valueE "_log_traceback can only be set to False"
  else do
    modAF i fun y => { y with logTb := false }
    pure .none

/-- **`Future.__del__`** (`futures.py:98-112`). -/
def afDel (i : Nat) : M V := do
  let x ← getAF i
  if !x.logTb then pure .none
  else do
    let exc := x.exc
    let ctx := V.ehctx s!"{x.name} exception was never retrieved" exc (.afut i)
      (if x.srcTb.isEmpty then none else some x.srcTb)
    let _ ← P.meth x.loop .callExceptionHandler [ctx]
    pure .none

/-- **`Future._asyncio_awaited_by`** (`futures.py:126-130`): the attribute is read again for
`frozenset(...)`. -/
def afAwaitedBy (i : Nat) : M V := do
  let x ← getAF i
  if x.awaitedBy = .none then pure .none
  else do
    let s := (← getAF i).awaitedBy
    newFset (← P.iterL s)

end Future2

/-! ### `reprlib.repr` (`Lib/reprlib.py:38-230`) -/

/-- `Py_UNICODE_ISSPACE` (`Include/cpython/unicodeobject.h`, `Objects/unicodetype_db.h`): the
separators of `str.split()`. -/
def pyIsSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
  n == 0x3000

/-- `s.split()` on a list of characters: the maximal runs of non-separators. -/
def pyWords : List Char → List (List Char) → List Char → List (List Char)
  | [], acc, cur => if cur.isEmpty then acc else acc ++ [cur]
  | c :: cs, acc, cur =>
    if pyIsSpace c then pyWords cs (if cur.isEmpty then acc else acc ++ [cur]) []
    else pyWords cs acc (cur ++ [c])

/-- The methods `Repr.repr1` can find as `getattr(self, 'repr_' + typename)`
(`Lib/reprlib.py:128-218`). -/
inductive RMeth where
  | tuple | list | array | set | frozenset | deque | dict | str | int | instance
  deriving Repr, DecidableEq, Inhabited

def rMethNamed : List Char → Option RMeth
  | ['t', 'u', 'p', 'l', 'e'] => some .tuple
  | ['l', 'i', 's', 't'] => some .list
  | ['a', 'r', 'r', 'a', 'y'] => some .array
  | ['s', 'e', 't'] => some .set
  | ['f', 'r', 'o', 'z', 'e', 'n', 's', 'e', 't'] => some .frozenset
  | ['d', 'e', 'q', 'u', 'e'] => some .deque
  | ['d', 'i', 'c', 't'] => some .dict
  | ['s', 't', 'r'] => some .str
  | ['i', 'n', 't'] => some .int
  | ['i', 'n', 's', 't', 'a', 'n', 'c', 'e'] => some .instance
  | _ => none

/-- `Repr._lookup` (`Lib/reprlib.py:39-49`): the module each built-in method is meant for. -/
def RMeth.lookup : RMeth → Option String
  | .array => some "array"
  | .deque => some "collections"
  | .instance => none
  | _ => some "builtins"

/-- The dispatch of `Repr.repr1` (`Lib/reprlib.py:73-91`) for a class named `tn` whose
`__module__` is `md`: a name containing a space is split on whitespace and rejoined with `_`;
a method found for a name in `_lookup` is used only for a class of the intended module. -/
def rlDispatch (tn md : List Char) : RMeth :=
  let tn := if ' ' ∈ tn then List.intercalate ['_'] (pyWords tn [] []) else tn
  match rMethNamed tn with
  | some m =>
    match m.lookup with
    | none => m
    | some md' => if md = md'.toList then m else .instance
  | none => .instance

/-- `type(o).__module__`. Scope: a `Future` subclass is never defined in the modules `builtins`,
`array` or `collections` (so `reprlib` never applies a built-in method to a future). -/
def typeModule (w : CW) : V → String
  | .none | .bool _ | .int _ | .str _ | .set _ | .fset _ | .tup4 .. | .ehctx .. | .bound .. | .gen _
  | .tdctx .. | .notImpl | .lst _ | .wrapAw .. | .flt _ | .frame .. =>
    "builtins"
  | .afut _ | .checkCancel .. | .callSetState .. | .setStateFn => "asyncio.futures"
  | .cfut _ => "concurrent.futures._base"
  | .ctx _ => "_contextvars"
  | .stack _ => "traceback"
  | .exc i => match (w.ex i).cls with
    | .user _ | .cfCancelledSub => "__main__"
    | .cancelled | .invalidState => "asyncio.exceptions"
    | .cfCancelled | .cfInvalidState => "concurrent.futures._base"
    | _ => "builtins"
  | .loop _ | .ucb _ | .duck _ | .coro _ | .ukey _ | .awt _ => "__main__"
  | .timer _ => "asyncio.events"
  | .srUnlessFn => "builtins"
  | .partialRW .. => "functools"
  | .releaseWaiterFn | .onCompl _ => "asyncio.tasks"
  | .shInner _ | .shOuter _ | .shClear _ | .gDone _ => "asyncio.tasks"
  | .tup2 .. => "builtins"
  | .tmo _ => "asyncio.timeouts"
  | .rctsCb _ | .eagerFac _ | .aci _ => "asyncio.tasks"
  | .o8 k _ => if (w.o8 k).logged then "__main__" else "builtins"
  | .fobj _ => "__main__"

/-- Python's slice index `k` for a sequence of length `n` (`s[:k]`, `s[k:]`). -/
def pyStop (n : Nat) (k : Int) : Nat := if k < 0 then (n + k).toNat else min k.toNat n

/-- `l[:k]` and `l[k:]`. -/
def sliceTo {α} (l : List α) (k : Int) : List α := l.take (pyStop l.length k)
def sliceFrom {α} (l : List α) (k : Int) : List α := l.drop (pyStop l.length k)

/-- `n * s` for a `str` `s` (empty for `n ≤ 0`). -/
def strMul (n : Int) (s : String) : String := String.join (List.replicate n.toNat s)

/-- The cut of `repr_int`/`repr_instance` (`Lib/reprlib.py:200-203, 214-217`): a string longer
than `m` keeps `i = max(0, (m-3)//2)` leading and `max(0, m-3-i)` trailing characters around the
fill value. -/
def rcut (m : Int) (fill : String) (s : String) : String :=
  let l := s.toList
  if (l.length : Int) > m then
    let i := max 0 (Int.fdiv (m - 3) 2)
    let j := max 0 (m - 3 - i)
    String.ofList (sliceTo l i) ++ fill ++ String.ofList (sliceFrom l (l.length - j))
  else s

/-- `str(exc)` for an exception object with no argument or one `str` argument (the only
`ValueError`s of this world). -/
def excStr (w : CW) (e : V) : String :=
  match e with
  | .exc i => match (w.ex i).args with
    | [.str m] => m
    | _ => ""
  | _ => ""

/-- `sub in s` for strings, on their characters. -/
def infixB (sub : List Char) : List Char → Bool
  | [] => sub.isEmpty
  | c :: cs => sub.isPrefixOf (c :: cs) || infixB sub cs

/-- The `islice` stop check (`Modules/itertoolsmodule.c`, `itertools_islice_impl`). -/
def isliceOk (m : Int) : Bool := 0 ≤ m && m ≤ 2 ^ 63 - 1

def isliceErr {α} : M α :=
  raiseNew .valueE "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize."

def rcfg : M RCfg := do pure (← getW).aRepr

/-- `Repr._join` (`Lib/reprlib.py:93-111`). -/
def rJoin (pieces : List String) (level : Int) : M String := do
  let c ← rcfg
  match c.indent with
  | .none => pure (", ".intercalate pieces)
  | ind =>
    if pieces.isEmpty then pure ""
    else do
      let indS ← match ind with
        | .int k =>
          if k < 0 then raiseNew .valueE s!"Repr.indent cannot be negative int (was {k})"
          else pure (strMul k " ")
        | .str s => pure s
        | .none => pure ""
      let sep := ",\n" ++ strMul (c.maxlevel - level + 1) indS
      let t := (sep.intercalate ("" :: pieces ++ [""])).toList
      let t := if indS.length = 0 then t.drop 1 else (sliceTo t (-(indS.length : Int))).drop 1
      pure (String.ofList t)

section RL
variable (P : Ops)

/-- `_possibly_sorted` (`Lib/reprlib.py:220-227`): `sorted(x)`, and on an `Exception`,
`list(x)`. -/
def possiblySorted (x : V) : M (List V) := do
  match ← capture (P.sorted x) with
  | .ok l => pure l
  | .error e => if ← isExceptionObj e then P.iterL x else raise e

/-- `Repr._repr_iterable` (`Lib/reprlib.py:113-126`); `f` is `self.repr1(·, level - 1)`. -/
def rIter (f : V → M String) (xs : List V) (level : Int) (left right : String)
    (maxiter : Int) (trail : String) : M String := do
  let n := xs.length
  if level ≤ 0 ∧ n ≠ 0 then pure (left ++ (← rcfg).fillvalue ++ right)
  else do
    if !isliceOk maxiter then isliceErr
    else do
      let pieces ← (xs.take maxiter.toNat).mapM f
      let c ← rcfg
      let pieces := if (n : Int) > maxiter then pieces ++ [c.fillvalue] else pieces
      let s ← rJoin pieces level
      let c ← rcfg
      let right := if n = 1 ∧ trail ≠ "" ∧ c.indent = .none then trail ++ right else right
      pure (left ++ s ++ right)

/-- The text of `Repr.repr_int` for an `int` whose `repr` refused the digit count
(`Lib/reprlib.py:194-199`): `k = 1 + int(math.log10(abs(x)))`, then
`L = sys.get_int_max_str_digits()`, then `<int instance with roughly {k} digits (limit at {L}) at
0x...>` (`0x?` stands for `id(x)`). `math.log10` of an `int` is `loghelper` → `loghelper_int`
(`Modules/mathmodule.c:1582-1612, 1614-1619, 1700-1705`; `MathInt.math_log10`) over the world's C
`log10` (`CW.clog10`): `log10(float(n))` when `n` converts to a float, else
`fma(log10(2.0), e, log10(x))` with `(x, e) = _PyLong_Frexp(n)`, all in binary64, so `k` is an
estimate (`reprlib.py:195-196`: "may be overestimated or underestimated"). `int()` of the float
is `PyLong_FromDouble` (`Objects/abstract.c:1533-1538` → `float___trunc___impl`,
`Objects/floatobject.c:862-866, 1790` → `Objects/longobject.c:469-498`): truncation, and
`OverflowError`/`ValueError` for an infinity/NaN. -/
def reprIntBig (k : Int) : M String := do
  let w ← getW
  let lg ← pyR (PyLean.MathInt.math_log10 w.clog10 (.int (k.natAbs : Int)))
  let t ← pyR (PyLean.Binary64.PyLong_FromDouble lg)
  let kk := 1 + t
  let md := (← getW).maxStrDigits
  pure s!"<int instance with roughly {kk} digits (limit at {md}) at 0x?>"

/-- `Repr.repr_int` (`Lib/reprlib.py:183-204`): `builtins.repr(x)`; a `ValueError` whose text
names `sys.set_int_max_str_digits()` (the int/str digit limit) gives
`<int instance with roughly k digits (limit at L) at 0x...>` with
`k = 1 + int(math.log10(abs(x)))` and `L = sys.get_int_max_str_digits()` (`0x?` stands for
`id(x)`), another `ValueError` fails the `assert`, any other exception propagates; otherwise the
`maxlong` cut. The text is `reprIntBig`. -/
def reprIntR (k : Int) : M String := do
  match ← capture (P.repr (.int k)) with
  | .error e =>
    let w ← getW
    let isVE : Bool := match e with
      | .exc j => decide ((w.ex j).cls = .valueE)
      | _ => false
    if isVE then
      if infixB "sys.set_int_max_str_digits()".toList (excStr w e).toList then reprIntBig k
      else raiseNew0 .assertion
    else raise e
  | .ok s => do
    let c ← rcfg
    pure (rcut c.maxlong c.fillvalue s)

/-- `Repr.repr_str` (`Lib/reprlib.py:174-181`). -/
def reprStrR (x : String) : M String := do
  let l := x.toList
  let c ← rcfg
  let s ← P.repr (.str (String.ofList (sliceTo l c.maxstring)))
  let c ← rcfg
  if (s.length : Int) > c.maxstring then do
    let i := max 0 (Int.fdiv (c.maxstring - 3) 2)
    let j := max 0 (c.maxstring - 3 - i)
    let s ← P.repr (.str (String.ofList (sliceTo l i ++ sliceFrom l (l.length - j))))
    let c ← rcfg
    let t := s.toList
    pure (String.ofList (sliceTo t i) ++ c.fillvalue ++ String.ofList (sliceFrom t (t.length - j)))
  else pure s

/-- `Repr.repr_instance` (`Lib/reprlib.py:206-218`): an `Exception` from `builtins.repr(x)`
gives `<{type(x).__name__} instance at 0x...>` (uncut); a `BaseException` propagates;
otherwise the `maxother` cut. -/
def reprInstR (x : V) : M String := do
  match ← capture (P.repr x) with
  | .error e =>
    if ← isExceptionObj e then do
      let w ← getW
      pure s!"<{typeName w x} instance at 0x?>"
    else raise e
  | .ok s => do
    let c ← rcfg
    pure (rcut c.maxother c.fillvalue s)

/-- The elements of a built-in container of this world, in iteration order (a dict's keys). -/
def contElems (w : CW) : V → List V
  | .tup4 a b c d => [a, b, c, d]
  | .set s | .fset s => w.sets s
  | .ehctx _ _ _ tb =>
    [.str "message", .str "exception", .str "future"] ++
      (if tb.isSome then [.str "source_traceback"] else [])
  | .tdctx _ tb => [.str "task", .str "message"] ++ (if tb.isSome then [.str "source_traceback"] else [])
  | _ => []

/-- **`Repr.repr1`** (`Lib/reprlib.py:73-91`) with the methods it dispatches to: `repr_tuple`,
`repr_set`, `repr_frozenset` (`:128-129, 140-151`), `repr_dict` (`:156-172`), `repr_str`, `repr_int`,
`repr_instance`. No object of this world is a `list`, `array` or `deque`, so those methods are
never selected (`typeModule`); the model sends them to `repr_instance`. -/
def rl1 (x : V) (level : Int) : M String := do
  let w ← getW
  let f : V → M String := fun e => if h : 0 < level then rl1 e (level - 1) else pure ""
  match rlDispatch (typeName w x).toList (typeModule w x).toList with
  | .int => match x with
    | .int k => reprIntR P k
    | _ => reprInstR P x
  | .str => match x with
    | .str s => reprStrR P s
    | _ => reprInstR P x
  | .tuple => do
    rIter f (contElems w x) level "(" ")" (← rcfg).maxtuple ","
  | .set => do
    if (contElems w x).isEmpty then pure "set()"
    else do
      let xs ← possiblySorted P x
      rIter f xs level "{" "}" (← rcfg).maxset ""
  | .frozenset => do
    if (contElems w x).isEmpty then pure "frozenset()"
    else do
      let xs ← possiblySorted P x
      rIter f xs level "frozenset({" "})" (← rcfg).maxfrozenset ""
  | .dict => do
    let n := (contElems w x).length
    if n = 0 then pure "{}"
    else if level ≤ 0 then pure ("{" ++ (← rcfg).fillvalue ++ "}")
    else do
      let keys ← possiblySorted P x
      let md := (← rcfg).maxdict
      if !isliceOk md then isliceErr
      else do
        let pieces ← (keys.take md.toNat).mapM fun key => do
          let kr ← f key
          let vr ← f (← P.getItem x key)
          pure (kr ++ ": " ++ vr)
        let c ← rcfg
        let pieces := if (n : Int) > c.maxdict then pieces ++ [c.fillvalue] else pieces
        let s ← rJoin pieces level
        pure ("{" ++ s ++ "}")
  | _ => reprInstR P x
termination_by level.toNat
decreasing_by omega

/-- **`reprlib.repr`** = `aRepr.repr` (`Lib/reprlib.py:70-71, 229-230`):
`repr1(x, self.maxlevel)`. -/
def rlRepr (x : V) : M String := do
  rl1 P x (← rcfg).maxlevel

end RL

/-- The difftest's `CB(k)` hook (`CbMut`) on future `i`: `fut._callbacks.clear()`,
`fut._callbacks.pop()` (`IndexError('pop from empty list')` on an empty list), `del
fut._callbacks`, `fut._callbacks = []` (which binds the attribute whether or not it exists); for
the other three a missing attribute raises `AttributeError`. -/
def applyMut (i : Nat) (m : CbMut) : M Unit := do
  match m, (← getAF i).cbs with
  | .rebind, _ => do
    let r ← newCbl
    modAF i fun y => { y with cbs := some r }
  | _, none => attrErr (.afut i) "_callbacks"
  | .clear, some r => modCbl r fun _ => []
  | .pop, some r => do
    if (← getCbl r).isEmpty then raiseNew .indexE "pop from empty list"
    else modCbl r List.dropLast
  | .del, some _ => modAF i fun y => { y with cbs := none }

section Future3
variable (P : Ops)

/-- `cb[k]` (`k` = `0`, `1` or `-1`) on list object `r`, read now: `IndexError` when out of
range (`list_subscript`, `Objects/listobject.c`). -/
def cbItem (r : Nat) (k : Int) : M (V × V) := do
  let l ← getCbl r
  let j := if k < 0 then (l.length : Int) + k else k
  match (if 0 ≤ j then l[j.toNat]? else none) with
  | some x => pure x
  | none => raiseNew .indexE "list index out of range"

/-- `base_futures._format_callbacks(cb)` (`base_futures.py:24-41`). `cb` is the list object `r`
that `_future_repr_info` passes (`:57`), bound to the local by identity: `size = len(cb)` is
taken once (`:26`); `cb[0][0]` is read when the first `format_cb` call's argument is evaluated;
`cb[1]` (`:36`) and `cb[-1]` (`:40`) index that same object after `format_cb(cb[0][0])` ran, so
an in-place change made by that call (`clear()`, `pop()`) is seen (an `IndexError` if the list
is now too short; another element if it shrank), while deleting or rebinding the future's
`_callbacks` attribute is not. `format_cb` is `Ops.fmtCb`. -/
def formatCallbacks (r : Nat) : M String := do
  let size := (← getCbl r).length
  let s ← if size = 0 then pure ""
    else if size = 1 then do P.fmtCb (← cbItem r 0).1
    else if size = 2 then do
      let a ← P.fmtCb (← cbItem r 0).1
      let b ← P.fmtCb (← cbItem r 1).1
      pure s!"{a}, {b}"
    else do
      let a ← P.fmtCb (← cbItem r 0).1
      let b ← P.fmtCb (← cbItem r (-1)).1
      pure s!"{a}, <{size - 2} more>, {b}"
  pure s!"cb=[{s}]"

/-- `base_futures._future_repr_info` (`base_futures.py:44-61`): `if future._callbacks:` (`:56`)
tests the list object's length and `_format_callbacks(future._callbacks)` (`:57`) passes that
object (no code runs between the two reads of the attribute). -/
def reprInfo (i : Nat) : M (List String) := do
  let x ← getAF i
  let info := [x.st.lower]
  let info ← if x.st = .finished then
      if x.exc ≠ .none then do pure (info ++ [s!"exception={← P.repr x.exc}"])
      else do pure (info ++ [s!"result={← rlRepr P x.result}"])
    else pure info
  let y ← getAF i
  match y.cbs with
  | none => attrErr (.afut i) "_callbacks"
  | some r => do
    let info ← if (← getCbl r).isEmpty then pure info else do pure (info ++ [← formatCallbacks P r])
    let z ← getAF i
    match z.srcTb.getLast? with
    | none => pure info
    | some fr => pure (info ++ [s!"created at {fr.1}:{fr.2}"])

/-- **`Future.__repr__`** (`futures.py:95-96`) = `base_futures._future_repr`
(`base_futures.py:64-67`) under `reprlib.recursive_repr()` (`Lib/reprlib.py:15-24`): a
re-entrant `repr` of the same future gives `'...'`; the key is removed in a `finally`. -/
def afRepr (i : Nat) : M String := do
  let w ← getW
  if i ∈ w.reprOn then pure "..."
  else do
    modW fun w => { w with reprOn := i :: w.reprOn }
    let r ← capture (do
      let info ← reprInfo P i
      let x ← getAF i
      pure s!"<{x.name} {" ".intercalate info}>")
    modW fun w => { w with reprOn := w.reprOn.erase i }
    rethrow r

/-- `Future.set_result` (`futures.py:261-271`), for `ops0`. -/
def afSetResult (i : Nat) (v : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let r ← P.repr (.afut i)
    raiseNew .invalidState s!"{x.st.name}: {r}"
  else do
    modAF i fun y => { y with result := v }
    modAF i fun y => { y with st := .finished }
    let _ ← P.meth (.afut i) .scheduleCallbacks []
    pure .none

/-- `Future.set_exception` (`futures.py:273-294`), for `ops0` (exception classes are not passed
in this world, so `:281-282` never fires). -/
def afSetException (i : Nat) (e : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let r ← P.repr (.afut i)
    raiseNew .invalidState s!"{x.st.name}: {r}"
  else do
    let w ← getW
    let e ← match e with
      | .exc j =>
        if (w.ex j).cls = .stopIteration then
          newExc { cls := .runtime, args := [.str ("StopIteration interacts badly with " ++
            "generators and cannot be raised into a Future")], cause := e }
        else pure e
      | _ => pure e
    modAF i fun y => { y with exc := e }
    let w ← getW
    match e with
    | .exc j => do
      modAF i fun y => { y with excTb := (w.ex j).tb }
      modAF i fun y => { y with st := .finished }
      let _ ← P.meth (.afut i) .scheduleCallbacks []
      modAF i fun y => { y with logTb := true }
      pure .none
    | o => attrErr o "__traceback__"

/-- `Future.add_done_callback` (`futures.py:230-242`) with `context=None`, for `ops0`. -/
def afAddDoneCallback (i : Nat) (fn : V) : M V := do
  let x ← getAF i
  if x.st ≠ .pending then do
    let _ ← P.meth x.loop .callSoon [fn, .afut i, .none]
    pure .none
  else do
    let ctx ← newCtx
    match (← getAF i).cbs with
    | none => attrErr (.afut i) "_callbacks"
    | some r => do
      modCbl r fun l => l ++ [(fn, ctx)]
      pure .none

end Future3

/-! ## `concurrent.futures.Future` (`Lib/concurrent/futures/_base.py`), for `ops0` -/

section CFut
variable (P : Ops)

/-- `_invoke_callbacks` (`_base.py:332-337`): iterates the live list; an `Exception` from a
callback is logged, a `BaseException` propagates. -/
def cfInvokeLoop (j : Nat) : Nat → Nat → M Unit
  | 0, _ => fuel
  | n + 1, k => do
    let c ← getCF j
    if h : k < c.cbs.length then do
      match ← capture (P.callF c.cbs[k] [.cfut j]) with
      | .ok _ => pure ()
      | .error e =>
        if ← isExceptionObj e then modW fun w => { w with logged := w.logged + 1 }
        else raise e
      cfInvokeLoop j n (k + 1)
    else pure ()

def cfInvoke (j : Nat) : M Unit := do
  let c ← getCF j
  cfInvokeLoop P j (c.cbs.length + 1) 0

/-- `Future.cancel` (`_base.py:359-376`). -/
def cfCancel (j : Nat) : M V := do
  let c ← getCF j
  if c.st = .running ∨ c.st = .finished then pure (.bool false)
  else if c.st = .cancelled ∨ c.st = .notified then pure (.bool true)
  else do
    modCF j fun y => { y with st := .cancelled }
    cfInvoke P j
    pure (.bool true)

/-- `Future.set_result`/`set_exception` (`_base.py:536-564`): `isRes` picks the field. -/
def cfSet (j : Nat) (isRes : Bool) (v : V) : M V := do
  let c ← getCF j
  if c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished then
    raiseNew .cfInvalidState s!"~{c.st.name}: <Future at 0x"
  else do
    modCF j fun y => if isRes then { y with result := v } else { y with exc := v }
    modCF j fun y => { y with st := .finished }
    cfInvoke P j
    pure .none

/-- `Future.add_done_callback` (`_base.py:403-422`). -/
def cfAddDoneCallback (j : Nat) (fn : V) : M V := do
  let c ← getCF j
  if !(c.st = .cancelled ∨ c.st = .notified ∨ c.st = .finished) then do
    modCF j fun y => { y with cbs := y.cbs ++ [fn] }
    pure .none
  else do
    match ← capture (P.callF fn [.cfut j]) with
    | .ok _ => pure .none
    | .error e =>
      if ← isExceptionObj e then do modW fun w => { w with logged := w.logged + 1 }; pure .none
      else raise e

end CFut

/-- `Future.set_running_or_notify_cancel` (`_base.py:495-534`). -/
def cfSetRunning (j : Nat) : M V := do
  let c ← getCF j
  if c.st = .cancelled then do
    modCF j fun y => { y with st := .notified }
    pure (.bool false)
  else if c.st = .pending then do
    modCF j fun y => { y with st := .running }
    pure (.bool true)
  else do
    modW fun w => { w with logged := w.logged + 1 }
    raiseNew .runtime "Future in unexpected state"

/-- `Future.result()`/`exception()` with no timeout (`_base.py:424-459, 461-493`): a future that
is not done waits on its condition forever (one thread), shown as fuel exhaustion. -/
def cfResult (j : Nat) (isRes : Bool) : M V := do
  let c ← getCF j
  if c.st = .cancelled ∨ c.st = .notified then raiseNew0 .cfCancelled
  else if c.st = .finished then
    if !isRes then pure c.exc
    else if c.exc ≠ .none then raise c.exc
    else pure c.result
  else fuel

/-- `Future._get_snapshot` (`_base.py:566-591`). -/
def cfSnapshot (j : Nat) : M V := do
  let c ← getCF j
  -- the unlocked fast path (`:580-581`), then the same test under the lock (`:587-588`)
  if c.st = .finished then pure (.tup4 (.bool true) (.bool false) c.result c.exc)
  else if c.st = .finished then pure (.tup4 (.bool true) (.bool false) c.result c.exc)
  else if c.st = .cancelled ∨ c.st = .notified then pure (.tup4 (.bool true) (.bool true) .none .none)
  else pure (.tup4 (.bool false) (.bool false) .none .none)

/-! ## Module functions (`Lib/asyncio/futures.py:311-466`) -/

section Mod
variable (P : Ops)

/-- `base_futures.isfuture` (`base_futures.py:13-21`): the class attribute test runs no user
code (classes by identity); the instance attribute read does (`P.getA`). -/
def clsHasBlocking : V → Bool
  | .afut _ | .duck _ => true
  | _ => false

def isfuture (o : V) : M Bool := do
  if clsHasBlocking o then do
    let b ← P.getA o .blocking
    pure (b ≠ .none)
  else pure false

/-- `isinstance(o, concurrent.futures.Future)`. -/
def isCF : V → Bool
  | .cfut _ => true
  | _ => false

/-- `isinstance(o, _PyFuture)`. -/
def isPyFut : V → Bool
  | .afut _ => true
  | _ => false

/-- **`_get_loop`** (`futures.py:311-320`). -/
def getLoopH (fut : V) : M V := do
  match ← capture (P.getA fut .getLoop) with
  | .error e =>
    if ← isAttrErr e then P.getA fut .loop
    else raise e
  | .ok g => P.callF g []

/-- **`_set_result_unless_cancelled`** (`futures.py:323-327`). -/
def setResultUnlessCancelled (fut result : V) : M V := do
  if ← P.truth (← P.meth fut .cancelled []) then pure .none
  else do
    let _ ← P.meth fut .setResult [result]
    pure .none

end Mod

/-- **`_convert_future_exc`** (`futures.py:330-337`): `type(exc) is ...` is an exact class test;
`exceptions.X(*exc.args).with_traceback(exc.__traceback__)` is a fresh exception with the same
`args` and `__traceback__`. -/
def convertFutureExc (exc : V) : M V := do
  let w ← getW
  match exc with
  | .exc i =>
    let r := w.ex i
    if r.cls = .cfCancelled then newExc { cls := .cancelled, args := r.args, tb := r.tb }
    else if r.cls = .cfInvalidState then newExc { cls := .invalidState, args := r.args, tb := r.tb }
    else pure exc
  | _ => pure exc

section Mod2
variable (P : Ops)

/-- `assert c` with no message. -/
def assertT (c : Bool) : M Unit := if c then pure () else raiseNew0 .assertion

/-- **`_set_concurrent_future_state`** (`futures.py:340-352`). -/
def setConcurrentFutureState (conc source : V) : M V := do
  assertT (← P.truth (← P.meth source .done []))
  if ← P.truth (← P.meth source .cancelled []) then do
    let _ ← P.meth conc .cancel []
  if !(← P.truth (← P.meth conc .setRunningOrNotifyCancel [])) then pure .none
  else do
    let exception ← P.meth source .exception []
    if exception ≠ .none then do
      let _ ← P.meth conc .setException [← convertFutureExc exception]
      pure .none
    else do
      let result ← P.meth source .result []
      let _ ← P.meth conc .setResult [result]
      pure .none

/-- **`_copy_future_state`** (`futures.py:355-370`). -/
def copyFutureState (source dest : V) : M V := do
  if ← P.truth (← P.meth dest .cancelled []) then pure .none
  else do
    assertT (!(← P.truth (← P.meth dest .done [])))
    let (done, cancelled, result, exception) ← P.unpack4 (← P.meth source .getSnapshot [])
    assertT (← P.truth done)
    if ← P.truth cancelled then do
      let _ ← P.meth dest .cancel []
      pure .none
    else if exception ≠ .none then do
      let _ ← P.meth dest .setException [← convertFutureExc exception]
      pure .none
    else do
      let _ ← P.meth dest .setResult [result]
      pure .none

/-- `_set_state` (`futures.py:388-392`). -/
def setState (future other : V) : M V := do
  if ← isfuture P future then copyFutureState P other future
  else setConcurrentFutureState P future other

/-- `_call_check_cancel` (`futures.py:394-399`). In
`source_loop.call_soon_threadsafe(source.cancel)` the callee `source_loop.call_soon_threadsafe`
is looked up first, then the argument `source.cancel`, then the call is made. -/
def callCheckCancel (source sourceLoop destination : V) : M V := do
  if ← P.truth (← P.meth destination .cancelled []) then do
    let w ← getW
    if sourceLoop = .none ∨ sourceLoop = w.running then do
      let _ ← P.meth source .cancel []
      pure .none
    else do
      let cst ← P.getA sourceLoop .callSoonThreadsafe
      let m ← P.getA source .cancel
      let _ ← P.callF cst [m]
      pure .none
  else pure .none

/-- `_call_set_state` (`futures.py:401-410`). -/
def callSetState (destination destLoop source : V) : M V := do
  let stop ← do
    if ← P.truth (← P.meth destination .cancelled []) then
      if destLoop ≠ .none then P.truth (← P.meth destLoop .isClosed [])
      else pure false
    else pure false
  if stop then pure .none
  else do
    let w ← getW
    if destLoop = .none ∨ destLoop = w.running then do
      let _ ← setState P destination source
      pure .none
    else do
      if ← P.truth (← P.meth destLoop .isClosed []) then pure .none
      else do
        let _ ← P.meth destLoop .callSoonThreadsafe [.setStateFn, destination, source]
        pure .none

/-- **`_chain_future`** (`futures.py:372-413`). -/
def chainFuture (source destination : V) : M V := do
  if !(← isfuture P source) ∧ !isCF source then
    raiseNew .typeE "A future is required for source argument"
  else do
  if !(← isfuture P destination) ∧ !isCF destination then
    raiseNew .typeE "A future is required for destination argument"
  else do
    let sourceLoop ← if ← isfuture P source then getLoopH P source else pure .none
    let destLoop ← if ← isfuture P destination then getLoopH P destination else pure .none
    let _ ← P.meth destination .addDoneCallback [.checkCancel source sourceLoop]
    let _ ← P.meth source .addDoneCallback [.callSetState destination destLoop]
    pure .none

/-- **`wrap_future`** (`futures.py:416-426`). -/
def wrapFuture (future loop : V) : M V := do
  if ← isfuture P future then pure future
  else if !isCF future then do
    let r ← P.repr future
    raiseNew .assertion s!"concurrent.futures.Future is expected, got {r}"
  else do
    let loop ← if loop = .none then P.getEventLoop else pure loop
    let newFuture ← P.meth loop .createFuture []
    let _ ← chainFuture P future newFuture
    pure newFuture

/-- **`future_add_to_awaited_by`** (`futures.py:429-454`), the pure-Python function
(`_py_future_add_to_awaited_by`, `:469`). -/
def addToAwaitedBy (fut waiter : V) : M V := do
  if isPyFut fut ∧ isPyFut waiter then do
    if (← P.getA fut .awaitedBy) = .none then do
      let s ← newSet
      P.setA fut .awaitedBy s
    let s ← P.getA fut .awaitedBy
    let _ ← P.meth s .add [waiter]
    pure .none
  else pure .none

/-- **`future_discard_from_awaited_by`** (`futures.py:457-466`), the pure-Python function
(`_py_future_discard_from_awaited_by`, `:470`). -/
def discardFromAwaitedBy (fut waiter : V) : M V := do
  if isPyFut fut ∧ isPyFut waiter then do
    if (← P.getA fut .awaitedBy) ≠ .none then do
      let s ← P.getA fut .awaitedBy
      let _ ← P.meth s .discard [waiter]
      pure .none
    else pure .none
  else pure .none

end Mod2

end PyLean.AsyncioFut.H
