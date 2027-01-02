# Review rev37B: 35 rows, 32 FAITHFUL, 3 HOLLOW

## HOLLOW
1. WorkerContext.prepare (interpool-task). FipPrepare is one run: prepare(), then create_context(), then resolve_task(). It does not say what
   happens when. These two pass:
   - `def create_context(): return cls(resolve_task(initializer, initargs, {}))`: InterpreterPoolExecutor(initializer="x=1") is then no TypeError
     in the constructor (on 3.15.2 it is, and the English says "at once").
   - `ctx = cls(initdata)` in prepare() and `create_context = lambda: ctx`: all workers share one context (3.15.2: cc() is not cc()).
   Mend: a law of prepare() alone, which gives the two functions as values with what they hold, and one for each function (as
   futures-thread-context does); or a run of prepare() without the calls and one with create_context() called twice.
2. WorkerContext.run (interpool-task). `raise exc from wrapper` is RaiseE exc. Doc/library/concurrent.futures.rst:345-352 promises the __cause__;
   on 3.15.2 pool.submit(int, "zz").exception().__cause__ is an ExecutionFailed. `raise exc` passes. The frame names the limit, but the
   documented effect is not exotic. Mend: the cause in the outcome or log (ucHear_wrong21 and ufStep_wrong16 do so elsewhere).
   Other reviews took __cause__ as a limit where no document promises it; if that is wanted here too, this row is FAITHFUL.
3. UnboundItem.singleton (crossinterp-item). For class L with a name of 60 letters, singleton(L(), "m") on 3.15.2 is
   "replace() argument 2 must be str, not " and 50 letters; CipChange has `ty q` uncut, and ty is "the name of the type".
   English: singleton(b"q", "m") of a subclass with __doc__ None gives an object of a class "Unboundb'Q'Item", no error (so under -OO too).
   Mend: cut at 50 bytes of UTF-8; give the texts; say that bytes pass when there is no doc.

## The two mended rows
- create_dict: both defaults are in the ref() calls, and lclLater fixes which reference each function asks. Run: 2 -> 1 dicts when a thread
  ends, and the key is gone when the local dies. Mended.
- LibraryLoader.__getitem__: None, 5, True, bytes, PosixPath, a tuple and a name of 300 letters run, as the law says. Mended.

## Generator cases that were cut
- pyabc (names that are objects), interpool (a str() that raises), crossitem (repr with an address): each is named in its entry; none is ordinary.

## _py_abc and the C twin, run on 3.15.2: each named difference is right
Also there, and not in the list: a StopIteration of __subclasscheck__() for two different classes is a RuntimeError in Python and goes on in C.

## Missing sentences (notes only)
- crossinterp-flags: the last `else` of resolve_unbound (:106-107) cannot run; say so, as interpool-task does for its handler.
- crossinterp-flags: a set is unhashable too (TypeError); in the model an object is always hashed.
- crossinterp-flags: interpreters.queues.UNBOUND is another object and is refused by serialize_unbound().
- pyabc-checks: RuntimeError 'generator raised StopIteration' has the StopIteration as its cause.
- pyabc-checks: a registry that changes in the loop: the iterator is outside; say it.

## CPython: no new bug found. Main of today differs in _py_abc.py (an unhashable class is not cached) and in run() (a reference cycle of exc).

## Not checked
No lake build, no difftest. The shared lemmas and frames (Ut, Cp, Aio) were read only where these models use them; strSplitlines and
unicodeCapitalize were taken from their own entries. The registry that changes in the loop was not settled by a run (my test recursed).
Nothing was run on an Apple system; SystemLog was run on Linux with a list as the log.
