# Review 38A: concurrent.interpreters, its queues, the interpreter pool (44 rows)
44 FAITHFUL, 0 HOLLOW.

## The three rows that were HOLLOW
- WorkerContext.prepare: mended. prepare() alone, create_context() and resolve_task() each have a law. 3.15.2: cc() is not cc(), same initdata;
  prepare('', ()) and InterpreterPoolExecutor(initializer="x=1") are a TypeError at once.
- WorkerContext.run: mended. "raise from" with both exceptions is a step of the log. 3.15.2: pool.submit(int,"zz").exception().__cause__ is an ExecutionFailed.
- UnboundItem.singleton: mended. A class name of 60 letters is cut at 50; b'q' without a doc gives the class Unboundb'Q'Item; None is the AttributeError.

## Stand-ins against the real modules
The laws hold for every answer of _interpreters and _interpqueues, so nothing real is shut out. Run with real ones: NotShareableError of
prepare_main(a=[1]), InterpreterNotFoundError of an unknown or closed id, ValueError of id -1, OverflowError of 2**70, an IntEnum as id,
close() twice and of main, QueueFull / QueueEmpty texts, a lost item for each of the three unbound items. All as the entries say.

## Missing sentences (notes, not HOLLOW)
- interqueues-unbound: a set is a TypeError too (create_queue(unbounditems=set())); the sentence names list, dict, bytearray and a tuple with one,
  so "everything else is NotImplementedError" is false for a set. crossinterp-flags names it. Sets are no values of the frame.
- interps-new, interqueues-make: when incref() or bind() raises, the new object is dropped and its __del__ calls decref() or release() for the id;
  the entries do not say that no finalizer is modelled here. Nothing was seen of it for unknown ids (the second exception is swallowed).
- The two tables are WeakValueDictionaries; the frame calls them "outside" and does not say that an object that is gone is made anew.
- interqueues-make: list_all() and unbounditems do not say that op 1 or 2 makes them raise (see below); it follows from "with its exceptions".
- interps-self: that the defaults of _decref() are bound when the class is made (gh-135729) is not in the law.

## Possible CPython bug (seen on 3.15.2; the same bodies are on main today)
A queue made with unbounditems=UNBOUND_ERROR or UNBOUND_REMOVE and seen from another interpreter: there q.unbounditems and
_queues.list_all() raise ItemInterpreterDestroyed or NotImplementedError, because _set_unbound(op) resolves the flag as if an item were lost.
list_all() fails as a whole. put() and get() work. A short search on GitHub for UNBOUND_ERROR, ItemInterpreterDestroyed and list_all found no report.
Known already: gh-153005, int(timeout) (0.9 is no wait, -0.5 is taken). The entries state today's behaviour.

## Not checked
Lean was not built and no difftest was run. Shared definitions (Ut, Aio, Sk, Ft: FmtA, EqZ, GeM, PlusAt, IntText) were taken as reviewed.
The race in list_all() (an interpreter that goes away between the two calls) was read only.
