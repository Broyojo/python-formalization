# revBZ: process.py (46 rows), queues.py (2 rows)

FAITHFUL 46 (44 + 2), HOLLOW 2. Queue.put: QueuePutAt and its English are unchanged and still hold; the new entry mpqueue-put-start-error is refuted by a sound example, so no verdict line.

## HOLLOW, both to be mended by a sentence or a small law
- get_n_children_alive: false for floats of is_alive() (sum() compensates). Add to cpprocess-manager-end: "is_alive() gives no float".
- _chain_from_iterable_of_lists: next() behind an exception, and what becomes of the lists. Mp/WorkEntries.lean and Ut/OpenEntries.lean have such a sentence.

## Limits that the English lacks
- cpFrame: "type() of an exception is a call of the outside" (:138, :182); it is missing in the list.
- cpFrame: "What `del` and `executor = None` release (:263, :267, :382, :392, :461, :562, :601) is not in the laws." Otherwise a worker that keeps the last result alive while it waits passes.
- cpFrame: NOT THE SHAPE for _broken: a float is a number, but the law says NOT THE SHAPE for it too (raiseBroken asks `plain`). Say "neither None, a bool, an int nor a text".
- cpFrame: NOT THE SHAPE is also reached when __format__() of a pid or an exit code gives no text and when __len__ of a dict gives no int.
- cpprocess-items: "_on_queue_feeder_error() is always called while an exception is handled; the law is for a caller that handles none, its calls stand without sys.exception()." The super() call prints that exception.
- cpprocess-manager-end: "the work ids can be hashed" (an id [] from items() is a TypeError on 3.15.2, the law puts it in the new dict).

## Refuted entry to be corrected
- mpqueue-feed-index-error: RoomBack still assumes `w.ask "is_exiting" [] s` WITHOUT the names, but feedTurn now asks it with sys.exception() = e. So the hypothesis says nothing about the call that is made, and RoomBack is false for a second reason (a process that ends), which the English excludes. Put `(handling e)` in the hypothesis (WrongFeed.lean). The example ixW stays good.

## The changed tests
- Objects among the texts of a traceback: stated, and format_exception never gives them. No common case went.
- is_alive() with `+`: bools are the majority; only the rounding of floats is not reached.
- Lazy items() and marked `{}`: only identity and the order of the asking; tuples and lists stay in the majority.
- Not in the difftest: a second next() behind an exception (take() ends there).

## Run on 3.15.2 with stand-ins
get_n_children_alive (floats, one bool, StopIteration of iter()), chain (behind an exception, state of the lists), _replace_dead_worker (5 cases), _ExceptionWithTraceback and _rebuild_exc on a real chain, the order of the errors of __init__, _check_system_limits, _force_shutdown with a bad operation.

## Not checked line by line
The proofs (..._iff), IterB, FmtA and hashOf below their signatures, the numbers of WrongManager/WrongExecutor worlds, textlibs_site.py; no difftest or Lean was run.

## Patterns
The laws follow the body step by step (kind A); the computed parts (texts, counts, new dict, order of the chained members) are written out. Gaps are in what follows an exception and in answers of odd kinds that the frame admits with "may give anything".
