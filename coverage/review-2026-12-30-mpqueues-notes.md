# Review BX: Lib/multiprocessing/queues.py (34 rows: 32 FAITHFUL, 2 HOLLOW)

## The defect
- mpqueue-feed, mpqueue-thread: which exception is handled when onerror() / traceback.print_exc() runs is not in the log.
  Checked on 3.15.2 (chk.py here): a _feed that calls onerror(err, obj) behind the except clause satisfies every clause of
  FeedErr, and the default hook then prints `NoneType: None` in place of `ValueError: x`.
  Mu/Fin.lean:286 has the mark already (`handling e`); difftest/textlibs_mputil.py:138 logs sys.exception(),
  difftest/textlibs_mpqueues.py:50 does not, nor does the onerror object of queueFeed.

## English to correct or add
- mpqueue-put-get, notes: "block is asked for its truth twice" is wrong: three times on the timed path
  (:99, :104, :109; model truthM in queueGet, getTimed, pollTake). Say "up to three times", and that the
  UnboundLocalError comes when the second answer is false and the third true.
- mpqueue-joinable, statement: "None, a number and a float are a TypeError": add "a text, bytes, a dict, a set or another
  object is left out" (now only in the notes). Real answers, for the record: text and bytes AttributeError or ValueError,
  dict KeyError(slice(None, -2, None)), set TypeError.
- mpqueue-feed: say in the statement that errno.EPIPE is a parameter (now only in the notes).
- mqFrame: with statements: the lookup of __enter__/__exit__ on an object that lacks one is left out ("any other object is
  a context manager" says it, but a reader may miss that a tuple, list or bytes counts as one too).

## Judgement of the author's limits
- State of JoinableQueue a tuple, list, None or number: accepted, written down; a state comes from __getstate__.
- Pipe() and states unpacked in one step: accepted; only visible with an iterator that has side effects.

## NOT THE SHAPE, where reachable
- joinSetstate for other kinds (named); iter() of an outside object that answers no list (frame).

## Not checked line by line
- ReprB, FmtA and the decoding in the difftest base files (textlibs_site.py, textlibs_unittest*.py); F64.add, F64.sub and
  float_richcompare; PlusV clauses for texts, bytes, lists (not reachable from time.monotonic() + timeout with a number clock).
- Tactic proofs; that lake build passes; the 100% of the difftest is the author's claim. The queries in the bug YAML.
- __class_getitem__ (:301, :399) is an assignment, has no row and no law.

## CPython leads (plain bugs)
- put(): when the start of the feeder thread fails, the place taken by _sem.acquire() is never given back; Queue(1) is full
  for ever (c2.py here, 3.15.2). JoinableQueue.put() has the same code.
- _feed: the IndexError bug on record is real; the law of mpqueue-feed states the true behaviour, so it is honest.
- _feed: an exception of wait()/release() of the condition after an object was sent releases _sem once more for that object.
