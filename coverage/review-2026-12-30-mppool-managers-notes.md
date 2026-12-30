# revBY notes

## HOLLOW
- Pool._get_tasks (mppool-lazy). islice_new has two texts. Size -1, a size above sys.maxsize or below -2**63, and a wrong type: "Stop argument for islice() ...". Size -2 to -2**63: "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize.". PieceSize has the first for all. Generator: textlibs_mpworkers.py, `_get_tasks`, only -1 below 0.
- The other rows of mppool-lazy do not depend on it: imap refuses a size below 1, and _map_async calls Pool._get_tasks as an outside call.

## Limits that the English lacks (each is a sentence to add; no verdict rests on them)
- mppool-lazy: "format 'n' is that of the C locale: no grouping, and a point." (imap, chunksize below 1)
- mpWorkFrame: "the iterator of an object has no __length_hint__ written in Python that list(), tuple() or f(*x) asks." (mppool-star, mppool-worker, mppool-give; mpMgrFrame has such a sentence)
- mppool-lazy: "an int subclass with a repr of its own, as an IntEnum, is not in the values": imap_unordered says `not <E.B: -3>`, imap `not -3` (run).
- mppool-lazy: "throw() and close() of the generators are not said."
- mppool-lazy: the statement names the ValueError of islice() without its text; give both texts.
- pyclbr-readmodule: "bytes and a bytearray are TypeError(...)" is not so for a bytearray without inpackage: that is the TypeError of its hash (run: "cannot use 'bytearray' as a dict key (unhashable type: 'bytearray')"). Put the bytearray into the clause about the hash too.

## Not checked line by line
- Proofs of the iff and Settled theorems: only the statements and that the entries are registered as proven. No build, audit or difftest was run; the gate has to confirm it.
- The shared helpers below the models (OpenS, TakeS, ForA, StrN, ReprV, ProcessOf) were read where a row leans on them, not all of their proofs.
- pyclbr: that the hash error of a bytearray comes before the rfind error in the model rests on the difftest.
- Counted rows on eqV, neV, reprN, strN: the change of the helpers was read (bytes == bytearray, floats in containers), and the result and iterator classes of pool.py; not every other user of the helpers.
- The wrong-function theorems were read by their statements.

## Patterns
- Law and generator share a blind spot when an argument check of C has two texts for two ranges. Same kind as the old indent_level defect: test -1, -2, -2**63, -2**63-1 for each int that goes to a C converter.
- The rest of the module is strong: failure answers, defaults, order and sys.exception() are in the log, so most wrong functions I tried fail.

## CPython (run on 3.15.2, ThreadPool(1), map_async(abs, [1, 2, 3], c).get(2))
- c = 0, -1, -5: [None, None, None] and no error. MapResult.__init__ takes a size <= 0 for "no task".
- c = 1.5, 2.0: get() never returns (TimeoutError here), as islice's ValueError is one failure and more are awaited.
- ThreadPool._wait_for_updates is never called: the thread's target is Pool._handle_workers, whose cls is Pool.
