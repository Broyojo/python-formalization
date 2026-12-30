# Review of synchronize.py (42 rows) and process.py (34 rows)
75 FAITHFUL, 1 HOLLOW.

## HOLLOW
- process.py:80 BaseProcess.__init__ (mpproc-life). Input: name left out, and iter(self._identity) raises StopIteration('z').
  Python 3.15.2 raises StopIteration('z') from __init__ (run on pc). StrAll (Pr/Proc.lean) wraps the whole `for`, the call "iter" too,
  so the law says RuntimeError('generator raised StopIteration'). The frame says that each call of the outside may raise anything, so this is in scope.
  A StopIteration of str(i) is a RuntimeError in both, and one of next() is the end in both.
  To mend: ask srcM/Source before the try, and put only the loop in tryL/Caught. Add StopIteration to what "iter" may raise in the
  difftest: Each.__iter__ (textlibs_cpprocess.py) raises only TypeError, so 100% agreement did not reach it.
  This input is exotic: _identity is a tuple unless a subclass overrides it. If you count that as a note, the row is otherwise exact.

## Missing or unclear limits (notes only)
- prFrame does not say that the names of parameters are left out; syFrame does. join(t=None) would pass.
- prFrame does not name the call "exc.code", the reading of e.code, as one of the outside.
- syFrame: the attribute reads in the finally clause of wait() do not have the handled exception in the log either; only operators and __index__() are named.
- "the sign of a nan is left out": F64 gives one canonical nan, so the payload is left out too.
- mpsync-semlock: the statement says "the text of forkT", a Lean name; the text itself should stand there (it is right in Sy/Sem.lean).

## Possible CPython bugs (main has the same two files today; no issue search was completed)
- _bootstrap(): sys.exit('text') in a child whose sys.stderr is None. The write raises AttributeError, exitcode was never set, and the finally
  clause hides that error behind UnboundLocalError for exitcode, before the streams are flushed. Reproduced on 3.15.2 with stand-ins.
  Setting exitcode = 1 before the write, as the other except clause does, would mend it. Low priority.
- Process(name=(1, 2)) is accepted, though the setter asserts a str, and then repr() is a TypeError. Low priority.

## Checked by running on 3.15.2 (stand-ins only)
wait() with True, False and KeyboardInterrupt; notify(2) with late sleepers; wait_for() with None, 0, -1, True, 0.0, nan, inf, 'a', 10**400;
_bootstrap() with 11 outcomes of run() and with sys.stderr None; repr() with 7 names; StopIteration in iter, next and str.

## Not checked
- Lean, lake and the difftests were not run; that the proofs build is taken from the branch.
- Windows branches were only read. No real semaphore, fork or server was used.
- The shared base (Pdb/Out, Ut, Sk, Wh, Mq, Cp, Cn) was read only where these laws use it, and not all of repW and the kinds.
- The wrong functions were counted against the notes and sampled, not all read.

Behind the review: the fault of BaseProcess.__init__ is mended in 593b703ba (init_wrong14); the row waits for a second review.
