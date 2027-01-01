# Review CR: BaseEventLoop without its connections, 52 rows, commit f76d23abc

FAITHFUL 51, HOLLOW 1. Read only: no lake, lean or difftest was run.
Each law is an "iff": At a w s y holds exactly for the outcome (log and result) of the mirror, so only a wrong mirror or a wrong part under it could let a wrong function pass. I compared each mirror with its body line by line.

## HOLLOW: default_exception_handler (line 1851, aiobe-errors)
The entries write an exception as excObj, a tuple (class names, text); utFrame says so, and textlibs_pdbout.val does it. RepW shows such a value as a tuple.
- Input: default_exception_handler({'message': 'm', 'context': {'message': 'n', 'exception': ValueError('x')}}). CPython writes "context: {'message': 'n', 'exception': ValueError('x')}". The law writes (('ValueError', 'Exception', 'BaseException', 'object'), 'x') there.
- This is ordinary: call_exception_handler() makes this nested context each time that a handler of the user fails (seen on 3.15.2).
- Input: {'message': ValueError('q')}. CPython says "expected str instance, ValueError found"; the law says "tuple found".
- The difftest cannot see it: context() has only Exc objects, known by identity, and no nested context.
- Mend: ask the outside for the repr() of an exception, or give exceptions in a context a value that is no tuple (excV); add a nested context with a real exception to the test. A sentence that leaves it out would drop an ordinary case.

## To mend (no verdict depends on it)
1. Citations of Lib/asyncio/events.py are wrong for 3.15.2.
   - TimerHandle.__lt__ is at 162-165, not 150-153 (BeRounds.lean:11).
   - TimerHandle.cancel is at 190-193, not 171-174 (BeRounds.lean:31).
   - Handle._run is at 92-110, not 87-105 (BeRounds.lean:13).
   - The source field of aiobe-once says 87-105, 150-174.
2. DEBUG_STACK_DEPTH is at Lib/asyncio/constants.py:16, not 17 (aiobe-running).
3. The OverflowError of int / int is raised at Objects/longobject.c:4858, behind the cited 4607-4830 (aiobe-once, BeSched.lean:17).

## Missing limits
1. The same tuple for an exception stands in the repr() of _check_callback() and set_exception_handler(), when the callback or the handler is an exception by value. Nobody passes one, so these rows stay FAITHFUL; a sentence is enough.
2. aiobe-once, second law: "an exception, which Handle._run() tells" does not hold for SystemExit and KeyboardInterrupt, which end the round. The first law has them.
3. bothHold gives NOT THE SHAPE when two tuples, lists or bytes are ordered (GtZ, GeM). The frame does not name it. Only strange answers of time() or math.ulp() reach it.
4. __del__: the default of _warn was bound when the class was made, so a later patch of warnings.warn is not seen by it.

## Limits that are named, judged allowed
- An object as the answer of format_list(): the function gives a list.
- A container in __repr__(): only set_debug([1]) or an override gives one.
- A context with keys that are no texts: the documented keys are texts.
- _timer_cancelled_count that is no int; a _source_traceback that is a true value but no object.
- The operator of a right operand whose class is a subclass of that of the left one.

## Run on 3.15.2 (t.py)
Equal timers run 1, 3, 2, 4; the text of a duplicate loop; the nested context; the texts for a delay of None, 'a' and 10**400; close() twice; call_soon() on a closed loop. All agree with the entries, but for the two texts of the HOLLOW row.

## CPython
No bug found. Today's main was not looked at.

## Not checked
The build, the axioms and the difftests (only the generators were read). The theorems named _wrong in WrongRunBase.lean and WrongTasksBase.lean were not read one by one. Shared parts (F64, reprB, iterZ, isSpace) were taken as reviewed before.
