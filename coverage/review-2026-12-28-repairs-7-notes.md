# Limits that the English lacks (entry id: sentence to add)
- calstat-calendar-main-cmd, calstat-calendar-main-exact (why the row is HOLLOW): "A word with the text '==SUPPRESS==' is taken for argparse.SUPPRESS. A -w, -l, -s or -m whose text does not fit in memory (from 2**63 an OverflowError) is not modelled." CPython: `-t html --css ==SUPPRESS==` writes that name as the css; `-w 100000000000000000000` ends with OverflowError, the model gives a text.
- calstat-statistics-correlation-law: "The default of method, 'linear', is not in the statement: method is always given."
- calstat-statistics-covariance-any, calstat-statistics-correlation-any: the means are what the model's fsum(x)/n gives; only for items on one grid (MeanRounded) is this pinned to the rounded mean. fsum itself: mathint-fsum-whole, mathint-fsum-paths.
- asynciofut-cend: "The order in which module_clear drops the references is not stated."
- asynciofut-call-all: source `:264-287` for get_future_loop is wrong, it is :319-340 (entry and docstring in CAll.lean).
- pyio-bufferedc-read-generic: the sentence "and then, A quiet reader is ..." is garbled.
- json-tool-main-cmd, huge --indent: a limit of the statement as well as of the test (model gives a text, CPython OverflowError, exit 1). It is written in the notes, so FAITHFUL.
- corelibs-functools-partial-repr-c-law: "a type without __module__" is hard to make: `del P.__module__` is a TypeError on 3.15.2, and a class made without __name__ in its globals still gets 'builtins'. Not a gap.
# all_tasks: C and Python differ
C all_tasks() can leave out a task that runs in this very loop, if the task was made in another thread before the loop started. The statement describes C. The note calls this "by design / documented as not safe", which understates it: nothing runs concurrently here, and a user would call it a bug. I did not search the tracker.
```
import asyncio, threading
async def m(): print([t.get_name() for t in asyncio.all_tasks()], asyncio.current_task().get_name())
loop = asyncio.new_event_loop()
t = loop.create_task(m(), name="made-in-main-thread")
th = threading.Thread(target=loop.run_until_complete, args=(t,)); th.start(); th.join()
```
Output: `[] made-in-main-thread`. The same with the Python Task and _py_all_tasks (all.py here): `['made-in-main-thread']`. C all_tasks(loop) asked from the main thread has the task.
Second difference: C wants done() to be True itself, the twin takes any true answer (done() is 1: C lists it, twin does not). The twin asks for the loop first, then done().
# Checks on 3.15.2 for the last five rows
Mozilla and LWP files (heads with non-ASCII letters, nan, bad line after a good one, no domain, port_spec without port), make_cookies with five policies, nested and recursive partial_repr, Placeholder, a key that adds a keyword: all as the statements say.
# Not checked line by line
All Lean proofs (that the build passes is the gate's work); ArgMod/Plan.lean beyond take_action; json encoder and decoder models; calendar formatting classes; old statistics entries; PairNear, SqrtCore; TemplateLaw's exception statement; blocks/fill lemmas of BufCCalls; JarTuple/JarCookie (Cookie, One, Raises) and Wo.Reads, read only in their entries.
# Patterns
- One entry leaves out a limit that a sibling writes down (calendar against json).
- LWP: that a saved file reads back the same is said to be tested only; Mozilla has it proven (MozBack), with its limits.
