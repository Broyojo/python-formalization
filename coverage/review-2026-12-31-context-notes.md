# Review of Python/context.c (67 rows) and hamt_node_bitmap_without: 68 FAITHFUL, 0 HOLLOW

## HOLLOW
None. Every function has a field of `Law` with no hypothesis on the outside, an equivalence with the exact result and state; so what counts is the mirror, and I found no difference from C.

## Closest to HOLLOW: the hypothesis Sane of the deep laws is too strong for the real interpreter
Sane.eq, .hash, .callback, .drop ask of ALL objects that the step changes no variable, and the fields of a variable include its cache. A step that only READS a variable writes the cache.
Example: Decimal("1") == Decimal("2") goes through CURRENT_CONTEXT to PyContextVar_Get (_decimal.c:1954). So with decimal in use Sane is false as written, though what the laws conclude stays true.
Also a watcher or `__del__` that calls var.get(). The text (`hyp`) says "change no variable", then speaks only of one "that SETS variables itself".
Not HOLLOW: the limit is written, the step by step laws have no hypothesis, and set/get/reset ask `==` of variables only.
Mend: ask Sane.eq and Sane.hash of the keys K only (asks_kp needs no more); let the other steps change a cache as long as Inv holds behind them; say "reads or sets" in the text.

## The cache over a whole history
- Stated for one step: each deep law starts from Inv and gives Inv again. There is no theorem over a list of calls.
- No law gives Inv back for: reset() that is refused or ends in LookupError, enter/exit that is refused, get() with LookupError at the level of the method, and the callable of run() (Inv behind it is a hypothesis).
  I see no way in which one of these breaks Inv. Mend: these cases as fields, or one inductive statement over all calls.
- Read by hand: only context.c writes ts->context and context_ver while a program runs (pystate.c clears at the end of a thread, _testcapi clear_context_stack is for tests). Another thread cannot make a cache wrong, there is one cache per variable and each set() overwrites it.
- Deep.reset has the hypothesis (old = none -> the variable has a value). For programs without re-entrancy it always holds: at most one unused token without an old value exists per variable and context. 20000 random programs gave no LookupError.
  The entry should say that this LookupError needs a finalizer that runs in the middle of set(); the difftest does not reach it.

## hamt_node_bitmap_without and the other changes of the branch
- The hypothesis on the recursion is gone. One is left, a slot for each bit, a type invariant. An empty child gives the named mark; withoutDeep shows that a well-formed tree has none.
- Wrong functions 1, 2, 4, 5, 6 use the real recursion; the third still uses the artificial recW, and the notes say so.
- newDeep, iterAll, Asks in AssocAt and WithoutAt, isIter/tuple/Same in Frozen, KeyError as its own key, "comes with the 17th child and stays down to 16", lines 424-425 and 1021: read, true.
- "each pair once" (GivesAll) allows anything between two calls that leaves this iterator as it is: right.

## Limits named by the author
- run() that raises under a watcher that always raises: run, SystemError "returned NULL without setting an exception". Doc/c-api/contextvars.rst:142-146 forbids such a watcher. Named, allowed.
- A context that has itself as a value, compared: RecursionError, run. The scope rule allows it. c == c.copy() for such a c is True (identity first), and the model says so too.

## Sentences that are missing (notes only)
- hash() of a Context or a Token is TypeError (unhashable), == of tokens is identity, ContextVar[int] and Token[int] are GenericAlias: type slots without a row, not in the English.
- _context_alloc and context_set_vars are in Law, but the English does not describe them.
- After tp_clear, token.var and repr() of a variable would meet NULL too; the frame speaks of a context only.

## Run on 3.15.2 (two small scripts)
All texts of ContextVar(...), Context(...), run, get, reset, item/in/get with a wrong key or a repr that raises, both failures of the exit while the callable raises, wrong types in the C API, watcher ids, None for the watcher in a new thread,
__exit__, `with`, a finalizer that sets the variable during set() and reset(), the base context of a thread run in another thread: all as the entries say.

## Possible CPython bugs
- 3.15.2 keeps only a borrowed reference to the mapping in contextvar_set and contextvar_del while the hamt code allocates, which looks like a memory-safety problem; main has fixed it (gh-148891, closed).
- Main also makes ContextVar() with Argument Clinic; the TypeError texts can differ there. Nothing new to report.

## Not checked
No build, audit or difftest was run; proofs were read in part, not compiled. A failing _PyContext_Init, tp_clear by the collector and the build without a GIL were read only. Wrong.lean was read in part.
