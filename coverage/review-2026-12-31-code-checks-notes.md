# Review of Cst, Ccd, Gcl, Mnw, Slt, branch next38land: 31 rows, 29 FAITHFUL, 2 HOLLOW

## HOLLOW
1. Objects/codeobject.c 2127 code_returns_only_none and 2167 _PyCode_ReturnsOnlyNone (codebytes-only-none).
   Input: `def f(x, y): return x in y` (or `x == y`) with objects that CONTAINS_OP/COMPARE_OP is not specialized for. The instruction has one cache entry, its counter, directly in front of
   RETURN_VALUE. Read with _co_code_adaptive on 3.15.2, the low byte of the counter is 253 after 192 and 224 calls, 237 after 194, and 254 after 676, 708, ... (166 of 6000 calls; so about 1 in 32
   for a hot function; for `1 in [1]` too).
   _Py_GetBaseCodeUnit(co, i-1) then takes the entry for INSTRUMENTED_LINE, INSTRUMENTED_INSTRUCTION or ENTER_EXECUTOR and reads _co_monitoring or co_executors, which are NULL in an ordinary
   code object (instrumentation.c:649-662). Law and English say that the answer is 0 and that no exception is set.
   The limit: the frame says "what _Py_GetBaseCodeUnit() gives for that is outside", as if it always gave something; the notes say that the difftest does not ask. Both hide an ordinary
   function that has run often. By the scope rule that is inside.
   The skip is also wider than needed: for 233-236, 238-252 the function is total and gives no LOAD_CONST, so the answer is 0 and can be tested (shim base() writes 0, 0 for them).
   Mend: say in the entry that there is no answer when the entry in front of a return has the number 237 or 253 without monitoring data, or 254 without executors; let the law ask that the unit
   can be read (an Option for base, or a hypothesis with this name); test 233-236 and 238-252; consider a bug record.
   Who takes _Py_GetBaseCodeUnit() as wholly outside would pass both rows; mirror, loop and the other cases are right.

## Points of the last reviews
- Gcl, memory of the places: mended in model, law and English. gen_close with a lambda: mended; on 3.15.2 the ordinary call raises SystemError from close() with the ValueError as cause, and a call site
  that had closed one generator before went on with None ("thousands" is only an example).
- Slt: mended; tables for NULL, twice, type and static compared by script with pycore_slots_generated.h, no difference. The five slots in the sentence are exactly those of the table.
- Mnw: dotted m_name, used context, NULL in Py_mod_create: mended and true (import.c:913-924).

## Missing limits and sentences (notes only)
- genclear-ownership: a place of the value stack can hold a tagged int (the index of `for x in a_list: yield x`), which has no reference; only NULL is named as such. The Lean list `dropped` would have it.
- mobjnew-end: that visit and arg are handed on is not in the law (named). One more argument in World.traverse and World.visit would close it.
- codecount-unbound: names of a module or class body are read by LOAD_NAME and `super().x` by LOAD_SUPER_ATTR, so they are counted as unknown. It follows from the text, but an example would help.
- codecount-unbound: globalnames and attrnames as one and the same set is not covered. identify_unbound_names(): the MemoryError stands in the English, the law of this function has only -1.

## Possible CPython bug
- Item 1: a read through a NULL pointer, reachable where _PyCode_ReturnsOnlyNone() is called (crossinterp.c:915); possible crash, not run and not developed. main, read today, has the same code.
- gen_close() in main, read today: the fast path still does not look at err.

## Not checked
- No Lean, lake or difftest was run; proofs not replayed, only searched for sorry, axiom, native_decide (none).
- _PyCode_ReturnsOnlyNone() was not called in the state of item 1; only the counters were read.
- Module creation and slots were judged from the source, no C API call was run. Of the shims only base() of the cln shim was read. Free-threaded and JIT builds were not looked at.
- The older ids gen-close-outcomes, gen-close-fast-slow-agree, gen-close-idempotent: definitions read, their proofs not.
