# Review of Gcl, Frm (getvar), Slt, Mnw, branch next37land: 35 rows, 32 FAITHFUL, 3 HOLLOW

## HOLLOW
1. Python/frame.c 93 _PyFrame_ClearLocals (genclear-ownership): law `Emptied` and "empties each place below stackpointer" are false.
   The loop is `sp--; PyStackRef_XCLOSE(*sp);`, which takes the value and writes nothing (frame_tp_clear() uses PyStackRef_CLEAR, which writes NULL).
   Input: `def g(x): yield 1`, `o = g(v)`, `o.close()`: the pointer to v is still in the memory of o at the same offset, while the count of v is one less (read with ctypes on 3.15.2).
   The test does not see it: the shim reads only stackpointer of a cleared generator.
   Mend: let the places stay in model and law and say that their references are dropped; or define in the frame that a place at or above stackpointer has no meaning.
   The same `Emptied` stands in the Lean laws of _PyFrame_ClearExceptCode, gen_clear_frame, _PyGen_ClearFrame and gen_close. Their English ("dropped") is true and nothing
   reads these places, so I passed them for this point; one edit mends all. Whoever counts the Lean clause alone would fail them too.
2. Objects/genobject.c 464 gen_close (genclear-close-left): "it returns None with this exception set, and the next C function that is called is blamed" is false for an ordinary call.
   Input: `g = (lambda it: (yield from it))(It()); next(g); g.close()` with a close() of It that raises ValueError. Result: SystemError "<method 'close' of 'generator' objects> returned a
   result with an exception set" from g.close() itself (also for a bound method and in contextlib.closing()). Only a call site that was specialized before (500 calls) went on with None
   and blamed a later function. gen_close(), the C function, does return None. Mend: one sentence that tells both. genclear-close and gen-close-outcomes are right.
3. Python/slots.c 311 handle_first_run (slotiter-first), English only: "2. NULL in a slot that holds a pointer or a function: 'NULL not allowed ...'; for the slots where the table has it as deprecated, the warning".
   Input: {Py_tp_doc, NULL} or {Py_tp_token, Py_TP_USE_SPEC} in an array for a type: accepted without a warning (run on 3.15.2; Doc/c-api/type.rst:534 names such exceptions).
   The table has PROBLEM_ALLOW there and the Lean law is right. Mend: "Py_tp_doc and Py_tp_token may be NULL".

## Missing limits and sentences (notes only)
- mobjnew-create, step 4: "ends with a dot and m_name" is wrong for an m_name with a dot itself: only the part behind the last dot of the context is compared (import.c:917-918), so m_name 'pkg.ext' in
  the context 'vendor.pkg.ext' stays 'pkg.ext'. Also not said: a context that was used is reset to NULL. The step is outside in the law.
- mobjnew-slots, step 7: a Py_mod_create slot with NULL (deprecated) counts as no slot.
- mobjnew-end: the arguments visit and arg of m_traverse are not in the model, so the law does not say that they are passed on.
- assert_def_missing_or_redundant: `no-behaviour:` would fit better than `platform:`; the reason itself is true.

## Bug record corelibs-gen-close-lambda-exception-left-set
- True: the reproducer prints REPRODUCED on 3.15.2. `observed` is not what I get: the SystemError names close(), not sorted(). Title, summary and "in code that has nothing to do with the generator" need the
  distinction of item 2.
- Missing effects: `del g` loses the exception in silence (gen_finalize() sees a result), while the def generator reports it as unraisable; and an outer generator that delegates to the lambda generator gets
  GeneratorExit in place of the ValueError, which is lost.
- Cause right: flowgraph.c sets the bit for depth 1, and a lambda gets no StopIteration handler in codegen.c. Fix right: with err != 0 the slow way throws the exception into the handler of `yield from`,
  which raises it again. def, generator expressions and coroutines have depth 2 there and are not affected. gen_close() is the only reader of the bit; _gen_throw() has no such path (throw(GeneratorExit) is right).
- New: 7 searches of search/issues on this subject, none about it. main read today: the loop above is rewritten, the fast path is the same. Not run on main.

## Other CPython
- With slots alone, a module that a Py_mod_create function returns keeps md_token_is_def while md_token is replaced (also by NULL), so later readers may take it for a definition: possible crash, not developed. Same in main.

## Not checked
- No Lean, lake or difftest was run; I searched for sorry, axiom, native_decide and the like (none). Proofs were not replayed.
- The mnw functions were judged from the source, no C API call was run. Subinterpreters, PyABIInfo_Check() and the free-threaded build were not run.
- Of the shims I read that of Gcl; of the wrong functions I read those of Gcl, for Slt and Mnw the lists only.
