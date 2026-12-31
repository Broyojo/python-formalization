# Review of Cll and Sml (70 rows): 69 FAITHFUL, 1 HOLLOW

## HOLLOW
- Objects/call.c:14 null_error (ccall-results). Input: an exception is set already, e.g. in C
  `PyObject_CallFunctionObjArgs(PyObject_GetAttrString(o, "missing"), NULL)`: the AttributeError stays, there is no
  SystemError. The `if` at :16 is the only branch of the body. Model, law and difftest leave it out, so
  `_PyErr_SetString(...)` without the `if` passes. The twin in Objects/abstract.c (abstract-null-error-exact) has both cases.
  Mend: give nullError_ the exception that is set (Option), state both cases, add an operation to the difftest that calls
  with NULL behind an exception, and a wrong function "always SystemError".
  The callers with a NULL (_PyObject_CallFunctionVa and its three, the five method calls, object_vacall,
  PyObject_CallMethodObjArgs, PyObject_CallFunctionObjArgs) share the limit. I left them FAITHFUL: the branch is not in
  their bodies and the frame names it. A stricter reader could mark them; the same mend repairs all.

## Limits of the author
- _Py_CheckSlotResult not difftested: named, allowed (it ends the process). Read by hand: right.
- _PyObject_CallMethodFormat not difftested: named, allowed; one call of callmethod().
- MemoryError, RecursionError not difftested: named, allowed; order and texts read by hand: right.
- Only three deep laws for ordinary calls: allowed. The step laws give the exact arguments, number, bit and result.

## Sentences that are missing or not exact (notes only)
- Cll frame: "The calls begin without an exception set, as the source asserts". The source asserts this only in
  _PyObject_Call, _PyObject_VectorcallDictTstate, PyObject_CallObject and (debug) PyEval_CallObjectWithKeywords;
  not in _PyObject_VectorcallTstate, the format calls, object_vacall and the method calls.
- Cll frame names no MemoryError for the arrays only; new tuples (argstuple, kwnames) have none in the model either.
- Sml: in the free-threaded build reversed_next() keeps the sequence at the end (enumobject.c:460-462), so there the
  used-up SystemErrors do not occur. The frame speaks of the locks only.
- cell-object: the file name in the SystemError is __FILE__, so it depends on how CPython was built.
- simplenamespace-object: the deep law `attrs` is for an exact dict; pairs and other mappings have the step law only (said).

## Bug record corelibs-reversed-used-up-inside
- True: the reproducer prints REPRODUCED on 3.15.2 (run once here). Cause and lines are right; the quoted sentence is in
  Doc/builtins/stdtypes.rst:960-961. reversed_next() of main, fetched today, has the same lines.
- New as far as 11 searches show (reversed_next, reversed with SystemError, reentrant, exhausted, use after free, NULL seq,
  Py_BuildValue ...). Near: gh-101765 / GH-101769 (iter), gh-120608 / GH-120971 (reversed, threads), gh-154709 (dict).
- I did not run the reproducer on a build of main.

## Other leads
- reversed_next() hands its borrowed ro->seq to PySequence_GetItem() while a nested call can drop that reference; this may
  be a lifetime (memory-safety) question and was not developed.
- main has rewritten callmethod() (it looks the method up without a bound method), PyVectorcall_Call() (atomic load) and
  the clinic parts of cell and namespace; no fix of a wrong result was seen in the parts of the diffs that I read.

## Not checked
- lake, lean, Audit and difftests were not run; the 100% are the author's.
- Wrong.lean of both was read in part (heads and samples), the proofs only skimmed, Cll/Real.lean only its beginning.
- PyVectorcall_NARGS (the 41st row, modelled before) is not in verdicts.tsv; its law (n and n + 2^63 give n) looks right.
- The diffs against main were read only in their first 40 lines for each of call.c, cellobject.c and namespaceobject.c.
