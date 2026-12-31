# revCU: funcobject.c (73 rows) and classobject.c (18 rows): 91 FAITHFUL, 0 HOLLOW

Every law is an "if and only if" with the mirrored body, so a wrong function passes only where the outside record itself drops something. I compared each mirror with the C body and its callees.

## Least sure (counted FAITHFUL, exotic input)
- PyFunction_NewWithQualName, PyFunction_New, func_new_impl: a code object with CO_HAS_DOCSTRING and no constants.
  Input: `types.FunctionType(f.__code__.replace(co_consts=()), {})` where f has a docstring.
  Model: `firstConst = none` gives `__doc__` None, without a mark. CPython 3.15.2 ends with a segmentation fault (run once).
  The compiler never makes such a code, so this is a note. Mend: name it in fnFrame, or give NOT REACHED for this shape.
  If the rule is that every silent omission is a defect, these three rows are the ones to turn.

## Missing limits (one sentence each would do)
- PyFunction_SetClosure(f, NULL) is outside: C reads the type of NULL. Only the Lean comment says "always given".
- PyFunction_AddWatcher(NULL) is outside.
- A watcher that returns -1 without an exception, or 0 with one set, is outside.
- func_set_code: the step `warn` has category and text, but not the stack level (1).
- instancemethod ==: PyObject_RichCompareBool takes the same function as equal without calling `__eq__`; the English says "the truth of ==".

## Twin entries (they credit no row, so no verdict)
- fnc-method-twin says every attribute but `__doc__` is the same. For the real Python class this is false for names that a Python class or instance has itself.
  Run: f.__module__ = 'other'; `types.MethodType(f, 1).__module__` is 'other', the howto class gives '__main__'. `__dict__` differs too (f's against the instance's).
  The law uses one type lookup for both sides, which hides this. Mend: say in the English that names which only one of the two types has are left out.
- Not told either: the C constructor refuses a non-callable and None while the class takes both; `__reduce__`, ==, hash and repr are not in the class; `__get__` gives self in both.
- StaticMethod, ClassMethod and Function are mirrored as descriptor.rst and functools.py have them.

## Questions of the brief
- func_version: leaving it out is allowed. Its effect is on specialization only, it is named in fnFrame, and the five helper rows are excluded as no-behaviour. The dealloc, clear and traverse exclusions follow the policy of AGENTS.md.
- A watcher that clears another one during an event is named in fnFrame, with NOT REACHED for it.
- The other NOT REACHED marks (no function in a classmethod, no argument after the count check) are not reachable, because `__new__` stores the function before it runs other code.
- A raising watcher at DESTROY: two watchers on 3.15.2 gave the stated text, and the second one was called.
- Rows that already count (typeobj-*): only the English was read; nothing wrong was seen.

## Possible CPython bug
- The segmentation fault above looks like a memory-safety lead; today's main has the same lines in PyFunction_NewWithQualName. Not developed. Two issue searches found nothing.

## Not checked
- No Lean, lake or difftest was run. The proofs were read for shape only; seeds and percentages are the author's claim.
- FuncWrong.lean was read in part, WrapWrong.lean, MethWrong.lean and the C shim were not; the difftests in part.
- The definitions behind the typeobj-* entries.
