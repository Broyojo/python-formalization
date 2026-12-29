# Notes, revAO: 52 rows of Lib/unittest/async_case.py (16) and Lib/unittest/mock.py (36)

## Hollow (3)
- _check_signature: one conjunct ChecksigL for two closures that differ in `self, /`. State the closure of _check_signature over x :: args.
- _Call.__new__, _Call.__init__: "not looked at" is only a comment; the unused parameters are no arguments of the law. TestResult.__init__ in Ut/Result.lean carries its unused ones.

## English against proposition
- unittest-async-object: "or a tuple gives TypeError" is not in the law (`plain` leaves tuples out; the await of a tuple is an outside call). Take "or a tuple" out, or add the case. The text of 3.15.2 for a tuple is "'tuple' object can't be awaited".
- unittest-async-object: add "That asyncSetUp and asyncTearDown are coroutine functions, as _callAsync asserts, is not in the law: it says what awaiting them gives."
- unittest-mock-signatures: add "When NAME changes under NFKC, context[NAME] is a KeyError; here it is an exception of the call exec."
- unittest-mock-call-equal: add "Mocks and other objects with a len() of their own as other are left out."

## Narrowings named by the authors
- In the entries: StopIteration out of an await; coroutines run to their end; asserts on; == of non-empty containers is an outside call.
- Only in the difftest: answers of type() in _check_signature; tuples never pass isinstance(..., list); shared objects without bare values in __eq__. The laws do not need them, and no common case is lost.

## Checked on 3.15.2 (one short script)
Texts of await, _callCleanup, __del__, unpacking of a _Call with 0, 1, 4 members, sentinels (recursion, unhashable), % with tuples, _is_magic, tuple.__dict__, __eq__ with ANY and with names.

## Not checked line by line
- Proof scripts; the Lean side of the difftest (Ut/Diff.lean); firstU/secondU beyond pairs; Lean and the difftests were not run; the bug reproducers were not run.

## Leads in CPython
- create_autospec of a function whose __name__ was assigned a non-NFKC identifier (U+FB01) raises KeyError at mock.py context[name].
- create_autospec with a keyword as __name__ raises SyntaxError (already in the bug record for the name mock).
