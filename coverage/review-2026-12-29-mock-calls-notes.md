# revAR: unittest rows of mend15land

## Limits that the English lacks
- unittest-mock-call-matcher: "_call is a tuple or a _Call; its members are what tuple gives." (unittest-mock-call-equal says it, this entry does not.)
- unittest-mock-call-made: "cls is _Call or a subclass of it" (tuple.__new__ refuses another class).
- unittest-mock-assert-calls: "known by its classes and its text" hides that two exceptions with equal class and text become one object. That is a common case with a spec, so a limit would not save the row; mend it.

## Defects
- _check_signature: old defect (one conjunct for two closures) mended; new one, the __defaults__ copied to checksig. Run: f(b=1) gives None without self.
- assert_has_calls: memberEq starts with `a = b` on structures. The difftest uses shared objects or uniquely numbered exceptions, so equal texts of two objects never occur.
- _AnyComparer.__contains__: excObj is V.list [classes, text], so its size is 2. The difftest has no exception as a member.
- One pattern: an exception as a value is a pair without identity. Look at every other `excObj` that reaches ==, len() or iteration. AsyncMockMixin.assert_has_awaits (not my row) shares the any_order helper and should have the same defect.

## Counted rows that the branch changed: all still right
- loader.py loadTestsFromNames: now one name at a time, the next only after the load of the one before; the list is new; StopIteration of the iterator alone ends it.
- mock.py _SentinelObject.__repr__, _SentinelObject.__reduce__, _Call.__repr__: only the shared '%s' helper changed, which now takes a tuple subclass as the arguments of %. More exact than before.

## Limits looked at that leave out no common case
- self is an object that is asked; iterables are read to the end before the first question of the matcher; _find_tests is run to its end at once; the name of a path is a str itself; list(defaultTest) is one call.
- The narrowing of the difftests to "a plain tuple at the second read of a list" and "text as a recorded event" was seen only in the difftest, not in an entry.

## Not checked line by line
- Proofs, the worlds of the _wrong theorems, Ut/Diff.lean. printErrors, printErrorList, __getattr__, _convert_select_pattern and _getDiscoveryArgParser were judged mostly from the changes since the last review.
- Lean, the audit and the difftests were not run; "proven" is read from coverage/registry.tsv.

## Easy bodies (8; _check_spec_arg_typos is nearly one)
- Base.__init__, mock_add_spec, _MockIter.__init__, _MockIter.__next__, _format_mock_call_signature, _mock_check_sig, _mock_call, _Call.__init__

## CPython leads
- assert_any_call on a mock with a spec raises TypeError "object of type 'TypeError' has no len()" when a recorded call does not fit the signature.
- assert_has_calls(any_order=True) does not find a recorded call that does not fit the signature, although that very call was made.
- type(mock)._mock_check_sig has the __defaults__ of the spec function, so self can be left out (harmless).
