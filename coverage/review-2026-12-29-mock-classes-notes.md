# revAW: 22 rows of Lib/unittest/mock.py (22 FAITHFUL, 0 HOLLOW)

## Limits that the English lacks
- unittest-mock-nc-use: "_extract_mock_name: a name of a subclass of str is out of scope." The list of kinds of names leaves it out only by silence; Mock(name=Sub('x')) gives 'x', and the law for an object that stands alone gives the TypeError of join.
- unittest-mock-nc-use: "__dir__: a list in _mock_methods is written as a list that was there before (listV)." For a value of the form newV, as _mock_extend_spec_methods stores it, the law says NOT THE SHAPE. Better mended in extrasOf (use inner) than said.
- unittest-mock-nc-attributes and unittest-mock-signatures: "a function that is made is known by its place in the source and by what it keeps; that it is a new one at each call is not said." The English says "a new function" for the lambda of __setattr__ and for checksig; the propositions have no moment for them.
- unittest-mock-set-magics: "the iterable is read to its end before the first member is hashed." 3.15.2 stops reading when all names were found.
- unittest-mock-nc-make, unittest-mock-threading: "a name in kwargs is no parameter name" (unittest-mock-patch-dict-wrap has this sentence).
- unittest-mock-patch-dict-use: the new IndexError "cannot fit 'int' into an index-sized integer" (a text as the dict, an int key outside Py_ssize_t) is in the proposition, not in the English.

## The seven mended rows
All seven defects are gone in every statement that the row names, and the difftest now reaches them: exceptions with equal texts and a number, copied __defaults__, the moment of each stored list or dict. Nothing broke.

## Counted rows that the branch changed: all still hold
- _patch_dict._patch_dict, _unpatch_dict: noSetX agrees with 3.15.2 for 2**70, 2**63-1, -2**63, -2**63-1, True, None, and for an int as the dict (run).
- Kall and Magic: only limits were added. Threading._get_child_mock, __get_event, _mock_call, _increment_mock_call and the two waits: definitions unchanged. assert_called_with, assert_any_call and the await twins: excV is true and asked with !=, as before.

## Limits looked at that leave out no common case
- set order (the end state is the same); attributes that None, int or str have themselves (only m.return_value.real, wraps='text'); names of a list subclass; the type name in the error of join (a sentinel as name gives '_SentinelObject found').

## Checked against 3.15.2 (python3 on pc)
The five sets of names (16, 8, 7, 3, 91; 94 magics); the error texts of __getattr__, __setattr__, __delattr__, configure_mock, reset_mock(5) and (''), __dir__ of a tuple spec, seal, keywords self and cls, checksig without self, len() of an exception, misfit calls and awaits in both orders, unhashable members.

## Not checked line by line
The proofs (..._iff, decide); the worlds of the _wrong theorems (names and functions read); Ut/Diff.lean; sortNames, byName/Stable, splitC, cutUtf8, unicodeRepr; the difftest cases beyond those of my rows. No Lean, audit or difftest was run: "proven" is read from the entries and coverage/registry.tsv.

## Easy bodies
None is constant; _mock_extend_spec_methods and ThreadingMixin.reset_mock are nearly so.
