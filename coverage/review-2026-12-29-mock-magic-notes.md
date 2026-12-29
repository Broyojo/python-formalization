# Review of 50 rows of Lib/unittest/mock.py (lines above 1400)

## Limits that the English lacks
- unittest-mock-threading: "with the lock is written as __enter__ and __exit__ of the lock; the three arguments that __exit__ gets are not in the model" (__get_event, _increment_mock_call).
- unittest-mock-patch-dict-use: "_patch._active_patches is one list that is not replaced between the steps; the reading of it is no step."
- unittest-mock-patch-dict-wrap, unittest-mock-magic-values: "a function that is made is known by its place in the source and by what it keeps; that it is a new one at each call is not said" (setup entry has this sentence, these two do not; the English of _get_method says "a new function").
- unittest-mock-magic-values: "an object of a subclass of str counts as a text": as an object of its own the model gives it the TypeError of __name__, 3.15.2 takes it.
- unittest-mock-await-asserts: "two exceptions with one class and one text are one object" is only half said; it is wrong for remove() (HOLLOW row).

The three limits that the authors name are in the entries: await as one call (patch-dict-wrap, await-call), one thread (threading), iterables read to their end first (patch-dict-use, await-asserts, threading). None leaves out a common case.

## Patterns
- A list or dict made by the function and kept in an attribute: `listV []` and `.dict .nil` are values. newM/newV exist (used in _patch_dict._patch_dict), and the frame claims them for every made list or dict. Search other mock rows for `listV []` or `.dict .nil` inside Put, Keep, PutIn.
- memberEq uses `=` on values as `is`. The same helper is behind assert_has_calls (other reviewer, lines below 1400): the same counterexample should hold there with mock_calls.
- The difftest hides both: a list is shown without its identity (Kept, Table), and Failed gives each exception a number of its own.

## Checked against 3.15.2 (python3 on pc)
Names with %, tuples and None in _format_call_signature; unhashable names in _set_return_value; __name__ no text; _clear_dict and _patch_dict on str, None, bool, int; the self keyword; 'int' object can't be awaited; assert_has_awaits with two equal TypeErrors (raises, the model gives None); __kwdefaults__ and _mock_calls_events are not shared.

## Not checked line by line
The proofs (..._iff); the names of the wrong functions were read, not each proof; unicodeRepr, KindX and ReadK (prefix that is no text), zeroOf, unpackTwo, the parser of the difftest cases in Diff.lean; the audit itself.
