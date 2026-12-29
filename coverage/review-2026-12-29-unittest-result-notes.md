# revAJ: 66 rows on mend13land: 63 FAITHFUL, 3 HOLLOW

## HOLLOW rows
- result.py addSubTest, result.py _is_relevant_tb_level: the model decides by structure where objects are admitted (keys of a dict, members of a list). One repair for both: ask when a key or member is an object, or a limit.
- signals.py _InterruptHandler.__init__: the nested default_handler is a name only; its behaviour has no conjunct.

## Limits or sentences missing in the English (for the HOLLOW rows a limit is one way to mend them; no other verdict depends on these)
- unittest-result-add: "a dict as err has no object among its keys" (needed if the model stays). "the old one gets the member" is not in the proposition: AppendBack says only that the new list stays; take it out or prove it.
- unittest-result-text: "a list or a dict as f_globals has no objects among its members or keys" (needed if the model stays).
- unittest-signals: "isinstance(d, int) is a call of the outside for an int too"; "that _results holds its keys weakly, and what its three methods do, is not said".
- unittest-assert-sequence: "a list is not told from a tuple but by type()" is out of date. A list has its length by itself now, but seq[i] of a list is still a call of the outside (itemM.itemsOf looks at tuples and texts only); say so, or let itemsOf use inner.
- utFrame: "is and id() of equal ints and texts are decided by value" (exctype is test.failureException, id(c) in seen).
- unittest-util-lists: that the two answers for sorted lists are the members of only one of them (the docstring) is stated nowhere; the law is the turns of the loop only. A further property, not a defect.
- etc-module: module_exec for a module without a state gives it one in the model (setM); C asserts that it has one. Add "the module has its state".

## Counted rows of case.py whose laws or frame changed
- Right: addCleanup, doCleanups, debug, _callCleanup, addTypeEqualityFunc, _getAssertEqualityFunc, assertIsInstance, assertNotIsInstance, assertIsSubclass, assertNotIsSubclass, assertSetEqual, TestCase.__eq__, and the truth test (V.tru, Truth).
- Right, but with an out-of-date limit and seq[i] of a list left to the outside: assertSequenceEqual (above).
- None found that is no longer right. The other rows that use the truth test were not read one by one again; the change of the test itself is right for a tuple, list, dict, text, int and None.

## Patterns
- Most laws are a relational copy of the body with an iff that leaves one outcome; util.py lines 17 to 33 (Cuts, Longest, IsMax) have specifications of their own.
- What is new and goes wrong is the edge between values and objects: a container of the value kind that holds objects.
- Functions made inside a function need a conjunct of their own; InnerRun and WithoutRunAt have one, default_handler has none.

## Easy bodies (6)
- Constant: flush, printErrors, startTestRun, stopTestRun, addSuccess. One field: stop.

## Not checked line by line
- The proofs, the bodies of the ..._wrong theorems, unicodeRepr, Bd.num, cutUtf8, the encoders in Diff.lean, the C difftest of module_exec. No Lean and no difftest was run; "proven" is read from coverage/registry.tsv.
- One script was run on 3.15.2: the witnesses of the two result.py rows, default_handler(1, 2) is None, slices of _shorten, StopIteration in a repr, one sorted_list_difference.
- PyModule_AddType, PyErr_NewException and PyType_FromModuleAndSpec are outside calls; their own C code was not read.

## Least sure
- addSubTest, _is_relevant_tb_level (unusual inputs), _InterruptHandler.__init__, _count_diff_hashable (Counter outside), sorted_list_difference (close to the body).
