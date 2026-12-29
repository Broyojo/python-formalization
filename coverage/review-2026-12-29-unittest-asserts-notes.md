# Lib/unittest/case.py, TestCase from line 774 (assertFalse to assertNotEndsWith)

## Limits that the English lacks
- unittest-assert-text (makes 5 rows HOLLOW): "prefix, suffix and tails: a list is not told from a tuple; CPython refuses a list for startswith/endswith and wraps it in _tail_type_check." Better: an input that says tuple or list, and a generator case (`either` and `tup` in difftest/textlibs_unittest.py never make a list).
- unittest-assert-message, -equal, -text, -almost, -sequence, -lines: "self.x is what the lookup of the attribute finds, the default of the class included; a state without failureException, longMessage, maxDiff or _diffThreshold is no TestCase." The laws say AttributeError for such a state; read as "not in the instance dict" that is false (vars(TestCase()) has none of them).
- unittest-assert-text: "the assert of assertRegex is not there under python -O; then the empty pattern is compiled."
- unittest-assert-text: a dict as prefix of a text gives the outcome NOT THE SHAPE; the limit names only an object and a tuple with one.
- unittest-assert-equal: "_type_equality_funcs is a dict" (NOT THE SHAPE otherwise).
- unittest-assert-collections, -lines, -sequence: "_common_shorten_repr gives two texts" stands only in -equal.
- Frame (Pdb/Out.lean V.truth): b'' is encoded as [bytes, ''], so a list or tuple of the class bytes and '' counts as false. assertTrue((bytes, '')) passes in CPython; the model fails it. Not counted as HOLLOW: it is a double use of one encoding in the shared frame, bytes are objects in this directory. It should be said, or the clause taken out for Ut.

## Citation
- unittest-assert-in-is: source says 1211-1235; assertIsNot ends at 1236.

## The three points
1. Floats: each operator call has its arguments, order and use of the answer in the law, 7 included, so wrong places, <, no abs, no shortcut fail for floats. What round(0.1, 7) is belongs to float. The limit is written.
2. Outside calls: arguments and use of the answers are stated for all of them, short=True included. What the helpers of util.py compute is not said, which is right for these rows.
3. Missing attribute: a statement is made (AttributeError of the class of self); see the limit above. No row withdrawn for it.

## Checked against python3 3.15.2
List prefixes and tails, (bytes, ''), `in` errors, isinstance/issubclass with a list, order of safe_repr and str in '%s ... %s' % (f(a), f(b)) (one after the other, as modelled; repr of places before safe_repr of diff), floats and nan, empty regex, no length, equal members of two types, extra elements, set/dict/count/multiline texts, DIFF_OMITTED, hasattr texts, longMessage False.

## Not checked line by line
Proof scripts; bodies of the *_wrong theorems (only their descriptions, and in full those of assertFalse, assertTrue and the edge and tail rows); StrSearch.strSplitlines, unicodeCapitalize, unicodeRepr; the contexts behind the raises methods; Lib/unittest/_log.py; no Lean and no difftest was run, "proven" is read from the registry and the theorem names.
