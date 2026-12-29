# Review revAK: Lib/unittest/suite.py (30) and loader.py (20)

## Limits that the English lacks (entry id: sentence to add)
- unittest-suite-run: "A parent that is None, a number or a text has none of the attributes that _call_if_exists asks for." The present sentence speaks of the class of such a value. `_call_if_exists('a', 'index')` and `(5, 'real')` are TypeErrors on 3.15.2, None in the law; the callers only ask for _setupStdout and _restoreStdout.
- unittest-suite-base: "tests is read to its end before the first addTest: when a generator raises in the middle, the tests before it are not in the suite here, but they are in CPython." The statement says "so that those before an exception stay", which holds for exceptions of addTest only. The loader hands over a lazy map, so this deserves its own words.
- unittest-suite-base: "_tests is a list where addTest appends" (or mend the law; row is HOLLOW).
- unittest-suite-class, unittest-suite-module: "the class of None, of a number or of a text is known by its name" stands only in unittest-suite-run, but classOf and getK are used here too.
- unittest-loader-find: the source line of VALID_MODULE_NAME is 20, not 16 (entry source, header of LoaderFind.lean).
- unittest-loader-failed, -class, -name, -find: nothing is said about the class of self; errors for a missing attribute always name TestLoader.

## Points of the authors
1. iter(self): Iter still admits None or 5 as the answer of `iter`, with the outcome NOT THE SHAPE. The frame says that this tells nothing about Python, and iter() cannot give such an object (it raises TypeError itself), which the law has as an exception of `iter`. Right; narrowing the generator hides nothing.
2. All four limits are in the entries (loader-find; loader-discover three times). None leaves out a common case: discover is the only caller in the library and takes the whole list; `from None` changes only __suppress_context__.

## Patterns
- noField (cs "TestLoader") in addErr and packs; suite.py has the class as a parameter. One change of two definitions mends four rows.
- AppendTo uses IsList, which takes a tuple for a list; ClearAt uses listOf and is right. Other rows with AppendTo (outside this review: _log.py) should be looked at.
- On 3.15 `'..%s..%s' % (f(), g())` with a literal format makes the text of f() before g() is called; the models have this right.

## Checked on 3.15.2 (own scripts)
Subclass of TestLoader without super().__init__ (5 paths), errors = (), _tests = () / 'abc' / (1,) / None, lazy tests that raise, StopIteration and non-iterators from testNamePatterns.__iter__, '%s' % tuple texts, list.remove text, first letters of VALID_MODULE_NAME for all code points, \w against isalnum for all code points, second run of a suite.

## Not checked line by line
- The proofs (..._iff, not_obeys); only the propositions.
- UnicodeObj.unicodeLower, unicodeRepr, isAlnum and cutUtf8; KindX and the texts of EdgeAt; threeWay.
- The `worlds` of the wrong functions; textlibs_unittest.py and textlibs_pdbout.py behind the two difftests.
- No Lean, difftest or audit was run.
