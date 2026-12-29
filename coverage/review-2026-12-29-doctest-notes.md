# Lib/doctest.py, 47 rows: 43 FAITHFUL, 4 HOLLOW (old 4: all FAITHFUL; new 43: 39 and 4)

## The four HOLLOW rows: one cause
A call `o.m(args)` is one step of the model behind the arguments; Python looks m up before them.
- report_success, report_unexpected_exception, report_failure (doctest-case-runner): a result object without addSubTest.
- DocTestCase.tearDown (doctest-case): globs without update, and no _dt_globs.
Two sentences, or a lookup step for objects as HasMethod has it for None, mend all four:
- doctest-case-runner: "A result that is an object, a list or a dict has an addSubTest."
- doctest-case: "The globs of the test are a dict."
The difftest cannot see it: its results (Ob) and globs (Called) have every method.

## Limits that the English lacks (no verdict rests on them)
- doctest-case, `__eq__`: "That the classes of the two objects are the same is an input." (written in doctest-example only)
- doctest-case, `__hash__`: "hash gets a tuple; a list and a tuple are one value here." hash([...]) passes in the model.
- doctest-case-runner: the same for exc_info, which is a tuple.
- doctest-usage: "choices is the keys view of the table; it is known by its members."
- doctest-testmod, doctest-case: "REPORTING_FLAGS is 1984 (64 to 1024) and FAIL_FAST 1024; the module globals are not changed."
- doctest-script: "A tuple is told from a list for src of debug_script only."
- doctest-file-suite: "The names of the keyword arguments are different" is a hypothesis of DocFileSuiteLaw; it stands in the notes, and is a type invariant.

## Checked on python3 3.15.2
- The order in both format_failure: the compiled % reads and converts one value after the other, so the model is right (dis).
- Missing sys.argv, tuples for module and __name__, 15 values for set_unittest_reportflags, flags -5, -2000, 2**80, True for runTest, names None, 5, '', tuple; .pyc cases; 20 texts for script_from_examples; debug_script for 7 sources with and without pm; _test with .py, a missing module and a bad option.

## Not checked line by line
- The proofs (statements and definitions only); Lean was not run, and that the build passes is for the gate.
- ParseAt under script_from_examples (reviewed in doctest-parser); the frame of Pdb/*.lean beyond the definitions used.
- The difftest above line 1521, but for op_relative, op_runTest and equal.
- The other rows of the entries whose text was mended (doctest-modules, -runner-reports, -runner-run, -debugrunner).

## Patterns
- The laws of call-only bodies are the body in relational form with uniqueness proven; what the encoding leaves out is the weak spot: method lookup, tuple against list, a class test as an input.
- No input is computed in Python by the source's own expression; for `__eq__` the generator sets `same` by construction.
