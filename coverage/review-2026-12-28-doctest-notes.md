# Lib/doctest.py, 66 rows: 62 FAITHFUL, 4 HOLLOW

## The four HOLLOW rows
- `_module_relative_path`, `DocTestRunner.__init__`, `DocTestRunner.run`: an attribute of a module that is not there gets the text of a class (`noAttr` with "sys" or "DocTestRunner"). Real text on 3.15.2: `module 'sys' has no attribute 'argv'`. `stdoutM` / `RedirectDispatchAt` in Dt/Help.lean has it right; use one helper for all.
- `_module_relative_path` also: `__name__` of the module a tuple (`%r` takes it apart).
- `DebugRunner.run`: self is not among the arguments of the call DocTestRunner.run.

## Limits that the English lacks (no verdict rests on them)
- doctest-runner-reports, -inner, -run, -stats, doctest-finder-*, doctest-results: "self has exactly this class; for a subclass the AttributeError for a missing attribute has the name of the subclass." (DebugRunner is such a subclass.)
- doctest-debugrunner: the same for `__str__`: a subclass whose `__init__` does not call the one above gives `'F' object has no attribute 'test'` (run).
- doctest-modules, doctest-finder-members, doctest-finder-test: "A text is a str itself, or an object of a subclass written as its text; another object is no instance of a subclass of str." (`_normalize_module(S('os'))` imports.)
- doctest-checker: "a text has characters below 1114112" is a hypothesis (Chars); it is a type invariant, but not told.

## The limits asked about
- "flags not below 0" (inner): not common; testmod and unittest give sums of flags. check_output is stated for negative ones too.
- DIVIDER's value: a class constant, no function row; tests can see it, so an entry could state it cheaply.
- exc.args: `BaseException.__new__` sets it, not this body. Fine.
- identity of equal dicts: `module.__dict__ is object.__globals__` is reached only when getmodule gives None; not common.
- summarize, order of names: Sorted fixes it and sorted_iff proves it is one order; insertion order fails. The missing refuted wrong function is no gap.

## Citations one line off
- Dt/Finder.lean and entries: `__init__` 849 (is 848), `find` 871 (870), `_from_module` 973 (972).

## How it was checked
- On python3 3.15.2: my own line-wise versions of the shapes in Parse.lean, Checker.lean and Finder.lean against the source's regexes: 150000 odd texts for _EXAMPLE_RE, _EXCEPTION_RE, _IS_BLANK_OR_COMMENT, _OPTION_DIRECTIVE_RE (options only), _INDENT_RE, the three re.sub patterns and the quote pattern; 200000 for the class pattern. No difference.
- Also run: SystemExit expected, SKIP, FAIL_FAST by directive, REPORT_ONLY_FIRST_FAILURE, KeyboardInterrupt leaving the flags, merge with itself, summarize, patched getlines with Unicode digits and 4301 digits.

## Not checked line by line
- The proofs (statements and definitions only); the helper laws of Pdb/*.lean beyond their definitions; the Unicode tables; strSplitlines and unicodeRepr (other modules); most of the 1518 lines of the difftest (read: _module_relative_path, __init__, __run, run, DebugRunner, str).

## Patterns
- Laws of call-only bodies are the body in relational form; uniqueness is proven for each, so any wrong function that changes a call, its order or an answer fails. Weak spots are what the encoding leaves out: an argument (self), or an error text by a shared helper.
- The difftest never takes away sys.argv or the module attributes in run, so it could not see the wrong texts.
