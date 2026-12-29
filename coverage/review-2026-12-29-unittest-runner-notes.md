# revAN: Lib/unittest result, signals, suite, loader, runner, main, __init__ (44 rows, mend14land): 33 FAITHFUL, 11 HOLLOW

## Rows that count already and whose laws changed
- _CapturingHandler.emit, TestResult.addSkip, TestResult.addUnexpectedSuccess: still right. Only AppendTo changed: a list gets the member, a tuple, text or dict gives the AttributeError for append, another object is asked for its own. Order, texts and the class c are as before. (emit names 'watcher' in the text also when only watcher.records is missing; _LoggingWatcher always has both.)

## HOLLOW rows by kind, and the one sentence that would do as a limit
- isinstance(x, str) decided by the model: main.__init__ (module), parseArgs (defaultTest). "module and defaultTest are not of a subclass of str". addTests asks isinstance as a call: the better way.
- An iterable read to its end before the loop: printErrors, printErrorList. "errors and unexpectedSuccesses are lists that no call changes meanwhile"; take 'one member at a time' out of unittest-text-result-errors, or prove it with LoopFrom.
- '%s' % obj (OneS asks str of each object): printErrorList, _getDiscoveryArgParser, _convert_select_pattern, loadTestsFromName. "an object on the right of % is not of a subclass of tuple".
- Hash and == of a set or dict decided by structure: _convert_select_pattern (dict with object keys), _find_tests, _find_test_path. "the answer of self._get_name_from_path is a text"; "a dict as pattern has no object among its keys".
- StopIteration of __len__ inside map(): run. "len() of the three does not raise StopIteration".
- str(attr) asked where CPython asks nothing: _WritelnDecorator.__getattr__. "attr is a str".

## Limits that the English lacks (no verdict depends on them)
- unittest-text-result: "a description of a subclass of str is out of scope" (getDescription gives NOT THE SHAPE; the English calls all that is 'no text' a TypeError).
- unittest-text-runner-durations: "a row that is a dict is out of scope" (SecondU gives NOT THE SHAPE); "a row that is an object gives all its members at once" (UnpackTwo; unpacking stops at the third).
- unittest-text-runner-durations: "'%.3f' of a tuple is a call of the outside too" ((1.0,) prints 1.000s under -v).
- unittest-package-names: that the answer is a set and not a list is only in the notes.

## The inputs that the authors narrowed
- Objects without rules as results of the runner: run admits any object; testsRun is a limit in the entry (int, bool, None, text). Leaves out no common case.
- progName tuple or list: the limit is written for _print_help only; for _getDiscoveryArgParser `cons` is a tuple, which is right, but a subclass of tuple is not covered.
- defaultTest iterables in one call: written in unittest-main-arguments; harmless, list() is complete before anything else is done.
- Exit code by its text: written; so sys.exit('5'), whose status is 1, is not told from sys.exit(5). Worth a conjunct of its own.
- The answers of _get_name_from_path (texts only in textlibs_unittest_loader.py): not written.

## Patterns
- Each law is a relational copy of the body with an iff; own specifications: FileDots, UpTo, DurRow (padding), IsSplit, FirstIn, PackageDirAt. Judged by rule A, and the texts and counts by rule B.
- The edge between values and objects goes wrong again: whatever Python decides for a subclass (isinstance, %, hash) has to be a call when the value is an object.
- OneS, Iter before a loop, and Counts-like maps are also used by rows outside this review; one search for OneS would find them.
- The difftests compute no expected value with the source's expression; op_writelnAttr alone alters an outcome (e.args[0] is a, then str(e)), which hid the __getattr__ difference.

## Not checked line by line
- The proofs, the worlds and bodies of the _wrong theorems (only their headings), Binary64 behind thousandths, unicodeRepr, cutUtf8, Bd.num, the encoders in Diff.lean.
- loader.py: only what the diff touches, the bodies of loadTestsFromModule, loadTestsFromName and the two finders; ValidName, OfFile and MkSkipped are taken from the last review.
- "Proven" is read from coverage/registry.tsv; no Lean, audit or difftest was run. Three short scripts ran on 3.15.2 for the witnesses. The unhashable name in _find_test_path is concluded from set.add, not run through that method.

## Least sure
- _find_test_path and _find_tests (a subclass has to override _get_name_from_path), _WritelnDecorator.__getattr__ (the frame says that a text is str() of the exception), _getDiscoveryArgParser, loadTestsFromName.
