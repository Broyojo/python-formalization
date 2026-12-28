# revK: pstats, Popen._execute_child, calendar.main

Limits that the English lacks (or model the case):
- pstats-names, -object, -select, -reports, -load, -add, -browser: "An int that is written (a line, a count) has at most 4300 digits; CPython raises ValueError for more." (pstats-sort too: a table set by hand)
- pstats-select, -reports, -browser: "A count that float() refuses (above 1e308) is not considered: tt/nc is an OverflowError." The present limit names times only.
- pstats-select, -reports, -browser: "re.compile fails only with PatternError." Better: model it, OverflowError ('a{99999999999999}') and RecursionError are one word away in the browser.
- pstats-sort: "Other objects are hashable; a list is a TypeError."
- pstats-load: "load_stats is said for a new object, whose table is empty."
- pstats-add: "The object itself is not among several items."
- subprocess-execute-child: "umask is an int or an object that cannot be compared with 0 (a float can)." and "the digits for int(_, 16) are at most 200 bytes."
- calstat-calendar-main-cmd, -exact: "-m so negative that the width leaves Py_ssize_t is an OverflowError and not modelled."
Minor, not a reason for a verdict:
- pstats-load: the exception of a bad item is always an Exception (init catches no BaseException, so 'Invalid timing data' would not be written).
- pstats-object: the order of all_callees is not said (it is seen by a caller that walks the dict).
- pstats-strip-callers and pstats-sampled-words are refuted entries; both rows also name proven ones.

With one digit-limit sentence in each of the seven entries these rows would hold: func_std_string, get_top_level_stats, strip_dirs, Stats.__init__, init, SampledStats.__init__, stats_factory, ProfileBrowser.__init__, do_add, do_read; with the count sentence too: get_stats_profile, print_line, print_call_line. The rest need the pattern, state, alias or hash repair.

Not checked line by line: the proofs; the bodies of the wrong functions (names and count only); LoadDiff.lean, Diff.lean and ExecDiff.lean; the last part of corelibs_pstats_load.py; corelibs_subprocess_exec.py beyond its umask cases; the 53 prefixes one by one; SubprocessStartRun; the calendar model outside the options, center and formatyear (the old review called it complete, the diff changes only the English and a citation).

Patterns:
- The laws themselves are good: relations with one solution, numbers on exact binary64, all stream failures, each class with its own branch. All HOLLOW rows come from inputs that the model answers wrongly.
- Generators never leave the ordinary range (counts up to 12345678901, lines up to 10, no unhashable word, no float umask, patterns that fail only with PatternError, self never an item), so 100% agreement says nothing there.
