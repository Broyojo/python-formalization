# Review of Lib/os.py, 54 rows: 48 FAITHFUL, 6 HOLLOW

## Sentences that the English lacks
- os-environ: "KeyError(key) is raised from None; __cause__ and __suppress_context__ are not said" (__getitem__, __delitem__). Dropping `from None` passes. Same for one branch of _fspath in os-paths.
- os-makedirs: "a path with more missing directories than the recursion limit is a RecursionError, before any mkdir; not covered" (makedirs, and renames through it). Checked with a copy of the body on stubbed split/exists/mkdir: 1500 levels, no mkdir made. The entry names RecursionError only for a splitting without an end.
- os-popen: "a subclass of str as command and of int as fd is not covered"; "a tuple as mode breaks the %" (both are HOLLOW now); "a wait that answers a tuple or a function is told as list in the TypeError of <<".
- os-popen: a function as mode of fdopen is told as `list`, CPython says builtin_function_or_method.
- os-exec-spawn-run, os-environ: "a StopIteration is not covered", if it is not modelled (three rows are HOLLOW for this).
- all: a list [bytes, ''] is the same value as b'' of the frame (V.truth, Pdb/Out.lean) and counts as false.
- os-paths: the call _Environ(...) is not in the log; the record Env5 with its five arguments stands for it.

## Patterns
- StopIteration: map, a generator and a generator expression are modelled as plain loops. The difftest raises only OSError kinds, KeyError, TypeError, AttributeError and the like there, so it cannot see it; add StopIteration to ERR and to the lists of Fn2.
- isinstance(x, str) and isinstance(x, int) are decided by the constructor in os-popen, but asked as a call for objects in os-environ and _fspath (str and bytes). The limit on answers that are not bool is there in os-makedirs, os-exec-spawn-run, os-environ and os-paths; os-popen has no isinstance call at all.
- The laws follow the shape of the bodies (each iff with the body); accepted under rule A/C as the bodies are orders of calls. The computed parts said apart: PublicOf (filter), PairsOf (dict), ShiftedAt (i * 2 ^ 8), LastApart.
- Lists and tuples are one value; os-exec-spawn-pass says so, so `list(args)` for the tuple in execl passes by a written limit.

## Not checked line by line
- the proofs (iff lemmas); Os/ExecWrong.lean beyond the first half and the headings of the rest, PopenWrong (second half read) and PathsWrong (headings only), PathsUse, rows' settled state by a build (only registry.tsv: the os-* entries seen are proven)
- difftest/textlibs_os.py was read, not run; the frame textlibs_pdbout.py was not read
- Windows branches, from the source only
