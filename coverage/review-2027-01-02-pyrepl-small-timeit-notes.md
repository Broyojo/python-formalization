# rev38B: 28 rows, 25 FAITHFUL, 3 HOLLOW

## HOLLOW (run on 3.15.2, a.py and b.py)
1. timeit main (timeit-main): the law is right, one sentence is false.
   - Input: main(['-v', '-t', '0.000001']) with a sys.stdout whose write raises BrokenPipeError at the empty line after the callbacks.
   - CPython: the BrokenPipeError leaves main(). Lib/timeit.py:375-376 `if verbose: print()` stands outside the try of :369-373. tmmCount has it there too.
   - English: "An exception of any kind in one of these two, or in this empty line, is shown by t.print_exc(colorize=c), and 1 is given."
   - Mend: drop "or in this empty line" and say that an exception of the empty line goes on.
2. str_width (pyrepl-widths): the law is false for an unhashable argument.
   - str_width([]) -> TypeError "unhashable type: 'list'" (also {} and (1, [])). PkWidth none gives "ord() expected string of length 1, but list found".
   - functools.cache hashes c before the body runs. The test has only '', 'ab', None and 5 as wrong arguments.
   - Mend: a branch for an unhashable c before pkOrd and a generator case, or a sentence that leaves it out.
3. trace_text (pyrepl-trace): the law is false for a dict that is longer than limit.
   - trace_text({1: 2, 3: 4}, 1) -> KeyError 'slice(None, 1, None)'; Wh.cutM gives KeyError '[:limit]'. whFrame says dicts are covered.
   - Mend: the text of the slice, or a sentence that leaves a dict out.
   2 and 3 are wrong types that no caller passes: the least sure verdicts.

## Mended since the last review
attr_matches, _parse_makefile and _insert_printable_char: all sentences that were false are right now.

## Exclusion
trace() of emscripten (trace.py:20-25): `platform:` is true, the definition is under sys.platform == "emscripten" and needs posix._emscripten_log.

## Bug records
- rlcompleter-private-step: reproduced (30 names, c.__class__() to c._b()). Wrong lines: the comparison is at :180, not :185, and the first count is at :171-176, not :176-181, in 3.15.2. The entry agrees.
- sysconfig-pybuilddir-debug: reproduced; :139-140 and the cited lines of Platforms/ are right; gh-131761 is open. The entry of _get_pybuilddir agrees.
- main today has both comparisons.

## Missing limits, no verdict
- _parse_makefile: "PY_CFLAGS has no line but was asked for before" is an AssertionError only when os.environ has no PY_CFLAGS: with it, 'AB=$(PY_CFLAGS)\nCD=$(CFLAGS)' gives CD ''.
- parse_keys: a non-empty dict or set is NOT THE SHAPE; the frame implies it but does not name it.

## Possible CPython oddity (main has the same line)
- _pyrepl/input.py:95 (90 on main): unicodedata.category(key) == "C" is never true, since categories have two letters, so an unbound control key such as \x07 gets character_cls and not invalid_cls. The entry says so in its notes.

## Not checked
Proofs, build, audit, difftests; a debug build; Windows and emscripten; 3.10 to 3.14 and the fancycompleter reproducer on main; the theorems of the Wrong*.lean files; argparse's own texts (an outside here, two bad options were run: exit code 2).
