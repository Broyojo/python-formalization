# Checks for the Pool.map fix

Date: 2026-12-30. Found while modelling `Lib/multiprocessing/pool.py` (bugs/textlibs-mppool-map-stopiteration.yaml). `fix.diff` is against main
ae7ed28ad9.

## Tests

Linux x86_64. Nothing was built: pool.py of the day and the new test were put over the `multiprocessing` and `test` packages of the existing main
build (2026-10-29), first on `PYTHONPATH`, with `-X frozen_modules=off`.

- The pool tests of test_multiprocessing_fork and _spawn (threads, processes, manager): 119 tests each, all pass with the fix. Without it only
  the new test fails, in each of the three kinds and for each chunk size.
- The reproducer: 3.14, 3.15.2 and main lose the results.
- A first version with a list comprehension passed StopIteration on. `imap(chunksize=2)` then gave an empty list without an error, so it was dropped.
- Not run: forkserver, a checkout, Windows, macOS, the full test suite.

## To know

- A maintainer may say that the builtin `map()` stops early as well. The answer: it gives a prefix, not a list with holes and moved results.
- Cost for a batch of 100,000 (release build): `abs` 1.4 ms before, 2.5 ms after; a Python function 3.8 ms before, 3.4 ms after.
- `imap(chunksize=1)` still ends early without an error. A maintainer may want this changed too.
- Open PRs in the same file: gh-160029 (SystemExit in a task). gh-158675 (open issue) is about `imap(buffersize=...)` after `close()`.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

multiprocessing Pool map StopIteration; Pool.map StopIteration results missing; mapstar StopIteration; multiprocessing Pool.map wrong results None;
multiprocessing pool worker StopIteration. **No duplicate found.** Near: gh-72882 and gh-72885 (closed; an error in the iterable, not in the function).
