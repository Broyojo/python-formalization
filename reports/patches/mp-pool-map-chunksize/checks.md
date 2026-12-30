# Checks for the Pool.map chunksize fix

Date: 2026-12-30. Found while modelling `Lib/multiprocessing/pool.py` (bugs/textlibs-mppool-map-chunksize.yaml). `fix.diff` is against main
ae7ed28ad9. File it only after `mp-pool-map-stopiteration`: same file, and one PR per module at a time.

## Tests

Linux x86_64. Nothing was built: pool.py of the day and the new test were put over the `multiprocessing` and `test` packages of the existing main
build (2026-10-29), first on `PYTHONPATH`, with `-X frozen_modules=off`.

- The pool tests of test_multiprocessing_fork and _spawn (threads, processes, manager): 119 tests each, all pass with the fix. Without it only
  the new test fails, in each of the three kinds and for both chunk sizes.
- The reproducer gives `[None, None, None]` on 3.14, 3.15.2 and main.
- Not run: forkserver, a checkout, Windows, macOS, the full test suite.

## To know

- Code that passes 0 today and does not look at the result begins to raise. It never ran its function, so the error shows a real fault.
- The check comes after `list(iterable)`, so the iterable is read before the ValueError. `imap()` checks first, but the length is needed here
  for the empty case.
- `chunksize=2.0` never answers: the thread that hands out the tasks gets the error. Not changed here.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

Pool.map chunksize 0 returns None; Pool.map chunksize zero; Pool.map returns None list chunksize; multiprocessing chunksize negative; multiprocessing.pool chunksize ValueError;
chunksize must be positive pool. **No duplicate found.** Near: gh-50682 (closed; a hang on an empty list, which is where `chunksize = 0` comes from).
