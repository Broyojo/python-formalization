# Checks for the ShareableList index fix

Date: 2026-12-30. Found while modelling `Lib/multiprocessing/shared_memory.py` (bugs/textlibs-mpshm-list-negative-index.yaml). `fix.diff` is against
main 1fb2a2715d. File it when no other multiprocessing PR of ours is open.

## Tests

Linux x86_64. Nothing was built: shared_memory.py of the day and the new test were put over the `multiprocessing` and `test` packages of the existing
main build (2026-10-29), first on `PYTHONPATH`, with `-X frozen_modules=off`. That test package is older than the current one, which has one more
ShareableList test.

- The shared memory tests of test_multiprocessing_fork and _spawn: 19 each, all pass with the fix. Without it only the new test fails.
- The reproducer gives the same wrong output on 3.14, 3.15.2 and main.
- Not run: a checkout, Windows, macOS, the full test suite.

## To know

- Open PRs in the same class: gh-163052 (empty text; other lines), gh-144559 and gh-145266 (trailing null bytes), gh-31467 (new layout, stale since
  2022). None of them checks the index. A conflict in the test file is likely.
- gh-129340 (closed by its author) wanted a TypeError for a float index. Not changed here.
- Not part of this: `sl[0] = 2**70` raises struct.error, but the item is 0 afterwards (bugs/textlibs-mpshm-list-failed-assignment.yaml).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

ShareableList; ShareableList negative index; ShareableList IndexError; ShareableList out of range; ShareableList index corrupt. The list of all issues with
ShareableList was read. **No duplicate found.**
