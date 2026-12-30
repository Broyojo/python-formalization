# Checks for the multiprocessing.dummy poll fix

Date: 2026-12-30. Found while modelling `Lib/multiprocessing/dummy/connection.py` (bugs/textlibs-mpdummy-poll-none.yaml). `fix.diff` is against main
ae7ed28ad9. File it when no other multiprocessing PR of ours is open.

## Tests

Linux x86_64. Nothing was built: connection.py of the day and the new test were put over the `multiprocessing` and `test` packages of the existing
main build (2026-10-29), first on `PYTHONPATH`, with `-X frozen_modules=off`.

- The poll, connection and pool tests of test_multiprocessing_fork and _spawn: 63 tests each, all pass with the fix. Without it only the new test
  fails, for threads; it passes for processes, which are the model.
- The reproducer: TypeError on 3.14, 3.15.2 and main.
- A first version changed only the `if`. With a message put right after the first `qsize()`, `poll(None)` then hung, and `poll(1.0)` took the whole
  second. With `wait_for()` both answer at once. There is no test for this in the diff, as it needs a patched queue.
- Not run: forkserver, a checkout, Windows, macOS, the full test suite.

## To know

- `_qsize()` is private to `queue.Queue`, but `not_empty` is used here already, and `qsize()` cannot be called there: it takes the same lock.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

multiprocessing.dummy poll; multiprocessing dummy Connection poll timeout None; dummy connection poll None; multiprocessing.dummy timeout None; multiprocessing dummy Pipe poll TypeError.
**No duplicate found.** Near: gh-58958 (negative timeouts of the real connections).
