# Checks for the disabled child fix

Date: 2026-12-27. Bug record: `bugs/textlibs-logging-config-child-stays-disabled.yaml`. `fix.diff` is against main of 2026-12-27.

## The fix

One line in `_handle_existing_loggers()`: `logger.disabled = False` for the children of named loggers. `fileConfig()` uses the same function.

A possible objection: a logger that the program disabled itself (`logger.disabled = True`) is enabled too. This is already so for every
other existing logger with `disable_existing_loggers=False`, and gh-88655, which asked to keep it, was closed as not a bug.

## Tests

Linux x86_64. Nothing was built: a copy of `logging` and of the tests was put first on `PYTHONPATH` of the existing main build.

- `test.test_logging` with the new test: 298 tests. Without the fix only the new test fails. With it: OK, 4 skipped.
- Not run: the full test suite; no test of its own for `fileConfig()`.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

dictConfig child logger disabled; disable_existing_loggers child logger stays disabled; logging config disabled logger parent named;
_handle_existing_loggers; dictConfig twice loggers disabled; and the queries in the bug record. **No duplicate found.**
Related: gh-90195 (fixed, the named logger itself), gh-88655 (closed), gh-120785 (closed, the root logger as the ancestor),
PR 150242 (merged, speed of the same function).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
