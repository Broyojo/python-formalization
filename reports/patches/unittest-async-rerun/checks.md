# Checks for the IsolatedAsyncioTestCase fix

Date: 2026-12-29. Bug records: `bugs/textlibs-unittest-async-run-twice.yaml`, `-async-warning-tuple.yaml`, `-async-cleanup-keyword.yaml`.
`fix.diff` is against main of 2026-12-29 (804bc64935).

## Tests

Linux x86_64. Nothing was built: `Lib/unittest/async_case.py` and `test_async_case.py` of main of 2026-12-29 were put first on `PYTHONPATH`
of the existing main build (2026-11), with its own `Lib/unittest`, `test_unittest` and `test/support`.

- `test_async_case`: 16 tests, OK. Without the fix the two new tests and the stricter `test_deprecation_of_return_val_from_test` fail.
- All of `test.test_unittest`: 963 tests; 2 errors and 1 failure come from the overlay itself (`test.test_importlib` is not in it, and a
  path check of `load_package_tests`), and are the same without the fix.
- Not run: the full test suite, a real checkout, Windows, macOS. Run `test_unittest` in a checkout before filing.
- The 3.10 claim is from the source of the 3.10 branch, not from a run.

## Not changed

A second run uses the same `contextvars` context as the first (`_asyncioTestContext` is made in `__init__`).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

The queries in the three records, and: IsolatedAsyncioTestCase run twice; asyncio runner is already initialized; IsolatedAsyncioTestCase rerun;
_asyncioRunner None teardown; IsolatedAsyncioTestCase deprecated return value tuple; IsolatedAsyncioTestCase DeprecationWarning not None;
async_case _callCleanup positional; addAsyncCleanup function keyword. **No duplicate found.** gh-123333 (closed, not planned) is a general
rewrite of the file and does not name any of the three.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
