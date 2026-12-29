# Checks for the assert_any_call fix

Date: 2026-12-29. Found by a reviewer of the model of `_AnyComparer.__contains__`; the bug record is to be `bugs/textlibs-mock-any-call-misfit.yaml`.
`fix.diff` is against main of 2026-12-29 (f43f4f4497).

## Tests

Linux x86_64. Nothing was built: `Lib/unittest/mock.py`, `testmock.py` and `testasync.py` of main of 2026-12-29 were put first on `PYTHONPATH`
of the existing main build (2026-11), with its own `Lib/unittest`, `test_unittest` and `test/support`.

- testmock, testasync, testhelpers, testcallable, testmagicmethods and testthreadingmock: 390 tests, OK. Without the fix only the two new tests fail,
  both with the TypeError.
- The example of the issue was run on 3.14.4, 3.15.2 and main (2026-11 build): the same TypeError on all three.
- Not run: testpatch and the other files of `testmock`, the full test suite, a real checkout, Windows, macOS. Run `test_unittest` in a checkout before filing.

## Not changed

`assert_has_calls(..., any_order=True)` and `assert_called_with()` do not find a recorded call that itself does not match the spec, even if the
expected call is the same. That is how the matcher works, and not part of this.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

assert_any_call TypeError no len; object of type TypeError has no len mock; assert_any_call spec signature mismatch; _AnyComparer len;
assert_has_calls any_order spec TypeError; mock.py in open PRs. **No duplicate found.** Near: PR 14700 (bpo-37555), which made `ANY` work in
`_CallList.__contains__`.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
