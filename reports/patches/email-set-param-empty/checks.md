# Checks for the set_param() fix

Date: 2026-12-28. Bug record: `bugs/corelibs-email-set-param-empty.yaml`. `fix.diff` is against main of 2026-12-28 (9faf43efa3).

## Tests

Linux x86_64. Nothing was built: the email package and `test_email.py` of main of 2026-12-28 were put first on `PYTHONPATH` of the existing main
build (2026-11).

- `test_email.test_email`, `test_message`, `test_generator`, `test_policy`: 974 tests. Without the fix only the new test fails (3 subtests).
  With it: OK, 1 skipped.
- Not run: the full test suite, Windows, macOS.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

set_param; set_param empty; set_param charset empty; set_param get_param empty; email set_param empty value; email set_param replace existing
parameter; set_param duplicate parameter. **No duplicate found.** gh-41208 and gh-44799 (closed) have other causes.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day. Only one email PR at a time.
