# Checks for the zipfile append fix

Date: 2026-12-27. Bug record: `bugs/textlibs-zip-append-erases.yaml`. `fix.diff` is against main of 2026-12-27.

## The fix

After a failed `r+b` (used only for mode `'a'`), the exception is raised if the path is an existing regular file. The other modes are still tried for a
new file and for devices and pipes, as before.

A possible objection: a program that relies on `'a'` for a write-only file gets an exception now. Before, it lost the file each time.

## Tests

Linux x86_64. Nothing was built: a copy of `zipfile` and of the tests was put first on `PYTHONPATH` of the existing main build. `__init__.py` and
`test_core.py` are of main of 2026-12-27, the rest is of the build (2026-11).

- `test.test_zipfile.test_core` with the two new tests: 552 tests. Without the fix only the new tests fail. With it: OK, 75 skipped.
- The example loses the file on 3.14.4, 3.15.2 and main.
- The case of the network drive in the issue was not seen; the test makes `r+b` fail with EIO instead.
- Not run: the full test suite, Windows, macOS.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

zipfile append PermissionError; zipfile append mode truncate; ZipFile append overwrites existing; zipfile modeDict; zipfile append data loss; zipfile mode
a unreadable file; zipfile append OSError fallback; zipfile r+b; and the queries in the bug record. **No duplicate found.** Related: gh-74399 (open, a
file object in append mode).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
