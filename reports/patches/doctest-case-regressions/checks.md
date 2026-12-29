# Checks for the doctest fix

Date: 2026-12-29. Bug records: `bugs/textlibs-doctest-case-run-without-result.yaml`, `bugs/textlibs-doctest-case-failure-without-file.yaml`.
`fix.diff` is against main of 2026-12-29 (6ae60fcae8).

## Tests

Linux x86_64. Nothing was built: `Lib/doctest.py`, `Lib/unittest/case.py`, the tests and four files of `test/support` of main of 2026-12-29 were
put first on `PYTHONPATH` of the existing main build (2026-11).

- `test_doctest` and `test_doctest2`: 82 tests (4 skipped), OK. Without the fix only the two new tests fail; without fix and tests 80 pass.
- The file names None, '<string>', '<stdin>', '' and 'x.py': one failure and no error each, as in 3.14.
- Not run: the full test suite, Windows, macOS.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

The queries in the two records, and: DocTestCase run without result addSubTest; doctest addSubTest NoneType; DocTestCase run None 3.15 regression;
DocTestCase run result None. **No duplicate found.** The subtests came with gh-108885 (GH-134890). The open PR gh-163095 changes the option flags
of the runner in the same file.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
