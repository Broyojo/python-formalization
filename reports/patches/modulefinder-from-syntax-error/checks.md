# Checks for the modulefinder fix

Date: 2026-12-30. Found in the review of the model of `Lib/modulefinder.py`. `fix.diff` is against main 1551d53b49.

## Tests

Linux x86_64. Nothing was built: the changed files and the `test` package of the existing main build (2026-10-29) were put first on
`PYTHONPATH`, with `-X frozen_modules=off`.

- test_modulefinder: 19 tests, all pass with the fix. Without it the new test fails with the SyntaxError.
- The script of the issue: 3.14.4, 3.15.2 and main all raise.
- Not run: a checkout, Windows, macOS, the full test suite.

## To know

- gh-61598 (closed) reported the same for `import`; gh-11787 fixed that in 3.8 and did not cover the `from` list.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

modulefinder SyntaxError; modulefinder from import syntax error; _safe_import_hook; ModuleFinder run_script SyntaxError; all issues and PRs with
modulefinder in the title. **No duplicate found.**
