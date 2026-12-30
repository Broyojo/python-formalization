# Checks for the pyclbr fix

Date: 2026-12-30. Found while modelling `Lib/pyclbr.py` (bugs/textlibs-pyclbr-dotted-base-dropped.yaml). `fix.diff` is against main 1551d53b49.

## Tests

Linux x86_64. Nothing was built: the changed files and the `test` package of the existing main build (2026-10-29) were put first on
`PYTHONPATH`, with `-X frozen_modules=off`.

- test_pyclbr: 7 tests, all pass with the fix. Without it only the new test fails.
- The reproducer: 3.14, 3.15.2 and main all leave the base out.
- Not run: test_idle (that build has no tkinter; `idlelib/browser.py:transform_children` handles strings, by reading), a checkout, Windows,
  macOS, the full test suite.

## To know

- gh-161864 (open PR, for gh-87465) changes the same two files. **Wait until it is merged or closed**, then check that the diff applies.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

All issues and PRs with pyclbr in the title; pyclbr dotted superclass; pyclbr super attribute base; and those of the bug record.
**No duplicate found.** Near: gh-68862 (open, classes in packages).
