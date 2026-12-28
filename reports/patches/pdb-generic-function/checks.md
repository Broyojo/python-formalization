# Checks for the pdb fix

Date: 2026-12-28. Bug record: `bugs/textlibs-pdb-break-generic-function.yaml`. `fix.diff` is against main of 2026-12-28 (4aede8a2cb).

## Tests

Linux x86_64. Nothing was built: `Lib/pdb.py`, `Lib/bdb.py`, `test_pdb.py` and four files of `test/support` of main of 2026-12-28 were put first
on `PYTHONPATH` of the existing main build (2026-11).

- `test_pdb`: 265 tests (14 skipped). Without the fix only the new test fails. With it: OK.
- 8000 random functions with and without type parameters (async, annotations, defaults, bodies that begin with comments or a docstring): the same
  line for both forms in all with the fix; StopIteration in all before.
- The example of the report: the breakpoint is set and hit.
- Not run: the full test suite, Windows, macOS.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

pdb generic function; pdb StopIteration; pdb break def type parameters; pdb find_function; and the queries in the bug record. **No duplicate
found.** gh-125884 (fixed by gh-125892) and gh-141982 (fixed by gh-141983) are the same place for other functions. The open PR gh-142470 changes
`do_break` for `filename:function`: look at it again before filing.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
