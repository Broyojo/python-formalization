# Checks for the except* fix in pdb and bdb

Date: 2026-12-28. Bug record: to be written as `bugs/textlibs-pdb-except-star-no-line.yaml`; add its link to `issue.md` then. `fix.diff` is against main of 2026-12-28 (2d27d356d8).

## Tests

Linux x86_64. Nothing was built: `pdb.py`, `bdb.py`, their tests and four files of `test/support` of main of 2026-12-28 were put first on `PYTHONPATH` of the existing main build (2026-11).

- `test_pdb` and `test_bdb`: 305 tests (14 skipped). Without the fix only the new test fails (with both backends). With it: OK.
- By hand, `python -m pdb` on a program that ends with the exception: `list`, `until` and `until 2` raise TypeError before, and work after; `longlist` is the same.
- The example of the report gives the TypeError on 3.14.4, 3.15.2 and main.
- Not run: the full test suite, Windows, macOS.

## Other ways to fix it

The compiler could give the last RERAISE a line number. gh-101768 tried that for gh-101517 and was closed; gh-103550 was merged instead. Other frames can have no line number too (gh-89726), so bdb has to accept None anyway.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

pdb except star; f_lineno None; pdb TypeError NoneType stop_here; bdb f_lineno None; pdb exception group next TypeError; except* line number None; pdb except* next crash; pdb except* TypeError; bdb stop_here NoneType; pdb list f_lineno NoneType; pdb ExceptionGroup; pdb next after except*; pdb crash except* not matched; pdb frame without line number; bdb stop_here TypeError; except* reraise lineno None traceback frame; and the titles of the open PRs about pdb. **No duplicate found.** Related: gh-101517, gh-127321, gh-89726.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day. Same module as `pdb-generic-function`: not both at once.
