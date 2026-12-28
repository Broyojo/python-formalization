# Checks for the Path.glob() fix

Date: 2026-12-28. Bug record: `bugs/textlibs-pathlib-glob-root-dot.yaml`. `fix.diff` is against main of 2026-12-28 (923e1e60cd).

## Tests

Linux x86_64. Nothing was built: `Lib/pathlib`, `Lib/glob.py`, `test_pathlib.py` and `test/support/os_helper.py` of main of 2026-12-28 were put
first on `PYTHONPATH` of the existing main build (2026-11).

- `test_pathlib`, `test_glob`: 1177 tests (394 skipped, mostly for Windows). Without the fix only the new test fails. With it: OK.
  `pathlib.types` has to be imported first when the tests are run with `unittest`; else `test_matches_writablepath_docstrings` fails, with and
  without the fix.
- About 64,000 random calls of `glob()` and `rglob()` on random trees (3 seeds, no root directory, no `recurse_symlinks=True`): the same paths in
  the same order before and after.
- Not run: the full test suite, Windows, macOS. By reading, `Path('C:').glob('**/')` on Windows has the same fault (it would give `Path('C')`)
  and the same fix.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

pathlib glob root slash returns dot; Path glob '**/' root; pathlib rglob root current directory; pathlib _remove_trailing_slash; pathlib glob
recurse_symlinks; and the queries in the bug record. **No duplicate found.** Open PRs that touch glob: gh-164357 (symlink loops), gh-137474, gh-129067.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
