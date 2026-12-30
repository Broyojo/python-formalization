# Checks for the history file fix

Date: 2026-12-29. Found while modelling `Lib/site.py` (`register_readline`). `fix.diff` is against main cc75fbc7ac.

## Tests

Linux x86_64. Nothing was built: the changed file, `Lib/test/*.py` of the same day where changed, and the `test` package of the existing main build
(2026-11) were put first on `PYTHONPATH`, with `-X frozen_modules=off`.

- test_site and test_wsgiref: 147 tests. The new test passes with the fix; without it fails for ENOSPC and EIO.
- Two tests fail with and without the fix, because of this way to run them: `test_underpth_nosite_file`, `test_underpth_no_user_site`.
- With a stand-in for `readline` that raises ENOSPC, 3.14.4, 3.15.2 and main all swallow the error.
- Not run: a really full disk, a checkout, Windows, macOS, the full test suite. **Run test_site in a built checkout before filing** (`site` is a frozen module).

## To know

- gh-83649 (open): GNU readline can return -1 as error number, which shows as "Unknown error -1". Such errors were visible before gh-134380
  and will be again. A maintainer may prefer a warning to a traceback at exit.
- `_pyrepl/simple_interact.py` warns for every OSError; that is another function and is not changed.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

errno.EROFS site.py; site write_history EROFS; write_history read-only file system; register_readline OSError; history file OSError swallowed;
site errno constant always true; EROFS in PRs. **No duplicate found.** Near: gh-128066 (closed, introduced it), gh-83649 (open).
