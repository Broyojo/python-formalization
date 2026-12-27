# Checks for the subprocess descriptor leak fix

Date: 2026-12-27. Bug record: `bugs/corelibs-subprocess-init-fd-leak.yaml`. `fix.diff` is against main of 2026-12-27.

## Tests

Linux x86_64. Nothing was built: `subprocess.py` and `test_subprocess.py` of main of 2026-12-27 were put first on `PYTHONPATH` of the existing main
build (2026-11).

- `test.test_subprocess` with the new test: 392 tests. Without the fix only the new test fails (8 subtests, in two classes). With it: OK, 48 skipped.
- The example prints 4 and 204 on 3.14.4, 3.15.2 and main, and 4 and 4 with the fix.
- Not run: the full test suite, Windows (the code is shared, and our ends are plain descriptors there too), macOS.
- One leak is left on purpose: `io.open()` does not close the descriptor if it fails before it has made the raw file. This happens with a `bufsize`
  beyond a C int (OverflowError), and then that one descriptor stays open, as before. If it fails later, it closes the descriptor.
  Popen cannot tell these cases apart, and a second close could hit a file of another thread (compare gh-63051).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

Popen encoding leak; subprocess unknown encoding file descriptor; subprocess TextIOWrapper fails leak; Popen LookupError encoding;
_closed_child_pipe_fds; Popen __init__ cleanup pipes; subprocess leak file descriptors exception; and the queries in the bug record.
**No duplicate found.** Related: gh-87474 and gh-60531 (both closed).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
