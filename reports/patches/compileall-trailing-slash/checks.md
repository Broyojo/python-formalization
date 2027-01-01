# Checks for compileall with a trailing slash

Date: 2027-01-01. Found while modelling `Lib/compileall.py` (bugs/textlibs-compileall-ddir-trailing-slash.yaml). `fix.diff` is against main a12aaa0643.

## Tests (Linux x86_64)

- 3.15.2 with the same one-line change: the new test fails without it and passes with it. `test_import` of the two hardlink classes fails there with
  and without the change; the run had PYTHONDONTWRITEBYTECODE set, the likely cause.
- Main build of 2026-10-29 with today's `compileall.py` and `test_compileall.py`: the new test fails without the change; with it the whole file passes.

## To know

- It is a regression of 3.13 (gh-105931, GH-108671), which made an incomplete prefix a warning. That stays.
- `stripdir='/'` was refused too and now strips the root (by reading, not run).
- On Windows only the backslash counts as separator, before and after: `src/` with a slash is not split there. Not part of this.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

compileall stripdir; compileall ddir trailing slash; compileall stripdir not a valid prefix; compile_dir ddir; compileall prependdir slash;
compileall co_filename destdir; and the searches of the bug record. **No duplicate found.**
