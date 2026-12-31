# Checks for the PyArg_ParseArrayAndKeywords() message

Date: 2026-12-31. Found while modelling `Python/getargs.c` (bugs/getargs-array-unexpected-keyword.yaml). `fix.diff` is against main 78dc6e4dfc.

## Tests

- **The fix is not compiled and the new test has not been run with it.** Build a checkout and run `./python -m test test_capi` before filing.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).
- The output in issue.md is real: Linux x86_64, 3.15.2 and a main build of 2026-10-29. 3.14 has no such function.

## To know

- Only the message is wrong, not the class of the exception; the suggestion "Did you mean" was lost too.
- New in 3.15, so a backport to 3.15 is likely wanted.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

PyArg_ParseArrayAndKeywords; ParseArrayAndKeywords unexpected keyword; invalid keyword argument for this function; vgetargskeywords_impl;
PyArg_ParseArray keywords error message; repeated by the reviewer with 13 searches. **No duplicate found.** Related: gh-144175 (closed), which added the function.
