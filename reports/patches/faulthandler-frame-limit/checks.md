# Checks for the faulthandler frame limit fix

Date: 2026-12-31. Found while modelling `Python/traceback.c` (bugs/traceback-dump-cut-silently.yaml). `fix.diff` is against main c92078fc78.

## Tests

- **The fix is not compiled and the new test has not been run with it.** Build a checkout and run `./python -m test test_faulthandler` before filing.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).
- Run on Linux x86_64 with stacks of 99, 100, 101 and 150 frames: 3.10.22 and 3.12.13 write `  ...` for 101 and 150; 3.13.13, 3.14.4, 3.15.2 and a
  main build of 2026-10-29 do not. Stacks of 99 and 100 frames look the same on all. Main of the day was read only: the same lines.

## To know

- The change came with commit 17b73ab99 (GH-113944, C recursion limits), whose title says nothing about it.
- gh-124265 and its GH-124272 (both closed, not merged) wanted to remove the same branch as redundant, not to restore the line.
- The header and the lines of frames do not change. A tool that parses the output of a deep stack sees one more line.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

faulthandler 100 frames; faulthandler truncated; faulthandler MAX_FRAME_DEPTH; dump_traceback depth; faulthandler ellipsis; faulthandler deep recursion.
**No duplicate found.**
