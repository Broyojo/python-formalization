# Checks for sys.setswitchinterval()

Date: 2027-01-01. Found while modelling `Python/sysmodule.c` (bugs/corelibs-sys-setswitchinterval-out-of-range.yaml). `fix.diff` is against main d3ff4fd916.

## Tests

- **The fix is not compiled and the new test has not been run with it.** Build a checkout and run `./python -m test test_sys test_threading` first.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).
- The bug: run on Linux x86_64 on 3.14.4, 3.15.2 and a main build of 2026-10-29. Main of the day was read only: the same lines.

## To know

- The limit is LONG_MAX microseconds, not ULONG_MAX: the value is used later as a signed number of microseconds. It is 292,000 years with a 64-bit
  long and 35 minutes on Windows. An error for values that are too large would break programs on Windows that pass, say, 1e6 to ask for "never".
- A positive value below one microsecond still gives 0, as before; not part of this.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

setswitchinterval; switch interval overflow; switchinterval infinity; _PyEval_SetSwitchInterval; and the searches of the bug record. **No duplicate found.**
