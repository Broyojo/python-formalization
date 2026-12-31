# Checks for close() of a lambda generator

Date: 2026-12-31. Found while modelling `Objects/genobject.c` (bugs/corelibs-gen-close-lambda-exception-left-set.yaml). `fix.diff` is against main 4e0d425be4.

## Tests

- **The fix is not compiled and the new test has not been run with it.** Build a checkout and run `./python -m test test_generators test_coroutines
  test_asyncgen` before filing, with a debug build too, since the function has asserts.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).
- Run on Linux x86_64: 3.10.22 and 3.12.13 raise the exception; 3.13.13, 3.14.4, 3.15.2 and a main build of 2026-10-29 give SystemError, or return with the exception still set (then a later call reports it). Main of the day was
  read only: the same lines.

## To know

- With err set, the frame is resumed with the exception, as it is for a generator made with `def`; nothing else changes.
- Related: gh-119897 (closed, an assertion for lambda generators in 3.12, reverted there), gh-111459 (the shortcut in its present form), gh-155126
  (PEP 828, open, works in the same file: look at it before filing).

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

gen_close exception; generator close SystemError; yield from lambda close; RESUME_OPARG_DEPTH1_MASK; and the eight searches of the bug record.
**No duplicate found.**
