# Checks for the email parameter fix

Date: 2026-12-27. Bug record: `bugs/corelibs-email-param-backslash.yaml`. `fix.diff` is against main of 2026-12-27.

## The fix

`_parseparam()` counts the quotes in a copy of the text in which each escaped backslash and escaped quote is replaced by two other characters.
The two pairs are the ones that `email.utils.quote()` writes. The copy has the same length, so all positions stay valid.

## Tests

Linux x86_64. Nothing was built: a copy of `email` (main of 2026-12-27) and of the tests was put first on `PYTHONPATH` of the existing main
build. `test_email.py` is of 2026-12-27, the other files of `test_email` are of the build (2026-11).

- `test.test_email` with two new tests and one new case in `test_get_param_linear_complexity`: 1,828 tests. Without the fix only the two new tests
  fail. With it: OK, 1 skipped.
- 40,000 random messages with 1 to 3 parameters of the characters `\ " ; = , x y` and space, set and read back. Wrong before: 4,766. After: 0.
- 200,000 random texts given to `_parseparam()`: the result differs for 593, all with two backslashes side by side.
- Time for texts of 300,000 characters (semicolons, parameters, an open quote): not slower than before; 0.01 s for only backslashes.
- Not run: the full test suite.

## Not part of this fix

Text after an end boundary without a start boundary is dropped (`bugs/corelibs-email-epilogue-lost.yaml`). Filling `epilogue` in the parser is one
line, but `Generator` does not write the epilogue of a multipart whose payload is a text, so the text would still be missing in `as_string()`.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

_parseparam backslash; email parameter trailing backslash; email _parseparam; _parseparam quadratic; and the queries in the bug record.
**No duplicate found.** Related: gh-136063 / PR 136072 (merged 2025, the time that `_parseparam()` takes; it changed the same lines),
gh-49527 (fixed in 2010, escaped quotes).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
