# Checks for the rollover offset fix

Date: 2026-12-27. Bug record: `bugs/textlibs-logging-rollover-dst.yaml`. `fix.diff` is against main of 2026-12-27.

## The fix

`tm_gmtoff` replaces `tm_isdst` and the fixed hour in two places: `computeRollover()` (time of the rollover) and
`doRollover()` (name of the backup). Both are needed: with only the first, the names in spring are a day late in these zones.

## Tests

Linux x86_64. Nothing was built: a copy of `logging` and of the tests was put first on `PYTHONPATH` of the existing main build.

- `test.test_logging` with the four new tests: 301 tests. Without the fix only the new tests fail, all four. With it: OK, 4 skipped.
- `computeRollover()` in all time zones of the system, 2020 to 2029, 53,316 random times, most near a clock change, compared with a
  separate computation of the next rollover. Results that the fix makes right: 425. Results that it makes wrong: 0.
  Results that differ but are right by both readings of a repeated or skipped hour: 35.
- 84 times are not the next rollover before and after, with the same value. They are not part of this fix: the time given by `atTime` is
  skipped by the change (for example 02:30), and the time now is in the hour after the change; the rollover is then on the next day.
- Files written every hour for five days around the change in six zones, with and without `atTime=03:00`: 24 runs. Files with wrong names
  or messages of two days before the fix: 14. After: 0.
- Not run: the full test suite, Windows, macOS. `time.tzset()` is needed for the tests, so they are skipped on Windows.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

TimedRotatingFileHandler Dublin; TimedRotatingFileHandler midnight DST; computeRollover tm_isdst; TimedRotatingFileHandler daylight saving
wrong hour; all open issues with TimedRotatingFileHandler; and the queries in the bug record. **No duplicate found.**
Related: gh-160433 / PR 160564 (merged 2026-10-24, names of backups, the same lines of `doRollover()`, only New York);
gh-162515 (closed, FreeBSD, a bug in its time zone code).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
