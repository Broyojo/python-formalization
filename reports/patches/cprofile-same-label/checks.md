# Checks for the cProfile fix

Date: 2026-12-28. Bug record: `bugs/corelibs-cprofile-same-label.yaml`. `fix.diff` is against main of 2026-12-28 (4aede8a2cb).

## Tests

Linux x86_64. Nothing was built: `Lib/profiling/tracing`, `test_tracing_profiler.py` and `test_profile.py` of main of 2026-12-28 were put first on
`PYTHONPATH` of the existing main build (2026-11).

- `test_profile`, `test_profiling.test_tracing_profiler`, `test_pstats`: without the fix the new test fails, with it it passes.
  `test_dealloc_does_not_disable_sys_profile` fails with and without the fix: it needs a newer `_lsprof` than that of the build.
- 1500 random programs of six functions with three names, with a clock that counts: 959 had wrong numbers of calls or callers before, 0 after; the
  own times add up to the whole time in all.
- The example of the report: 14 function calls before, 1014 after.
- Not run: the full test suite, Windows, macOS.

The code was in `Lib/cProfile.py` before 3.15, so the backport to 3.14 is by hand.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

cProfile dataclass __init__; cProfile same name functions merged; cProfile lambda; cProfile missing calls; cProfile namedtuple; cProfile string
filename collision; cProfile snapshot_stats; cProfile incorrect ncalls; lsprof code objects same line; and the queries in the bug record.
**No duplicate found.** gh-88580 (dataclasses under the profiler) is a crash with InitVar, gh-57162 is about builtin classes that are not listed,
gh-163013 is the same kind of loss in `Stats.strip_dirs()`, with its own open PR.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
