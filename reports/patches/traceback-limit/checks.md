# Checks for the traceback limit fix

Date: 2026-12-27. Bug record: `bugs/textlibs-traceback-limit-few-frames.yaml`.

## The fix

One line: `frame_gen[max(len(frame_gen) - limit, 0):]`.

- Introduced by gh-110721 / PR 110702 (Pablo Galindo, merged 2023-10-12, so 3.13), found with `git blame`.
- Without `sys.tracebacklimit` the limit is `None` and this code is not reached. So the default is not affected.
- Limit 0 or negative: becomes 0, the slice is empty, as before. Limit equal to the number of frames: start 0, as before.
- Huge limits such as `1 << 1000`: a big negative start, now 0. `deque(frame_gen, maxlen=limit)` would be shorter, but
  raises OverflowError for these.
- Only `BUILTIN_EXCEPTION_LIMIT` takes this path: uncaught exceptions and the new REPL. `print_exc()` and the public
  functions with `limit=` do not.

## Python and C printer compared

Tracebacks of 1 to 13 frames, each with 38 limits (`None`, `True`, `False`, -1, `-1 << 70`, 0 to 29, `1 << 31`,
`1 << 63`, `1 << 1000`), against `PyTraceBack_Print()` through `_testcapi.traceback_print()`; 494 cases.

| | Frames differ from C |
|---|---|
| Before | 78, all with `n < t < 2*n`, all showing the last `t - n` frames |
| After | 0 |

With 600 frames and `sys.tracebacklimit = 1000`: 400 frames before, 600 after.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

tracebacklimit; sys.tracebacklimit frames; tracebacklimit missing frames; tracebacklimit uncaught exception; traceback
limit negative slice; traceback limit few frames; traceback limit wrong frames printed; traceback truncated
tracebacklimit; traceback shows only last frame; _extract_from_extended_frame_gen; traceback BUILTIN_EXCEPTION_LIMIT;
traceback _pyrepl tracebacklimit; PyErr_Display traceback module. **No duplicate found.** Related:

- **gh-123596** (open): the default of 1000 is not applied since 3.13. PR 125719 (open) sets `sys.tracebacklimit` to 1000
  at startup. With it, this bug would affect every program with a traceback of 501 to 999 frames.
- gh-127555 / PR 127556 (open): document `None`. gh-91105 (open): say when a traceback is cut.
- gh-82378 (closed): the limit keeps the last frames for uncaught exceptions, the first ones in `traceback`.

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev). Nothing was built: a copy of `Lib/test` and the patched
modules were put first on `PYTHONPATH`, with `PYTHON_FROZEN_MODULES=off`, and the imported paths were checked.

- The issue example loses 3 of 4 frames on 3.14.4, 3.15.2 and main, and shows all 4 with the fix.
- `test_sys_tracebacklimit` with the two new lines fails without the fix and passes with it.
- This fix alone: `-m test test_argparse test_sys`: SUCCESS, 2,082 run, 9 skipped.
- All four fixes of this batch together: `-m test test_argparse test_sys`: SUCCESS, 2,085 run, 9 skipped.
  `-m test test_traceback test_code_module`: SUCCESS, 460 run, 1 skipped.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on the files of main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *A test in test_traceback too?* `test_sys` already tests exactly this path end to end. Easy to add if wanted.
- *Is 3.12 right?* It used the C code, which is right on main. 3.12 itself was not run.
- *Backport?* 3.14 and 3.15 are affected; 3.13 has the line too.
