# Checks for the argparse version action fix

Date: 2026-12-27. Bug record: `bugs/corelibs-argparse-version-deprecated.yaml`.

## The fix

`deprecated=deprecated` is passed to `super().__init__()`.

- **Deliberate?** Nothing says so. PR 114086 (gh-83648, Serhiy Storchaka, 3.13) added `deprecated=False` to the signature of
  every action. In `_HelpAction`, just above, it also passes it on; in `_VersionAction` only the signature changed. The
  comments on the PR that I read do not mention it. The docs name no exception.
- **When is the warning printed?** `consume_optional()` prints it before it calls the action, so before the version is
  printed and the parser exits. The warning goes to stderr, the version to stdout, and the exit status is still 0.
- Who sees a change: only parsers that already pass `deprecated=True` here. The `repr()` of the action changes for them too.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

argparse deprecated version; argparse version action; argparse _VersionAction; argparse deprecated parameter; argparse
deprecated ignored; argparse deprecated=True; argparse deprecated warning option; argparse deprecated help action.
**No duplicate found.** Closest: gh-83648 (closed: added the parameter), gh-138525 (closed: BooleanOptionalAction and
other prefix characters), gh-60990 (closed: translation of the version action's help).

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev). Nothing was built: a copy of `Lib/test` and the patched
modules were put first on `PYTHONPATH`, with `PYTHON_FROZEN_MODULES=off`, and the imported paths were checked.

- The issue example prints only `1.0` on 3.14.4, 3.15.2 and main, and the warning first with the fix.
- `test_deprecated_version_option` fails without the fix and passes with it. It checks both stdout and stderr.
- This fix alone: `-m test test_argparse test_sys`: SUCCESS, 2,083 run, 9 skipped.
- All four fixes of this batch together: `-m test test_argparse test_sys`: SUCCESS, 2,085 run, 9 skipped.
  `-m test test_traceback test_code_module`: SUCCESS, 460 run, 1 skipped.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on the files of main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Who deprecates a version option?* Someone who renames `-V` to `--version`, for example. It is rare.
- *Backport?* 3.14 and 3.15 are affected; 3.13 has the parameter since PR 114086.
