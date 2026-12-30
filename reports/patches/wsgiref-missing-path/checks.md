# Checks for the wsgiref.validate fix

Date: 2026-12-29. Bug record `bugs/textlibs-wsgiref-validate-missing-path.yaml`. `fix.diff` is against main cc75fbc7ac.

## Tests

Linux x86_64. Nothing was built: the changed file, `Lib/test/*.py` of the same day where changed, and the `test` package of the existing main build
(2026-11) were put first on `PYTHONPATH`, with `-X frozen_modules=off`.

- test_wsgiref passes with the fix; without it the two new tests fail with KeyError.
- The reproducer was run on 3.14.4, 3.15.2 and main: the same KeyError on all three.
- Not run: a checkout, Windows, macOS, the full test suite.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

wsgiref validate SCRIPT_NAME; wsgiref validator KeyError; wsgiref check_environ; and those in the bug record. **No duplicate found.** Near: gh-148291
(asserts of wsgiref.validate without a message).
