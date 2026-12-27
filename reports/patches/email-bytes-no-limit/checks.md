# Checks for the attachment fix

Date: 2026-12-27. Bug record: `bugs/corelibs-email-bytes-no-limit.yaml`. `fix.diff` is against main of 2026-12-27.

## Known issue

gh-78981 (open) reports it, for text and for bytes. The text half was fixed by gh-135307 / PR 135367 (2025-11). A comment there asked for the
same in `_encode_base64`, which was not done. Users who met it: comments on PR 9578 (closed), one of them about HTTP multipart forms.

**PR 123581 (crazymerlyn, open, stale, conflicts with main) fixes the same.** Its changes to the text half and to `quoprimime` are no longer needed.
Before filing: look whether it has moved. If the author is active, offer the test there and do not file.

## The fix

`max_line_length or 0` is passed as `wrapcol`; 0 is "no wrapping" for `binascii.b2a_base64()`. On 3.14 and 3.13 the code is another one (`_encode_base64()` with
a loop), so a backport is not a clean cherry-pick; there 0 fails as well.

## Tests

Linux x86_64. Nothing was built: a copy of `email` (main of 2026-12-27) and of the tests was put first on `PYTHONPATH` of the existing main build.

- `test.test_email` with the two new tests: 1,827 tests. Without the fix only the new tests fail. With it: OK, 1 skipped.
- The example fails on 3.14.4, 3.15.2 and main.
- Not run: the full test suite.

## Before filing

Look at gh-78981 and PR 123581 again, and `git apply --check` on main of the day.
