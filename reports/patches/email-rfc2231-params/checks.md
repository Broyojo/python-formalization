# Checks for the RFC 2231 parameter fix

Date: 2026-12-28. Bug record: `bugs/corelibs-email-boundary-rfc2231.yaml` (the case of `set_boundary()`; the double encoding in the other methods was
found while this fix was tested). `fix.diff` is against main of 2026-12-28 (9faf43efa3).

## Tests

Linux x86_64. Nothing was built: the email package and `test_email.py` of main of 2026-12-28 were put first on `PYTHONPATH` of the existing main
build (2026-11).

- `test_email.test_email`, `test_message`, `test_generator`, `test_policy`: 975 tests. Without the fix only the two new tests fail. With it: OK,
  1 skipped.
- Not run: the full test suite, Windows, macOS.

## Limits and possible objections

- `msg.set_param('name', msg.get_param('name'))` still encodes twice: the method cannot know that the tuple comes from a parsed header.
- With `requote=False` the value of such a parameter gets quotes inside the encoded text, as before.
- `set_boundary()` writes the octets back without a look at the charset, because the generator calls it: `as_string()` must not start to fail for a
  message with an unknown charset (tested). The other methods raise LookupError for an unknown charset, as before.
- PR gh-161225 (open, for gh-161222) changes `encode_rfc2231()` for a charset of None. The two changes do not touch the same lines, but look at it first.
- `EmailMessage` with the default policy is not affected: its headers are parsed and decoded.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

set_param rfc2231 double encoded; set_param rfc2231; del_param rfc2231; email set_param filename non-ascii; set_param mojibake; del_param encoded
parameter; email rfc2231 encoded twice; collapse_rfc2231_value; and the queries in the bug record. **No duplicate found.** gh-44799 (closed) is about the
charset of a new value.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day. Only one email PR at a time.
