# Checks for the mailbox status fix

Date: 2026-12-27. Bug record: `bugs/textlibs-mailbox-status-header.yaml`. `fix.diff` is against main of 2026-12-27.

## Tests

Linux x86_64. Nothing was built: `mailbox.py` and `test_mailbox.py` of main of 2026-12-27 were put first on `PYTHONPATH` of the existing main build
(2026-11).

- `test.test_mailbox` with the new test: 387 tests. Without the fix only the new test fails (6 subtests). With it: OK, 3 skipped.
- The example prints `'ROD'` on 3.14.4, 3.15.2 and main, and `''` with the fix.
- Not run: the full test suite, Windows, macOS.

A possible objection: a program may rely on the old headers as the only trace of the flags. But then an unread message could not be told from a read one.
The plain `Message` conversion, which has no state of its own, still keeps the headers.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

mailbox Status header conversion; mailbox MaildirMessage mboxMessage read flag; mailbox X-Status deleted; mboxMessage flags wrong; mailbox message marked
read; mailbox _explain_to; mailbox maildir to mbox status; and the queries in the bug record. **No duplicate found.** Related: gh-56746 (closed).

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
