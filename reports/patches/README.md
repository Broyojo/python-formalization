# First batch of CPython fixes

Each folder is one issue plus its PR: `fix.diff` (fix, regression test, NEWS entry), `issue.md`, `pr.md`, and `checks.md` (duplicate searches and test runs). All were built and tested against CPython main (2c2d8018a2, 2026-11-13) with a `--with-pydebug` build; each new test fails before the fix and passes after.

| Folder | Bug | Fix |
|---|---|---|
| `email-msgid` | `<a@[ x]>` in Message-ID raises UnboundLocalError | guard in `_get_ptext_to_endchars` covers input starting with whitespace |
| `inplace-mul` | `x *= [1]` fails for int subclasses / IntEnum | `else if` -> `if` in `PyNumber_InPlaceMultiply` |
| `userstring-replace` | `UserString.replace(count=...)` rejected | rename `maxsplit` to `count` |
| `cmath-log` | `cmath.log(0, base)` returns `(-inf+nanj)` | keep the errno from the first `c_log` |
| `difflib-grouped` | `get_grouped_opcodes()` corrupts the cached opcodes | work on a copy of the list |

## Filing, per fix

1. Sign the PSF CLA (https://cla.python.org) once, before the first PR.
2. Re-run the duplicate search in `checks.md` on the day of filing.
3. Open the issue from `issue.md` (title from its first line); note the number NNNNNN.
4. In a branch of your CPython fork, apply `fix.diff`, rename the NEWS file's `gh-issue-XXXXXX` to the issue number (re-run `blurb` if preferred), and replace `XXXXXX` in the PR title.
5. Open the PR from `pr.md`. Don't force-push after review starts.

## How fixes go upstream

1. A bug gets a record in `bugs/` and is run on 3.15.2, main and 3.14. If it is worth a maintainer's time, it gets a folder here.
2. At most three PRs are open at a time (a limit of python/cpython), and at most one of them per module, so that one maintainer does not
   get several at once. No issue is filed ahead of its PR.
3. Run `reports/patches/status.sh` regularly. It shows checks, reviews and open threads of each PR and the number of free slots. A failed check is
   looked at the same day; if main has fixed it, the branch is updated with a merge.
4. When a slot is free: take the first fix in the queue whose module has no open PR, repeat its duplicate search, apply it to main of the day
   and run its tests again. Then show it to the user. **Nothing is filed before the user approves that fix.**
5. After filing: add a line to `filed.tsv`, remove it from the queue. Answer reviews soon, never force-push, and ping once at most after about a month
   without a review.

## Queue (2026-12-28)

In this order:

1. `pdb-except-star`: `next` past an `except*` that does not match raises TypeError and ends the debugged program; `list` and `until` in post mortem too
2. `cprofile-same-label`: `cProfile` drops the calls of all but one of the functions with one label, such as `__init__` of dataclasses; silent and common
3. `pdb-generic-function`: `break g` for `def g[T](x)` raises StopIteration and ends in pdb itself; two fixes of the same kind were merged
4. `email-bytes-no-limit`: no file can be attached with `email.policy.HTTP`; known issue gh-78981, look at the stale PR 123581 first; one line
5. `htmlparser-charref`: `&#169ACME` takes the rest of the document; reaches BeautifulSoup
6. `zipfile-append-truncates`: `ZipFile(path, 'a')` empties an existing archive that it cannot read; silent data loss, but rare
7. `pathlib-glob-root`: `Path('/').glob('**/')` gives the current directory for the root; two lines, uses a function that is there
8. `etree-c14n-prefix`: `canonicalize()` drops the namespace of an attribute or writes XML that does not parse; not small, output changes for some right documents
9. `minidom-rename-attribute`: `renameNode()` silently removes an attribute that was renamed before; look at the open PR gh-162372 first
10. `traceback-limit`: frames lost if `sys.tracebacklimit` is a little more than their number; before gh-123596 is fixed
11. `email-rfc2231-params`: a non-ASCII filename is damaged when another parameter of the header is changed
12. `email-set-param-empty`: `set_param()` adds a second `charset` if the old one is empty; one line
13. `typing-unbounded-tuple`: `C[int, *tuple[str, ...]]` raises TypeError for `C(Generic[T1, *Ts, T2])`; one line
14. `logging-root-prefix`: `getLogger('r')` does not become the parent of an existing `r.x`, so messages are lost; one line
15. `logging-config-child-disabled`: a child logger stays silent after a second `dictConfig()`; one line
16. `logging-rollover-offset`: midnight log rotation at 22:00 or 02:00 in Dublin on days of a clock change
17. `mailbox-old-status`: an unread Maildir message can become a read or deleted one in mbox
18. `subprocess-init-fd-leak`: `Popen` with an unknown encoding leaves two descriptors open per call
19. `linecache-codec`: `traceback.print_exc()` raises for a Latin-1 module in a zip file
20. `email-param-backslash`: parameters after a value that ends in a backslash are lost
21. `singledispatch-mro`: a later base is chosen over an earlier ABC (partial fix)
22. `configparser-unnamed-defaults`: AttributeError in the constructor
23. `argparse-blank-help`: `--help` raises IndexError for a blank expanded help text
24. `array-w-fromunicode`, `binascii-qp`, `except-star-context`
25. `argparse-version-deprecated`: small

Not to be filed: `argparse-resolve-mutex` (see its `checks.md`).
