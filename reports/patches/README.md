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

1. A bug gets a record in `bugs/` and is run on 3.15.2, main and 3.14. The build of main here is old (2026-10-29), so the source on
   main of the day is read too (`gh api repos/python/cpython/contents/<file>`): the bug may be fixed already. If it is worth a maintainer's time, it gets a folder here.
2. At most three PRs are open at a time (a limit of python/cpython), and at most one of them per module, so that one maintainer does not
   get several at once. No issue is filed ahead of its PR.
3. Run `reports/patches/status.sh` regularly. It shows checks, reviews and open threads of each PR and the number of free slots. A failed check is
   looked at the same day; if main has fixed it, the branch is updated with a merge.
4. When a slot is free: take the first fix in the queue whose module has no open PR, repeat its duplicate search, apply it to main of the day
   and run its tests again. Then show it to the user. **Nothing is filed before the user approves that fix.**
5. After filing: add a line to `filed.tsv`, remove it from the queue. Answer reviews soon, never force-push, and ping once at most after about a month
   without a review.

## Queue (2026-12-30)

In this order:

1. `mp-pool-map-stopiteration`: `Pool.map()` silently loses results or gives None when the function raises StopIteration
2. `asyncio-ssl-drain-high-zero`: `drain()` hangs over TLS after `set_write_buffer_limits(high=0)`, every second time; worked in 3.10; one character and a test
3. `compileall-trailing-slash`: `compileall -d /app src/` records `/app/src/a.py` instead of `/app/a.py`, because of the trailing slash; regression of 3.13; one line and a test
4. `pdb-except-star`: `next` past an `except*` that does not match raises TypeError and ends the debugged program; `list` and `until` in post mortem too
5. `site-history-errors`: the interactive history is lost without a word on any OSError, such as a full disk: `if errno.EROFS:` is always true; two lines
6. `generator-close-lambda-exception`: `close()` of a lambda with `yield from` is a SystemError when the subiterator's `close()` raises; worked up to 3.12; one line of C and a test, not compiled yet: build and test first
7. `doctest-case-regressions`: two regressions of 3.15 in `DocTestCase`: `run()` without a result reports passing tests as errors, and a failure
   in a test without a file name ends in a TypeError or AttributeError
8. `mpshm-list-negative-index`: an index below `-len(list)` silently corrupts a `ShareableList`; four lines; after number 1 is merged
9. `mpctypes-inherited-fields`: `multiprocessing.Value()` of a structure loses assignments to the fields of its base structure; two lines; after numbers 1 and 8 are merged
10. `mock-any-call-misfit`: `assert_any_call()` on a mock with a spec raises TypeError after any call that does not fit the signature; two lines
11. `modulefinder-from-syntax-error`: `from p import bad` raises SyntaxError out of `ModuleFinder` where `import p.bad` only reports the module;
   completes the fix of gh-61598; three lines
12. `cprofile-same-label`: `cProfile` drops the calls of all but one of the functions with one label, such as `__init__` of dataclasses; silent and common
13. `mp-pool-map-chunksize`: `Pool.map()` with `chunksize=0` gives a list of None and never calls the function; four lines; after number 1 is merged
14. `pdb-generic-function`: `break g` for `def g[T](x)` raises StopIteration and ends in pdb itself; two fixes of the same kind were merged
15. `mpdummy-poll-none`: `poll(None)` of `multiprocessing.dummy` raises TypeError; three lines; after the two `Pool.map` fixes
16. `unittest-async-rerun`: an `IsolatedAsyncioTestCase` object cannot be run twice; lost in 3.11; with two small slips in the same file
17. `email-bytes-no-limit`: no file can be attached with `email.policy.HTTP`; known issue gh-78981, look at the stale PR 123581 first; one line
18. `htmlparser-charref`: `&#169ACME` takes the rest of the document; reaches BeautifulSoup
19. `wsgiref-missing-path`: the WSGI validator raises KeyError for a request that PEP 3333 allows, without `SCRIPT_NAME` or `PATH_INFO`
20. `zipfile-append-truncates`: `ZipFile(path, 'a')` empties an existing archive that it cannot read; silent data loss, but rare
21. `pathlib-glob-root`: `Path('/').glob('**/')` gives the current directory for the root; two lines, uses a function that is there
22. `weakref-callable-proxy`: `bytes()` and `reversed()` ignore the methods of the object on a `weakref.proxy` of a callable; one line of C, not compiled yet: build and test first
23. `faulthandler-frame-limit`: `faulthandler` no longer says that a stack has more than 100 frames, as it did up to 3.12; one line of C and a test, not compiled yet: build and test first
24. `getargs-array-unexpected-keyword`: `PyArg_ParseArrayAndKeywords()` (new in 3.15) does not name an unexpected keyword behind a valid one; one line of C and a test, not compiled yet: build and test first
25. `sys-setswitchinterval-infinity`: `sys.setswitchinterval(float("inf"))` sets the interval to 0; a few lines of C and a test, not compiled yet: build and test first
26. `etree-c14n-prefix`: `canonicalize()` drops the namespace of an attribute or writes XML that does not parse; not small, output changes for some right documents
27. `minidom-rename-attribute`: `renameNode()` silently removes an attribute that was renamed before; look at the open PR gh-162372 first
28. `traceback-limit`: frames lost if `sys.tracebacklimit` is a little more than their number; before gh-123596 is fixed
29. `email-rfc2231-params`: a non-ASCII filename is damaged when another parameter of the header is changed
30. `email-set-param-empty`: `set_param()` adds a second `charset` if the old one is empty; one line
31. `typing-unbounded-tuple`: `C[int, *tuple[str, ...]]` raises TypeError for `C(Generic[T1, *Ts, T2])`; one line
32. `logging-root-prefix`: `getLogger('r')` does not become the parent of an existing `r.x`, so messages are lost; one line
33. `logging-config-child-disabled`: a child logger stays silent after a second `dictConfig()`; one line
34. `logging-rollover-offset`: midnight log rotation at 22:00 or 02:00 in Dublin on days of a clock change
35. `mailbox-old-status`: an unread Maildir message can become a read or deleted one in mbox
36. `subprocess-init-fd-leak`: `Popen` with an unknown encoding leaves two descriptors open per call
37. `linecache-codec`: `traceback.print_exc()` raises for a Latin-1 module in a zip file
38. `email-param-backslash`: parameters after a value that ends in a backslash are lost
39. `singledispatch-mro`: a later base is chosen over an earlier ABC (partial fix)
40. `configparser-unnamed-defaults`: AttributeError in the constructor
41. `argparse-blank-help`: `--help` raises IndexError for a blank expanded help text
42. `array-w-fromunicode`, `binascii-qp`, `except-star-context`
43. `argparse-version-deprecated`: small
44. `pyclbr-dotted-base`: a base class `collections.abc.Mapping` is missing in `Class.super`; two lines; wait for the open PR gh-161864

Not to be filed: `argparse-resolve-mutex` (see its `checks.md`).

Talk first, outside of the queue: `asyncio-sendfile-fallback-corrupts` (known, gh-160321): the fallback of `loop.sendfile()` sends wrong data to a slow
peer. The issue was closed by a change of the documentation only, and a PR for it was closed unmerged. The user answers on the issue in their own words
before any PR (see its `checks.md`).
