# Checks for the sendfile() fallback

Date: 2026-12-31. Met while modelling `Lib/asyncio/base_events.py`. NOT our finding: gh-160321. `fix.diff` is against main 9fc0d98a1c.

## Before anything is filed: talk first

- gh-160321 was closed on 2026-12-28 by GH-164604, which only documents that a buffer given to `write()` must not be changed. The fallback breaks that
  rule itself, so the corruption is still there. On 2026-12-29 dpgeorge asked there whether the fallback still needs to be fixed; no answer so far.
- gh-164193, a larger fix of the fallback (buffers used again in turn), was closed unmerged on 2026-12-21: a maintainer objected to generated PRs and
  asked for a talk on the issue first. So David answers on the issue in their own words, and opens a PR only if a maintainer wants one.
- moriyoshi proposed the design of gh-164193 and measured the copy: 32.4 ms against 27.8 ms for 64 MiB. Be ready to say why a copy: it is one line, and
  it holds no large buffer for a short read.

## Tests

- Linux x86_64, 1 MiB over a socketpair to a slow reader: wrong bytes on 3.14.4, 3.15.2 (961536 of 1048576) and a main build of 2026-10-29 (40704);
  none with the fix, five runs each.
- The new test, on 3.15.2: fails for select, poll and epoll without the fix, passes with it. The other tests of main's `test_sendfile.py` give the same
  12 failures on 3.15.2 with and without the fix (the file is newer than the library). Run it on a checkout of main before filing, on macOS too.
- `fix.diff` applies cleanly to main of the day (`patch --dry-run`).

## To know

- The fallback is the only way on Windows with a selector loop, and for SSL and files without `fileno()` everywhere.
- Not part of this: `_sock_sendfile_fallback` also uses one buffer, but waits for `sock_sendall()`, so it is right.
