# Checks for the HTMLParser decimal reference fix

Date: 2026-12-27. Bug record: `bugs/textlibs-html-parser-charref-letter.yaml`.

## The fix

One line: `charref` becomes `&#(?:[0-9]+[^0-9]|[xX][0-9a-fA-F]+[^0-9a-fA-F])`.

- HTML standard, "Decimal character reference state": ASCII digits continue the number, `;` ends it, "Anything else"
  is a missing-semicolon parse error and is read again as text. `html.unescape()` does the same.
- The record also suggests handing over only the number at the end of the input (`:336-343`). That is not needed.
  When `charref` does not match and `incomplete_charref` does, the digits now run to the end of the buffer, so
  `rawdata[i+2:]` is only the number.
- No lookahead is needed: `[0-9]+[^0-9]` cannot match by giving back a digit.

| Fed (then `close()`) | Before | After |
|---|---|---|
| `&#12` / `3;x` | waits; charref 123, data x | same |
| `&#12` / `3a` | charref `123a` at close | charref 123, data a |
| `&#12` | charref 12 at close | same |
| `&#12;` | charref 12 at once | same |
| `&#`, `&#x` | data at close | same |
| `&#` / `12b` | charref `12b` at close | charref 12, data b |
| `&#x` / `ab;` | charref xab | same |
| `&#xab` / `cg` | charref xabc, data g | same |

## Old and new parser on random texts

231,131 texts (2 seeds; up to 10 characters of `&#1axg;<b>`, or up to 9 pieces such as `&#`, `&#x`, `<b>`, `<title>`,
`<script>`, `<!--`, `&amp`, quotes), each fed whole and split at every position: 2,233,873 runs. Adjacent data is joined.

| Difference | Runs |
|---|---|
| old charref had the number and following text -> number, then the same text as data | 7,077 |
| old charref had the number and following markup or references -> number, then these parsed | 8,756 |
| any other difference | 0 |

- Every difference has a decimal reference directly before a-f or A-F, and starts at that charref call.
- `convert_charrefs=True`: no difference.
- The new parser never passes anything but a number to `handle_charref()`.
- The new result for a text equals the *old* result with the missing `;` put in. No exception.
- Splitting the input changes the result in 1,238 runs (1,236 before). The shortest cases are a separate, existing
  problem with *named* references: `&F-` / `->` gives entityref `F`, but fed whole `F--`. The two extra runs have
  such a reference in text that the old parser swallowed. Not touched here.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

| Query | Relevant results |
|---|---|
| HTMLParser charref | #140875 / PR 140904 (merged), PR 152040 (open), #50911, #64487, #131535 (closed) |
| HTMLParser handle_charref / html.parser charref | the same, #57842, #67333 (closed) |
| html.parser numeric character reference | #158722 (closed, very long numbers) |
| HTMLParser convert_charrefs | #140875, #158721, #158722, #67626 (closed) |
| HTMLParser unclosed charref | PR 140904 and its backports 141745, 141746 |
| HTMLParser incomplete charref | #67333 (closed) |
| HTMLParser goahead | #157003, #70398, #61612 (open, other problems) |
| BeautifulSoup html.parser | #102555, #77057 (closed) and other closed ones, unrelated |
| HTMLParser character reference without semicolon | #69426 (closed, attributes) |
| html parser character reference semicolon / HTMLParser decimal reference letter / HTMLParser swallows rest / HTMLParser close text lost | nothing related |
| incomplete_charref / HTMLParser charref hex digit | none |

**No duplicate found**, judging by titles; the bodies of #50911, #64487, #131535 and #158722 were only skimmed.

- **gh-140875 / PR 140904** (Serhiy Storchaka, reviewed by Ezio Melotti, backported to 3.13 and 3.14) added
  `incomplete_charref` and the call at the end. The `charref` regex is older. With the parser from before that PR
  the issue example already lost the markup, as `data '&#169ACME</p><b>more</b>'`. But if a `;` came anywhere later,
  the old code passed `&#` as data and went on parsing. So the PR made the loss more common; `issue.md` does not say so.
- **PR 152040** (open, gh-70398) adds checks elsewhere in `goahead()`. This diff applies cleanly on top of it.

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev). Nothing was built: `Lib/html` and `Lib/test` with the
patched files were put first on `PYTHONPATH`, and the imported paths were checked.

- The issue example fails as described on 3.14.4, 3.15.2 and main, and gives the expected output with the fix.
- `test_unclosed_decimal_charref_before_hex_letter` fails without the fix (the only failure) and passes with it.
  `_run_check` feeds each string both whole and by character.
- `-m test test_htmlparser test_html` with the fix: SUCCESS, 71 run, 2 skipped (need `-u cpu`; an earlier run with
  `-u cpu` and one redundant line more in the new test: 71 run, none skipped, SUCCESS).
- Beautiful Soup 4.15.0 with `html.parser`: `find('a')` is `None` on 3.14.4 and main, and finds the link with the
  fix. It was not rerun on 3.15.2 here; the parser file there is identical to main.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Does it change what callers get?* Yes, only where the name was not a number before. Such a name made
  `int(name)`, as in the example in the docs, raise `ValueError`.
- *`&#169A` could be a hexadecimal number without its `x`.* The standard and `convert_charrefs=True` read 169.
- *Can the caller tell `&#169A` from `&#169;A`?* No, but this is already so for `&#169X`.
- *Performance?* The regex still scans the digits once and gives up at the first mismatch, as before.
- *Backport?* 3.14 and 3.15 are affected. 3.13 has the same two regexes; whether it still takes such a fix is up to
  the maintainers.
