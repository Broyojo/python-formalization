# Checks for the argparse blank help fix

Date: 2026-12-27. Bug record: `bugs/corelibs-argparse-blank-help.yaml`.

## The fix

8 lines added and 4 removed in `_format_action()`: collect `help_lines` first, then test them.

- The record suggests expanding first. That is not needed: the check before the expansion stays, so a text that is blank
  as written is still not expanded, and no error in the `%` text is raised earlier or later. (`add_argument()` already
  expands the text once to check it.)
- Subclasses that override `_split_lines()`: called with the same arguments and as often as before. A result that is not
  empty is printed as before (`['']` too). An empty one raised IndexError and is now a blank help. Test the lines and
  not the text, because only `_split_lines()` knows what is left.
- gh-68632 / PR 28050 added both checks and a test with `choices=[]` and `help='%(choices)s'`. Its text is empty after the
  expansion as well, but the entry is the last of its section, so the missing line end did not show.
- With colors on, main wraps the value in escape codes, so the text is not empty there. This is from reading the code
  (`_split_lines()`, "nothing visible to wrap", PR 154634); that is why `issue.md` says to turn colors off.

## Old and new formatter on random parsers

114,632 parsers in 2 runs (one with FORCE_COLOR=1): 1 to 4 options with help texts from 16 pieces (`%(default)s`,
`%(nope)s`, blanks, newlines, no-break space, ...), 9 defaults, subcommands, short and long names, the 5 formatter classes
and 3 subclasses overriding `_split_lines()`.

| `format_help()` | Parsers |
|---|---|
| same text | 65,519 |
| same exception (nearly all from `add_argument()`, for a bad `%` text) | 44,465 |
| IndexError -> help text | 4,507 |
| entries on one line -> a line end added, nothing else | 141 |
| any other difference | 0 |

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

argparse IndexError help; argparse format_help IndexError; argparse blank help; argparse whitespace help; argparse help
empty default; argparse default empty string help; argparse help newline missing; argparse option same line help; argparse
_format_action; argparse _split_lines; argparse _expand_help; argparse help_lines. **No duplicate found.** Read:

- gh-68632 (closed, PR 28050): the first fix. gh-95842, gh-82765, gh-84136 (closed): the same, all with a help text that is
  blank as written.
- gh-71139, gh-77596 (closed): IndexError from an empty mutually exclusive group, in the usage. The record lists
  gh-71139 as the same symptom, but it has another cause.
- gh-73812 (closed): empty metavar, rejected as "a bad idea". A reviewer could say the same of a blank help text, but
  here the text is not blank as written.
- Open argparse PRs (163012, 162980 and others): none has this in its title.

## Tests

Linux x86_64, existing main build c76d734c1d (3.16.0a2+dev). Nothing was built: a copy of `Lib/test` and the patched
modules were put first on `PYTHONPATH`, with `PYTHON_FROZEN_MODULES=off`, and the imported paths were checked.

- The issue example fails as described on 3.14.4, 3.15.2 and main, and gives the expected output with the fix.
- `test_help_blank_after_expansion` fails without the fix (`''`: failure, `' '`: IndexError) and passes with it.
- This fix alone: `-m test test_argparse test_sys`: SUCCESS, 2,083 run, 9 skipped.
- All four fixes of this batch together: `-m test test_argparse test_sys`: SUCCESS, 2,085 run, 9 skipped.
  `-m test test_traceback test_code_module`: SUCCESS, 460 run, 1 skipped.
- `git apply --check` is clean on ef1fce0 (`vendor/cpython-main`) and on the files of main of today (70b1dbcd5e).

The directory on the test machine was deleted; no processes were left running.

## Questions a reviewer might ask

- *Why not let `_split_lines()` return `['']`?* It would not help subclasses, `RawTextHelpFormatter` included.
- *The trailing blanks after the option?* As for `help=' '`; an existing test expects them.
- *Backport?* 3.14 and 3.15 are affected.
