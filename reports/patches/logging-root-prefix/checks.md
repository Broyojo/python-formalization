# Checks for the logging parent fix

Date: 2026-12-27. Bug record: `bugs/textlibs-logging-root-prefix-parent.yaml`.

## The fix

One condition in `Manager._fixupChildren()`: `if c.parent is self.root or c.parent.name[:namelen] != name`.

- The parent of `c` is the root logger or a logger whose dotted name is above `c`. The text comparison is right for the
  second kind and wrong for the first, which is above every new logger.
- For `root` itself, `logging.getLogger('root')` gives the root logger, so only `Manager.getLogger('root')` shows the bug.
- Not changed: names with two dots side by side (`bugs/textlibs-logging-adjacent-dots.yaml`), which is another defect.

## Tests

Linux x86_64, existing main build (3.16.0a2+dev). Nothing was built: a copy of the `logging` package and of the tests
was put first on `PYTHONPATH`, and the imported paths were checked.

- 60,000 random sets of 2 to 7 names from the parts r, ro, roo, root, x, rx, s, made in random order; each parent compared with
  the nearest existing dotted ancestor. Wrong parents before: 7,943, all of them r, ro, roo or root. After: 0.
- `test.test_logging` with the new test: 298 tests. Without the fix only the new test fails, for r, ro, roo and root.
  With the fix: OK, 4 skipped.
- The reproducer gives the wrong parent on 3.14.4, 3.15.2 and main.
- Not run: the full test suite.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

logging fixupChildren; logging logger parent root prefix; getLogger parent order creation; logging hierarchy wrong parent;
logging logger named r; and the queries in the bug record. **No duplicate found.** Related: gh-150818 / PR 150941 (merged) sets the
parent before the logger is published; it does not touch this condition.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
