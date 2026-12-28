# Checks for the renameNode() fix

Date: 2026-12-28. Bug record: `bugs/textlibs-minidom-renamenode-drops-attribute.yaml`. `fix.diff` is against main of 2026-12-28 (49b73361b9).

## Tests

Linux x86_64. Nothing was built: `Lib/xml/dom` and `test_minidom.py` of main of 2026-12-28 were put first on `PYTHONPATH` of the existing main
build (2026-11).

- `test_minidom`, `test_pulldom`, `test_xml_dom_minicompat`, `test_xml_dom_xmlbuilder`: 192 tests. Without the fix only the new test fails.
  With it: OK.
- 30,000 random sequences of renames, removals and new values, compared with a plain dictionary: 12,796 lost an attribute before, 0 after.
  Setting the value of an attribute after a rename raises IndexError with and without the fix: that is
  `textlibs-minidom-removed-attribute-owned`, a separate bug.
- Not run: the full test suite, Windows, macOS.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

minidom renameNode; minidom setAttributeNodeNS; minidom _attrsNS; minidom attribute disappears; minidom duplicate localName; minidom renameNode
setAttribute IndexError; and the queries in the bug record. **No duplicate found.** gh-159637 (fixed) is about prefixed names. gh-162371 and its
open PR gh-162372 check the names given to renameNode() and touch other lines of the same function: look at them again before filing.

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
