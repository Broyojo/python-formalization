# Checks for the canonicalize() prefix fix

Date: 2026-12-28. Bug record: `bugs/textlibs-c14n-prefix-twice.yaml`. `fix.diff` is against main of 2026-12-28 (705551fe60). The leak of
declarations to the next sibling and the lost start tag were found while the fix was tested; they are not in the bug record.

## Tests

Linux x86_64. Nothing was built: the files of main of 2026-12-28 were put first on `PYTHONPATH` of the existing main build (2026-11).

- `test.test_xml_etree` with the three new tests: 274 tests. Without the fix only the new tests fail. With it: OK, 6 skipped.
- `test.test_xml_etree_c`: 292 tests. `test_itertext_qname_tag` fails with and without the fix, because the C module of the build is older than
  the test. Everything else is OK with the fix.
- 30,000 random documents with up to three namespaces, four prefixes and `xmlns=""`, parsed before and after `canonicalize()`, on 3.15.2:
  without the fix 6,466 differ (2,972 of them are not well-formed); with it none.
- Not run: the full test suite, Windows, macOS.

Possible objections:

- The output changes for some documents that were right before, for example where the default namespace is declared again further in: an element
  then gets the prefix that is in scope there. The meaning is the same, but a stored canonical text may differ. This may speak against a backport.
- canonicalizing the output again can still pick another prefix (3,761 of the 30,000; 231 without the fix). The meaning is the same. The parser
  does not hand over the prefix that a name had, so the class cannot always keep it.
- A prefix in a text of *qname_aware_tags* that only a sibling declared is now an error. It was resolved by accident.
- `rewrite_prefixes=True` declares a prefix for "no namespace" (`xmlns:n0=""`); the fix does not touch this.

## Duplicate search (python/cpython, `--include-prs`, open and closed, unquoted words)

canonicalize namespace prefix; C14NWriterTarget; canonicalize duplicate attribute; c14n prefix rewrite; canonicalize xmlns twice; ElementTree
canonicalize unparsable; canonicalize qname_aware_tags; canonicalize empty element; canonicalize missing start tag; canonicalize; and the queries in the
bug record. **No duplicate found.**

## Before filing

Repeat the duplicate search and `git apply --check` on main of the day.
