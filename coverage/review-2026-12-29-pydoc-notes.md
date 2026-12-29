# Review of 70 rows of Lib/pydoc.py: 69 FAITHFUL, 1 HOLLOW

## HOLLOW
- HTMLDoc.section (pydoc-html-parts): `'&nbsp;' * width` is an OverflowError for an int outside Py_ssize_t. Run on 3.15.2: width 10**30,
  2**63 and -10**30 all raise. `Blanks` (Pyd/Links.lean:35) gives `n.toNat` copies, so for -10**30 it states a page without blanks.
  The entry admits any int. The generator (op_section) has only 0, 1, 3, 6, -1, True, None and "x". The text differs by the path
  taken: "cannot fit 'int' into an index-sized integer" or "Python int too large to convert to C ssize_t".
  Fix: state the OverflowError, or write "the width fits a Py_ssize_t" as a limit. Either is enough for the row.

## Limits that the English lacks
- all entries: an object that is no None, bool, int, text, list, tuple or dict counts as true
  (0.0, an empty set, an object with a false `__bool__`): add "an object of the outside is true".
- pydoc-synopsis: "the __doc__ of the loaded module is a text, None, a bool or an int".
- pydoc-html-docs, pydoc-text-parts (formattree): "classes are equal when they are identical" (`bases != (parent,)`);
  only the pages entries say it.
- pydoc-html-pages: "the __module__ of a base is a text when its module is found".
- pydoc-html-pages: tuples as values of attributes are one key only when written alike ((1,) and (True,) are one key in Python).

## The narrowed generators
- repr_instance, ordinary objects: the law asks repr, `__class__` and `__name__` by calls, for any object. No difference found.
- describe, odd objects: all tests and names are calls. No difference found.
- ErrorDuringImport, tuples: the tuple branch is stated and generated with 0 to 4 and 12 members. No difference found.
- synopsis, `_load` never None: a written limit, and not a common case. Accepted.
- The git log has mainly whole-file additions, so these were judged from the present generators and statements.

## The two oddities of the source
- docclass: getattr(object, name) with the name of the class is in AnchorStep and in the English.
- formattree: the UnboundLocalError with its text is stated for HTMLDoc and TextDoc (run for TextDoc on 3.15.2).

## Not checked line by line
- The proofs, and no build, audit or difftest was run; `.proven` was taken from the registry.
- HtmlWrong.lean and FindWrong.lean: only the laws and the conjunctions. TextDocWrong.lean: only the laws, headings and conjunctions.
- UnicodeObj.unicodeRepr, unicodeLower and isSpace; Diff.lean (the JSON handler).

## Patterns
- Each law is an iff with the mirror, so one result and one log pass. The weak place is the arithmetic that is not a call.
- Methods of self are calls: the page rows do not state what the parts write; the rows of the parts do.
