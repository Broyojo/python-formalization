# Notes of the review revBL (47 rows: 45 FAITHFUL, 2 HOLLOW)

## Defects
- wsgiref-handler-headers, `write`: `plusBy "+="` (its error noPlusX, Sk/Send.lean:13) has one text for all wrong types. CPython has others for bytes, bytearray, list and tuple on the left (checked on 3.15.2).
- The same helper serves socket-sendfile (`socket._sendfile_use_send`, `_sendfile_zerocopy`, Sk/Send.lean:109 and 210) with an offset of bytes, list or tuple. Those rows are not in this list and await their own review.
- Fi/Read.lean `joinM` and Tm/Snap.lean `addN` do it right: the first has the texts by the type on the left, the second asks the outside for them.
- unittest-mock-patch-run, `get_original`: an object or a slice as index of a text `__dict__`. The generator makes no slice, no object with `__index__` and one shared nan only, so its 100% does not reach this.

## Limits that the English lacks
- unittest-mock-patch-run: "A text as `__dict__` takes an int or a bool as name only; a slice and an object with an `__index__` are out of scope." This sentence or the mend is needed.
- unittest-mock-patch-run: "An instance of a subclass of tuple inside a tuple name is equal only to itself."
- utFrame: "Two nans with the same 64 bits are one object here." It says that a nan is the same key only as itself, but not that two nans cannot be told apart.
- fileinput-open: "os.fspath() gives a text, bytes or an object" (another answer is NOT THE SHAPE; the real function gives no other).

## Helpers changed since ffbc0943
- Truth of floats, sameKey/keyEq (ints above 2**53, inf, -0.0, bool, nested tuples), indices of a text, IntText with floats: read, right except for the points above.
- No counted row was found that no longer holds, so there is no extra line in verdicts.tsv.

## Not checked line by line
- The proofs of the `_iff` theorems and the evaluation of the wrong functions (no Lean was run); that the entries are proven is from coverage/registry.tsv.
- Binary64, UnicodeObj.isDigit, isSpace and unicodeUpper, the lower() of a text.
- The other rows of the shared statements (`_patch.__enter__`, `__exit__`, Traceback.format and so on).
- The 100% of the difftests is the claim of the entries; the generators were read, not run.

## Patterns
- The mends hold where the shared helper asks the outside or has a table of texts by type; they fail where one text stands for all types.
