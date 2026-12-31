# Review of getargs.c, keywords (25) and three mended rows, branch next35land: 24 FAITHFUL, 4 HOLLOW

All four HOLLOW rows are false English. I found no wrong mirror, no false Lean law and no wrong function that a law admits.

## HOLLOW
1. converttuple, convertitem (getargs-tuple): "An exception of a call stays set, also when a message is written beside it (...); seterror() keeps it,
   and so the caller sees that exception and not the message."
   Input: 'w*:f' or '(w*):f' with b'x' (run): TypeError 'f() argument 1[, item 0] must be read-write bytes-like object, not bytes'; C clears the BufferError (:1359).
   Mend: "... stays set, but for that of PyObject_GetBuffer() for w*, which the message replaces (getargs-unit)".
   Borderline: getargs-unit says it right, and this entry points there for units.
2. vgetargskeywords_impl (getargs-kw-format, 4.) and parse_format (getargs-kw-parser): "A second '|', a '|' behind '$' and a second '$' are the SystemErrors ...".
   Before one parameter C looks at one '|' and then one '$'. A mark right behind that is taken for a unit. Run with PyArg_ParseTupleAndKeywords():
   '||i', (1,): SystemError 'argument 1 (impossible<bad format char>)'; '||i', (): success; '$|i', (): 'missing required argument'.
   parse_format() (read, not run): "impossible<bad format char>: '|i'". The three texts come only when a unit stands between the marks ('|i|i', '$i$i', '$i|i').
   Mend: "before a later parameter ..., and a mark right behind one that is no '|$' is an item that is not known".
   Borderline: a broken format; but the sentence names just this input, and Lib/test/test_capi/test_getargs.py:1268-1280 uses '||O', '$$O' and '$|O'.
   I did not count the wrappers, which share the text, as HOLLOW.

## Notes on FAITHFUL rows
- PyArg_ParseArrayAndKeywords: "does so when args is NULL and nargs is not 0, or kwnames ..." leaves out NULL for format and kwlist; the law has both.
- PyArg_ParseArrayAndKeywords with args NULL, nargs 0 and names in kwnames: C reads NULL, the law gives a result. The frame says it only for _PyArg_UnpackKeywords().
- _parser_init: when the tuple cannot be made in another interpreter, its exception goes with the other thread state, so there is none; only in the law.
- The slow text for a missing argument without a name: the number is the smaller of '|' and the names that are empty; only in the law.
- Citations within functions are 1 to 7 lines off in Gkw/Model.lean and Fast.lean: '|' and '$' :1760-1823 (not 1766-1822), the loop :1759-1893 (1765-1890),
  fast loop to :2457 (2452), twice :2461-2485 (2456-2482) and :2664-2688 (2659-2685), slots :2625-2662 (2623-2657), copy :2620-2623 (2617-2620).
- Frame of Gta: "NULL for args is an input of PyArg_Parse() only" also stands under getargs-empty, where _PyArg_NoPositional() takes NULL. Say "of the functions that parse".

## The conjunct taken out of vgetargs1
Allowed: C reads args there (PyTuple_Check(NULL)), no entry point passes NULL in an ordinary program, frame and model name it. The four wrong functions
are still real ones, and the counted rows that share the frame stay right.

## Limits of the author
- Surrogates in the text of a keyword: named; no ordinary program. Allowed.
- '(' without ')': named; undefined in C when the argument is converted. When it is missing or skipped C is well defined, but the format is broken. Allowed.
- A unit that is no ASCII, a parser with format and name, negative ints for _PyArg_UnpackKeywords(), a dict changed during the call: named, allowed.
- No limit that hides an ordinary program found.

## Bug record getargs-array-unexpected-keyword
- True: run on 3.15.2, REPRODUCED. The cause is right: :1839 lowers nkwargs, :1950 uses it as the end of kwnames. The fix is right.
- Main of today has the same two lines (source compared, not run). New: 13 searches and the comments of gh-144175 and gh-144283 (its PR, which could be
  named as related) show no duplicate.

## Possible other CPython bugs
- '||i' and '$|i' pass or fail by the arguments; the check "specified twice" misses marks that stand together. Broken formats only; not searched for duplicates.
- Main: the text for too many positional arguments moved to too_many_positional() (gh-66842), same texts.

## Not checked
lake, lean, Audit, difftests, proofs (statements read only). The fast functions and _PyArg_UnpackKeywords() were run only through a few builtins, without varpos and
minkw by themselves. _PyArg_Fini(), another interpreter, memory failures, threads, Windows: read only. Main was not run. The unchanged laws of getargs-tuple were not reread in full.
