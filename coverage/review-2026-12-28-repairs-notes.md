# Review A: 163 rows, 101 FAITHFUL, 62 HOLLOW

## HOLLOW by kind
- 58 rows NAME-CUT ONLY (57 operator rows, cache_from_source): no wrong function of the old notes passes any more. The TypeError text has the uncut type name; CPython cuts it. This follows the literal rule "known to differ for an included input". One change of the shared texts, or one sentence, settles all 58; a reader who takes `name` as "the name as printed" would call them FAITHFUL.
- 1 wrong for an included input: Future.set_exception (objects that have a __traceback__ and are no exception).
- 3 where a wrong function passes: _get_zlib_decompress_func, _get_zstd_decompressor_class (returned object), _get_supported_file_loaders (.abi3.so).

## Limits that the English lacks
- corelibs-operator-table-binary, -inplace, -compare: "Type names are at most 100 bytes (CPython cuts them there)."
- corelibs-operator-table-unary: "Type names are at most 200 bytes."
- corelibs-operator-table-compare: "The recursion check of PyObject_RichCompare (RecursionError) is not modelled."
- importsys-cache-from-source, importsys-cache-fspath-pathlike: "Type names are at most 200 bytes."
- asynciofut-val-set: "The object has no __traceback__; type names are at most 100 bytes."
- pygrammar-tok-detect, -detect-whole: "readline returns bytes, bytearray, str or an object of a builtin type without startswith" (now only in the text of TokPy.lean).
- importsys-pkgutil-walk-whole: "Items of __path__ are compared as str; unhashable items are not modelled" (now only in Pkgutil.lean).
- importsys-zip-source-helpers: "The last three members of the tuple for time.mktime are -1" (only in a docstring; a wrong isdst passes).
- importsys-zip-get-data-whole: "inflate stands for decompress(raw_data, -15)"; other window bits pass.
- importsys-zip-read-directory-whole, importsys-zip-init-whole: "An archive path with lone surrogates is not kept in the path attribute of the exception" (toS makes a Lean String). Read very strictly this too makes these two rows HOLLOW.
- bytecode-check-except-type-valid: "PyExceptionClass_Check and PyTuple_Check are isExcClass and tupleCheckItems?, used as given."
- importsys-cache-from-source-prefix: a relative path with a directory (pkg/m.py) is only in importsys-cache-from-source, through pathAbspath.

## Not checked line by line
- Grammar: items, order, cuts, lookaheads and guards of the 73 rules and their helpers were compared with parser.c by script; actions by eye. Older pygrammar-rule-* entries were not reread.
- ZipMendWrong.lean not opened. Older entries of a row were read as propositions only where the new one depends on them; importsys-cache-roundtrip*, importsys-import-twins-*, futures-wait and asynciofut-val-done-stays only by their English. FileFinderRules and ZipModulesRules not reread.
- No Lean was run; "proven" is taken from the files (no sorry) and the build gate.

## Patterns
- Specs that take the function as an argument, with refuted wrong functions beside them, work well.
- What remains is in values the model leaves out (Unit results) and in helpers stated for one easy shape (replSo).
- Texts with type names need one shared cut (%.100s, %.200s).

# Review B notes (92 rows: 81 FAITHFUL, 11 HOLLOW)

## Statement or note that is wrong
- `textlibs-struct-pack-pointer`: "pack('P', v)" gives struct.error('int too large to convert') for an int out of range (s_pack_internal, _struct.c:2403) and lets the OverflowError out only for an `__index__` object (run on 3.15.2). The statement is right for np_void_p itself. Say "np_void_p(v)", and turn the note round: it has the two the wrong way.
- `bytesobj-bytes-resize-value`: n = 0 gives the shared empty bytes with its own hash field (row HOLLOW).
- `corelibs-enum-getitem-len`: false for `_x_`, `mro`, `__a__`, `_E__p` (two rows HOLLOW).
- `pyio-buffered-readinto-loop`: a raw `readinto` that answers a negative int (row HOLLOW; BufPy.lean, about line 425, says that the harness never does).

## Limits that the English lacks
- `dictset-set-iteration`: add "the position is at most mask + 1", or better drop it (row HOLLOW).
- `bytesobj-bytes-writer-allocated`: the returned size is not stated (row HOLLOW).
- `ipaddress-net-order`: "any other object" is one without a `version` attribute; add "an object that only looks like a network is not covered".
- `datetime-zoneinfo-tzif-header`: add "the version byte is NUL or a digit; any other is the ValueError of int()", and "`__init__` with its seven values only".
- `corelibs-enum-getitem-len`: add "an unhashable key is not covered".
- `sequences-deque-rotate-items`: add "the default n = 1 and `__index__` arguments belong to the clinic wrapper".
- `misc-ctx-exit-no-stop`: add "the text after throw is taken from the model's configuration".
- `bytesobj-bytes-writer-steps`: add "what a failed call leaves in the writer is not stated".
- `bytesobj-list-slice-subscript`: the positions are those of RangeSlice.listSlicePositions, a mirror of the C steps; add that `RangeSlice` proves them equal to the range.
- `abstract-inplace-multiply-exact`: the binary slots are helpers with entries of their own; say so.

## Not checked line by line
- Proof scripts (statements, models and wrong functions only). No build, audit or difftest was run: that the entries are proven rests on the registry and the build gate.
- The older entries named beside the new ones, except where a verdict rests on them; the slice branch of `bytearray_ass_subscript` rests on the `ass-*` entries as the last review left them.
- `lu_*` and `lp_*` complex routines: compared with the C by reading; no test reaches them.
- `math.nextafter`: by reading, no run. Set iterator, load_put, super.__get__, bytearray items, `_PyBytes_Resize`: also run on 3.15.2.

## Patterns
- One conjunct per function and one-pass loop laws with every failure work well.
- "A row of str", "one field", "a well-formed file": the commonest mixed case or the failure stays out.
- A model type that drops the return value (Writer -> Writer) hides a wrong function.
- "For every input" statements were not run at their odd inputs: 0, dunder names, a shrunk table, negative answers.
