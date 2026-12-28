# Notes on the failed rows (17 of 160)
Standard used: FAIL if a wrong function meets every proven entry that the ROW NAMES. Kind `ids` = the wrong
function is excluded by another proven entry that the row does not name (8 rows; mostly mended by adding the id).
The other 9 need a new or a stronger statement. Neighbours below were looked at (ids, functions, some
propositions), not reviewed as rows; numbers are rough.

## Statement missing (9)
- Grammar/python.gram dotted_as_names (`pygrammar-rule-as-names`): same entry, same fault: import_from_as_names
  (helper 297). A script found 8 of 26 gather helpers with no GatherSep statement in Peg/Rules: 291, 297, 300, 311,
  317, 343, 380, 415, used by NamesStmt (global, nonlocal), AsNames, WithStmt, OrPattern, Slices, DelTargets,
  InvalidImport. About 8-9 rules; read each, the loop may be stated in another form.
- for_stmt (`pygrammar-rule-for-stmt`): the same script found no clause for a missing ':' in WhileStmt, IfStmt,
  ElifStmt, CaseBlock, ClassDefRaw, FunctionDefRaw. With for_stmt 7 rules. WithStmt, MatchStmt, ExceptBlock have one.
- calendar.py main (`calstat-calendar-main-exact`): only this row in the file. Three other statements also begin after
  parse_args: Pickle.lean:491 (pickletools), PyGrammar/Lexer/Entries.lean:311 (tokenize._main), and
  PyGrammar/AstLib/Entries.lean:227 (ast.main). About 4 rows in all.
- _csv.c Reader_iternext_lock_held: Reader_iternext has a subset of its entries, so it fails too. parse_process_char
  has the round trips and eat-crnl only: look at it (escape and QUOTE_NONNUMERIC states). 1-2 more rows.
- _datetimemodule.c iso_week1_monday (`datetime-isocalendar-roundtrip`): C and Python share ONE model function
  isoWeek1Monday, so the twin entries cannot see a wrong start of the week, and `datetime-fromisocalendar-exact` is
  only the inverse. Also hit: Python _isoweek1monday, likely date_isocalendar (C), date.isocalendar,
  date.fromisocalendar, _isoweek_to_gregorian, datetime_date_fromisocalendar_impl: up to 6 rows. One statement mends
  all: the week-1 start is a Monday within 3 days of January 1 (w1 lemmas of IsoCalProps.lean are near it).
- bytearrayobject.c PyByteArray_AsString (`bytesobj-bytearray-resize-wf`): bytearray_length has this entry only and
  fails the same way. The other 6 functions of the entry have further entries. 1 more row.
- bytearrayobject.c bytearray_setitem_lock_held (`bytesobj-bytearray-item-after-index`): bytearray_setitem and
  _getbytevalue have this entry only. ItemSpec (ByteArrayProps4.lean) gives indexes in range and values outside
  range(256), but no IndexError and no negative index. bytearray_ass_subscript(_lock_held): check the same. 2-4 rows.
- listobject.c PyList_AsTuple (`bytesobj-capi-agree`): only its conjunct has `l <> []`. The conjuncts for Insert, Append,
  SetSlice, Extend are `= .ok o' -> ...` (success is a hypothesis), but these rows also name bytesobj-capi-list-ops.
- setobject.c setiter_iternext (`set-iter-order`, `setiter-reduce-body`, refuted `set-iter-len`): setiter_len was
  withdrawn for the same kind of reason. No proven entry lists setiter_iternext. No other row.

## Only the id is missing (8)
- datetime_time_replace_impl: add `datetime-time-replace-int`. That entry has pyFile Lib/_pydatetime.py and lists the
  function as "C datetime_time_replace_impl" (pattern 6).
- array_do_extend: add `sequences-array-iter-extend-exact` (it goes through arrExtend). array_resize: add
  `sequences-array-sizeof-exact`.
- binascii.c base32_decode_fast: add `textlibs-binascii-base32-exact` (a2bB32 runs fast32). The same for
  base32_decode_octa, and base64_decode_quad / base64_decode_fast with `textlibs-binascii-base64-exact`. The encoders
  (base32_encode_quint/_fast, base64_encode_trio/_fast) have the round trip only too: see if an exact b2a entry exists.
  7 more rows.
- bytesobject.c PyBytesWriter_Create: add `bytesobj-bytes-writer-finish`; byteswriter_create the same.
  _PyBytesWriter_CreateByteArray, ResizeAndUpdatePointer, GrowAndUpdatePointer, WriteBytes: that entry only. About 5 rows.
- exceptions.c PyUnicodeDecodeError_GetObject: add `typeobj-exc-unicode-capi-attrs`. Same entry alone in 15 of 19
  rows of `typeobj-exc-unicode-getters`: GetEncoding, GetObject, GetReason and GetStart (GetStart: `typeobj-exc-unicode-capi`).
  The 3 _impl helpers have no type check. About 10 more rows.
- setobject.c set_table_resize: add `set-new-size-minimal` (its function list is empty). set_clear_internal: add
  `set-clear-body`; look at set_empty_to_minsize, which `set-clear` lists too.
## Patterns for a script
1. Rows whose proven ids all match round-?trip|inverse|-wf$: 72 rows found (23 in _struct.c, 9 binascii.c, 5 each in
   array and enum). Not all are bad: struct unpackers are fixed when the pack side is exact.
2. Entry lists a function whose mirror's name is not in the proposition or in the definitions it unfolds to (AsString).
3. A conjunct with `f x = .ok r ->` or `.ok w ->` and no conjunct `exists r, f x = .ok r` for the same f: success never stated.
4. callRule with a gather or loop helper id and no GatherSep / LeaderLoop / Loop0Over for that id.
5. `expectToken N s = (.tok ...` in a rule statement with no `(.null` clause for the same N.
6. Proven entry whose function list is empty or uses "C name" under a Python pyFile: its rows may miss the id.
7. Right side of an equation is another model function that no entry of the row unfolds (tmReplaceC, baSetItemRaw).
8. Twins that share one Lean definition: "they agree" says nothing about it (isoWeek1Monday).
9. Hypotheses `l <> []`, `0 < n`, `isSubtype .. = true` with no conjunct for the other case.
