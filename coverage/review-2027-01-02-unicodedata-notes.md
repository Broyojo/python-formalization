# Review rev50C: Modules/unicodedata.c, 32 rows: 30 FAITHFUL, 2 HOLLOW

## HOLLOW
- unicodedata_UCD_normalize_impl, unicodedata_UCD_is_normalized_impl (unicodedata-quick-check).
  `Forms := Bool -> Bool -> List Nat -> ...` takes nfc, k and the input, but not self. The C hands self on, and it decides
  the result: the older database has normalization_3_2_0 and its own unassigned characters. The law therefore admits
  `nfc_nfkc(module or NULL, input, k)` for ucd_3_2_0, and the English says only "gives for the input, with k".
  Inputs (run on 3.15.2): ucd_3_2_0.normalize("NFC", "\U0002F868") is U+2136A, the module's is U+36FC;
  ucd_3_2_0.is_normalized("NFD", "\u1b06") is True, the wrong one gives False.
  Mend: give Forms the self (here `older`) as an argument, write it in both laws and in the sentence ("with the same self"),
  and add that wrong function to Wrong.lean. The difftest already calls the forms with the right self.

## Exclusions (8): all right
Segment_dealloc, Segment_traverse, GBI_dealloc, GBI_traverse, ucd_dealloc, unicodedata_traverse, unicodedata_clear,
unicodedata_free: each body does only what its note says (untrack, drop references, free, Py_VISIT), under the stated policy.

## Notes, not defects
- find_nfc_index: "gives the index of the range ..., and how far the code is from its start" reads like two answers; it is their sum.
- decomposition: the limit of 255 bytes is in the notes only; better in the statement.
- str(segment) for a whole exact str is that same object; not said, and the value is right.
- The quick check value 3 counts as YES without yes_only and as MAYBE with it; the laws have it, no table has it.
- "New" (category_changed 0) is exact: 64645 characters, the same set as Cn in 3.2.0 and not Cn now. Characters unassigned in both
  can still have a change: U+0378 is bidirectional L now and "" in 3.2.0, through bidir_changed 0; the law covers it.
- Parsing of arguments is left out by name (TypeErrors for None, int, "", "ab", bytes; OverflowError for 2**70). Accepted for _impl rows.

## Own runs on 3.15.2
- 60000 random strs over all 18 property classes against a UAX 29 regex of my own: no difference. GraphemeBreakTest.txt is not in the
  tree (the test suite downloads it), so it was not compared.
- start/end negative, too big, crossed; end of the iterator twice; defaults None; form errors; subclasses of str; surrogates, private use, CJK.

## Not checked
No build, audit or difftest was run; the full proofs were only skimmed. Two threads on one iterator are out of the frame.
No CPython bug was found, so main was not looked at.
