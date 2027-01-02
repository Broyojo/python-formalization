# Review rev51A: Modules/unicodedata.c, 28 rows: 27 FAITHFUL, 1 HOLLOW

## HOLLOW
- find_syllable (unicodedata-names). Only the English is wrong; law, mirror and proof are right.
  Sentence: "finds the longest entry of the column that the text begins with". PyOS_strnicmp() takes no account of case.
  Input: lookup("hangul syllable gag") or "\N{hangul syllable ga}", that is find_syllable("gag", &len, &pos, 19, 0): len 1, pos 0.
  By the sentence "gag" begins with no entry but the empty one: len 0, pos 11. Nothing else in the entry corrects it.
  Mend: add "small letters taken as capital ones" to the sentence. Optional: a wrong function that compares with case in Wrong.lean.

## Mended from rev50C
- normalize(), is_normalized(): Forms has Self as an argument, both laws and sentences have it, and the module or NULL for
  ucd_3_2_0 is refuted (isNormalized_wrong6, normalize_wrong7, normalize_wrong8).

## Notes, not defects
- _lookup_dawg_packed: "gives the place of the name in the list" also leaves out small letters ("space" gives the place of SPACE). The notes
  name "a search that wants capital letters" as wrong, so it was let pass; put the same words there as well.
- "The last two are not true for each older database": older_open refutes only NFD of NFC. NFC of NFC failed for none of my texts with the
  real ucd_3_2_0. It is false for the made-up old0 of Wrong.lean (C U+0301 gives U+0106, then C), but no theorem says so. Better say which
  of the two the example is for, and that NFC of NFC is not settled for ucd_3_2_0.
- Parsing of the arguments is not left out by name in unicodedata-names, as it is in unicodedata-quick-check: TypeError for name("ab"),
  name(5), lookup(5), lookup(None); UnicodeEncodeError for lookup("\udc80").
- lookup() takes bytes too; for bytes that are not UTF-8 the text of the KeyError has U+FFFD for them: lookup(b"\xe9\xff"). Not said.
- A failure of memory for the str of name() and lookup() is not said.
- The frame of Una speaks of "buflen - 1" in the packed search; the C has bufpos + 1 == buflen and bufpos + size >= buflen.
- No entry says that unicodedata.UCD cannot be called ("cannot create 'unicodedata.UCD' instances", a flag of ucd_type_spec). It is in no
  body of these rows; Ums names the spec only.
- unicodedata_create_capi: that the structure is static (gh-149449) is in the sentence and the difftest, not in the law.

## Own runs on 3.15.2
- NFD, NFKD, NFC, NFKC by an implementation of my own against both databases: 117086 texts (each decomposable character, 60000 single codes, pairs
  with 0-21 marks between, Hangul, surrogates, characters new since 3.2.0, the five corrections): no difference.
- NFD NFD and NFC NFD hold for both databases; NFD NFC failed for no text with the module and for 840 calls with ucd_3_2_0, as the entry says.
- Each character of nfc_first and the 19 leading consonants have class 0. Stack: 4 places without k, 18 with k, for each code.
- Prefixes, syllables and ranges in Lean equal the header (21 ranges).
- lookup() and name(): cut and too long syllables, leading zeros, a range of another prefix, 256/257, aliases, sequences, \N{}, namereplace.

## Not checked
- No build, audit or difftest was run. The proofs were not read in full; definitions, laws and the wrong functions were.
- Each name of the packed table (only the check script of the author does that), failures of memory on a real interpreter.
- No CPython bug was found, so main was not looked at.
