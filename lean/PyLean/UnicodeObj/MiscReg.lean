import PyLean.Registry
import PyLean.UnicodeObj.MiscKind
import PyLean.UnicodeObj.InternMisc
import PyLean.UnicodeObj.DedentObj
import PyLean.UnicodeObj.LocaleProps

/-! Registry entries of the misc slice: `PyUnicode_KIND`/`PyUnicode_DATA`,
`unicode_invalid_character`, the `INTERNED_STRINGS` callbacks, the interned-string counts,
`_PyUnicode_InternInPlace`, `_PyUnicode_FromId`, `_PyUnicode_Dedent` and the current-locale codec. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def miscEntries : List Entry := [
  { id := "unicodeobj-misc-kind-data", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_KIND", "PyUnicode_DATA"]
    statement := "PyUnicode_KIND and PyUnicode_DATA for every object: a str or subclass instance gives its stored kind (1, 2, 4; not recomputed from the characters) and a pointer to its units in that kind followed by a NUL, no exception; for the canonical kind, 1/2/4 mean the largest character is below 256, below 65536, above; any other object gives -1 / NULL and TypeError('expect str, got <fully qualified name>')."
    source := "implementation (:15088-15106) against the kind boundaries of PyUnicode_New and the %T format"
    status := .proven, prop := ``MiscKind.KindDataSpec, thm := some ``MiscKind.kindDataSpec_proven
    notes := "Checked on 3.15.2 through ctypes: PyUnicode_New(1, 0xffff) holding 'a' is kind 2, a subclass instance gives its kind, TypeError messages use the fully qualified name ('fractions.Fraction', 'MiscOther' for __main__). Wrong bodies rejected (kind_wrong_rejected and the difftest): PyUnicode_CheckExact (subclass refused), the kind recomputed from the characters, 0 for ASCII, tp_name in the message. Difftest misc_kind / misc_data (difftest/unicodeobj_misc_diff.py)." },
  { id := "unicodeobj-misc-invalid-character", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_invalid_character"]
    statement := "In its release-build caller find_maxchar_surrogates, for every array of wchar_t units and every running maximum that is a code point, the scan fails exactly when a unit is above U+10FFFF, with ValueError('character U+<first such unit, lowercase hex, no padding> is not in range [U+0000; U+10ffff]'); otherwise it returns the maximum."
    source := "implementation (:1587-1593, :1631) against an independent definition (List.find?, foldl max)"
    status := .proven, prop := ``MiscKind.InvalidCharacterSpec, thm := some ``MiscKind.invalidCharacterSpec_proven
    notes := "Checked on 3.15.2: PyUnicode_FromWideChar([0x110000]) raises 'character U+110000 is not in range [U+0000; U+10ffff]', and 0xFFFFFFFF reads as U+ffffffff. Wrong bodies rejected: a SystemError (the Py_DEBUG callers), the running maximum or the last bad unit named, upper-case or zero-padded digits. Difftest capiw_fwc and capiw_ucs4 (unicodeobj_capi_diff.py, UO_SLICE=capiw) run this path." },
  { id := "unicodeobj-misc-hashtable-lookup", pyFile := "Objects/unicodeobject.c"
    pyFns := ["hashtable_unicode_hash", "hashtable_unicode_compare"]
    statement := "The INTERNED_STRINGS lookup of intern_common (:14360) through the hash and compare callbacks, for every hash function that never answers -1, every table that fits and every canonical key with a valid cached hash: it finds the entry whose key has the same characters, if any, and nothing otherwise; the key's hash gets cached."
    source := "implementation (:253-270) against an independent definition (equality of the units)"
    status := .proven, prop := ``InternMisc.HashtableLookup, thm := some ``InternMisc.hashtableLookup_proven
    notes := "Checked on 3.15.2: sys.intern(''.join(['__in', 'it__'])) is the static immortal object. Wrong bodies rejected: pointer comparison (a fresh copy finds nothing), a hash of the pointer, a compare that answers 1, a compare that ignores kind or length. Difftest misc_intern interns fresh copies of statically allocated names through every entry point." },
  { id := "unicodeobj-misc-interned-size", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_InternedSize", "_PyUnicode_InternedSize_Immortal"]
    statement := "For every world that fits and every interning call: the total is exactly the static strings plus the number of keys of the interned dict, the immortal count is the static strings plus the immortal keys, so the total exceeds it by exactly the mortal keys; after the call the keys are the old ones plus the text exactly when the call adds a key; the total grows by one exactly then and the immortal count grows by one exactly when a key becomes immortal (new immortal key or promotion), else both stay."
    source := "implementation (:222-249) and the intern_common model, against the dict's keys"
    status := .proven, prop := ``InternMisc.InternedSizeSpec, thm := some ``InternMisc.internedSizeSpec_proven
    notes := "Checked on 3.15.2 (sys.getunicodeinternedsize with and without _only_immortal, measured around each call): sys.intern of a new string raises only the total; PyUnicode_InternImmortal of it then raises only the immortal count. Wrong bodies rejected: a total of 2*nstatic + keys, nstatic + keys + 1 or keys alone (first conjunct, at nstatic = 1 and an empty dict), every key counted immortal, a stored counter not updated by promotion, the static table left out, a promotion counted as a new key. Difftest misc_intern compares both deltas for every operation." },
  { id := "unicodeobj-misc-intern-in-place-priv", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_InternInPlace"]
    statement := "_PyUnicode_InternInPlace(interp, p) for every world that fits and every object: a subclass instance or non-str is left alone; an exact str becomes the canonical interned object of its text, immortal or static; a new string is interned immortal in place (where PyUnicode_InternInPlace interns it mortal), and a mortal entry of the same text is promoted and returned."
    source := "implementation (:14477-14482) and intern_common"
    status := .proven, prop := ``InternMisc.InternInPlacePrivSpec, thm := some ``InternMisc.internInPlacePrivSpec_proven
    notes := "Checked on 3.15.2 through ctypes: sys._is_immortal of the result is True for a new string. Wrong bodies rejected: the mortal intern the name suggests, the identity function, always the argument (an equal string interned earlier is returned). Difftest misc_intern op priv." },
  { id := "unicodeobj-misc-from-id", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FromId"]
    statement := "_PyUnicode_FromId(id) for every world that fits, table, identifier and realloc outcome: a fresh identifier takes next_index (which grows by one), an assigned one keeps it; a filled slot is returned unchanged; else invalid UTF-8 raises the strict decoder's error (index stays assigned), valid UTF-8 interns the text immortal and returns the canonical object, stored in the slot so a second call returns it unchanged; if the array cannot grow, MemoryError with the text still interned."
    source := "implementation (:2054-2117)"
    status := .proven, prop := ``InternMisc.FromIdSpec, thm := some ``InternMisc.fromIdSpec_proven
    notes := "Checked on 3.15.2 through ctypes on _Py_Identifier structs: two identifiers with equal strings give the same immortal object, the second call returns it, the index advances by one per fresh identifier, '__init__' gives the static object. Wrong bodies rejected: no interning, mortal interning, no cache, a new index per call, the decode error before the index is assigned, the object returned when realloc fails. Difftest misc_intern op fromid (index relative to the first one assigned)." },
  { id := "unicodeobj-misc-dedent-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["search_longest_common_leading_whitespace", "_PyUnicode_Dedent"]
    statement := "For every buffer, the search returns the length of the longest common prefix of the leading spaces and tabs of the lines that are not only spaces and tabs (0 if none), and with a margin m > 0 the copy gives each line without its first m units, a blank line ended by '\\n' as '\\n', and undefined behaviour exactly for a shorter line that is not such a blank line."
    source := "comments at unicodeobject.c:13565-13570 and :13645-13649 (3.15.2: 'only supports spaces and tabs and doesn't normalize empty lines')"
    status := .proven, prop := ``DedentObj.DedentSpec, thm := some ``DedentObj.dedentSpec_proven
    notes := "Checked on 3.15.2 with python -c: margins of '  a\\n\\tb\\n' (0), '    a\\n  b\\n' (2), '    a\\n  \\n    b\\n' (4, output 'a\\n\\nb\\n'); dedent_witnesses. Wrong bodies rejected: the smallest indent, the first line's indent, blank lines counted in the margin, textwrap.dedent's whitespace set (a form feed is not indentation). Difftest misc_dedent." },
  { id := "unicodeobj-misc-dedent-obj", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Dedent"]
    statement := "_PyUnicode_Dedent for every argument and malloc outcome: a non-str is TypeError; a lone surrogate raises the UTF-8 encoder's UnicodeEncodeError for the first run; otherwise a margin of 0 returns the argument itself (blank lines untouched), else MemoryError if the buffer cannot be allocated, else the copy of DedentSpec decoded by PyUnicode_FromStringAndSize."
    source := "implementation (:13651-13721) and the 3.15.2 comment :13645-13649"
    status := .proven, prop := ``DedentObj.DedentObjSpec, thm := some ``DedentObj.dedentObjSpec_proven
    notes := "Checked on 3.15.2 with python -c (pymain_run_command, Modules/main.c:260): a command with an undecodable byte prints 'Unable to decode the command' and the UnicodeEncodeError; 'a\\n  \\nb\\n' runs unchanged. Wrong bodies rejected: normalising blank lines at margin 0, a new object for margin 0, the margin applied before PyUnicode_AsUTF8AndSize fails. Difftest misc_dedent." },
  { id := "unicodeobj-misc-encode-locale", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_locale", "PyUnicode_EncodeLocale"]
    statement := "PyUnicode_EncodeLocale for every argument, every locale (abstract wcstombs) and allocation outcome: NULL / non-str errors; MemoryError for the wide copy; U+0000 is ValueError('embedded null character') before the handler is looked at; a handler other than strict/NULL/surrogateescape is ValueError('unsupported error handler'); the first character the locale cannot encode (or an escape U+DC80..U+DCFF without surrogateescape) raises UnicodeEncodeError('locale', s, i, i+1, 'encoding error'); else the concatenated bytes cut at the first NUL."
    source := "implementation (:3736-3791, Python/fileutils.c encode_current_locale :702-793) against an independent definition (findIdx?, flatMap)"
    status := .proven, prop := ``LocaleCodec.EncodeLocaleSpec, thm := some ``LocaleCodec.encodeLocaleSpec_proven
    notes := "Checked on 3.15.2 under C, C.utf8 and ISO-8859-1 (locale_witnesses): '\\udc80' is an error at 0 strict and b'\\x80' with surrogateescape, 'a\\u20acb' fails at 1 in C, 'a\\x00b' with 'replace' is embedded null character. Wrong bodies rejected: the handler checked before the NUL, surrogateescape ignored, the position off by one or the escape index, no truncation. Difftest misc_locale op enc." },
  { id := "unicodeobj-misc-decode-locale", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_locale", "PyUnicode_DecodeLocaleAndSize", "PyUnicode_DecodeLocale"]
    statement := "PyUnicode_DecodeLocaleAndSize / PyUnicode_DecodeLocale for every locale (abstract mbstowcs/mbrtowc), buffer, length, handler and allocation outcome: a NUL inside the first len bytes or a non-NUL at str[len] is ValueError('embedded null byte') before the handler check; an unsupported handler is then ValueError('unsupported error handler'); a strict success is also the surrogateescape result; for a locale meeting the C standard's mbrtowc contract a decoding error is UnicodeDecodeError('locale', b, pos, pos+1, 'decoding error') with pos inside the input; PyUnicode_DecodeLocale never fails the NUL check and decodes the bytes before the first NUL."
    source := "implementation (:3961-4016, Python/fileutils.c decode_current_locale :483-597)"
    status := .proven, prop := ``LocaleCodec.DecodeLocaleSpec, thm := some ``LocaleCodec.decodeLocaleSpec_proven
    notes := "Checked on 3.15.2 under C, C.utf8 and ISO-8859-1 (locale_witnesses): b'a\\x80b' fails at 1 in C and gives 'a\\udc80b' with surrogateescape, C.utf8 escapes b'\\xed\\xa0\\x80' byte by byte. Wrong bodies rejected: DecodeLocale passing the buffer length (embedded null byte), the handler checked before the NUL, surrogateescape refusing what strict accepts, an error position at the end of the input. Difftest misc_locale ops dec, decz." }
]

end PyLean.UnicodeObj
