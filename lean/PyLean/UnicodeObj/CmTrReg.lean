import PyLean.Registry
import PyLean.UnicodeObj.CharmapBuild
import PyLean.UnicodeObj.TranslateAll

/-! Registry entries for `PyUnicode_BuildEncodingMap` and its lookup (CharmapBuild.lean) and for
the whole of `PyUnicode_Translate` (TranslateAll.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CmBuild PyLean.UnicodeObj.TrAll

def cmtrEntries : List Entry := [
  { id := "unicodeobj-codec-charmap-build-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_BuildEncodingMap", "encoding_map_lookup", "EncodingMap_size_impl"]
    statement := "PyUnicode_BuildEncodingMap(obj), as codecs.charmap_build(table) and the C API reach it: an object that is not a str (PyUnicode_Check; a str subclass passes) and '' raise TypeError('bad argument type for built-in operation'); otherwise, for every str, with T the first 256 characters, the result is an EncodingMap exactly when T starts with NUL, has no other NUL and no character past U+FFFF, and fewer than 255 distinct values of c >> 11 and of c >> 7 among its other characters that are not U+FFFE. Then each character's lookup (charmap_encode through the map) is its last index in T, U+FFFE and characters not in T are undefined, and size() is 63 + 16 * (distinct c >> 11) + 128 * (distinct c >> 7) over the characters after the first that are not U+FFFE. Otherwise it is a dict whose keys are T's distinct characters in first-seen order, each mapped to its last index, U+FFFE included."
    source := "codecs.charmap_build / charmap_encode (decoding-table inverse); unicodeobject.c:8533-8538, :8555-8668, :8671-8699"
    status := .proven, prop := ``BuildEncodingMapExact, thm := some ``buildEncodingMapExact_proven
    notes := "Difftest slice cmtr (cmtr_build): tables empty, of 1..300 characters, with NUL, non-BMP, U+FFFE holes and duplicates, and 253/254/255 distinct c >> 7 rows around the dict fallback; 253/254/255 and 300/400/511 rows (past the threshold inside the first 256 characters and past the cut); per table the kind, size() or dict items, and charmap_encode of each probe; str subclasses; int, bytes, None and list through ctypes PyUnicode_BuildEncodingMap. The dict form's U+FFFE entry is the refuted unicodeobj-codec-charmap-build-fffe." },
  { id := "unicodeobj-text-translate-callback-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["make_translate_exception", "unicode_translate_call_errorhandler"]
    statement := "For every handler name: with nothing registered under it, unicode_translate_call_errorhandler raises LookupError(\"unknown error handler name '%.400s'\") before any exception object is made, where %.400s prints the longest prefix of the name before its first NUL whose UTF-8 encoding fits in 400 bytes (a character straddling byte 400 is dropped whole). Otherwise, for every handler found and every history of calls, the translate error callback passes the handler a UnicodeTranslateError over (string, start, end, 'character maps to <undefined>') (the same object, updated, after the first call); an exception the handler raises comes through; a result that is not a (str, int) tuple raises TypeError('translating error handler must return (str, int) tuple'); a position outside the Py_ssize_t range raises OverflowError('Python int too large to convert to C ssize_t'); a negative position counts from the end, and one still below 0 or past len raises IndexError('position N from error handler out of bounds'); otherwise the replacement and the position."
    source := "codecs docs (error handlers, UnicodeTranslateError); unicodeobject.c:9098-9118, :9125-9174, :2623-2661; Python/codecs.c:646-662"
    status := .proven, prop := ``TranslateCallbackExact, thm := some ``translateCallbackExact_proven
    notes := "Difftest slice cmtr (cmtr_tr, errors='script'): handlers that raise, return non-tuples, and positions in CB_POS (±2**63, ±99, ...) or relative to the run; unregistered names of 1/398..402/1000 UTF-8 bytes, with a 2-, 3- or 4-byte character straddling, ending at or starting after byte 400, all-non-ASCII names, and names with a NUL. Scope: the name is valid UTF-8 (a C caller's invalid bytes fail in PyDict_GetItemStringRef, not modelled)." },
  { id := "unicodeobj-text-translate-fast-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fast_translate", "unicode_fast_translate_lookup"]
    statement := "For every ASCII str, every table with no state and both values of ignore, the ASCII fast path of str.translate keeps the longest prefix of characters whose lookup is one ASCII character (an int below 128 or a one-character str), or None under ignore, writes their images and returns 1 at the end; the first character it cannot keep stops it: its lookup's exception (ValueError for an int outside range(0x110000), TypeError('character mapping must return integer, None or str') for another type, or the table's own) is the result, otherwise it returns 0 at that position. Caching in ascii_table changes nothing."
    source := "unicodeobject.c:9285-9331, :9337-9385; agreement with the general loop (TranslateFastSlowAll)"
    status := .proven, prop := ``FastTranslateExact, thm := some ``fastTranslateExact_proven
    notes := "ignore=0 is PyUnicode_Translate with any errors but 'ignore': a None stops the fast path (:9370-9373). Difftest slice cmtr (cmtr_tr): ASCII strings with every item kind through str.translate and PyUnicode_Translate." },
  { id := "unicodeobj-text-translate-charmap-whole", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_TranslateCharmap", "charmaptranslate_output", "charmaptranslate_lookup"]
    statement := "_PyUnicode_TranslateCharmap, for every table with no state and every handler: a NULL mapping raises TypeError('bad argument type for built-in operation'), the empty string is returned, the ASCII fast path gives what the general loop alone gives whatever it does (finish, raise, or hand over at any character), the loop returns what it wrote at the end, and each round writes a character's image, propagates its lookup's exception, or collects the run of characters mapping to None (the first lookup after it that raises is the result) and then continues after it under ignore, raises UnicodeTranslateError over the run under strict or NULL, LookupError('unknown error handler name ...') for an unknown name (the name as %.400s prints it: the longest prefix before a NUL fitting in 400 UTF-8 bytes), or calls the handler once over the run and resumes where it says with its replacement written."
    source := "codecs docs (error handlers); unicodeobject.c:9182-9233, :9239-9282, :9388-9502"
    status := .proven, prop := ``TranslateCharmapWhole, thm := some ``translateCharmapWhole_proven
    notes := "Scope: a mapping is a function of the key; a stateful __getitem__ is the refuted unicodeobj-text-translate-stateful-table. Difftest slice cmtr (cmtr_tr): dict, list and __getitem__ tables raising LookupError/KeyError/IndexError for a missing key or ValueError, items int 0..0x10FFFF, 0x110000, -1, ±2**63, 2**64, bool, bytes, float, str of length 0/1/2/3, None; handlers strict, NULL, ignore, replace, backslashreplace, xmlcharrefreplace, surrogateescape, unknown names (short, 399..402 and 1000 bytes, non-ASCII straddling byte 400, with a NUL), scripted." },
  { id := "unicodeobj-text-translate-api-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Translate", "_PyUnicode_TranslateCharmap"]
    statement := "PyUnicode_Translate(obj, mapping, errors): an object that is not a str raises TypeError('must be str, not T') before the mapping is looked at; a NULL mapping raises TypeError('bad argument type for built-in operation'), also for ''; otherwise, for every table with no state and every handler, the result is that of the general translate loop, and with errors='ignore' (what str.translate passes) it is the per-character reading: the first lookup that raises decides, otherwise each character's image, None deleting it."
    source := "C API docs (PyUnicode_Translate), str.translate docs; unicodeobject.c:9505-9512, :13297-13301"
    status := .proven, prop := ``PyUnicodeTranslateExact, thm := some ``pyUnicodeTranslateExact_proven
    notes := "Difftest slice cmtr (cmtr_tr, mode api): a non-str first argument and a NULL mapping through ctypes." }
]

end PyLean.UnicodeObj
