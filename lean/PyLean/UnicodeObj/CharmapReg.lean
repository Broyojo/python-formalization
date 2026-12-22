import PyLean.Registry
import PyLean.UnicodeObj.CodecCharmapEncThm

/-! Registry entries for the 3.15.2 charmap codec (CodecCharmapDec.lean, CodecCharmapDecThm.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def charmapEntries : List Entry := [
  { id := "unicodeobj-codec-charmap-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeCharmap", "charmap_decode_string", "charmap_decode_mapping"]
    statement := "For every bytes, every str table or other mapping, and every error handler (standard, missing, or a user function that may raise, return any position or replace the object), codecs.charmap_decode decodes the longest prefix of bytes that decode to characters byte by byte: a str table gives its character at the byte's index; past its end, or U+FFFE, is undefined; a mapping's int is that code point (U+FFFE undefined, outside range(0x110000) TypeError('character mapping must be in range(0x110000)')), its str is inserted (a lone U+FFFE undefined), None, a missing key or a LookupError is undefined, another object raises TypeError('character mapping must return integer, None or str'), another exception propagates. At the next byte its exception is the result, or, undefined, the handler is called once with 'character maps to <undefined>' over that one byte, and the same loop resumes where the handler says. This holds through both fast paths of charmap_decode_string (one-byte tables of 256+ characters copied without a check; two-byte tables read by the writer's kind)."
    source := "codecs docs (charmap_decode, error handlers); unicodeobject.c:8259-8372, :8375-8476, :8479-8510"
    status := .proven, prop := ``CharmapDecodeExact, thm := some ``charmapDecodeExact_proven
    notes := "Scope: a mapping is a function of the byte (a __getitem__ whose answer depends on earlier calls is not modelled). Difftest slice l1cm (cm_decode): str tables of every kind and length around 256 with U+FFFE, str subclasses (mapping path), mappings returning every type and raising LookupError and other errors, standard, missing and scripted handlers." },
  { id := "unicodeobj-codec-charmap-decode-step", pyFile := "Objects/unicodeobject.c"
    pyFns := ["charmap_decode_string", "charmap_decode_mapping"]
    statement := "At any position, with any handler and any history of handler calls, the charmap decoder's loop writes a byte's characters and moves one byte on, propagates the exception its lookup raises, or calls the handler once over that byte with 'character maps to <undefined>' and resumes on the object and at the position it returns."
    source := "codecs docs (charmap_decode, error handlers); unicodeobject.c:8336-8361, :8389-8467"
    status := .proven, prop := ``CharmapDecodeStep, thm := some ``charmapDecodeStep_proven },
  { id := "unicodeobj-codec-charmap-decode-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeCharmap", "charmap_decode_string", "charmap_decode_mapping"]
    statement := "With errors='strict', codecs.charmap_decode(b, 'strict', mapping) is the decoded bytes when every byte decodes to characters; otherwise, at the first byte p that does not, it is that byte's exception, or UnicodeDecodeError('charmap', b, p, p + 1, 'character maps to <undefined>')."
    source := "codecs docs: strict, charmap_decode; unicodeobject.c:8340-8361, :8448-8462"
    status := .proven, prop := ``CharmapDecodeStrict, thm := some ``charmapDecodeStrict_proven },
  { id := "unicodeobj-codec-charmap-decode-std", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeCharmap", "charmap_decode_string", "charmap_decode_mapping"]
    statement := "When no byte's lookup raises, codecs.charmap_decode with ignore, replace and backslashreplace writes each byte's characters and, for each undefined byte, nothing, U+FFFD, or \\xNN; with surrogateescape, when every undefined byte is at least 128, U+DC00 + the byte."
    source := "codecs docs: error handlers; PEP 383"
    status := .proven, prop := ``CharmapDecodeStd, thm := some ``charmapDecodeStd_proven },
  { id := "unicodeobj-codec-charmap-encode-fits", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeCharmap", "charmapencode_output", "charmap_encoding_error"]
    statement := "For every non-empty str, every mapping (an EncodingMap from codecs.charmap_build or any other mapping) and every error handler, standard, missing, or a user function called any number of times that returns bytes or str of any length and any position (behind the error included): every write of the 3.15 charmap encoder stays inside its PyBytesWriter (each write is preceded by its resize check to max(required, 2 * size), and the EncodingMap loop's cached outsize equals the writer's size whenever it is read, after resizes and after handler calls), respos never passes the writer's size, so PyBytesWriter_FinishWithSize never refuses, and the result is what the loop writes without a writer."
    source := "No-crash invariant (PyBytesWriter bounds, bytesobject.c:3865-3880, :3959-3978); unicodeobject.c:8754-8761, :8773-8831, :8836-8974, :8977-9083; the UTF-16 encoder had a write past the writer of this shape (python/cpython#158925)"
    status := .proven, prop := ``CharmapEncodeFits, thm := some ``charmapEncodeFits_proven
    notes := "Difftest slice l1cm (cm_encode): EncodingMaps (trie and dict forms), mappings returning ints in and out of range(256), bytes up to 20 long, None, wrong types, raising LookupError and other errors; runs of encodable characters followed by scripted handlers that rewind and return long replacements." },
  { id := "unicodeobj-codec-charmap-encode-error", pyFile := "Objects/unicodeobject.c"
    pyFns := ["charmap_encoding_error", "charmapencode_lookup", "charmapencode_output"]
    statement := "charmap_encoding_error, for every handler: the run of undefined characters after the failing one is collected (a lookup that raises on the way is the result); then strict raises UnicodeEncodeError('charmap', s, p, e, 'character maps to <undefined>'), replace writes one '?' per character through the mapping, ignore nothing, xmlcharrefreplace '&#N;' through the mapping, and any other handler is called once over p..e: bytes are copied, a str's characters go through the mapping, and encoding resumes where it says. Through the mapping, a character's lookup gives an int in range(256) (that byte) or bytes; None, a missing key or LookupError is undefined and raises the original UnicodeEncodeError; an int out of range raises TypeError('character mapping must be in range(256)'), another type TypeError('character mapping must return integer, bytes or None, not T') with T its tp_name cut to whole characters within 400 UTF-8 bytes, another exception propagates."
    source := "codecs docs (charmap_encode, error handlers); unicodeobject.c:8707-8751, :8836-8974"
    status := .proven, prop := ``CharmapEncodeError, thm := some ``charmapEncodeError_proven
    notes := "%.400s (Objects/unicodeobject.c:8745-8747): the longest prefix of whole characters whose UTF-8 fits in 400 bytes (tpCutS; unicode_fromformat_write_utf8 drops a sequence cut at byte 400). Wrong cuts rejected in CharmapCutWrong (error_rejects, charmapEncodeError_firstReading_false, charmapEncodeErrorBy_cut): the type name uncut (what this entry said before 2026-12-22, review b746cf18), the first 400 code points, and 400 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 399 + 'é' + 'B' * 10, whose message shows 399 characters on 3.15.2. Difftest slice codec (codec_charmap_encode): mapping answers of classes REG_OBJ_NAMES (450 ASCII characters, a 2- or 4-byte character straddling byte 400, a 3-byte one ending there). Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." },
  { id := "unicodeobj-codec-charmap-encode-step", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeCharmap", "charmapencode_output", "charmapencode_lookup", "PyUnicode_AsCharmapString"]
    statement := "The charmap encoder's loop, at any position and with any handler: a character whose lookup gives bytes or an int in range(256) writes them and moves on; a lookup that raises (including the two TypeErrors, the second naming the type by its tp_name cut to whole characters within 400 UTF-8 bytes) is the result; an undefined character goes to charmap_encoding_error and the loop resumes at the position it returns. An empty str encodes to b''. PyUnicode_AsCharmapString refuses an object that is not a str and a NULL mapping with TypeError('bad argument type for built-in operation') and is otherwise the strict encoder."
    source := "codecs docs: charmap_encode; C API docs: PyUnicode_AsCharmapString; unicodeobject.c:8707-8751, :8977-9094"
    status := .proven, prop := ``CharmapEncodeStep, thm := some ``charmapEncodeStep_proven
    notes := "%.400s (Objects/unicodeobject.c:8745-8747): the longest prefix of whole characters whose UTF-8 fits in 400 bytes (tpCutS; unicode_fromformat_write_utf8 drops a sequence cut at byte 400). Wrong cuts rejected in CharmapCutWrong (step_rejects, charmapEncodeStep_firstReading_false, charmapEncodeStepBy_cut): the type name uncut (what this entry said before 2026-12-22, review b746cf18), the first 400 code points, and 400 bytes with the cut sequence replaced by U+FFFD; witness a class named 'A' * 399 + 'é' + 'B' * 10, whose message shows 399 characters on 3.15.2. Difftest slice codec (codec_charmap_encode): mapping answers of classes REG_OBJ_NAMES (450 ASCII characters, a 2- or 4-byte character straddling byte 400, a 3-byte one ending there). Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." }
]

end PyLean.UnicodeObj
