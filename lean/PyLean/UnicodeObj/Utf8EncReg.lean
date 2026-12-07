import PyLean.Registry
import PyLean.UnicodeObj.CodecUtf8FillThm

/-! Registry entries for the 3.15.2 UTF-8 encoder (CodecUtf8Enc.lean, CodecUtf8EncBuf.lean,
CodecUtf8EncProps.lean, CodecUtf8EncStd.lean, CodecUtf8EncThm.lean, CodecUtf8ExThm.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def utf8EncEntries : List Entry := [
  { id := "unicodeobj-codec-utf8-encode-fits", pyFile := "Objects/stringlib/codecs.h"
    pyFns := ["stringlib_utf8_encoder"]
    statement := "For every str and every error handler, standard or a registered function called any number of times that returns any replacement and any position (behind the error included), the UTF-8 encoder's writes all stay within the PyBytesWriter's size: the writer starts at max_char_size * len (2, 3 or 4 by kind), every surrogate run, rewind (grow by max_char_size per character) and replacement (grow by its length) keeps size - written >= max_char_size * characters left. So PyBytesWriter_FinishWithPointer never refuses, and with no UTF-8 cache unicode_encode_utf8 is MemoryError above PY_SSIZE_T_MAX / max_char_size and otherwise what the loop writes."
    source := "No-crash invariant (PyBytesWriter bounds, bytesobject.c:3877-3880, :3994-4035); codecs.h:258-482"
    status := .proven, prop := ``Utf8EncodeFits, thm := some ``utf8EncodeFits_proven
    notes := "Difftest slice utf87 (u8e_encode) runs handlers that rewind to 0 or anywhere, return negative positions, non-ASCII str, bytes and str of any length, and raise; 100% on seeds 11, 12, 13 at 50k each." },
  { id := "unicodeobj-codec-utf8-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_utf8", "unicode_fill_utf8", "stringlib_utf8_encoder"]
    statement := "For every str with no surrogate, every error handler and whether or not its UTF-8 cache was filled first (PyUnicode_AsUTF8AndSize), str.encode('utf-8') is the Unicode Standard's Table 3-6 applied to each character; only a non-ASCII string above PY_SSIZE_T_MAX / max_char_size characters gets MemoryError instead."
    source := "The Unicode Standard §3.9 D92, Table 3-6; unicodeobject.c:5739-5833"
    status := .proven, prop := ``Utf8EncodeExact, thm := some ``utf8EncodeExact_proven },
  { id := "unicodeobj-codec-utf8-encode-resume", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_utf8", "unicode_fill_utf8", "stringlib_utf8_encoder"]
    statement := "For every str with a surrogate and every error handler: the output up to the first surrogate is Table 3-6 of each character; the whole run of surrogates p..e then goes to the handler in one call, after C's own refusals (the OverflowError of the backslashreplace/xmlcharrefreplace size check, and surrogateescape reaching a surrogate outside U+DC80..U+DCFF, which raises UnicodeEncodeError from that surrogate to e); the handler's exception is the result; a non-ASCII str replacement raises UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed'); otherwise the replacement's bytes are written and the same encoder goes on from the returned position with the handler's view of the exception. The UTF-8 cache is never used for such a string."
    source := "codecs docs: error handlers; unicodeobject.c:5739-5833, :7189-7242; codecs.h:314-440"
    status := .proven, prop := ``Utf8EncodeResume, thm := some ``utf8EncodeResume_proven },
  { id := "unicodeobj-codec-utf8-encode-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_utf8", "stringlib_utf8_encoder"]
    statement := "Over the whole string: surrogatepass gives Table 3-6 applied to every code point, surrogates included; replace gives b'?' per surrogate and ignore nothing, Table 3-6 elsewhere; surrogateescape, when every surrogate is U+DC80..U+DCFF, gives the byte c - 0xDC00 for each; backslashreplace and xmlcharrefreplace give \\udXXX and &#NNNNN; for each surrogate when 10 * len <= PY_SSIZE_T_MAX (their OverflowError, and surrogateescape's refusal, are pinned by unicodeobj-codec-utf8-encode-resume)."
    source := "codecs docs: error handlers; The Unicode Standard Table 3-6; PEP 383"
    status := .proven, prop := ``Utf8EncodeStd, thm := some ``utf8EncodeStd_proven
    notes := "Smoke-tested on 3.15.2: 40k random strings over the kind and surrogate boundaries, each handler against this closed form, strict's (start, end, reason), and the decode round trip." },
  { id := "unicodeobj-codec-utf8-encode-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUTF8String", "_PyUnicode_AsUTF8String", "unicode_encode_utf8", "stringlib_utf8_encoder"]
    statement := "PyUnicode_AsUTF8String (strict) raises UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed') with p the first surrogate and e the end of its run, returns Table 3-6 of each character for a string with no surrogate, and raises TypeError('bad argument type for built-in operation') for an object that is not a str."
    source := "codecs docs: strict; unicodeobject.c:5739-5748, :5836-5846"
    status := .proven, prop := ``Utf8EncodeStrict, thm := some ``utf8EncodeStrict_proven },
  { id := "unicodeobj-codec-utf8-encode-roundtrip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_utf8", "stringlib_utf8_encoder"]
    statement := "For every str of scalar values, any encoding handler and any cache state, the bytes str.encode('utf-8') returns decode with codecs.utf_8_decode, any handler and either final, back to the str with every byte consumed."
    source := "Round trip; The Unicode Standard §3.9 D92"
    status := .proven, prop := ``Utf8EncodeRoundTrip, thm := some ``utf8EncodeRoundTrip_proven },
  { id := "unicodeobj-codec-utf8-fill", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_fill_utf8"]
    statement := "unicode_fill_utf8 (what PyUnicode_AsUTF8AndSize caches for a non-ASCII str) returns Table 3-6 of each character for every str with no surrogate, MemoryError above PY_SSIZE_T_MAX / max_char_size characters, and for a str with a surrogate fails with UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed'), p the first surrogate and e the end of its run."
    source := "The Unicode Standard §3.9 Table 3-6; C API docs: PyUnicode_AsUTF8AndSize; unicodeobject.c:5785-5833"
    status := .proven, prop := ``Utf8FillUtf8, thm := some ``utf8FillUtf8_proven
    notes := "Restated after review: the earlier entries saw the fill only through the cache, where a failing fill falls back to the same encoder." },
  { id := "unicodeobj-codec-utf8-as-string-errors", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_AsUTF8String"]
    statement := "_PyUnicode_AsUTF8String(s, errors) for every error handler, standard or a user function: at the first surrogate it gives that handler's call and resume (unicodeobj-codec-utf8-encode-resume), for a str with no surrogate Table 3-6 of each character (MemoryError only above the size check for a non-ASCII str), and TypeError('bad argument type for built-in operation') for an object that is not a str."
    source := "codecs docs: error handlers; unicodeobject.c:5836-5839, :5739-5782"
    status := .proven, prop := ``Utf8AsStringErr, thm := some ``utf8AsStringErr_proven
    notes := "Restated after review: the strict entry fixed errors, so a wrapper that ignored errors passed." },
  { id := "unicodeobj-codec-utf8-encode-ex", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_Py_EncodeUTF8Ex"]
    statement := "_Py_EncodeUTF8Ex on a wchar_t string of str code points, up to its first NUL: with strict, surrogateescape or surrogatepass it returns -1 above PY_SSIZE_T_MAX/4 - 1 characters, and otherwise Table 3-6 of each code point and a NUL, except that without surrogatepass a surrogate gives -2 with its index as error_pos, unless surrogateescape and U+DC80..U+DCFF, which writes the byte it stands for; any other handler gives -3. So it writes the bytes unicode_encode_utf8 writes with the same handler, and fails at the start of the same UnicodeEncodeError."
    source := "Twin of unicode_encode_utf8 (unicodeobject.c:5607-5728 vs :5739-5782); The Unicode Standard Table 3-6"
    status := .proven, prop := ``Utf8ExEncode, thm := some ``utf8ExEncode_proven
    notes := "The sizeof(wchar_t) == 2 pairing (unicodeobject.c:5652-5659) is Windows only and not modelled. Difftest slice utf87 (u8e_ex) calls _Py_EncodeLocaleEx under -X utf8, which reaches this function." }
]

end PyLean.UnicodeObj
