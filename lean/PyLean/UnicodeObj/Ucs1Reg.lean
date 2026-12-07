import PyLean.Registry
import PyLean.UnicodeObj.CodecUcs1Thm

/-! Registry entries for the 3.15.2 Latin-1 and ASCII codecs (CodecUcs1.lean, CodecUcs1Buf.lean,
CodecUcs1Props.lean, CodecUcs1Thm.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def ucs1Entries : List Entry := [
  { id := "unicodeobj-codec-ucs1-fits", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_ucs1"]
    statement := "For every str and every error handler, standard or a registered function called any number of times that returns any replacement and any position (behind the error included), the Latin-1/ASCII encoder's writes all stay within the PyBytesWriter's size: the writer starts at one byte per character, and every replace run, backslashreplace/xmlcharrefreplace run (take back the run, grow by the replacement), rewind (grow by one byte per character gone back over), skip (take back one per character skipped) and replacement (grow by its length) keeps size - written >= characters left. So PyBytesWriter_FinishWithPointer never refuses and a non-empty string encodes to what the loop writes."
    source := "No-crash invariant (PyBytesWriter bounds, bytesobject.c:3877-3880, :3994-4035); unicodeobject.c:7245-7425; the UTF-16 encoder had a write past the writer of this shape (python/cpython#158925)"
    status := .proven, prop := ``Ucs1EncodeFits, thm := some ``ucs1EncodeFits_proven
    notes := "Difftest slice l1cm (l1_encode) runs long encodable prefixes followed by handlers that rewind to 0 or anywhere, return negative positions, str and bytes of any length (up to 40), non-Latin-1 str, and raise." },
  { id := "unicodeobj-codec-ucs1-resume", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_ucs1", "_PyUnicode_AsLatin1String", "_PyUnicode_AsASCIIString"]
    statement := "For every error handler (standard, missing, or a user function), from any position the Latin-1 (limit 256) and ASCII (limit 128) encoders copy each character below limit as its byte; at the first character at or above limit, at p, the whole run of such characters p..e goes to the handler in one call, after C's own refusals (the OverflowError of the backslashreplace/xmlcharrefreplace size check, and surrogateescape reaching a character outside U+DC80..U+DCFF, which raises UnicodeEncodeError from that character to e); the handler's exception is the result; a str replacement with a character at or above limit raises UnicodeEncodeError('latin-1'/'ascii', s, p, e, 'ordinal not in range(256)'/'(128)'); otherwise the replacement (bytes as they are) is written and the same encoder goes on from the returned position with the handler's view of the exception. A tail with nothing to replace is copied. str.encode('latin-1'/'ascii', errors) is this from the start."
    source := "ISO/IEC 8859-1 and ASCII; codecs docs: error handlers; unicodeobject.c:7189-7242, :7245-7425, :7428-7442, :7552-7564"
    status := .proven, prop := ``Ucs1EncodeResume, thm := some ``ucs1EncodeResume_proven },
  { id := "unicodeobj-codec-ucs1-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_ucs1", "_PyUnicode_AsLatin1String", "_PyUnicode_AsASCIIString"]
    statement := "A str whose every character is below 256 (Latin-1) or 128 (ASCII) encodes to the bytes of the same values with every error handler, both through the one-byte/ASCII fast path of _PyUnicode_AsLatin1String/_PyUnicode_AsASCIIString and through unicode_encode_ucs1's own loop; an object that is not a str gets TypeError('bad argument type for built-in operation')."
    source := "ISO/IEC 8859-1, ASCII; unicodeobject.c:7280-7284, :7428-7442, :7552-7564"
    status := .proven, prop := ``Ucs1EncodeExact, thm := some ``ucs1EncodeExact_proven },
  { id := "unicodeobj-codec-ucs1-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_ucs1", "_PyUnicode_AsLatin1String", "_PyUnicode_AsASCIIString"]
    statement := "Over the whole string, with the handlers by name, str.encode('latin-1'/'ascii', errors) writes each character below 256/128 as its byte and each other one as b'?' with replace, nothing with ignore, the byte c - 0xDC00 with surrogateescape when every such character is U+DC80..U+DCFF, \\xhh/\\uhhhh/\\Uhhhhhhhh with backslashreplace and &#NNN; with xmlcharrefreplace when 10 * len <= PY_SSIZE_T_MAX, and \\N{name} (or the escape when it has no name) with namereplace. strict and surrogatepass are pinned by unicodeobj-codec-ucs1-strict, the refusals by unicodeobj-codec-ucs1-resume."
    source := "codecs docs: error handlers; PEP 383; ISO/IEC 8859-1, ASCII"
    status := .proven, prop := ``Ucs1EncodeStd, thm := some ``ucs1EncodeStd_proven
    notes := "namereplace assumes the names are ASCII, as in the Unicode name database (unicodedata.name)." },
  { id := "unicodeobj-codec-ucs1-strict", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsLatin1String", "PyUnicode_AsASCIIString", "_PyUnicode_AsLatin1String",
      "_PyUnicode_AsASCIIString", "unicode_encode_ucs1"]
    statement := "PyUnicode_AsLatin1String and PyUnicode_AsASCIIString (strict), and surrogatepass through _PyUnicode_AsLatin1String/_PyUnicode_AsASCIIString (handled by the registered handler, which refuses these codecs), raise UnicodeEncodeError('latin-1'/'ascii', s, p, e, 'ordinal not in range(256)'/'(128)') with p the first character at or above 256/128 and e the end of its run; a str with no such character is its bytes; an object that is not a str gets TypeError('bad argument type for built-in operation')."
    source := "codecs docs: strict; C API docs: PyUnicode_AsLatin1String, PyUnicode_AsASCIIString; unicodeobject.c:7302-7305, :7428-7448, :7552-7570"
    status := .proven, prop := ``Ucs1EncodeStrict, thm := some ``ucs1EncodeStrict_proven },
  { id := "unicodeobj-codec-latin1-decode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeLatin1", "_PyUnicode_FromUCS1"]
    statement := "For every bytes and whatever errors names, PyUnicode_DecodeLatin1 returns the str whose code points are the bytes, with its canonical kind (ASCII exactly when every byte is below 128), the only refusal being PyUnicode_New's MemoryError when sizeof(PyASCIIObject) or sizeof(PyCompactUnicodeObject) plus len + 1 exceeds PY_SSIZE_T_MAX; and encoding that str with _PyUnicode_AsLatin1String gives the bytes back, with every handler."
    source := "ISO/IEC 8859-1 (the first 256 code points of Unicode); unicodeobject.c:2172-2192, :7136-7142, :1278-1329"
    status := .proven, prop := ``Latin1Decode, thm := some ``latin1Decode_proven
    notes := "Difftest slice l1cm (l1_decode) compares the text, str.isascii() (the kind) and the length, with every handler name, a missing one and a non-ASCII one." }
]

end PyLean.UnicodeObj
