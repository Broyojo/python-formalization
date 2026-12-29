import PyLean.Registry
import PyLean.UnicodeObj.CodecWideDec
import PyLean.UnicodeObj.CodecWideHandler
import PyLean.UnicodeObj.CodecAsciiWord

/-! Registry entries for the 3.15.2 UTF-16 and UTF-32 encoders and decoders
(CodecWideEnc.lean, CodecWideDec.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry
open PyLean.UnicodeObj.AsciiWord (FindFirstNonasciiSpec findFirstNonascii_proven AsciiDecodeWordSpec asciiDecodeW_proven)

def wideEntries : List Entry := [
  { id := "unicodeobj-codec-utf16-encode-fits", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "_PyUnicode_EncodeUTF16 never writes past the PyBytesWriter's size, whatever the error handler returns."
    source := "invariant: no out-of-bounds write; PyBytesWriter_FinishWithPointer's check, Objects/bytesobject.c:3877-3880"
    status := .refuted, prop := ``Utf16EncodeFitsAll, thm := some ``utf16EncodeFitsAll_refuted
    bug := some "unicodeobj-codec-utf16-encode-rewind-overflow"
    notes := "A handler that returns a position before the error, over characters above U+FFFF, makes `moreunits += pos - newpos` (unicodeobject.c:6456) count one unit for a character that takes two. Counterexample: '\\U0001F600\\U0001F600\\ud800' with a handler that returns ('', 0) once. Duplicate of python/cpython#158925." },
  { id := "unicodeobj-codec-utf16-encode-fits-forward", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "With a handler that never returns a position before the error, _PyUnicode_EncodeUTF16 stays within the writer's size for every string and byte order."
    source := "invariant: no out-of-bounds write"
    status := .proven, prop := ``Utf16EncodeFitsForward, thm := some ``utf16EncodeFitsForward_proven
    notes := "The narrowed form of the refuted unicodeobj-codec-utf16-encode-fits: the hypothesis is the condition the counterexample breaks." },
  { id := "unicodeobj-codec-utf32-encode-fits", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF32"]
    statement := "_PyUnicode_EncodeUTF32 never writes past the PyBytesWriter's size, whatever position and replacement the error handler returns."
    source := "invariant: no out-of-bounds write"
    status := .proven, prop := ``Utf32EncodeFits, thm := some ``utf32EncodeFits_proven },
  { id := "unicodeobj-codec-utf32-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF32"]
    statement := "_PyUnicode_EncodeUTF32 returns the BOM (byteorder 0) and the UTF-32 of each character, in the byte order asked for, for every string without surrogates and any handler; with the strict handler it raises UnicodeEncodeError for exactly the first surrogate (start, end, reason, encoding name); MemoryError only above PY_SSIZE_T_MAX/4 characters."
    source := "The Unicode Standard §3.9 D90, D99, D100; codecs docs for utf-32"
    status := .proven, prop := ``Utf32EncodeExact, thm := some ``utf32EncodeExact_proven },
  { id := "unicodeobj-codec-utf16-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "_PyUnicode_EncodeUTF16 returns the BOM (byteorder 0) and the UTF-16 of each character, surrogate pairs above U+FFFF, in the byte order asked for, for every string without surrogates and any handler; with the strict handler it raises UnicodeEncodeError for exactly the first surrogate; MemoryError only when the length plus pairs passes PY_SSIZE_T_MAX/2."
    source := "The Unicode Standard §3.9 D91, D96, D97; codecs docs for utf-16"
    status := .proven, prop := ``Utf16EncodeExact, thm := some ``utf16EncodeExact_proven },
  { id := "unicodeobj-codec-as-utf-wide-string", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUTF16String", "PyUnicode_AsUTF32String"]
    statement := "PyUnicode_AsUTF16String and PyUnicode_AsUTF32String raise TypeError('bad argument type for built-in operation') for an object that is not a str (PyErr_BadArgument in the encoder they call, :6335-6338 and :6009-6012); for a str they return a little-endian BOM followed by the encoding of the string, or raise UnicodeEncodeError naming the first surrogate."
    source := "C API docs: PyUnicode_AsUTF16String / PyUnicode_AsUTF32String"
    status := .proven, prop := ``AsUtfWideString, thm := some ``asUtfWideString_proven
    notes := "The model is a little-endian build, as everywhere in this module." },
  { id := "unicodeobj-codec-utf32-bom", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF32Stateful"]
    statement := "With byteorder 0 the UTF-32 decoder skips FF FE 00 00 and reads little-endian, skips 00 00 FE FF and reads big-endian, and otherwise skips nothing and keeps the byte order; the byte order it settles on is what *byteorder returns."
    source := "codecs docs: utf_32 BOM handling"
    status := .proven, prop := ``Bom32Spec, thm := some ``bom32Spec_proven },
  { id := "unicodeobj-codec-utf16-bom", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF16Stateful"]
    statement := "With byteorder 0 the UTF-16 decoder skips FF FE and reads little-endian, skips FE FF and reads big-endian, and otherwise skips nothing and keeps the byte order."
    source := "codecs docs: utf_16 BOM handling"
    status := .proven, prop := ``Bom16Spec, thm := some ``bom16Spec_proven },
  { id := "unicodeobj-codec-utf32-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF32Stateful"]
    statement := "For every input, byte order, final flag and handler, the UTF-32 decoder decodes exactly the longest prefix after the BOM that is UTF-32 of scalar values; then it stops and reports the bytes consumed if nothing (or, not final, only an incomplete unit) is left, or calls the handler once with start at the end of that prefix and the end and reason the rest determines (surrogate, not in range(0x110000), truncated data), and resumes where the handler says."
    source := "The Unicode Standard §3.9 D90, D99, D100; codecs docs: stateful decoding"
    status := .proven, prop := ``Utf32DecodeExact, thm := some ``utf32DecodeExact_proven
    notes := "Smoke-tested on 3.15.2 for the strict handler: 200k random inputs, error start/end/reason and consumed agree." },
  { id := "unicodeobj-codec-utf16-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF16Stateful"]
    statement := "For every input, byte order, final flag and handler, the UTF-16 decoder decodes exactly the longest prefix after the BOM that is UTF-16 of scalar values, pairs included; then it stops and reports the bytes consumed, or calls the handler once at the end of that prefix with 'illegal encoding' for a lone low surrogate, 'illegal UTF-16 surrogate' for a high surrogate not followed by a low one, and (final only) 'unexpected end of data' or 'truncated data', and resumes where the handler says."
    source := "The Unicode Standard §3.9 D91, D96, D97; codecs docs: stateful decoding"
    status := .proven, prop := ``Utf16DecodeExact, thm := some ``utf16DecodeExact_proven
    notes := "Smoke-tested on 3.15.2 for the strict handler: 200k random inputs, error start/end/reason and consumed agree." },
  { id := "unicodeobj-codec-utf16-encode-one-call", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "For every string, byte order and error handler (standard or a user function), at the first surrogate: the handler's exception propagates; an odd-length bytes replacement or a non-ASCII str replacement raises UnicodeEncodeError for that surrogate; otherwise the result is the BOM, the UTF-16 of the characters before it, the replacement (bytes as given, a str in UTF-16) and the UTF-16 of the string from the returned position, when that rest has no surrogate."
    source := "codecs docs: error handlers; unicodeobject.c:6427-6476"
    status := .proven, prop := ``Utf16EncodeOneCall, thm := some ``utf16EncodeOneCall_proven
    notes := "Smoke-tested on 3.15.2: 100k random strings with a handler returning random bytes/str replacements and positions." },
  { id := "unicodeobj-codec-utf16-encode-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "With a standard handler that replaces each surrogate on its own, the UTF-16 encoder writes the BOM, each character in UTF-16 and each surrogate's replacement, over the whole string; so ignore drops surrogates, replace writes '?' in UTF-16, surrogatepass writes the surrogate as one code unit in the byte order asked for, and surrogateescape raises UnicodeEncodeError for the first surrogate."
    source := "codecs docs: error handlers"
    status := .proven, prop := ``Utf16EncodeHandlers, thm := some ``utf16EncodeHandlers_proven },
  { id := "unicodeobj-codec-utf16-encode-std", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF16"]
    statement := "The general form behind utf16-encode-std-handlers: for any standard handler that returns, for each surrogate, a replacement passing the checks and resumes after it, the output is the BOM and the characters with each surrogate replaced."
    source := "codecs docs: error handlers"
    status := .proven, prop := ``Utf16EncodeStd, thm := some ``utf16EncodeStd_proven },
  { id := "unicodeobj-codec-utf32-encode-one-call", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF32"]
    statement := "For every string, byte order and error handler, at the first surrogate: the handler's exception propagates; bytes not a multiple of four or a non-ASCII str raise UnicodeEncodeError for that surrogate; otherwise the result is the BOM, the UTF-32 of the characters before it, the replacement and the UTF-32 of the string from the returned position, when that rest has no surrogate."
    source := "codecs docs: error handlers; unicodeobject.c:6089-6137"
    status := .proven, prop := ``Utf32EncodeOneCall, thm := some ``utf32EncodeOneCall_proven
    notes := "Smoke-tested on 3.15.2 with the UTF-16 entry." },
  { id := "unicodeobj-codec-utf32-encode-std-handlers", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF32"]
    statement := "With the UTF-32 encoder, ignore drops surrogates, replace writes '?' in UTF-32, surrogatepass writes every character, surrogates included, as one UTF-32 unit: for the byte orders -1, 0 and 1 in the byte order of the rest; for any other number the surrogates are little-endian, although the rest is big-endian when the number is positive (it is little-endian for a negative one); and surrogateescape raises UnicodeEncodeError for the first surrogate."
    source := "codecs docs: error handlers"
    status := .proven, prop := ``Utf32EncodeHandlers, thm := some ``utf32EncodeHandlers_proven
    notes := "The encoder gives the handler the name utf-32-be for byte order 1 only, and utf-32 for a number that is neither -1, 0 nor 1; surrogatepass then writes little-endian. An earlier version of this statement said big-endian there, which 3.15.2 refutes: _codecs.utf_32_encode('a\\ud800', 'surrogatepass', 2). Found and now tested by difftest/unicodeobj_wrap_diff.py." },
  { id := "unicodeobj-codec-utf32-encode-std", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EncodeUTF32"]
    statement := "The general form behind utf32-encode-std-handlers, for any standard handler that replaces each surrogate on its own. The TypeError of this function for an object that is no str is stated for its caller, in unicodeobj-codec-as-utf-wide-string."
    source := "codecs docs: error handlers"
    status := .proven, prop := ``Utf32EncodeStd, thm := some ``utf32EncodeStd_proven },
  { id := "unicodeobj-find-first-nonascii", pyFile := "Objects/unicodeobject.c"
    pyFns := ["find_first_nonascii", "load_unaligned"]
    statement := "find_first_nonascii, at the word level of a 64-bit little-endian build (first unaligned 8-byte read, realignment to the next multiple of 8, the aligned word loop, the load_unaligned tail, ASCII_CHAR_MASK and (ctz(u) - 7) / 8), returns the index of the first byte >= 0x80, or the length when there is none, for every byte string and every start address."
    source := "the function's comment, unicodeobject.c:5030-5038"
    status := .proven, prop := ``FindFirstNonasciiSpec, thm := some ``findFirstNonascii_proven
    notes := "Scope: the `#else` branches (big-endian, no ctz) are not compiled on 64-bit little-endian builds and are not modelled." },
  { id := "unicodeobj-ascii-decode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["ascii_decode"]
    statement := "ascii_decode returns the length of the ASCII prefix and writes exactly those bytes to dest, through its aligned word-and-byte loops when start and dest are both 8-aligned and through find_first_nonascii otherwise, for every byte string and every pair of addresses."
    source := "invariant: the fast paths agree with the byte-level definition"
    status := .proven, prop := ``AsciiDecodeWordSpec, thm := some ``asciiDecodeW_proven }
]

end PyLean.UnicodeObj
