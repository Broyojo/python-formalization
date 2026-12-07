import PyLean.Registry
import PyLean.UnicodeObj.CodecWideDec

/-! Registry entries for the 3.15.2 UTF-16 and UTF-32 encoders and decoders
(CodecWideEnc.lean, CodecWideDec.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry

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
    statement := "PyUnicode_AsUTF16String and PyUnicode_AsUTF32String return a little-endian BOM followed by the encoding of the string, or raise UnicodeEncodeError naming the first surrogate."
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
    notes := "Smoke-tested on 3.15.2 for the strict handler: 200k random inputs, error start/end/reason and consumed agree." }
]

end PyLean.UnicodeObj
