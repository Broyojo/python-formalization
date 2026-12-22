import PyLean.Registry
import PyLean.UnicodeObj.Utf8Ex
import PyLean.UnicodeObj.Utf8ExPass
import PyLean.UnicodeObj.Utf8Count
import PyLean.UnicodeObj.WideWrap
import PyLean.UnicodeObj.CharmapNone

/-! Registry entries for `_Py_DecodeUTF8Ex`, `_Py_DecodeUTF8_surrogateescape`,
`utf8_count_codepoints`, `ctz` (Utf8Ex.lean, Utf8Count.lean) and the `PyUnicode_DecodeUTF16`/`32`
wrappers (WideWrap.lean). -/

namespace PyLean.UnicodeObj

open PyLean.Registry
open PyLean.UnicodeObj.Utf8Ex
open PyLean.UnicodeObj.Utf8Count

def utf8ExEntries : List Entry := [
  { id := "unicodeobj-utf8ex-decode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_Py_DecodeUTF8Ex", "_Py_DecodeUTF8_surrogateescape"]
    statement := "For every byte string: _Py_DecodeUTF8Ex returns -3 for an error handler other than strict, surrogateescape and surrogatepass, and -1 above PY_SSIZE_T_MAX/sizeof(wchar_t) - 1 bytes; with strict it returns the decoded longest prefix that is UTF-8 (Table 3-6) of scalar values when that is all, and otherwise -2 with *wlen the byte offset where the rest starts and *reason what Table 3-7 says there (invalid start byte, invalid continuation byte, unexpected end of data); with surrogateescape, and through _Py_DecodeUTF8_surrogateescape, it returns exactly what bytes.decode('utf-8', 'surrogateescape') returns (the wrapper NULL with *wlen = (size_t)-1 above the size limit)."
    source := "The Unicode Standard §3.9 Table 3-6, Table 3-7, D93b; PEP 383 (surrogateescape); the function's comment at unicodeobject.c:5456-5467; callers: _Py_DecodeLocaleEx (Python/fileutils.c:623-662), Modules/getpath.c:390; twin: unicode_decode_utf8_impl"
    status := .proven, prop := ``PyDecodeUtf8ExSpec, thm := some ``pyDecodeUtf8ExSpec_proven
    notes := "Scope: SIZEOF_WCHAR_T == 4 (the 2-byte wchar_t surrogate-pair branch is not compiled there); PyMem_RawMalloc failure is not modelled. Wrong functions rejected on 3.15.2 and by the theorem: reporting 'invalid continuation byte' for a truncated sequence (b'abc\\xe0\\xa0' gives pos=3, 'unexpected end of data'); *wlen at the failing continuation byte instead of the start (b'\\xe0\\x80\\x80' gives pos=0); escaping the whole maximal subpart as one character or dropping it under surrogateescape (b'\\xe0\\xa0' gives '\\udce0\\udca0'); refusing surrogateescape with -3. Difftest difftest/unicodeobj_cdecode_diff.py (fn u8x_ex, through _testinternalcapi.DecodeLocaleEx under -X utf8, inputs without NUL): 3 seeds x 17000 cases, 100%." },
  { id := "unicodeobj-utf8ex-surrogatepass", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_Py_DecodeUTF8Ex"]
    statement := "For every byte string within the size limit, _Py_DecodeUTF8Ex with surrogatepass splits the input left to right into pieces that are either the Table 3-6 encoding of a scalar value or three bytes E0..EF 80..BF 80..BF, and stops at the first byte where neither starts; it returns the pieces' values (a triple x0 x1 x2 giving (x0 - 0xE0) * 4096 + (x1 - 0x80) * 64 + (x2 - 0x80)) when nothing is left, and otherwise -2 with *wlen the offset of the rest and *reason what Table 3-7 says there. In particular every three-byte input with lead byte E0..EF and two continuation bytes decodes to that one code point: the well-formed sequences, the encoded surrogates ED A0..BF xx and the overlong E0 80..9F xx alike."
    source := "unicodeobject.c:5533-5543 (the comment 'Is it a valid three-byte code?', the bit test :5534-5538 and the value :5540); The Unicode Standard §3.9 Table 3-6, Table 3-7; the function's comment at unicodeobject.c:5456-5467"
    status := .proven, prop := ``Utf8ExSurrogatepassSpec, thm := some ``utf8ExSurrogatepassSpec_proven
    notes := "Answers the review (the surrogatepass branch was pinned only by the refutation's one input). loose3 states the C bit test and value in byte-range arithmetic, with no bit operations; spCond_eq/spVal_eq prove the C expressions equal to it for bytes. Wrong functions rejected by the theorem and on 3.15.2 (difftest): dropping the (s[0] & 0x0f) << 12 term (ED A0 80 must give U+D800, not 0x800); accepting only lead byte E0 (ED A0 80 must not be -2); accepting only surrogates, the fix proposed in the bug record (E0 81 81 gives 'A' on 3.15.2); a two-byte step (consuming s += 2). Scope: SIZEOF_WCHAR_T == 4, as for unicodeobj-utf8ex-decode. Difftest fn u8x_ex with generator gen_sp3 (every lead byte E0..EF, boundary and random continuation bytes, alone and between other pieces) in difftest/unicodeobj_cdecode_diff.py: 3 seeds x 17000 cases, 100%." },
  { id := "unicodeobj-utf8ex-surrogatepass-twin", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_Py_DecodeUTF8Ex"]
    statement := "Wherever _Py_DecodeUTF8Ex with surrogatepass succeeds, bytes.decode('utf-8', 'surrogatepass') succeeds with the same text."
    source := "Twin: the surrogatepass handler of Python/codecs.c and the encoder twin _Py_EncodeUTF8Ex let only surrogates through; RFC 3629 §3 (no overlong forms)"
    status := .refuted, prop := ``Utf8ExSurrogatepassTwin, thm := some ``utf8ExSurrogatepassTwin_refuted
    bug := some "unicodeobj-utf8ex-surrogatepass-overlong"
    notes := "The three-byte test at unicodeobject.c:5534-5538 checks only the bit pattern, so the overlong E0 80..9F xx that utf8_decode refused are decoded: E0 81 81 gives 'A', E0 80 80 gives NUL, where the codec raises UnicodeDecodeError. Reproduces on 3.15.2 and main." },
  { id := "unicodeobj-utf8-count-codepoints", pyFile := "Objects/unicodeobject.c"
    pyFns := ["utf8_count_codepoints", "scalar_utf8_start_char", "vector_utf8_start_chars"]
    statement := "For every byte string and every address of its first byte, utf8_count_codepoints (alignment loop, word loop in chunks of 255 words with vector_utf8_start_chars and the horizontal lane sum, byte tail with scalar_utf8_start_char) returns the number of bytes that are not continuation bytes (0xxxxxxx or 11xxxxxx); for UTF-8 of scalar values that is the number of code points, the size unicode_decode_utf8 allocates before utf8_decode writes into it unchecked."
    source := "The comment at unicodeobject.c:5105; invariant: the word path agrees with the byte path (the vector lane sums must not carry); no-overflow of the buffer sized at :5367"
    status := .proven, prop := ``Utf8CountSpec, thm := some ``utf8CountSpec_proven
    notes := "Scope: 64-bit little-endian build (SIZEOF_SIZE_T == 8); the arithmetic shift of the signed vstart (GCC, clang) is modelled and shown harmless. Wrong functions rejected by the theorem: counting every byte (len); a chunk of 256 words (a lane of 256 ones carries into the next); the final mask 0x3ff (a chunk of 255 ASCII words sums to 2040); dropping the `v >> 6` term (11xxxxxx not counted); a logical instead of the per-lane shift that leaks bit 7 of the next lane. Difftest fn u8x_count: valid UTF-8 up to 4100 bytes at start addresses 0..15 against len(b.decode()) on 3.15.2, 100% on 3 seeds." },
  { id := "unicodeobj-ctz", pyFile := "Objects/unicodeobject.c"
    pyFns := ["ctz"]
    statement := "Both ctz (GCC/clang __builtin_ctzll, MSVC _BitScanForward64) return, for every nonzero 64-bit size_t, the index of its lowest set bit, and agree."
    source := "invariant: the callers in find_first_nonascii (unicodeobject.c:5055, :5073, :5088) read (ctz(u) - 7) / 8 as the index of the first non-ASCII byte; GCC and Microsoft documentation of the intrinsics"
    status := .proven, prop := ``CtzSpec, thm := some ``ctzSpec_proven
    notes := "ctz(0) is undefined for both and is never called (find_first_nonascii tests u != 0 first). Wrong functions rejected: the index of the highest set bit (clz-style), ctz + 1, the popcount, a scan from bit 63 down." },
  { id := "unicodeobj-codec-utf16-decode-wrapper", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF16"]
    statement := "PyUnicode_DecodeUTF16(s, size, errors, &byteorder), for every input, byte order and handler (standard, missing, or a callback that raises, returns junk or any position, or replaces exc.object): *byteorder becomes -1 after FF FE and 1 after FE FF when it was 0 and keeps its value otherwise; the result is the longest prefix after the BOM that is UTF-16 of scalar values when nothing is left, and otherwise the handler is called once as the final decoder does ('illegal encoding', 'illegal UTF-16 surrogate', 'unexpected end of data' for a high surrogate at the end, 'truncated data' for an odd byte) and decoding resumes where it says; with strict that is UnicodeDecodeError('utf-16-le' or 'utf-16-be', s, start, end, reason)."
    source := "C API docs: PyUnicode_DecodeUTF16 (byteorder in/out, BOM handling); The Unicode Standard §3.9 D91; unicodeobject.c:6167-6173, :6197-6216"
    status := .proven, prop := ``DecodeUtf16Wrapper, thm := some ``decodeUtf16Wrapper_proven
    notes := "Wrong functions rejected on 3.15.2 (difftest) and by the theorem: passing a consumed pointer (non-final: b'A\\x00B' would return 'A' instead of raising 'truncated data'); not writing *byteorder back (FF FE with byteorder 0 returns -1); writing it even when it was nonzero (byteorder 2 stays 2); keeping the BOM in the text. Difftest fn wide_dec in difftest/unicodeobj_cdecode_diff.py through _testlimitedcapi.unicode_decodeutf16, byteorder -7..2, standard, missing and scripted handlers: 3 seeds x 17000 cases (mixed with the other fns), 100%." },
  { id := "unicodeobj-codec-utf32-decode-wrapper", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF32"]
    statement := "PyUnicode_DecodeUTF32(s, size, errors, &byteorder), for every input, byte order and handler: *byteorder becomes -1 after FF FE 00 00 and 1 after 00 00 FE FF when it was 0 and keeps its value otherwise; the result is the longest prefix after the BOM that is UTF-32 of scalar values when nothing is left, and otherwise the handler is called once as the final decoder does ('code point in surrogate code point range(0xd800, 0xe000)', 'code point not in range(0x110000)', 'truncated data' for 1 to 3 bytes at the end) and decoding resumes where it says; with strict that is UnicodeDecodeError('utf-32-le' or 'utf-32-be', s, start, end, reason)."
    source := "C API docs: PyUnicode_DecodeUTF32; The Unicode Standard §3.9 D90; unicodeobject.c:5851-5857, :5880-5899"
    status := .proven, prop := ``DecodeUtf32Wrapper, thm := some ``decodeUtf32Wrapper_proven
    notes := "Wrong functions rejected as for the UTF-16 wrapper: non-final decoding (b'A\\x00\\x00\\x00B' would return 'A' instead of raising 'truncated data'), *byteorder not written back after a BOM, written when it was nonzero, the BOM kept in the text. Difftest fn wide_dec through _testlimitedcapi.unicode_decodeutf32, 100% on 3 seeds." },
  { id := "unicodeobj-codec-charmap-none-latin1", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeCharmap", "_PyUnicode_EncodeCharmap"]
    statement := "With mapping None (NULL): codecs.charmap_decode(b, errors, None) returns the str whose code points are the bytes, for every handler (MemoryError only when PyUnicode_New refuses the size); codecs.charmap_encode(s, errors, None) is exactly s.encode('latin-1', errors) for every str and every handler (standard, missing, or a callback that raises, returns junk or any position), though it calls unicode_encode_ucs1(s, errors, 256) directly and skips _PyUnicode_AsLatin1String's fast path."
    source := "codecs docs: charmap_decode/charmap_encode with mapping None means Latin-1; unicodeobject.c:8486-8488, :8982-8984; twin: _PyUnicode_AsLatin1String"
    status := .proven, prop := ``CharmapNoneLatin1, thm := some ``charmapNoneLatin1_proven
    notes := "Answers the review of both rows (the NULL branch was mirrored but stated by no theorem). Wrong functions rejected on 3.15.2 (difftest) and by the theorem: refusing None with TypeError; decoding or encoding as ASCII (b'\\xe9' must give '\\xe9'); encoding with the strict handler whatever errors says ('\\u0100' with 'replace' gives b'?'); naming the encoding 'charmap' in the UnicodeEncodeError (it is 'latin-1'). Difftest fns cnone_dec/cnone_enc in difftest/unicodeobj_cdecode_diff.py, standard, missing and scripted handlers, 100% on 3 seeds x 17000 (mixed)." }
]

end PyLean.UnicodeObj
