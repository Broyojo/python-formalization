import PyLean.Registry
import PyLean.UnicodeObj.CapiFsConv

/-! Registry entries for the filesystem-encoding functions of the `str` C API (`CapiFs`,
Objects/unicodeobject.c, difftest `difftest/unicodeobj_capi_diff.py`, slice `capifs`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CapiFs

def capiFsScope : String :=
  "Scope: the filesystem codec is UTF-8 with surrogateescape, fs_codec->utf8 set (:3803-3808, :4030-4035), as on the test platform (UTF-8 mode or a UTF-8 locale, the default on Linux and macOS since PEP 540/686; init_fs_codec :14883-14937); the branches for another codec (PyUnicode_AsEncodedString / PyUnicode_Decode) and before the interpreter is initialised (_Py_EncodeLocaleEx / _Py_DecodeLocaleEx, :3809-3824, :4043-4057) are not modelled. "

def capiFsEntries : List Entry := [
  { id := "unicodeobj-capifs-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_EncodeFSDefault"]
    statement := "PyUnicode_EncodeFSDefault(obj) with the UTF-8 filesystem codec and surrogateescape: a non-str is TypeError('bad argument type for built-in operation'); for every str s, MemoryError if s is not ASCII and its UTF-8 would exceed PY_SSIZE_T_MAX; else, if s holds a surrogate outside U+DC80..U+DCFF, UnicodeEncodeError('utf-8', s, p, q, 'surrogates not allowed') at the first such p with q the end of the surrogate run from p; else the bytes with each character's UTF-8 and each U+DC80..U+DCFF as its low byte."
    source := "Doc/c-api/unicode.rst:1022-1035 (the filesystem encoding and error handler; the bytes can hold NULs); unicodeobject.c:3793-3825 with unicode_encode_utf8 :5739-5782 (modelled in CodecUtf8Enc) and its surrogateescape branch"
    status := .proven, prop := ``FsEncodeExact, thm := some ``fsEncodeExact_proven
    notes := capiFsScope ++ "The theorem unfolds encodeFSDefault (the mirror of :3803-3808, unicode_encode_utf8 with _Py_ERROR_SURROGATEESCAPE and no name) into the closed form seEncode, by induction over the encoder loop (se_out). Difftest slice capifs (capifs_enc, capifs_osenc). Wrong functions rejected on 3.15.2: strict ('\\udc80' gives b'\\x80'); escaping every surrogate ('\\ud800' is UnicodeEncodeError); the error at the start of the surrogate run rather than its first refused character ('\\udc80\\ud800' fails at position 1); the error ending at the refused character ('\\ud800\\ud801' is position 0-1, 'characters'); U+0000 refused (b'\\x00')." },
  { id := "unicodeobj-capifs-decodesize-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeFSDefaultAndSize"]
    statement := "PyUnicode_DecodeFSDefaultAndSize(buf, size) with the UTF-8 filesystem codec and surrogateescape, for every buffer holding size bytes and every Py_ssize_t size: 0 gives ''; a negative size or one above PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject) is MemoryError; otherwise it never fails, the result has its canonical kind, PyUnicode_EncodeFSDefault gives the bytes back, and the text is the longest UTF-8 prefix of scalar values, then each byte of the maximal subpart at the first error as U+DC00 + byte, then what this function returns for the bytes after it."
    source := "Doc/c-api/unicode.rst:993-1006, PEP 383; unicodeobject.c:4025-4058 with unicode_decode_utf8 :5310-5399 (MemoryError :5331-5334)"
    status := .proven, prop := ``FsDecodeExact, thm := some ``fsDecodeExact_proven
    notes := capiFsScope ++ "Hypotheses: the buffer holds size bytes when size >= 0 (documented: s points at size bytes; larger sizes read past it) and -2**63 <= size (Py_ssize_t). The theorem unfolds decodeUtf8H (the three early returns, then the decoder model unicodeDecodeUtf8) through se_shift (the error-handler loop from any position is the loop over the rest) and se_dec, by strong induction on the bytes. The allocation of the result is not modelled (no readable buffer of the sizes where it fails). Difftest slice capifs (capifs_dec, capifs_osdec). Wrong functions rejected on 3.15.2: strict (b'\\xff' gives '\\udcff'); replace or ignore (the round trip fails); every byte after an error escaped (b'\\xff\\xc3\\xa9' gives '\\udcffé'); the whole buffer read (size 1 of b'ab' is 'a'); a negative size as 0 (-1 is MemoryError); size 1 with a byte >= 128 as Latin-1 (b'\\xe9', 1 is '\\udce9')." },
  { id := "unicodeobj-capifs-decode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeFSDefault"]
    statement := "PyUnicode_DecodeFSDefault(s) with the UTF-8 filesystem codec and surrogateescape, for every NUL-terminated buffer: only the bytes before the first NUL are read; MemoryError if there are more than PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject); otherwise a string of canonical kind with no U+0000 that PyUnicode_EncodeFSDefault turns back into those bytes and that is the decoding described for PyUnicode_DecodeFSDefaultAndSize."
    source := "Doc/c-api/unicode.rst:1009-1019 (a null-terminated string); unicodeobject.c:4019-4023"
    status := .proven, prop := ``FsDecodeZExact, thm := some ``fsDecodeZExact_proven
    notes := capiFsScope ++ "Hypothesis: the buffer holds a NUL (documented: a C string). Difftest slice capifs (capifs_decz). Wrong functions rejected on 3.15.2: the whole buffer read (b'a\\x00b' gives 'a'); strict (b'\\xff\\x00' gives '\\udcff'); the invalid byte dropped, as ignore does (b'\\xffab\\x00' gives '\\udcffab')." },
  { id := "unicodeobj-capifs-converter-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FSConverter"]
    statement := "PyUnicode_FSConverter(arg, addr) with the UTF-8 filesystem codec and surrogateescape, for every argument and variable: NULL with a reference in the variable returns 1 and clears it; a PyOS_FSPath failure (TypeError 'expected str, bytes or os.PathLike object, not %.200s', a raising __fspath__, TypeError 'expected %.200s.__fspath__() to return str or bytes, not %.200s') returns 0 with the variable unchanged; a bytes path (any subclass, the same object) holding a 0 is ValueError('embedded null byte'), else stored; a str path is encoded as PyUnicode_EncodeFSDefault does (its MemoryError and UnicodeEncodeError first), then refused with ValueError('embedded null byte') exactly when it holds U+0000, else the new bytes are stored; success returns Py_CLEANUP_SUPPORTED, and every failure leaves the variable unchanged."
    source := "Doc/c-api/unicode.rst:943-963; unicodeobject.c:4061-4098 with PyOS_FSPath (Modules/posixmodule.c:17370-17406) and _PyType_Name (Objects/typeobject.c:1541-1554)"
    status := .proven, prop := ``FsConverterExact, thm := some ``fsConverterExact_proven
    notes := capiFsScope ++ "Hypothesis: with arg NULL the variable holds a strong reference (documented; Py_DECREF of NULL is undefined, fsConverter gives .ub). Objects: str/bytes by contents and exactness, others by tp_name and the outcome of looking up and calling __fspath__ (any exception, None or missing, or any object returned). Difftest slice capifs (capifs_conv): the stored object's type, value and identity, and the variable after a failure. Wrong functions rejected on 3.15.2: returning 1 on success (Py_CLEANUP_SUPPORTED, 0x20000); no NUL check (b'a\\x00' is ValueError); the NUL check before encoding ('\\ud800\\x00' is UnicodeEncodeError); the variable set on failure; a non-str/bytes __fspath__ result accepted (int is TypeError 'expected Path.__fspath__() to return str or bytes, not int'); the full tp_name in messages ('a.b.Path' prints 'Path'); a bytes subclass converted to exact bytes (FsBytes(b'xy') is stored as it is, the same object)." },
  { id := "unicodeobj-capifs-decoder-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FSDecoder"]
    statement := "PyUnicode_FSDecoder(arg, addr) with the UTF-8 filesystem codec and surrogateescape, for every argument and variable: NULL with a reference in the variable returns 1 and clears it; a PyOS_FSPath failure returns 0 with the variable unchanged; a str path (any subclass, the same object) holding U+0000 is ValueError('embedded null character'), else stored; a bytes path is MemoryError above PY_SSIZE_T_MAX - sizeof(PyCompactUnicodeObject) bytes, else decoded as PyUnicode_DecodeFSDefaultAndSize does (never failing), refused with ValueError('embedded null character') exactly when the bytes hold a 0, else the new str is stored; success returns Py_CLEANUP_SUPPORTED, and every failure leaves the variable unchanged."
    source := "Doc/c-api/unicode.rst:969-989; unicodeobject.c:4101-4143 with PyOS_FSPath (Modules/posixmodule.c:17370-17406)"
    status := .proven, prop := ``FsDecoderExact, thm := some ``fsDecoderExact_proven
    notes := capiFsScope ++ "Hypotheses: with arg NULL the variable holds a strong reference (documented); a bytes object holds bytes (type invariant). The else branch of :4127-4133 is unreachable (PyOS_FSPath returns str or bytes). Difftest slice capifs (capifs_fsdec). Wrong functions rejected on 3.15.2: returning 1 on success; no NUL check (b'a\\x00' and 'a\\x00' are ValueError); strict decoding (b'\\xff' stores '\\udcff'); a str subclass converted to exact str (it is stored as it is); the variable set on failure; the decoded text checked for U+0000 only up to its first escaped byte (b'\\xff\\x00' is ValueError)." }
]

end PyLean.UnicodeObj
