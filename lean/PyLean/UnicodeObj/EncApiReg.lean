import PyLean.Registry
import PyLean.UnicodeObj.EncApiProps
import PyLean.UnicodeObj.EncApiTwin

/-! Registry entries for the encode/decode entry points that choose between the built-in codecs
and the codec registry (Objects/unicodeobject.c, CPython 3.15.2; model `EncApi`, difftest slice
`uenc`, difftest/unicodeobj_enc_diff.py), one whole-body theorem per function. -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.Codecs

def uencDiffNote : String :=
  "Difftest slice uenc (difftest/unicodeobj_enc_diff.py, fn uenc): bytes.decode, bytearray.decode, str(obj, encoding, errors) on bytes, bytearray, memoryview, a non-contiguous memoryview, str and int, str.encode with str, int, NUL and surrogate arguments, and through ctypes PyUnicode_FromEncodedObject (NULL object), PyUnicode_Decode (NULL encoding, data with NUL bytes), PyUnicode_AsEncodedString and the four ABI-only functions, with raw C-string names (invalid UTF-8); names: every spelling of the twelve shortcut names (random case, separator runs of 1-30 ASCII and non-ASCII characters, leading and trailing runs, up to about 100 bytes), each with one more letter or a trailing dot, unknown and empty names, and test codecs registered by a search function whose coders return str, bytes, bytearray, int, raise or return a non-tuple, one with _is_text_encoding False and one a plain tuple, with names past 400 bytes (ASCII, two- and four-byte characters) for the %.400s cut; every standard errors name, a missing one and NULL; RuntimeWarning as an error or ignored; 2% of the cases in a child python3 -X dev. The twin cases (codecs.decode/encode with a shortcut name) check the fast path's result and the note the registry path adds. Seeds 40, 41, 42 x 17000: 100% each; one run of 50000 (seed 7): 100%."

def uencEntries : List Entry := [
  { id := "unicodeobj-enc-normalize", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_Py_normalize_encoding"]
    statement := "_Py_normalize_encoding(encoding, lower, lower_len, to_lower), for every C string, buffer size and to_lower: it returns 1 with the buffer holding the normalized name (lower-cased when to_lower, each run of characters other than ASCII letters, digits and '.' one '_' between two words, none at the ends, stopping at the first NUL) exactly when that has at most lower_len - 1 bytes, and 0 otherwise, however long the name itself is; the two writes of a word after a separator are checked against the end of the buffer separately."
    source := "the function's comment (\"Return 1 on success, or 0 on error\"); encodings.normalize_encoding docstring; unicodeobject.c:3523-3567"
    status := .proven, prop := ``NormalizeEncodingSpec, thm := some ``normalizeEncodingSpec_proven
    notes := "changed-in-3.15 checked: the only change from 3.14.7 is the to_lower parameter (:3526, :3557), modelled. The comment says 0 means the encoding is longer than lower_len - 1; it is the normalized name that must fit (\"utf-8\" with 20 trailing spaces still takes the fast path). The symbol is not exported, so it is observed through the shortcuts of PyUnicode_Decode/PyUnicode_AsEncodedString (lower_len 11) and _codecs._normalize_encoding (lower_len len+1). Wrong functions rejected on 3.15.2 by the difftest: a limit on the input length (b'\\xff'.decode('utf-8' + 20 spaces) has no codec note), a 10-byte buffer ('\\u0100'.encode('iso_8859_1') has no note), no lower-casing ('UTF-8' takes the fast path), '.' as a separator ('utf_8.' is LookupError, not UTF-8). The written form is restated as the documented one (docNorm, EncApiWords.lean: the words of the name joined by _; checked against _codecs._normalize_encoding on 200000 random names). " ++ uencDiffNote },
  { id := "unicodeobj-enc-check", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_check_encoding_errors"]
    statement := "unicode_check_encoding_errors(encoding, errors), for every interpreter state, registry, codec world and names: with both NULL, or on a release build without -X dev, before the registry is ready, or while finalizing, it succeeds and leaves the registry alone; otherwise an encoding other than the C strings utf-8, utf8, ascii is looked up with _PyCodec_Lookup first and its error is the result, then an errors name other than strict, ignore, replace, surrogateescape, surrogatepass must be registered, else LookupError(\"unknown error handler name '%.400s'\")."
    source := "Python Development Mode docs (\"-X dev ... checks encoding and errors arguments\"); unicodeobject.c:525-584"
    status := .proven, prop := ``CheckEncodingErrorsSpec, thm := some ``checkEncodingErrorsSpec_proven
    notes := "The state is explicit (CheckEnv: Py_DEBUG, dev_mode, fs_codec.encoding set, finalizing); the difftest runs release builds with and without -X dev. Wrong functions rejected on 3.15.2: always succeeding (b''.decode('zq') under -X dev is LookupError), checking without -X dev (b''.decode('zq') is ''), errors before encoding (both unknown: the encoding's LookupError), looking up 'strict'-like names case-insensitively is unobservable and not claimed. " ++ uencDiffNote },
  { id := "unicodeobj-enc-decode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Decode", "_Py_normalize_encoding"]
    statement := "PyUnicode_Decode(s, size, encoding, errors), for every interpreter state, codec world, built-in decoders, bytes and names: the encoding/errors check first; empty input is '' without a codec; NULL is UTF-8; a name whose normalized form has at most ten bytes and is utf8/utf_8, utf16/utf_16, utf32/utf_32, ascii/us_ascii or latin1/latin_1/iso_8859_1/iso8859_1 calls that built-in decoder (UTF-16/32 with byte order 0, UTF-8 not stateful), its result or exception (no note) being the result; any other name decodes a memoryview of the bytes with the registry's text decoder (LookupError for a non-text codec, the codec note on its exceptions) and refuses a non-str with TypeError(\"'%.400s' decoder returned '%.400s' instead of 'str'; use codecs.decode() to decode to arbitrary types\")."
    source := "C API docs: PyUnicode_Decode; codecs docs (standard encodings, aliases); unicodeobject.c:3570-3657"
    status := .proven, prop := ``DecodeSpec, thm := some ``decodeSpec_proven
    notes := "changed-in-3.15 checked: only the to_lower argument 1 (:3592) changed. The built-in decoders are parameters (FastDec); realDec instantiates them with the models of PyUnicode_DecodeUTF8Stateful, PyUnicode_DecodeUTF16, PyUnicode_DecodeUTF32, PyUnicode_DecodeASCII and PyUnicode_DecodeLatin1, which the difftest runs. Scope: MemoryError of PyMemoryView_FromBuffer, the MS_WINDOWS mbcs shortcut and a codec returning a str subclass (_PyUnicode_Result keeps one of length 2 or more) are not modelled. Wrong functions rejected on 3.15.2: always the registry (b'\\xff'.decode('UTF-8') has no note), the empty check before the dev-mode check, the decoder's result type replaced by the name's, NULL taken as a registry name. " ++ uencDiffNote },
  { id := "unicodeobj-enc-from-encoded", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromEncodedObject"]
    statement := "PyUnicode_FromEncodedObject(obj, encoding, errors), for every object and names: NULL is SystemError (line 3475); a str is TypeError('decoding str is not supported') and an object without a simple buffer TypeError('decoding to str: need a bytes-like object, %.80s found'), before any check of the names; empty bytes or an empty buffer give '' after the encoding/errors check alone; otherwise PyUnicode_Decode of the bytes; and a bytearray, memoryview or any buffer gives exactly what bytes with the same content gives."
    source := "C API docs: PyUnicode_FromEncodedObject; str() docs (\"bytes-like object\"); unicodeobject.c:3467-3517"
    status := .proven, prop := ``FromEncodedObjectSpec, thm := some ``fromEncodedObjectSpec_proven
    notes := "Wrong functions rejected on 3.15.2: decoding a str as its UTF-8 (TypeError expected), passing on PyObject_GetBuffer's own error (a non-contiguous memoryview gives 'memoryview found'), TypeError instead of SystemError for NULL, empty bytes decoded before the dev-mode check. " ++ uencDiffNote },
  { id := "unicodeobj-enc-as-encoded-string", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsEncodedString", "_Py_normalize_encoding"]
    statement := "PyUnicode_AsEncodedString(unicode, encoding, errors), for every object, codec world, built-in encoders and names: a non-str is TypeError('bad argument type for built-in operation') before the names are checked; then the encoding/errors check; NULL is UTF-8; a name with one of the twelve normalized forms calls that built-in encoder (UTF-16/32 with a BOM); any other name calls the registry's text encoder and keeps bytes, copies a bytearray into bytes after RuntimeWarning('encoder %s returned bytearray instead of bytes; ...') unless the warning raises (then its exception), and refuses anything else with TypeError(\"'%.400s' encoder returned '%.400s' instead of 'bytes'; ...\")."
    source := "C API docs: PyUnicode_AsEncodedString; str.encode docs; unicodeobject.c:3828-3925"
    status := .proven, prop := ``AsEncodedStringSpec, thm := some ``asEncodedStringSpec_proven
    notes := "changed-in-3.15 checked: only the to_lower argument (:3849) changed. The warnings machinery is a parameter (warn), raising when the filter says error; the difftest runs both. Wrong functions rejected on 3.15.2: returning the bytearray itself, ignoring an error filter on the RuntimeWarning, naming the encoding's type in the TypeError, checking the names before the str check (a bytes argument with an unknown name under -X dev is the bad-argument TypeError). " ++ uencDiffNote },
  { id := "unicodeobj-enc-str-encode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_encode_impl"]
    statement := "str.encode(encoding, errors), unicode_encode_impl behind its clinic converter, for every str and arguments: a non-str encoding is TypeError(\"encode() argument 'encoding' must be str, not <type>\"), one with a surrogate the UnicodeEncodeError of its UTF-8, one with a NUL ValueError('embedded null character'), then the same for errors; an omitted argument is NULL (not 'utf-8'/'strict'); otherwise the result is PyUnicode_AsEncodedString(self, encoding, errors)."
    source := "str.encode docs; Objects/clinic/unicodeobject.c.h:217-297; unicodeobject.c:11592-11596"
    status := .proven, prop := ``StrEncodeSpec, thm := some ``strEncodeSpec_proven
    notes := "Wrong functions rejected on 3.15.2: converting errors before encoding (both bad: the encoding's error), accepting a NUL in a name, the default 'utf-8' passed as a string (unobservable outside -X dev, not claimed). " ++ uencDiffNote },
  { id := "unicodeobj-enc-as-coded-object", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsEncodedObject", "PyUnicode_AsDecodedObject"]
    statement := "The ABI-only PyUnicode_AsEncodedObject and PyUnicode_AsDecodedObject, for every object, codec world and names: a non-str is TypeError('bad argument type for built-in operation'); NULL encoding is utf-8; otherwise the result, of any type, is PyCodec_Encode/PyCodec_Decode's, with no check that the codec is a text encoding."
    source := "Doc/whatsnew/3.15.rst (removed from the headers; Misc/stable_abi.toml keeps them); unicodeobject.c:3710-3733, :3659-3674, :4273-4276"
    status := .proven, prop := ``AsCodedObjectSpec, thm := some ``asCodedObjectSpec_proven
    notes := "changed-in-3.15 checked: 3.15 drops the DeprecationWarning these raised in 3.14.7 and marks them PyAPI_FUNC; the bodies are otherwise the same. Wrong functions rejected on 3.15.2: the text-encoding check of _PyCodec_EncodeText (a codec with _is_text_encoding False works), LookupError for NULL encoding, accepting bytes. " ++ uencDiffNote },
  { id := "unicodeobj-enc-as-encoded-unicode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsEncodedUnicode"]
    statement := "The ABI-only PyUnicode_AsEncodedUnicode, for every object, codec world and names: a non-str is TypeError('bad argument type for built-in operation'); NULL encoding is utf-8; PyCodec_Encode's exception is the result; a str result is returned and anything else is TypeError(\"'%.400s' encoder returned '%.400s' instead of 'str'; use codecs.encode() to encode to arbitrary types\") naming the result's type."
    source := "Doc/whatsnew/3.15.rst; unicodeobject.c:3927-3959"
    status := .proven, prop := ``AsEncodedUnicodeSpec, thm := some ``asEncodedUnicodeSpec_proven
    notes := "changed-in-3.15 checked: only PyAPI_FUNC and the dropped DeprecationWarning. Wrong functions rejected on 3.15.2: accepting bytes (NULL encoding gives \"'utf-8' encoder returned 'bytes' instead of 'str'\"), naming the argument's type, no str check. " ++ uencDiffNote },
  { id := "unicodeobj-enc-as-decoded-unicode", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsDecodedUnicode"]
    statement := "The ABI-only PyUnicode_AsDecodedUnicode, for every object, codec world and names: a non-str is TypeError('bad argument type for built-in operation'); NULL encoding is utf-8; PyCodec_Decode's exception is the result; a str result is returned and anything else is TypeError(\"'%.400s' decoder returned 'str' instead of 'str'; ...\"), the second name being its argument's type."
    source := "Doc/whatsnew/3.15.rst; unicodeobject.c:3676-3708"
    status := .proven, prop := ``AsDecodedUnicodeSpec, thm := some ``asDecodedUnicodeSpec_proven
    notes := "changed-in-3.15 checked: only PyAPI_FUNC and the dropped DeprecationWarning. The message is refuted as a property in unicodeobj-enc-as-decoded-unicode-message. Wrong functions rejected on 3.15.2: naming the result's type (the difftest's uoenc-swap codec gives 'str'), accepting bytes, no str check. " ++ uencDiffNote },
  { id := "unicodeobj-enc-as-decoded-unicode-message", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsDecodedUnicode"]
    statement := "PyUnicode_AsDecodedUnicode's TypeError for a non-str result names the type the decoder returned, as the same message does in PyUnicode_Decode and PyUnicode_AsEncodedUnicode."
    source := "implementation against itself: unicodeobject.c:3643-3647 and :3947-3951 against :3696-3700"
    status := .refuted, prop := ``AsDecodedUnicodeNamesResult, thm := some ``asDecodedUnicodeNamesResult_refuted
    bug := some "unicodeobj-asdecodedunicode-type-name"
    notes := "A decoder returning bytes gives \"decoder returned 'str' instead of 'str'\": :3700 formats Py_TYPE(unicode)." },
  { id := "unicodeobj-enc-fast-is-registry", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Decode", "PyUnicode_AsEncodedString", "_Py_normalize_encoding"]
    statement := "Every ASCII name for which PyUnicode_Decode and PyUnicode_AsEncodedString take a built-in codec is one the registry resolves to that codec's module: normalizestring, then encodings.normalize_encoding (_Py_normalize_encoding without lower-casing), then the alias table give utf_8, utf_16, utf_32, ascii or latin_1."
    source := "implementation against itself: the fast path against the codec registry (Python/codecs.c:87-218, Lib/encodings/__init__.py:68-100, Lib/encodings/aliases.py); ASCII is the documented precondition of encodings.normalize_encoding"
    status := .proven, prop := ``FastIsRegistry, thm := some ``fastIsRegistry_proven
    notes := "The difftest's twin cases (codecs.decode/codecs.encode with every spelling, ASCII and non-ASCII separators) find the registry's result equal to the fast path's, the registry adding only the note \"decoding with '<name>' codec failed\" (\"encoding with\") to an exception. Not claimed: under a DeprecationWarning error filter the registry refuses non-ASCII names (Lib/encodings/__init__.py:59-63) that the fast path takes. " ++ uencDiffNote }
]

end PyLean.UnicodeObj
