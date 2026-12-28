import PyLean.Registry
import PyLean.UnicodeObj.ObjectKinds
import PyLean.UnicodeObj.ObjectWriterProps
import PyLean.UnicodeObj.ObjectStateful
import PyLean.UnicodeObj.WriterTpWrong
import PyLean.UnicodeObj.ObjectFromFormatTwin
import PyLean.UnicodeObj.ObjectFromFormatWriter
import PyLean.UnicodeObj.ObjectIterProps
import PyLean.UnicodeObj.ObjectInternProps
import PyLean.UnicodeObj.ObjectJoinProps
import PyLean.UnicodeObj.ObjectAscii
import PyLean.UnicodeObj.ObjectChunksUtf8
import PyLean.UnicodeObj.ObjectEscapeErrors
import PyLean.UnicodeObj.EscDoc
import PyLean.UnicodeObj.RawDecDoc
import PyLean.UnicodeObj.RawEncDoc
import PyLean.UnicodeObj.NameCapi
import PyLean.UnicodeObj.EscFail
import PyLean.UnicodeObj.MendText

/-! Registry entries of the object slice. -/

namespace PyLean.UnicodeObj

open PyLean.Registry

def objectEntries : List Entry := [
  { id := "unicodeobj-text-digit-predicates", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_isdecimal_impl", "unicode_isdigit_impl", "unicode_isnumeric_impl"]
    statement := "str.isdecimal, str.isdigit and str.isnumeric, one line each: True exactly for a string that is not empty and all of whose characters are decimal digits, digits, or numeric; '' is False. '0', '19' and U+0663 are all three; '²', '1²' and U+2460 are digits and numeric but not decimal; '½', '1½' and U+2160 are numeric only; 'a', '1a', 'a1', '1 ', '-1' and '1.5' are none."
    source := "docstrings of str.isdecimal, isdigit, isnumeric; unicodeobject.c:12057-12082, :12094-12120, :12132-12157"
    status := .proven, prop := ``MendText.DigitPredicates, thm := some ``MendText.digitPredicates_proven
    notes := "The test of one character is the C function of unicodectype.c, which unicodeobj-ctype-isdecimaldigit and its neighbours state on every code point. Wrong functions refuted (8): all three always False, no empty case, any for all, only the first character, each function doing what its neighbour does (3), ASCII only. Difftest: UO_SLICE=text unicodeobj_diff.py, fn text_is." },
  { id := "unicodeobj-intern-entries", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_InternMortal", "PyUnicode_InternInPlace", "_PyUnicode_InternImmortal", "PyUnicode_InternImmortal"]
    statement := "What each of the four entry points leaves in *p and in the runtime, for every consistent runtime and every object of it. Not a str, or an instance of a subclass: nothing changes. Otherwise, if the runtime has a string of that text (the Latin-1 singleton of one character, a static string, the string in the interned dict; an interned string is its own): *p is that one, the dict is the same, and no object changes except that a mortal one is made immortal, by the two Immortal functions always and by the other two only for an s that is immortal and not interned. If it has none: *p stays s, s goes into the dict under its text, and becomes interned mortal, or immortal for the Immortal functions and for an s that is immortal; no other object or table changes."
    source := "InternalDocs/string_interning.md; unicodeobject.c:14463-14467, :14470-14474, :14485-14489, :14494-14498 with intern_common :14290-14460"
    status := .proven, prop := ``MendText.InternEntries, thm := some ``MendText.internEntries_proven
    notes := "Consistent runtime: WOK, which holds at the start of a program and after every operation (unicodeobj-intern-start-world, unicodeobj-intern-scripts-keep-invariant). Limits: the default build (not Py_GIL_DISABLED); running out of memory in PyDict_SetDefaultRef and reference counts are not modelled. Wrong functions refuted (7): one that does nothing, interning an instance of a subclass, changing a string already interned, PyUnicode_InternImmortal with the mortal flag, PyUnicode_InternInPlace with the immortal flag, no promotion of a mortal string, no singleton for one character. Difftest: unicodeobj_misc_diff.py fn misc_intern and UO_SLICE=format unicodeobj_diff.py fn fmt_intern, scripts of calls through ctypes with the identity, interned state and immortality of every object." },
  { id := "unicodeobj-escape-warns", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2", "_PyUnicode_DecodeUnicodeEscapeStateful", "PyUnicode_DecodeUnicodeEscape"]
    statement := "The first invalid escape after any encoder text is what the decoder reports, with its position, whatever follows and whatever a handler does; it is a DeprecationWarning, an exception only if warnings are errors, and it never changes the text or replaces a failure of the decode."
    source := "unicodeobject.c:6626-6633, 6727-6733 and 6785-6805"
    status := .proven, prop := ``UnicodeEscapeWarns, thm := some ``unicodeEscapeWarns_proven },
  { id := "unicodeobj-escape-decode-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2", "_PyUnicode_DecodeUnicodeEscapeStateful", "PyUnicode_DecodeUnicodeEscape"]
    statement := "For every byte string made of documented escapes (bytes other than backslash as Latin-1, backslash-newline as nothing, \\\\ \\' \\\" \\a \\b \\f \\n \\r \\t \\v, one to three octal digits as many as there are, exactly 2/4/8 hex digits of either case for \\x \\u \\U up to U+10FFFF, \\N{name} known to the name database, and a backslash before any other byte kept with it), every error handler, every name database and final or not, unicode_escape decoding returns the documented text and consumes the whole input; the stateful decoder returns it unchanged when warnings are not errors."
    source := "Doc/reference/lexical_analysis.rst, Escape sequences (the table Doc/library/codecs.rst gives for unicode_escape); unicodeobject.c:6583-6736"
    status := .proven, prop := ``EscDoc.UnicodeEscapeDecodeDoc, thm := some ``EscDoc.unicodeEscapeDecodeDoc_proven
    notes := "Answers the review (no entry checked successful escapes). DocDec states the table as an inductive relation over the bytes, independent of the model's step function (hex digits from their value, octal maximal munch as a condition on the next byte). Wrong functions rejected by the theorem: '\\n' or '\\v' read as another character; octal read in decimal or stopping after two digits; \\x read as one digit; dropping the backslash of an unknown escape; keeping back a complete escape at the end when final is false. Smoke test on 3.15.2: 60000 random DocDec inputs (real names), final and non-final, 100% equal to codecs.unicode_escape_decode. Scope: the name database is the parameter (_PyUnicode_GetNameCAPI's failure to import unicodedata is not modelled)." },
  { id := "unicodeobj-name-capi", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_GetNameCAPI"]
    statement := "_PyUnicode_GetNameCAPI, for any capsule and any sequence of import outcomes: a cached capsule is returned without importing; from an empty cache each call returns its own import's error until an import succeeds, and from then on every call returns that capsule (a failure is not cached, a success is); at a \\N escape of unicode_escape a failure becomes UnicodeError('\\N escapes not supported (can't load unicodedata module)'), raised directly whatever the import raised."
    source := "unicodeobject.c:6502-6517 (the cache load, PyCapsule_Import, the store of the result), :6686-6694 (the caller)"
    status := .proven, prop := ``NameCapi.NameCapiSpec, thm := some ``NameCapi.nameCapiSpec_proven
    notes := "Stated assumption: the capsule is abstract (any type, compared by identity) and PyCapsule_Import is an abstract fallible action; one thread. Wrong functions rejected by the theorem: importing on every call (a failing import after a success would show); caching the failure (a later successful import must be returned); never caching (later calls must return the first capsule); passing the ImportError through at \\N. Smoke test on 3.15.2 in a fresh interpreter: with sys.modules['unicodedata'] = None, b'\\\\N{SNOWMAN}'.decode('unicode_escape') raises that UnicodeError with errors 'strict' and 'replace' (not through the handler); after del sys.modules['unicodedata'] it decodes (failure not cached); setting None again still decodes (success cached). The unicode_escape model takes the name database as a parameter, so the UnicodeError arm is stated here and not wired into the decoder model." },
  { id := "unicodeobj-escape-clean", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeStateful", "PyUnicode_AsUnicodeEscapeString"]
    statement := "Text from s.encode('unicode_escape') decodes back with no warning, even when warnings are errors, for any handler."
    source := "implementation against itself: the encoder against the warning of the decoder"
    status := .proven, prop := ``UnicodeEscapeClean, thm := some ``unicodeEscapeClean_proven },
  { id := "unicodeobj-escape-fails-at", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2"]
    statement := "A strict unicode_escape decode raises at the first escape that fails, with that escape's span and reason measured in the whole input."
    source := "invariant: exact error positions"
    status := .proven, prop := ``UnicodeEscapeFailsAt, thm := some ``unicodeEscapeFailsAt_proven },
  { id := "unicodeobj-escape-failures", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2"]
    statement := "Each form of unicode_escape that cannot be read fails with its own reason and span: truncated \\x, \\u and \\U, a backslash at the end, a malformed or unknown \\N, and a value above U+10FFFF."
    source := "unicodeobject.c:6589-6594, 6640-6680, 6686-6724 and 6739-6753"
    status := .proven, prop := ``UnicodeEscapeFailures, thm := some ``unicodeEscapeFailures_proven },
  { id := "unicodeobj-escape-bad-at", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2"]
    statement := "For every byte string that is documented unicode_escape text p followed by an escape that cannot be read, every name database and final or not, the decode with errors='strict' raises UnicodeDecodeError with that escape's reason and span measured from len(p), and any handler is called with that reason and span after the text of p and the decode goes on where it says. Malformed escapes, as a relation over the bytes: \\x, \\u, \\U with a non-hex byte after any number of hex digits short of 2/4/8 (span ends at that byte); the same cut short by the end of the input when final (span to the end); \\U with eight digits of any value above U+10FFFF ('illegal Unicode character', 10 bytes); a final lone backslash ('\\ at end of string'); \\N at the end when final, \\N before anything but '{', \\N{ with no '}' when final (span to the end), \\N{} ('malformed \\N character escape'); \\N{name} with a nonempty name of any length the database does not know ('unknown Unicode character name', 4 + len(name))."
    source := "unicodeobject.c:6589-6594, 6640-6679, 6686-6724 and 6739-6754"
    status := .proven, prop := ``EscFail.UnicodeEscapeBadAt, thm := some ``EscFail.unicodeEscapeBadAt_proven
    notes := "Answers the review (failures pinned only by examples). UEBad is stated over the bytes, independent of stepUnicodeEscape: hex digits by HexDigit, values by HexVal, names up to the first '}'. The prefix p is any DocDec text (unicodeobj-escape-decode-doc), so the position is in the whole input. Wrong functions rejected: a hex escape whose span always ends at 2 (b'\\x4g' must end at 3); failing only at the first digit position; accepting \\U00110000 or \\U7fffffff or \\UFFFFFFFF; treating an unknown name of length > 1 as malformed or with the wrong span; reporting \\N{abc at end with span 3; passing a non-final bad digit as kept back. Difftest unicodeobj_diff.py (UO_SLICE=escape) checks every digit position, every hex digit class, octal 6, \\x4g, \\U7fffffff, final and not, all standard handlers. Scope: names longer than INT_MAX bytes (the namelen <= INT_MAX test) are not modelled." },
  { id := "unicodeobj-escape-keep-back", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2"]
    statement := "For every byte string that is documented unicode_escape text p followed by an escape cut short by the end of the input (a lone backslash, \\x/\\u/\\U with fewer hex digits than it needs, \\N, \\N{ with no '}'), every handler and every name database, a non-final decode returns the text of p and consumed = len(p): the whole partial escape, and nothing before it, is left for the next call; the stateful decoder returns the same when warnings are not errors. With final the same inputs fail (unicodeobj-escape-bad-at)."
    source := "unicodeobject.c:6591-6594, 6657-6658, 6697-6698, 6706-6707 and 6739-6743"
    status := .proven, prop := ``EscFail.UnicodeEscapeKeepBack, thm := some ``EscFail.unicodeEscapeKeepBack_proven
    notes := "Answers the review (the non-final keep-back was in no theorem). Wrong functions rejected: consuming the partial escape (consumed = len(b)); raising at a partial escape when not final; keeping back only the last byte; dropping the text before the escape. Difftest: codecs.unicode_escape_decode(b, errors, False) at every truncation point of escapes." },
  { id := "unicodeobj-escape-no-name-db", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUnicodeEscapeInternal2"]
    statement := "When _PyUnicode_GetNameCAPI returns NULL, for every byte string that is documented text with no \\N escape followed by \\N and anything (also \\N as the last two bytes), every handler and final or not, unicode_escape decoding raises UnicodeError('\\N escapes not supported (can't load unicodedata module)') without calling the handler; with the database loaded the decoder is unicodeEscapeDecodeX."
    source := "unicodeobject.c:6686-6694"
    status := .proven, prop := ``EscFail.UnicodeEscapeNoNameDb, thm := some ``EscFail.unicodeEscapeNoNameDb_proven
    notes := "Wrong functions rejected: passing the failure to the error handler (errors='ignore' would then succeed); keeping \\N back at the end of a non-final input before looking up the database; failing only for \\N{. Difftest: a subprocess with sys.modules['unicodedata'] = None set before the first \\N decode." },
  { id := "unicodeobj-raw-escape-bad-at", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeRawUnicodeEscapeStateful"]
    statement := "For every byte string that is documented raw_unicode_escape text p followed by an escape that cannot be read, final or not, errors='strict' raises UnicodeDecodeError with that escape's reason and span from len(p), and any handler is called with them after the text of p: \\u or \\U with a non-hex byte after any number of hex digits short of 4/8 (span to that byte), the same cut short by the end when final (span to the end), and \\U with eight digits of any value above U+10FFFF ('\\Uxxxxxxxx out of range', 10 bytes)."
    source := "unicodeobject.c:6987-6993, 7000-7024 and 7034-7043"
    status := .proven, prop := ``EscFail.RawEscapeBadAt, thm := some ``EscFail.rawEscapeBadAt_proven
    notes := "Answers the review. RawBad is stated over the bytes with HexDigit/HexVal; the prefix is any RawDoc text. Wrong functions rejected: a span always ending at 2 (b'\\u12g' must end at 4); accepting \\U00110000 or \\UFFFFFFFF; reading \\U with 4 digits; failing on a truncated \\u when not final at a bad digit only. Difftest unicodeobj_diff.py (UO_SLICE=escape)." },
  { id := "unicodeobj-raw-escape-keep-back", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeRawUnicodeEscapeStateful"]
    statement := "For every byte string that is documented raw_unicode_escape text p followed by a lone backslash or \\u/\\U with fewer hex digits than it needs at the end of the input, and every handler, a non-final decode returns the text of p and consumed = len(p), the partial escape left for the next call. With final a lone backslash is itself (unicodeobj-raw-escape-decode-doc) and a short hex form fails (unicodeobj-raw-escape-bad-at)."
    source := "unicodeobject.c:6971-6983, 7004-7005 and 7029-7033"
    status := .proven, prop := ``EscFail.RawEscapeKeepBack, thm := some ``EscFail.rawEscapeKeepBack_proven
    notes := "Answers the review (b'a\\\\' -> ('a\\\\', 2) with final=False passed). Wrong functions rejected: writing the trailing backslash when not final; consuming a partial \\u12; raising at it. Difftest: codecs.raw_unicode_escape_decode(b, errors, False) at every truncation point." },
  { id := "unicodeobj-raw-escape-fails-at", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeRawUnicodeEscapeStateful", "PyUnicode_DecodeRawUnicodeEscape"]
    statement := "A strict raw_unicode_escape decode raises at the first escape that fails, with that escape's span and reason measured in the whole input."
    source := "invariant: exact error positions"
    status := .proven, prop := ``RawEscapeFailsAt, thm := some ``rawEscapeFailsAt_proven },
  { id := "unicodeobj-raw-escape-failures", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeRawUnicodeEscapeStateful"]
    statement := "In raw_unicode_escape a backslash at the very end is itself, before anything but u or U it is itself and that byte, and truncated \\u and \\U and a value above U+10FFFF fail with their own reasons."
    source := "unicodeobject.c:6970-7027"
    status := .proven, prop := ``RawEscapeFailures, thm := some ``rawEscapeFailures_proven },
  { id := "unicodeobj-raw-escape-decode-doc", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeRawUnicodeEscapeStateful", "PyUnicode_DecodeRawUnicodeEscape"]
    statement := "For every byte string made of bytes other than backslash, \\u with 4 and \\U with 8 hex digits of either case (value up to U+10FFFF), a backslash before any other byte (kept, both bytes consumed), and, when final, a backslash as the last byte, raw_unicode_escape decoding returns the Latin-1 bytes, the code points and the kept backslashes, consumes the whole input, for every error handler."
    source := "Doc/library/codecs.rst, raw_unicode_escape (Latin-1 with \\uXXXX and \\UXXXXXXXX for other code points); unicodeobject.c:6953-7047"
    status := .proven, prop := ``RawDecDoc.RawEscapeDecodeDoc, thm := some ``RawDecDoc.rawEscapeDecodeDoc_proven
    notes := "Answers the review (a decoder reading uXXXX to the wrong character passed the failure entries). RawDoc is stated over the bytes, digits from their value, independent of stepRawEscape. Wrong functions rejected by the theorem: \\u digits read in another order or as decimal; \\U accepted with 4 digits; \\\\u0041 read as A (the escaped backslash consumes the next byte); a final trailing backslash dropped. Smoke test on 3.15.2: 60000 random RawDoc inputs, final and not, equal to codecs.raw_unicode_escape_decode." },
  { id := "unicodeobj-raw-escape-encode-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsRawUnicodeEscapeString"]
    statement := "PyUnicode_AsRawUnicodeEscapeString: an object that is not a str gives TypeError('bad argument type for built-in operation'); for every str, MemoryError exactly when it is not all Latin-1 and longer than PY_SSIZE_T_MAX / (2*kind + 2), and otherwise the bytes are its characters in order, each Latin-1 one as itself, each other one as \\u and 4 or (from U+10000) \\U and 8 lower-case hex digits whose value is the code point."
    source := "Doc/library/codecs.rst, raw_unicode_escape; unicodeobject.c:7069-7131"
    status := .proven, prop := ``RawEncDoc.RawEscapeEncodeExact, thm := some ``RawEncDoc.rawEscapeEncodeExact_proven
    notes := "Answers the review (an encoder writing '?' above U+00FF satisfied the old spec). RawChar fixes each piece from the code point (digits as lower-case hex of the value, count by range), independently of rawEscapeChar. Wrong functions rejected: '?' for non-Latin-1; upper-case digits; \\U00000100 for a BMP character; \\x for U+0100..U+FFFF; escaping Latin-1 characters; accepting bytes. Smoke test on 3.15.2 through _testlimitedcapi.unicode_asrawunicodeescapestring: 60000 random strs (with lone surrogates) equal the per-character spec, and b'x' gives that TypeError. Scope: PyBytesWriter_Create's own allocation failure; canonical kind." },
  { id := "unicodeobj-escape-printable", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUnicodeEscapeString"]
    statement := "Every byte of s.encode('unicode_escape') is printable ASCII, for every string."
    source := "Doc/library/codecs.rst: unicode_escape is ASCII-encoded source text"
    status := .proven, prop := ``UnicodeEscapePrintable, thm := some ``unicodeEscapePrintable_proven },
  { id := "unicodeobj-raw-escape-encode-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsRawUnicodeEscapeString"]
    statement := "raw_unicode_escape copies Latin-1 text unchanged, and writes every other character as printable ASCII."
    source := "unicodeobject.c:7081-7128"
    status := .proven, prop := ``RawEscapeEncodeSpec, thm := some ``rawEscapeEncodeSpec_proven },
  { id := "unicodeobj-codec-utf8-chunks", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8_impl"]
    statement := "Decoding UTF-8 in two chunks through consumed gives what decoding at once gives, wherever the input is cut, for every standard handler, surrogatepass and the truncated surrogate case included."
    source := "the contract of incremental decoding, Doc/library/codecs.rst; unicodeobject.c:5227-5234"
    status := .proven, prop := ``Utf8Chunks, thm := some ``utf8Chunks_proven },
  { id := "unicodeobj-codec-utf16-chunks", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF16Stateful"]
    statement := "Decoding UTF-16 with a fixed byte order in two chunks gives what decoding at once gives, wherever the input is cut, a surrogate pair included, for every standard handler."
    source := "the contract of incremental decoding, Doc/library/codecs.rst"
    status := .proven, prop := ``Utf16Chunks, thm := some ``utf16Chunks_proven },
  { id := "unicodeobj-codec-utf32-chunks", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeUTF32Stateful"]
    statement := "Decoding UTF-32 with a fixed byte order in two chunks gives what decoding at once gives, wherever the input is cut, for every standard handler."
    source := "the contract of incremental decoding, Doc/library/codecs.rst"
    status := .proven, prop := ``Utf32Chunks, thm := some ``utf32Chunks_proven },
  { id := "unicodeobj-codec-raw-escape-chunks", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Decoding raw_unicode_escape in two chunks gives what decoding at once gives, wherever the input is cut, for every standard handler."
    source := "the contract of incremental decoding, Doc/library/codecs.rst"
    status := .proven, prop := ``RawEscapeChunks, thm := some ``rawEscapeChunks_proven },
  { id := "unicodeobj-codec-unicode-escape-chunks-narrow", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Decoding unicode_escape in two chunks gives what decoding at once gives, for every standard handler and name table, unless the cut is inside an octal escape and the next chunk starts with a digit for it. That one case is unicodeobj-codec-unicode-escape-chunks."
    source := "the contract of incremental decoding, Doc/library/codecs.rst; narrowed from the refuted entry"
    status := .proven, prop := ``UnicodeEscapeChunksNarrow, thm := some ``unicodeEscapeChunksNarrow_proven },
  { id := "unicodeobj-utf8-std-is-callback", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8_impl"]
    statement := "The ignore, replace and surrogateescape handlers written out inside the UTF-8 decoder do what the registered handlers of those names do through the Python path, for every input and every handler."
    source := "implementation against itself: inline handlers against Python/codecs.c, unicodeobject.c:5252-5277"
    status := .proven, prop := ``Utf8StdIsCallback, thm := some ``utf8StdIsCallback_proven },
  { id := "unicodeobj-ascii-decode-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_DecodeASCII"]
    statement := "The replace, surrogateescape and ignore handlers written out inside the ASCII decoder and its fast paths give what the generic handler path gives, for every handler, and the kind of the result is canonical."
    source := "implementation against itself: inline handlers against Python/codecs.c, unicodeobject.c:7504-7538"
    status := .proven, prop := ``AsciiDecodeSpec, thm := some ``asciiDecodeSpec_proven },
  { id := "unicodeobj-writer-decode-any-handler", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUTF8Writer"]
    statement := "_PyUnicode_DecodeUTF8Writer, with any handler, adds what the UTF-8 decoder behind bytes.decode gives (the stateful one when consumed is passed), and a success keeps the capacity what the text needs when it was so before. When the decoder raises, it returns the same exception and does not put writer->pos back. Either way the writer ends with the old text followed by exactly what the loop of unicode_decode_utf8_impl, run on the whole input without the ASCII fast path, had written when it stopped (for b'a\\xff' with the strict handler on a new writer the a stays). Followed by the put back of pos that PyUnicodeWriter_WriteUTF8 and PyUnicodeWriter_DecodeUTF8Stateful do, it is decodeWriterX, the model unicodeobj-writer-decode-stateful-any-handler is built on, where none of the text is kept."
    source := "implementation against itself: the writer entry against unicode_decode_utf8_impl; Objects/unicodeobject.c:5404-5441, 5302-5305; Objects/unicode_writer.c:504-508, 526-531"
    status := .proven, prop := ``WriterDecodeRawX, thm := some ``writerDecodeRawX_proven
    notes := "The earlier statement credited this function with keeping none of the text on failure. That is done by its two public callers; unicodeobj-writer-decode-stateful-any-handler states it for PyUnicodeWriter_DecodeUTF8Stateful." },
  { id := "unicodeobj-writer-decode-stateful-any-handler", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_DecodeUTF8Stateful"]
    statement := "PyUnicodeWriter_DecodeUTF8Stateful, for any size and handler, adds the text of the decoder and gives the count of bytes it got through, and on a failure gives the decoder's exception and keeps none of the text. That *consumed is written, also with 0 on a failure, is a definition in this model; unicodeobj-writer-decode-stateful-out has it as memory."
    source := "Doc/c-api/unicode.rst: PyUnicodeWriter_DecodeUTF8Stateful"
    status := .proven, prop := ``WriterDecodeStatefulX, thm := some ``writerDecodeStatefulX_proven },
  { id := "unicodeobj-writer-decode-stateful-out", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_DecodeUTF8Stateful", "_PyUnicode_DecodeUTF8Writer", "unicode_decode_utf8_impl"]
    statement := "PyUnicodeWriter_DecodeUTF8Stateful(writer, string, length, errors, consumed), for every writer, string, length (negative: up to the first NUL), error handler and consumed, NULL or pointing to any value. It passes the bytes, the handler and consumed to _PyUnicode_DecodeUTF8Writer, whatever that does: a success is returned as it is; on a failure, a MemoryError included, writer->pos is what it was before the call, *consumed is 0 unless consumed is NULL, and the exception goes out. With the real decoder: when the one behind bytes.decode, the stateful one if consumed is not NULL, gives a text and has got through n bytes, the writer holds its old text and that one, and *consumed is n, which the loop wrote at its end; when it raises, the exception is the same, the writer holds its old text, and *consumed is 0, whatever it was before. ASCII bytes are written as they are and all consumed. NULL is never written to."
    source := "Doc/c-api/unicode.rst: PyUnicodeWriter_DecodeUTF8Stateful; Objects/unicode_writer.c:514-537; Objects/unicodeobject.c:5186-5306, :5403-5441", status := .proven
    prop := ``StatefulHolds, thm := some ``statefulHolds_proven
    notes := "ObjectStateful.lean. *consumed and pos are memory: a value before the call, written only where the C code writes. The buffer keeps the characters past pos after a failure. Not in the second part: the MemoryError of Prepare (unicodeobject.c:5417-5419) and of the writes in the loop; the first part covers them. A failed call can also leave a wider buffer (unicodeobj-writer-rollback-noncanonical, refuted), so only the text is claimed. Hypotheses: pos is inside what was written, a type invariant; the fuel is above the number of bytes, and a custom handler that never ends runs out of it on both sides. Wrong functions refuted: *consumed left alone on a failure, pos not put back, consumed never written, NULL written to, always the whole length, the count added to the earlier value, the exception lost. Difftest: unicodeobj_diff.py, UO_SLICE=codec (codec_utf8_writer: NULL or random earlier values, sizes, custom handlers, text written after the call)." },
  { id := "unicodeobj-writer-decode-internal-out", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_DecodeUTF8Writer"]
    statement := "_PyUnicode_DecodeUTF8Writer(writer, s, size, handler, errors, consumed), for every writer, bytes, error handler and consumed, NULL or pointing to any value. The writer ends with its old text and what the plain loop over the whole input has written when it stops, and the characters before the old pos are as they were. When the decoder behind bytes.decode (the stateful one if consumed is not NULL) gives a text and has got through n bytes, that text is what was written, the result is a success and *consumed is n, 0 for no bytes. When it raises, that exception goes out, writer->pos stays after what was written, and *consumed keeps the value it had before the call. NULL is never written to."
    source := "Objects/unicodeobject.c:5404-5441, :5186-5306 (End writes *consumed, onError does not)", status := .proven
    prop := ``WriterOutHolds, thm := some ``writerOutHolds_proven
    notes := "ObjectStateful.lean, where decodeC_raw connects this mirror to the one of unicodeobj-writer-decode-any-handler, which has the kind of the buffer. Hypotheses: pos is inside what was written, a type invariant; the fuel is above the number of bytes. Limit: Prepare (:5417-5419) and the writes in the loop do not run out of memory. No Python call gives *consumed after a failure of this internal function: its two callers are difftested with a value before the call (unicodeobj_diff.py, UO_SLICE=codec, codec_utf8_writer), and that the failure path does not write it is read from :5302-5305. Wrong functions refuted: *consumed 0 on a failure, pos put back on a failure, *consumed not written for no bytes, always the whole length, the old text overwritten." },
  { id := "unicodeobj-decode-utf8-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_decode_utf8", "PyUnicode_DecodeUTF8Stateful", "PyUnicode_DecodeUTF8"]
    statement := "The empty, one byte and ASCII fast paths and the guess of maxchr from the first byte change nothing: the result is what the plain loop gives, for every handler, and its kind is canonical."
    source := "implementation against itself: fast paths against the loop; invariant: _PyUnicode_CheckConsistency"
    status := .proven, prop := ``DecodeUtf8Spec, thm := some ``decodeUtf8Spec_proven },
  { id := "unicodeobj-join-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_JoinArray"]
    statement := "sep.join(items) is the items with the separator between them, of the canonical kind, for every list of strings that fits; one exact str is returned itself, and one item of a subclass ignores the separator."
    source := "Doc/library/stdtypes.rst: str.join; invariant: _PyUnicode_CheckConsistency"
    status := .proven, prop := ``JoinSpec, thm := some ``joinSpec_proven },
  { id := "unicodeobj-join-errors", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_JoinArray"]
    statement := "With two or more items the separator is checked first, the first item that is not a str is named by its index, and a result too long for Py_ssize_t raises OverflowError."
    source := "invariant: no wraparound; unicodeobject.c:10085-10133"
    status := .proven, prop := ``JoinErrors, thm := some ``joinErrors_proven },
  { id := "unicodeobj-join-sequence", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Join"]
    statement := "An iterator gives what a list of its items gives; when next raises, a StopIteration or subclass ends the iteration (join of the items before it) and any other exception is raised as it is, a TypeError included; a TypeError or subclass from __iter__ becomes 'can only join an iterable', and any other exception from __iter__ is kept."
    source := "implementation against itself: list against iterator; Objects/abstract.c:2103-2129; Objects/listobject.c:1337-1348"
    status := .proven, prop := ``JoinSequence, thm := some ``joinSequence_proven },
  { id := "unicodeobj-join-memcpy-safe", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_JoinArray"]
    statement := "When join takes the memcpy path, the separator and every item have the byte width of the result."
    source := "invariant: the memcpy of kind * len bytes at unicodeobject.c:10164-10174"
    status := .proven, prop := ``JoinMemcpySafe, thm := some ``joinMemcpySafe_proven },
  { id := "unicodeobj-intern-start-world", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "The interning tables at the start of a program satisfy the invariant the interning theorems assume."
    source := "invariant of the interned tables: it holds at the start"
    status := .proven, prop := ``StartWorldOK, thm := some ``startWorldOK_proven },
  { id := "unicodeobj-intern-scripts-keep-invariant", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "From the start of a program, through any script of new objects and interning calls, the tables satisfy that invariant."
    source := "invariant of the interned tables: it holds at every reachable state"
    status := .proven, prop := ``ScriptsKeepWOK, thm := some ``scriptsKeepWOK_proven },
  { id := "unicodeobj-intern-canonical", pyFile := "Objects/unicodeobject.c"
    pyFns := ["intern_common"]
    statement := "For every two exact strings of equal text, in any state, the second intern returns the object of the first. Objects are compared by id."
    source := "Doc/library/sys.rst: sys.intern; invariant of the interned tables"
    status := .proven, prop := ``InternCanonical, thm := some ``internCanonical_proven },
  { id := "unicodeobj-intern-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["intern_common", "immortalize_interned"]
    statement := "Interning keeps the tables consistent and every object's text, returns an object of the same text, leaves non-str objects and instances of subclasses alone, and gives an interned result for an exact str, not mortal if immortality was asked for."
    source := "invariant of the interned tables; unicodeobject.c:14306-14310"
    status := .proven, prop := ``InternSpec, thm := some ``internSpec_proven },
  { id := "unicodeobj-intern-idempotent", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Interning what interning returned changes nothing."
    source := "invariant: idempotence"
    status := .proven, prop := ``InternIdempotent, thm := some ``internIdempotent_proven },
  { id := "unicodeobj-intern-mortality", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_InternMortal", "_PyUnicode_InternImmortal", "PyUnicode_InternInPlace", "PyUnicode_InternImmortal"]
    statement := "PyUnicode_InternInPlace makes a new interned string mortal and leaves what the dict holds, PyUnicode_InternImmortal makes it immortal and promotes what the dict holds."
    source := "implementation against itself: the two entry points; InternalDocs/string_interning.md"
    status := .proven, prop := ``InternMortality, thm := some ``internMortality_proven },
  { id := "unicodeobj-intern-from-string", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_InternFromString"]
    statement := "PyUnicode_InternFromString raises what the strict decode raises, and otherwise gives an interned string of the decoded text, the same object each time."
    source := "implementation against itself: the C string path against intern_common"
    status := .proven, prop := ``InternFromStringSpec, thm := some ``internFromStringSpec_proven },
  { id := "unicodeobj-unicode-char-spec", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_char"]
    statement := "unicode_char gives the character in its canonical kind for every code point, and SystemError for every Py_UCS4 above U+10FFFF."
    source := "unicodeobject.c:1838-1841; invariant: the maximum character of a str"
    status := .proven, prop := ``UnicodeCharSpec, thm := some ``unicodeCharSpec_proven },
  { id := "unicodeobj-iter-drains", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicodeiter_next", "unicode_ascii_iter_next", "unicode_char", "unicode_iter"]
    statement := "list(iter(s)) is the characters of s, each a one-character string of the canonical kind, for both iterator types and for a subclass of str, and the iterator ends."
    source := "invariant: iteration over a str; Doc/library/stdtypes.rst"
    status := .proven, prop := ``IterDrains, thm := some ``iterDrains_proven },
  { id := "unicodeobj-iter-ascii-twin", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_ascii_iter_next"]
    statement := "The ASCII iterator and the general one give the same item and the same state on ASCII strings, at every state."
    source := "implementation against itself: fast path against general path"
    status := .proven, prop := ``AsciiIterTwin, thm := some ``asciiIterTwin_proven },
  { id := "unicodeobj-iter-hint-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicodeiter_len"]
    statement := "__length_hint__ is the number of items still to come, after any script of next and __setstate__, including past the end."
    source := "invariant: the length hint of a str iterator is exact"
    status := .proven, prop := ``IterHintExact, thm := some ``iterHintExact_proven },
  { id := "unicodeobj-iter-setstate", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicodeiter_setstate"]
    statement := "__setstate__ moves to where s[v:] starts, for every Py_ssize_t, leaves an exhausted iterator exhausted, and raises OverflowError or TypeError otherwise, for an exhausted iterator too."
    source := "invariant: the clamp at unicodeobject.c:14718-14723"
    status := .proven, prop := ``IterSetstateSpec, thm := some ``iterSetstateSpec_proven },
  { id := "unicodeobj-iter-reduce-round-trip", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicodeiter_reduce"]
    statement := "Rebuilding from __reduce__ gives the items the iterator has left after the lookup of iter, whatever that lookup does to the iterator, and a failed lookup raises."
    source := "invariant: pickle round trip; issue 101765, reading the iterator after the lookup"
    status := .proven, prop := ``IterReduceRoundTrip, thm := some ``iterReduceRoundTrip_proven },
  { id := "unicodeobj-fromformat-no-negative-copy", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "No format and no arguments of the right types reach a copy with a negative count."
    source := "invariant: no crash; assert(0 <= how_many) at unicodeobject.c:1393"
    status := .refuted, prop := ``FromFormatNoNegativeCopy, thm := some ``fromFormatNoNegativeCopy_refuted
    bug := some "unicodeobj-fromformat-negative-precision" },
  { id := "unicodeobj-fromformat-negative-star-omitted", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "A negative '*' precision is an omitted precision, as in C, for every conversion."
    source := "implementation against itself: %d against %s; C11 7.21.6.1"
    status := .refuted, prop := ``FromFormatNegativeStarOmitted, thm := some ``fromFormatNegativeStarOmitted_refuted
    bug := some "unicodeobj-fromformat-negative-precision" },
  { id := "unicodeobj-fromformat-int-star-omitted", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "The integer conversions read a negative '*' precision as omitted, with any flags, width and size."
    source := "implementation against itself: the sentinel -2 against -1; C11 7.21.6.1"
    status := .proven, prop := ``FromFormatIntStarOmitted, thm := some ``fromFormatIntStarOmitted_proven },
  { id := "unicodeobj-fromformat-write-str-negative-copy", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "unicode_fromformat_write_str does the bad copy exactly when the precision is below -1, for every string, width and flag."
    source := "invariant: no crash"
    status := .proven, prop := ``WriteStrNegativeCopy, thm := some ``writeStrNegativeCopy_proven },
  { id := "unicodeobj-fromformat-parser-precision-range", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "The parser gives a precision of -1 or more, or the sentinel -2 of a negative '*': digits and a bare '.' cannot produce a precision below -1."
    source := "invariant: the range of a parsed precision"
    status := .proven, prop := ``ParserPrecisionRange, thm := some ``parserPrecisionRange_proven },
  { id := "unicodeobj-fromformat-canonical", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Every str PyUnicode_FromFormat returns has the canonical kind, for every format and all arguments, including when a precision makes the text narrower than the string it came from."
    source := "invariant: _PyUnicode_CheckConsistency"
    status := .proven, prop := ``FromFormatCanonical, thm := some ``fromFormatCanonical_proven },
  { id := "unicodeobj-fromformat-v-twins", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "%V is %U when it has an object, and %s or %ls when it does not, with any flags, width and precision."
    source := "implementation against itself; Doc/c-api/unicode.rst"
    status := .proven, prop := ``FromFormatVTwins, thm := some ``fromFormatVTwins_proven },
  { id := "unicodeobj-fromformat-int-matches-percent", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "PyUnicode_FromFormat and Python's % lay an integer out the same way, for every value of the C type, every width and precision, and the flags - and 0 in any combination."
    source := "implementation against itself: two layouts of an integer"
    status := .proven, prop := ``IntMatchesPercent, thm := some ``intMatchesPercent_proven },
  { id := "unicodeobj-fromformat-escape", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "Doubling the % of an ASCII string and formatting it with no arguments gives the string back, with the canonical kind."
    source := "invariant: round trip through %%"
    status := .proven, prop := ``FromFormatEscape, thm := some ``fromFormatEscape_proven },
  { id := "unicodeobj-writer-format-appends", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicodeWriter_Format", "_PyUnicodeWriter_FormatV"]
    statement := "PyUnicodeWriter_Format is PyUnicode_FromFormat appended to what the writer holds: same exception, same text, for every writer, or no text on failure."
    source := "implementation against itself: the writer path against the object path"
    status := .proven, prop := ``WriterFormatAppends, thm := some ``writerFormatAppends_proven },
  { id := "unicodeobj-writer-format-unobservable", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "After a failed PyUnicodeWriter_Format, Finish behaves as if it had not been called."
    source := "Doc/c-api/unicode.rst: On error, set an exception, leave the writer unchanged"
    status := .refuted, prop := ``WriterFormatUnobservable, thm := some ``writerFormatUnobservable_refuted
    bug := some "unicodeobj-writer-rollback-noncanonical" },
  { id := "unicodeobj-writer-text", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_WriteStr", "PyUnicodeWriter_WriteRepr", "PyUnicodeWriter_WriteASCII", "PyUnicodeWriter_WriteWideChar", "find_maxchar_surrogates", "PyUnicodeWriter_WriteUTF8", "PyUnicodeWriter_WriteSubstring"]
    statement := "For every script of writer operations, the text is what the successful ones wrote, in order: WriteStr is str(), WriteRepr is repr(), a decode is bytes.decode, WriteSubstring of a non-str raises TypeError('expect str, not T') with T the type's fully qualified name (%T), each raises what they raise, and a failed operation leaves no characters."
    source := "implementation against itself: the exact-str and exact-int fast paths and the writer's decoder against the object-level functions; Doc/c-api/unicode.rst; unicode_writer.c:393-411"
    status := .proven, prop := ``WriterText, thm := some ``writerText_proven
    notes := "%T in PyUnicodeWriter_WriteSubstring (unicode_writer.c:396-398) is PyType_GetFullyQualifiedName (Objects/typeobject.c:1693-1724): __qualname__, after __module__ and a dot unless the module is builtins or __main__, uncut (GObj.fqName, TpN.full). Wrong namings rejected in WriterTpWrong (text_rejects, writerText_firstReading_false, writerTextBy_iff): tp_name (what the model said before 2026-12-22), the module always printed, and __name__ in place of __qualname__; witnesses, on 3.15.2 through ctypes, an instance of class C of module pf_mod ('expect str, not pf_mod.C') and of class Num with qualname Outer.Num in __main__ ('expect str, not Outer.Num'). Difftest slice format (fmt_writer): sub of objects of the PO_MODN classes. Seeds 35, 36, 37 x 17000 of slices codec, l1cm, cmtr, text, format and scc: 100% each; a full run of every slice (seed 38): 100%." },
  { id := "unicodeobj-writer-consumed", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "PyUnicodeWriter_DecodeUTF8Stateful writes the text and reports the *consumed of PyUnicode_DecodeUTF8Stateful, for every built-in handler."
    source := "implementation against itself: the writer path against the stateful decoder; Doc/c-api/unicode.rst"
    status := .proven, prop := ``WriterConsumed, thm := some ``writerConsumed_proven },
  { id := "unicodeobj-writer-finish-one-byte", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Result"]
    statement := "A one-byte buffer holding at most one character finishes with the canonical kind, whatever the writer has been through."
    source := "invariant: _PyUnicode_CheckConsistency; the LATIN1 singleton of _PyUnicode_Result"
    status := .proven, prop := ``WriterFinishOneByte, thm := some ``writerFinishOneByte_proven },
  { id := "unicodeobj-writer-consumed-failure", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "When the stateful decoder raises, PyUnicodeWriter_DecodeUTF8Stateful raises the same exception, keeps no text, and sets *consumed to 0, for every built-in handler."
    source := "implementation against itself: the writer path against the stateful decoder; unicode_writer.c:530-535"
    status := .proven, prop := ``WriterConsumedFailure, thm := some ``writerConsumedFailure_proven },
  { id := "unicodeobj-writer-cap-value", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "writer->maxchar stays the limit of a kind through every operation, failed ones included."
    source := "invariant: _PyUnicodeWriter_Update"
    status := .proven, prop := ``WriterCapValue, thm := some ``writerCapValue_proven },
  { id := "unicodeobj-writer-finish-canonical", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_Finish", "_PyUnicode_Result"]
    statement := "Unless a decode fails, the str that PyUnicodeWriter_Finish returns has the canonical kind, for every script from any PyUnicodeWriter_Create."
    source := "invariant: _PyUnicode_CheckConsistency"
    status := .proven, prop := ``WriterFinishCanonical, thm := some ``writerFinishCanonical_proven },
  { id := "unicodeobj-writer-always-canonical", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "The str that PyUnicodeWriter_Finish returns has the canonical kind for every script, failed decodes included."
    source := "invariant: _PyUnicode_CheckConsistency"
    status := .refuted, prop := ``WriterAlwaysCanonical, thm := some ``writerAlwaysCanonical_refuted
    bug := some "unicodeobj-writer-rollback-noncanonical" },
  { id := "unicodeobj-writer-failure-keeps-state", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "An operation other than a decode leaves the writer unchanged when it fails."
    source := "Doc/c-api/unicode.rst: On error, set an exception, leave the writer unchanged"
    status := .proven, prop := ``WriterFailureKeepsState, thm := some ``writerFailureKeepsState_proven },
  { id := "unicodeobj-writer-failure-unobservable", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "After any failed operation, Finish and every later write behave as if it had not been made."
    source := "Doc/c-api/unicode.rst: On error, set an exception, leave the writer unchanged"
    status := .refuted, prop := ``WriterFailureUnobservable, thm := some ``writerFailureUnobservable_refuted
    bug := some "unicodeobj-writer-rollback-noncanonical" },
  { id := "unicodeobj-writer-paths-agree", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_WriteChar", "_PyUnicodeWriter_WriteChar", "PyUnicodeWriter_WriteUCS4"]
    statement := "WriteStr, WriteUCS4, WriteWideChar, WriteSubstring of all of it, WriteChar for each character, and WriteUTF8 or DecodeUTF8Stateful of its encoding leave the same writer, from every writer."
    source := "implementation against itself: six ways to write one string"
    status := .proven, prop := ``WriterPathsAgree, thm := some ``writerPathsAgree_proven },
  { id := "unicodeobj-writer-substring-slice", pyFile := "Objects/unicode_writer.c"
    pyFns := ["PyUnicodeWriter_WriteSubstring", "_PyUnicodeWriter_WriteSubstring"]
    statement := "WriteSubstring(s, a, b) is WriteStr(s[a:b]) for every in-range slice and every writer, whichever way the kind check goes."
    source := "implementation against itself: the scan skipped when the whole string's kind fits"
    status := .proven, prop := ``WriterSubstringIsSlice, thm := some ``writerSubstringIsSlice_proven },
  { id := "unicodeobj-object-isascii-kind", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "PyUnicode_IS_ASCII, a flag of the representation, holds exactly when every character is below 128."
    source := "invariant: PEP 393 canonical kind"
    status := .proven, prop := ``IsAsciiKind, thm := some ``isAsciiKind_proven },
  { id := "unicodeobj-object-concat-kind", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "str + str allocates the canonical kind of the result, from the operands' kinds alone."
    source := "invariant: PEP 393 canonical kind (_PyUnicode_CheckConsistency)"
    status := .proven, prop := ``ConcatKind, thm := some ``concatKind_proven },
  { id := "unicodeobj-object-slice-kind", pyFile := "Objects/unicodeobject.c"
    pyFns := ["kind_maxchar_limit"]
    statement := "An extended slice allocates the canonical kind of its result, despite the early break of its max_char loop."
    source := "invariant: PEP 393 canonical kind (_PyUnicode_CheckConsistency)"
    status := .proven, prop := ``SliceKind, thm := some ``sliceKind_proven },
  { id := "unicodeobj-object-repeat-length", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "s * n has n * len(s) characters, and OverflowError is raised exactly when that exceeds PY_SSIZE_T_MAX."
    source := "invariant: no silent wraparound"
    status := .proven, prop := ``RepeatLength, thm := some ``repeatLength_proven },
  { id := "unicodeobj-object-compare-order", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "unicode_compare is antisymmetric and is 0 exactly on equal strings."
    source := "invariant: total order on code points"
    status := .proven, prop := ``CompareOrder, thm := some ``compareOrder_proven
    notes := "The twelve kind pairs and memcmp paths are modelled by their result; difftested through ==, < and sorted." }
]

end PyLean.UnicodeObj
