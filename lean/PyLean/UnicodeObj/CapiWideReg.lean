import PyLean.Registry
import PyLean.UnicodeObj.CapiWideUtf8

/-! Registry entries for the `wchar_t` and UTF-8 export functions of the `str` C API (`CapiWide`,
Objects/unicodeobject.c, difftest `difftest/unicodeobj_capi_diff.py`, slice `capiw`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CapiWide

def capiWideEntries : List Entry := [
  { id := "unicodeobj-capiw-fromwidechar-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromWideChar", "unicode_write_widechar"]
    statement := "PyUnicode_FromWideChar(u, size), for every wchar_t buffer or NULL, every Py_ssize_t size and both outcomes of PyObject_Malloc: NULL with size != 0 is PyErr_BadInternalCall (Objects/unicodeobject.c:1921), checked first; size < -1 is SystemError('Negative size passed to PyUnicode_New') (only -1 means wcslen); otherwise, of the units read (the first size, or those before the first 0 for -1): none gives ''; the first unit above U+10FFFF (every negative wchar_t among them) raises ValueError('character U+%x is not in range [U+0000; U+10ffff]') before any allocation; else the units themselves in their canonical kind (what PyUnicode_FromKindAndData(4, ...) gives for valid units), or MemoryError when the allocation fails (never for one Latin-1 unit, the static singleton)."
    source := "PyUnicode_FromWideChar docs (size -1 means wcslen; NULL on failure); unicodeobject.c:1913-1969 with unicode_write_widechar :1858-1910 and find_maxchar_surrogates :1601-1637"
    status := .proven, prop := ``FromWideCharExact, thm := some ``fromWideCharExact_proven
    notes := "Hypothesis (documented precondition): for size >= 0 the buffer holds size units. Scope: wchar_t is a signed 32-bit int (Linux, macOS), a unit is its Py_UCS4 value (the same 32 bits); the SIZEOF_WCHAR_T == 2 surrogate pairing and HAVE_NON_UNICODE_WCHAR_T_REPRESENTATION (Solaris) are not compiled. unicode_write_widechar is mirrored by writeWidechar (the _PyUnicode_CONVERT_BYTES narrowing, Include/internal/pycore_unicodeobject.h:43-60, or memcpy) and the theorem shows it loses nothing. Difftest slice capiw (capiw_fwc, c_int32 arrays): seeds 60, 61, 62 x 17000, 100%. Wrong functions rejected on 3.15.2: no range check, storing invalid units as FromKindAndData does ([0x41, 0x110000], 2 is ValueError 'character U+110000 ...'); every negative size as wcslen ([0x41, 0x42, 0], -2 is SystemError 'Negative size passed to PyUnicode_New'); NULL refused for size 0 ((NULL, 0) is ''); the wchar_t -1 compared signed as below 256 ([0xFFFFFFFF], 1 is ValueError 'character U+ffffffff ...'); the whole buffer read for -1 ([0x41, 0x42, 0, 0x43, 0], -1 is 'AB')." },
  { id := "unicodeobj-capiw-aswidechar-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsWideChar", "unicode_get_widechar_size", "unicode_copy_as_widechar"]
    statement := "PyUnicode_AsWideChar(unicode, w, size), for every object or NULL, every buffer or NULL and every Py_ssize_t size: NULL is PyErr_BadInternalCall (:3305) and a non-str TypeError('bad argument type for built-in operation'), both -1 with the buffer untouched; no buffer gives the length plus one, whatever size is; with a buffer, size > length writes the characters and their NUL and returns the length; otherwise exactly size characters are written, with no NUL, and size is returned; a negative size with a buffer, or a buffer smaller than what is written, is undefined behaviour."
    source := "PyUnicode_AsWideChar docs (at most size characters copied; NULL buffer: the size required including the NUL; may not be null-terminated); the comment at unicodeobject.c:3289-3296; :3297-3337, :3219-3240, :3242-3285"
    status := .proven, prop := ``AsWideCharExact, thm := some ``asWideCharExact_proven
    notes := "No hypothesis. Scope: four-byte wchar_t (unicode_get_widechar_size is the length; its non-BMP count :3228-3237 and the surrogate-pair copy :3266-3283 are SIZEOF_WCHAR_T == 2). The undefined cases are modelled as none and stated (see unicodeobj-capiw-aswidechar-defined). Difftest capiw_awc: strings of every stored kind (also wider than needed), subclass instances, other objects, NULL; buffers of 0..len+3 units pre-filled with 0x12345 and 0 <= size <= len(buffer); NULL buffer with sizes 0, -1, 5, -2**63, sys.maxsize. Wrong functions rejected on 3.15.2: a NUL when truncating ('abc', size 2 leaves [a, b, 0x12345, ...]); size + 1 written or len + 1 returned when the buffer is larger ('abc', size 4 returns 3 and writes [a, b, c, 0]); a NUL at size == length ('abc', size 3 writes no NUL); size read with a NULL buffer ('abc', NULL, -1 returns 4)." },
  { id := "unicodeobj-capiw-aswidechar-defined", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsWideChar", "unicode_copy_as_widechar"]
    statement := "For every str, every buffer and every size no larger than the buffer, PyUnicode_AsWideChar returns -1 with an exception or the number of units copied."
    source := "PyUnicode_AsWideChar docs: 'Return the number of wchar_t characters copied or -1 in case of an error'; PyUnicode_AsUCS4 refuses a negative targetsize (:2557-2560)"
    status := .refuted, prop := ``AsWideCharDefined, thm := some ``asWideCharDefined_refuted
    bug := some "unicodeobj-aswidechar-negative-size"
    notes := "Counterexample: 'abc', a buffer of 8 units, size -1: size > res is false, so res = size = -1 and unicode_copy_as_widechar runs for (; size--; ) from -1 (:3255), writing until it faults; PyUnicode_AsWideChar('abc', buf, -1) dies with SIGSEGV on 3.15.2 and on main." },
  { id := "unicodeobj-capiw-aswidecharstring-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsWideCharString"]
    statement := "PyUnicode_AsWideCharString(unicode, size), for every object or NULL, both size pointer states and both outcomes of PyMem_Malloc: NULL is PyErr_BadInternalCall (:3347), a non-str TypeError('bad argument type for built-in operation'); MemoryError when PyMem_New refuses length + 1 > PY_SSIZE_T_MAX / 4 units or the allocation fails; otherwise a buffer of the characters and a NUL, with *size set to the length when given; with size NULL, a string holding U+0000 is ValueError('embedded null character')."
    source := "PyUnicode_AsWideCharString docs (always ends with a NUL; with size NULL, ValueError if the string contains null characters); unicodeobject.c:3339-3383"
    status := .proven, prop := ``AsWideCharStringExact, thm := some ``asWideCharStringExact_proven
    notes := "No hypothesis. Scope: four-byte wchar_t. Difftest capiw_awcs: strings of every stored kind with U+0000 inside, subclass instances, other objects, NULL, size pointer or NULL. Wrong functions rejected on 3.15.2: the NUL check also with a size pointer ('a\\0b' with &size gives [97, 0, 98, 0] and 3); no NUL check without one ('a\\0b' with NULL is ValueError); the length counted with the NUL (size 3 for 'a\\0b'); NULL as BadArgument (line 3347 message)." },
  { id := "unicodeobj-capiw-wc-converter-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_WideCharString_Converter"]
    statement := "_PyUnicode_WideCharString_Converter(obj, p), for every argument and both outcomes of PyMem_Malloc: the cleanup call (obj NULL) frees *p, sets it to NULL and returns 1; a str sets *p to its characters and a NUL and returns Py_CLEANUP_SUPPORTED, or returns 0 with *p NULL and MemoryError or ValueError('embedded null character') for a string holding U+0000; anything else, None included, returns 0, leaves *p, and raises TypeError('argument must be str, not T') with T the tp_name cut to whole characters within 50 UTF-8 bytes."
    source := "invariant: the PyArg_Parse O& converter protocol (Py_CLEANUP_SUPPORTED, Include/modsupport.h:57; cleanup call with NULL); unicodeobject.c:3387-3407 with PyUnicode_AsWideCharString :3339-3383"
    status := .proven, prop := ``WcConverterExact, thm := some ``wcConverterExact_proven
    notes := "No hypothesis. Not difftested: the symbol is not exported on Linux and its only callers are Argument Clinic converters in Modules/_winapi.c (Windows); the pieces it calls (PyUnicode_AsWideCharString, %.50s of tp_name as tpCutS) are difftested in capiw_awcs and the capi/codec slices. Wrong functions excluded by the statement: None accepted (it is the TypeError naming NoneType); *p left alone on a failed conversion (set to NULL); the type name uncut or cut at 50 characters instead of 50 UTF-8 bytes; 1 returned instead of Py_CLEANUP_SUPPORTED." },
  { id := "unicodeobj-capiw-wc-opt-converter-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_WideCharString_Opt_Converter"]
    statement := "_PyUnicode_WideCharString_Opt_Converter(obj, p), for every argument: as _PyUnicode_WideCharString_Converter, except that None sets *p to NULL and returns 1, and the TypeError reads 'argument must be str or None, not T' (tp_name within 50 UTF-8 bytes)."
    source := "invariant: the PyArg_Parse O& converter protocol; unicodeobject.c:3409-3433"
    status := .proven, prop := ``WcOptConverterExact, thm := some ``wcOptConverterExact_proven
    notes := "No hypothesis. Not difftested, for the reason given for the plain converter (not exported on Linux; callers only in Modules/_winapi.c). Wrong functions excluded: None refused or converted; the plain converter's message; Py_CLEANUP_SUPPORTED returned for None." },
  { id := "unicodeobj-capiw-asutf8andsize-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUTF8AndSize", "unicode_ensure_utf8"]
    statement := "PyUnicode_AsUTF8AndSize(unicode, psize), for every object, every state of the UTF-8 cache and both psize states: a non-str is TypeError('bad argument type for built-in operation') with *psize = -1; a str with no surrogate gives Table 3-6 of each character (an ASCII string its own characters) and *psize its length, or MemoryError above PY_SSIZE_T_MAX / max_char_size characters for one that is not ASCII; a str with a surrogate gives UnicodeEncodeError('utf-8', s, p, e, 'surrogates not allowed'), p the first surrogate and e the end of its run, and *psize = -1, every time; and the result always equals PyUnicode_AsUTF8String(unicode)'s, bytes or exception."
    source := "PyUnicode_AsUTF8AndSize docs (UTF-8 cached in the object; *size -1 on error); implementation against itself: the cached path against PyUnicode_AsUTF8String; unicodeobject.c:4163-4185, :4149-4161, :118-127"
    status := .proven, prop := ``AsUtf8AndSizeExact, thm := some ``asUtf8AndSizeExact_proven
    notes := "No hypothesis. Scope: a str has its canonical kind (PyUnicode_IS_COMPACT_ASCII is the ASCII kind); the critical section of unicode_ensure_utf8 only matters in the free-threaded build. The cache (utf8CacheOf) is set only by a successful unicode_fill_utf8, so a failed call leaves none and the next one fails the same way. Difftest capiw_u8: canonical strings with surrogates (runs included) and U+0000, fresh or with the cache asked for first (PyUnicode_AsUTF8), other objects; the bytes at the pointer up to and including the NUL, *psize (also after a raise), and that a second call returns the same pointer. Wrong functions rejected on 3.15.2: *psize left alone on failure ('\\ud800' leaves -1, as does 5); the surrogate escaped or replaced (UnicodeEncodeError); a run reported as one character ('A\\ud800\\udc00' says 'characters in position 1-2'); *psize counting the NUL ('\\xe9' gives 2)." },
  { id := "unicodeobj-capiw-asutf8-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUTF8"]
    statement := "PyUnicode_AsUTF8(unicode), for every object and cache state, returns exactly what PyUnicode_AsUTF8String(unicode) returns (Table 3-6 of a str with no surrogate, or MemoryError; the strict UnicodeEncodeError at the first surrogate; TypeError for a non-str), and writes no size."
    source := "PyUnicode_AsUTF8 docs (as PyUnicode_AsUTF8AndSize without the size); implementation against itself; unicodeobject.c:4187-4191"
    status := .proven, prop := ``AsUtf8Exact, thm := some ``asUtf8Exact_proven
    notes := "No hypothesis. Difftest capiw_u8a. Wrong functions rejected on 3.15.2: a lenient encoding ('\\ud800A' is UnicodeEncodeError at position 0); always failing ('\\xe9' gives b'\\xc3\\xa9' and its NUL); a copy instead of the cache (the pointer equals the one PyUnicode_AsUTF8AndSize returns afterwards); a non-str accepted (int is TypeError)." },
  { id := "unicodeobj-capiw-asutf8nonul-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_AsUTF8NoNUL"]
    statement := "_PyUnicode_AsUTF8NoNUL(unicode), for every object and cache state: PyUnicode_AsUTF8String(unicode)'s result (its TypeError, MemoryError or UnicodeEncodeError pass through), except that bytes holding a NUL are refused with ValueError('embedded null character'); for a str with no surrogate (not refused for size) that is exactly when it holds U+0000."
    source := "invariant: strlen against the size (the function's purpose, a C string with no embedded NUL); unicodeobject.c:4193-4203"
    status := .proven, prop := ``AsUtf8NoNULExact, thm := some ``asUtf8NoNULExact_proven
    notes := "No hypothesis. Difftest capiw_nonul. Wrong functions rejected on 3.15.2: the NUL check before the encoding ('\\ud800\\0' is UnicodeEncodeError, not ValueError); no NUL check ('a\\0' is ValueError); a NUL found in a multi-byte sequence ('\\xe9' passes)." },
  { id := "unicodeobj-capiw-writeucs4-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicodeWriter_WriteUCS4"]
    statement := "PyUnicodeWriter_WriteUCS4(writer, str, size) in a release build, for every writer, array and Py_ssize_t size: a negative size is ValueError('size must be positive') with the writer unchanged; otherwise 0, and exactly the first size units appended, the buffer widened to the kind of their largest (nothing for size 0), which for units in range is what PyUnicodeWriter_WriteChar of each does; units above U+10FFFF are appended, not refused (gh-158445)."
    source := "PyUnicodeWriter_WriteUCS4 docs (size must be >= 0; ValueError otherwise); implementation against itself: WriteUCS4 against WriteChar; unicodeobject.c:2270-2330"
    status := .proven, prop := ``WriteUCS4Exact, thm := some ``writeUCS4Exact_proven
    notes := "Hypothesis: CapValue (the writer's capacity is the limit of a kind), kept by every operation (unicodeobj-writer-cap-value). The Py_DEBUG scan (:2287-2299, the #ifdef branch of :2287-2305) is not compiled in a release build. Difftest capiw_ucs4: WriteStr of a prefix of any kind, then WriteUCS4 with sizes -1, -2**63, 0 and 0..len, then Finish (kind and units). Wrong functions rejected on 3.15.2: the whole array written ([A, B, C], 2 gives 'AB'); a negative size as 0 or strlen (ValueError, prefix kept); the kind left narrow ('A' then [0x100], 1 gives UCS-2); an invalid unit refused ('A' then [0x110000, 'B'], 2 stores 0x110000)." }
]

end PyLean.UnicodeObj
