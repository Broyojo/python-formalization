import PyLean.Registry
import PyLean.UnicodeObj.CapiNewProps2

/-! Registry entries for the `str` constructor, copy and resize C API (`CapiNew`,
Objects/unicodeobject.c, difftest `difftest/unicodeobj_capi_diff.py`, slice `capi`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.CapiNew

def capiNewEntries : List Entry := [
  { id := "unicodeobj-capi-new-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_New"]
    statement := "PyUnicode_New(size, maxchar), for every Py_ssize_t size, every Py_UCS4 maxchar and both outcomes of PyObject_Malloc: size 0 gives the empty singleton whatever maxchar is; then SystemError('invalid maximum character passed to PyUnicode_New') for maxchar > 0x10FFFF, checked before the size; then SystemError('Negative size passed to PyUnicode_New'); then a new string of the kind chosen at the boundaries 128/256/65536 (ASCII, Latin-1, UCS-2, UCS-4) with its NUL terminator, exactly when struct_size + (size + 1) * char_size fits in Py_ssize_t (struct 40 for ASCII, else 56) and the allocation succeeds, else MemoryError."
    source := "PyUnicode_New docs (maxchar rounded to 127, 255, 65535, 1114111; NULL with an exception on error); unicodeobject.c:1278-1371"
    status := .proven, prop := ``NewExact, thm := some ``newExact_proven
    notes := "No hypothesis. The characters of a new string are uninitialized in a release build and not modelled. Difftest capi_new (ctypes, c_ssize_t/c_uint32, the result read in memory: kind, ascii flag, length, NUL): maxchar 0, 0x7F/0x80, 0xFF/0x100, 0xFFFF/0x10000, 0xD800, 0x10FFFF/0x110000, 2**31, 2**32 - 1 and random; sizes 0, small, negative, -2**63, the limit of each kind and its neighbours, sys.maxsize (sizes of 2**48 or more stand for a failing allocator). Wrong functions rejected on 3.15.2: size checked before maxchar (PyUnicode_New(-1, 0x110000) is the maxchar SystemError), maxchar checked before size 0 (PyUnicode_New(0, 0x110000) is ''), ASCII up to 128 inclusive (PyUnicode_New(1, 128) is Latin-1), UCS-4 limit off by one ((PY_SSIZE_T_MAX - 56) // 4 is MemoryError)." },
  { id := "unicodeobj-capi-fromstringandsize-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromStringAndSize"]
    statement := "PyUnicode_FromStringAndSize(u, size), for every buffer or NULL and every Py_ssize_t size: SystemError('Negative size passed to PyUnicode_FromStringAndSize') for size < 0, checked before NULL; a buffer gives the strict UTF-8 decoding (utf8DecodeX, errors NULL) of exactly its first size bytes in the canonical kind of the text, or the decoder's UnicodeDecodeError; NULL gives '' for size 0 and SystemError('NULL string with positive size with NULL passed to PyUnicode_FromStringAndSize') for size > 0."
    source := "PyUnicode_FromStringAndSize docs (UTF-8; SystemError for size < 0 and for NULL with size > 0); unicodeobject.c:2024-2040"
    status := .proven, prop := ``FromStringAndSizeExact, thm := some ``fromStringAndSizeExact_proven
    notes := "size < fuel is the model's loop budget. Difftest capi_fsas: buffers longer than size with NUL and invalid UTF-8 (lone continuation bytes, C0/C1, E0/ED/F0/F4/F5/FF leads, truncated sequences, surrogates), NULL with sizes 0, 1, 5, -1, -2**63, sys.maxsize. Wrong functions rejected on 3.15.2: NULL tested before the sign ((NULL, -1) gives the negative-size message), NULL with size 0 refused ((NULL, 0) is ''), the whole buffer decoded ((b'a\\xff', 1) is 'a')." },
  { id := "unicodeobj-capi-fromstring-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromString"]
    statement := "PyUnicode_FromString(u), for every NUL-terminated buffer of at most PY_SSIZE_T_MAX bytes: the strict UTF-8 decoding of the bytes before the first NUL (strlen), in the canonical kind, or the decoder's UnicodeDecodeError; bytes after the NUL are not read and the OverflowError('input too long') branch is unreachable."
    source := "PyUnicode_FromString docs (a UTF-8 encoded null-terminated char buffer); unicodeobject.c:2043-2051"
    status := .proven, prop := ``FromStringExact, thm := some ``fromStringExact_proven
    notes := "Hypothesis: no object exceeds PY_SSIZE_T_MAX bytes; buf.length < fuel is the loop budget. Difftest capi_fs: buffers with NUL inside and invalid UTF-8 before and after it. Wrong functions rejected on 3.15.2: the whole buffer decoded or an embedded NUL refused (b'a\\0\\xff\\0' is 'a'), a lenient decoder (b'\\xff\\0' raises UnicodeDecodeError), the NUL included in the text (same case)." },
  { id := "unicodeobj-capi-fromucs2-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FromUCS2"]
    statement := "_PyUnicode_FromUCS2(u, size), for every array of Py_UCS2 units: the units themselves (surrogates included) in their canonical kind; one unit goes through unicode_char, two or more through ucs2lib_find_max_char and PyUnicode_New, whose MemoryError is the only refusal; the narrowing _PyUnicode_CONVERT_BYTES to Latin-1 loses nothing."
    source := "invariant: _PyUnicode_CheckConsistency (canonical kind); PyUnicode_FromKindAndData docs (transformed into the canonical representation); unicodeobject.c:2195-2218"
    status := .proven, prop := ``FromUCS2Exact, thm := some ``fromUCS2Exact_proven
    notes := "Hypothesis: the type invariant of Py_UCS2. A failure of PyObject_Malloc below PyUnicode_New's limit is not modelled (as in fromUCS1). Difftest capi_fkad with kind 2. Wrong functions rejected on 3.15.2: always UCS-2 ([0x41, 0x42] is ASCII), no narrowing to Latin-1 ([0xE9, 0x41] is Latin-1), always narrowed to Latin-1 ([0x100, 0x41] keeps 0x100 in UCS-2)." },
  { id := "unicodeobj-capi-fromucs4-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FromUCS4"]
    statement := "_PyUnicode_FromUCS4(u, size) in a release build, for every array of Py_UCS4 units: a single unit above U+10FFFF is refused by unicode_char/PyUnicode_New (SystemError('invalid maximum character passed to PyUnicode_New')); otherwise the units as they are, invalid ones included when there are two or more (gh-158445), in their canonical kind (UCS-4 once one is 0x10000 or more), or MemoryError."
    source := "PyUnicode_FromKindAndData docs (canonical representation; invalid UCS-4 is undefined behaviour); unicodeobject.c:2221-2267"
    status := .proven, prop := ``FromUCS4Exact, thm := some ``fromUCS4Exact_proven
    notes := "Hypothesis: the type invariant of Py_UCS4. The Py_DEBUG scan (:2234-2246) is not compiled in a release build. Malloc failure not modelled (as in fromUCS1). Difftest capi_fkad with kind 4, invalid units 0x110000, 0x110001, 0x7FFFFFFF, 0xFFFFFFFF alone and among others. Wrong functions rejected on 3.15.2: invalid units refused at any length ([0x110000, 0x41] is stored), invalid single unit accepted ([0x110000] is SystemError), always UCS-4 ([0x41, 0x42] is ASCII)." },
  { id := "unicodeobj-capi-fromkindanddata-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromKindAndData"]
    statement := "PyUnicode_FromKindAndData(kind, buffer, size), for every int kind, buffer and Py_ssize_t size: ValueError('size must be positive') for size < 0, checked before the kind; SystemError('invalid kind') for a kind other than 1, 2, 4; else the first size units stored in their canonical kind, except SystemError for a single UCS-4 unit above U+10FFFF (two or more are stored as they are), and MemoryError for two or more that do not fit."
    source := "PyUnicode_FromKindAndData docs (canonical representation; all characters must be in range, else undefined behaviour); unicodeobject.c:2334-2351"
    status := .proven, prop := ``FromKindAndDataExact, thm := some ``fromKindAndDataExact_proven
    notes := "Hypothesis: the units are those of the kind's C type. Difftest capi_fkad: kinds 1, 2, 4, 0, 3, 5, 8, -1, INT_MAX, INT_MIN; sizes -1, -2**63 and 0..len (the buffer is longer); units at every kind boundary, surrogates, invalid UCS-4. Wrong functions rejected on 3.15.2: kind checked before size (kind 0, size -1 is ValueError), kind 4 never narrowed ([0x41, 0x42] is ASCII), the whole buffer read (kind 1, [0x41, 0x42, 0x43], size 2 is 'AB')." },
  { id := "unicodeobj-capi-fromascii-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FromASCII"]
    statement := "_PyUnicode_FromASCII(buffer, size), for every buffer, Py_ssize_t size and both outcomes of PyObject_Malloc: size 1 gives the LATIN1 singleton of the byte; 0 the empty singleton; a negative size PyUnicode_New's SystemError; else a new ASCII-kind string holding the first size bytes unchecked, or MemoryError."
    source := "comment 'Internal function, doesn't check maximum character' (:2135); unicodeobject.c:2138-2154"
    status := .proven, prop := ``FromASCIIExact, thm := some ``fromASCIIExact_proven
    notes := "No hypothesis. Not exported: difftest capi_fascii reaches it through s[a:b] of an ASCII str (PyUnicode_Substring, :12408-12410), so only ASCII bytes and sizes >= 1 are tested. Wrong functions rejected on 3.15.2: a fresh string for one byte ('abc'[0:1] is the LATIN1 singleton), bytes copied from the buffer start ('abc'[1:3] is 'bc'), a kind other than ASCII (same case, ASCII)." },
  { id := "unicodeobj-capi-copy-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Copy"]
    statement := "_PyUnicode_Copy(unicode), for every object and both outcomes of PyObject_Malloc: a non-str gives PyErr_BadInternalCall (Objects/unicodeobject.c:2441); a str (exact or subclass, any stored kind) gives the empty singleton for '', else a new exact str (never the argument) of the same stored kind and units, or MemoryError."
    source := "invariant: a copy holds the same characters; unicodeobject.c:2435-2455"
    status := .proven, prop := ``CopyExact, thm := some ``copyExact_proven
    notes := "No hypothesis. Difftest capi_copy: exact strings of every stored kind (also wider than needed), modifiable or hashed, Python-held strings, subclass instances, int/None/bytes/list and classes with long names. Wrong functions rejected on 3.15.2: the argument returned (a raw string gives a new object), the kind canonicalized (a UCS-2 string holding 'AB' stays UCS-2), a new object for '' (the singleton), a subclass refused (a Latin-1 subclass instance is copied), int accepted (bad argument at line 2441)." },
  { id := "unicodeobj-capi-fromobject-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_FromObject"]
    statement := "PyUnicode_FromObject(obj), for every object and both outcomes of PyObject_Malloc: an exact str is returned itself; a subclass instance gives _PyUnicode_Copy's result (the empty singleton, a new exact str of the same kind and units, or MemoryError); anything else TypeError(\"Can't convert '<tp_name>' object to str implicitly\") with tp_name cut to whole UTF-8 characters within 100 bytes (%.100s, tpCutS)."
    source := "PyUnicode_FromObject docs (new strong reference for a true str, a copy for a subtype, TypeError otherwise); unicodeobject.c:3448-3464"
    status := .proven, prop := ``FromObjectExact, thm := some ``fromObjectExact_proven
    notes := "No hypothesis. Difftest capi_fobj: as capi_copy, with class names of 99 ASCII + a 2-byte, 98 + a 3-byte, 97 + a 4-byte character, 100, 101 and 300 bytes, and names of only multibyte characters. Wrong functions rejected on 3.15.2: an exact str copied (returned itself), a subclass instance returned itself (a new exact str), the type name uncut (a 99-byte ASCII name plus U+00E9 shows the 99 bytes only)." },
  { id := "unicodeobj-capi-copychars-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_copy_characters"]
    statement := "_copy_characters(to, to_start, from, from_start, how_many, check_maxchar), for every pair of strings, indices and both check modes: nothing for how_many 0; with the check, a copy between one-byte kinds into an ASCII string is refused, nothing written, when one of the first how_many units of from's data (from index 0, not from_start) is >= 128; a checked narrowing copy writes the units up to the first one above MAX_CHAR_VALUE(to) and then fails; otherwise the how_many units from from_start are written at to_start, each cast to to's unit type (memcpy, widening, unchecked narrowing)."
    source := "comment at :1431-1432 (all written characters pure ASCII); unicodeobject.c:1385-1525"
    status := .proven, prop := ``CopyCharsExact, thm := some ``copyCharsExact_proven
    notes := "Hypothesis: the units of from fit its kind's C type. The misplaced range of the ASCII check is refuted as unicodeobj-capi-copycharacters-keeps-kind. Difftest capi_cc (through PyUnicode_CopyCharacters, check on) and capi_resize (resize_copy, check off). Wrong functions rejected on 3.15.2: the ASCII check over from_start (copying index 1 of 'a\\xe9' into 'x' succeeds with 0xE9), no partial write on a refused narrowing (UCS-2 [0x41, 0x100, 0x42] into Latin-1 [0, 0, 0xE9] leaves [0x41, 0, 0xE9]), every narrowing refused (UCS-2 'A' into ASCII 'x' succeeds)." },
  { id := "unicodeobj-capi-fastcopy-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FastCopyCharacters"]
    statement := "_PyUnicode_FastCopyCharacters(to, to_start, from, from_start, how_many), for every pair of strings and indices: the how_many units of from from from_start are written at to_start, each cast to to's unit type, in every kind combination, with no check and no refusal."
    source := "invariant: the copy primitive every caller relies on; unicodeobject.c:1528-1533"
    status := .proven, prop := ``FastCopyExact, thm := some ``fastCopyExact_proven
    notes := "Hypothesis: the units of from fit its kind's C type. Not exported: difftest capi_resize reaches it through resize_copy (same kind). Wrong functions rejected on 3.15.2: nothing copied, copied from index 1, or one unit too many (a hashed ASCII [1, 2, 3] resized to 2 holds [1, 2] then NUL)." },
  { id := "unicodeobj-capi-copycharacters-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_CopyCharacters", "unicode_kind_name"]
    statement := "PyUnicode_CopyCharacters(to, to_start, from, from_start, how_many), for every pair of objects and Py_ssize_t arguments: PyErr_BadInternalCall (line 1543) for a non-str; IndexError('string index out of range') for from_start, then to_start, negative or past the end (size_t casts); SystemError('how_many cannot be negative'); how_many clamped to len(from) - from_start; SystemError('Cannot write <n> characters at <to_start> in a string of <len> characters'); 0 when there is nothing to copy; SystemError('Cannot modify a string currently used') for a to that is not modifiable; then _copy_characters with the check, whose refusal is SystemError('Cannot copy <kind> characters into a string of <kind> characters') with unicode_kind_name of both ('legacy ...' for a non-compact subclass instance), leaving what was written; else the count. to's units are given in every case."
    source := "PyUnicode_CopyCharacters docs (-1 and an exception on error, else the number of copied characters); unicodeobject.c:1536-1584, :1192-1226"
    status := .proven, prop := ``CopyCharactersExact, thm := some ``copyCharactersExact_proven
    notes := "Hypotheses: Py_ssize_t ranges of the indices and lengths, the units of from fit its kind's C type. Difftest capi_cc: to modifiable (a raw PyUnicode_New string with one reference, any stored kind) or not (hashed, Python-held, subclass), from of every flavour, indices 0..len, len + 1, -1, -2**63, sys.maxsize, how_many 0..8, -1, -2**63, sys.maxsize; to's memory read afterwards. Wrong functions rejected on 3.15.2: a signed compare of from_start (-1 is IndexError), how_many not clamped (sys.maxsize copies 2 of 2), modifiability tested before the indices (a shared to with to_start 5 is IndexError), kind names without 'legacy' (a UCS-2 subclass instance gives 'legacy UCS2')." },
  { id := "unicodeobj-capi-copycharacters-keeps-kind", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_CopyCharacters", "_copy_characters"]
    statement := "For every modifiable exact to and every from whose characters are within their kinds, a PyUnicode_CopyCharacters that succeeds leaves every character of to within PyUnicode_MAX_CHAR_VALUE(to)."
    source := "comment at :1431-1432; invariant: _PyUnicode_CheckConsistency (an ASCII str holds only code points < 128)"
    status := .refuted, prop := ``CopyCharactersKeepsKind, thm := some ``copyCharactersKeepsKind_refuted
    bug := some "unicodeobj-copycharacters-ascii-check-range"
    notes := "Copying index 1 of 'a\\xe9' into a one-character ASCII string returns 1 and stores U+00E9 under the ASCII flag: the check scans from_data[0:how_many] (:1434-1435)." },
  { id := "unicodeobj-capi-as-ucs4-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["as_ucs4"]
    statement := "as_ucs4(string, target, targetsize, copy_null), for every str, buffer or NULL, size, copy_null and outcome of PyMem_Malloc: with NULL a new buffer of len + copy_null code points, or MemoryError when PyMem_New would overflow (len + copy_null > PY_SSIZE_T_MAX / 4) or fails; with a buffer smaller than len + copy_null, SystemError('string is longer than the buffer') with only buffer[0] set to NUL when copy_null and the size is positive; else the code points widened, the NUL when copy_null, the rest of the buffer untouched."
    source := "PyUnicode_AsUCS4 / PyUnicode_AsUCS4Copy docs; unicodeobject.c:2506-2551"
    status := .proven, prop := ``AsUcs4Exact, thm := some ``asUcs4Exact_proven
    notes := "Hypothesis: the buffer holds targetsize code points (documented). Difftest capi_asucs4 / capi_asucs4copy. Wrong functions rejected on 3.15.2: the size compared with len only (size 2, copy_null 1, len 2 is SystemError with buffer[0] cleared), buffer[0] not cleared (same case), the NUL always written (copy_null 0 leaves buffer[2] as 0xAAAAAAAA)." },
  { id := "unicodeobj-capi-asucs4-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUCS4"]
    statement := "PyUnicode_AsUCS4(string, buffer, buflen, copy_null), for every str, buffer or NULL, Py_ssize_t buflen and copy_null: PyErr_BadInternalCall (line 2558) for NULL or a negative buflen, nothing written; else as_ucs4 on the caller's buffer: the code points (and the NUL when copy_null), or SystemError('string is longer than the buffer') when buflen < len + copy_null, with only buffer[0] cleared when copy_null."
    source := "PyUnicode_AsUCS4 docs (including a null character if copy_null; SystemError if buflen is too small; buffer returned on success); unicodeobject.c:2554-2562"
    status := .proven, prop := ``PyAsUcs4Exact, thm := some ``pyAsUcs4Exact_proven
    notes := "Hypothesis: the buffer holds buflen code points. Difftest capi_asucs4: strings of every flavour, buffers pre-filled with 0xAAAAAAAA of len - 1, len, len + 1, len + 2, len + 5 and 0..n, sizes n, below n, -1, -2**63, copy_null 0, 1, 2, -1, NULL. Wrong functions rejected on 3.15.2: a negative size accepted (-1 is bad argument at line 2558, nothing written), NULL allocating like AsUCS4Copy (bad argument at line 2558), size compared with len only (as as_ucs4)." },
  { id := "unicodeobj-capi-asucs4copy-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_AsUCS4Copy"]
    statement := "PyUnicode_AsUCS4Copy(string), for every str and outcome of PyMem_Malloc: a new buffer holding the code points followed by a NUL, or MemoryError when len + 1 code points overflow PyMem_New or the allocation fails."
    source := "PyUnicode_AsUCS4Copy docs (MemoryError on failure; always an extra null code point); unicodeobject.c:2565-2568"
    status := .proven, prop := ``AsUcs4CopyExact, thm := some ``asUcs4CopyExact_proven
    notes := "No hypothesis. Difftest capi_asucs4copy (buffer read, then PyMem_Free). Wrong functions rejected on 3.15.2: no NUL ([0x100, 0x41] gives [256, 65, 0]), UCS-2 units truncated (same), length without the NUL (same)." },
  { id := "unicodeobj-capi-unicode-resize-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_resize", "resize_copy", "_PyUnicode_ResizeCompact"]
    statement := "unicode_resize(p_unicode, length) with resize_copy and _PyUnicode_ResizeCompact, for every str (any stored kind, modifiable or not) and length >= 0 and both outcomes of the allocator: the same length changes nothing; 0 gives the empty singleton; otherwise MemoryError when length does not fit the string's own kind or the allocation fails, else a string of the same stored kind and length whose first min(length, len) characters are the old ones, resized in place when modifiable and a new object otherwise (the old one untouched)."
    source := "PyUnicode_Resize docs (resize in place or create a new string; content not checked); unicodeobject.c:1769-1807, :1059-1071, :1074-1133"
    status := .proven, prop := ``UnicodeResizeExact, thm := some ``unicodeResizeExact_proven
    notes := "Hypothesis: the units fit the kind's C type. Characters past the old length are uninitialized and not modelled; identity of a string resized in place is not modelled (realloc may move it). resize_inplace (:1806) is unreachable: a subclass instance, the only non-compact str, is never modifiable. Difftest capi_resize. Wrong functions rejected on 3.15.2: a shared string resized in place (a Python-held 'abc' resized to 1 gives a new object and the old one unchanged), the kind canonicalized (UCS-2 [0x41, 0x100] resized to 1 stays UCS-2), a fresh string for 0 (the empty singleton)." },
  { id := "unicodeobj-capi-resize-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Resize"]
    statement := "PyUnicode_Resize(p_unicode, length), for every pointer (NULL, pointing at NULL, at a non-str, at a str of any stored kind), every Py_ssize_t length and both outcomes of the allocator: PyErr_BadInternalCall at line 1814 for NULL, at line 1820 for *p NULL, a non-str or a negative length, *p_unicode untouched; else unicode_resize's result (resizeSpec)."
    source := "PyUnicode_Resize docs (0 and *unicode updated on success, -1 with *unicode untouched on error); unicodeobject.c:1810-1824"
    status := .proven, prop := ``PyResizeExact, thm := some ``pyResizeExact_proven
    notes := "Hypothesis: the units fit the kind's C type. Difftest capi_resize: NULL, pointer to NULL, int/None/bytes/list and named classes, raw modifiable strings of every stored kind, hashed ones, Python-held and subclass strings (checked unchanged after a copy); lengths 0, 1, 2, len - 1, len, len + 1, len + 5, random, -1, -2**63, the kind's limit and limit + 1, 2**48, 2**62, sys.maxsize. Wrong functions rejected on 3.15.2: a negative length passed to PyUnicode_New (-1 is bad argument at line 1820), the NULL pointer reported at line 1820 (it is 1814), a non-str resized (int is bad argument at line 1820)." }
]

end PyLean.UnicodeObj
