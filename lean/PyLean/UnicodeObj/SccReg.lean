import PyLean.Registry
import PyLean.UnicodeObj.SearchApiProps
import PyLean.UnicodeObj.CompareUtf8
import PyLean.UnicodeObj.ConcatFillProps

/-! Registry entries for the search, comparison and concatenation functions of
Objects/unicodeobject.c (difftest slice `scc`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.SrchApi PyLean.UnicodeObj.CmpApi PyLean.UnicodeObj.CatFill

def sccSearchEntries : List Entry := [
  { id := "unicodeobj-srch-any-find-slice-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["any_find_slice"]
    statement := "any_find_slice(s1, s2, start, end, direction), for every pair of strings, every start, end and direction and both outcomes of PyMem_New: with (a, b) the ADJUST_INDICES of start and end over len(s1), the result is -1 when s1[a:b] is shorter than s2, otherwise the first (direction > 0) or last occurrence of s2 in s1[a:b], counted from the start of s1, or -1; the kind dispatch (the kind1 < kind2 exit, findchar and its casts, unicode_askind, asciilib/ucs1lib/ucs2lib/ucs4lib reading their units) never changes it. The only other outcome is MemoryError (the -2 return), exactly when a narrower needle of length other than 1 fits the window and the widening allocation fails."
    source := "invariant: PEP 393 kind dispatch does not change a result; str.find docs (the ADJUST_INDICES reading, python/cpython#68431); unicodeobject.c:9563-9580, :9583-9663, :2462-2503, :1010-1037; Objects/stringlib/find.h:7-59"
    status := .proven, prop := ``AnyFindSliceExact, thm := some ``anyFindSliceExact_proven
    notes := "FASTSEARCH is modelled by its result (StrSearch.fastsearch). Difftest slice scc (scc_find, scc_capi_find): haystacks and needles of every kind pair (ASCII, Latin-1, UCS-2 with lone surrogates, astral), needles cut from the haystack, empty needles, start/end in {-sys.maxsize-1, -len-1, -len, -1, 0, len, len+1, sys.maxsize, ±2**63, ±2**64, 10**30} and __index__ objects that answer, raise or return a non-int." },
  { id := "unicodeobj-srch-find-impl-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_find_impl", "unicode_rfind_impl", "unicode_index_impl", "unicode_rindex_impl"]
    statement := "str.find and str.rfind (unicode_find_impl, unicode_rfind_impl) return the kind-free any_find_slice answer; str.index and str.rindex return it unless it is -1, which raises ValueError('substring not found'); all four raise MemoryError exactly when any_find_slice's widening allocation fails. For every pair of strings and every Py_ssize_t start and end."
    source := "str.find/rfind/index/rindex docs; unicodeobject.c:11695-11704, :11759-11771, :12808-12817, :12830-12842"
    status := .proven, prop := ``FindImplExact, thm := some ``findImplExact_proven
    notes := "Difftest slice scc (scc_find): through the clinic wrappers (non-str sub, start/end through _PyEval_SliceIndex with fallible __index__)." },
  { id := "unicodeobj-srch-count-impl-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_count_impl"]
    statement := "str.count (unicode_count_impl), for every pair of strings, every Py_ssize_t start and end and both outcomes of PyMem_New: 0 when the ADJUST_INDICES window is shorter than the needle; for the empty needle min(b - a + 1, PY_SSIZE_T_MAX); otherwise min(number of non-overlapping left-to-right occurrences in the window, PY_SSIZE_T_MAX); MemoryError exactly when a narrower needle (the empty one included) fits the window and the widening allocation fails. The kind1 < kind2 exit and the ucs1lib/ucs2lib/ucs4lib dispatch never change the count."
    source := "str.count docs; unicodeobject.c:11509-11574; Objects/stringlib/count.h:12-30"
    status := .proven, prop := ``CountImplExact, thm := some ``countImplExact_proven
    notes := "Difftest slice scc (scc_find with op count, scc_capi_find with api count)." },
  { id := "unicodeobj-srch-pyunicode-find-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Find"]
    statement := "PyUnicode_Find(str, substr, start, end, direction), for every pair of arguments: TypeError('must be str, not T') (T the fully qualified name that %T prints, uncut) for a first argument that is not a str, whatever the second; then the same for the second; for two strings the kind-free any_find_slice answer or its MemoryError."
    source := "C API docs (PyUnicode_Find: -2 on error); unicodeobject.c:9679-9689; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``PyUnicodeFindExact, thm := some ``pyUnicodeFindExact_proven
    notes := "Difftest slice scc (scc_capi_find through _testlimitedcapi.unicode_find): int, bytes, float and __index__ objects as either argument, directions 1, -1, 0, ±2, INT_MAX, INT_MIN. Scope: str subclasses are out of scope of Arg (they pass PyUnicode_Check and search like their str value). %T is PyType_GetFullyQualifiedName (Objects/typeobject.c:1693-1724, unicodeobject.c:3049-3073): __qualname__, after __module__ and a dot unless the module is builtins or __main__, uncut; Arg's classes carry __name__ (tp_name), __module__ and __qualname__ (TpN). Wrong namings rejected in TpWrong (find_rejects, findExact_firstReading_false): tp_name (what this entry said before 2026-12-22, review b746cf18), the module always printed, and __name__ in place of __qualname__; witnesses a class MeMod in module pf_mod.sub (3.15.2 says 'pf_mod.sub.MeMod') and a class MeIn with qualname Outer.MeIn in __main__ (3.15.2 says 'Outer.MeIn'). Difftest slices meth and scc: ME_MODN classes (a module, nested qualnames, builtins, long names cut in tp_name and not in %T) as separator, tailmatch argument and find/count argument. Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." },
  { id := "unicodeobj-srch-pyunicode-count-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Count"]
    statement := "PyUnicode_Count(str, substr, start, end), for every pair of arguments: TypeError('must be str, not T') (T the fully qualified name that %T prints, uncut) for the first argument, then the second; for two strings the unicode_count_impl answer (count of non-overlapping occurrences in the ADJUST_INDICES window, the empty needle counted b - a + 1 times) or its MemoryError."
    source := "C API docs (PyUnicode_Count); unicodeobject.c:9667-9676, :11509-11574"
    status := .proven, prop := ``PyUnicodeCountExact, thm := some ``pyUnicodeCountExact_proven
    notes := "Difftest slice scc (scc_capi_find through _testlimitedcapi.unicode_count). %T is PyType_GetFullyQualifiedName (Objects/typeobject.c:1693-1724, unicodeobject.c:3049-3073): __qualname__, after __module__ and a dot unless the module is builtins or __main__, uncut; Arg's classes carry __name__ (tp_name), __module__ and __qualname__ (TpN). Wrong namings rejected in TpWrong (count_rejects, countExact_firstReading_false): tp_name (what this entry said before 2026-12-22, review b746cf18), the module always printed, and __name__ in place of __qualname__; witnesses a class MeMod in module pf_mod.sub (3.15.2 says 'pf_mod.sub.MeMod') and a class MeIn with qualname Outer.MeIn in __main__ (3.15.2 says 'Outer.MeIn'). Difftest slices meth and scc: ME_MODN classes (a module, nested qualnames, builtins, long names cut in tp_name and not in %T) as separator, tailmatch argument and find/count argument. Seeds 31, 32, 33 x 17000 of slices meth, scc, percent, format, codecs, codec, rtx, jrs and srs: 100% each; a full run of every slice (seed 34): 100%." },
  { id := "unicodeobj-srch-anylib-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["anylib_find", "anylib_count"]
    statement := "anylib_find and anylib_count, for every kind 1, 2 or 4, every pair of buffers of that kind (each unit fits) and every pair of ASCII flags: the result is the kind-free STRINGLIB(find) / STRINGLIB(count) over the values, so neither the asciilib/ucs1lib choice nor the unit width changes it; any other kind is Py_UNREACHABLE()."
    source := "invariant: PEP 393 kind dispatch does not change a result; unicodeobject.c:10519-10534, :10537-10549"
    status := .proven, prop := ``AnylibExact, thm := some ``anylibExact_proven
    notes := "Their only callers are in replace() (unicodeobject.c:10648, :10687, :10711, :10762), not modelled here, so the difftest does not reach them." }
]

def sccCompareEntries : List Entry := [
  { id := "unicodeobj-cmp-unicode-compare-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_compare"]
    statement := "unicode_compare(str1, str2), for every pair of strings of every kind: the 1-byte memcmp, the 4-byte wmemcmp over signed wchar_t, the seven COMPARE loops and the length tie-break all give -1, 0 or 1 by code point (lexicographic, a proper prefix first)."
    source := "Python language reference (strings compare by code point); unicodeobject.c:10960-11073"
    status := .proven, prop := ``UnicodeCompareExact, thm := some ``unicodeCompareExact_proven
    notes := "Bytes modelled little-endian (dataBytes); memcmp over unsigned bytes, wmemcmp over signed 32-bit units. Difftest slice scc (scc_cmp api compare/rich, every kind pair, shared prefixes)." },
  { id := "unicodeobj-cmp-equal-priv-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_Equal"]
    statement := "_PyUnicode_Equal(str1, str2), for every pair of strings of every kind and every pair of identities: 1 exactly when the code points are equal; the identity shortcut and unicode_eq's length check, kind check and memcmp of len*kind bytes decide it."
    source := "invariant (str equality); unicodeobject.c:11077-11085; Objects/stringlib/eq.h:6-22"
    status := .proven, prop := ``EqualPrivExact, thm := some ``equalPrivExact_proven
    notes := "Difftest slice scc (scc_cmp api equalpriv, through ctypes)." },
  { id := "unicodeobj-cmp-pyunicode-equal-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Equal"]
    statement := "PyUnicode_Equal(a, b), for every pair of objects: TypeError('first argument must be str, not T') (T fully qualified) for a non-str first argument, then the same for the second; for two strings, subclasses included and their __eq__ never called, 1 exactly when the code points are equal."
    source := "C API docs (PyUnicode_Equal); unicodeobject.c:11089-11103"
    status := .proven, prop := ``PyUnicodeEqualExact, thm := some ``pyUnicodeEqualExact_proven
    notes := "Difftest slice scc (scc_cmp api equal, through _testlimitedcapi.unicode_equal; ints, bytes, None-free objects, classes with a 120-character name, str subclasses with lying __eq__)." },
  { id := "unicodeobj-cmp-pyunicode-compare-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Compare"]
    statement := "PyUnicode_Compare(left, right), for every pair of objects: two strings (subclasses included) give -1, 0 or 1 by code point, the identity shortcut included; anything else raises TypeError(\"Can't compare A and B\") with both type names cut to 100 bytes."
    source := "C API docs (PyUnicode_Compare); unicodeobject.c:11107-11121"
    status := .proven, prop := ``PyUnicodeCompareExact, thm := some ``pyUnicodeCompareExact_proven
    notes := "Difftest slice scc (scc_cmp api compare)." },
  { id := "unicodeobj-cmp-richcompare-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RichCompare"]
    statement := "PyUnicode_RichCompare(left, right, op), for every pair of objects and every int op: NotImplemented unless both are strings; for two strings and op in Py_LT..Py_GE, op applied to the order by code point (identity shortcut, unicode_eq for ==/!=, unicode_compare otherwise); for another op, TypeError('bad argument type for built-in operation') when left is right, Py_UNREACHABLE() otherwise."
    source := "Python language reference (str comparisons); unicodeobject.c:11263-11295; Include/object.h Py_RETURN_RICHCOMPARE"
    status := .proven, prop := ``RichCompareExact, thm := some ``richCompareExact_proven
    notes := "Difftest slice scc (scc_cmp api rich through _testlimitedcapi.unicode_richcompare and str.__lt__ etc. on subclasses; bad ops -1, 6, 7, INT_MAX, INT_MIN only for identical objects)." },
  { id := "unicodeobj-cmp-contains-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Contains"]
    statement := "PyUnicode_Contains(str, substr), for every pair of objects and both outcomes of PyMem_New: a non-str substr raises TypeError(\"'in <string>' requires string as left operand, not T\") (tp_name cut to 100 bytes), checked first; then a non-str str raises TypeError('must be str, not T'); for two strings, whether substr occurs in str, whatever the kinds (the kind and length exits, findchar, the ucs1lib/ucs2lib/ucs4lib dispatch), or MemoryError exactly when a narrower needle of length other than 1, no longer than str, cannot be widened."
    source := "Python language reference (in for strings); unicodeobject.c:11298-11354"
    status := .proven, prop := ``ContainsExact, thm := some ``containsExact_proven
    notes := "Difftest slice scc (scc_cmp api contains through _testlimitedcapi.unicode_contains)." },
  { id := "unicodeobj-cmp-equal-ascii-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_EqualToASCIIString"]
    statement := "_PyUnicode_EqualToASCIIString(unicode, str), for every string of every kind and every ASCII C string: 1 exactly when the string equals the bytes of str before its first NUL; a non-ASCII string is refused before any byte is read."
    source := "unicodeobject.c:11245-11260 (ASCII precondition asserted)"
    status := .proven, prop := ``EqualToAsciiExact, thm := some ``equalToAsciiExact_proven
    notes := "Difftest slice scc (scc_eqascii through ctypes; embedded NULs in the C string)." },
  { id := "unicodeobj-cmp-compare-ascii-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_CompareWithASCIIString"]
    statement := "PyUnicode_CompareWithASCIIString(uni, str), for every string of every kind and every C string: a 1-byte string gives the order by code point against the bytes of str before its NUL; a 2- or 4-byte string gives the same unless it holds a NUL, in which case only the part before that NUL is compared and a prefix in either direction gives 1."
    source := "C API docs (PyUnicode_CompareWithASCIIString); unicodeobject.c:11124-11166"
    status := .proven, prop := ``CompareWithAsciiExact, thm := some ``compareWithAsciiExact_proven
    notes := "Difftest slice scc (scc_cwa through _testlimitedcapi.unicode_comparewithasciistring; NULs inserted into the Python string, Latin-1 C bytes)." },
  { id := "unicodeobj-cmp-compare-ascii-order", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_CompareWithASCIIString"]
    statement := "PyUnicode_CompareWithASCIIString(uni, str) returns -1, 0 or 1 as uni is less than, equal to or greater than the ASCII string str by code point, for every string of every kind. Refuted: 'x\\0\\u0100' vs \"xa\" gives 1 where 'x\\0' gives -1."
    source := "C API docs: Doc/c-api/unicode.rst:1726-1727"
    status := .refuted, prop := ``CompareWithAsciiOrder, thm := some ``compareWithAsciiOrder_refuted
    bug := some "unicodeobj-compare-ascii-nul-kind"
    notes := "The general branch stops at the string's NUL (unicodeobject.c:11155) and then answers 1 at :11160-11161." },
  { id := "unicodeobj-cmp-equal-utf8-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_EqualToUTF8AndSize", "PyUnicode_EqualToUTF8"]
    statement := "PyUnicode_EqualToUTF8AndSize(unicode, str, size), for every string of every kind and every byte buffer: 1 exactly when size >= 0, the string has no surrogate and its UTF-8 form is the first size bytes of str, whichever branch (ASCII memcmp, cached UTF-8 memcmp, the bit loop with its two length shortcuts) answers; so invalid, truncated or surrogate-encoding UTF-8 never equals. PyUnicode_EqualToUTF8(unicode, str): the same against the bytes of str before its first NUL, so a string holding a NUL is never equal."
    source := "C API docs (PyUnicode_EqualToUTF8AndSize, PyUnicode_EqualToUTF8); unicodeobject.c:11169-11242"
    status := .proven, prop := ``EqualToUtf8Exact, thm := some ``equalToUtf8Exact_proven
    notes := "Difftest slice scc (scc_utf8: cache present or not, truncated/corrupted/invalid UTF-8, embedded NULs in the string, sizes len, len-1, 0, -1, -2, -PY_SSIZE_T_MAX-1). Type invariants: size is a Py_ssize_t; strings and C strings shorter than 2^61 (address space), which the negative-size shortcut needs." }
]

def sccConcatEntries : List Entry := [
  { id := "unicodeobj-cat-concat-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Concat"]
    statement := "PyUnicode_Concat(left, right), for every pair of objects and both outcomes of PyObject_Malloc: a non-str left raises TypeError('must be str, not T') first, then a non-str right TypeError('can only concatenate str (not \"T\") to str') with the type name cut to 200 UTF-8 bytes; for two (valid) strings every success is an exact str holding left + right stored in the canonical kind of left + right (PyUnicode_KIND with the ASCII flag), the empty-singleton shortcuts return the other operand itself when it is an exact str and a copy of its own kind when it is a str subclass instance, otherwise the result is a new object whose kind PyUnicode_New takes from the wider operand kind (no character truncated by _PyUnicode_FastCopyCharacters, never wider), the only errors are MemoryError and OverflowError('strings are too large to concat') for lengths summing past PY_SSIZE_T_MAX, and with a working allocator and a result within PyUnicode_New's limit it succeeds."
    source := "invariant (str + str is the concatenation, as an exact str of the canonical kind); unicodeobject.c:11359-11405, :3448-3464, :2435-2455, :1278-1371, :1384-1533"
    status := .proven, prop := ``ConcatExact, thm := some ``concatExact_proven
    notes := "Difftest slice scc (scc_concat through _testlimitedcapi.unicode_concat and the + operator: every kind, the empty singleton, str subclasses, non-str operands including a 250-character type name, the same object twice; results compared by value, exactness, identity and kind, read from the object's state bit field through ctypes)." },
  { id := "unicodeobj-cat-append-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Append", "PyUnicode_AppendAndDel"]
    statement := "PyUnicode_Append(p_left, right) and PyUnicode_AppendAndDel, for every p_left, *p_left, right, pending error, state of *p_left (exact type, reference count, cached hash, interned) and allocator outcome: NULL p_left sets SystemError (line 11416) unless an error is set; a NULL or non-str operand clears *p_left and sets the line-11423 SystemError unless one is set; for two strings an empty-singleton left becomes right itself (a str subclass instance included), an empty-singleton right leaves *p_left, and otherwise *p_left holds left + right stored in the canonical kind of left + right with the error indicator untouched, or is cleared with MemoryError or OverflowError('strings are too large to concat'); the left is grown in place, keeping its kind, exactly when it is an exact, singly referenced, unhashed, uninterned str, right is an exact str of a kind no wider than left's, and it is not ASCII += non-ASCII (lines 11447-11454; an empty right then leaves it), and otherwise *p_left is a new object of the canonical kind of left + right; a working allocator and a result within PyUnicode_New's limit always succeed with an exact str. AppendAndDel does the same and releases right exactly when it is not NULL."
    source := "invariant (s += t is the concatenation, in its canonical kind; the in-place fast path changes neither value nor kind); unicodeobject.c:11408-11489, :1748-1766, :1769-1807, :1058-1133, :1384-1533"
    status := .proven, prop := ``AppendExact, thm := some ``appendExact_proven
    notes := "Scope limit: the identity of a left resized in place (its only reference is *p_left; recorded as .grown). Kinds are compared, read from the object's state bit field. Difftest slice scc (scc_append through _testlimitedcapi.unicode_append/appendanddel, whose UTF-8 copy is modifiable or a cached singleton, with the refcount of right checked; and through ctypes with a raw-pointer left that is fresh, hashed, doubly referenced or a str subclass instance, and a NULL p_left)." },
  { id := "unicodeobj-fill-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Fill", "unicode_check_modifiable", "_PyUnicode_IsModifiable"]
    statement := "PyUnicode_Fill(unicode, start, length, fill_char), for every object, start, length and fill_char: a non-str raises SystemError (bad internal call); a str that is not an exact str, has another reference, a cached hash or is interned raises SystemError('Cannot modify a string currently used'); then a negative start IndexError('string index out of range'), a fill_char above the maximum of the string's kind ValueError('fill character is bigger than the string maximum character'); otherwise it writes fill_char at exactly the indices of unicode[start:start+length] (none when start is past the end or length is not positive), returns their number, keeps the kind, and never writes outside the string."
    source := "C API docs (PyUnicode_Fill: 'write fill_char into unicode[start:start+length]'); unicodeobject.c:10225-10255, :1374-1382, :1748-1766"
    status := .proven, prop := ``FillExact, thm := some ``fillExact_proven
    notes := "Difftest slice scc (scc_fill through _testcapi.unicode_fill, whose fresh copy is modifiable and '' the immortal singleton, and ctypes PyUnicode_Fill on raw pointers: fresh, hashed, doubly referenced, str subclass; start and length at -PY_SSIZE_T_MAX-1, -len-1, -1, 0, 1, 2, len-1, len, len+1, PY_SSIZE_T_MAX; fill_char of every width up to 2**32-1; result kind read from sys.getsizeof)." },
  { id := "unicodeobj-fastfill-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["_PyUnicode_FastFill"]
    statement := "_PyUnicode_FastFill(unicode, start, length, fill_char) with _PyUnicode_Fill, for every kind and every argument its asserts allow: it writes fill_char at exactly the indices start .. start+length-1; for a negative length, which the asserts allow, the 2- and 4-byte loops write nothing while the 1-byte memset of (size_t)length bytes writes past the buffer."
    source := "unicodeobject.c:10212-10222; Include/internal/pycore_unicodeobject.h:64-94"
    status := .proven, prop := ``FastFillExact, thm := some ``fastFillExact_proven
    notes := "PyUnicode_Fill calls it with 0 < length <= len - start; its other callers pass padding counts (unicode_formatter.c:655, :661, :920, :944, :1006), not examined here. Difftest through PyUnicode_Fill (scc_fill)." },
  { id := "unicodeobj-replace-1char-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["replace_1char_inplace"]
    statement := "replace_1char_inplace(u, pos, u1, u2, maxcount) with STRINGLIB(replace_1char_inplace), for every kind, string, position and count its caller passes: the character at pos becomes u2 and so do the first maxcount - 1 occurrences of u1 after it, nothing else changes; the ten inline attempts and the memchr/wmemchr/FASTSEARCH fallback find the same next occurrence."
    source := "str.replace docs (count: the first count occurrences); unicodeobject.c:10552-10574; Objects/stringlib/replace.h:7-53"
    status := .proven, prop := ``Replace1charExact, thm := some ``replace1charExact_proven
    notes := "Difftest slice scc (scc_repl1: str.replace with one-character arguments of every kind, dense and sparse occurrences in strings up to 45 characters so the fallback runs, counts -1, 0, 1, 2, 3, 5, 11, PY_SSIZE_T_MAX)." }
]

end PyLean.UnicodeObj
