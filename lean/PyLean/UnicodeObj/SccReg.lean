import PyLean.Registry
import PyLean.UnicodeObj.SearchApiProps

/-! Registry entries for the search, comparison and concatenation functions of
Objects/unicodeobject.c (difftest slice `scc`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.SrchApi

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
    statement := "PyUnicode_Find(str, substr, start, end, direction), for every pair of arguments: TypeError('must be str, not T') for a first argument that is not a str, whatever the second; then the same for the second; for two strings the kind-free any_find_slice answer or its MemoryError."
    source := "C API docs (PyUnicode_Find: -2 on error); unicodeobject.c:9679-9689; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``PyUnicodeFindExact, thm := some ``pyUnicodeFindExact_proven
    notes := "Difftest slice scc (scc_capi_find through _testlimitedcapi.unicode_find): int, bytes, float and __index__ objects as either argument, directions 1, -1, 0, ±2, INT_MAX, INT_MIN. Scope: str subclasses are out of scope of Arg (they pass PyUnicode_Check and search like their str value)." },
  { id := "unicodeobj-srch-pyunicode-count-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Count"]
    statement := "PyUnicode_Count(str, substr, start, end), for every pair of arguments: TypeError('must be str, not T') for the first argument, then the second; for two strings the unicode_count_impl answer (count of non-overlapping occurrences in the ADJUST_INDICES window, the empty needle counted b - a + 1 times) or its MemoryError."
    source := "C API docs (PyUnicode_Count); unicodeobject.c:9667-9676, :11509-11574"
    status := .proven, prop := ``PyUnicodeCountExact, thm := some ``pyUnicodeCountExact_proven
    notes := "Difftest slice scc (scc_capi_find through _testlimitedcapi.unicode_count)." },
  { id := "unicodeobj-srch-anylib-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["anylib_find", "anylib_count"]
    statement := "anylib_find and anylib_count, for every kind 1, 2 or 4, every pair of buffers of that kind (each unit fits) and every pair of ASCII flags: the result is the kind-free STRINGLIB(find) / STRINGLIB(count) over the values, so neither the asciilib/ucs1lib choice nor the unit width changes it; any other kind is Py_UNREACHABLE()."
    source := "invariant: PEP 393 kind dispatch does not change a result; unicodeobject.c:10519-10534, :10537-10549"
    status := .proven, prop := ``AnylibExact, thm := some ``anylibExact_proven
    notes := "Their only callers are in replace() (unicodeobject.c:10648, :10687, :10711, :10762), not modelled here, so the difftest does not reach them." }
]

end PyLean.UnicodeObj
