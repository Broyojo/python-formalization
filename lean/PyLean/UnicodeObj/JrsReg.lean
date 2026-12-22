import PyLean.Registry
import PyLean.UnicodeObj.JrsJoin
import PyLean.UnicodeObj.JrsReplace
import PyLean.UnicodeObj.JrsSplit

/-! Registry entries for `unicode_join`, `PyUnicode_Replace`/`unicode_replace_impl` and the `split`
family (Objects/unicodeobject.c, difftest slice `jrs`). -/

namespace PyLean.UnicodeObj

open PyLean.Registry PyLean.UnicodeObj.Jrs

def jrsEntries : List Entry := [
  { id := "unicodeobj-jrs-join-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_join"]
    statement := "str.join (unicode_join, through PyUnicode_Join, PySequence_Fast and _PyUnicode_JoinArray), for every str self and every iterable: the outcome of iterating it (the items up to a StopIteration or subclass raised by next, which ends the iteration; else the first other exception next raises, as raised; 'can only join an iterable' for a TypeError or subclass from __iter__, any other exception from __iter__, the second iter() or __length_hint__ kept), else one exact str item is returned itself; otherwise OverflowError('join() result is too long for a Python string') when the strings before the first non-string with their separators exceed PY_SSIZE_T_MAX, else TypeError('sequence item i: expected str instance, T found') for the first non-string (%.80s of its type name), else the items with self between them, stored in their canonical kind."
    source := "str.join docs (concatenation of the strings in iterable; TypeError for non-string values; the separator is the string providing the method); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:12267-12272, :10019-10209; Objects/abstract.c:2103-2129, :2080-2101, :94-152; Objects/listobject.c:1301-1314, :1337-1348"
    status := .proven, prop := ``UnicodeJoinExact, thm := some ``unicodeJoinExact_proven
    notes := "No hypothesis. Allocation failure of PyUnicode_New is not modelled. The overflow branch needs more than 2**62 characters and is reached only in the proof. Difftest slice jrs (jrs_join): self exact or a subclass instance of every kind, lists, tuples and generators of exact strings, subclass instances and other objects at every position, generators raising ValueError or TypeError at every position, class iterators whose __next__ raises StopIteration, a StopIteration subclass, TypeError or a TypeError subclass at every position, iterators whose __length_hint__ raises (ValueError fails, TypeError and a subclass are swallowed), __iter__ raising ValueError, TypeError or a TypeError subclass." },
  { id := "unicodeobj-jrs-replace-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_replace_impl"]
    statement := "str.replace(old, new[, count]) (unicode_replace_impl with its clinic wrapper and replace), for every self, arguments and count: TypeError('replace() argument N must be str, not T') for a non-str old, then new; count through __index__ and PyLong_AsSsize_t (their exceptions); then the first count non-overlapping occurrences of old (all for a negative count; an empty old matches before every character and at the end) replaced by new; nothing replaced (no occurrence, count 0, old and new one object, both empty) returns an exact self itself and a subclass instance as an exact copy; else OverflowError('replace string is too long') when the lengths differ and the result exceeds PY_SSIZE_T_MAX over the wider kind of self and new, the empty singleton for '', else a new string stored in the canonical kind of its characters (unicode_adjust_maxchar when old was the widest), or MemoryError from PyUnicode_New."
    source := "str.replace docs and docstring (all occurrences of old replaced by new; count: maximum number, -1 all); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:12642-12648, :10576-10853, :2391-2432; clinic/unicodeobject.c.h:934-1006"
    status := .proven, prop := ``UnicodeReplaceExact, thm := some ``unicodeReplaceExact_proven
    notes := "Hypotheses are type invariants (valid strings, len(self) < PY_SSIZE_T_MAX). The overflow branches need more than 2**62 characters and are reached only in the proof. Difftest slice jrs (jrs_replace): every kind, subclass instances, old occurring or not, old wider than self, old and new the same object (also through the empty and LATIN1 singletons) and old being self, empty old and new, one-character and longer arguments, counts -1, 0, 1, 2, 3, 5, 100, +-sys.maxsize, past Py_ssize_t, __index__ objects that answer, raise or return a non-int, floats, lists." },
  { id := "unicodeobj-jrs-capi-replace-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Replace"]
    statement := "PyUnicode_Replace(str, substr, replstr, maxcount), for every three objects and every Py_ssize_t: the first that is not a str, in argument order, raises TypeError('must be str, not T') (fully qualified name); otherwise replace's documented reading as for str.replace, with maxcount as given (negative: all), str subclass instances accepted for every argument."
    source := "C API docs (PyUnicode_Replace: replace at most maxcount occurrences of substr with replstr, -1 all); unicodeobject.c:12614-12624, :10576-10853; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``PyUnicodeReplaceExact, thm := some ``pyUnicodeReplaceExact_proven
    notes := "Difftest slice jrs (jrs_capi_replace, through ctypes): int, None, bytes and a __main__ class at each argument, subclass instances, maxcount -5, -1, 0..3, +-sys.maxsize." },
  { id := "unicodeobj-jrs-split-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_split_impl", "split"]
    statement := "str.split(sep=None, maxsplit=-1) (unicode_split_impl with its clinic wrapper and split, with stringlib/split.h), for every self (exact or subclass, any kind), sep and maxsplit: maxsplit through __index__ and PyLong_AsSsize_t first (their exception); a sep neither None nor str is TypeError('must be str or None, not T'); for None the whitespace split (runs of str.isspace characters one separator, no empty strings, at most maxsplit splits with the rest, leading whitespace removed, as the last piece; all for a negative maxsplit); an empty sep is ValueError('empty separator'); else the pieces between the first maxsplit non-overlapping occurrences. Pieces are new exact str of their canonical kind ('' and one Latin-1 character the singletons); an exact self that is the only piece is self itself (for None only when a split is allowed); a subclass instance is itself exactly when sep is longer than it or of a wider kind (:10385-10391), else an exact copy."
    source := "str.split docs and docstring (runs of whitespace one separator, no empty strings; at most maxsplit splits, -1 no limit; empty separator ValueError); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:12901-12913, :10335-10424; stringlib/split.h:54-190; clinic/unicodeobject.c.h:1264-1331"
    status := .proven, prop := ``UnicodeSplitExact, thm := some ``unicodeSplitExact_proven
    notes := "No hypothesis. Allocation failure of the list and of pieces (PyList_New, PyList_Append, STRINGLIB_NEW) and of unicode_askind is not modelled. Difftest slice jrs (jrs_split): self exact or a subclass instance of every kind (ASCII, Latin-1, UCS-2 with lone surrogates, astral), strings drawn from every whitespace character, sep None, int/bytes/list/a 60-character class name, str or subclass separators of every kind and length (empty, one character, longer than self, wider than self, cut from self), maxsplit -2..5, 100, +-sys.maxsize, past Py_ssize_t and __index__ objects that answer, raise or return a non-int; fixed cases: every whitespace character between words with maxsplit None, 0, 1, and a subclass self on every path (no cut, longer, wider, empty sep, None with and without whitespace, maxsplit 0)." },
  { id := "unicodeobj-jrs-rsplit-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_rsplit_impl", "rsplit"]
    statement := "str.rsplit(sep=None, maxsplit=-1) (unicode_rsplit_impl with its clinic wrapper and rsplit, with stringlib/split.h), for every self, sep and maxsplit: as str.split but from the right: for None the whitespace split of the reversed string read back (the rest keeps its leading and loses its trailing whitespace), for a separator the pieces between the last maxsplit non-overlapping occurrences found right to left (rfindL), in string order; the same errors (__index__/PyLong_AsSsize_t, 'must be str or None, not T', 'empty separator') and identity rules (exact self that is the only piece is itself; a subclass instance only on the shortcut of :10477-10483)."
    source := "str.rsplit docs and docstring (except for splitting from the right, behaves like split; at most maxsplit splits, the rightmost ones); invariant: _PyUnicode_CheckConsistency; unicodeobject.c:13081-13093, :10427-10516; stringlib/split.h:193-333; clinic/unicodeobject.c.h:1390-1457"
    status := .proven, prop := ``UnicodeRSplitExact, thm := some ``unicodeRSplitExact_proven
    notes := "No hypothesis. Allocation failure as for split is not modelled. Difftest slice jrs (jrs_split with rev): self exact or a subclass instance of every kind (ASCII, Latin-1, UCS-2 with lone surrogates, astral), strings drawn from every whitespace character, sep None, int/bytes/list/a 60-character class name, str or subclass separators of every kind and length (empty, one character, longer than self, wider than self, cut from self), maxsplit -2..5, 100, +-sys.maxsize, past Py_ssize_t and __index__ objects that answer, raise or return a non-int; fixed cases: every whitespace character between words with maxsplit None, 0, 1, and a subclass self on every path (no cut, longer, wider, empty sep, None with and without whitespace, maxsplit 0)." },
  { id := "unicodeobj-jrs-capi-split-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Split", "split"]
    statement := "PyUnicode_Split(s, sep, maxsplit), for every object s, every object or NULL sep and every Py_ssize_t: a non-str s, then a non-str sep (None included: only NULL means whitespace), is TypeError('must be str, not T') (%T); otherwise the documented reading of str.split with maxsplit as given (negative: no limit), str subclass instances accepted for both, with the same identity rules."
    source := "C API docs (PyUnicode_Split: NULL sep splits at whitespace, maxsplit at most, negative no limit); unicodeobject.c:12868-12874, :10335-10424; Include/internal/pycore_unicodeobject.h:96-105"
    status := .proven, prop := ``PyUnicodeSplitExact, thm := some ``pyUnicodeSplitExact_proven
    notes := "No hypothesis. Difftest slice jrs (jrs_capi_split, through ctypes): s and sep str, subclass instances, int, None, bytes and a __main__ class; sep NULL; maxsplit -3, -1, 0..3, +-sys.maxsize." },
  { id := "unicodeobj-jrs-capi-rsplit-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_RSplit", "rsplit"]
    statement := "PyUnicode_RSplit(s, sep, maxsplit), for every object s, every object or NULL sep and every Py_ssize_t: TypeError('must be str, not T') for a non-str s, then sep; otherwise the documented reading of str.rsplit with maxsplit as given."
    source := "C API docs (PyUnicode_RSplit: like PyUnicode_Split, from the right); unicodeobject.c:13063-13069, :10427-10516"
    status := .proven, prop := ``PyUnicodeRSplitExact, thm := some ``pyUnicodeRSplitExact_proven
    notes := "No hypothesis. Difftest slice jrs (jrs_capi_split with rev)." },
  { id := "unicodeobj-jrs-capi-splitlines-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["PyUnicode_Splitlines"]
    statement := "PyUnicode_Splitlines(string, keepends), for every object and every int: a non-str is TypeError('must be str, not T'); otherwise the lines of string cut at the documented boundaries (\\n \\r \\r\\n \\v \\f \\x1c \\x1d \\x1e \\x85 \\u2028 \\u2029, BLOOM_LINEBREAK shown equal to that table), \\r\\n one boundary, each line with its boundary when keepends is non-zero, [] for ''; pieces are new exact str of their canonical kind ('' and one Latin-1 character the singletons), except that an exact str that is its only line is itself; a subclass instance never is."
    source := "str.splitlines docs (the line boundary table; keepends); C API docs (PyUnicode_Splitlines); unicodeobject.c:10300-10332, :436-461, :913-919, :14145-14158; stringlib/split.h:336-389"
    status := .proven, prop := ``PyUnicodeSplitlinesExact, thm := some ``pyUnicodeSplitlinesExact_proven
    notes := "No hypothesis. Allocation failure of the list and pieces is not modelled. Difftest slice jrs (jrs_capi_splitlines, through ctypes): str, subclass, int, None, bytes, a __main__ class; keepends 0, 1, -1, 2, 2**31-1." },
  { id := "unicodeobj-jrs-splitlines-exact", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_splitlines_impl", "PyUnicode_Splitlines"]
    statement := "str.splitlines(keepends=False) (unicode_splitlines_impl with its clinic wrapper and PyUnicode_Splitlines), for every self and keepends object: the exception of PyObject_IsTrue(keepends) is raised; otherwise the documented lines as for PyUnicode_Splitlines with its truth value."
    source := "str.splitlines docs and docstring (line boundaries not included unless keepends is given and true); unicodeobject.c:13108-13112, :10300-10332; clinic/unicodeobject.c.h:1474-1526"
    status := .proven, prop := ``UnicodeSplitlinesExact, thm := some ``unicodeSplitlinesExact_proven
    notes := "No hypothesis. Difftest slice jrs (jrs_splitlines): strings over every boundary, non-boundaries \\x1f \\t space U+2027 U+202A U+0A85, every kind, subclass self (fixed cases: no boundary, final boundary with and without keepends, empty), keepends None, True, False, 0, 1, 2, '', 'x', None, [], and objects whose __bool__ answers, raises or returns a non-bool; every boundary alone, doubled and next to \\r\\n as fixed cases." },
  { id := "unicodeobj-jrs-split-subclass-noself", pyFile := "Objects/unicodeobject.c"
    pyFns := ["unicode_split_impl", "split"]
    statement := "A str subclass instance never comes back itself from str.split, as on every path guarded by STRINGLIB_CHECK_EXACT in stringlib/split.h and on every path of bytes.split/bytearray.split. Refuted: S('ab').split('abc') holds the S instance (the shortcut of unicodeobject.c:10385-10391 has no exactness check), while S('ab').split('x') holds an exact str."
    source := "the implementation disagreeing with itself: stringlib/split.h:74-80, :126-131, :174-179 (bpo-1538 / gh-45879: return self only for an exact str); Objects/bytesobject.c:1861-1881"
    status := .refuted, prop := ``SplitSubclassNoSelf, thm := some ``splitSubclassNoSelf_refuted
    bug := some "unicodeobj-split-subclass-identity"
    notes := "Counterexample run by unicode_split_impl and split only. rsplit has the same shortcut (:10477-10483), pinned by unicodeobj-jrs-rsplit-exact and reproduced in the bug record." }
]

end PyLean.UnicodeObj
