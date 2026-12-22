import PyLean.Registry
import PyLean.UnicodeObj.JrsJoin
import PyLean.UnicodeObj.JrsReplace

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
    notes := "Difftest slice jrs (jrs_capi_replace, through ctypes): int, None, bytes and a __main__ class at each argument, subclass instances, maxcount -5, -1, 0..3, +-sys.maxsize." }
]

end PyLean.UnicodeObj
