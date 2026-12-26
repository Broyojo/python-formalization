import PyLean.Registry
import PyLean.Accel.BisectObjWrong

/-! Registry entries of `BisectObj.lean`: `Lib/bisect.py` on arbitrary objects. For each exact statement `BisectObjWrong.lean`
proves that only the mirror satisfies it, and refutes wrong functions. -/

namespace PyLean.Accel

open PyLean.Registry

def bisectObjScope : String :=
  "a, x, lo, hi and key are arbitrary objects; a plain int is one with the arithmetic of int, and every other operation (<, the truth of its result, +, // 2, len, a[i], key(v), a.insert and its call) is any function of the whole state, so any of them may raise anything, answer differently each time or change the sequence. The functions are those of the file when _bisect cannot be imported, calling each other. A < need not ever become false, so the search has fuel; the statement is for every fuel, and running out is no Python outcome. Out of scope: RecursionError and MemoryError. Difftest: accel with fn = bisecteff."

def bisectObjEntries : List Entry := [
  { id := "accel-bisect-right-any", pyFile := "Lib/bisect.py", pyFns := ["bisect_right"]
    statement := "The exact run of bisect_right for any objects. lo < 0 is tested first: ValueError 'lo must be non-negative', before len(a) is taken. A hi of None is len(a). While lo < hi: mid = (lo + hi) // 2, a[mid] is read, key is called on it once when there is a key, and x < that is tested, never the other way round; when its truth holds hi = mid, else lo = mid + 1. key is not called on x. lo is returned as the object it is then, and the first exception of any step ends the run."
    source := "docstring of bisect_right; Lib/bisect.py:21-54", status := .proven
    prop := ``BisectObj.BisectRightBody, thm := some ``BisectObj.bisectRightBody_proven, notes := bisectObjScope },
  { id := "accel-bisect-left-any", pyFile := "Lib/bisect.py", pyFns := ["bisect_left"]
    statement := "The exact run of bisect_left for any objects: as bisect_right, but the test of each probe is a[mid] < x or key(a[mid]) < x, and lo = mid + 1 when its truth holds, else hi = mid."
    source := "docstring of bisect_left; Lib/bisect.py:74-107", status := .proven
    prop := ``BisectObj.BisectLeftBody, thm := some ``BisectObj.bisectLeftBody_proven, notes := bisectObjScope },
  { id := "accel-insort-right-any", pyFile := "Lib/bisect.py", pyFns := ["insort_right"]
    statement := "The exact run of insort_right for any objects: with a key, key(x) is called once, before lo is tested; bisect_right runs with that result, lo, hi and key; then a.insert is looked up and called once with the position and x itself, not its key. The result is None, and the first exception ends the run, so nothing is inserted when the search raises."
    source := "docstring of insort_right; Lib/bisect.py:4-18", status := .proven
    prop := ``BisectObj.InsortRightBody, thm := some ``BisectObj.insortRightBody_proven, notes := bisectObjScope },
  { id := "accel-insort-left-any", pyFile := "Lib/bisect.py", pyFns := ["insort_left"]
    statement := "The exact run of insort_left for any objects: as insort_right, with bisect_left for the search."
    source := "docstring of insort_left; Lib/bisect.py:57-72", status := .proven
    prop := ``BisectObj.InsortLeftBody, thm := some ``BisectObj.insortLeftBody_proven, notes := bisectObjScope },
  { id := "accel-bisect-right-position", pyFile := "Lib/bisect.py", pyFns := ["bisect_right"]
    statement := "For int lo and hi and any other objects, bisect_right makes at most bit_length(hi - lo) probes. For items whose keys are sorted by a < that is a strict weak order on them and x, and 0 <= lo <= hi <= len(a) (hi given or None), it returns the ip in [lo, hi] with not x < key(e) for every e in a[lo:ip] and x < key(e) for every e in a[ip:hi]: right of all items equal to x."
    source := "docstring of bisect_right, Lib/bisect.py:24-26; Doc/library/bisect.rst", status := .proven
    prop := ``BisectObj.RightPosition, thm := some ``BisectObj.rightPosition_proven
    notes := "Documented preconditions of the second part: a is sorted by key, and a[i], key and < give the same answers each time and raise nothing (Honest); the elements are of any type. Without them the run is accel-bisect-right-any." },
  { id := "accel-bisect-left-position", pyFile := "Lib/bisect.py", pyFns := ["bisect_left"]
    statement := "As accel-bisect-right-position for bisect_left: at most bit_length(hi - lo) probes, and in a sorted sequence the ip in [lo, hi] with key(e) < x for every e in a[lo:ip] and not key(e) < x for every e in a[ip:hi]: left of all items equal to x."
    source := "docstring of bisect_left, Lib/bisect.py:77-79; Doc/library/bisect.rst", status := .proven
    prop := ``BisectObj.LeftPosition, thm := some ``BisectObj.leftPosition_proven
    notes := "Documented preconditions of the second part as in accel-bisect-right-position." },
  { id := "accel-insort-right-position", pyFile := "Lib/bisect.py", pyFns := ["insort_right"]
    statement := "In a sorted sequence, with 0 <= lo <= hi <= len(a), insort_right is one call a.insert(ip, x), with ip in [lo, hi], not key(x) < key(e) for every e in a[lo:ip] and key(x) < key(e) for every e in a[ip:hi]: right of the rightmost equal item."
    source := "docstring of insort_right, Lib/bisect.py:4-8", status := .proven
    prop := ``BisectObj.InsortRightPosition, thm := some ``BisectObj.insortRightPosition_proven
    notes := "Documented preconditions as in accel-bisect-right-position; insert itself is any function." },
  { id := "accel-insort-left-position", pyFile := "Lib/bisect.py", pyFns := ["insort_left"]
    statement := "In a sorted sequence, with 0 <= lo <= hi <= len(a), insort_left is one call a.insert(ip, x), with ip in [lo, hi], key(e) < key(x) for every e in a[lo:ip] and not key(e) < key(x) for every e in a[ip:hi]: left of the leftmost equal item."
    source := "docstring of insort_left, Lib/bisect.py:57-61", status := .proven
    prop := ``BisectObj.InsortLeftPosition, thm := some ``BisectObj.insortLeftPosition_proven
    notes := "Documented preconditions as in accel-bisect-right-position; insert itself is any function." }
]

end PyLean.Accel
