import PyLean.Registry
import PyLean.CoreLibs.CBisect.Wrong

/-! Registry for Modules/_bisectmodule.c on arbitrary objects, CPython 3.15.2. -/

namespace PyLean.CoreLibs.CBisect

open PyLean.Registry

private def limits : String :=
  "The world of the model is arbitrary: reading an item, `<`, truth, a key, `__index__`, `insert` and every type, name and slot may change the state, raise and call back. Scope limits: RecursionError and MemoryError. difftest/corelibs_cbisect_diff.py calls `_bisect` with scripted objects."

def entries : List Entry := [
  { id := "cbisect-get-sq-item", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["get_sq_item"]
    statement := "For every object: the sq_item slot of its type if there is one; else TypeError '<type> is not a sequence' if the type has mp_subscript, and \"'<type>' object does not support indexing\" if it has not. Nothing is called. Exact; three wrong functions are refuted."
    source := "Modules/_bisectmodule.c:33-50", status := .proven
    prop := ``SlotRow, thm := some ``slotRow_proven, notes := limits },
  { id := "cbisect-internal-right", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_right"]
    statement := "For all objects and every lo and hi: hi=-1 stands for PySequence_Size(list), taken first, whose error passes on; then the slot sq_item is needed, also for an empty range. The type of item and its tp_richcompare are read once. While lo < hi, mid is their middle: the item there is read through the slot, passed to key unless key is None, and compared as item < it. If it has the type of item at that moment and the slot is there, tp_richcompare is called: True and False are taken as they are, NotImplemented drops the slot for the rest of the search and asks PyObject_RichCompareBool again, and any other object is asked for its truth; otherwise PyObject_RichCompareBool is called. True gives hi = mid, false lo = mid + 1. The first exception ends the search. The result is lo. Exact; six wrong functions are refuted."
    source := "Modules/_bisectmodule.c:53-145", status := .proven
    prop := ``InternalRightRow, thm := some ``internalRightRow_proven, notes := limits },
  { id := "cbisect-internal-left", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["internal_bisect_left"]
    statement := "As cbisect-internal-right, but the comparison is (item there) < item, true gives lo = mid + 1 and false hi = mid; the type and the slot are still those of item. Exact; six wrong functions are refuted."
    source := "Modules/_bisectmodule.c:233-325", status := .proven
    prop := ``InternalLeftRow, thm := some ``internalLeftRow_proven, notes := limits },
  { id := "cbisect-bisect-right", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_right_impl"]
    statement := "bisect_right(a, x, lo, hi, key) for any objects: lo goes through __index__ (TypeError without it), OverflowError 'Python int too large to convert to C ssize_t' if it does not fit, ValueError 'lo cannot be negative' below 0; then hi, where None is -1, an object without __index__ is TypeError 'argument should be integer or None, not ...', and an int that does not fit is OverflowError; then the position of internal_bisect_right as an int, or its exception. Exact; four wrong functions are refuted, one of them Lib/bisect.py's."
    source := "Modules/_bisectmodule.c:170-175; Modules/clinic/_bisectmodule.c.h; Python/modsupport.c:15-35", status := .proven
    prop := ``BisectRightRow, thm := some ``bisectRightRow_proven, notes := limits },
  { id := "cbisect-bisect-left", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_left_impl"]
    statement := "bisect_left(a, x, lo, hi, key) for any objects: the conversions of cbisect-bisect-right, then the position of internal_bisect_left as an int, or its exception. Exact; four wrong functions are refuted."
    source := "Modules/_bisectmodule.c:351-356; Modules/clinic/_bisectmodule.c.h", status := .proven
    prop := ``BisectLeftRow, thm := some ``bisectLeftRow_proven, notes := limits },
  { id := "cbisect-insort-right", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_right_impl"]
    statement := "insort_right(a, x, lo, hi, key) for any objects: the conversions of lo and hi, then key(x) unless key is None, then internal_bisect_right for that key. An exact list, tested only now, takes x itself (not its key) by PyList_Insert; any other object is asked for `insert`, TypeError \"attribute of type '...' is not callable\" if that cannot be called, and it is called with the position and x and its result is dropped. The result is None, or the first exception. Exact; four wrong functions are refuted."
    source := "Modules/_bisectmodule.c:198-230; Objects/call.c (callmethod)", status := .proven
    prop := ``InsortRightRow, thm := some ``insortRightRow_proven, notes := limits },
  { id := "cbisect-insort-left", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_insort_left_impl"]
    statement := "insort_left(a, x, lo, hi, key) for any objects: as cbisect-insort-right with internal_bisect_left. Exact; four wrong functions are refuted."
    source := "Modules/_bisectmodule.c:380-411", status := .proven
    prop := ``InsortLeftRow, thm := some ``insortLeftRow_proven, notes := limits },
  { id := "cbisect-twins-agree", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_right_impl", "_bisect_bisect_left_impl", "_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "For any objects, an int 0 <= lo <= sys.maxsize, and hi None or an int in Py_ssize_t range other than -1: _bisect and Lib/bisect.py make the same calls in the same order, with the same result or exception and the same final state, also when an item, key, comparison, truth or insertion raises."
    source := "invariant: C accelerator vs pure-Python twin", status := .proven
    prop := ``TwinsAgree, thm := some ``twinsAgree_proven
    notes := "Assumed of the types, as invariants of the slots: sq_item and PySequence_Size are a[i] and len(a); tp_richcompare between two objects of one type is `<` and is not NotImplemented; the slots do not change; for insort, PyList_Insert is list.insert. Without them the calls differ: cbisect-twins-differ." },
  { id := "cbisect-position", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_right_impl", "_bisect_bisect_left_impl", "_bisect_insort_right_impl", "_bisect_insort_left_impl"]
    statement := "For a of n items sorted by key under a strict weak order, and 0 <= lo <= hi <= n (hi may be None for n): bisect_right gives the only position ip in [lo, hi] with no item of a[lo:ip] above x and every item of a[ip:hi] above x, and bisect_left the only one with every item of a[lo:ip] below x and none of a[ip:hi] below x. insort is one insertion of x at that position, and over the whole of a the keys stay sorted."
    source := "docstrings of Modules/_bisectmodule.c; Doc/library/bisect.rst", status := .proven
    prop := ``Position, thm := some ``position_proven
    notes := "Documented preconditions: a is sorted by key, the order is a strict weak one, and items, keys and comparisons give the same answer each time and do not raise. The slot assumptions are those of cbisect-twins-agree." },
  { id := "cbisect-twins-differ", pyFile := "Modules/_bisectmodule.c"
    pyFns := ["_bisect_bisect_right_impl", "_bisect_bisect_left_impl"]
    statement := "Where the twins differ, for any other arguments: a negative lo is ValueError with another text; hi=-1 is None in C and an empty range in Python; a sequence without sq_item (a dict) is TypeError in C also for an empty range, where Python returns lo; a hi without __index__ (a float) is TypeError in C. And if __lt__ between two objects of one type gives NotImplemented, C calls it a second time, where Python goes on to the reflected __gt__ (shown by an example)."
    source := "Modules/_bisectmodule.c against Lib/bisect.py:21-109", status := .proven
    prop := ``Differ, thm := some ``differ_proven
    notes := "The hi=-1 and lo texts are also on record as refutations: accel-bisect-hi-minus-one, accel-bisect-negative-lo-message. The rest follows from the C signature (lo and hi are Py_ssize_t, a is a sequence)." }
]

end PyLean.CoreLibs.CBisect
