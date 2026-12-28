import PyLean.Registry
import PyLean.Sequences.Diff
import PyLean.Sequences.DequeProps
import PyLean.Sequences.Subscript
import PyLean.Sequences.Index
import PyLean.Sequences.Insert
import PyLean.Sequences.PopRemove
import PyLean.Sequences.SliceAssign
import PyLean.Sequences.DequeRepeat
import PyLean.Sequences.DequeReentrant
import PyLean.Sequences.DequeCompare
import PyLean.Sequences.DequeDealloc
import PyLean.Sequences.Reverse
import PyLean.Sequences.ArrayItems
import PyLean.Sequences.ArraySlice
import PyLean.Sequences.ArrayBytes
import PyLean.Sequences.ArrayOps
import PyLean.Sequences.ArrayText
import PyLean.Sequences.CollectionsProps
import PyLean.Sequences.ArrayFloatProps
import PyLean.Sequences.ArrayCmp
import PyLean.Sequences.ArrayFile
import PyLean.Sequences.ArrayRepr
import PyLean.Sequences.ReprMend
import PyLean.Sequences.ArrayReentrant
import PyLean.Sequences.ArrayLimits
import PyLean.Sequences.ArraySubscr
import PyLean.Sequences.ArraySearchRe
import PyLean.Sequences.ArrayFromListRe
import PyLean.Sequences.ArrayAssItem
import PyLean.Sequences.ArrayPickle
import PyLean.Sequences.ArrayDelSlice
import PyLean.Sequences.ArrayCtor
import PyLean.Sequences.ArrayCtorPaths
import PyLean.Sequences.Mend

/-!
`collections.deque`, `collections.defaultdict`, `_count_elements`, `_tuplegetter`
(`Modules/_collectionsmodule.c`), `list` (`Objects/listobject.c`, the methods shared with
deque and array; the rest of that file belongs to `BytesObj`) and `array.array`
(`Modules/arraymodule.c`, all typecodes), CPython 3.15.2. `deque` and `list` are generic in
the element type, with comparison as an explicit function; the deque model keeps the C
struct's `leftindex`, `rightindex` and `maxlen`, does the block arithmetic of every walk,
and its layout invariant (`Deque.WF`) is a hypothesis of the deque properties and is shown
to be preserved. `array` items are the stored C values.
-/

namespace PyLean.Sequences

open PyLean.Registry

def entries : List Entry := [
  { id := "sequences-deque-ends-evict", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_append_lock_held", "deque_append_impl", "deque_appendleft_lock_held",
      "deque_appendleft_impl", "deque_extend_impl", "deque_extendleft_impl", "deque_pop_impl",
      "deque_popleft_impl", "deque_clear", "deque_clearmethod_impl",
      "finalize_iterator", "consume_iterator"]
    statement := "For every deque satisfying the block-layout invariant and any items: append/extend/extend(d) keep the last maxlen items of items + xs, appendleft/extendleft keep the first maxlen of reversed(xs) + items, pop/popleft remove the last/first item or raise IndexError when empty; the invariant and maxlen are preserved. An iterator that does not touch the deque and ends with StopIteration (or runs out) makes extend/extendleft return None, one that raises another exception e after its items makes them raise e with the items kept, a non-iterable raises TypeError and changes nothing."
    source := "Doc/library/collections.rst:479-485 (bounded deques discard from the opposite end), :488-565", status := .proven
    prop := ``DequeEndsEvict, thm := some ``dequeEndsEvict_proven },
  { id := "sequences-deque-extend-reentrant", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_extend_impl", "deque_extendleft_impl", "finalize_iterator", "consume_iterator"]
    statement := "For every deque and every iterator whose __iter__ and __next__ calls run arbitrary code on the deque that keeps its invariant and maxlen: extend/extendleft leave a deque satisfying the invariant with the same maxlen (maxlen == 0 included, the consume_iterator path). For any such calls that yield and then optionally a call raising e: the result is None when they run out or e is StopIteration, and e otherwise, also when maxlen == 0; an __iter__ raising e raises e with no __next__ call."
    source := "invariant: exceptions propagate, StopIteration ends iteration; Doc/library/collections.rst:479-485", status := .proven
    prop := ``DequeExtendRe, thm := some ``dequeExtendRe_proven
    notes := "The iterator is a list of re-entrant calls (Deque -> Py item x Deque), finite by scope. The loop applies the maxlen read at entry (:484, :539): sequences-deque-extend-stale-bound states what happens when an iterator changes it, sequences-deque-extend-keeps-bound is the refutation." },
  { id := "sequences-deque-extend-stale-bound", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_extend_impl", "deque_extendleft_impl", "deque_append_lock_held", "deque_appendleft_lock_held",
      "consume_iterator", "finalize_iterator"]
    statement := "For every deque and every iterator whose calls keep the block layout, maxlen changes and d.__init__ included, extend and extendleft leave a valid block layout. For every 0 <= m' <= sys.maxsize, xs and ending e, an __iter__ that runs d.__init__(maxlen=m') and then yields xs makes them return None or raise e as usual and leaves maxlen == m' with the last (extend) / first reversed (extendleft) old-maxlen items of xs: the bound read on entry, nothing when it was 0, every item when it was None."
    source := "Modules/_collectionsmodule.c:484, :539 (maxlen read once); invariant: the block layout of :103-125", status := .proven
    prop := ``DequeExtendStaleBound, thm := some ``dequeExtendStaleBound_proven
    notes := "Smoke-tested on 3.15.2 for maxlen None/0/2/5 on entry and m' in 0..2, extend and extendleft." },
  { id := "sequences-deque-extend-keeps-bound", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_extend_impl", "deque_extendleft_impl"]
    statement := "For every deque and every iterator whose __iter__ and __next__ calls each keep the deque's invariant (len(d) <= maxlen for a bounded deque), __init__ included, extend and extendleft leave a deque that satisfies it."
    source := "Doc/library/collections.rst:479-485 (bounded deques discard from the opposite end); invariant len(d) <= maxlen", status := .refuted
    prop := ``DequeExtendKeepsBound, thm := some ``dequeExtendKeepsBound_refuted
    bug := some "sequences-deque-extend-reinit-maxlen"
    notes := "deque().extend(X()) and deque().extendleft(X()) where X.__iter__ calls d.__init__(maxlen=1) and returns iter([1, 2, 3]) leave deque([1, 2, 3], maxlen=1) and deque([3, 2, 1], maxlen=1): both captured maxlen = -1 before PyObject_GetIter. dequeExtendKeepsBound_neither breaks each half; the refutation goes through extendleft." },
  { id := "sequences-deque-iadd", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_inplace_concat"]
    statement := "For every deque and every iterator (re-entrant ones included), d += it leaves the deque exactly as d.extend(it) does and returns the deque itself when extend returns None, extend's exception when it raises; for an iterator over xs that does not touch a WF deque, d += xs returns d holding the last maxlen items of list(d) + xs, an iterator raising e raises e with the items kept, a non-iterable raises TypeError and changes nothing."
    source := "Doc/library/collections.rst (deques support +=); Modules/_collectionsmodule.c:587-589", status := .proven
    prop := ``DequeIAdd, thm := some ``dequeIAdd_proven
    notes := "The result is an object identity (SlotRef.self is the receiver, SlotRef.none is Py_None); the difftest checks `d.__iadd__(...) is d`. d += d is the self case of deque_extend_impl (extendSelf)." },
  { id := "sequences-deque-iter-walk", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_iter", "dequeiter_next_lock_held", "dequeiter_next", "deque___reversed___impl",
      "deque_reviter", "dequereviter_next_lock_held", "dequereviter_next"]
    statement := "For every deque: iter(d) yields every item in order and reversed(d) every item in reverse, then StopIteration; after p calls __length_hint__() is len(d) - p and the rest yields d[p:] (reversed(d)[p:]); an exhausted iterator keeps stopping. Once the deque's mutation counter moved, the forward iterator raises RuntimeError('deque mutated during iteration') on every later call, even when it was exhausted before, the reverse iterator raises it once and then stops, and an exhausted reverse iterator just stops; both set the length hint to 0."
    source := "Doc/library/collections.rst:479-490 (deques support iteration, reversed()); invariant: no mutation goes unnoticed, no read outside the blocks", status := .proven
    prop := ``DequeIterWalk, thm := some ``dequeIterWalk_proven
    notes := "The twin difference (forward tests the state first, reverse tests exhaustion first, :1973-1979 vs :2124-2131) is stated, not merged. Smoke-tested on 3.15.2." },
  { id := "sequences-deque-iter-new", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["dequeiter_new", "dequereviter_new", "dequeiter_reduce", "deque_iter", "deque_reviter"]
    statement := "For every deque (len <= sys.maxsize) and every int index in Py_ssize_t, type(iter(d))(d, index) and type(reversed(d))(d, index) have consumed min(max(index, 0), len(d)) items, with that length hint, and yield the rest; an index outside Py_ssize_t raises OverflowError. it.__reduce__() gives (type(it), (d, len(d) - it.__length_hint__())), and rebuilding from it yields exactly what is left of it, for every iterator reached by __next__ calls on the unchanged deque."
    source := "invariant: pickle round trip of an iterator (Lib/pickle.py), __length_hint__ protocol (PEP 424)", status := .proven
    prop := ``DequeIterNew, thm := some ``dequeIterNew_proven
    notes := "Positional arguments only; keyword arguments are sequences-deque-iter-new-kwargs." },
  { id := "sequences-deque-iter-new-kwargs", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["dequeiter_new", "dequereviter_new"]
    statement := "type(iter(d))(...) and type(reversed(d))(...) raise TypeError when given keyword arguments, as a call that does not accept them must."
    source := "invariant: a C callable that takes no keyword arguments rejects them (_PyArg_NoKeywords; precedent python/cpython#41553, xrange accepting keyword args silently)", status := .refuted
    prop := ``DequeIterNewKw, thm := some ``dequeIterNewKw_refuted
    bug := some "sequences-dequeiter-new-ignores-kwargs"
    notes := "type(iter(d))(d, index=3) returns a fresh iterator over all of d: PyArg_ParseTuple(args, \"O!|n\", ...) never looks at kwds. dequeIterNewKw_neither breaks both constructors." },
  { id := "sequences-deque-reduce", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque___reduce___impl"]
    statement := "For every deque (maxlen a Py_ssize_t) and every outcome of _PyObject_GetState: a raising __getstate__ makes __reduce__ raise it; otherwise it returns (type(d), () or ((), maxlen), state, it) where it yields exactly the items, and type(d)(*args) extended with them has the same type, items and maxlen."
    source := "invariant: pickle/copy round trip (Lib/copyreg.py, Lib/pickle.py listitems)", status := .proven
    prop := ``DequeReduce, thm := some ``dequeReduce_proven
    notes := "Scope: the deque's own iterator; a subclass overriding __iter__ makes PyObject_GetIter return that instead." },
  { id := "sequences-deque-repr", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_repr"]
    statement := "For every deque, element repr (which may raise and run any code on the deque) and outcome of Py_ReprEnter: an error is returned, a deque already being printed gives '[...]', otherwise the item reprs run left to right on the snapshot list(d) and when they all return s_i the result is T([s_0, ...]) or T([s_0, ...], maxlen=m) with the type name and bound from before any item repr ran; the first raising item repr makes repr(d) raise it."
    source := "Doc/library/collections.rst (deque repr); invariant: repr reflects the object at the call", status := .proven
    prop := ``DequeRepr, thm := some ``dequeRepr_proven
    notes := "Scope: the deque's own iterator (PySequence_List dispatches to an overriding __iter__)." },
  { id := "sequences-deque-sizeof", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque___sizeof___impl"]
    statement := "For every deque, __sizeof__() is the type's basic size plus 528 bytes per block from leftblock to rightblock inclusive (at least one block), the assert at :1795-1796 holds, every item lies in a counted block and the last item in the last one."
    source := "invariant: the C assert at Modules/_collectionsmodule.c:1795-1796; block layout :103-125", status := .proven
    prop := ``DequeSizeof, thm := some ``dequeSizeof_proven
    notes := "sizeof(block) = 528 is the LP64 value; the difftest reads the block count back from __sizeof__() after every operation." },
  { id := "sequences-deque-compare-reentrant", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_richcompare"]
    statement := "deque_richcompare, whole body: a non-deque operand gives NotImplemented with nothing called. For every pair of deques (distinct or the same object), op, and element comparisons that may raise or run any code on either deque: v is w gives True for == and False for !=, different lengths False/True, before any element is compared; otherwise, for every position k such that the == comparisons before it returned true and left both deques alone, a raising == at k raises, a false == returns op's comparison of that pair, a true == after moving v's mutation counter (or w's, v untouched) raises RuntimeError('deque mutated during iteration'), and when one deque ends at k the result is op applied to len(v) and len(w)."
    source := "Modules/_collectionsmodule.c:1664-1740; Doc/library/stdtypes.rst (sequence comparison); invariant: a mutation during iteration is detected, no stale block is read", status := .proven
    prop := ``DequeCompareRe, thm := some ``dequeCompareRe_proven
    notes := "Scope: the deques' own iterators (a subclass overriding __iter__ is out of scope). Wrong functions that fail: TypeError or False for a non-deque operand (first conjunct), the switch with < and > swapped (lenCmp end clause), a loop that ignores the state check (RuntimeError clauses), returning the == result instead of op's for the first unequal pair. Smoke-tested on 3.15.2: deque.__OP__(d, [..]/(..)) is NotImplemented for all six ops;  __eq__ clearing or appending to either deque, at the first and the last pair, raising, and returning false after a mutation." },
  { id := "sequences-deque-compare-seq", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_richcompare"]
    statement := "For every pair of deques (distinct or the same object) and element comparisons that do not touch them, when the shortcuts do not decide, deque_richcompare returns True/False as the lexicographic comparison of list(v) and list(w) by first difference gives (the lengths deciding when one is a prefix), or its exception."
    source := "Doc/library/stdtypes.rst, Comparisons: sequences of the same type compare lexicographically", status := .proven
    prop := ``DequeCompareSeq, thm := some ``dequeCompareSeq_proven },
  { id := "sequences-deque-dealloc", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_dealloc"]
    statement := "deque_dealloc, whole body, for an exact deque, every world, item and type-release hooks, weak reference list, leftblock presence and newblock outcome: the callbacks of the weak references to the deque all run first, each on a reference already dead, in list order (newest first), in the world the previous one left, their exceptions reported to sys.unraisablehook in order without stopping the rest; only then are the items dropped, left to right (right to left when deque_clear's newblock fails), none without a block; then the type is released."
    source := "Modules/_collectionsmodule.c:1546-1566, :721-803 (deque_clear); Objects/weakrefobject.c:1036-1117 (PyObject_ClearWeakRefs); Include/internal/pycore_weakref.h:46-52", status := .proven
    prop := ``DequeDealloc, thm := some ``dequeDealloc_proven
    notes := "Scope: an exact deque (a subclass goes through subtype_dealloc); dropping an item and Py_DECREF(tp) are hooks (finalization scope limit); freeblock, PyMem_Free and tp_free release memory. Wrong functions that fail the witnesses: items dropped before the callbacks, callbacks oldest first, a loop that stops at the first raising callback, items dropped right to left on the normal path. Smoke-tested on 3.15.2: callbacks 3 (raises), 2, 0 (raises) run in that order on dead references with ValueError 3 then 0 reported, then the items' __del__ 0, 1, 2; 70 items finalize in order across blocks. Difftested (fn deque_dealloc)." },
  { id := "sequences-deque-init", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_new", "deque_init_impl"]
    statement := "A new deque is empty, unbounded (maxlen None before __init__) and centred in its block. For every deque d (not only a fresh one): d.__init__(xs, maxlen) empties d first and then holds the last maxlen items of xs; an iterator raising e after xs raises e with those items kept; an invalid maxlen raises before anything is cleared; d.__init__() without an iterable empties d without moving an empty deque's block indices, unlike d.__init__([])."
    source := "Doc/library/collections.rst:463-485; invariant: re-initialisation", status := .proven
    prop := ``DequeInit, thm := some ``dequeInit_proven },
  { id := "sequences-deque-search-reentrant", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_count_impl", "deque_contains_lock_held", "deque_contains", "deque_index_impl",
      "deque_remove_impl"]
    statement := "For every deque, value and __eq__ that may raise or run code on the deque, and every k < len(d) with the comparisons before k false and harmless: a comparison with item k raising e makes count, in, index and remove raise e; one returning c after changing the deque's mutation counter makes count raise RuntimeError('deque mutated during iteration'), in/index return the match when c is true and raise that RuntimeError otherwise, and remove raise IndexError('deque mutated during iteration') whatever c is."
    source := "invariant: exceptions propagate; the C checks (:1175-1183, :1210-1217, :1307-1315, :1474-1484)", status := .proven
    prop := ``DequeSearchRe, thm := some ``dequeSearchRe_proven
    notes := "index is stated for deque_index_impl(d, v, 0, len(d)), after the argument conversion that sequences-index-agree covers." },
  { id := "sequences-deque-concat-args", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_concat_lock_held", "deque_concat"]
    statement := "For every deque d and every right operand: a non-deque raises TypeError('can only concatenate deque (not \"T\") to deque'), an instance check that raises propagates, and an instance (a deque or an object whose __class__ claims deque) is iterated into a copy of d: the last d.maxlen items of list(d) + its items with d's maxlen and type, its exception when the iteration raises, TypeError when it is not iterable."
    source := "Doc/library/collections.rst:599-600; invariant: exceptions propagate", status := .proven
    prop := ``DequeConcatArgs, thm := some ``dequeConcatArgs_proven },
  { id := "sequences-deque-mul", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_repeat"]
    statement := "For every deque and every int n in Py_ssize_t whose repeated result list(d)*n, cut to the last maxlen items, has at most sys.maxsize items (always for bounded deques), d * n succeeds with exactly those items."
    source := "Doc/library/collections.rst:479-482, 599-600", status := .refuted
    prop := ``DequeMul, thm := some ``dequeMul_refuted
    bug := some "sequences-deque-imul-maxlen-memoryerror"
    notes := "deque([1, 2], maxlen=3) * 2**62 raises MemoryError: deque_repeat copies and calls deque_inplace_repeat_lock_held, whose overflow guard precedes the maxlen reduction." },
  { id := "sequences-deque-mul-checked", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_repeat"]
    statement := "For every deque (maxlen a Py_ssize_t) and n in Py_ssize_t with len(d) <= 1 or len(d) * n <= sys.maxsize, d * n holds the last maxlen items of list(d) * n with d's maxlen and the invariant; n outside Py_ssize_t raises OverflowError."
    source := "Doc/library/collections.rst:479-482, 599-600", status := .proven
    prop := ``DequeMulChecked, thm := some ``dequeMulChecked_proven },
  { id := "sequences-deque-construct", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_init_impl", "deque_get_maxlen"]
    statement := "deque(xs, maxlen) holds xs (maxlen None) or the last maxlen items of xs (0 <= maxlen <= sys.maxsize); a negative maxlen raises ValueError and one outside Py_ssize_t OverflowError."
    source := "Doc/library/collections.rst:463-485", status := .proven
    prop := ``DequeConstruct, thm := some ``dequeConstruct_proven },
  { id := "sequences-deque-rotate-loop", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["_deque_rotate", "deque_rotate_impl"]
    statement := "For every non-empty deque and every int n: rotate(n) raises OverflowError exactly outside Py_ssize_t, and otherwise leaves the same items as n repetitions of d.appendleft(d.pop()) (or -n of d.append(d.popleft())), keeping the block layout invariant, for n of any size and sign."
    source := "Doc/library/collections.rst:578-585", status := .proven
    prop := ``RotateLoop, thm := some ``rotateLoop_proven
    notes := "Covers the C normalisation with truncating %, both chunked block loops (m = min(n, rightindex+1, leftindex) etc.), and the block allocation/free bookkeeping." },
  { id := "sequences-subscript-agree", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_item_lock_held", "deque_item", "deque_ass_item_lock_held", "deque_ass_item",
      "deque_del_item", "valid_index", "list_subscript", "list_ass_item_lock_held"]
    statement := "For every element type and every int i (any size): l[i], l[i] = v, del l[i], d[i], d[i] = v and del d[i] add len to a negative index and act on exactly item i when it is in range, raise IndexError otherwise (messages per type), and the deque's left/right block walks reach item i."
    source := "invariant: sequence indexing; Doc/builtins/stdtypes.rst:1513-1520", status := .proven
    prop := ``SubscriptAgree, thm := some ``subscriptAgree_proven },
  { id := "sequences-index-agree", pyFile := "Objects/listobject.c"
    pyFns := ["list_index_impl", "deque_index_impl"]
    statement := "For every element type, every equality function, every list l (len <= sys.maxsize) and any int start/stop: list.index and deque.index return the first matching position in range(*slice(start, stop).indices(len(l))) or raise ValueError."
    source := "list/array/deque index docstrings; Doc/builtins/stdtypes.rst common sequence s.index(x[, i[, j]])", status := .proven
    prop := ``IndexAgree, thm := some ``indexAgree_proven
    notes := "The deque's whole-block skip loop is covered." },
  { id := "sequences-insert-agree", pyFile := "Objects/listobject.c"
    pyFns := ["list_insert_impl", "ins1", "deque_insert_impl"]
    statement := "For every element type, list l, int i and x: deque.insert (deque not full) gives list.insert's result for every i; a full bounded deque raises IndexError('deque already at its maximum size')."
    source := "Doc/library/collections.rst:543-548; invariant: same method, three types", status := .proven
    prop := ``InsertAgree, thm := some ``insertAgree_proven },
  { id := "sequences-insert-is-slice-assign", pyFile := "Objects/listobject.c"
    pyFns := ["list_insert_impl", "list_ass_subscript_lock_held"]
    statement := "For every list l and every int i, l.insert(i, x) has the same effect as l[i:i] = [x]."
    source := "Doc/builtins/stdtypes.rst:1612-1615", status := .refuted
    prop := ``InsertIsSliceAssign, thm := some ``insertIsSliceAssign_refuted
    bug := some "sequences-insert-huge-index-vs-slice"
    notes := "|i| >= 2**63: insert raises OverflowError (Py_ssize_t clinic converter), the slice assignment clips. Very low value." },
  { id := "sequences-insert-is-slice-assign-ssize", pyFile := "Objects/listobject.c"
    pyFns := ["list_insert_impl", "list_ass_subscript_lock_held"]
    statement := "For every list l and every int i inside Py_ssize_t, l.insert(i, x) has the same effect as l[i:i] = [x]."
    source := "Doc/builtins/stdtypes.rst:1612-1615", status := .proven
    prop := ``InsertIsSliceAssignSsize, thm := some ``insertIsSliceAssignSsize_proven },
  { id := "sequences-pop-remove-count-agree", pyFile := "Objects/listobject.c"
    pyFns := ["list_pop_impl", "deque_pop_impl", "deque_popleft_impl",
      "list_remove_impl", "deque_remove_impl", "list_count_impl", "deque_count_impl",
      "deque_contains", "deque_contains_lock_held"]
    statement := "For every element type, equality function, list l and optional int i: deque.pop()/popleft() equal list.pop()/pop(0) up to the empty-sequence message; remove(x) deletes the first equal item in both (ValueError otherwise); count(x) and x in d agree."
    source := "invariant: same methods, three types; Doc/builtins/stdtypes.rst:1622-1635", status := .proven
    prop := ``PopRemoveCountAgree, thm := some ``popRemoveCountAgree_proven },
  { id := "sequences-list-slice-assign", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript_lock_held", "list_ass_slice_lock_held", "adjust_slice_indexes"]
    statement := "For every list (len <= sys.maxsize), every slice with int/None parts (any size, step 0 included) and every t: l[s] = t raises ValueError for step 0; with (a, b, c) = s.indices(len(l)) and L = len(range(a, b, c)), step 1 replaces l[a:max(a, b)] by t, any other step raises ValueError unless len(t) == L and replaces l[a + k*c] by t[k]."
    source := "Doc/reference/simple_stmts.rst (slicing targets); Doc/builtins/stdtypes.rst:1520-1546 note (1)", status := .proven
    prop := ``ListSliceAssign, thm := some ``listSliceAssign_proven },
  { id := "sequences-array-slice-assign-agree", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_subscr"]
    statement := "For every array without exported buffers (any typecode), slice and same-typecode array t, a[s] = t gives the same items as list slice assignment, or an exception of the same class."
    source := "Doc/builtins/stdtypes.rst:1528-1546 note (1); Doc/library/array.rst (arrays behave like lists)", status := .refuted
    prop := ``ArraySliceAssignAgree, thm := some ``arraySliceAssignAgree_refuted
    bug := some "sequences-array-extended-slice-empty-deletes"
    notes := "a[::2] = array('b') deletes the slice; list raises ValueError. bytearray behaves like array." },
  { id := "sequences-array-slice-assign-agree-nonempty", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_subscr"]
    statement := "For every array, slice and non-empty same-typecode array t, a[s] = t agrees with list slice assignment (same items, or an exception of the same class)."
    source := "Doc/library/array.rst (arrays behave like lists)", status := .proven
    prop := ``ArraySliceAssignAgreeNonempty, thm := some ``arraySliceAssignAgreeNonempty_proven },
  { id := "sequences-array-range-check", pyFile := "Modules/arraymodule.c"
    pyFns := ["b_setitem", "BB_setitem", "h_setitem", "HH_setitem", "i_setitem", "II_setitem",
      "l_setitem", "LL_setitem", "q_setitem", "QQ_setitem", "ins1", "ins", "array_resize",
      "array_array_append_impl", "array_array_insert_impl", "array_new"]
    statement := "For every integer typecode (b B h H i I l L q Q), every array and every object with __index__ value v: append, insert (index in Py_ssize_t), a[j] = v (valid j) and array(tc, xs) store exactly v when it fits the C type's range and raise OverflowError (array unchanged) otherwise."
    source := "Doc/library/array.rst (value ranges of the typecodes); invariant: no silent truncation", status := .proven
    prop := ``ArrayRangeCheck, thm := some ``arrayRangeCheck_proven
    notes := "'b' rejects 128..32767 with 'signed char is greater than maximum' but larger values with the 'signed short integer' message of PyArg_Parse('h'); class is OverflowError throughout." },
  { id := "sequences-array-subscript", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_subscr", "array_ass_subscr", "array_item", "array_ass_item", "getarrayitem",
      "array_del_slice", "array_length", "setarrayitem"]
    statement := "For every array and int i: a[i], a[i] = v and del a[i] are the list operations on the stored values, with IndexError out of range; the sq_item and sq_ass_item slots do the same."
    source := "invariant: sequence indexing", status := .proven
    prop := ``ArraySubscript, thm := some ``arraySubscript_proven },
  { id := "sequences-array-insert-agree", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_insert_impl", "ins", "ins1"]
    statement := "For every array without exported buffers, int i and storable v: a.insert(i, v) gives list.insert on the stored values, OverflowError outside Py_ssize_t included."
    source := "Doc/library/array.rst insert; invariant: same method as list", status := .proven
    prop := ``ArrayInsertAgree, thm := some ``arrayInsertAgree_proven },
  { id := "sequences-array-search-agree", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_index_impl", "array_array_count_impl", "array_contains",
      "array_array_remove_impl", "array_array_pop_impl", "getarrayitem", "array_del_slice"]
    statement := "For every array whose items decode and every pure equality test: index, count, in, remove and pop agree with the list operations (up to messages)."
    source := "invariant: same methods as list", status := .proven
    prop := ``ArraySearchAgree, thm := some ``arraySearchAgree_proven
    notes := "array.index does not clip a negative stop at 0, which is harmless." },
  { id := "sequences-array-non-index-item", pyFile := "Modules/arraymodule.c"
    pyFns := ["b_setitem", "BB_setitem", "h_setitem", "HH_setitem", "i_setitem", "II_setitem",
      "l_setitem", "LL_setitem", "q_setitem", "QQ_setitem"]
    statement := "For every integer typecode, a value without __index__ raises the exception of the __index__ conversion."
    source := "invariant", status := .proven
    prop := ``ArrayNonIndexItem, thm := some ``arrayNonIndexItem_proven },
  { id := "sequences-array-get-set", pyFile := "Modules/arraymodule.c"
    pyFns := ["b_getitem", "b_setitem", "BB_getitem", "BB_setitem", "h_getitem", "h_setitem",
      "HH_getitem", "HH_setitem", "i_getitem", "i_setitem", "II_getitem", "II_setitem",
      "l_getitem", "l_setitem", "LL_getitem", "LL_setitem", "q_getitem", "q_setitem",
      "QQ_getitem", "QQ_setitem", "getarrayitem"]
    statement := "For every integer typecode and every value in its range, storing and reading give the same value."
    source := "invariant", status := .proven
    prop := ``ArrayGetSet, thm := some ``arrayGetSet_proven },
  { id := "sequences-array-char-items", pyFile := "Modules/arraymodule.c"
    pyFns := ["u_getitem", "u_setitem", "w_getitem", "w_setitem"]
    statement := "u and w store the code point of a one-character str and read the same character back; anything else raises TypeError; a stored value outside [0, 0x10FFFF] raises ValueError on reading."
    source := "Doc/library/array.rst typecode table", status := .proven
    prop := ``ArrayCharDouble, thm := some ``arrayCharDouble_proven
    notes := "The d clause of this property is about bit patterns only; f and d are open in sequences-array-float-items." },
  { id := "sequences-array-float-items", pyFile := "Modules/arraymodule.c"
    pyFns := ["f_getitem", "f_setitem"]
    statement := "Every bit pattern stored in an f or d array reads as a float and stores back unchanged."
    source := "invariant", status := .refuted
    prop := ``ArrayFloatItems, thm := some ``arrayFloatItems_refuted
    bug := some "sequences-array-float-narrowing"
    notes := "The f signalling NaN 0x7f800001 comes back as 0x7fc00001: f_getitem widens with a C (double) cast and f_setitem narrows with (float). sequences-array-float-round-trip is the exact statement. Reproduces on main." },
  { id := "sequences-array-float-round-trip", pyFile := "Modules/arraymodule.c"
    pyFns := ["e_getitem", "e_setitem", "f_getitem", "f_setitem", "d_getitem", "d_setitem",
      "cf_getitem", "cf_setitem", "cd_getitem", "cd_setitem"]
    statement := "For every bit pattern an e, f, d, Zf or Zd item can hold, a[i] reads it through the getitem's C conversion (PyFloat_Unpack2, (double), the double itself, the parts) and a[i] = a[i] stores it back; the only change is the quiet bit of a signalling NaN of e or f (or of a Zf part), which goes through a C float."
    source := "invariant: reading and storing an item is the identity", status := .proven
    prop := ``ArrayFloatRoundTrip, thm := some ``arrayFloatRoundTrip_proven
    notes := "The 65536 binary16 patterns are checked by the kernel (HalfTrip.lean); binary32 is proven by exponent class (ArrayFloat.lean)." },
  { id := "sequences-array-float-conv", pyFile := "Modules/arraymodule.c"
    pyFns := ["e_setitem", "f_setitem", "d_setitem", "cf_setitem", "cd_setitem"]
    statement := "For every object v (user classes with any __float__, __index__ and __complex__ that may raise or return any class): d stores PyFloat_AsDouble(v), f its binary32 rounding, e PyFloat_Pack2 of that binary32, Zd the parts of PyComplex_AsCComplex(v) and Zf their roundings; a failed conversion raises its exception before the index check; PyFloat_AsDouble and PyComplex_AsCComplex take the value of a float or complex (subclass) instance, else __complex__ (Zf, Zd only), __float__ (its result checked, a subclass result after a DeprecationWarning that may raise), __index__, or TypeError."
    source := "Doc/c-api/float.rst:45-55; Doc/c-api/complex.rst:105-120; Python/getargs.c:922-951", status := .proven
    prop := ``ArrayFloatConv, thm := some ``arrayFloatConv_proven
    notes := "Scope: a conversion method that mutates the array is not modelled (the idxOk flag of tcSetitem stands for it)." },
  { id := "sequences-array-half-struct", pyFile := "Modules/arraymodule.c"
    pyFns := ["e_setitem"]
    statement := "array('e', [x]).tobytes() == struct.pack('<e', x) for every float x, OverflowError included."
    source := "Doc/library/array.rst:44-45, 74-79 (_Float16); twin: PyFloat_Pack2 of the double, as struct does", status := .refuted
    prop := ``ArrayHalfStruct, thm := some ``arrayHalfStruct_refuted
    bug := some "sequences-array-float-narrowing"
    notes := "x = 1 + 2**-11 + 2**-40: the C float step lands on a binary16 tie, so array gives 1.0, struct 1.0009765625. Also [65519.998046875, 65520) raises OverflowError (struct gives 65504) and 1e300 stores inf. Fixed on main by gh-156869." },
  { id := "sequences-array-single-struct", pyFile := "Modules/arraymodule.c"
    pyFns := ["f_setitem"]
    statement := "array('f', [x]).tobytes() == struct.pack('<f', x) for every float x, OverflowError included."
    source := "twin: PyFloat_Pack4 of the double, as struct does", status := .refuted
    prop := ``ArraySingleStruct, thm := some ``arraySingleStruct_refuted
    bug := some "sequences-array-float-narrowing"
    notes := "1e300 is stored as inf where struct raises OverflowError (python/cpython#156865, fixed on main after 3.15.2)." },
  { id := "sequences-array-richcompare", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_richcompare"]
    statement := "For every operator and every two arrays whose items decode, of any typecodes, v <op> w equals list(v) <op> list(w) (list_richcompare on the items: NaN unequal, -0.0 == 0.0, int == float, complex unordered): the compareitems fast path agrees with the item-by-item path; two arrays of one integer or character typecode compare their stored C values in integer order, also when an item does not decode; a non-array operand gives NotImplemented."
    source := "Doc/library/stdtypes.rst (sequences compare lexicographically); twin: fast path vs item-by-item path", status := .proven
    prop := ``ArrayRichcompare, thm := some ``arrayRichcompare_proven },
  { id := "sequences-array-fromfile-doc", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromfile_impl"]
    statement := "For a file holding k whole items, a.fromfile(f, n) appends n items, or, when k < n, the k items and raises EOFError."
    source := "Doc/library/array.rst:208-213", status := .refuted
    prop := ``ArrayFromFileDoc, thm := some ``arrayFromFileDoc_refuted
    bug := some "sequences-array-fromfile-partial-item"
    notes := "A file that ends inside an item gives ValueError and inserts nothing. Reproduces on main." },
  { id := "sequences-array-fromfile", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromfile_impl"]
    statement := "a.fromfile(f, n) for every read callback (raising, returning any object, changing the array): n is refused (TypeError, OverflowError, ValueError for negative, MemoryError past PY_SSIZE_T_MAX bytes) before read is called; read's exception propagates; a non-bytes result raises TypeError; a length that is not a multiple of the item size raises ValueError and appends nothing; otherwise all items read are appended to the array as read left it, then EOFError unless exactly n items came; BufferError if read left a buffer exported. For a bytes subclass the EOFError test uses len(b) and the items come from its buffer (__buffer__): its exception propagates, an item size other than 1 is TypeError, and the buffer is appended whatever len(b) says; the buffer is released (running __release_buffer__, which may change the array; its exception is only reported) before the EOFError test."
    source := "Doc/library/array.rst:208-213; Modules/clinic/arraymodule.c.h:412-427", status := .proven
    prop := ``ArrayFromFile, thm := some ``arrayFromFile_proven },
  { id := "sequences-array-frombytes-buffer", pyFile := "Modules/arraymodule.c"
    pyFns := ["frombytes", "array_array_frombytes_impl"]
    statement := "a.frombytes(arg) for every argument whose __buffer__ and __release_buffer__ may raise and change the array: a raising __buffer__ propagates with nothing released; otherwise every exit releases the buffer last (after the copy, on the array as frombytes leaves it) and the release does not change the outcome: item size not 1 is TypeError, a length not a multiple of the item size ValueError, an item count past the Py_ssize_t limits MemoryError, a non-empty view while the array is exported BufferError (nothing copied), an empty view success even while exported, otherwise the view's items are appended."
    source := "Doc/library/array.rst frombytes; Objects/typeobject.c:11516-11590 (release errors are unraisable)", status := .proven
    prop := ``ArrayFromBytesCall, thm := some ``arrayFromBytesCall_proven },
  { id := "sequences-array-tofile", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_tofile_impl"]
    statement := "For every write callback that leaves the array alone and may raise at any call, a.tofile(f) writes the 64 KiB blocks of a.tobytes() in order, one call each, stopping after the first call that raises with its exception; the blocks put together are a.tobytes(); an empty array writes nothing."
    source := "Doc/library/array.rst:270-284 (tobytes is what tofile writes)", status := .proven
    prop := ``ArrayToFile, thm := some ``arrayToFile_proven },
  { id := "sequences-array-tofile-safe", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_tofile_impl"]
    statement := "For every write callback, a.tofile(f) reads only inside the array (its outcome is never C undefined behaviour)."
    source := "invariant: no out-of-bounds read", status := .refuted
    prop := ``ArrayToFileSafe, thm := some ``arrayToFileSafe_refuted
    bug := some "sequences-array-tofile-reentrant-write"
    notes := "A write that clears the array makes the next block a read at NULL + 65536 (SIGSEGV). Duplicate of python/cpython#142884, open; reproduces on main." },
  { id := "sequences-array-repr-names", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_repr"]
    statement := "For every array of a numeric typecode whose items decode, the only names in repr(a) are the type, inf and nan, so eval with those defined can read it back."
    source := "Doc/library/array.rst:298-307", status := .refuted
    prop := ``ArrayReprNames, thm := some ``arrayReprNames_refuted
    bug := some "sequences-array-repr-complex-names"
    notes := "array('Zd', [complex(0, inf)]) prints as array('Zd', [infj]). The model prints floats and complex numbers with Binary64.float_repr and complex_repr and strs with UnicodeObj.unicodeRepr." },
  { id := "sequences-array-repr-text", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_repr"]
    statement := "repr(a), with T the type's name and c the typecode: T('c') for an empty array; for a numeric typecode T('c', [r1, r2, ...]), the repr of each item in order, or the exception of the first item that does not decode; for u and w T('c', s) with s the repr of the string that tounicode() gives, or its exception."
    source := "arraymodule.c:2702-2727", status := .proven
    prop := ``ReprMend.ArrayReprText, thm := some ``ReprMend.arrayReprText_proven
    notes := "Sequences/ReprMend.lean. Wrong functions refuted there: always array(x), the empty form for every array, [] for an empty one, a w array as a list of numbers. Limits: what an item decodes to and what tounicode() gives are their own rows; the repr of a float or complex is Binary64.float_repr and complex_repr." },
  { id := "sequences-array-repr-w-injective", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_repr"]
    statement := "Two w arrays of the same type whose items decode and whose reprs are equal hold the same characters."
    source := "Doc/library/array.rst:298-307", status := .refuted
    prop := ``ArrayReprWInjective, thm := some ``arrayReprWInjective_refuted
    bug := some "sequences-array-w-tounicode-bom"
    notes := "array('w', '\\ufeffa') and array('w', 'a') both print array('w', 'a')." },
  { id := "sequences-array-del-slice-agree", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_subscr"]
    statement := "For every array without exported buffers and every slice with int/None parts (zero, huge and negative steps, bounds outside Py_ssize_t), del a[s] leaves the same items as del l[s] on the list of its items, or raises the same exception: the step-1 memmove/array_resize, and for any other step the compaction loop over i < slicelength (the list's runs while cur < stop), the tail memmove and the resize."
    source := "twin: array_ass_subscr vs list_ass_subscript_lock_held (Modules/arraymodule.c:2795-2951, deletion :2865-2931; Objects/listobject.c:3773-3836)", status := .proven
    prop := ``ArrayDelSliceAgree, thm := some ``arrayDelSliceAgree_proven
    notes := "The two loop conditions select the same iterations (loops_agree); a negative step is turned into its ascending equivalent with start = start + step*(slicelength-1), which wrap leaves alone. Difftested with delslice on steps around +-n, +-sys.maxsize, +-2**64." },
  { id := "sequences-array-bytes-round-trip", pyFile := "Modules/arraymodule.c"
    pyFns := ["frombytes", "array_array_frombytes_impl", "array_array_tobytes_impl"]
    statement := "For every array b and a of the same typecode without exports: a.frombytes(b.tobytes()) gives a + b; len(b.tobytes()) == len(b) * itemsize; a length not a multiple of itemsize raises ValueError."
    source := "Doc/library/array.rst frombytes, tobytes", status := .proven
    prop := ``ArrayBytesRoundTrip, thm := some ``arrayBytesRoundTrip_proven },
  { id := "sequences-array-byteswap", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_byteswap_impl"]
    statement := "For every array of every typecode, byteswap reverses the bytes of each item (of each part, real part first, for Zf and Zd), keeps the value range and is its own inverse."
    source := "Doc/library/array.rst byteswap", status := .proven
    prop := ``ArrayByteswap, thm := some ``arrayByteswap_proven },
  { id := "sequences-array-concat", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_concat", "array_inplace_concat", "array_do_extend", "array_array_extend_impl"]
    statement := "a + b, a += b and a.extend(b) for arrays of the same typecode give the items of a then b; other typecodes and non-arrays raise TypeError."
    source := "Doc/library/array.rst extend; invariant", status := .proven
    prop := ``ArrayConcat, thm := some ``arrayConcat_proven },
  { id := "sequences-array-iter-extend", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_iter_extend", "array_array_extend_impl"]
    statement := "a.extend(iterable) stores items one by one: a refused item or a raising iterator leaves the earlier items appended; a non-iterable raises TypeError."
    source := "Doc/library/array.rst extend", status := .refuted
    prop := ``ArrayIterExtend, thm := some ``arrayIterExtend_refuted
    bug := some "sequences-array-e-ins1-overflow-keeps-slot"
    notes := "array('e').extend([65536.0]) raises OverflowError and leaves one uninitialised item." },
  { id := "sequences-array-iter-extend-exact", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_iter_extend", "array_array_extend_impl"]
    statement := "a.extend(iterable), for every typecode, leaves the items stored one by one, plus the slot of an e item that passed the check of setitem(self, -1, v) and was refused by the store; for every other typecode a refused item or a raising iterator leaves exactly the earlier items; a non-iterable raises TypeError."
    source := "Doc/library/array.rst extend", status := .proven
    prop := ``ArrayIterExtendExact, thm := some ``arrayIterExtendExact_proven },
  { id := "sequences-array-ins1-atomic", pyFile := "Modules/arraymodule.c"
    pyFns := ["ins1", "ins", "array_array_append_impl", "array_array_insert_impl", "e_setitem"]
    statement := "For every array without exported buffers, a.append(v) or a.insert(i, v) that raises leaves the array as it was."
    source := "invariant: a failed call changes nothing", status := .refuted
    prop := ``ArrayIns1Atomic, thm := some ``arrayIns1Atomic_refuted
    bug := some "sequences-array-e-ins1-overflow-keeps-slot"
    notes := "array('e').append(65536.0): setitem(self, -1, v) packs nothing, the store after the resize raises OverflowError." },
  { id := "sequences-array-ins1-failure", pyFile := "Modules/arraymodule.c"
    pyFns := ["ins1", "ins", "array_array_append_impl", "array_array_insert_impl"]
    statement := "For every typecode but e, append and insert of a value the store refuses raise its exception and leave the array as it was; a value that passes the first check and is refused by the store is an e item, and append raises with a new last slot."
    source := "invariant: a failed call changes nothing", status := .proven
    prop := ``ArrayIns1Failure, thm := some ``arrayIns1Failure_proven },
  { id := "sequences-array-ins1-reentrant", pyFile := "Modules/arraymodule.c"
    pyFns := ["ins1", "ins", "array_array_append_impl", "array_resize"]
    statement := "For every array without exported buffers and every item whose first conversion (__index__, __float__, __complex__) may run code that changes the array, a successful a.append(v) leaves exactly one item more than that code left."
    source := "invariant: append adds one item to the array (Doc/library/array.rst append); no read of uninitialised memory", status := .refuted
    prop := ``ArrayIns1Reentrant, thm := some ``arrayIns1Reentrant_refuted
    bug := some "sequences-array-ins1-stale-size"
    notes := "ins1 reads n = Py_SIZE(self) before the first setitem runs the conversion and resizes to the stale n + 1: a 16-item array whose __index__ clears it gets 17 items, 16 never written. Reproduces on main." },
  { id := "sequences-array-ins1-stale", pyFile := "Modules/arraymodule.c"
    pyFns := ["ins1", "ins", "array_array_append_impl", "array_resize", "array_array_clear_impl"]
    statement := "For every integer typecode, every array of at least 16 items without exports and every x in range, with an item whose __index__ clears the array once and returns x: the clear frees the buffer and a.append(v) succeeds with n + 1 items, the first n the cells array_resize(self, n+1) obtained from a NULL buffer (uninitialised in CPython, 0 in the model), the last x."
    source := "Modules/arraymodule.c:862-889, 140-199 (what the code does)", status := .proven
    prop := ``ArrayIns1Stale, thm := some ``arrayIns1Stale_proven },
  { id := "sequences-array-setitem-recheck", pyFile := "Modules/arraymodule.c"
    pyFns := ["b_setitem", "BB_setitem", "h_setitem", "HH_setitem", "i_setitem", "II_setitem",
      "l_setitem", "LL_setitem", "q_setitem", "QQ_setitem"]
    statement := "For every integer typecode, index i >= 0 and item whose __index__ runs code leaving the array a' and returns x: if i is no longer inside a' (or a' has no buffer) setitem raises the conversion's own OverflowError when x fails a check that precedes CHECK_ARRAY_BOUNDS, else IndexError('array assignment index out of range') (also for x that b's later signed-char check refuses), storing nothing; inside a' it stores the converted x into a'."
    source := "invariant: CHECK_ARRAY_BOUNDS after the conversion (arraymodule.c:217-238); Python/getargs.c, Objects/longobject.c for the conversion's messages", status := .proven
    prop := ``ArraySetitemRecheck, thm := some ``arraySetitemRecheck_proven },
  { id := "sequences-array-fromlist-live", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromlist_impl"]
    statement := "For every array without exports and every two-item list whose first item's conversion leaves any array b with a buffer and more than len(a) items (the second changing nothing): item 0 is stored at len(a), the index computed before its conversion, and item 1 at len(b) - 1, the live Py_SIZE - n + i; so a grown array keeps never-written cells between them (python/cpython#152166)."
    source := "Modules/arraymodule.c:1867-1880 (what the code does)", status := .proven
    prop := ``ArrayFromListLive, thm := some ``arrayFromListLive_proven
    notes := "array('q', [1, 2]) with an __index__ that appends a zero item gives [1, 2, 5, <uninitialised>, 6] on 3.15.2 (0xCDCD... under PYTHONMALLOC=debug); that is open gh-152166, not a new record." },
  { id := "sequences-array-fromlist-clear", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromlist_impl", "array_resize", "array_array_clear_impl"]
    statement := "For every integer typecode, array of old items without exports and list of n items with old + n >= 16 whose first item's conversion clears the array and returns any int x: fromlist raises the conversion's OverflowError (a check before CHECK_ARRAY_BOUNDS) or IndexError('array assignment index out of range'), and the restore array_resize(self, old) leaves old items reallocated from a NULL buffer (uninitialised in CPython, 0 in the model)."
    source := "Modules/arraymodule.c:1852-1883, 140-199, 217-238 (what the code does)", status := .proven
    prop := ``ArrayFromListClear, thm := some ``arrayFromListClear_proven },
  { id := "sequences-array-fromlist-restore", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromlist_impl", "array_resize"]
    statement := "For every array without exports and every list whose first item's conversion may change the array, a fromlist whose first store fails leaves no more items than the conversion left."
    source := "invariant: the restore only undoes fromlist's growth; Doc/library/array.rst fromlist (unchanged on error); no read of uninitialised memory", status := .refuted
    prop := ``ArrayFromListRestore, thm := some ``arrayFromListRestore_refuted
    bug := some "sequences-array-fromlist-restore-stale"
    notes := "array('q', range(16)) and an item whose __index__ clears it: IndexError and 16 never-written items. Reproduces on main." },
  { id := "sequences-array-fromlist-guard", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromlist_impl"]
    statement := "For every integer typecode and array without exports: a first item whose conversion appends to the list is stored, then fromlist raises RuntimeError('list changed size during iteration') and the array gets its old items back; a first item whose conversion fails raises its exception with the old items back; while a buffer is exported, a non-empty list raises BufferError before any conversion."
    source := "Modules/arraymodule.c:1852-1883; Doc/library/array.rst:218-219 (unchanged on error)", status := .proven
    prop := ``ArrayFromListGuard, thm := some ``arrayFromListGuard_proven
    notes := "With items whose conversion changes nothing, the re-entrant model arrFromListRe is arrFromList (arrFromListRe_pure), so sequences-array-fromlist applies to it." },
  { id := "sequences-array-exported-resize", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_do_extend", "array_inplace_concat", "array_array_extend_impl", "array_array_remove_impl",
      "array_array_pop_impl", "array_array_fromunicode_impl", "array_inplace_repeat", "array_del_slice"]
    statement := "While a buffer is exported: a.extend(b) and a += b for a non-empty same-typecode b raise BufferError after the overflow check; remove raises BufferError after finding the item; pop reads the item (its error first) then raises BufferError; fromunicode of a non-empty str raises BufferError (w: after its MemoryError check); a *= n (n != 1, non-empty) raises the MemoryError of its overflow checks, else BufferError."
    source := "Doc/library/array.rst (buffer protocol); invariant: an exported buffer is never moved", status := .proven
    prop := ``ArrayExportedResize, thm := some ``arrayExportedResize_proven },
  { id := "sequences-array-alloc-limits", pyFile := "Modules/arraymodule.c"
    pyFns := ["newarrayobject_untracked", "newarrayobject", "array_repeat"]
    statement := "newarrayobject refuses exactly the sizes above PY_SSIZE_T_MAX / itemsize with MemoryError and otherwise gives size zeroed items; a * n (non-empty a, n in Py_ssize_t) raises MemoryError when n > PY_SSIZE_T_MAX / len(a), and else when len(a) * n > PY_SSIZE_T_MAX / itemsize."
    source := "invariant: allocation sizes are checked (arraymodule.c:812-814, 1152-1154)", status := .proven
    prop := ``ArrayAllocLimits, thm := some ``arrayAllocLimits_proven
    notes := "A size that passes both checks can still fail in the allocator (array('b', [1]) * 2**62 asks for 4 EiB); the model has no allocator, so that MemoryError is outside it." },
  { id := "sequences-array-search-errors", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_count_impl", "array_contains", "array_array_index_impl", "array_array_remove_impl",
      "getarrayitem"]
    statement := "For every array (items need not decode) and every comparison that may raise: count, in, index() and remove read and compare the items in order and raise the first exception, of a read or of a comparison, comparing no later item; count counts true comparisons, the others stop at the first, remove deleting it."
    source := "invariant: same methods as list (Objects/listobject.c list_count/list_index/list_remove propagate the comparison's error)", status := .proven
    prop := ``ArraySearchErrors, thm := some ``arraySearchErrors_proven
    notes := "For a pure comparison; arrCountRe/arrIndexRe/arrContainsRe/arrRemoveRe with ReCmp.pure equal these (arrCountRe_pure etc.), and sequences-array-search-reentrant covers a comparison that changes the array." },
  { id := "sequences-array-search-reentrant", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_count_impl", "array_array_index_impl", "array_contains", "array_array_remove_impl",
      "getarrayitem", "array_del_slice"]
    statement := "For every array a, index j < len(a) and comparison (__eq__) that may raise and leaves the array alone except at item j, where its code leaves any array b: count, index(), in and remove compare a's items before j, item j, then b's items after j, as many as b has (the size is re-read before every item), so a clearing or shrinking __eq__ ends the loop and a growing one makes it compare the new items; count counts the true comparisons, index and in stop at the first, remove then deletes item j of b with array_del_slice (nothing when b has <= j items, BufferError while b is exported); an exception ends each with the array the code left."
    source := "Modules/arraymodule.c:1399-1400 (\"Use Py_SIZE() for every iteration in case the array is mutated during PyObject_RichCompareBool()\"); invariant: no read outside the array", status := .proven
    prop := ``ArraySearchReentrant, thm := some ``arraySearchReentrant_proven
    notes := "Smoke-tested on 3.15.2: a.count(e) with an __eq__ that clears at call 1 and returns True gives 1 after 2 calls; remove with a clearing __eq__ that returns True returns None and deletes nothing. Difftested with scripted __eq__ (count_eq etc. in sequences_diff.py)." },
  { id := "sequences-array-get-slice", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_subscr"]
    statement := "For every array and slice with a non-zero step, a[s] is a new array.array of the same typecode holding the items at start + k*step for the start, step and length slice.indices gives, through the step-1 memcpy and the size_t cursor loop alike; a zero step raises ValueError; an index key (int, int subclass or __index__ class T) whose __index__ raises raises that, one whose value is outside Py_ssize_t raises IndexError(\"cannot fit 'T' into an index-sized integer\") naming the key's own type cut to 200 bytes, one inside reads array_item at i (+ len(a) if negative); any other key raises TypeError('array indices must be integers')."
    source := "invariant: sequence slicing (Doc/library/stdtypes.rst common sequence operations); twin: memcpy fast path vs cursor loop", status := .proven
    prop := ``ArrayGetSlice, thm := some ``arrayGetSlice_proven },
  { id := "sequences-array-tolist", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_tolist_impl", "getarrayitem"]
    statement := "For every array and typecode, a.tolist() is [a[0], ..., a[len(a)-1]], reading in order, so the first item that does not read (a u/w value outside [0, 0x10FFFF]) raises its ValueError."
    source := "Doc/library/array.rst tolist; twin: tolist vs subscript", status := .proven
    prop := ``ArrayToList, thm := some ``arrayToList_proven },
  { id := "sequences-array-ass-slice-checks", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_subscr"]
    statement := "a[s] = value unpacks the slice first (zero step: ValueError for any value); a non-array value raises TypeError('can only assign array (not \"T\") to array slice'); a[s] = a is the assignment of a copy of a; an array of another typecode raises TypeError (PyErr_BadArgument); while exported, a deletion or a size-changing assignment raises BufferError before anything changes."
    source := "Modules/arraymodule.c:2825-2878; invariant: an exported buffer is never moved", status := .proven
    prop := ``ArrayAssSliceChecks, thm := some ``arrayAssSliceChecks_proven },
  { id := "sequences-array-mformat-slow", pyFile := "Modules/arraymodule.c"
    pyFns := ["typecode_to_mformat_code", "array__array_reconstructor_impl"]
    statement := "For every typecode but u and w, every array a of it (items in range) and every typecode t with another machine format code: _array_reconstructor(type(a), t, typecode_to_mformat_code(a.typecode), a.tobytes()) takes the slow path and decodes each item's bytes as the value a stores: the integer (rebuilt with the widest typecode of that size and signedness) for an integer typecode, the binary16/32/64 value for e/f/d, and the two binary32/64 parts for Zf/Zd."
    source := "twin: typecode_to_mformat_code vs the reconstructor's decoding of mformat_descriptors rows (arraymodule.c:2138-2233, 2339-2544); invariant: pickles load across machine layouts", status := .proven
    prop := ``ArrayMformatSlow, thm := some ``arrayMformatSlow_proven
    notes := "For every audit/warning environment (make_array runs array_new from the audit hook on). u and w: sequences-array-mformat-uw and bugs/sequences-array-mformat-utf-sizes.yaml." },
  { id := "sequences-array-mformat-uw", pyFile := "Modules/arraymodule.c"
    pyFns := ["typecode_to_mformat_code", "array__array_reconstructor_impl"]
    statement := "typecode_to_mformat_code gives u and w the same little-endian code, and for every u or w array holding Unicode scalar values (no surrogate) the reconstructor's slow-path conversion for that code turns a.tobytes() back into the same str, with the same typecode."
    source := "twin: typecode_to_mformat_code vs the reconstructor's decoding of its row (Modules/arraymodule.c:2151-2161, 2465-2484)", status := .proven
    prop := ``ArrayMformatUW, thm := some ``arrayMformatUW_proven
    notes := "Smoke-tested on 3.15.2: array('u'/'w', a str with an astral character).__reduce_ex__(3) carries code 20 (UTF32_LE) and tobytes() decodes as UTF-32-LE. UTF16_LE (18) decodes 'a' to 'a\x00', an integer row to a list, UTF32_BE fails." },
  { id := "sequences-array-ass-item", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_item"]
    statement := "array_ass_item for every array, index and value: outside 0 <= i < len(a) IndexError('array assignment index out of range') for a store and a deletion alike, before the value is looked at; inside, a deletion is array_del_slice(a, i, i+1) and a store raises the setitem's conversion error or sets item i to the converted value."
    source := "Modules/arraymodule.c:1208-1219 (sq_ass_item; reachable through PySequence_SetItem)", status := .proven
    prop := ``ArrayAssItem, thm := some ``arrayAssItem_proven
    notes := "Smoke-tested on 3.15.2 with ctypes PySequence_SetItem/DelItem: indexes 5 and -3 on a 2-item array raise IndexError, 1000 into 'b' OverflowError('signed char is greater than maximum'), 'x' TypeError, array unchanged." },
  { id := "sequences-array-new-fill", pyFile := "Modules/arraymodule.c"
    pyFns := ["setarrayitem", "array_ass_item"]
    statement := "array(typecode, list) and array(typecode, tuple), for every typecode and every list or tuple newarrayobject accepts, fill the new array item by item with setarrayitem from index 0: the first item the setitem refuses raises its exception (array('b', [1000]) raises OverflowError('signed char is greater than maximum')), otherwise the items are the converted values."
    source := "Modules/arraymodule.c:3087-3104, 1222-1229", status := .proven
    prop := ``ArrayNewFill, thm := some ``arrayNewFill_proven },
  { id := "sequences-array-mformat-table", pyFile := "Modules/arraymodule.c"
    pyFns := ["typecode_to_mformat_code"]
    statement := "On a little-endian machine, every typecode's machine format code is in 0..27 and names a little-endian row, and for every typecode but u and w its mformat_descriptors row has the typecode's item size and signedness."
    source := "twin: typecode_to_mformat_code vs the descriptor table (arraymodule.c:770-789, 2096-2129)", status := .proven
    prop := ``ArrayMformatTable, thm := some ``arrayMformatTable_proven },
  { id := "sequences-array-sizeof-exact", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array___sizeof___impl", "array_resize"]
    statement := "a.__sizeof__() is basicsize + allocated * itemsize, and after array_resize to n (no exports, n items fit) allocated is unchanged when the buffer is kept (allocated >= n, shrink by less than 16, a buffer exists), 0 for n == 0, else (n >> 4) + (size < 8 ? 3 : 7) + n."
    source := "Modules/arraymodule.c:2085-2091, 140-199 (difftested against __sizeof__)", status := .proven
    prop := ``ArraySizeofExact, thm := some ``arraySizeofExact_proven
    notes := "The source comment's growth pattern (0, 4, 8, 16, 25, 34, 46, ...) is off from 34 on: the code gives 44, which 3.15.2 confirms." },
  { id := "sequences-array-repeat", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_repeat", "array_inplace_repeat", "newarrayobject", "newarrayobject_untracked"]
    statement := "For every array and int n whose result fits: a * n and a *= n give n copies of the items (none for n <= 0), OverflowError outside Py_ssize_t included."
    source := "Doc/library/stdtypes.rst common sequence operations, note (2)", status := .proven
    prop := ``ArrayRepeat, thm := some ``arrayRepeat_proven },
  { id := "sequences-array-clear-copy", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_clear_impl", "array_array___copy___impl", "array_array___deepcopy___impl",
      "array_slice"]
    statement := "clear empties an array, or raises BufferError while exported; copies are array.array with the same typecode and items; array_slice clips its bounds."
    source := "Doc/library/array.rst clear", status := .proven
    prop := ``ArrayClearCopy, thm := some ``arrayClearCopy_proven
    notes := "copy.copy of a subclass gives a plain array: python/cpython#152042." },
  { id := "sequences-array-fromlist", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromlist_impl", "array_array_tolist_impl", "getarrayitem"]
    statement := "a.fromlist(l) is all or nothing; a.tolist() on an integer typecode gives the items."
    source := "Doc/library/array.rst fromlist", status := .proven
    prop := ``ArrayFromList, thm := some ``arrayFromList_proven },
  { id := "sequences-array-reverse", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_reverse_impl"]
    statement := "For every array, a.reverse() reverses the items and changes nothing else."
    source := "Doc/library/array.rst reverse", status := .proven
    prop := ``ArrayReverse, thm := some ``arrayReverse_proven },
  { id := "sequences-array-attrs", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_resize", "newarrayobject", "newarrayobject_untracked", "array_length",
      "array_array___sizeof___impl", "array_array_buffer_info_impl", "array_get_typecode",
      "array_get_itemsize"]
    statement := "array_resize and newarrayobject keep len <= allocated and a NULL buffer only when empty, so __sizeof__ covers the items, buffer_info is consistent, typecode names the descriptor and len(tobytes()) == len * itemsize."
    source := "invariant", status := .proven
    prop := ``ArrayAttrs, thm := some ``arrayAttrs_proven },
  { id := "sequences-array-buffer", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_buffer_getbuf", "array_buffer_relbuf", "array_resize", "ins1",
      "array_array_append_impl", "array_del_slice", "array_array_clear_impl"]
    statement := "memoryview(a) has the array's format, itemsize, length and bytes; releasing restores the array; while exported, size changes raise BufferError."
    source := "Doc/library/array.rst; invariant", status := .proven
    prop := ``ArrayBuffer, thm := some ``arrayBuffer_proven },
  { id := "sequences-array-iterator", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_iter", "arrayiter_next", "array_arrayiterator___setstate___impl"]
    statement := "iter(a) yields the items in order, stays exhausted once exhausted, and __setstate__ of an int clips it to 0 <= i <= len(a) (OverflowError outside Py_ssize_t), ignored once exhausted."
    source := "invariant: iterator protocol", status := .proven
    prop := ``ArrayIterator, thm := some ``arrayIterator_proven },
  { id := "sequences-array-iter-pickle", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_arrayiterator___reduce___impl", "array_arrayiterator___setstate___impl", "array_iter",
      "arrayiter_next"]
    statement := "For every array a and live iterator position 0 <= i <= PY_SSIZE_T_MAX, it.__reduce__() is (iter, (a,), i) and iter(a) then __setstate__(i) yields exactly what it yields; an exhausted iterator reduces to (iter, ((),)); __setstate__ converts its state with PyLong_AsSsize_t before testing ao, so for a live and an exhausted iterator alike a non-int state raises TypeError('an integer is required') and an int outside Py_ssize_t OverflowError, and an int subclass counts by its value."
    source := "invariant: pickle round trip of an iterator; Modules/arraymodule.c:3386-3426; Objects/longobject.c:708-720", status := .proven
    prop := ``ArrayIterPickle, thm := some ``arrayIterPickle_proven
    notes := "Smoke-tested on 3.15.2: __setstate__(1.5), (X with __index__), None raise TypeError on live and exhausted iterators; 2**63 OverflowError on both; True and an int subclass are accepted. Difftested (it_reduce shape, it_roundtrip, it_setstate with non-int states)." },
  { id := "sequences-array-reduce", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array___reduce_ex___impl", "array__array_reconstructor_impl", "make_array",
      "typecode_to_mformat_code"]
    statement := "pickle of an array, for every __dict__ object and every audit hook that lets array.__new__ through (the 'u' warning not an error for a u array): from protocol 3 on, every typecode rebuilds the same type, typecode and items from the native format; below protocol 3 the integer typecodes do so from the list."
    source := "invariant: pickle round trip", status := .proven
    prop := ``ArrayReduce, thm := some ``arrayReduce_proven
    notes := "The other machine formats: sequences-array-mformat-slow, -mformat-uw, -reconstruct-utf; the other paths of __reduce_ex__: sequences-array-reduce-ex; the reconstructor's checks: sequences-array-reconstruct-checks." },
  { id := "sequences-array-reduce-ex", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array___reduce_ex___impl"]
    statement := "a.__reduce_ex__(v), for every array, import outcome, __dict__ lookup outcome and argument: a failed import of _array_reconstructor first; then TypeError('__reduce_ex__ argument should be an integer') for anything but an int or an int-subclass instance (bool included; its value counts, its __index__ is not called), even one with __index__; OverflowError outside a C long; both before __dict__ is looked up; then the __dict__ lookup's exception; else (type(a), (typecode, a.tolist()), dict) below protocol 3, raising tolist's error, and (_array_reconstructor, (type(a), typecode, typecode_to_mformat_code(typecode), a.tobytes()), dict) from 3 on, dict the __dict__ object or None."
    source := "Modules/arraymodule.c:2571-2647; Objects/longobject.c PyLong_AsLongAndOverflow (PyLong_Check takes the object as it is)", status := .proven
    prop := ``ArrayReduceEx, thm := some ``arrayReduceEx_proven
    notes := "Smoke-tested and difftested on 3.15.2 (fn reduce): True, int subclasses with and without a conflicting __index__, 2**63, -2**63-1, floats, str, an __index__ object; subclasses with a __dict__ ({} and {'x': 1}), a __dict__ property raising KeyError (raised) or AttributeError (None); w arrays with an item outside range(0x110000) (tolist's ValueError below protocol 3, bytes from 3 on). The failed import is not difftested (it is cached on first use)." },
  { id := "sequences-array-reconstruct-checks", pyFile := "Modules/arraymodule.c"
    pyFns := ["array__array_reconstructor_impl"]
    statement := "_array_reconstructor for every environment, typecode, code and items: TypeError for a non-type first argument whatever the rest, then TypeError for a type that is not a subtype of array.array, then ValueError for an unknown typecode, then ValueError for a code outside 0..27, then TypeError for non-bytes items; on the fast path a bytes subclass is read through its buffer (__buffer__) by array_new's frombytes, on the slow path through its contents, like exact bytes, where a length that is not a multiple of the row's size raises ValueError."
    source := "Modules/arraymodule.c:2304-2354", status := .proven
    prop := ``ArrayReconstructChecks, thm := some ``arrayReconstructChecks_proven
    notes := "Smoke-tested on 3.15.2: (5, 'x', 99, 'str') raises the first-argument TypeError, (int, 'x', 99, 'str') the subtype TypeError, (array, 'x', 99, 'str') the typecode ValueError, (array, 'i', 99, 'str') the code ValueError, (array, 'i', 8, 'str') the bytes TypeError; a bytes subclass whose __buffer__ gives the bytes 07 00 00 00 rebuilds array('i', [7]) on the fast path and its contents on the slow path. Difftested (fn reconstruct: arraytype int/5/'x', items bytearray/str/None/bytes subclasses with __buffer__, the clinic's str and PyLong_AsInt errors, the audit hook and the 'u' DeprecationWarning as an error)." },
  { id := "sequences-array-buffer-info", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_buffer_info_impl"]
    statement := "For every array (len <= allocated, a NULL buffer only when empty) and buffer address: buffer_info()[1] * itemsize == len(a.tobytes()); buffer_info()[0] is 0 exactly when ob_item is NULL, which happens only for an empty array, and is the buffer's address otherwise; a new array of n items reports (address, n), an empty one (0, 0)."
    source := "Doc/library/array.rst buffer_info; Modules/arraymodule.c:1559-1573", status := .proven
    prop := ``ArrayBufferInfo, thm := some ``arrayBufferInfo_proven
    notes := "A constant non-NULL address fails the 0-iff-NULL clause (array('b') reports 0 on 3.15.2), a constant 0 the address clause, allocated or a byte count as the length the doc clause. The PyLong_From* failures are allocator plumbing. Difftested (buffer_info op and every state's NULL test)." },
  { id := "sequences-array-dealloc", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_dealloc"]
    statement := "array_dealloc, for every world, type-release hook and weak reference list: the callbacks of the weak references to the array all run first, each on a reference already dead, in list order (newest first), in the world the previous one left, their exceptions reported to sys.unraisablehook in order without stopping the rest; only then is the type released."
    source := "Modules/arraymodule.c:893-905; Objects/weakrefobject.c:1016-1117 (PyObject_ClearWeakRefs); Include/internal/pycore_weakref.h:46-52", status := .proven
    prop := ``ArrayDealloc, thm := some ``arrayDealloc_proven
    notes := "Scope: PyMem_Free of the items and tp_free release memory no object refers to; Py_DECREF(tp) is a hook (finalization scope limit); a dying weak reference skipped by _Py_TryIncref and the MemoryError path of PyTuple_New are out. Smoke-tested on 3.15.2: callbacks a (raises), b, c (raises) run c, b, a, all on dead references, with TypeError then ValueError reported. Difftested (fn dealloc: basic references and callbacks that log or raise)." },
  { id := "sequences-array-new-call", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_new"]
    statement := "array_new for every environment, type and arguments: keyword arguments are refused first for array.array and subclasses that keep its __init__; then no argument raises 'at least 1', three or more 'at most 2 ... (N given)' before the typecode is converted; the typecode's TypeError/UnicodeEncodeError/ValueError comes before the audit hook; a refusing audit hook comes before the 'u' warning and the initialiser; the 'u' DeprecationWarning, when an error, is raised for 'u' only; otherwise the initialiser decides."
    source := "Modules/arraymodule.c:3003-3030; Python/getargs.c (_PyArg_NoKeywords, vgetargs1)", status := .proven
    prop := ``ArrayNewCall, thm := some ``arrayNewCall_proven
    notes := "Smoke-tested on 3.15.2: array('i', [1], x=1) and array('u', x=1) under -W error raise the keyword TypeError, a subclass with __init__ accepts x=1; array(5, 1, 2) raises 'at most 2 arguments (3 given)'; with a refusing audit hook array('u') and array('x', 5) raise the hook's error, array(5) the typecode TypeError; array('u', 'a') raises the DeprecationWarning under -W error, array('w', 5) does not." },
  { id := "sequences-array-new-init", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_new"]
    statement := "array_new from the initialiser checks on, for every type, typecode string and initialiser: a str for a typecode other than u/w, and a u/w array, raise their TypeError for every string, bad typecodes included; a non-iterable raises GetIter's TypeError before a bad typecode, which otherwise raises ValueError; bytes go through frombytes, bytes/bytearray subclass instances through their buffer (__buffer__ errors and item sizes included); lists and tuples (subclasses with __getitem__ included) are read with PySequence_GetItem and stored with setarrayitem index by index; an array of the same typecode is copied, one of another typecode iterated."
    source := "Modules/arraymodule.c:3032-3178", status := .proven
    prop := ``ArrayNewInit, thm := some ``arrayNewInit_proven
    notes := "Smoke-tested on 3.15.2: array('x', 'abc') and array('x', array('w', 'a')) raise the str/unicode-array TypeErrors, array('x', 5) 'int' object is not iterable, array('x', iter([1])) the bad-typecode ValueError; a bytes subclass whose __buffer__ gives the bytes 07 00 00 00 builds array('i', [7]), one that raises KeyError raises it; a list subclass with __getitem__ returning 40 + i builds [40, 41]. Difftested (fn array_new: every initialiser kind incl. bytes/bytearray/list/tuple/str subclasses, argument counts, keywords, the audit hook, the 'u' warning as an error)." },
  { id := "sequences-array-new-paths", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_new"]
    statement := "array_new's remaining initialisers, for every type name: a str for w gives the array of its code points (buffer the UCS4 copy, the empty str included); for u the same for a non-empty str and the empty bufferless array for the empty str; a tuple, like a list, for every typecode and length newarrayobject accepts, is stored with setitem item by item, the first refusal raised; any other iterable is fed to array_iter_extend on the new empty array: ins1's first refusal raised, then the iterator's exception (not StopIteration), else the stored items."
    source := "Modules/arraymodule.c:3050-3066, 3072-3104, 3117-3155, 3161-3168", status := .proven
    prop := ``ArrayNewPaths, thm := some ``arrayNewPaths_proven
    notes := "Smoke-tested on 3.15.2: array('w', 'ab') and array('u', 'ab') hold a b; array('w', '').buffer_info()[0] != 0, array('u', '') gives 0; array('b', (1, 1000)) and array('b', iter([1, 1000])) raise OverflowError('signed char is greater than maximum'); a generator yielding 1 then raising KeyError raises it. Difftested (fn array_new: str, str subclass, tuple, iter, iter_raise kinds)." },
  { id := "sequences-array-reconstruct-utf-decode", pyFile := "Modules/arraymodule.c"
    pyFns := ["array__array_reconstructor_impl"]
    statement := "_array_reconstructor's UTF rows, for every environment, array subtype, typecode and scalar-value str s: UTF16_LE/BE turn s.encode('utf-16-le'/'-be') (surrogate pairs, a BOM kept) into make_array(type, typecode, s) when the length passes the row-size check; after the units of such an s a lone low surrogate, a high surrogate at the end or one not followed by a low surrogate raise UnicodeDecodeError; UTF32_BE (and UTF32_LE when it is not the typecode's own code) turn the code points of s into s and raise UnicodeDecodeError for a unit above 0x10FFFF or a surrogate anywhere; make_array then gives w the code points and raises the str TypeError for a typecode other than u/w."
    source := "Modules/arraymodule.c:2350-2354, 2465-2484, 2555; Objects/unicodeobject.c PyUnicode_DecodeUTF16Stateful/DecodeUTF32Stateful (explicit byteorder: no BOM detection)", status := .proven
    prop := ``ArrayReconstructUTFDecode, thm := some ``arrayReconstructUTFDecode_proven
    notes := "Smoke-tested on 3.15.2: (array, 'w', 18/19, 'ab' in UTF-16-LE/BE) -> array('w', 'ab'); an astral character through 18 rebuilds; '\\ufeffx' keeps the mark (tolist); (array, 'b', 18, ...) raises the str TypeError; b'\\x00\\xdca\\x00', b'a\\x00\\x00\\xd8', b'\\x00\\xd8a\\x00' raise UnicodeDecodeError; (array, 'w', 21, 'ab' in UTF-32-BE) -> array('w', 'ab'), units 0x110000 and 0xD800 raise UnicodeDecodeError. Difftested (fn reconstruct with valid encodings and injected bad units)." },
  { id := "sequences-array-ass-subscr-keys", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_ass_subscr"]
    statement := "array_ass_subscr, for every array, key and value (store or deletion): a key that is neither an index nor a slice raises TypeError('array indices must be integers') whatever the value; an index whose __index__ raises raises that; an index key of type T (int, int subclass or __index__ class) whose value is outside Py_ssize_t raises IndexError(\"cannot fit 'T' into an index-sized integer\"), the key's own type cut to 200 bytes; after adding len(a) to a negative index, one outside the array raises IndexError('array assignment index out of range') for store and deletion alike; a valid index deletes as the one-item slice (removing item i without exports) or stores the typecode's setitem of the value; a slice goes to the slice branch with the value as it sees it."
    source := "Modules/arraymodule.c:2795-2836", status := .proven
    prop := ``ArrayAssSubscr, thm := some ``arrayAssSubscr_proven
    notes := "Smoke-tested on 3.15.2: a['x'] = 1, a[1.5] = array('b'), del a['x'], del a[None], a['x'] = 'notarray' raise the TypeError; an __index__ raising KeyError raises it; a[2**70] = 5 and del a[-2**70] the 'cannot fit 'int'' IndexError, a[I(2**100)] = 1, del a[I(J(2**100))] 'cannot fit 'I'' and del a[J(-2**63-1)] 'cannot fit 'J'' (I an __index__ class, J an int subclass), a 201-character class name cut to 200; a[10] = 'x' the out-of-range IndexError. Difftested (setitem, delitem, setslice*, delslice through arrAssSubscr; setitem_bad, delitem_bad; setitem_k, delitem_k with __index__-class and int-subclass keys of huge and in-range values)." },
  { id := "sequences-array-reconstruct-utf", pyFile := "Modules/arraymodule.c"
    pyFns := ["array__array_reconstructor_impl"]
    statement := "_array_reconstructor(array, 'w', UTF32_BE, s.encode('utf-32-be')) rebuilds every surrogate-free s."
    source := "invariant: pickles load across byte orders", status := .refuted
    prop := ``ArrayReconstructUTF, thm := some ``arrayReconstructUTF_refuted
    bug := some "sequences-array-mformat-utf-sizes"
    notes := "Duplicate of python/cpython#155850, open. Reproduces on main." },
  { id := "sequences-array-w-tounicode", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_tounicode_impl"]
    statement := "array('w', s).tounicode() == s for every str s."
    source := "Doc/library/array.rst:291; invariant", status := .refuted
    prop := ``ArrayToUnicodeW, thm := some ``arrayToUnicodeW_refuted
    bug := some "sequences-array-w-tounicode-bom"
    notes := "A leading U+FEFF is dropped and surrogates raise, because byteorder 0 means detect. Reproduces on main." },
  { id := "sequences-array-tounicode-checked", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_tounicode_impl"]
    statement := "tounicode round-trips for w without surrogates or a leading U+FEFF, and for u for every str; other typecodes raise ValueError."
    source := "Doc/library/array.rst:291", status := .proven
    prop := ``ArrayToUnicodeChecked, thm := some ``arrayToUnicodeChecked_proven },
  { id := "sequences-array-w-fromunicode", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromunicode_impl"]
    statement := "a.fromunicode(s) appends the code points of s for every u or w array and every s."
    source := "Doc/library/array.rst:222; invariant: no internal error", status := .refuted
    prop := ``ArrayFromUnicode, thm := some ``arrayFromUnicode_refuted
    bug := some "sequences-array-w-fromunicode-empty"
    notes := "array('w').fromunicode('') raises SystemError. Reproduces on main." },
  { id := "sequences-array-fromunicode-checked", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_fromunicode_impl"]
    statement := "a.fromunicode(s) appends for a u array, or a w array that has a buffer or receives at least one character; other typecodes raise ValueError."
    source := "Doc/library/array.rst:222", status := .proven
    prop := ``ArrayFromUnicodeChecked, thm := some ``arrayFromUnicodeChecked_proven },
  { id := "sequences-defdict-getitem", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["defdict_missing"]
    statement := "dd[key] gives a present value; a missing key raises KeyError(key) without a factory, keeps what a raising factory left, and otherwise stores and returns the factory's value, unless the factory stored the key itself."
    source := "Doc/library/collections.rst defaultdict.__missing__", status := .proven
    prop := ``DefDictGetitem, thm := some ``defDictGetitem_proven },
  { id := "sequences-defdict-copy-reduce", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["defdict_copy", "new_defdict", "defdict_reduce"]
    statement := "dd.copy() has the same items in order, type and factory (NULL becoming None); __reduce__ calls dd.items() and, for whatever iterable it returns (dict.items or an override yielding any pairs and ending any way), returns (type(dd), args, None, None, iter(that)) with args () or (factory,), raising what items() raises and TypeError for a non-iterable result."
    source := "invariant", status := .proven
    prop := ``DefDictCopyReduce, thm := some ``defDictCopyReduce_proven },
  { id := "sequences-defdict-repr-init-or", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["defdict_repr", "defdict_init", "defdict_or"]
    statement := "repr is type(factory repr, dict repr): the dict repr first (its exception wins), None for a NULL factory without Py_ReprEnter, a failing Py_ReprEnter or factory repr propagating, ... while the factory is being printed; __init__ refuses a non-callable and replaces the factory before dict.__init__ runs; | has the updated items and the defaultdict operand's type and factory, also with a frozendict operand, NotImplemented for anything else."
    source := "Doc/library/collections.rst defaultdict", status := .proven
    prop := ``DefDictReprInitOr, thm := some ``defDictReprInitOr_proven },
  { id := "sequences-count-agree", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["_collections__count_elements_impl"]
    statement := "On a real dict, the fast path, the slow path and the pure-Python twin of _count_elements end in the same state with the same outcome, for every iterator (whose __next__ may change the dict or raise), every __hash__ and every __add__ (which may raise, or mutate or clear the dict), provided 0 + 1 is 1."
    source := "Lib/collections/__init__.py:540-544 twin", status := .proven
    prop := ``CountAgree, thm := some ``countAgree_proven
    notes := "The theorem passes one hash outcome to all paths: the slow path's TypeError for an unhashable key is worded differently in CPython, which the difftest records." },
  { id := "sequences-count-elements", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["_collections__count_elements_impl"]
    statement := "With int counts, every key's count grows by its number of occurrences; a raising iterable keeps the counts reached and raises, StopIteration ends normally; a non-iterable raises TypeError; for every __add__ the sum is stored into the dict as __add__ left it."
    source := "Doc/library/collections.rst Counter.update", status := .proven
    prop := ``CountElements, thm := some ``countElements_proven },
  { id := "sequences-tuplegetter", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["tuplegetter_new_impl", "tuplegetter_descr_get", "tuplegetter_descr_set",
      "tuplegetter_reduce", "tuplegetter_repr"]
    statement := "A tuplegetter reads item index of a tuple when 0 <= index < len, raises IndexError otherwise and TypeError for other objects, raises AttributeError(\"can't set attribute\") / (\"can't delete attribute\"), is rebuilt by __reduce__, refuses an index outside Py_ssize_t, and its repr is the type name with the repr of the __reduce__ arguments, raising what repr(doc) raises."
    source := "invariant", status := .proven
    prop := ``TupleGetterSpec, thm := some ``tupleGetterSpec_proven },
  { id := "sequences-deque-irepeat", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_inplace_repeat_lock_held", "deque_inplace_repeat"]
    statement := "For every deque and every int n in Py_ssize_t whose repeated result list(d)*n, cut to the last maxlen items, has at most sys.maxsize items (always for bounded deques), d *= n succeeds with exactly those items."
    source := "Doc/library/collections.rst:479-482, 599-600", status := .refuted
    prop := ``DequeIRepeat, thm := some ``dequeIRepeat_refuted
    bug := some "sequences-deque-imul-maxlen-memoryerror"
    notes := "deque([1, 2], maxlen=3) *= 2**62 raises MemoryError: the overflow guard precedes the maxlen reduction (the one-item fast path applies maxlen first)." },
  { id := "sequences-deque-irepeat-checked", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_inplace_repeat_lock_held", "deque_inplace_repeat"]
    statement := "For every deque with at most one item, or with len(d) * n <= sys.maxsize, d *= n (n in Py_ssize_t) holds the last maxlen items of list(d) * n, keeping the invariant and maxlen."
    source := "Doc/library/collections.rst:479-482, 599-600", status := .proven
    prop := ``DequeIRepeatChecked, thm := some ``dequeIRepeatChecked_proven
    notes := "Includes the ceil(maxlen / size) shortcut (periodicity of the repeated list) and the single-item block-filling path." },
  { id := "sequences-list-repeat", pyFile := "Objects/listobject.c"
    pyFns := ["list_inplace_repeat_lock_held", "list_repeat_lock_held"]
    statement := "For every list (len <= PY_SSIZE_T_MAX/8) and int n: outside Py_ssize_t both raise OverflowError; n <= 0 gives []; otherwise l repeated n times, with MemoryError past PY_SSIZE_T_MAX/8 items for l * n and past PY_SSIZE_T_MAX/8 - 3 for l *= n (rounded to a multiple of 4 first); outside that window of three sizes the two agree."
    source := "Doc/builtins/stdtypes.rst:1539-1552 note (2); listobject.c:319, :148-156, :194-200", status := .proven
    prop := ``ListRepeat, thm := some ``listRepeat_proven
    notes := "Before the 3.15.2 review the model left out both PY_SSIZE_T_MAX/8 limits and claimed [None] * 2**61 succeeds. In the window l * n asks PyMem_Malloc for about 2**63 bytes, which the model does not cover." },
  { id := "sequences-deque-copy-concat", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_copy_impl", "deque___copy___impl", "deque_concat_lock_held", "deque_concat"]
    statement := "For every deque d, of any subclass and maxlen, and deque other: d.copy() has the same items and maxlen; d + other holds the last d.maxlen items of list(d) + list(other) with d's maxlen."
    source := "Doc/library/collections.rst:507-511, 599-600", status := .proven
    prop := ``DequeCopyConcat, thm := some ``dequeCopyConcat_proven
    notes := "Refuted on 3.14.7, where a subclass's maxlen went through the format \"Oi\"; 3.15 uses \"On\"." },
  { id := "sequences-deque-copy-concat-checked", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_copy_impl", "deque___copy___impl", "deque_concat_lock_held", "deque_concat"]
    statement := "For every deque d and deque other, with d an exact deque or its maxlen inside a C int (or unbounded): d.copy() has the same items and maxlen; d + other holds the last d.maxlen items of list(d) + list(other) with d's maxlen; results keep the invariant."
    source := "Doc/library/collections.rst:507-511, 599-600", status := .proven
    prop := ``DequeCopyConcatChecked, thm := some ``dequeCopyConcatChecked_proven
    notes := "The narrowing the 3.14.7 format needed; sequences-deque-copy-concat now covers it." },
  { id := "sequences-deque-reverse", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["deque_reverse_impl"]
    statement := "For every deque with the layout invariant, reverse() swaps through the left and right block cursors len // 2 times, touching only used slots, and leaves exactly the reversed items with the layout and maxlen unchanged."
    source := "Doc/library/collections.rst:571-575", status := .proven
    prop := ``DequeReverse, thm := some ``dequeReverse_proven },
  { id := "sequences-array-byteswap-bytes", pyFile := "Modules/arraymodule.c"
    pyFns := ["array_array_byteswap_impl"]
    statement := "a.byteswap() on every array: as many items, and byte j of each item is what was byte size-1-j of that item; for the complex typecodes Zf and Zd the two halves are swapped each by itself. Nothing else of the array changes."
    source := "arraymodule.c:1602-1697", status := .proven
    prop := ``Mend.Byteswap, thm := some ``Mend.byteswap_proven
    notes := "Sequences/Mend.lean. Wrong functions refuted there: nothing done, all bytes of a complex item reversed, the items reversed in place of their bytes. Difftest: sequences_diff.py, byteswap on all typecodes." },
  { id := "sequences-deque-rotate-items", pyFile := "Modules/_collectionsmodule.c"
    pyFns := ["_deque_rotate", "deque_rotate_impl"]
    statement := "d.rotate(n) for every deque and every n that fits a Py_ssize_t: it succeeds, with the same length and maxlen, and the item at place j is the one that was at place (j - n) mod len; an empty deque stays as it is, without an error."
    source := "_collectionsmodule.c:955-1076, :1091-1097", status := .proven
    prop := ``Mend.Rotate, thm := some ``Mend.rotate_proven
    notes := "Sequences/Mend.lean. Wrong functions refuted there: IndexError for an empty deque, rotation to the left, no reduction modulo the length. Limits: allocation of a block succeeds; the default n = 1 and __index__ arguments belong to the clinic wrapper. Difftest: sequences_diff.py, rotate, empty deques included." }
]

end PyLean.Sequences
