import PyLean.Registry
import PyLean.BytesObj.Seq.HashProps
import PyLean.BytesObj.Seq.SearchProps
import PyLean.BytesObj.Seq.CompareProps
import PyLean.BytesObj.Seq.IterProps
import PyLean.BytesObj.Seq.ReprProps
import PyLean.BytesObj.Seq.SliceProps
import PyLean.BytesObj.Seq.AllocProps
import PyLean.BytesObj.Seq.MiscProps
import PyLean.BytesObj.Seq.CApiProps
import PyLean.BytesObj.Seq.CApiContent
import PyLean.BytesObj.Seq.ContentProps
import PyLean.BytesObj.Seq.BugProps
import PyLean.BytesObj.Seq.Release
import PyLean.BytesObj.Seq.ListRows
import PyLean.BytesObj.Seq.ListRows2
import PyLean.BytesObj.Seq.ListRows3
import PyLean.BytesObj.Seq.ListRows4
import PyLean.BytesObj.Seq.ListRows5
import PyLean.BytesObj.Seq.ListRows6
import PyLean.BytesObj.Seq.ListRows7
import PyLean.BytesObj.Seq.ListRows8
import PyLean.BytesObj.Seq.ListRows9
import PyLean.BytesObj.Seq.ListRows10
import PyLean.BytesObj.Seq.ListRows11
import PyLean.BytesObj.Seq.TupleRows2
import PyLean.BytesObj.Seq.Mend

/-! Registry entries for tuple (Objects/tupleobject.c) and list (Objects/listobject.c). -/

namespace PyLean.BytesObj.Seq

open PyLean.Registry

def entries : List Entry := [
  { id := "bytesobj-tuple-hash-empty", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "hash(()) is 5740354900026072187, the value of _PyTuple_HASH_EMPTY, for every element type."
    source := "Include/internal/pycore_tuple.h:76; tupleobject.c:404-405 (the length mangling keeps the historical value)", status := .proven
    prop := ``TupleHashEmpty, thm := some ``tupleHashEmpty_proven },
  { id := "bytesobj-tuple-hash-not-minus-one", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "For every element type and every tuple with no cached hash, a successful hash(t) is not -1, is stored in ob_hash, and leaves the items alone."
    source := "invariant: -1 is the C error marker of tp_hash and the cache's 'not computed' marker", status := .proven
    prop := ``TupleHashNotMinusOne, thm := some ``tupleHashNotMinusOne_proven },
  { id := "bytesobj-tuple-hash-cached", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "After a successful hash(t), later hash(t) calls return the same value without consulting any element, even if an element's __hash__ has changed or would raise."
    source := "Include/cpython/tupleobject.h:7 ('Cached hash'); invariant", status := .proven
    prop := ``TupleHashCached, thm := some ``tupleHashCached_proven },
  { id := "bytesobj-tuple-hash-one-lane", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "Each round of tuple_hash is a bijection: tuples of equal length differing in exactly one element's hash never collide in the loop, and the final hash can only collide through the single remap of -1 to 1546275796."
    source := "tupleobject.c:356-369 (xxHash construction); invariant of the construction", status := .proven
    prop := ``TupleHashOneLane, thm := some ``tupleHashOneLane_proven },
  { id := "bytesobj-contains-agree", pyFile := "Objects/listobject.c", pyFns := ["list_contains", "list_get_item_ref", "valid_index", "_PyList_GetItemRef", "tuple_contains"]
    statement := "x in l and x in tuple(l) agree for every element type and every comparison, including raising ones, when the comparison leaves the list alone."
    source := "Doc/reference/expressions.rst:2260; list and tuple implement one operation", status := .proven
    prop := ``ContainsAgree, thm := some ``containsAgree_proven
    notes := "The operands are item == x, deliberately since gh-81829. expressions.rst still writes x == e; that doc wording is not treated as a bug here." },
  { id := "bytesobj-contains-identity", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_contains"]
    statement := "An object is in a tuple that holds that very object at any position, unless an earlier comparison raises: the identity shortcut of PyObject_RichCompareBool decides, so a NaN-like element is found."
    source := "Doc/reference/expressions.rst:2260 ('x is e or x == e')", status := .proven
    prop := ``ContainsIdentity, thm := some ``containsIdentity_proven },
  { id := "bytesobj-list-search-reentrant", pyFile := "Objects/listobject.c"
    pyFns := ["list_contains", "list_index_impl", "list_count_impl", "list_remove_impl", "list_richcompare_impl"]
    statement := "x in l, l.index, l.count, l.remove and the search of l == r read no slot outside the list, whatever a comparison does to it, however often: l.index and l.count read PyList_GET_ITEM only after valid_index against the current size (lists of at most PY_SSIZE_T_MAX items)."
    source := "listobject.c:676-693, :3360-3372, :3386-3445, :3479-3495", status := .proven
    prop := ``ListSearchSafe, thm := some ``listSearchSafe_proven },
  { id := "bytesobj-index-agree", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_index_impl", "list_index_impl"]
    statement := "list.index and tuple.index run the same search for every element type, every comparison (including raising ones) and every int start and stop: their different clipping of stop never shows."
    source := "common sequence s.index(x[, i[, j]]), Doc/library/stdtypes.rst", status := .proven
    prop := ``IndexAgree, thm := some ``indexAgree_proven },
  { id := "bytesobj-count-agree", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_count_impl", "list_count_impl"]
    statement := "list.count and tuple.count agree for every element type and comparison, including raising ones; the explicit identity test of list_count_impl changes nothing."
    source := "common sequence s.count(x), Doc/library/stdtypes.rst", status := .proven
    prop := ``CountAgree, thm := some ``countAgree_proven },
  { id := "bytesobj-compare-agree", pyFile := "Objects/listobject.c", pyFns := ["list_richcompare_impl", "list_richcompare", "tuple_richcompare"]
    statement := "A list comparison is the tuple comparison, for every element type, comparison (including raising ones) and operator, except for the early out on == and != when lengths differ, which is the difference the note at tupleobject.c:753-758 states."
    source := "tupleobject.c:753-758; Doc/reference/expressions.rst (sequence comparison)", status := .proven
    prop := ``CompareAgree, thm := some ``compareAgree_proven },
  { id := "bytesobj-compare-reflexive", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_richcompare"]
    statement := "A tuple equals itself when every item is identical to itself, whatever its __eq__ says: identity implies equality in collections."
    source := "Doc/reference/expressions.rst (value comparisons, collections)", status := .proven
    prop := ``CompareReflexive, thm := some ``compareReflexive_proven },
  { id := "bytesobj-tuple-iter-yields", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_iter", "tupleiter_next"]
    statement := "iter(t) yields each item once in order and then stops for good, for every tuple."
    source := "iterator protocol, Doc/library/stdtypes.rst", status := .proven
    prop := ``TupleIterYields, thm := some ``tupleIterYields_proven },
  { id := "bytesobj-tuple-iter-reduce", pyFile := "Objects/tupleobject.c", pyFns := ["tupleiter_len"]
    statement := "For every iterator state, __length_hint__ counts what is left and rebuilding from __reduce__ gives an iterator with the same items left."
    source := "invariant: __reduce__/__setstate__ round trip", status := .proven
    prop := ``TupleIterReduce, thm := some ``tupleIterReduce_proven },
  { id := "bytesobj-list-iter-safe", pyFile := "Objects/listobject.c", pyFns := ["list_iter", "listiter_next", "listiter_setstate", "list___reversed___impl", "listreviter_next", "listreviter_setstate"]
    statement := "The list iterators never dereference a cleared it_seq, whatever the list has become, and once next has stopped it stays stopped under any change to the list."
    source := "Doc/library/stdtypes.rst (iterator protocol: once exhausted, stays exhausted); invariant", status := .proven
    prop := ``ListIterSafe, thm := some ``listIterSafe_proven },
  { id := "bytesobj-list-iter-yields", pyFile := "Objects/listobject.c", pyFns := ["list_iter", "listiter_next", "list___reversed___impl", "listreviter_next"]
    statement := "On an unchanging list, iter(l) yields the items in order and reversed(l) in reverse, each then stopping."
    source := "Doc/library/functions.rst (iter, reversed)", status := .proven
    prop := ``ListIterYields, thm := some ``listIterYields_proven },
  { id := "bytesobj-list-iter-hint", pyFile := "Objects/listobject.c", pyFns := ["listiter_len", "listreviter_len", "listiter_reduce", "listreviter_reduce", "listiter_reduce_general", "listiter_setstate", "listreviter_setstate"]
    statement := "The list iterators' __length_hint__ is never negative and counts what is left, and __reduce__ with __setstate__ restores the index."
    source := "invariant: length hints and the pickling round trip", status := .proven
    prop := ``ListIterHint, thm := some ``listIterHint_proven },
  { id := "bytesobj-repr-shape", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_repr", "list_repr", "list_repr_impl"]
    statement := "repr gives (a, b), (a,), (), [a, b] and [] for every element type whose reprs succeed and leave the container alone."
    source := "Doc/library/stdtypes.rst (tuple and list displays)", status := .proven
    prop := ``ReprShape, thm := some ``reprShape_proven },
  { id := "bytesobj-repr-terminates", pyFile := "Objects/listobject.c", pyFns := ["list_repr", "list_repr_impl", "tuple_repr"]
    statement := "repr terminates on every heap of lists and tuples, cycles included, with depth at most the number of containers plus one."
    source := "invariant: Py_ReprEnter cuts cycles", status := .proven
    prop := ``ReprTerminates, thm := some ``reprTerminates_proven
    notes := "The model has no Py_EnterRecursiveCall, so it says nothing about RecursionError on deep finite nesting." },
  { id := "bytesobj-slice-reads", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_subscript", "list_slice_lock_held", "list_slice_subscript", "_PyList_SliceSubscript"]
    statement := "For every tuple and list and every slice with a non-zero step, of any sign and size, t[s] and l[s] succeed and read exactly the positions of range(*s.indices(n)), all inside the object."
    source := "Doc/library/stdtypes.rst common sequence operations, note (5)", status := .proven
    prop := ``SliceReads, thm := some ``sliceReads_proven
    notes := "Bounds are derived from RangeSlice.IndicesInBounds, not assumed." },
  { id := "bytesobj-list-resize", pyFile := "Objects/listobject.c", pyFns := ["list_resize", "py_list_resize"]
    statement := "list_resize's fast path changes nothing; the over-allocation is a multiple of 4, at most 9/8 of the size plus 6, and below 2^64 for every size up to PY_SSIZE_T_MAX, as the note at listobject.c:145-146 says."
    source := "listobject.c:115-153", status := .proven
    prop := ``ListResizeSpec, thm := some ``listResizeSpec_proven },
  { id := "bytesobj-list-growth-pattern", pyFile := "Objects/listobject.c", pyFns := ["list_resize", "_PyList_AppendTakeRefListResize", "list_append_impl"]
    statement := "The capacities through the first 65 appends are 0, 4, 8, 16, 24, 32, 40, 52, 64, 76, the sequence in the comment at listobject.c:144."
    source := "listobject.c:144", status := .proven
    prop := ``ListGrowthPattern, thm := some ``listGrowthPattern_proven },
  { id := "bytesobj-list-ops-wf", pyFile := "Objects/listobject.c", pyFns := ["list_resize", "list_preallocate_exact", "list_new_prealloc", "list_clear_impl", "list_clear", "list_clear_slot", "py_list_clear_impl", "list_append_impl", "list_extend_fast", "list_extend_lock_held", "list_extend_set", "list_extend_dict", "list_inplace_repeat", "list_ass_item", "list_ass_slice", "reverse_slice", "list_reverse_impl", "PyList_Clear"]
    statement := "Every mutating list method keeps the invariant: allocated covers the items, an array exists when anything is allocated, and its byte size fits Py_ssize_t."
    source := "invariant of PyListObject, Include/cpython/listobject.h", status := .proven
    prop := ``ListOpsWF, thm := some ``listOpsWF_proven },
  { id := "bytesobj-tuple-concat", pyFile := "Objects/tupleobject.c", pyFns := ["_PyTuple_Concat", "tuple_alloc"]
    statement := "a + b on tuples is a's items then b's for every pair that fits, returns an argument in the two sharing cases, and raises TypeError with the source's message for a non-tuple."
    source := "common sequence s + t, Doc/library/stdtypes.rst", status := .proven
    prop := ``TupleConcatSpec, thm := some ``tupleConcatSpec_proven },
  { id := "bytesobj-repeat", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_repeat", "list_repeat", "tuple_alloc"]
    statement := "t * n and l * n: the sharing cases, the empty cases, n copies of the items, and MemoryError exactly when the result cannot be allocated, for every Py_ssize_t count."
    source := "common sequence s * n, Doc/library/stdtypes.rst", status := .proven
    prop := ``RepeatSpec, thm := some ``repeatSpec_proven },
  { id := "bytesobj-tuple-construct", pyFile := "Objects/tupleobject.c", pyFns := ["PyTuple_FromArray", "_PyTuple_FromStackRefStealOnSuccess", "_PyTuple_FromArraySteal", "PyTuple_Pack", "_PyTuple_MaybeUntrack"]
    statement := "The tuple construction paths of the C code and their GC tracking decisions, as gc.is_tracked shows them."
    source := "tupleobject.c:445-516; Doc/library/gc.rst (is_tracked)", status := .proven
    prop := ``TupleConstruct, thm := some ``tupleConstruct_proven },
  { id := "bytesobj-capi-agree", pyFile := "Objects/listobject.c", pyFns := ["PyList_Size", "PyList_GetItem", "PyList_GetItemRef", "PyList_SetItem", "PyList_Insert", "PyList_Append", "PyList_SetSlice", "PyList_Reverse", "PyList_AsTuple", "PyList_Extend", "PyList_Clear", "list_copy_impl", "PyTuple_Size", "PyTuple_GetItem", "list_ass_slice", "valid_index"]
    statement := "Each C API entry point refuses an object of another type with its own error; PyList_GetItem and friends take no negative index, unlike l[i], and the others act on the contents as described, for every argument."
    source := "Doc/c-api/list.rst, Doc/c-api/tuple.rst", status := .proven
    prop := ``CApiAgree, thm := some ``cApiAgree_proven },
  { id := "bytesobj-item-access", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_item", "list_item", "list_length"]
    statement := "t[i] and l[i] for every int i of any size: a negative index counts from the end, both return the item there, and outside [-len, len) both raise IndexError; inside, the position is in the object."
    source := "Doc/library/stdtypes.rst common sequence operations, notes (3), (4)", status := .proven
    prop := ``ItemAccess, thm := some ``itemAccess_proven },
  { id := "bytesobj-capi-construct", pyFile := "Objects/listobject.c", pyFns := ["PyList_New", "_PyList_FromStackRefStealOnSuccess", "_PyList_AsTupleAndClear", "PyList_GetSlice", "list_vectorcall"]
    statement := "The C API constructors and slice getters for every argument: PyList_New for every size, the stack-reference and tuple-and-clear paths, PyList_GetSlice, and list_vectorcall's argument checks."
    source := "Doc/c-api/list.rst, Doc/c-api/tuple.rst", status := .proven
    prop := ``CApiConstruct, thm := some ``cApiConstruct_proven },
  { id := "bytesobj-list-contents", pyFile := "Objects/listobject.c", pyFns := ["list_append_impl", "PyList_Insert", "list_clear_impl", "reverse_slice", "list_reverse_impl", "PyList_Reverse", "list_extend_fast", "list_extend_set", "list_extend_dict", "_list_extend", "list_extend_impl", "_PyList_Extend", "list_inplace_concat", "list_concat_lock_held", "_PyList_Concat", "list_copy_impl", "list___init___impl", "list_inplace_repeat", "list_inplace_repeat_lock_held"]
    statement := "What the list methods do to the contents, for every element type and argument, including that __init__ drops the old contents before it looks at the iterable."
    source := "Doc/library/stdtypes.rst, mutable sequence types", status := .proven
    prop := ``ListContents, thm := some ``listContents_proven },
  { id := "bytesobj-list-extend-iter", pyFile := "Objects/listobject.c", pyFns := ["list_extend_iter_lock_held", "_list_extend"]
    statement := "list.extend from a generic iterable gives the old items then what the iterator yields, for every list and every hint with len + hint + items at most sys.maxsize / 16."
    source := "Doc/library/stdtypes.rst (s.extend(t)); narrowed version of bytesobj-list-hint-inert", status := .proven
    prop := ``ListExtendIterContents, thm := some ``listExtendIterContents_proven },
  { id := "bytesobj-sortslice-parallel", pyFile := "Objects/listobject.c", pyFns := ["sortslice_copy", "sortslice_copy_incr", "sortslice_copy_decr", "sortslice_memcpy", "sortslice_memmove", "sortslice_advance", "sortslice_reverse"]
    statement := "Every sortslice move keeps keys[i] the key of values[i], which is what makes list.sort(key=...) return the values in key order."
    source := "listobject.c:1660-1667", status := .proven
    prop := ``SortsliceParallel, thm := some ``sortsliceParallel_proven },
  { id := "bytesobj-merge-mem", pyFile := "Objects/listobject.c", pyFns := ["merge_init", "merge_getmem"]
    statement := "merge_init sizes the stack area as documented, and merge_getmem provides at least need slots, its overflow check not firing below the limit."
    source := "listobject.c:2258-2269, :2323", status := .proven
    prop := ``MergeMemSpec, thm := some ``mergeMemSpec_proven },
  { id := "bytesobj-sort-compare-agree", pyFile := "Objects/listobject.c", pyFns := ["safe_object_compare", "unsafe_latin_compare", "unsafe_tuple_compare", "PyList_Sort"]
    statement := "The compares list.sort selects agree with the generic path: unsafe_latin_compare is str.__lt__ on all byte strings, unsafe_tuple_compare is tuple.__lt__ for every comparison including raising ones, and PyList_Sort rejects a non-list and is otherwise list.sort."
    source := "listobject.c:2777-2938 (the asserts at :2854, :2879, :2894)", status := .proven
    prop := ``SortCompareAgree, thm := some ``sortCompareAgree_proven },
  { id := "bytesobj-release-order", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_dealloc", "list_dealloc"]
    statement := "Containers release and visit their items last to first, for every element type, as finalizers and gc.get_referents show; a live iterator refers to exactly its sequence."
    source := "listobject.c:582-585 ('Do it backwards'); Doc/library/gc.rst (get_referents)", status := .proven
    prop := ``ReleaseOrder, thm := some ``releaseOrder_proven },
  { id := "bytesobj-list-iter-releases", pyFile := "Objects/listobject.c", pyFns := ["listiter_next"]
    statement := "iter(l) lets go of the list once exhausted, for every list and any number of next calls."
    source := "Include/internal/pycore_list.h ('Set to NULL when iterator is exhausted')", status := .proven
    prop := ``ListIterReleases, thm := some ``listIterReleases_proven },
  { id := "bytesobj-list-reviter-releases", pyFile := "Objects/listobject.c", pyFns := ["listreviter_next"]
    statement := "reversed(l) lets go of the list once exhausted, as iter(l) does. False: the early index < 0 return skips the code that clears it_seq, so the list is kept alive."
    source := "listobject.c:4154 ('Set to NULL when iterator is exhausted')", status := .refuted
    prop := ``ListRevIterReleases, thm := some ``listRevIterReleases_refuted, bug := some "bytesobj-list-reversed-keeps-list" },
  { id := "bytesobj-list-reviter-stops", pyFile := "Objects/listobject.c", pyFns := ["listreviter_next"]
    statement := "A reversed iterator whose index is past the end of a shrunken list stops and clears it_seq: the one path that does release the list."
    source := "listobject.c:4259-4263", status := .proven
    prop := ``ListRevIterStops, thm := some ``listRevIterStops_proven },
  { id := "bytesobj-list-sizeof-exact", pyFile := "Objects/listobject.c", pyFns := ["list___sizeof___impl"]
    statement := "Outside list.sort, list.__sizeof__() is exactly tp_basicsize + 8 * allocated, with no wraparound, for every list type: 40 + 8 * allocated for list, 56 + 8 * allocated for a subclass with two __slots__."
    source := "Doc/library/sys.rst (getsizeof); narrowed version of bytesobj-list-sizeof-during-sort", status := .proven
    prop := ``ListSizeofExact, thm := some ``listSizeofExact_proven },
  { id := "bytesobj-list-sizeof-during-sort", pyFile := "Objects/listobject.c", pyFns := ["list___sizeof___impl"]
    statement := "list.__sizeof__() never reports less than an empty list's 40 bytes, in any state, including while list.sort runs. False: it reports 32."
    source := "invariant: a size is not below the object's own header", status := .refuted
    prop := ``ListSizeofBase, thm := some ``listSizeofBase_refuted, bug := some "bytesobj-list-sizeof-during-sort" },
  { id := "bytesobj-list-hint-inert", pyFile := "Objects/listobject.c", pyFns := ["list_extend_iter_lock_held", "list_preallocate_exact"]
    statement := "Any legal __length_hint__ leaves list.extend succeeding on an empty iterable. False: an over-estimate raises MemoryError, though the same hint is ignored for a non-empty list."
    source := "Doc/reference/datamodel.rst (__length_hint__: an estimate that 'may be greater or less than the actual length')", status := .refuted
    prop := ``ListHintInert, thm := some ``listHintInert_refuted, bug := some "bytesobj-list-length-hint-overestimate" },
  { id := "bytesobj-list-hint-ignored", pyFile := "Objects/listobject.c", pyFns := ["list_extend_iter_lock_held"]
    statement := "The same maximal hint is ignored for a one-item list, because m > PY_SSIZE_T_MAX - n skips the allocation."
    source := "listobject.c:1317-1322", status := .proven
    prop := ``ListHintIgnoredWhenOverflowing, thm := some ``listHintIgnoredWhenOverflowing_proven },
  { id := "bytesobj-tuple-from-pair", pyFile := "Objects/tupleobject.c", pyFns := ["_PyTuple_FromPair", "_PyTuple_FromPairSteal"]
    statement := "_PyTuple_FromPair is PyTuple_Pack of two items, GC flag included."
    source := "twin: PyTuple_Pack, which it replaced in list_extend_dictitems", status := .proven
    prop := ``TupleFromPairIsPack, thm := some ``tupleFromPairIsPack_proven },
  { id := "bytesobj-tuple-hash-guard", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "The stack test of tuple_hash comes after the cache and leaves it alone; past it tuple_hash is the xxHash loop."
    source := "tupleobject.c:372-393", status := .proven
    prop := ``TupleHashGuard, thm := some ``tupleHashGuard_proven },
  { id := "bytesobj-tuple-new-iterable", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_new_impl", "tuple_vectorcall", "tuple_subtype_new"]
    statement := "tuple(x) and tuple.__new__(type, x) for every argument: the singleton without one, x itself for an exact tuple, TypeError for a non-iterable, the exception of a raising __iter__ or __next__ at any call, otherwise a tracked tuple of what the iterator yields; __length_hint__ is never asked; a subclass gets a fresh instance (also when empty) with no cached hash, or tuple(x)'s exception; tuple(...) refuses keywords, then more than one argument."
    source := "Doc/library/stdtypes.rst (tuple([iterable])); tupleobject.c:807-876; Objects/abstract.c:2004-2078", status := .proven
    prop := ``TupleNewIterable, thm := some ``tupleNewIterable_proven },
  { id := "bytesobj-tuple-richcompare-any", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_richcompare"]
    statement := "tuple's rich comparison returns NotImplemented when either operand is not a tuple, and compares the items of two tuples, subclass instances included."
    source := "tupleobject.c:744-745; Doc/library/constants.rst (NotImplemented)", status := .proven
    prop := ``TupleRichcompareAny, thm := some ``tupleRichcompareAny_proven },
  { id := "bytesobj-tuple-subscript-dispatch", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_subscript", "tuple_item"]
    statement := "t[item] for every item: __index__ runs first and its exception is the result; a value outside Py_ssize_t is IndexError naming the type; otherwise the item at the (end-relative) index or IndexError; a slice is the slice arm; anything else is TypeError naming the type."
    source := "Doc/reference/datamodel.rst (__getitem__); tupleobject.c:900-954", status := .proven
    prop := ``TupleSubscriptDispatch, thm := some ``tupleSubscriptDispatch_proven },
  { id := "bytesobj-tuple-iter-reduce-form", pyFile := "Objects/tupleobject.c", pyFns := ["tupleiter_reduce", "tupleiter_setstate", "tuple_iter"]
    statement := "iter(t).__reduce__() looks up iter first and reads the iterator as the lookup left it: (iter, (t,), index) while live, (iter, ((),)) once exhausted, the lookup's exception if it fails; __setstate__ clips an int to [0, len] on a live iterator, ignores it on an exhausted one, and refuses a non-int with TypeError; unpickling rebuilds the same iterator state."
    source := "Doc/library/pickle.rst (__reduce__, __setstate__); tupleobject.c:1195-1231 (gh-101765)", status := .proven
    prop := ``TupleIterReduceForm, thm := some ``tupleIterReduceForm_proven },
  { id := "bytesobj-tuple-hash-loop", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_hash"]
    statement := "hash(t) with no cached value is the xxHash rounds over the element hashes when every element hashes, the first element's exception otherwise (nothing cached, later elements not asked), an error when an element reports -1, and the cached value when there is one."
    source := "tupleobject.c:371-414; Doc/reference/datamodel.rst (__hash__)", status := .proven
    prop := ``TupleHashLoop, thm := some ``tupleHashLoop_proven },
  { id := "bytesobj-tuple-repr-errors", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_repr"]
    statement := "repr(t) is () for the empty tuple, (...) for a tuple being printed, the exception of a failing Py_ReprEnter, and the exception of the first element whose __repr__ raises, whatever follows it."
    source := "tupleobject.c:285-353", status := .proven
    prop := ``TupleReprErrors, thm := some ``tupleReprErrors_proven },
  { id := "bytesobj-tuple-index-result", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_index_impl"]
    statement := "t.index(x, start, stop) is the first position in the clipped range whose item compares equal, the exception of a comparison that raises before that, and ValueError('tuple.index(x): x not in tuple') when no item in the range compares equal."
    source := "tuple.index docstring ('Raises ValueError if the value is not present'); tupleobject.c:672-699", status := .proven
    prop := ``TupleIndexResult, thm := some ``tupleIndexResult_proven },
  { id := "bytesobj-tuple-slice-spec", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_slice", "PyTuple_GetSlice", "PyTuple_FromArray"]
    statement := "tuple_slice(a, i, j) clamps i at 0 and j into [i, len], returns a itself for the whole of an exact tuple, and otherwise the items at i..j-1 (the singleton when none); PyTuple_GetSlice refuses a non-tuple, does not count negative indices from the end, and for non-negative ones has the items of a[i:j]."
    source := "Doc/c-api/tuple.rst (PyTuple_GetSlice: 'the equivalent of the Python expression p[low:high]. Indexing from the end of the tuple is not supported.')", status := .proven
    prop := ``TupleSliceSpec, thm := some ``tupleSliceSpec_proven },
  { id := "bytesobj-tuple-getnewargs", pyFile := "Objects/tupleobject.c", pyFns := ["tuple___getnewargs___impl", "tuple_slice"]
    statement := "t.__getnewargs__() is a fresh 1-tuple holding t itself for an exact tuple and a new exact tuple of t's items for a subclass instance."
    source := "Doc/library/pickle.rst (__getnewargs__); tupleobject.c:960-965", status := .proven
    prop := ``TupleGetnewargs, thm := some ``tupleGetnewargs_proven },
  { id := "bytesobj-capi-tuple-obj", pyFile := "Objects/tupleobject.c", pyFns := ["PyTuple_New", "PyTuple_SetItem", "_PyTuple_Resize", "tuple_alloc"]
    statement := "PyTuple_New, PyTuple_SetItem and _PyTuple_Resize on every branch: the singleton for size 0, the SystemError and MemoryError refusals, the item replaced with type, GC flag and ob_hash kept, and the resized tuple keeping its prefix, NULL padding and ob_hash."
    source := "Doc/c-api/tuple.rst", status := .proven
    prop := ``CApiTupleObj, thm := some ``cApiTupleObj_proven },
  { id := "bytesobj-tuple-binary-slice-obj", pyFile := "Objects/tupleobject.c", pyFns := ["_PyTuple_BinarySlice"]
    statement := "t[a:b] on an exact tuple under BINARY_SLICE converts a before b, and the first exception (a raising __index__, or TypeError for a bound that is not an int, None or an __index__ object) is the result; otherwise it has the items of t[slice(a, b)], and it is t itself exactly when the bounds cover the tuple (a None, 0 or <= -len, b None or >= len; any bounds for ()), else a new tuple or the empty singleton."
    source := "twin: tuple_subscript; tupleobject.c:534-551 (identity branch :543-545); Python/ceval.c:2948-2999", status := .proven
    prop := ``TupleBinarySliceObj, thm := some ``tupleBinarySliceObj_proven },
  { id := "bytesobj-tuple-setitem-hash-fresh", pyFile := "Objects/tupleobject.c", pyFns := ["PyTuple_SetItem", "tuple_hash"]
    statement := "After PyTuple_SetItem on a uniquely referenced tuple, hash agrees with that of a fresh tuple of the same items."
    source := "invariant: ob_hash is a cache of the hash of the items (Include/cpython/tupleobject.h, 'Cached hash')", status := .refuted
    prop := ``TupleSetItemHashFresh, thm := some ``tupleSetItemHashFresh_refuted, bug := some "bytesobj-tuple-capi-stale-hash" },
  { id := "bytesobj-list-binary-slice", pyFile := "Objects/listobject.c", pyFns := []
    statement := "l[a:b] under BINARY_SLICE gives what l[slice(a, b)] gives, for every pair of indices of any size."
    source := "twin: list_subscript", status := .proven
    prop := ``ListBinarySlice, thm := some ``listBinarySlice_proven },
  { id := "bytesobj-list-binary-slice-obj", pyFile := "Objects/listobject.c", pyFns := ["_PyList_BinarySlice"]
    statement := "l[a:b] on an exact list under BINARY_SLICE, for bounds that are None, ints or objects whose __index__ may raise and may change the list: None keeps 0 / PY_SSIZE_T_MAX, an int saturates, a bound without __index__ is TypeError('slice indices must be integers or have an __index__ method'); start is converted before stop and the first exception is the result with the list as its __index__ left it; otherwise the result is l[slice(a, b)] on the list as both conversions left it (the size read after them), for the converted a and b; with int/None bounds it is listBinarySlice. Witness: [0, 1, 2, 3] with a start whose __index__ extends the list by [7, 8, 9] and returns 1, stop -1, gives [1, 2, 3, 7, 8]."
    source := "listobject.c:740-762; Python/ceval.c:2948-2979; Python/bytecodes.c:1084-1102 (the generic path PySlice_New + PyObject_GetItem)", status := .proven
    prop := ``ListBinarySliceObj, thm := some ``listBinarySliceObj_proven
    notes := "ListAssX.lean listBinarySliceObj; IdxArg's __index__ is a function of the list that returns the changed list. Rejected on 3.15.2 (smoke test): reading the size before the conversions ([1, 2] for the witness), converting stop first (a raising start's exception wins and stop's __index__ never runs), OverflowError for l[2**100:] (it is []), and a message with 'or None'. Difftested (op binslicex: mutating, raising and non-index bounds) on 3.15.2." },
  { id := "bytesobj-list-ass-subscript-obj", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript", "list_ass_subscript_lock_held"]
    statement := "l[item] = v and del l[item] through list_ass_subscript, for every key including slices whose start, stop and step are objects whose __index__ may raise and may change the list: a non-index non-slice is TypeError('list indices must be integers or slices, not <type>'); an index is list_ass_subscript_lock_held's index arm; a slice converts step, then start, then stop, each on the list the previous left, and the first exception, or ValueError('slice step cannot be zero') right after the step, is the result with the list as the conversions left it; otherwise the result is the int-slice store or deletion with the converted bounds on that list (size read after every __index__; l[s] = l copies the list as they left it); with int/None parts it is the int-slice model itself. Witnesses on [0..5]: del l[i::j] with i appending 7, j appending 8 leaves [0, 2, 4, 8]; l[i::2] = [10, 11, 12] with i appending 9 raises the size-3-vs-4 ValueError."
    source := "listobject.c:3918-3934, :3752-3916; Objects/sliceobject.c:218-262", status := .proven
    prop := ``ListAssSubscriptObj, thm := some ``listAssSubscriptObj_proven
    notes := "ListAssX.lean listAssSubscriptW (the default build; the Py_GIL_DISABLED branch at :3922-3929 only changes which locks are held, platform scope) and listAssSubscriptLHX, whose slice arm assSliceArmX mirrors :3773-3908 directly and is proven equal to listAssSubscriptAny on int slices (any_slice_ok). The garbage PyMem_Malloc failing is allocator failure, out of scope. Rejected on 3.15.2 (smoke test): converting start before step ([0, 2, 4, 7]), reading the size before the conversions (the store would succeed), and a start's exception winning over a zero step. Difftested (op assx: object slice parts with pop/clear/append/raising __index__, deletion, self, tuples of matching and wrong length, non-iterables, raising and list-changing generators) on 3.15.2." },
  { id := "bytesobj-tuple-binary-slice", pyFile := "Objects/tupleobject.c", pyFns := []
    statement := "t[a:b] under BINARY_SLICE has the items of t[slice(a, b)], for an exact tuple and every pair of indices of any size."
    source := "twin: tuple_subscript", status := .proven
    prop := ``TupleBinarySlice, thm := some ``tupleBinarySlice_proven },
  { id := "bytesobj-iteritem-agrees", pyFile := "Objects/tupleobject.c", pyFns := ["tuple_iteritem", "list_iteritem"]
    statement := "tuple_iteritem and list_iteritem read what the iterators read and stop at the same place."
    source := "twin: the two iteration paths of a for loop", status := .proven
    prop := ``IterItemAgrees, thm := some ``iterItemAgrees_proven },
  { id := "bytesobj-list-del-like-pop", pyFile := "Objects/listobject.c", pyFns := ["list_ass_item_lock_held", "list_pop_impl"]
    statement := "del l[-1] and l.pop() leave the same list, allocation included, except for a list of one item, which pop clears."
    source := "listobject.c:1172, :1626-1630, :1636 (gh-158592)", status := .proven
    prop := ``ListDelLikePop, thm := some ``listDelLikePop_proven },
  { id := "bytesobj-list-ass-item-allocation", pyFile := "Objects/listobject.c", pyFns := ["list_ass_item_lock_held"]
    statement := "l[i] = x leaves the array alone, and del l[i] is list_resize to one item less."
    source := "listobject.c:1159-1179", status := .proven
    prop := ``ListAssItemAllocation, thm := some ``listAssItemAllocation_proven },
  { id := "bytesobj-list-resize-exact", pyFile := "Objects/listobject.c", pyFns := ["list_resize", "py_list_resize"]
    statement := "list_resize keeps the array when it is large enough and at most half empty or at most 32 slots, reallocates a larger array shrinking below half, allocates newsize + newsize/8 + 6 rounded down to a multiple of 4 (or newsize rounded up when the jump is larger), raises MemoryError growing past PY_SSIZE_T_MAX/8 slots, and never fails when shrinking."
    source := "listobject.c:96-216 (the comments at :103, :118-120, :144-146, :203-204; gh-158592)", status := .proven
    prop := ``ListResizeExact, thm := some ``listResizeExact_proven },
  { id := "bytesobj-list-ops-succeed", pyFile := "Objects/listobject.c"
    pyFns := ["list_resize", "valid_index", "list_append_impl", "_PyList_AppendTakeRefListResize", "ins1",
      "list_ass_item", "list_ass_item_lock_held", "list_clear_impl", "list_clear", "py_list_clear_impl",
      "list_extend_fast", "list_preallocate_exact", "list_extend_set", "list_ass_slice_lock_held", "list_ass_slice"]
    statement := "For every list with its invariant: append and insert succeed exactly when list_resize can grow the list by one (insert refuses NULL first, and clips its index); item store and delete succeed for every valid index and raise IndexError otherwise; clear frees the array; extend from a sequence or set and slice assignment succeed up to PY_SSIZE_T_MAX/16 items and raise MemoryError past PY_SSIZE_T_MAX/8, a list with no array taking an exact even allocation from a sequence and an over-allocation from a set; slice deletion always succeeds; a non-iterable raises TypeError."
    source := "Doc/library/stdtypes.rst mutable sequence types; listobject.c:502-528, :546-557, :893-921, :970-1089, :1159-1190, :1262-1298, :1388-1413", status := .proven
    prop := ``ListOpsSucceed, thm := some ``listOpsSucceed_proven
    notes := "The PyMem_Malloc of the recycle buffer in list_ass_slice_lock_held (:1006-1011) fails only when the allocator itself does, which no model here covers." },
  { id := "bytesobj-list-inplace-repeat", pyFile := "Objects/listobject.c"
    pyFns := ["list_inplace_repeat_lock_held", "list_inplace_repeat", "list_repeat_lock_held", "list_repeat"]
    statement := "For every list with its invariant: l *= 1 and [] *= n change nothing, l *= n for n < 1 frees the array, otherwise l *= n holds n copies up to PY_SSIZE_T_MAX/8 - 3 items and raises MemoryError past PY_SSIZE_T_MAX/8; the contents models of l * n and l *= n (sequences-list-repeat) are these functions."
    source := "Doc/library/stdtypes.rst common sequence operations, note (2); listobject.c:840-880, :1101-1156", status := .proven
    prop := ``ListInplaceRepeatSpec, thm := some ``listInplaceRepeatSpec_proven },
  { id := "bytesobj-capi-list-ops", pyFile := "Objects/listobject.c"
    pyFns := ["PyList_SetItem", "PyList_Insert", "PyList_Append", "PyList_SetSlice", "PyList_Clear", "PyList_Extend",
      "list_ass_slice", "list_extend_lock_held"]
    statement := "PyList_SetItem, PyList_Insert, PyList_Append, PyList_SetSlice, PyList_Clear and PyList_Extend refuse a non-list with SystemError; Insert and Append refuse NULL; on a list each does what the method does, success forced: insert and append exactly when the list can grow, slice deletion always, slice assignment up to PY_SSIZE_T_MAX/16 items, a non-iterable slice value raising TypeError, clear freeing the array, extend from a sequence."
    source := "Doc/c-api/list.rst", status := .proven
    prop := ``CApiListOps, thm := some ``cApiListOps_proven },
  { id := "bytesobj-capi-slice-concat", pyFile := "Objects/listobject.c"
    pyFns := ["PyList_GetSlice", "list_slice_lock_held", "PyList_New", "list_new_prealloc", "_PyList_Concat",
      "list_concat_lock_held"]
    statement := "PyList_GetSlice(a, i, j) is a[max(i,0):max(j,0)] for every pair of indices, exactly allocated; PyList_New(0) has no array and a size past PY_SSIZE_T_MAX/8 raises MemoryError; list_new_prealloc fails past that size; a + b refuses a non-list with the source's TypeError and is otherwise a's items then b's, or MemoryError past PY_SSIZE_T_MAX/8 items."
    source := "Doc/c-api/list.rst; listobject.c:261-327, :764-838; Include/pymem.h:63-65; Objects/obmalloc.c:1264", status := .proven
    prop := ``CApiSliceConcat, thm := some ``cApiSliceConcat_proven },
  { id := "bytesobj-list-clear", pyFile := "Objects/listobject.c"
    pyFns := ["list_clear_impl", "list_clear", "py_list_clear_impl", "PyList_Clear"]
    statement := "l.clear() and PyList_Clear leave every list empty with no array (sys.getsizeof 40) and release the old items last to first."
    source := "Doc/library/stdtypes.rst (s.clear()); listobject.c:900-911 (the list is emptied before the items are released)", status := .proven
    prop := ``ListClearSpec, thm := some ``listClearSpec_proven },
  { id := "bytesobj-contains-reentrant", pyFile := "Objects/listobject.c"
    pyFns := ["list_contains", "list_get_item_ref", "_PyList_GetItemRef"]
    statement := "x in l rereads the list after each comparison, for every comparison: it stops at the current end, goes on in the list the comparison left, and ends on a true or raising comparison; with an __eq__ that pops, only the first ceil(n/2) items are compared and n // 2 remain."
    source := "listobject.c:676-693; Doc/reference/expressions.rst membership tests", status := .proven
    prop := ``ContainsReentrant, thm := some ``containsReentrant_proven },
  { id := "bytesobj-repr-reentrant", pyFile := "Objects/listobject.c", pyFns := ["list_repr_impl", "list_repr"]
    statement := "repr(l) rereads the size and the slot after each item's repr, as the comment at listobject.c:621-622 requires: with a __repr__ that pops, the result is the repr of the first ceil(n/2) items and n // 2 remain; a list or tuple already being printed prints as [...] or (...)."
    source := "listobject.c:601-654 (the comment at :621-622); Objects/object.c Py_ReprEnter", status := .proven
    prop := ``ReprReentrant, thm := some ``reprReentrant_proven },
  { id := "bytesobj-list-ass-slice-clear", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_slice_lock_held", "list_extend_fast"]
    statement := "A slice assignment or deletion whose result is empty frees the array; extend from a sequence into a list whose array has room and is at most half empty keeps that array."
    source := "listobject.c:1006-1010, :1275-1283, :121-128", status := .proven
    prop := ``ListAssSliceClear, thm := some ``listAssSliceClear_proven },
  { id := "bytesobj-list-extend-dispatch", pyFile := "Objects/listobject.c"
    pyFns := ["_list_extend", "list_extend_impl", "_PyList_Extend", "list_inplace_concat", "list_extend_dict",
      "list_extend_dictitems", "list_extend_set", "list_extend_iter_lock_held"]
    statement := "_list_extend tests exact types, so a subclass of list, tuple, set or dict goes to its own iterator; an exact dict and its keys view store the keys and the values view the values, success forced; the items view stores a tuple per entry and, when one fails, keeps the old items and the pairs built so far; the generic path reads the size after the length hint, and a failed append keeps what was appended."
    source := "Doc/library/stdtypes.rst (s.extend(t)); listobject.c:1300-1373, :1415-1532", status := .proven
    prop := ``ListExtendDispatch, thm := some ``listExtendDispatch_proven },
  { id := "bytesobj-list-extend-iter-reentrant", pyFile := "Objects/listobject.c"
    pyFns := ["list_extend_iter_lock_held"]
    statement := "list.extend from an iterator that appends z to the list before yielding each item leaves old ++ [z, x0, z, x1, ...], for every list and every such iterator: the size and allocation are reread after each __next__."
    source := "listobject.c:1338-1365", status := .proven
    prop := ``ListExtendIterReentrant, thm := some ``listExtendIterReentrant_proven },
  { id := "bytesobj-sortslice-moves", pyFile := "Objects/listobject.c"
    pyFns := ["sortslice_copy", "sortslice_copy_incr", "sortslice_copy_decr", "sortslice_memcpy",
      "sortslice_memmove", "sortslice_advance"]
    statement := "Slot by slot, for every slice: sortslice_copy puts s2[j] at s1[i] in keys and values and changes nothing else; copy_incr and copy_decr copy at the cursors and step them forward or back; memcpy and memmove put s2[j+k] at s1[i+k] for k < n, memmove reading the source as it was; advance moves the cursor n slots; a slice without values stays without."
    source := "listobject.c:1660-1723 (keys and values always moved in sync)", status := .proven
    prop := ``SortsliceMoves, thm := some ``sortsliceMoves_proven },
  { id := "bytesobj-repr-step", pyFile := "Objects/listobject.c", pyFns := ["list_repr_impl"]
    statement := "For every item __repr__, including one that replaces, inserts or removes items: each pass of repr(l) tests the index against the size of the list the previous __repr__ left, reads the item from that list's current array, and goes on with the list the __repr__ leaves; past the end it closes the bracket; a raising __repr__ ends it."
    source := "listobject.c:621-640 (the comment at :621-624)", status := .proven
    prop := ``ReprStep, thm := some ``reprStep_proven },
  { id := "bytesobj-list-extend-iter-wf", pyFile := "Objects/listobject.c", pyFns := ["list_extend_iter_lock_held"]
    statement := "list.extend from a generic iterable keeps the list's invariant (allocated covers the items, an array exists when anything is allocated) for every iterator whose callbacks keep it, including one that clears the list or replaces its array: the size and allocation are reread after each __next__."
    source := "listobject.c:1338-1365 (the reread at :1350)", status := .proven
    prop := ``ListExtendIterWF, thm := some ``listExtendIterWF_proven },
  { id := "bytesobj-sort-compare-tied", pyFile := "Objects/listobject.c", pyFns := ["safe_object_compare", "unsafe_tuple_compare"]
    statement := "list.sort with safe_object_compare leaves a permutation whatever __lt__ does and is the model's sort when __lt__ never raises; unsafe_tuple_compare calls tuple_elem_compare exactly when the first elements differ, returns its answer, never calls it after an equal first element, and is tuple < for every tuple_elem_compare that agrees with < on the first elements."
    source := "listobject.c:2788-2792, :2904-2938 (the i == 0 test at :2934)", status := .proven
    prop := ``SortCompareTied, thm := some ``sortCompareTied_proven },
  { id := "bytesobj-sortslice-reverse", pyFile := "Objects/listobject.c", pyFns := ["sortslice_reverse", "PyList_Reverse"]
    statement := "sortslice_reverse(s, n) puts slot n - 1 - t of the keys, and of the values when there are any, at slot t for t < n and leaves the rest; PyList_Reverse refuses a non-list with SystemError."
    source := "listobject.c:1956-1961, :3263-3278", status := .proven
    prop := ``SortsliceReverseSlots, thm := some ``sortsliceReverseSlots_proven },
  { id := "bytesobj-list-iter-states", pyFile := "Objects/listobject.c"
    pyFns := ["listiter_len", "listreviter_len", "listiter_setstate", "listreviter_setstate"]
    statement := "The list iterators' length hints on every branch (what is left, 0 when exhausted, 0 when the list shrank below the index, 0 when it_seq is NULL) and __setstate__ clipping to [-1, len] (reversed: [-1, len - 1]), nothing on an exhausted iterator, TypeError for a non-int; reversed([1, 2, 3]).__setstate__(10) then next() gives 3."
    source := "listobject.c:4112-4147, :4267-4299", status := .proven
    prop := ``ListIterStates, thm := some ``listIterStates_proven },
  { id := "bytesobj-list-init-iterable", pyFile := "Objects/listobject.c"
    pyFns := ["list___init___impl", "list_vectorcall", "list_richcompare_impl", "list_richcompare"]
    statement := "list.__init__(iterable) drops the old items and holds the iterable's, list(x) is that on a new list (TypeError for a non-iterable), success forced up to PY_SSIZE_T_MAX/16 items; a list comparison with a non-list operand is NotImplemented."
    source := "listobject.c:3464-3465, :3543-3590", status := .proven
    prop := ``ListInitIterable, thm := some ``listInitIterable_proven },
  { id := "bytesobj-list-index-step", pyFile := "Objects/listobject.c"
    pyFns := ["list_index_impl", "list_get_item_ref", "valid_index"]
    statement := "For every comparison, including one that changes the list: each pass of l.index stops at the bound clipped on entry or past the current end without a call, otherwise compares the current item and returns i (true), the exception (raising) or goes on at i + 1 with the list the comparison left (false); falling out is ValueError('list.index(x): x not in list'); an __eq__ that is false and pops leaves the first n // 2 items and raises that ValueError."
    source := "listobject.c:3345-3375 (the reread at :3361)", status := .proven
    prop := ``IndexStep, thm := some ``indexStep_proven },
  { id := "bytesobj-list-index-call", pyFile := "Objects/listobject.c", pyFns := ["list_index_impl"]
    statement := "l.index(x, start, stop) converts start then stop (an int saturates, __index__ runs and may raise or change the list, a non-index is TypeError('slice indices must be integers or have an __index__ method')), a failure stops before the next step, and list_index_impl then runs on the list as the conversions left it, searching exactly the positions of range(*slice(start, stop).indices(len(l)))."
    source := "Objects/clinic/listobject.c.h:320-348; Python/ceval.c:2957-2979; listobject.c:3350-3359; Doc/library/stdtypes.rst (s.index(x[, i[, j]]))", status := .proven
    prop := ``IndexCall, thm := some ``indexCall_proven },
  { id := "bytesobj-list-count-step", pyFile := "Objects/listobject.c"
    pyFns := ["list_count_impl", "list_get_item_ref", "valid_index"]
    statement := "For every comparison, including one that changes the list: each pass of l.count returns the count past the current end, counts an identical item without a call, otherwise compares and goes on at i + 1 with the list the comparison left (one more for true), or returns the exception; an __eq__ that is true and pops counts ceil(n/2) and leaves n // 2 items."
    source := "listobject.c:3386-3410 (the reread at :3392)", status := .proven
    prop := ``CountStep, thm := some ``countStep_proven },
  { id := "bytesobj-list-remove-step", pyFile := "Objects/listobject.c", pyFns := ["list_remove_impl"]
    statement := "For every comparison, including one that changes the list: l.remove raises ValueError('list.remove(x): x not in list') past the current end, goes on at i + 1 with the list a false comparison left, returns a raising comparison's exception, and on a true one deletes position i of the list the comparison left (nothing when it is now shorter), which never fails on a well-formed list."
    source := "listobject.c:3424-3445 (the size test at :3430, the deletion at :3436)", status := .proven
    prop := ``RemoveStep, thm := some ``removeStep_proven },
  { id := "bytesobj-list-remove-result", pyFile := "Objects/listobject.c", pyFns := ["list_remove_impl"]
    statement := "For every element type and every comparison that leaves the list alone (it may raise): l.remove(x) deletes the item at the first position whose comparison is not false when that comparison is true, raises its exception with the list unchanged when it raises, and raises ValueError('list.remove(x): x not in list') with the list unchanged when every comparison is false."
    source := "Doc/library/stdtypes.rst (s.remove(x)); listobject.c:3424-3445", status := .proven
    prop := ``RemoveResult, thm := some ``removeResult_proven },
  { id := "bytesobj-list-subscript-dispatch", pyFile := "Objects/listobject.c"
    pyFns := ["list_subscript", "list_item"]
    statement := "l[item]: an __index__ runs first (its exception propagates; a value outside Py_ssize_t is IndexError('cannot fit <type> into an index-sized integer')) and the size is read after it, giving item n (or n + len) of the list as __index__ left it or IndexError('list index out of range'); an int is the same without code; a slice is list_slice_subscript; anything else is TypeError('list indices must be integers or slices, not <type>')."
    source := "listobject.c:3711-3733, :695-714", status := .proven
    prop := ``SubscriptDispatch, thm := some ``subscriptDispatch_proven },
  { id := "bytesobj-list-ass-subscript-arms", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript_lock_held", "list_ass_item_lock_held"]
    statement := "l[item] = v and del l[item] outside the slice arm: __index__ runs first and the size is read after it; in range, the store replaces item k and keeps the array, the deletion removes item k and never fails on a well-formed list; out of range IndexError('list assignment index out of range'); outside Py_ssize_t IndexError('cannot fit ...'); a non-index non-slice is TypeError('list indices must be integers or slices, not <type>')."
    source := "listobject.c:3752-3766, :3910-3914, :1159-1179", status := .proven
    prop := ``AssSubscriptArms, thm := some ``assSubscriptArms_proven },
  { id := "bytesobj-list-ass-slice-errors", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript_lock_held", "adjust_slice_indexes"]
    statement := "The slice arm of l[s] = v / del l[s] refuses before changing anything: a zero step is ValueError('slice step cannot be zero'), a value PySequence_Fast refuses is TypeError('must assign iterable to extended slice') for every slice, and an extended slice given a sequence of the wrong length is ValueError('attempt to assign sequence of size <len(t)> to extended slice of size <L>') with L = len(range(*s.indices(len(l))))."
    source := "listobject.c:3766-3876", status := .proven
    prop := ``AssSliceErrors, thm := some ``assSliceErrors_proven },
  { id := "bytesobj-list-ass-slice-iter", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript_lock_held", "adjust_slice_indexes"]
    statement := "l[s] = it for an iterable that PySequence_Fast has to iterate (user code that may raise or change the list): the slice is unpacked first, an exception from the iteration is the result with the list as the iteration left it, and otherwise the store runs on that list with its size read after the iteration, as a store of the same items from a list."
    source := "listobject.c:3769, :3846-3858", status := .proven
    prop := ``AssSliceIter, thm := some ``assSliceIter_proven },
  { id := "bytesobj-list-del-slice", pyFile := "Objects/listobject.c"
    pyFns := ["list_ass_subscript_lock_held", "adjust_slice_indexes", "list_ass_slice_lock_held"]
    statement := "For every well-formed list and every slice s with int/None parts and a non-zero step, del l[s] succeeds, keeps the list well formed, and leaves exactly the items whose positions are not in range(*s.indices(len(l))), in order: step 1, an empty slice, and the extended-slice compaction loop with its negative-step normalisation and tail move."
    source := "Doc/library/stdtypes.rst (del s[i:j:k]); listobject.c:3773-3837", status := .proven
    prop := ``DelSlice, thm := some ``delSlice_proven },
  { id := "bytesobj-list-iter-reduce-order", pyFile := "Objects/listobject.c"
    pyFns := ["listiter_reduce", "listreviter_reduce", "listiter_reduce_general"]
    statement := "For every builtins lookup, including one whose key __eq__ exhausts the iterator or changes the list (gh-101765) or one that fails: list_iterator.__reduce__ looks up iter and list_reverseiterator.__reduce__ looks up reversed, the result names what the lookup returned, the index and the list are read after the lookup ((callable, (seq,), index) for a live index, (callable, ([],)) otherwise), and a failed lookup's exception is the result."
    source := "listobject.c:4126-4130, :4278-4282, :4303-4335; Python/ceval.c:2651-2658", status := .proven
    prop := ``ReduceOrder, thm := some ``reduceOrder_proven },
  { id := "bytesobj-list-slice-subscript", pyFile := "Objects/listobject.c"
    pyFns := ["list_slice_subscript", "_PyList_SliceSubscript"]
    statement := "l[start:stop:step] of a list: ValueError 'slice step cannot be zero' for step 0, else a new list whose item k is l[start + k * step] with the indices that slice.indices gives; _PyList_SliceSubscript is the same function under the lock."
    source := "listobject.c:3694-3703, :3706-3709", status := .proven
    prop := ``Mend.ListSlice, thm := some ``Mend.listSlice_proven
    notes := "BytesObj/Seq/Mend.lean. Wrong functions refuted there: an empty list for step 0, step 0 read as 1, always the error. The positions are those of RangeSlice.listSlicePositions, a mirror of the C steps, which RangeSlice proves equal to the range. Limits: bounds are ints or None; allocation succeeds. _PyList_SliceSubscript calls list_slice_subscript between Py_BEGIN_CRITICAL_SECTION and its end, which do nothing in the GIL build." },
  { id := "bytesobj-tuple-from-items", pyFile := "Objects/listobject.c"
    pyFns := ["PyList_AsTuple", "_PyTuple_FromStackRefStealOnSuccess", "_PyTuple_FromArraySteal"]
    statement := "PyList_AsTuple, _PyTuple_FromStackRefStealOnSuccess and _PyTuple_FromArraySteal: no items give the empty tuple singleton (an empty list too, though its item array is NULL), else a new tuple with the items in order; PyList_AsTuple of NULL or of an object that is no list is a SystemError (bad internal call)."
    source := "listobject.c:3281-3293; tupleobject.c:472-494, :497-516", status := .proven
    prop := ``Mend.ToTuple, thm := some ``Mend.toTuple_proven
    notes := "BytesObj/Seq/Mend.lean. Wrong functions refuted there: SystemError for an empty list, a new empty tuple in each of the two constructors, the items in reverse. Limits: allocation succeeds; reference counts are not modelled." }
]

end PyLean.BytesObj.Seq
