import PyLean.Registry
import PyLean.ListSort.Props
import PyLean.ListSort.Diff
import PyLean.ListSort.FallibleExits
import PyLean.ListSort.CountRunMax
import PyLean.ListSort.CountRunInput
import PyLean.ListSort.FallibleSteps
import PyLean.ListSort.CountRunFail
import PyLean.ListSort.PreSort
import PyLean.ListSort.ForceCollapse
import PyLean.ListSort.FloatCompare

/-!
`list.sort` (powersort/timsort in `Objects/listobject.c`, `Objects/listsort.txt`), CPython 3.15.2.

The model (`ListSort/Model.lean`) mirrors `count_run`, `binarysort`,
`gallop_left`/`gallop_right`, `merge_lo`/`merge_hi`/`merge_at`, `powerloop`,
`found_new_run`, `merge_force_collapse`, the minrun generator (`merge_init`,
`minrun_next`) and the main loop of `list_sort_impl`, counting every `<` call; the
difftest checks results, exact `<`-call counts and run lengths against CPython. Items are compared by an
integer-valued key (`kf`), which covers Python ints with `<` (`kf = id`),
`(value, index)` pairs and `key=` functions returning ints; the permutation and
stack properties hold for every comparison function. `ListSort/Fallible.lean` is the same code with a
comparison and a key function that may raise (`goto fail`, `keyfunc_fail`) and a key function that may
change the list ("list modified during sort"); it is the model when nothing raises. Mutation of the
list by a comparison is out of scope.
-/

namespace PyLean.ListSort

open PyLean.Registry

def entries : List Entry := [
  { id := "listsort-powerloop-first-bit", pyFile := "Objects/listobject.c", pyFns := ["powerloop"]
    statement := "For all s1, n1 >= 1, n2 >= 1, n with s1+n1+n2 <= n, powerloop(s1, n1, n2, n) returns the first bit position L >= 1 at which the binary expansions of (s1 + n1/2)/n and (s1 + n1 + n2/2)/n differ, and 2^L < 2n."
    source := "listsort.txt:446-468 (the definition of a run's power)", status := .proven
    prop := ``PowerloopFirstBit, thm := some ``powerloopFirstBit_proven },
  { id := "listsort-powerloop-no-overflow", pyFile := "Objects/listobject.c", pyFns := ["powerloop"]
    statement := "For every list length n <= 2**62 and all valid runs, no intermediate value of powerloop (2*s1 + n1, a + n1 + n2, and every shifted a, b) reaches 2**63, so the Py_ssize_t arithmetic never overflows."
    source := "invariant: no signed overflow; listsort.txt:483-488 argues it from n <= PY_SSIZE_T_MAX/sizeof(PyObject*)", status := .proven
    prop := ``PowerloopNoOverflow, thm := some ``powerloopNoOverflow_proven
    notes := "Precondition n <= 2**62: real lists have at most PY_SSIZE_T_MAX/8 = 2**60-1 items (list_resize). For 2**62 < n < 2**63 the model's overflow flag can be set (b reaches 2n-1); unreachable from Python." },
  { id := "listsort-powers-strict", pyFile := "Objects/listobject.c", pyFns := ["found_new_run", "powerloop"]
    statement := "For every list length N <= PY_SSIZE_T_MAX and every sequence of positive run lengths summing to at most N, after each found_new_run + push the powers stored on the pending stack are >= 1 and strictly increase towards the top."
    source := "listsort.txt:497-498; assert at listobject.c:2739", status := .proven
    prop := ``PolicyPowersStrict, thm := some ``policyPowersStrict_proven
    notes := "Quantifies over arbitrary run structures, not only those count_run/minrun produce. The proof keeps, per stack entry, a ghost list of the original runs merged into it." },
  { id := "listsort-stack-bound", pyFile := "Objects/listobject.c", pyFns := ["found_new_run", "list_sort_impl"]
    statement := "For every N <= PY_SSIZE_T_MAX and every non-empty sequence of positive run lengths summing to at most N, after each push the pending stack holds s entries with 2^s < 4N (s <= ceil(log2 N) + 1), and assert(ms.n < MAX_MERGE_PENDING) holds before every push."
    source := "invariant: ms->pending has MAX_MERGE_PENDING = 64 slots (listobject.c:1744, :1796); assert at :3165", status := .proven
    prop := ``PolicyStackBound, thm := some ``policyStackBound_proven },
  { id := "listsort-stack-bound-tight", pyFile := "Objects/listobject.c", pyFns := ["found_new_run"]
    statement := "The bound is attained: for N = 3 * 2**61 <= PY_SSIZE_T_MAX the runs [2**61, 2**61, 2**60, ..., 2, 1, 1] fill all 64 pending slots (and the assert still holds)."
    source := "listobject.c:1739-1743 (\"plenty large enough for all cases\")", status := .proven
    prop := ``PolicyStackTight, thm := some ``policyStackTight_proven
    notes := "MAX_MERGE_PENDING is exactly large enough for arbitrary run structures on 64-bit builds. With real runs (>= minrun >= 32 except the last) the stack stays far smaller, and real lists have < 2**60 items." },
  { id := "listsort-stack-comment-log2", pyFile := "Objects/listobject.c", pyFns := ["found_new_run"]
    statement := "For every list length n and every run structure (runs not forced to minrun), the pending stack needs at most floor(log2(n)) + 1 entries."
    source := "comment at listobject.c:1739-1743", status := .refuted
    prop := ``StackCommentLog2, thm := some ``stackCommentLog2_refuted
    bug := some "listsort-stack-comment-log2"
    notes := "n = 3, runs [1, 1, 1] reach 3 > floor(log2 3) + 1 = 2 entries; the true bound is ceil(log2 n) + 1 (listsort-stack-bound), attained (listsort-stack-bound-tight). Comment only: the code is safe." },
  { id := "listsort-sort-push-assert", pyFile := "Objects/listobject.c", pyFns := ["list_sort_impl", "count_run", "binarysort", "found_new_run"]
    statement := "For every item type, every comparison function (including inconsistent ones) and every list of length <= PY_SSIZE_T_MAX, the sort never violates assert(ms.n < MAX_MERGE_PENDING) before pushing a run."
    source := "invariant: the assert at listobject.c:3165 is compiled out of release builds, where a violation would write past ms.pending[]", status := .proven
    prop := ``SortPushAssert, thm := some ``sortPushAssert_proven
    notes := "Run lengths come from the model's count_run/binarysort for an arbitrary lt; only 1 <= n <= nremaining is used." },
  { id := "listsort-minrun", pyFile := "Objects/listobject.c", pyFns := ["minrun_next", "merge_init"]
    statement := "With e the smallest exponent such that N >> e < 64 and P = 2^e, call k (from 0) of minrun_next returns floor((k+1)N/P) - floor(kN/P) and leaves mr_current = kN mod P. So for N < 64 every value is N; for N >= 64, 32 * P <= N < 64 * P and every value lies in [32, MAX_MINRUN]; any m consecutive values add up to floor(mN/P) or one more; the first P values add up to exactly N; every value is 32 for a power of two >= 64; and mr_current + listlen stays in Py_ssize_t for N <= 2**62."
    source := "listobject.c:2282-2288, :2767-2775 and listsort.txt:307-392", status := .proven
    prop := ``MinrunSpec, thm := some ``minrunSpec_proven
    notes := "Replaces the 3.14 merge_compute_minrun. Also discharges binarysort's assert n <= MAX_MINRUN at :1843 (force <= minrun). Only the mr_* fields of merge_init are covered here. N <= 2**62 is the bound listsort-powerloop-no-overflow uses: real lists have at most 2**60 - 1 items. The run lengths are difftested against the interpreter (fn \"runs\"); that a real sort draws these values in this order is the model's sortStep, not a separate theorem." },
  { id := "listsort-gallop", pyFile := "Objects/listobject.c", pyFns := ["gallop_left", "gallop_right"]
    statement := "On every sorted vector a[0:n] and every 0 <= hint < n, gallop_left returns the number of items < key (a[k-1] < key <= a[k]) and gallop_right the number of items <= key (a[k-1] <= key < a[k])."
    source := "docstrings at listobject.c:2066-2086 and :2162-2170", status := .proven
    prop := ``GallopSpec, thm := some ``gallopSpec_proven },
  { id := "listsort-binarysort", pyFile := "Objects/listobject.c", pyFns := ["binarysort"]
    statement := "binarysort(a, n, ok) with a[:max(ok,1)] sorted and max(ok,1) <= n leaves the stable sort of a[:n] followed by a[n:]."
    source := "comment at listobject.c:1822-1831 (\"a stable binary insertion sort\")", status := .proven
    prop := ``BinarysortStable, thm := some ``binarysortStable_proven },
  { id := "listsort-count-run", pyFile := "Objects/listobject.c", pyFns := ["count_run"]
    statement := "count_run on a non-empty slice returns 1 <= n <= len and replaces the first n items by their stable sort (ascending runs, descending runs whose all-equal groups keep their order, plus the ascending extension), leaving the rest untouched."
    source := "comments at listobject.c:1963-1970, :2005-2017, :2026-2029", status := .proven
    prop := ``CountRunSpec, thm := some ``countRunSpec_proven },
  { id := "listsort-merge-at", pyFile := "Objects/listobject.c", pyFns := ["merge_at", "merge_lo", "merge_hi"]
    statement := "merge_at on two sorted non-empty adjacent runs produces the stable sort of their concatenation, through merge_lo or merge_hi, galloping or not, for every min_gallop."
    source := "comments at listobject.c:2341-2346, :2473-2478, :2615-2617", status := .proven
    prop := ``MergeAtStable, thm := some ``mergeAtStable_proven
    notes := "merge_lo/merge_hi are proven under the preconditions merge_at establishes (B[0] < A[0], A[-1] > all of B)." },
  { id := "listsort-perm-any-compare", pyFile := "Objects/listobject.c", pyFns := ["list_sort_impl"]
    statement := "For every item type and every comparison function, however inconsistent, the result of list.sort (with or without reverse) is a permutation of the input."
    source := "listobject.c:2940-2944 (\"nothing is lost or duplicated\")", status := .proven
    prop := ``PermAnyCompare, thm := some ``permAnyCompare_proven
    notes := "Inconsistent comparisons are modelled; comparisons that raise are not." },
  { id := "listsort-stable-sort", pyFile := "Objects/listobject.c", pyFns := ["list.sort"]
    statement := "For every item type and integer-valued key compared with <, list.sort() returns the stable sort: sorted by key, a permutation, and for every key value the items with that key in their original order."
    source := "list.sort docstring, listobject.c:2953-2961; Doc/library/stdtypes.rst (list.sort)", status := .proven
    prop := ``SortIsStableSort, thm := some ``sortIsStableSort_proven },
  { id := "listsort-int-sorted-stable", pyFile := "Objects/listobject.c", pyFns := ["list.sort"]
    statement := "For every list of ints, sorted() is non-decreasing and a permutation; sorting (value, index) pairs by value leaves equal values with increasing indices."
    source := "list.sort docstring, listobject.c:2953-2956", status := .proven
    prop := ``IntSortStable, thm := some ``intSortStable_proven },
  { id := "listsort-reverse-stable", pyFile := "Objects/listobject.c", pyFns := ["list.sort"]
    statement := "list.sort(reverse=True) equals reversing, stably sorting and reversing back, which is the stable sort by descending key (equal keys keep their original order)."
    source := "listobject.c:3132-3138, :3201-3202; Doc/howto/sorting.rst (\"The reverse parameter still maintains sort stability\")", status := .proven
    prop := ``ReverseStable, thm := some ``reverseStable_proven },
  { id := "listsort-key", pyFile := "Objects/listobject.c", pyFns := ["list.sort"]
    statement := "list.sort(key=f, reverse=r) with integer keys computed once per item sorts the items stably by f (by descending f when r), the items moving in lockstep with their keys."
    source := "list.sort docstring, listobject.c:2958-2959; :2948-2959", status := .proven
    prop := ``KeySortStable, thm := some ``keySortStable_proven },
  { id := "listsort-long-compare", pyFile := "Objects/listobject.c", pyFns := ["unsafe_long_compare", "unsafe_object_compare", "long_compare", "long_richcompare"]
    statement := "For all-int keys of every size, the compare chosen by the pre-sort check (unsafe_long_compare when all keys are compact, long_richcompare otherwise) agrees with < on every pair of keys; an int is compact exactly when |x| < 2**30 and _PyLong_CompactValue(x) is then x; long_compare's sign, digit-count and digit-loop logic is correct for all ints."
    source := "assert at listobject.c:2879 (res == PyObject_RichCompareBool(v, w, Py_LT)); the pre-sort check at :2964-3059", status := .proven
    prop := ``LongCompareAgrees, thm := some ``longCompareAgrees_proven
    notes := "Ints are modelled as a sign and little-endian 30-bit digits (Include/cpython/longintrepr.h); the 15-bit-digit build is not covered. The whole sort with this compare is difftested (fn \"plain\"), not proven equal to the sort with Int <." },
  { id := "listsort-object-compare", pyFile := "Objects/listobject.c", pyFns := ["unsafe_object_compare"]
    statement := "For every result type, unsafe_object_compare answers as PyObject_RichCompareBool when v's type no longer has key_richcompare or the slot returns NotImplemented, raises what the slot raises, takes a bool as it is, and decides any other object with PyObject_IsTrue, whose exception propagates."
    source := "listobject.c:2799-2832", status := .proven
    prop := ``ObjectCompareSpec, thm := some ``objectCompareSpec_proven
    notes := "The rich comparison, PyObject_IsTrue and the fallback are parameters with no assumptions. Difftested on two-item lists (fn \"objcmp\"). The sameSlot = false branch is not difftested: slot_tp_richcompare on a type without __lt__ returns NotImplemented, so the branch gives the same answer as the slot would and cannot be told apart from Python. A raising comparison in the whole sort is listsort-perm-on-error and listsort-fails." },
  { id := "listsort-presort-select", pyFile := "Objects/listobject.c", pyFns := ["list_sort_impl"]
    statement := "For every list of at least two keys, the pre-sort check picks: if the first key is an exact non-empty tuple, unsafe_tuple_compare when every key is one (with tuple_elem_compare chosen as below from the first items, safe_object_compare for tuples of tuples) and safe_object_compare otherwise; else, when every key has the first key's exact type, unsafe_latin_compare (str, all 1-byte kind), unsafe_long_compare (int, all compact), unsafe_float_compare (float), unsafe_object_compare (any other type with tp_richcompare), and safe_object_compare when the types differ or there is no tp_richcompare."
    source := "listobject.c:3029-3123 (the loop :3047-3086, the choice :3088-3122)", status := .proven
    prop := ``PreSortSelect, thm := some ``preSortSelect_proven
    notes := "The key is modelled by what the check reads (exact type by identity, 1-byte kind, compactness, tuple-ness and first item, tp_richcompare). That each chosen compare answers as PyObject_RichCompareBool(v, w, Py_LT) for its class is bytesobj-sort-compare-agree (latin, tuple), listsort-long-compare (int) and listsort-object-compare; unsafe_float_compare is the double < of float_richcompare. Not difftestable directly; smoke-tested through __lt__ call counts (unsafe_object_compare calls a NotImplemented __lt__ twice, the generic path once)." },
  { id := "listsort-sort-modified", pyFile := "Objects/listobject.c", pyFns := ["list_sort_impl"]
    statement := "For every comparison and key function that may raise and may change the list being sorted, list.sort() and list.sort(key=...) give the items of the same sort without those changes (what user code put in the list is dropped); an exception of the key function or of a comparison is the result whatever was done to the list; otherwise ValueError('list modified during sort') exactly when allocated is no longer -1 after the last call (clear() on the emptied list goes unnoticed); fewer than two items never raise it; and a comparison that gives the list an array makes the sort raise it unless it failed otherwise."
    source := "listobject.c:2984-2994, :3183-3225", status := .proven
    prop := ``SortModified, thm := some ``sortModified_proven
    notes := "A comparison is its result (a function of its operands that may raise) and its effect on the list at each call k; for a fixed input the calls are fixed, so effects depending on the operands are covered. Scope: the result does not depend on what earlier calls did to the list. Difftested (fn \"cmpmut\") with append, clear and pop at a chosen call, raising comparisons and raising, list-changing key functions." },
  { id := "listsort-fallible-agree", pyFile := "Objects/listobject.c"
    pyFns := ["binarysort", "count_run", "gallop_left", "gallop_right", "merge_lo", "merge_hi", "merge_at", "list_sort_impl"]
    statement := "With a comparison that never raises, the fallible binarysort, count_run, gallop_left, gallop_right, merge_lo, merge_hi, merge_at and list.sort (with and without a key function that leaves the list alone) compute exactly the model's result and comparison count and report no exception."
    source := "twin: the model of the success path", status := .proven
    prop := ``SortFallibleAgree, thm := some ``sortFallibleAgree_proven },
  { id := "listsort-perm-on-error", pyFile := "Objects/listobject.c"
    pyFns := ["binarysort", "count_run", "gallop_left", "gallop_right", "merge_lo", "merge_hi", "merge_at", "list_sort_impl"]
    statement := "For every comparison, raising or not, consistent or not, and every reverse, list.sort leaves a permutation of the items, including when a comparison raises partway: binarysort leaves the pivot in place, merge_lo and merge_hi copy the rest of the temp run back."
    source := "listobject.c:1829-1831; Doc/library/stdtypes.rst list.sort", status := .proven
    prop := ``SortPermOnError, thm := some ``sortPermOnError_proven },
  { id := "listsort-fail-exits", pyFile := "Objects/listobject.c"
    pyFns := ["gallop_left", "gallop_right", "merge_at", "merge_lo", "merge_hi", "binarysort", "count_run"]
    statement := "A raising comparison is passed on by every function: gallop returns -1 after its first comparison, merge_at with the runs untouched, merge_lo with b0 :: A ++ rest of B, merge_hi with A[:-1] ++ B ++ [A[-1]], binarysort and count_run with nothing moved."
    source := "listobject.c:1914, :1951, :2058, :2158, :2247, :2461-2463, :2601-2603, :2650, :2661", status := .proven
    prop := ``SortFailExits, thm := some ``sortFailExits_proven },
  { id := "listsort-fails", pyFile := "Objects/listobject.c", pyFns := ["list_sort_impl", "PyList_Sort", "count_run"]
    statement := "A comparison that always raises is called once and leaves the list unchanged, reverse=True too; a key function that raises leaves the list unchanged; a key function that changes the list makes a sort that otherwise succeeds raise ValueError('list modified during sort') with the sorted items in place; PyList_Sort refuses a non-list and returns -1 with the sort's exception."
    source := "listobject.c:2989-2994, :3013-3021, :3193-3204, :3231-3245", status := .proven
    prop := ``SortFails, thm := some ``sortFails_proven },
  { id := "listsort-count-run-maximal", pyFile := "Objects/listobject.c", pyFns := ["count_run"]
    statement := "For every comparison, count_run's run is the rest of the slice or is followed by an item smaller than its last one, so with listsort-count-run the length is pinned."
    source := "listobject.c:2004-2006, :2052-2055", status := .proven
    prop := ``CountRunMaximal, thm := some ``countRunMaximal_proven },
  { id := "listsort-count-run-input", pyFile := "Objects/listobject.c", pyFns := ["count_run"]
    statement := "With keys compared by <, the first n items of count_run's input are a non-increasing part then a non-decreasing part; an ascending run is the whole slice or has lo[0] < lo[n-1] with n >= 2; a descending part has at least 2 items, ends at the end or at a strictly larger item, and is followed by an extension whose first item is at least the run's first (the extension starts by comparing with the reversed run's last item, :2052-2054). With listsort-count-run-maximal (the extension ends at a smaller item) the length is pinned: 3 on [2, 1, 3, 0]."
    source := "listobject.c:1972-2064 (comments at :2005-2017, :2026-2029, :2048-2050)", status := .proven
    prop := ``CountRunInputRun, thm := some ``countRunInputRun_proven },
  { id := "listsort-fail-steps", pyFile := "Objects/listobject.c"
    pyFns := ["binarysort", "gallop_left", "gallop_right", "merge_lo", "merge_hi", "merge_at", "count_run", "list_sort_impl", "PyList_Sort"]
    statement := "At every comparison site and every state of its loop, a raising comparison stops the function there with the C array state: the binary search and the gallops' loops return the error, binarysort fails on any pivot with the sorted prefix, the pivot and the rest in place, merge_lo's straight and galloping exits leave merged ++ rest of A ++ rest of B and merge_hi's rest of A ++ rest of B ++ merged, later merges and the main loop stop; PyList_Sort returns 0 with the sorted list on success."
    source := "listobject.c:1914, :1951, :2004-2006, :2105, :2125, :2150, :2158, :2194, :2215, :2239, :2247, :2383, :2419, :2442, :2461-2463, :2521, :2555, :2601-2603, :3148-3175, :3241-3244", status := .proven
    prop := ``SortFailSteps, thm := some ``sortFailSteps_proven },
  { id := "listsort-fail-steps-2", pyFile := "Objects/listobject.c", pyFns := ["merge_hi", "merge_at", "count_run"]
    statement := "merge_hi's galloping gallop_left exit leaves rest of A ++ rest of B ++ merged with the B item copied; merge_at's second gallop fails with the runs untouched and passes on what merge_lo/merge_hi leave; count_run passes on its ascending scan's error with the slice untouched, and its descending loop fails on either comparison with the current equal group not reversed."
    source := "listobject.c:2031-2041, :2058-2059, :2573, :2601-2603, :2660-2670", status := .proven
    prop := ``SortFailSteps2, thm := some ``sortFailSteps2_proven },
  { id := "listsort-count-run-fail", pyFile := "Objects/listobject.c", pyFns := ["count_run"]
    statement := "count_run returns the error of its IFLT(lo[0], lo[n-1]) test with the slice untouched, of its descending loop with the slice as that loop leaves it, and of its ascending extension with the run already reversed and the rest in place, for every slice and comparison."
    source := "listobject.c:2020, :2031-2046, :2052-2059", status := .proven
    prop := ``CountRunFailSteps, thm := some ``countRunFailSteps_proven },
  { id := "listsort-force-collapse", pyFile := "Objects/listobject.c", pyFns := ["merge_force_collapse", "merge_at"]
    statement := "merge_force_collapse over the C run stack, with merge_at as a step that may fail, for every state type: on runs ... v, u, t (t on top) one iteration merges v and u (t sliding down) exactly when v is strictly shorter than t, else u and t; two runs are merged; fewer than two return with nothing done; a failing merge ends the loop at once, with the stack merge_at already updated (merged length recorded before the merge) and no later merge called; when no merge fails one run is left, with the bottom run's start and power and the total length; the C-order mirror computes the array, merge state and exception of Model.forceCollapse (and its stack when nothing fails), so the sort with it is the sort model, call count included."
    source := "listobject.c:2750-2764, :2618-2671 (stack update :2641-2644), :3174-3180", status := .proven
    prop := ``ForceCollapseSpec, thm := some ``forceCollapseSpec_proven
    notes := "ForceCollapse.lean forceCollapseC over the bottom-first pending array with the C indices; `i == ms->n - 3` is the signed test (false for two runs). Witnesses pin the choice: lengths [1, 5, 2] merge (0, 1, 5) then (0, 6, 2); [2, 5, 2] merge (2, 5, 2) then (0, 2, 7) (rejects <= for <, and always-merge-the-top-two); a second merge failing on [1, 1, 1, 1] stops with [0:2, 2:2] after two calls (rejects continuing after a failure, and returning the stack untouched). Rejected on 3.15.2 by __lt__ call counts (scratch evaluation of the variants against the interpreter, runs k*3+5i of the given lengths): always merging the top two gives 2889 calls on runs [384, 224, 64, 264, 104] (3.15.2: 2892); <= for < gives 877 on [150, 64, 150] (869) and 1185 on [128, 256, 128] (1183); going on after a failed merge gives 1102 on [384, 224, 64, 264] with __lt__ raising between run 3's first item and run 1 (1089, raising). Difftested (fn pairraise: a __lt__ raising on one pair, which first meet in a merge; fn sort: exact call counts) on 3.15.2." },
  { id := "listsort-float-compare", pyFile := "Objects/listobject.c", pyFns := ["unsafe_float_compare", "safe_object_compare"]
    statement := "unsafe_float_compare on exact binary64 values is the IEEE 754 < in the extended reals: false when either operand is any NaN, -0.0 < 0.0 and 0.0 < -0.0 both false, 1.0 < 2.0; on every pair of exact floats it answers as safe_object_compare (PyObject_RichCompareBool(v, w, Py_LT) through float_richcompare) and never raises, so list.sort with it is list.sort with the generic compare for every list and reverse; and when the pre-sort check selects it, every key is an exact float, so the agreement covers every pair the sort compares."
    source := "listobject.c:2883-2896 (the assert at :2894), :2787-2792, :3029-3123; Objects/object.c:1048-1148; floatobject.c:372-532", status := .proven
    prop := ``FloatCompareSpec, thm := some ``floatCompareSpec_proven
    notes := "The generic side is float_richcompare's model (float-compare-floats, against ieeeRel), not F64.lt, so the agreement compares two separately modelled bodies. Keys are KeyInfo with their double; invariants: an exact float key has a double, only a tuple has a first item. Scope: PyObject_RichCompare's recursion check is not modelled. Difftested (fn floatsort: bare floats with NaNs of both signs and payloads, signed zeros, infinities, subnormals, with reverse) on 3.15.2; rejected there: a bit-pattern order (sorted([1.0, -1.0]) is [-1.0, 1.0]), a sign-aware total order and <= for < (sorted([0.0, -0.0]) keeps [0.0, -0.0]), and NaN as the largest value (sorted([nan, 1.0, 0.5]) is [0.5, nan, 1.0])." }
]

end PyLean.ListSort
