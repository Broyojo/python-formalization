import PyLean.Registry
import PyLean.RangeSlice.Diff
import PyLean.RangeSlice.Model
import PyLean.RangeSlice.Spec
import PyLean.RangeSlice.Length
import PyLean.RangeSlice.Index
import PyLean.RangeSlice.Slice
import PyLean.RangeSlice.Iter
import PyLean.RangeSlice.CApi
import PyLean.RangeSlice.SliceHash
import PyLean.RangeSlice.RangeMisc
import PyLean.RangeSlice.Objects
import PyLean.RangeSlice.Search
import PyLean.RangeSlice.IterChoice
import PyLean.RangeSlice.SliceObjProps
import PyLean.RangeSlice.SliceIdxTwin
import PyLean.RangeSlice.ItemRepr
import PyLean.RangeSlice.SliceEffEntries

/-!
`range` and `slice`: `Objects/rangeobject.c`, `Objects/sliceobject.c`, CPython 3.15.2
(plus the list slicing path of `Objects/listobject.c`). Every property is
quantified over all Python ints, including values far outside `Py_ssize_t`.
-/

namespace PyLean.RangeSlice

open PyLean.Registry

def entries : List Entry := [
  { id := "rangeslice-len-fast-slow", pyFile := "Objects/rangeobject.c"
    pyFns := ["compute_range_length_long"]
    statement := "Whenever the C long fast path of compute_range_length (unsigned long get_len_of_range) produces a length, it equals the PyLong slow path's length."
    source := "invariant: fast path agrees with slow path", status := .proven
    prop := ``RangeLengthFastSlow, thm := some ``rangeLengthFastSlow_proven },
  { id := "rangeslice-new-length", pyFile := "Objects/rangeobject.c"
    pyFns := ["make_range_object"]
    statement := "range(start, stop[, step]) raises ValueError for step 0 and otherwise succeeds for all ints, storing start, stop, step and the mathematical length."
    source := "Doc/builtins/stdtypes.rst:1802 ('If step is zero, ValueError is raised')", status := .proven
    prop := ``RangeNewLength, thm := some ``rangeNewLength_proven },
  { id := "rangeslice-len-overflow", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_length"]
    statement := "len(r) is the mathematical length L when L <= sys.maxsize and raises OverflowError otherwise."
    source := "Doc/builtins/stdtypes.rst:1817-1819", status := .proven
    prop := ``LenOverflow, thm := some ``lenOverflow_proven },
  { id := "rangeslice-getitem", pyFile := "Objects/rangeobject.c"
    pyFns := ["compute_range_item", "compute_item"]
    statement := "r[i] is start + i*step (i + L for negative i) for -L <= i < L and raises IndexError otherwise, for all ints i."
    source := "invariant: sequence indexing", status := .proven
    prop := ``GetItemSeq, thm := some ``getItemSeq_proven },
  { id := "rangeslice-contains", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_contains_long"]
    statement := "For an int x, x in r holds exactly when x is one of the L elements start + k*step."
    source := "invariant: membership in the sequence", status := .proven
    prop := ``ContainsMem, thm := some ``containsMem_proven },
  { id := "rangeslice-index-count", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_index", "range_count"]
    statement := "For an int x, r.index(x) returns the k with r[k] == x and raises ValueError exactly for non-members; r.count(x) is 1 for members and 0 otherwise."
    source := "index/count docstrings, rangeobject.c:774-779", status := .proven
    prop := ``IndexCount, thm := some ``indexCount_proven },
  { id := "rangeslice-eq-sequence", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_equals"]
    statement := "r0 == r1 exactly when both ranges have the same length and the same elements."
    source := "Doc/builtins/stdtypes.rst:1883-1888 (ranges compare as sequences)", status := .proven
    prop := ``EqSameSeq, thm := some ``eqSameSeq_proven },
  { id := "rangeslice-eq-hash", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_equals"]
    statement := "Equal ranges hash the same tuple, so r0 == r1 implies hash(r0) == hash(r1)."
    source := "invariant: hash consistent with equality", status := .proven
    prop := ``EqHashConsistent, thm := some ``eqHashConsistent_proven },
  { id := "rangeslice-indices-in-bounds", pyFile := "Objects/sliceobject.c"
    pyFns := ["slice_indices", "_PySlice_GetLongIndices"]
    statement := "For n >= 0 and a non-zero step, s.indices(n) keeps the slice's step and every element of range(*s.indices(n)) is in [0, n)."
    source := "Doc/reference/datamodel.rst:1909-1916", status := .proven
    prop := ``IndicesInBounds, thm := some ``indicesInBounds_proven },
  { id := "rangeslice-slice-errors", pyFile := "Objects/sliceobject.c"
    pyFns := ["slice_indices", "PySlice_Unpack", "compute_slice"]
    statement := "s.indices(n) raises ValueError for n < 0; a zero step raises ValueError('slice step cannot be zero') in slice.indices, list slicing and range slicing alike."
    source := "invariant: same errors on all slicing paths", status := .proven
    prop := ``SliceErrors, thm := some ``sliceErrors_proven },
  { id := "rangeslice-list-slice-indices", pyFile := "Objects/sliceobject.c"
    pyFns := ["PySlice_Unpack", "PySlice_AdjustIndices", "list_slice_wrap", "list_slice_step_lock_held"]
    statement := "For 0 <= n <= sys.maxsize, list slicing (saturating Py_ssize_t PySlice_Unpack + PySlice_AdjustIndices + size_t cursor) reads exactly the positions range(*s.indices(n)) (PyLong _PySlice_GetLongIndices)."
    source := "Doc/reference/datamodel.rst:1915-1916 ('handled in a manner consistent with regular slices')", status := .proven
    prop := ``ListSliceIndices, thm := some ``listSliceIndices_proven },
  { id := "rangeslice-range-slice", pyFile := "Objects/rangeobject.c"
    pyFns := ["compute_slice", "_PySlice_GetLongIndices"]
    statement := "r[s] is a valid range whose k-th element is r[a + k*c] and whose length is len(range(a, b, c)), where (a, b, c) = s.indices(L) for the mathematical length L."
    source := "invariant: range slicing agrees with sequence slicing", status := .proven
    prop := ``RangeSliceSeq, thm := some ``rangeSliceSeq_proven },
  { id := "rangeslice-iter", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iter", "fast_range_iter", "rangeiter_next", "longrangeiter_next",
      "longrangeiter_next_lock_held"]
    statement := "iter(r) yields exactly r[0], r[1], ..., r[L-1] and then stops, whichever iterator type is chosen."
    source := "invariant: iteration yields the sequence", status := .proven
    prop := ``IterForward, thm := some ``iterForward_proven },
  { id := "rangeslice-reversed", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_reverse", "fast_range_iter", "rangeiter_next", "longrangeiter_next",
      "longrangeiter_next_lock_held"]
    statement := "reversed(r) yields exactly r[L-1], ..., r[0] and then stops, whichever iterator type is chosen (including near +-2**63 and +-2**64)."
    source := "invariant: reversed yields the sequence backwards", status := .proven
    prop := ``IterReversed, thm := some ``iterReversed_proven },
  { id := "rangeslice-iter-reduce", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iterator___reduce___impl", "longrange_iterator___reduce___impl",
      "range_iterator___length_hint___impl", "longrange_iterator___length_hint___impl"]
    statement := "After any number of next() calls on iter(r) or reversed(r), __length_hint__ is the number of remaining values and the range in __reduce__ yields exactly those values."
    source := "invariant: pickling round-trip", status := .proven
    prop := ``IterReduceResumes, thm := some ``iterReduceResumes_proven
    notes := "Holds for range_iterator only because range_iter/range_reverse check that start + len*step fits in a long; range_iterator___reduce___impl's len*step may itself wrap (benign under -fno-strict-overflow)." },
  { id := "rangeslice-setstate-clips", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iterator___setstate___impl"]
    statement := "it.__setstate__(state) clips any int state into [0, len] for every range iterator, as longrange_iterator does."
    source := "invariant: fast path (range_iterator) agrees with slow path (longrange_iterator)", status := .refuted
    prop := ``SetstateClips, thm := some ``setstateClips_refuted
    bug := some "rangeslice-iter-setstate-fast-slow-mismatch"
    notes := "range_iterator raises OverflowError for |state| > LONG_MAX. Low value: maintainers called setstate type differences implementation details in PR 141317." },
  { id := "rangeslice-setstate-skips", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iterator___setstate___impl", "longrange_iterator___setstate___impl"]
    statement := "For a state that fits a C long (any int on longrange_iterator), it.__setstate__(state) moves the iterator exactly as max(0, min(state, len)) calls of next() would."
    source := "invariant: __setstate__ restores an iteration position (range_iterator___reduce___impl and __setstate__ pair for pickling)", status := .proven
    prop := ``SetstateSkips, thm := some ``setstateSkips_proven
    notes := "The hypothesis on range_iterator is exactly the refuted rangeslice-setstate-clips." },
  { id := "rangeslice-setstate-state-types", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iterator___setstate___impl", "longrange_iterator___setstate___impl"]
    statement := "longrange_iterator.__setstate__ raises TypeError for every state that is not an exact int, without calling __index__; range_iterator.__setstate__ takes the value of an int subclass or of __index__ and propagates what __index__ raises."
    source := "rangeobject.c:929-931 vs :1103-1106", status := .proven
    prop := ``SetstateStateTypes, thm := some ``setstateStateTypes_proven
    notes := "The twins differ on bool and __index__ by design: PR 141317's review calls that an implementation detail." },
  { id := "rangeslice-getindices-contract", pyFile := "Objects/sliceobject.c"
    pyFns := ["PySlice_GetIndices"]
    statement := "PySlice_GetIndices returns -1 whenever it leaves an exception set."
    source := "Doc/c-api/slice.rst:32-40", status := .refuted
    prop := ``GetIndicesContract, thm := some ``getIndicesContract_refuted
    bug := some "rangeslice-pyslice-getindices-success-with-exception" },
  { id := "rangeslice-slice-hash-eq", pyFile := "Objects/sliceobject.c", pyFns := ["slice_hash", "slice_richcompare"]
    statement := "If the parts' __hash__ agrees with == (equal parts hash alike), equal slices have equal hashes, and a part whose hash raises makes both raise alike."
    source := "invariant: the __hash__/__eq__ contract (Doc/reference/datamodel.rst, object.__hash__)", status := .proven
    prop := ``SliceHash.SliceHashEq, thm := some ``SliceHash.sliceHashEq_proven
    notes := "sliceHash is checked against hash(slice(a, b, c)) for int parts by the rangeslice difftest; sliceHashEq_needs_precondition shows the assumption is needed." },
  { id := "rangeslice-range-bool", pyFile := "Objects/rangeobject.c", pyFns := ["range_bool"]
    statement := "bool(r) is true exactly when the range has a first element, for every range object, without raising even when len(r) overflows."
    source := "invariant: truth of a sequence is non-emptiness (Doc/library/stdtypes.rst, truth value testing)", status := .proven
    prop := ``RangeBoolNonEmpty, thm := some ``rangeBoolNonEmpty_proven },
  { id := "rangeslice-range-reduce-round-trip", pyFile := "Objects/rangeobject.c", pyFns := ["range_reduce", "range_new", "range_vectorcall"]
    statement := "Calling range(*args) or range.__new__(range, *args) with r.__reduce__()'s arguments rebuilds a range object equal to r, field for field, for every range object."
    source := "invariant: pickling round-trips", status := .proven
    prop := ``RangeReduceRoundTrip, thm := some ``rangeReduceRoundTrip_proven
    notes := "The keyword and argument-object behaviour of both entry points is rangeslice-range-call-objects." },
  { id := "rangeslice-len-exact", pyFile := "Objects/rangeobject.c"
    pyFns := ["compute_range_length", "compute_range_length_long", "get_len_of_range"]
    statement := "get_len_of_range returns the mathematical length for all C long arguments; compute_range_length_long answers exactly when the arguments fit a long and the length is at most LONG_MAX; the PyLong slow path and compute_range_length itself return the mathematical length for all Python ints (non-zero step)."
    source := "invariant: every length path computes len(range(start, stop, step))", status := .proven
    prop := ``RangeLengthExact, thm := some ``rangeLengthExact_proven },
  { id := "rangeslice-range-call-objects", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_from_array", "validate_step", "range_new", "range_vectorcall", "make_range_object"]
    statement := "range(*args, **kw) and range.__new__(range, *args, **kw) agree for all objects; any keyword is a TypeError; 0 and >3 arguments are TypeErrors; otherwise start, stop and step go through PyNumber_Index in that order (first failure wins, a raising or non-int __index__ propagates), a zero step is the ValueError only after both conversions, and the result stores the converted values and the mathematical length."
    source := "Doc/library/stdtypes.rst (range: arguments must be integers or objects with __index__; step zero raises ValueError)", status := .proven
    prop := ``RangeCallObj, thm := some ``rangeCallObj_proven
    notes := "numberIndex mirrors PyNumber_Index (Objects/abstract.c:1410-1463) including the DeprecationWarning for an int-subclass __index__ result; the difftest drives it with int subclasses, bool, __index__ objects that raise, return non-ints or int subclasses, and non-index objects." },
  { id := "rangeslice-subscript-objects", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_subscript", "compute_range_item"]
    statement := "r[item]: an object with __index__ is converted by PyNumber_Index (its error propagates) and indexes the sequence (IndexError outside -L..L-1); a slice gives compute_slice's range; anything else is TypeError('range indices must be integers or slices, not <type>')."
    source := "invariant: sequence indexing; Doc/reference/datamodel.rst (__getitem__ takes integers or slices)", status := .proven
    prop := ``SubscriptObj, thm := some ``subscriptObj_proven },
  { id := "rangeslice-richcompare", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_richcompare", "range_equals"]
    statement := "range.__eq__/__ne__ return NotImplemented for a non-range; the four orderings return NotImplemented; a range equals itself; against another range == is True exactly when lengths and elements agree, and != is its negation."
    source := "Doc/library/stdtypes.rst (ranges compare as sequences with == and !=)", status := .proven
    prop := ``RichcompareObj, thm := some ``richcompareObj_proven },
  { id := "rangeslice-hash-key", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_hash"]
    statement := "hash(r) is the hash of (L, None, None), (L, r[0], None) or (L, r[0], step) for L == 0, 1, or more; two ranges hash the same tuple exactly when they compare equal."
    source := "invariant: hash consistent with equality (Doc/reference/datamodel.rst, object.__hash__)", status := .proven
    prop := ``RangeHashObj, thm := some ``rangeHashObj_proven },
  { id := "rangeslice-search-dispatch", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_contains", "range_count", "range_index"]
    statement := "x in r, r.count(x), r.index(x): an exact int or bool takes the arithmetic path and never calls __eq__; every other object (int subclass instances included) runs _PySequence_IterSearch over r[0], ..., r[L-1] in order, threading a stateful, re-entrant, fallible __eq__ through the calls."
    source := "rangeobject.c:507-511, :634-645, :654-660 (PyLong_CheckExact || PyBool_Check)", status := .proven
    prop := ``SearchDispatch, thm := some ``searchDispatch_proven
    notes := "_PySequence_IterSearch is mirrored locally (Search.lean) rather than imported from TypeObj, whose world model does not connect to Range." },
  { id := "rangeslice-search-exact", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_contains", "range_count", "range_index"]
    statement := "For a stateless comparison, the search gives: in/index -> 0 and ValueError when no element compares true, 1 and the first true position k (OverflowError once k passes PY_SSIZE_T_MAX), the first exception propagated; count -> the number of true comparisons, the first exception propagated, OverflowError at the PY_SSIZE_T_MAX + 1-th."
    source := "count/index/__contains__ docstrings; invariant", status := .proven
    prop := ``SearchPureExact, thm := some ``searchPureExact_proven },
  { id := "rangeslice-search-twin", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_contains", "range_count", "range_index"]
    statement := "For a probe that compares equal to the int v (a float, an int subclass keeping int.__eq__), in and count agree with the int path for v, and index agrees on members (up to the PY_SSIZE_T_MAX overflow) and raises ValueError with the generic sequence message instead of 'range.index(x): x not in range' for non-members."
    source := "invariant: the arithmetic fast path agrees with the generic search", status := .proven
    prop := ``SearchTwin, thm := some ``searchTwin_proven
    notes := "The non-member message differs between the two paths (range(5).index(5.0) vs range(5).index(5)); a cosmetic twin difference, not filed." },
  { id := "rangeslice-iter-choice", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_iter", "fast_range_iter"]
    statement := "iter(r) is range_iterator(start, step, L) exactly when start, stop and step fit a C long, L <= LONG_MAX and (for L > 0) stop + step - 1 <= LONG_MAX (step > 0) or stop + step + 1 >= LONG_MIN (step < 0); otherwise longrange_iterator(start, step, L); with range_iterator, start + L*step fits a C long."
    source := "invariant: rangeobject.c:1236-1267 (the overflow check for lstart + ulen * lstep)", status := .proven
    prop := ``IterChoice, thm := some ``iterChoice_proven
    notes := "The choice is observable: range_iterator.__setstate__ accepts True and __index__ objects, longrange_iterator's raises TypeError (rangeslice-setstate-state-types)." },
  { id := "rangeslice-reverse-choice", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_reverse", "fast_range_iter"]
    statement := "reversed(r) is range_iterator(start + (L-1)*step, -step, L) exactly when start, stop and step fit a C long, step != LONG_MIN, start - step fits a C long and L <= LONG_MAX; otherwise longrange_iterator with the same fields."
    source := "invariant: rangeobject.c:1292-1300 (reversed(range(a, b, s)) is range(a + (n-1)*s, a - s, -s))", status := .proven
    prop := ``ReverseChoice, thm := some ``reverseChoice_proven },
  { id := "rangeslice-ellipsis-type", pyFile := "Objects/sliceobject.c"
    pyFns := ["ellipsis_new"]
    statement := "type(...)(*args, **kw) and type(...).__new__(type(...), ...) return the one Ellipsis object exactly when there is no positional argument and the keyword dict is absent or empty, and otherwise raise TypeError('EllipsisType takes no arguments')."
    source := "Doc/c-api/slice.rst:126-138 (the one Ellipsis object, same as types.EllipsisType); Doc/library/pickle.rst (__reduce__ returning a string)", status := .proven
    prop := ``EllipsisTypeSpec, thm := some ``ellipsisTypeSpec_proven
    notes := "SliceObj.lean ellipsisNew mirrors :31-35 (PyTuple_GET_SIZE(args) || (kwargs && PyDict_GET_SIZE(kwargs))); the result type Unit is the singleton. Wrong functions rejected on 3.15.2 (scratch run): accepting positional args, rejecting an empty **{} (kwargs non-NULL), the message 'ellipsis() takes no arguments', a new object per call (E() is ... and E.__new__(E) is ...), repr '...'/'ellipsis'/'Ellipsis()', __reduce__ returning (type, ()) or 'builtins.Ellipsis' (pickle.loads(pickle.dumps(...)) is ...). Difftest fn ellipsis (call and __new__, 0-3 args, kw absent/empty/non-empty)." },
  { id := "rangeslice-slice-build", pyFile := "Objects/sliceobject.c"
    pyFns := ["_PyBuildSlice_Consume2", "PySlice_New"]
    statement := "For every part type and every start, stop, step (each an object or NULL), PySlice_New stores the given objects themselves with each NULL replaced by None and nothing else."
    source := "Doc/c-api/slice.rst:22-26 (PySlice_New: NULL members become None)", status := .proven
    prop := ``SliceBuild, thm := some ``sliceBuild_proven
    notes := "Parts are an abstract type of object references, so = is identity. The freelist reuse in _PyBuildSlice_Consume2 (:124-130) is observable only through id(), and its allocation failure is a MemoryError: both out of scope. Wrong functions rejected on 3.15.2: a NULL step defaulting to 1 (g[o:p].step is None), copying parts (g[o:p].start is o), swapping start/stop; _testlimitedcapi.slice_new(NULL, NULL, NULL) == slice(None, None, None). Difftest fn binslice (get2 via BINARY_SLICE, set2 via STORE_SLICE, get3 via BUILD_SLICE 3, token objects compared by identity)." },
  { id := "rangeslice-store-slice-key", pyFile := "Objects/sliceobject.c"
    pyFns := ["_PyBuildSlice_ConsumeRefs", "_PyBuildSlice_Consume2"]
    statement := "For every part type, every a, b and every fallible, state-threading __setitem__, container[a:b] = v (STORE_SLICE, key _PyBuildSlice_ConsumeRefs(a, b)) calls __setitem__ exactly once with slice(a, b, None) holding a and b themselves and returns its result or exception; that key is the one container[a:b] (BINARY_SLICE, PySlice_New(a, b, NULL)) passes to __getitem__ for a container other than an exact list, tuple or str."
    source := "invariant: the two slice-building paths of x[a:b] and x[a:b] = v agree (Python/bytecodes.c:1094 and :1118-1119)", status := .proven
    prop := ``StoreSliceKey, thm := some ``storeSliceKey_proven
    notes := "_PyBuildSlice_ConsumeRefs (:161-165) is _PyBuildSlice_Consume2(start, stop, Py_None) on non-NULL parts (assert :163); its only caller in 3.15.2 is _STORE_SLICE (bytecodes.c:1117-1130), modelled as storeSlice; _BINARY_SLICE's generic branch (:1093-1102) as binarySliceGeneric. Allocation failure (MemoryError) is out of scope. Wrong functions rejected (theorem, and on 3.15.2 by a scratch run with a logging __setitem__ on token objects): start/stop swapped (key.start is a), step set to a part or to 1 (key.step is None), __setitem__ called twice or not at all (log length 1), its exception swallowed (E raised by __setitem__ propagates), a key differing from BINARY_SLICE's (c[a:b] key == stored key); copying parts is inexpressible (parts are identity-typed). Difftest fn binslice: get2 (BINARY_SLICE) builds its key with pySliceNew and set2 (STORE_SLICE) with buildSliceConsumeRefs (Diff.lean, 35d6715a); the two are equal by this theorem's second conjunct." },
  { id := "rangeslice-slice-new", pyFile := "Objects/sliceobject.c"
    pyFns := ["slice_new", "PySlice_New", "_PyBuildSlice_Consume2"]
    statement := "slice(*args, **kw) and slice.__new__(slice, *args, **kw), for every part type, argument list and keyword dict: a non-empty keyword dict is TypeError('slice() takes no keyword arguments') before any count check; 0 and more than 3 arguments are TypeError('slice expected at least 1 argument, got 0') and TypeError('slice expected at most 3 arguments, got N'); one argument is the stop (start and step None), two are start and stop (step None), three are start, stop and step, stored as the same objects."
    source := "Doc/library/functions.rst (class slice(stop), slice(start, stop, step=None))", status := .proven
    prop := ``SliceNewSpec, thm := some ``sliceNewSpec_proven
    notes := "checkPositional mirrors _PyArg_CheckPositional (Python/getargs.c:2836-2876) with its pluralisation; noKeywordsNamed mirrors _PyArg_NoKeywords (Include/internal/pycore_modsupport.h:24-25, Python/getargs.c:2942-2958). Wrong functions rejected on 3.15.2: one argument taken as start (slice(5).stop == 5), the count checked before keywords (slice(x=1) gives the keyword message), rejecting slice(1, **{}), the getargs '(4 given)' message style. Difftest fn slicenew (call and __new__, 0-5 token args, kw absent/empty/non-empty)." },
  { id := "rangeslice-slice-repr", pyFile := "Objects/sliceobject.c"
    pyFns := ["slice_repr"]
    statement := "For every part type and every fallible repr, repr(slice) calls repr on start, then stop, then step, each once, stops at the first that raises and propagates its exception, and otherwise returns 'slice(' + a + ', ' + b + ', ' + c + ')' with None members shown."
    source := "invariant: PyUnicode_FromFormat('slice(%R, %R, %R)') (Objects/unicodeobject.c:3017-3031) evaluates left to right and stops at the first failing %R", status := .proven
    prop := ``SliceReprLog, thm := some ``sliceReprLog_proven
    notes := "sliceRepr threads any state through the part repr (PyObject_Repr, which may re-enter); the theorem observes it through a logging repr. Wrong functions rejected on 3.15.2: step first, or all three reprs before failing (repr(slice(R0, R1raise, R2raise)) raises R1's error with log [0, 1]), omitting None members (repr(slice(1)) == 'slice(None, 1, None)'), str instead of repr (repr(slice('a')) == \"slice(None, 'a', None)\"). Difftest fn slicerepr (None, ints, strs, and a __repr__ that logs then returns, raises ValueError, or returns an int: 'Rp.__repr__() must return a str, not int')." },
  { id := "rangeslice-slice-reduce", pyFile := "Objects/sliceobject.c"
    pyFns := ["slice_reduce", "slice_new"]
    statement := "For every slice, s.__reduce__() is (slice, args) and slice(*args), with no or an empty keyword dict, rebuilds a slice whose start, stop and step are the same three objects."
    source := "invariant: pickling and copying round-trip (Doc/library/pickle.rst, object.__reduce__)", status := .proven
    prop := ``SliceReduceRoundTrip, thm := some ``sliceReduceRoundTrip_proven
    notes := "Wrong functions rejected on 3.15.2: (slice, (start, stop)) (loses the step), returning indices or copies of the parts (a[0] is o, copy.copy(s).start is o), swapped parts. Difftest fn slicereduce checks the reduce args and the rebuilt slice by identity, and copy.copy(s) against the rebuilt slice." },
  { id := "rangeslice-evaluate-slice-index", pyFile := "Objects/sliceobject.c"
    pyFns := ["evaluate_slice_index"]
    statement := "For every object: with __index__, evaluate_slice_index is PyNumber_Index (unbounded; its exceptions and DeprecationWarning propagate); without, TypeError('slice indices must be integers or None or have an __index__ method'); and PySlice_Unpack's converter (_PyEval_SliceIndexNotNone: compact-int fast path, then PyNumber_AsSsize_t(v, NULL)) gives exactly that value clamped to Py_ssize_t, or the same exception, except the no-__index__ message, which reads 'slice indices must be integers or have an __index__ method'."
    source := "slice.indices docstring (sliceobject.c:555-561); invariant: the Py_ssize_t converter agrees with the PyLong converter up to clamping", status := .proven
    prop := ``EvaluateSliceIndexSpec, thm := some ``evaluateSliceIndexSpec_proven
    notes := "Objects are RangeSlice/Objects.lean's Obj: exact ints of any size, bool, int subclasses, __index__ returning an int, an int subclass (DeprecationWarning raised or ignored) or a non-int, or raising, and objects with no __index__ (float, str, list, slice). Wrong functions rejected on 3.15.2: clamping (slice(None, None, 2**64).indices(1)[2] == 2**64), PyNumber_Index's message for a float, swallowing an __index__ exception. The message difference is rangeslice-getindicesex-same-error. Difftest fns indicesobj and unpack." },
  { id := "rangeslice-getindicesex-vs-indices", pyFile := "Objects/sliceobject.c"
    pyFns := ["PySlice_GetIndicesEx", "PySlice_Unpack", "PySlice_AdjustIndices", "evaluate_slice_index", "_PySlice_GetLongIndices", "slice_indices"]
    statement := "For every slice with arbitrary object parts and every length 0 <= n <= sys.maxsize, PySlice_GetIndicesEx (all sequence slicing) and slice.indices(n) both succeed or both fail; on success start and stop agree, the step is slice.indices' step clamped to [-sys.maxsize, sys.maxsize] and the slice length is len(range(*s.indices(n))); on failure the exception is the same except that a part without __index__ gives the two different TypeError messages."
    source := "Doc/reference/datamodel.rst:1912-1916 (slice.indices: 'handled in a manner consistent with regular slices')", status := .proven
    prop := ``GetIndicesExVsIndices, thm := some ``getIndicesExVsIndices_proven
    notes := "The object-level mirrors (SliceIdx.lean) hand the converted ints to the reviewed int-level getLongIndices, sliceUnpack and adjustIndices (getLongIndicesObj_eq, sliceUnpackObj_eq), keeping the order step, zero check, start, stop. The broad statement with equal exceptions is refuted (rangeslice-getindicesex-same-error). PySlice_GetIndices, the deprecated third variant, differs by design (non-int parts and out-of-range indices give -1 without an exception) and has its own refuted contract (rangeslice-getindices-contract). Wrong functions rejected on 3.15.2 through _testlimitedcapi.slice_getindicesex_func: an unclamped step (slice(None, None, 2**64) with 10 gives (0, 10, sys.maxsize, 1)), an off-by-one length (slice(1, 9, 3) gives length 3), no zero check, start converted before the step (slice(IR(), 1, 0) raises the zero-step ValueError). Difftest fns getex, indicesobj, unpack (3 seeds x 17000)." },
  { id := "rangeslice-getindicesex-same-error", pyFile := "Objects/sliceobject.c"
    pyFns := ["PySlice_GetIndicesEx", "PySlice_Unpack", "slice_indices", "_PySlice_GetLongIndices", "evaluate_slice_index"]
    statement := "PySlice_GetIndicesEx raises exactly the exception slice.indices raises, for every slice and every length 0 <= n <= sys.maxsize."
    source := "invariant: slice.indices and sequence slicing agree (3.14 raised the same TypeError on both)", status := .refuted
    prop := ``GetIndicesExSameError, thm := some ``getIndicesExSameError_refuted
    bug := some "rangeslice-slice-index-typeerror-drops-none"
    notes := "slice('a').indices(3) says 'slice indices must be integers or None or have an __index__ method', [0, 1, 2][slice('a')] says 'slice indices must be integers or have an __index__ method' (3.15.2 and main; 3.14.4 gave the first text on both): gh-144590 made _PyEval_SliceIndex delegate to _PyEval_SliceIndexNotNone." },
  { id := "rangeslice-from-indices", pyFile := "Objects/sliceobject.c"
    pyFns := ["_PySlice_FromIndices", "PySlice_New", "PySlice_GetIndicesEx", "PySlice_Unpack", "PySlice_AdjustIndices"]
    statement := "For all Py_ssize_t i, j, _PySlice_FromIndices(i, j) (the key PySequence_GetSlice/SetSlice/DelSlice pass) is slice(i, j, None) with exact ints, and for every length 0 <= n <= sys.maxsize PySlice_GetIndicesEx of it gives o[i:j]'s positions: start and stop counted from the end when negative and clipped to [0, n], step 1, and max(0, stop - start) items."
    source := "Doc/c-api/sequence.rst:59-62 (PySequence_GetSlice: the equivalent of o[i1:i2])", status := .proven
    prop := ``FromIndicesSpec, thm := some ``fromIndicesSpec_proven
    notes := "seqIdx is stated independently of adjustOne. Wrong functions rejected on 3.15.2 (_testlimitedcapi.sequence_delslice on a class recording its __delitem__ key): step 1 instead of None, start None for 0, swapped indices; (-sys.maxsize-1, sys.maxsize) with n = 7 gives (0, 7, 1, 7). Difftest fn fromindices (keys and their slice_getindicesex_func results)." },
  { id := "rangeslice-range-item", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_item"]
    statement := "For every range and every Py_ssize_t i, range_item(r, i) (the sq_item slot) is element i for 0 <= i < L, element i + L for -L <= i < 0, and IndexError('range object index out of range') otherwise, and PySequence_GetItem passes a non-negative i to it unchanged."
    source := "invariant: sequence indexing (Doc/c-api/typeobj.rst:2896-2905, sq_item)", status := .proven
    prop := ``RangeItemSq, thm := some ``rangeItemSq_proven
    notes := "Wrong functions rejected: no negative adjustment inside range_item (PySequence_GetItem(range(10), -11) passes -1 to it and returns 9 on 3.15.2), always IndexError, start + i ignoring the step, a second IndexError text. Difftest fn seqgetitem (_testlimitedcapi.sequence_getitem) at +-sys.maxsize, -sys.maxsize-1 and on ranges with len > sys.maxsize." },
  { id := "rangeslice-seq-getitem-subscript", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_item"]
    statement := "For every range and every Py_ssize_t i, PySequence_GetItem(r, i) equals r[i]."
    source := "Doc/c-api/sequence.rst:55-56 ('This is the equivalent of the Python expression o[i]')", status := .refuted
    prop := ``SeqGetItemSubscript, thm := some ``seqGetItemSubscript_refuted
    bug := some "rangeslice-range-item-double-negative-adjust"
    notes := "PySequence_GetItem(range(10), -15) is 5 (the length is added in abstract.c:1856 and again in compute_range_item, rangeobject.c:367-378), range(10)[-15] raises IndexError; tuple and list raise IndexError. Same defect class as gh-82021 (bytearray, fixed). Also PySequence_GetItem(range(-2**64, 2**64), -1) raises OverflowError (len overflows), while r[-1] is 2**64 - 1." },
  { id := "rangeslice-range-repr", pyFile := "Objects/rangeobject.c"
    pyFns := ["range_repr"]
    statement := "For every range, repr(r) is 'range(start, stop)' when step == 1 and 'range(start, stop, step)' otherwise (the step tested exactly, not wrapped), raises the int/str-limit ValueError when a shown part has more than 4300 digits, and range(*shown parts) rebuilds r field for field."
    source := "Doc/builtins/functions.rst:1783-1785 (repr yields an object with the same value when passed to eval)", status := .proven
    prop := ``RangeReprCall, thm := some ``rangeReprCall_proven
    notes := "Wrong functions rejected: always the three-part form (range(5) is 'range(0, 5)'), a wrapping step conversion (range(0, 5, 2**64 + 1) shows its step), no digit limit (repr(range(10**4300)) raises ValueError), dropping the step for -1. The default limit 4300 is a stated scope limit. Difftest fn repr over every step form and parts at 10**4300 - 1 / 10**4300." }
] ++ sliceEffEntries

end PyLean.RangeSlice
