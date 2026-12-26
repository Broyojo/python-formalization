import PyLean.Registry
import PyLean.RangeSlice.SliceEffWrong

/-! Registry entries of `SliceEff.lean`: slices whose parts are arbitrary objects. For each statement `SliceEffWrong.lean`
proves that only the mirror satisfies it, and refutes wrong functions. -/

namespace PyLean.RangeSlice

open PyLean.Registry

def sliceEffScope : String :=
  "Parts are arbitrary objects: __index__, the warning, comparisons, __bool__ and __hash__ are any functions of the state, so they raise anything, run any code and may answer differently each time. The parts of a slice never change (read-only members). MemoryError, RecursionError of nested comparisons, and class names over 200 characters are out of scope. Difftest fn sliceeff."

def sliceEffEntries : List Entry := [
  { id := "rangeslice-getlongindices-any", pyFile := "Objects/sliceobject.c", pyFns := ["_PySlice_GetLongIndices"]
    statement := "For every slice and every length n >= 0 of any size, the step is converted first, then the start, then the stop; None runs nothing. A part without __index__ is TypeError 'slice indices must be integers or None or have an __index__ method', an exception of __index__ is the outcome with nothing converted after it, and a step 0 is ValueError 'slice step cannot be zero' before the start is looked at. Otherwise the step is the converted one (1 for None), and with v + n for a negative v, start and stop are cut to 0..n for a positive step (0 and n for None) and to -1..n-1 for a negative one (n-1 and -1 for None)."
    source := "Doc/reference/datamodel.rst, slice.indices; Objects/sliceobject.c:392-523", status := .proven
    prop := ``SliceEff.GetLongBody, thm := some ``SliceEff.getLongBody_proven, notes := sliceEffScope },
  { id := "rangeslice-indices-any", pyFile := "Objects/sliceobject.c", pyFns := ["slice_indices"]
    statement := "s.indices(len) converts len before any part of s: an int, of a subclass too, is itself; an object without __index__ is TypeError \"'T' object cannot be interpreted as an integer\"; else __index__ is called once, its exception is the outcome, a non-int result is a TypeError, and an int of a subclass gives the DeprecationWarning, which may raise. A negative length is ValueError 'length should not be negative', and no part was converted. Otherwise the outcome is that of rangeslice-getlongindices-any for this length."
    source := "docstring of slice.indices; Objects/sliceobject.c:525-553; Objects/abstract.c:1409-1463", status := .proven
    prop := ``SliceEff.IndicesBody, thm := some ``SliceEff.indicesBody_proven, notes := sliceEffScope },
  { id := "rangeslice-getindices-any", pyFile := "Objects/sliceobject.c", pyFns := ["PySlice_GetIndices"]
    statement := "For every slice and every length 0 <= n <= PY_SSIZE_T_MAX, the return value, the pending exception and the outputs. The step, then the start, then the stop: at the first that is neither None nor an int, -1, with only the parts before it written. An int that does not fit in Py_ssize_t counts as -1 and leaves OverflowError set; a negative start or stop has n added, once; None is step 1, start 0 and stop n, or start n-1 and stop -1 for a negative step. With all three written the result is 0 when stop <= n, start < n and step != 0, else -1; an OverflowError that is set does not change it."
    source := "Doc/c-api/slice.rst, PySlice_GetIndices; Objects/sliceobject.c:186-216", status := .proven
    prop := ``SliceEff.GetIndicesBody, thm := some ``SliceEff.getIndicesBody_proven
    notes := "That it returns 0 with an exception set contradicts the documentation: rangeslice-getindices-contract. No code of the user runs. The difftest calls it through a compiled extension." },
  { id := "rangeslice-richcompare-any", pyFile := "Objects/sliceobject.c", pyFns := ["slice_richcompare"]
    statement := "For all six operators and any two objects: NotImplemented unless both are slices. A slice compared with itself is True for ==, <= and >= and False for !=, < and >, and runs nothing. Otherwise start, stop and step are compared in this order: the same object is equal, else x == y is called and its result tested for truth, and the first exception is the outcome. At the first part that is not equal == is False, != is True, and an ordering is the result of x op y itself, any object, or its exception; the parts after it are not looked at. If all are equal, True for ==, <= and >= and False for the others."
    source := "Objects/sliceobject.c:580-625; Objects/tupleobject.c:737-788; Objects/object.c:1121-1148", status := .proven
    prop := ``SliceEff.RichBody, thm := some ``SliceEff.richBody_proven, notes := sliceEffScope },
  { id := "rangeslice-hash-any", pyFile := "Objects/sliceobject.c", pyFns := ["slice_hash"]
    statement := "hash(s) hashes the start, then the stop, then the step; the first exception is the outcome and the parts after it are not hashed. From 2870177450012600261, each part's hash times 14029467366897019727 is added, the sum rotated left by 31 bits and multiplied by 11400714785074694791, all modulo 2**64; the result is read as a signed 64-bit number, and 1546275796 instead of -1."
    source := "Objects/sliceobject.c:637-672", status := .proven
    prop := ``SliceEff.HashBody, thm := some ``SliceEff.hashBody_proven
    notes := sliceEffScope ++ " A 64-bit build." }
]

end PyLean.RangeSlice
