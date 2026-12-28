import PyLean.Registry
import PyLean.TypeObj.Diff
import PyLean.TypeObj.PropsTypeNew
import PyLean.TypeObj.PropsBuffer
import PyLean.TypeObj.PropsType2
import PyLean.TypeObj.ExcProps
import PyLean.TypeObj.PropsList
import PyLean.TypeObj.PropsDict
import PyLean.TypeObj.PropsReduce
import PyLean.TypeObj.PropsTotal
import PyLean.TypeObj.PropsMethods
import PyLean.TypeObj.SeqTuple
import PyLean.TypeObj.StructSeq
import PyLean.TypeObj.StructSeqStatic
import PyLean.TypeObj.MroSpec2
import PyLean.TypeObj.PropsGetstate
import PyLean.TypeObj.PropsExact3
import PyLean.TypeObj.PropsAbstractInst
import PyLean.TypeObj.PropsAbstractBuf
import PyLean.TypeObj.PropsAbstractSeq2
import PyLean.TypeObj.PropsAbstractMisc2
import PyLean.TypeObj.PropsAbstractCApi
import PyLean.TypeObj.PropsAbstractBufC
import PyLean.TypeObj.ObjProtoEntries
import PyLean.TypeObj.DescrObjEntries
import PyLean.TypeObj.MethObjEntries
import PyLean.TypeObj.Mend
import PyLean.TypeObj.CopyData

/-!
The data model: `Objects/typeobject.c`, `Objects/object.c`, `Objects/abstract.c`,
`Objects/descrobject.c`, `Objects/funcobject.c`, `Objects/methodobject.c`,
`Objects/classobject.c`, `Objects/call.c`, `Objects/exceptions.c`, CPython 3.15.2.

`TypeObj/Model.lean` is the object model and its documented API. `Attr`, `Protocol`,
`TypeNew`, `Call`, `Exceptions` mirror the C code; `Interp` ties the recursion;
`Builtins` builds the builtin types from `BuiltinTable` (generated from CPython);
`Harness` runs difftest scenarios.

Properties are stated over all worlds and all `rt : Rt`, that is, for every class structure
and every behaviour of user-defined methods. Hypotheses state which class structure a case
is about (where a name is found, what kind of descriptor it is). Well-formedness hypotheses
(`SubtypeOrder`, `Linearized`) are documented type invariants.
-/

namespace PyLean.TypeObj

open PyLean.Registry

private def p (id file : String) (fns : List String) (statement source : String)
    (prop thm : Lean.Name) (notes : String := "") : Entry :=
  { id := id, pyFile := file, pyFns := fns, statement := statement, source := source,
    status := .proven, prop := prop, thm := some thm, notes := notes }

private def ty := "Objects/typeobject.c"
private def ob := "Objects/object.c"
private def ab := "Objects/abstract.c"
private def ca := "Objects/call.c"
private def co := "Objects/classobject.c"
private def me := "Objects/methodobject.c"
private def de := "Objects/descrobject.c"
private def fu := "Objects/funcobject.c"
private def ss := "Objects/structseq.c"

/-- Every-branch characterisations of `Objects/abstract.c` (`PropsAbstract*.lean`). -/
def abstractEntries : List Entry := [
  p "abstract-getitem-exact" ab ["PyObject_GetItem"]
    "PyObject_GetItem, every branch: mp_subscript; else sq_item with PyNumber_AsSsize_t(key, IndexError) and PySequence_GetItem, or the 'sequence index must be integer' TypeError; else type[...] is a new GenericAlias, a class calls __class_getitem__ (missing or None refuses with tp_name read after the lookup), anything else is not subscriptable."
    "abstract.c:155-206"
    ``GetItemExact ``getItemExact_proven,
  p "abstract-c-contiguous-exact" ab ["_IsCContiguous"]
    "For a well-formed view, _IsCContiguous is true iff len == 0, strides is NULL, or every dimension longer than 1 has stride itemsize * prod(shape[i+1:])."
    "abstract.c:501-525"
    ``CContiguousExact ``cContiguousExact_proven,
  p "abstract-f-contiguous-exact" ab ["_IsFortranContiguous"]
    "For a well-formed view, _IsFortranContiguous is true iff len == 0, or strides is NULL and the view is effectively 1-d, or every dimension longer than 1 has stride itemsize * prod(shape[:i])."
    "abstract.c:461-498"
    ``FortranContiguousExact ``fortranContiguousExact_proven,
  p "abstract-is-contiguous-exact" ab ["PyBuffer_IsContiguous"]
    "PyBuffer_IsContiguous is true iff the view has no suboffsets and the order is 'C' and C-contiguous, 'F' and Fortran-contiguous, or 'A' and either."
    "abstract.c:528-540"
    ``IsContiguousExact ``isContiguousExact_proven,
  p "abstract-contiguous-examples" ab ["PyBuffer_IsContiguous", "_IsCContiguous", "_IsFortranContiguous"]
    "A 2x3 byte view with strides (3,1) is C- and not F-contiguous, (1,2) the reverse, (6,1) neither, and suboffsets make any view non-contiguous."
    "abstract.c:461-540"
    ``ContiguousExamples ``contiguousExamples_proven,
  p "abstract-add-one-f-exact" ab ["_Py_add_one_to_index_F"]
    "On an index within the shape, _Py_add_one_to_index_F stays within the shape and adds one to the Fortran-order mixed-radix value, modulo the element count."
    "abstract.c:560-573"
    ``AddOneFExact ``addOneFExact_proven,
  p "abstract-add-one-c-exact" ab ["_Py_add_one_to_index_C"]
    "On an index within the shape, _Py_add_one_to_index_C stays within the shape and adds one to the C-order mixed-radix value, modulo the element count."
    "abstract.c:576-589"
    ``AddOneCExact ``addOneCExact_proven,
  p "abstract-add-one-examples" ab ["_Py_add_one_to_index_F", "_Py_add_one_to_index_C"]
    "In shape (2, 3): F (1,0)->(0,1), (0,1)->(1,1), (1,2)->(0,0); C (0,2)->(1,0), (0,0)->(0,1), (1,2)->(0,0)."
    "abstract.c:560-589"
    ``AddOneExamples ``addOneExamples_proven,
  p "abstract-binop-candidates" ab ["binary_op"]
    "binary_op1 calls exactly the candidate slots in order: a proper subclass's different slot first, else left then right, one call for a shared slot, stopping at the first non-NotImplemented result or exception."
    "abstract.c:940-990; docs: reference/datamodel, the note on reflected operands"
    ``BinaryOp1Candidates ``binaryOp1Candidates_proven,
  p "abstract-binary-op-exact" ab ["binary_op", "binop_type_error"]
    "binary_op returns the candidates' answer or exception, and when all decline raises TypeError 'unsupported operand type(s) for OP: 'A' and 'B'' with names read after the calls."
    "abstract.c:999-1019"
    ``BinaryOpExact ``binaryOpExact_proven,
  p "abstract-add-exact" ab ["PyNumber_Add", "binop_type_error"]
    "PyNumber_Add: number slots in binary_op1 order; if all decline, the left operand's sq_concat; else the '+' TypeError."
    "abstract.c:1138-1154"
    ``NumberAddExact ``numberAddExact_proven,
  p "abstract-multiply-exact" ab ["PyNumber_Multiply", "sequence_repeat", "binop_type_error"]
    "PyNumber_Multiply: number slots; if all decline, the left operand's sq_repeat by the right, else the right's by the left, through sequence_repeat (index count, OverflowError conversion, or the non-int TypeError); else the '*' TypeError."
    "abstract.c:1157-1192"
    ``NumberMultiplyExact ``numberMultiplyExact_proven,
  p "abstract-binary-iop-exact" ab ["binary_iop", "binop_type_error"]
    "binary_iop: the left operand's in-place slot; if missing or NotImplemented, the binary slots in binary_op1 order; if all decline, the TypeError with the in-place operator name."
    "abstract.c:1228-1269"
    ``BinaryIopExact ``binaryIopExact_proven,
  p "abstract-inplace-add-exact" ab ["PyNumber_InPlaceAdd", "binop_type_error"]
    "PyNumber_InPlaceAdd: nb_inplace_add, then the '+' slots, then (with tp_as_sequence) sq_inplace_concat or else sq_concat, else the '+=' TypeError."
    "abstract.c:1307-1327"
    ``NumberInPlaceAddExact ``numberInPlaceAddExact_proven,
  p "abstract-ternary-iop-exact" ab ["ternary_iop"]
    "ternary_iop: with no nb_inplace_power, ternary_op with '**='; with slot_nb_inplace_power, __ipow__(v, w), its result final unless NotImplemented, which falls back to ternary_op."
    "abstract.c:1272-1287; typeobject.c:10971-10975"
    ``TernaryIopExact ``ternaryIopExact_proven,
  p "abstract-inplace-power-exact" ab ["PyNumber_InPlacePower", "_PyNumber_InPlacePowerNoMod"]
    "x **= y is ternary_iop(x, y, None); with no power slots anywhere the TypeError names two types for z None and three otherwise."
    "abstract.c:1359-1369, :1101-1119"
    ``InPlacePowerExact ``inPlacePowerExact_proven,
  p "abstract-as-ssize-exact" ab ["PyNumber_AsSsize_t"]
    "PyNumber_AsSsize_t: _PyNumber_Index errors propagate; in range is returned; out of range clips with err NULL and otherwise raises err with 'cannot fit 'T' into an index-sized integer'."
    "abstract.c:1468-1515"
    ``AsSsizeExact ``asSsizeExact_proven,
  p "abstract-seq-getitem-exact" ab ["PySequence_GetItem"]
    "PySequence_GetItem: non-negative indices pass as they are, negative ones get sq_length added when present (its error propagates), and the two TypeErrors without sq_item."
    "abstract.c:1841-1868"
    ``SequenceGetItemExact ``sequenceGetItemExact_proven,
  p "abstract-seq-setitem-exact" ab ["PySequence_SetItem", "PySequence_DelItem"]
    "PySequence_SetItem/DelItem: the same index rule before sq_ass_item, 'is not a sequence' for a mapping, and 'does not support item assignment' / 'doesn't support item deletion'."
    "abstract.c:1893-1956"
    ``SequenceSetItemExact ``sequenceSetItemExact_proven,
  p "abstract-itersearch-start" ab ["_PySequence_IterSearch"]
    "_PySequence_IterSearch replaces a TypeError from PyObject_GetIter with the operation's message, passes other errors, and starts the loop at 0, not wrapped."
    "abstract.c:2149-2165"
    ``IterSearchStart ``iterSearchStart_proven,
  p "abstract-itersearch-loop" ab ["_PySequence_IterSearch"]
    "Every branch of the _PySequence_IterSearch loop: next and compare errors, exhaustion per operation, the COUNT overflow at PY_SSIZE_T_MAX, the INDEX wrap and its OverflowError, CONTAINS answering 1."
    "abstract.c:2166-2219"
    ``IterSearchLoopExact ``iterSearchLoopExact_proven,
  p "abstract-contains-exact" ab ["PySequence_Contains"]
    "PySequence_Contains uses sq_contains when present, else _PySequence_IterSearch(CONTAINS) != 0."
    "abstract.c:2240-2250"
    ``SequenceContainsExact ``sequenceContainsExact_proven,
  p "abstract-mapping-size-exact" ab ["PyMapping_Size"]
    "PyMapping_Size: mp_length; else 'T is not a mapping' with sq_length; else 'object of type 'T' has no len()'."
    "abstract.c:2276-2297"
    ``MappingSizeExact ``mappingSizeExact_proven,
  p "abstract-getiter-exact" ab ["PyObject_GetIter"]
    "PyObject_GetIter: no tp_iter gives a new seqiter for a sequence or 'not iterable'; tp_iter's error propagates, an iterator is returned, anything else is the '__iter__() must return an iterator' TypeError."
    "abstract.c:2813-2834"
    ``GetIterExact ``getIterExact_proven,
  p "abstract-iter-next-exact" ab ["PyIter_Next", "iternext"]
    "PyIter_Next returns the item, NULL with no exception at exhaustion, clears a StopIteration (or subclass), and propagates anything else; a class's item is its __next__ result."
    "abstract.c:2873-2928"
    ``IterNextExact ``iterNextExact_proven,
  p "abstract-get-bases-exact" ab ["abstract_get_bases"]
    "abstract_get_bases: a lookup error propagates, a missing __bases__ is NULL, a tuple is returned, any other object is NULL with no error."
    "abstract.c:2522-2532"
    ``AbstractGetBasesExact ``abstractGetBasesExact_proven,
  p "abstract-issubclass-exact" ab ["abstract_issubclass"]
    "abstract_issubclass: identity answers true without a lookup; then no bases or () is false, one base continues the walk, several are tried in order until a true answer or an exception."
    "abstract.c:2536-2584"
    ``AbstractIssubclassExact ``abstractIssubclassExact_proven,
  p "abstract-object-isinstance-exact" ab ["object_isinstance", "check_class"]
    "object_isinstance: a real subtype is true; else __class__ counts if it is another class and a subtype; for a non-class, check_class with the isinstance message, then __class__ and abstract_issubclass; lookup errors propagate."
    "abstract.c:2587-2636"
    ``ObjectIsinstanceExact ``objectIsinstanceExact_proven,
  p "abstract-isinstance-exact" ab ["object_recursive_isinstance"]
    "object_recursive_isinstance: type(inst) is cls is true; exact type goes to object_isinstance; a union becomes its args tuple; a tuple is 'any' stopping at the first true or error; else __instancecheck__ (truth of its result), else object_isinstance."
    "abstract.c:2639-2700"
    ``IsinstanceExact ``isinstanceExact_proven,
  p "abstract-recursive-issubclass-exact" ab ["recursive_issubclass", "check_class"]
    "recursive_issubclass: two classes use PyType_IsSubtype; else check_class(derived) with the arg 1 message, check_class(cls) with the arg 2 message unless cls is a union, then abstract_issubclass."
    "abstract.c:2587-2600, :2712-2729"
    ``RecursiveIssubclassExact ``recursiveIssubclassExact_proven,
  p "abstract-index-exact" ab ["_PyNumber_Index", "PyNumber_Index", "PyIndex_Check"]
    "PyIndex_Check is tp_as_number with nb_index. _PyNumber_Index, every branch: an int (or subclass, or bool) as it is with no call; no nb_index is the 'cannot be interpreted as an integer' TypeError; nb_index's exception propagates; a non-int result is the '%T.__index__() must return an int, not %T' TypeError; an exact int is returned; a strict subclass raises the DeprecationWarning (an exception under an 'error' filter) and is otherwise returned. PyNumber_Index copies a non-exact result to an exact int."
    "abstract.c:1397-1401, :1409-1449, :1455-1463"
    ``IndexExact ``indexExact_proven
    "Wrong functions rejected on 3.15.2 (zz checks with A.__index__ returning IS(5), IS(int)): no warning (simplefilter('error'): operator.index(A()) raises DeprecationWarning); TypeError for a subclass result (ignore: operator.index(A()) == 5); PyNumber_Index without the copy (type(operator.index(A())) is int, while _PyNumber_Index via ctypes returns IS); calling __index__ on an int subclass (J(int) with __index__ -> 99: operator.index(J(7)) == 7). Scope: the warnings machinery is the filter action only (World.warnError); a replaced warnings.showwarning is not modelled.",
  p "abstract-get-buffer-exact" ab []
    "PyObject_GetBuffer(o, PyBUF_SIMPLE) as PyNumber_Long and PyFloat_FromString call it: no bf_getbuffer is the 'a bytes-like object is required' TypeError; a class's __buffer__ runs as __buffer__(o, 0), its error propagating, a result that is not exactly a memoryview the '%T.__buffer__() must return a memoryview, not %T' TypeError, a memoryview giving its bytes; bytes, bytearray and memoryview give theirs with no call."
    "abstract.c:438-458; typeobject.c:11418-11461"
    ``GetBufferExact ``getBufferExact_proven
    "Helper of abstract-number-long-exact and abstract-float-from-string-exact; claims no row (only the PyBUF_SIMPLE path of PyObject_GetBuffer is modelled). Scope: the model's memoryviews are live 1-D C-contiguous byte views made by the harness from bytes or bytearray.",
  p "abstract-buffer-release-exact" ab []
    "PyBuffer_Release of such a buffer: nothing visible for bytes, bytearray or memoryview; for a class's __buffer__, __release_buffer__(o, mv) runs with the memoryview __buffer__ returned exactly when o's type has slot_bf_releasebuffer at release time, and its exception is dropped (unraisable)."
    "abstract.c:816-829; typeobject.c:11374-11399, :11515-11572"
    ``BufferReleaseExact ``bufferReleaseExact_proven
    "Helper of abstract-number-long-exact and abstract-float-from-string-exact; claims no row (the view.obj == NULL early return is not modelled).",
  p "abstract-number-long-exact" ab ["PyNumber_Long"]
    "PyNumber_Long, every branch in order: an exact int as it is; nb_int (its exception propagates, a non-int result is the '%T.__int__() must return an int, not %T' TypeError, an exact int returned, a strict subclass raising the DeprecationWarning under 'error' and otherwise copied); nb_index through PyNumber_Index; a str through PyLong_FromUnicodeObject(o, 10); bytes, then bytearray, through _PyLong_FromBytes; then PyObject_GetBuffer: its bytes through _PyLong_FromBytes and the buffer released after the parse whatever it did, or, on any exception from the attempt, that exception dropped and the 'int() argument must be a string, a bytes-like object or a real number' TypeError with the type name read after __buffer__ ran."
    "abstract.c:1518-1599"
    ``LongExact ``longExact_proven
    "Wrong functions rejected on 3.15.2: __index__ before __int__ (int(B2()) == 1 with __int__ -> 1, __index__ -> 2); no copy of a subclass result (type(int(C())) is int for __int__ -> True, and DeprecationWarning under 'error'); exact-int test replaced by PyLong_Check (J(int) with __int__ -> 42: int(J(7)) == 42); %R untruncated (int(SS('zz')) with a 230-char __repr__ gives a 200-char repr); no buffer branch, TypeError for every non-bytes object (PyNumber_Long(C(b'12')) == 12 with __buffer__ returning memoryview(b'12')); __buffer__'s exception propagated (a __buffer__ raising KeyError gives the int() TypeError); type name read before __buffer__ (a __buffer__ that renames the class to C2 and raises: the message names 'C2'); buffer parsed as text (PyNumber_Long(C(b'x')) says b'x'); no release after a failed parse (D(b'x') with __release_buffer__: ValueError and __release_buffer__ ran); __release_buffer__'s exception propagated (D(b'1') raising IndexError there gives 1, reported unraisable). _PyLong_FromBytes is LongObj.pyLongFromBytes (longobj-int-bytes-grammar) with the 4300-digit limit; its '~' messages (non-UTF-8 text compared up to the object) are gaps.",
  p "abstract-int-buffer-twin" ab ["PyNumber_Long"]
    "For an object with a class __buffer__ (no nb_int/nb_index, not str/bytes/bytearray) and any user code: __buffer__ raising or returning a non-memoryview gives exactly the int() TypeError naming the type as it is after the call; a memoryview over bs gives the outcome of _PyLong_FromBytes(bs), the parser of the bytes branch, whatever __release_buffer__ does, unless the release stops the model."
    "abstract.c:1569-1598"
    ``IntBufferTwin ``intBufferTwin_proven
    "Wrong functions rejected on 3.15.2: KeyError from __buffer__ escaping (the int() TypeError instead); parsing the buffer as str (b'x' in the message); __release_buffer__'s IndexError replacing the result (int(D(b'1')) == 1); a buffer branch that is a TypeError (int(C(b'12')) == 12).",
  p "abstract-number-float-exact" ab ["PyNumber_Float"]
    "PyNumber_Float, every branch in order: an exact float as it is; nb_float (exception propagates, exact float returned, other non-float the '%T.__float__() must return a float, not %T' TypeError, a strict subclass raising the DeprecationWarning under 'error' and otherwise copied); nb_index through _PyNumber_Index and PyLong_AsDouble (OverflowError past the double range); a float subclass with no nb_float copied; else PyFloat_FromString (abstract-float-from-string-exact)."
    "abstract.c:1601-1658"
    ``FloatExact ``floatExact_proven
    "Wrong functions rejected on 3.15.2: subclass result returned as is (type(float(Bf())) is float for __float__ -> FS(1.5); DeprecationWarning under 'error'); __index__ before __float__ (float(Bi()) == 1.25 with __float__ -> 1.25, __index__ -> 7); no overflow check on the __index__ value (float(E()) with __index__ -> 2**1024 raises OverflowError 'int too large to convert to float'); a float subclass skipping its __float__ (float(G(0.5)) == 9.5); bytes refused at the last step (PyNumber_Float(b'1.5') == 1.5, PyNumber_Float(bytearray(b' 2 ')) == 2.0); a buffer refused (PyNumber_Float(C(b'1_0.2_5')) == 10.25 with __buffer__ returning memoryview).",
  p "abstract-float-from-string-exact" ab ["PyNumber_Float"]
    "The PyFloat_FromString step of PyNumber_Float, every branch in order: a str after the decimal/space transformation; bytes, then bytearray, by their bytes; then PyObject_GetBuffer, its bytes converted before the release, or on any exception from the attempt the 'float() argument must be a string or a real number' TypeError naming the type after __buffer__ ran. The conversion is Binary64.PyFloat_FromString; its ValueError says 'could not convert string to float: ' and repr(v) of the object itself, computed then."
    "floatobject.c:139-177, :179-227; abstract.c:1657"
    ``FromStringExact ``fromStringExact_proven
    "Wrong functions rejected on 3.15.2: the old str-only stand-in (float(b'1.5') == 1.5); repr of the bytes copy instead of the object (float(D(b'x')) says 'CR', D's __repr__); repr after the release (log: __buffer__, __repr__, __release_buffer__); __buffer__'s KeyError escaping (the float() TypeError instead); bytearray's repr as bytes (float(bytearray(b'z')) says bytearray(b'z')). PyFloat_FromString is a floatobject.c row and is not claimed here; the decimal value of the conversion rests on Binary64's strtod mirror.",
  p "abstract-float-parse-exact" ab ["PyNumber_Float"]
    "The conversion PyFloat_FromString applies: an accepted text gives a new float of Binary64.PyFloat_FromString's value; a refused one the ValueError 'could not convert string to float: ' with repr(v) of the object, whose own exception propagates instead."
    "floatobject.c:139-177, :222-223; pystrtod.c:344-402"
    ``FloatParseExact ``floatParseExact_proven
    "Wrong functions rejected on 3.15.2: %R of the text instead of v (float(D(b'x')) says 'CR'); a ValueError message without repr (float(b'x') says b'x'); underscores refused (float(b'1_0.2_5') == 10.25).",
  p "abstract-float-buffer-twin" ab ["PyNumber_Float"]
    "For an object with a class __buffer__ (no nb_float/nb_index, not float/str/bytes/bytearray) and any user code: __buffer__ raising or returning a non-memoryview gives exactly the float() TypeError naming the type after the call; a memoryview over bs gives the outcome of the conversion of bs (the one bytes get), in the world __buffer__ left, whatever __release_buffer__ does, unless the release stops the model."
    "abstract.c:1657; floatobject.c:205-227"
    ``FloatBufferTwin ``floatBufferTwin_proven
    "Wrong functions rejected on 3.15.2: a buffer refused (float(C(b'1_0.2_5')) == 10.25); __buffer__'s KeyError escaping; __release_buffer__'s IndexError replacing the result; repr taken after the release.",
  p "abstract-to-base-exact" ab ["PyNumber_ToBase"]
    "PyNumber_ToBase: a base other than 2, 8, 10, 16 is the SystemError before n is looked at; otherwise _PyNumber_Index(n) (its error propagating) and _PyLong_Format: decimal text with the 4300-digit ValueError for base 10, else sign, 0b/0o/0x, lower-case digits."
    "abstract.c:1661-1675"
    ``ToBaseExact ``toBaseExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes PyNumber_ToBase): base checked after the index (ToBase(object(), 3) is the SystemError, not a TypeError); sign after the prefix (hex(-31) == '-0x1f'); upper-case digits (hex(255) == '0xff'); no digit limit in base 10 (ToBase(10**5000, 10) is the ValueError).",
  p "abstract-number-check-exact" ab ["PyNumber_Check"]
    "PyNumber_Check is true exactly when the type has tp_as_number and either nb_index, nb_int or nb_float, or the object passes PyComplex_Check (complex or a subclass); every complex or complex-subclass instance passes, the complex type object does not."
    "abstract.c:912-919; complexobject.h:13"
    ``NumberCheckExact ``numberCheckExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes PyNumber_Check): any tp_as_number (PyNumber_Check('') == 0, str has nb_remainder); nb_index only (PyNumber_Check(1.5) == 1); nb_int omitted (a class with only __int__ gives 1); no complex disjunct (PyNumber_Check(1j) == 1, complex has no nb_index/nb_int/nb_float); PyComplex_CheckExact instead of PyComplex_Check (PyNumber_Check(CS()) == 1 for class CS(complex)); the complex test applied to the type object (PyNumber_Check(complex) == 0). Scope: complex instances exist in the model (builtin row 110) but their own slots are unmodelled.",
  p "abstract-ternary-op-exact" ab ["ternary_op", "PyNumber_Power", "_PyNumber_PowerNoMod"]
    "ternary_op, every branch: v's and w's nb_power (w's dropped for the same type or slot; a subtype's first, then cleared) called as slot(v, w, z) until one answers other than NotImplemented or raises; then z's nb_power read after the calls, skipped when it equals slotv or the remaining slotw; then the TypeError with two names for z None, three otherwise, read last. PyNumber_Power uses '** or pow()', _PyNumber_PowerNoMod passes None."
    "abstract.c:1029-1121, :1199-1209"
    ``TernaryOpExact ``ternaryOpExact_proven
    "Wrong functions rejected on 3.15.2: left operand always first (pow(PA(), PB()) with PB(PA) runs PB.__rpow__ and answers 'rb'); type names read before the calls (PC.__rpow__ renames PA to PA2 before declining: the message names 'PA2'); two names for any z (pow(2, 3, Z()) names 'int', 'int', 'Z'); z's slot never tried or tried for None (pow(PA(), 2, None) names two types).",
  p "abstract-object-issubclass-exact" ab ["object_issubclass"]
    "object_issubclass, every branch in order: exact type cls answers true for derived is cls, else recursive_issubclass; a union becomes its args tuple; a tuple is any, stopping at the first true or exception; otherwise __subclasscheck__ on type(cls) decides through the truth of its result (lookup and call errors propagate), and with no checker recursive_issubclass."
    "abstract.c:2731-2788"
    ``IssubclassExact ``issubclassExact_proven
    "Wrong functions rejected on 3.15.2: tuple searched out of order or with errors swallowed (issubclass(int, (RR, int)) raises the checker's ValueError, issubclass(int, (int, RR)) is True); checker result taken only as a bool (M.__subclasscheck__ returning 1: issubclass(int, P) is True); unions not expanded (issubclass(bool, int | str) is True); nested tuples flattened only one level (issubclass(bool, ((str, (int,)),)) is True); a non-class arg 1 accepted (issubclass(1, R) raises 'issubclass() arg 1 must be a class').",
  p "abstract-seq-size-exact" ab ["PySequence_Size", "PySequence_Check"]
    "PySequence_Check is false for a dict (or subclass) and otherwise tp_as_sequence with sq_item. PySequence_Size calls sq_length when present; otherwise '%.200s is not a sequence' with mp_length, else 'object of type '%.200s' has no len()'."
    "abstract.c:1680-1710"
    ``SequenceSizeExact ``sequenceSizeExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): PyObject_Size semantics (PySequence_Size({}) is 'dict is not a sequence'); no dict test (PySequence_Check(D()) == 0 for a dict subclass with __getitem__); __len__'s result unchecked (a __len__ of -1 gives ValueError '__len__() should return >= 0'); one message for both refusals (PySequence_Size(3) is 'has no len()').",
  p "abstract-seq-concat-exact" ab ["PySequence_Concat"]
    "PySequence_Concat: the left operand's sq_concat, final; else, only for two sequences, the + number slots in binary_op1 order; a declined or impossible + is ''%.200s' object can't be concatenated' with the name read after the calls."
    "abstract.c:1720-1744"
    ``SequenceConcatExact ``sequenceConcatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): fallback without the two-sequence test (Concat(Sq(), 3) is the TypeError though Sq.__add__ answers); the name read before the calls (Ren.__add__ renames the class: the message says 'Ren2'); the right operand's sq_concat used (Concat(3, [1]) is ''int' object can't be concatenated').",
  p "abstract-seq-repeat-exact" ab ["PySequence_Repeat"]
    "PySequence_Repeat: sq_repeat with the Py_ssize_t count, final; else for a sequence the * number slots in binary_op1 order on (o, int(count)); a declined or impossible * is ''%.200s' object can't be repeated'."
    "abstract.c:1746-1775"
    ``SequenceRepeatExact ``sequenceRepeatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): fallback for a non-sequence (Repeat(OnlyMul(), 2) is the TypeError); the count not passed as an int (Repeat(Sq(), 3) gives ('mul', 'int', 3)); the count clamped or rejected when negative (Repeat([1], -1) == []); str overflow (Repeat('ab', 2**62) is OverflowError 'repeated string is too long').",
  p "abstract-seq-inplace-concat-exact" ab ["PySequence_InPlaceConcat"]
    "PySequence_InPlaceConcat: sq_inplace_concat, else sq_concat, final; else for two sequences nb_inplace_add then the + slots in binary_op1 order; a declined or impossible += is ''%.200s' object can't be concatenated'."
    "abstract.c:1777-1804"
    ``SequenceInPlaceConcatExact ``sequenceInPlaceConcatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): sq_concat before sq_inplace_concat (t = [1]; InPlaceConcat(t, [2]) is t and t == [1, 2]); __iadd__ skipped in the fallback (InPlaceConcat(Sq(), [1]) == 'iadded'); no sq_concat step (InPlaceConcat((1,), (2,)) == (1, 2)).",
  p "abstract-seq-inplace-repeat-exact" ab ["PySequence_InPlaceRepeat"]
    "PySequence_InPlaceRepeat: sq_inplace_repeat, else sq_repeat, final; else for a sequence nb_inplace_multiply then the * slots in binary_op1 order on (o, int(count)); a declined or impossible *= is ''%.200s' object can't be repeated'."
    "abstract.c:1806-1838"
    ``SequenceInPlaceRepeatExact ``sequenceInPlaceRepeatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): a new list instead of in place (t = [1]; InPlaceRepeat(t, 2) is t and t == [1, 1]); __imul__ skipped (InPlaceRepeat(Sq(), 2) == 'imul'); fallback for a non-sequence (InPlaceRepeat(OnlyMul(), 2) is the TypeError).",
  p "abstract-format-exact" ab ["PyObject_Format"]
    "PyObject_Format, every branch: a non-str spec is the SystemError; with no spec or an empty one an exact str is returned and an exact int is PyObject_Str of it; everything else calls __format__ looked up on the type with the spec ('' for NULL): no __format__ is the 'Type %.100s doesn't define __format__' TypeError, its exception propagates, and a non-str result is the '%T.__format__() must return a str, not %T' TypeError."
    "abstract.c:852-909"
    ``FormatExact ``formatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes PyObject_Format and format()): fast path for int subclasses (format(SI(3)) == 'sub' from SI.__format__); spec type unchecked (PyObject_Format(1, 5) is the SystemError 'Format specifier must be a string, not int'); result unchecked (format(B()) with __format__ -> 1 is the TypeError 'B.__format__() must return a str, not int'); exact-str result required (format(N()) with __format__ -> SS('z') returns the SS); fast path for any spec (format(3, 's') is ValueError from int.__format__). Scope: specs other than '' and 's' reach the format mini-language of int, str and float, which this model leaves as a gap.",
  p "abstract-length-hint-exact" ab ["PyObject_LengthHint", "_PyObject_HasLen"]
    "_PyObject_HasLen is sq_length or mp_length. PyObject_LengthHint, every branch: with a length, PyObject_Length's value, a TypeError (or subclass) falling through and any other error propagating; then __length_hint__ on the type: a lookup error propagates, none is the default, a TypeError from the call is the default and another exception propagates, NotImplemented is the default, a non-int is the '%T.__length_hint__() must return an int, not %T' TypeError, past Py_ssize_t the OverflowError, negative the '%T.__length_hint__() must return a non-negative int' ValueError."
    "abstract.c:82-86, :94-152"
    ``LengthHintExact ``lengthHintExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes PyObject_LengthHint(o, 7)): every __len__ error swallowed (a __len__ raising ValueError propagates; one raising TypeError falls through to __length_hint__ -> 4); __length_hint__ errors all propagated (raising TypeError gives 7); NotImplemented as an error (gives 7); negative hint clamped (-1 is the ValueError); hint preferred over __len__ (__len__ -> 0 with __length_hint__ -> 9 gives 0); non-int accepted (2.0 is the TypeError).",
  p "abstract-setitem-exact" ab ["PyObject_SetItem", "PyObject_DelItem"]
    "PyObject_SetItem and PyObject_DelItem, every branch: mp_ass_subscript when present, final; else for a type with tp_as_sequence an index key goes through PyNumber_AsSsize_t(key, IndexError) (error propagating) to PySequence_SetItem / PySequence_DelItem, and a non-index key with sq_ass_item is the 'sequence index must be integer, not '%.200s'' TypeError; else ''%.200s' object does not support item assignment' (or deletion)."
    "abstract.c:235-301"
    ``SetItemExact ``setItemExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): __index__ overflow clamped (key X with __index__ -> 2**63 into [1] is IndexError 'cannot fit 'X' into an index-sized integer'); one refusal for all (SetItem((1,), 0, 0) is PySequence_SetItem's message, DelItem(3, 0) is 'does not support item deletion'); sequence path for a class with only __getitem__ (SetItem(Sq(), 0, 1) is the refusal); mapping slot second (dict subclass stores the key).",
  p "abstract-iter-nextitem-exact" ab ["PyIter_Check", "PyIter_NextItem"]
    "PyIter_Check is a tp_iternext other than NULL and _PyObject_NextNotImplemented. PyIter_NextItem: no tp_iternext is the 'expected an iterator, got '%T'' TypeError; otherwise iternext: the item, exhaustion (no error or a StopIteration, subclasses too, cleared) as no item, another exception propagated."
    "abstract.c:2855-2861, :2873-2893, :2899-2912"
    ``IterNextItemExact ``iterNextItemExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, PyIter_NextItem as (rc, item)): any iterable accepted (PyIter_Check([1]) == 0; NextItem([1]) is the TypeError); errors as exhaustion (a __next__ raising ValueError propagates); exact StopIteration only (a StopIteration subclass gives (0, None)); exhaustion as an error (StopIteration gives (0, None)).",
  p "abstract-get-aiter-exact" ab ["PyAIter_Check", "PyObject_GetAIter"]
    "PyAIter_Check is tp_as_async with an am_anext other than _PyObject_NextNotImplemented. PyObject_GetAIter: no am_aiter is the ''%.200s' object is not an async iterable' TypeError; otherwise am_aiter (slot_am_aiter: __aiter__), its error propagating, and a result failing PyAIter_Check (read after the call) the '%T.__aiter__() must return an async iterator, not %T' TypeError."
    "abstract.c:2836-2853, :2863-2870"
    ``GetAIterExact ``getAIterExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): result unchecked (GetAIter(A1()) with __aiter__ -> 1 is the TypeError); PyIter_Check used for the result (A2 with __aiter__ -> self and only __anext__ is accepted); __aiter__ required for the check (PyAIter_Check(A3()) == 1 with only __anext__); sync iterators accepted (PyAIter_Check(iter([])) == 0). Scope: the model's only am_aiter is slot_am_aiter, so builtin async iterables are not modelled.",
  p "abstract-type-error-exact" ab ["type_error"]
    "type_error raises TypeError with the format's %.200s replaced by tp_name cut to 200 bytes, read in the current world, which is unchanged; PyMapping_Size, PyObject_GetIter and PySequence_GetItem raise exactly it on their refusal paths."
    "abstract.c:24-28"
    ``TypeErrorExact ``typeErrorExact_proven
    "Wrong functions rejected on 3.15.2: the name uncut (len() of an instance of a class named 'x'*300 says 200 x's); __qualname__ for tp_name (a class Cq made in a function is 'Cq', not 'mk.<locals>.Cq'); repr of the type ('<class ...>' never appears). Every model call site is a %.200s format (grep type_error( in abstract.c).",
  p "abstract-null-error-exact" ab ["null_error"]
    "null_error: with no exception pending, SystemError 'null argument to internal routine'; with one pending, that exception unchanged; the world is not touched."
    "abstract.c:31-39"
    ``NullErrorExact ``nullErrorExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, a NULL py_object): TypeError instead of SystemError, another text, or a value (PyObject_Type(NULL) is SystemError 'null argument to internal routine'). The pending branch cannot be reached through ctypes (PyDLL raises a pending error at once); it is mirrored from :34-37.",
  p "abstract-object-type-exact" ab ["PyObject_Type"]
    "PyObject_Type: NULL is null_error; any object gives Py_TYPE(o), with no __class__ lookup and the world unchanged."
    "abstract.c:44-54"
    ``ObjectTypeExact ``objectTypeExact_proven
    "Wrong functions rejected on 3.15.2: o.__class__ (a class whose __class__ property says int gives the class itself); o itself (PyObject_Type(3) is int); type(type(o)) (gives int, not type); a NULL accepted (SystemError).",
  p "abstract-unicode-fromstring-exact" "Objects/unicodeobject.c" []
    "PyUnicode_FromString as abstract.c's *String functions use it: ASCII bytes become the same characters; the utf8_decode loop's decoded text otherwise; its first malformed sequence is UnicodeDecodeError('utf-8', all the bytes, start, end, reason) raised as built."
    "unicodeobject.c:2043-2051, :5310-5399, :5187-5306"
    ``UnicodeFromStringExact ``unicodeFromStringExact_proven
    "Support for abstract-mapping-string-exact; credits no unicodeobject.c row.",
  p "abstract-mapping-check-exact" ab ["PyMapping_Check"]
    "PyMapping_Check: NULL is 0; otherwise 1 iff the type has tp_as_mapping with mp_subscript."
    "abstract.c:2269-2273"
    ``MappingCheckExact ``mappingCheckExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): PyDict_Check (PyMapping_Check([]) == 1); always 1 (PyMapping_Check(3) == 0); __len__ for mp_subscript (a class with only __len__ is 0, one with only __getitem__ is 1); NULL accepted (0).",
  p "abstract-mapping-getoptionalitem-exact" ab ["PyMapping_GetOptionalItem"]
    "PyMapping_GetOptionalItem: an exact dict or frozendict goes to PyDict_GetItemRef, where the hash's exact TypeError becomes 'cannot use '%T' as a dict key (%S)' (frozendict key for a frozendict) and every other exception propagates, a KeyError included; anything else is PyObject_GetItem with a KeyError (or subclass) cleared into 0 and every other exception propagated."
    "abstract.c:209-225; dictobject.c:2442-2460, :2565-2581"
    ``MappingGetOptionalItemExact ``mappingGetOptionalItemExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, out-parameter as (rc, value)): every exception swallowed (a __getitem__ raising ValueError propagates); exact KeyError only (a KeyError subclass is cleared to (0, None)); KeyError swallowed on the dict path too (a key whose __hash__ raises KeyError propagates from {1: 2}); the fast path for dict subclasses (a dict subclass's __getitem__ answers 'sub'); one message for both dict kinds ('frozendict key'). _PyMapping_GetOptionalItem2 is a repackaging wrapper of this row (excluded). The lookup the dict path states (dictProbe) walks the index table in probe order since review e24299de: a stored key of hash 97 in an 8-slot table is compared twice, as on 3.15.2.",
  p "abstract-mapping-string-exact" ab ["PyMapping_GetItemString", "PyMapping_GetOptionalItemString", "PyMapping_SetItemString", "PyObject_DelItemString"]
    "PyMapping_GetItemString, PyMapping_GetOptionalItemString, PyMapping_SetItemString, PyObject_DelItemString: a NULL key (or object, for DelItemString) is null_error; the key is PyUnicode_FromString(key), whose UnicodeDecodeError propagates before anything else runs; then PyObject_GetItem, PyMapping_GetOptionalItem, PyObject_SetItem or PyObject_DelItem with that str in the world the decoding left."
    "abstract.c:2308-2359, :304-319"
    ``MappingStringExact ``mappingStringExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes c_char_p): Latin-1 decoding (b'\\xc3\\xa9' finds the key 'é'); a replacing decoder (b'\\xff' is UnicodeDecodeError, not the key '\\ufffd'); a NULL key as TypeError or as '' (SystemError 'null argument to internal routine'); a NULL object for DelItemString passed on (SystemError). Difftest keys: invalid start, truncated, overlong, surrogate, 4-byte and out-of-range sequences, embedded NUL.",
  p "abstract-mapping-haskeywitherror-exact" ab ["PyMapping_HasKeyWithError", "PyMapping_HasKeyStringWithError"]
    "PyMapping_HasKeyWithError and PyMapping_HasKeyStringWithError return PyMapping_GetOptionalItem(String)'s code: 1 for a value (whatever its truth), 0 for a missing key, and propagate every other exception."
    "abstract.c:2362-2377"
    ``MappingHasKeyWithErrorExact ``mappingHasKeyWithErrorExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): all errors swallowed (a __getitem__ raising ValueError propagates); the value's truth (a value None gives 1); KeyError propagated (a KeyError subclass gives 0).",
  p "abstract-mapping-haskey-exact" ab ["PyMapping_HasKey", "PyMapping_HasKeyString"]
    "PyMapping_HasKey and PyMapping_HasKeyString: a NULL object (or key, for HasKey) is null_error, anything else PyMapping_GetOptionalItem(String); 1/0 is the result, and every exception, null_error's included, goes to sys.unraisablehook with the function's own 'Exception ignored in ...' message and gives 0."
    "abstract.c:2380-2427"
    ``MappingHasKeyExact ``mappingHasKeyExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, sys.unraisablehook logging into the trace): the exception propagated (HasKey of a ValueError-raising __getitem__ returns 0); no report (the hook sees ValueError with 'Exception ignored in PyMapping_HasKey(); ...'); one message for both (HasKeyString's names PyMapping_HasKeyStringWithError()); -1 returned (0). Scope: what a replaced hook does beyond receiving the exception is not modelled.",
  p "abstract-method-output-exact" ab ["method_output_as_list"]
    "method_output_as_list: o.meth() through PyObject_CallMethodNoArgs (instance dict first); its error propagates; an exact list is returned as the same object; otherwise PyObject_GetIter of the result, a TypeError (or subclass) becoming '%T.%U() must return an iterable, not %T' with names read after GetIter and any other error propagating; then PySequence_List of the iterator."
    "abstract.c:2433-2457"
    ``MethodOutputAsListExact ``methodOutputAsListExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): every result copied (PyMapping_Keys(m) is m.keys()'s list); every GetIter error replaced (an __iter__ raising ValueError propagates); no replacement (keys() -> 5 is 'Mk.values() must return an iterable, not int'); the type's method only (an instance attribute keys answers); a tuple result kept (items() -> (1, 2) gives [1, 2]).",
  p "abstract-mapping-views-exact" ab ["PyMapping_Keys", "PyMapping_Values", "PyMapping_Items"]
    "PyMapping_Keys, PyMapping_Values, PyMapping_Items: NULL is null_error; an exact dict or frozendict gives a new list of keys, values or (key, value) tuples in order with no Python code run; anything else, a dict subclass included, is method_output_as_list with 'keys', 'values' or 'items'."
    "abstract.c:2460-2493; dictobject.c:3812-3970"
    ``MappingViewsExact ``mappingViewsExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): the fast path for dict subclasses (a subclass overriding keys gives ['over']); items as lists (PyMapping_Items({1: 2}) == [(1, 2)]); frozendict through the method path (no method trace; PyMapping_Values(frozendict({1: 2})) == [2]); NULL accepted (SystemError).",
  p "abstract-sequence-list-exact" ab ["PySequence_List"]
    "PySequence_List: NULL is null_error; otherwise a new empty list extended by _PyList_Extend(result, v) (exact list, tuple, dict, dict_keys copied; anything else iterated after __length_hint__), its exception propagating; the result is the new list, never v."
    "abstract.c:2081-2101; listobject.c:1554-1557"
    ``SequenceListExact ``sequenceListExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): v returned for a list (PySequence_List(l) is not l); a tuple result (type is list); iteration errors swallowed (an iterator raising ValueError propagates in the difftest).",
  p "abstract-sequence-fast-exact" ab ["PySequence_Fast"]
    "PySequence_Fast: NULL is null_error; an exact list or tuple is returned as it is; anything else goes to PyObject_GetIter, a TypeError (or subclass) replaced by TypeError(m) and any other error propagating, then PySequence_List of the iterator."
    "abstract.c:2104-2129"
    ``SequenceFastExact ``sequenceFastExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): exact lists copied (Fast(l) is l); subclasses passed through (a list subclass gives a new exact list); every GetIter error replaced (an __iter__ raising ValueError propagates); the original TypeError kept (an __iter__ raising TypeError('orig') gives TypeError('need')). Scope: m is UTF-8 (a malformed m makes CPython build the UnicodeDecodeError while the TypeError is still set, a SystemError).",
  p "abstract-iter-send-exact" ab ["PyIter_Send"]
    "PyIter_Send: a type with am_send answers alone; otherwise tp_iternext(iter) when arg is None and PyIter_Check(iter), else iter.send(arg); a result is PYGEN_NEXT, NULL with no exception or with StopIteration (or subclass) is PYGEN_RETURN with None or the exception's value, any other exception is PYGEN_ERROR."
    "abstract.c:2931-2953; genobject.c:811-826"
    ``IterSendExact ``iterSendExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, out-parameter as (rc, result)): always send (an iterator without send and arg None gives (1, 1) through __next__); always __next__ (arg 7 calls send: AttributeError for an iterator without it); StopIteration as an error (Stop(5) gives (0, 5)); the value dropped (0, None for a bare StopIteration from send). Scope: am_send is a parameter, since generators and coroutines are outside the TypeObj model and no slotdef fills am_send; _PyIter_Send is a repackaging wrapper of this row (excluded).",
  p "abstract-check-buffer-exact" ab ["PyObject_CheckBuffer"]
    "PyObject_CheckBuffer is 1 iff the type has bf_getbuffer (C exporters, or __buffer__ in the class MRO); nothing is called."
    "abstract.c:324-328"
    ``CheckBufferExact ``checkBufferExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): __buffer__ looked up on the instance (an instance attribute __buffer__ gives 0); a buffer actually requested (a class whose __buffer__ raises gives 1); str accepted (0); bytes refused (1).",
  p "abstract-check-read-buffer-exact" ab ["PyObject_CheckReadBuffer"]
    "PyObject_CheckReadBuffer: no bf_getbuffer is 0; otherwise PyObject_GetBuffer(PyBUF_SIMPLE), any Python exception cleared into 0; a filled view is released (__release_buffer__ runs) and the answer is 1."
    "abstract.c:341-355"
    ``CheckReadBufferExact ``checkReadBufferExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): PyObject_CheckBuffer's answer (a __buffer__ raising ValueError gives 0, not 1); the exception propagated (0 with nothing pending); no release (a class with __release_buffer__ logs 'rel'); 1 for any bytes-like name (str gives 0).",
  p "abstract-as-read-buffer-exact" ab ["as_read_buffer"]
    "as_read_buffer: a NULL object or out-pointer is null_error before anything runs; else PyObject_GetBuffer(PyBUF_SIMPLE), whose error propagates ('a bytes-like object is required, not '%.100s''); a filled view gives buffer_len = view.len after it is released, and 0."
    "abstract.c:358-373"
    ``AsReadBufferExact ``asReadBufferExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, through PyObject_AsReadBuffer as (rc, buffer_len)): NULL out-pointers written (SystemError 'null argument to internal routine'); __buffer__'s error replaced (ValueError propagates); no release (__release_buffer__ logs 'rel'); the length of the object rather than the view (a class whose __buffer__ returns memoryview(b'abc') gives 3). PyObject_AsCharBuffer and PyObject_AsReadBuffer only return this function's result (excluded).",
  p "abstract-fillinfo-exact" ab ["PyBuffer_FillInfo"]
    "PyBuffer_FillInfo, every outcome: a NULL view is the BufferError 'view==NULL argument is obsolete' whatever the flags; flags exactly PyBUF_READ or PyBUF_WRITE are the SystemError of PyErr_BadInternalCall (Objects/abstract.c:785); the PyBUF_WRITABLE bit with readonly exactly 1 is the BufferError 'Object is not writable.'; otherwise obj, buf, len, readonly, itemsize 1, ndim 1, format \"B\" iff PyBUF_FORMAT, shape = &view->len iff PyBUF_ND, strides = &view->itemsize iff PyBUF_STRIDES, no suboffsets, internal NULL; the view is contiguous in 'C', 'F' and 'A'."
    "abstract.c:774-814"
    ``BufC.FillInfoExact ``BufC.fillInfoExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, view prefilled with garbage): readonly != 0 refused (readonly=2 with PyBUF_WRITABLE gives 0 and readonly 2); a bit test for PyBUF_READ (PyBUF_INDIRECT = 0x118 gives 0 with shape and strides set); the NULL-view test after the flags (NULL with 0x100 is the BufferError, not the SystemError); shape set only with PyBUF_STRIDES (PyBUF_ND gives shape = &len, strides NULL); format always \"B\" (flags 0 give NULL). Py_XNewRef is the id of obj in view.obj; the reference count is not modelled.",
  p "abstract-getbuffer-flags-exact" ab ["PyObject_GetBuffer"]
    "PyObject_GetBuffer, every outcome for any type's bf_getbuffer (a fallible stateful function of the flags): PyBUF_READ and PyBUF_WRITE are the SystemError (Objects/abstract.c:443) before the type is looked at; a type without tp_as_buffer or bf_getbuffer is the TypeError 'a bytes-like object is required, not '%.100s'' (tp_name cut at 100 bytes of UTF-8) with no call; otherwise bf_getbuffer(obj, view, flags) with the flags unchanged, its result and state."
    "abstract.c:439-458"
    ``BufC.GetBufferExact ``BufC.getBufferExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): the type test before the flags ('ab' with PyBUF_READ is the SystemError 'Objects/abstract.c:443: bad argument to internal function'); the name uncut (a class named 'é'*51 gives 50 'é'); the flags changed on the way (__buffer__ logs 285 for PyBUF_FULL); SIMPLE-only (bytes with PyBUF_WRITABLE is the BufferError of its exporter). Supersedes the PyBUF_SIMPLE-only helper abstract-get-buffer-exact for this row. Scope: the exporter is a parameter; the difftest instantiates it with bytes, bytearray, types without the slot and a class whose __buffer__ logs the flags and raises (memoryview's memory_getbuf and the _buffer_wrapper of a successful __buffer__ are other files).",
  p "abstract-bytes-buffer-protocol" ab ["PyObject_GetBuffer", "PyBuffer_FillInfo", "PyBuffer_Release"]
    "PyObject_GetBuffer of bytes (bytes_buffer_getbuffer: PyBuffer_FillInfo with readonly 1) refuses every request with the PyBUF_WRITABLE bit with the BufferError and no state change, and otherwise gives the read-only filled view of its data; of a bytearray (readonly 0) grants every request but PyBUF_READ/PyBUF_WRITE with one more export, and PyBuffer_Release of that view (bytearray_releasebuffer) restores the export count."
    "abstract.c:439-458, :774-814, :817-829; bytesobject.c:1793-1798; bytearrayobject.c:70-86, :99-106"
    ``BufC.BytesBufferProtocol ``BufC.bytesBufferProtocol_proven
    "Wrong functions rejected on 3.15.2 (ctypes, ob_exports read at id(ba)+48): bytes writable (PyBUF_WRITABLE gives 'Object is not writable.'); no export counted (exports 1 after PyObject_GetBuffer of a bytearray); release not reaching bf_releasebuffer (exports 0 after PyBuffer_Release, and bytearray.append works).",
  p "abstract-buffer-release-c-exact" ab ["PyBuffer_Release"]
    "PyBuffer_Release, every outcome for any bf_releasebuffer (a stateful function of the view): obj NULL leaves the view and the state as they are; otherwise the type's bf_releasebuffer, if any, runs once on the view with obj still set, and the view comes back with obj cleared and every other field unchanged; so a second PyBuffer_Release of the same view does nothing."
    "abstract.c:817-829"
    ``BufC.BufferReleaseCExact ``BufC.bufferReleaseCExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): obj left set (view.obj is NULL after); the slot not called (a FillInfo view of a class with __release_buffer__ logs 'rel 5' with len(mv) == view.len; a bytearray's exports drop to 0); the slot run again by a second release (the log keeps one 'rel'). Scope: the Py_DECREF(obj) after the slot can finalize obj (no finalization model, as for tp_dealloc); a __release_buffer__ that raises is reported unraisable by slot_bf_releasebuffer (typeobject.c), a fixture of the difftest.",
  p "abstract-release-in-interp-exact" ab ["_PyBuffer_ReleaseInInterpreter", "_PyBuffer_ReleaseInInterpreterAndRawFree", "_buffer_release_call"]
    "_PyBuffer_ReleaseInInterpreter and _PyBuffer_ReleaseInInterpreterAndRawFree through _Py_CallInInterpreter(AndRawFree): for the calling interpreter, _buffer_release_call runs at once (PyBuffer_Release, then 0) and the AndRawFree variant frees the view after; for another interpreter the release is a pending call of that interpreter (with _Py_PENDING_RAWFREE for the second), nothing runs now, and the result is 0 even when _PyEval_AddPendingCall failed and the call was dropped."
    "abstract.c:832-850; crossinterp.c:261-284"
    ``BufC.ReleaseInInterpreterExact ``BufC.releaseInInterpreterExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, interp = PyInterpreterState_Get(), the RawFree view from PyMem_RawMalloc): deferred for the current interpreter (a bytearray's exports are 0 right after the call); not a PyBuffer_Release (view.obj is NULL after, __release_buffer__ logs once); a non-zero result (0). Scope: the other-interpreter branch is modelled but not difftested (it needs a second interpreter's PyInterpreterState and its eval loop); the pending call it queues is bufferReleaseCall.",
  p "abstract-as-write-buffer-exact" ab ["PyObject_AsWriteBuffer"]
    "PyObject_AsWriteBuffer, every outcome for any type: a NULL object or out-pointer is null_error before anything runs; no bf_getbuffer is the TypeError 'expected a writable bytes-like object'; bf_getbuffer is asked for PyBUF_WRITABLE and any exception from it is replaced by that TypeError (its state kept); a filled view gives (view.buf, view.len), read before PyBuffer_Release of the view."
    "abstract.c:410-434"
    ``BufC.AsWriteBufferExact ``BufC.asWriteBufferExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): the exception propagated (a __buffer__ raising ValueError gives the TypeError, after logging 'buffer 1'); PyBUF_SIMPLE asked (bytes is refused); no release (a bytearray's exports are 0 after); NULL out-pointers written (the SystemError 'null argument to internal routine').",
  p "abstract-as-write-buffer-bytes" ab ["PyObject_AsWriteBuffer", "PyBuffer_FillInfo", "PyBuffer_Release"]
    "PyObject_AsWriteBuffer of bytes is the TypeError (the BufferError of PyBuffer_FillInfo with readonly 1 replaced) with no state change; of a bytearray it gives its data pointer and size, and the export count is the same afterwards."
    "abstract.c:410-434, :774-814, :817-829; bytesobject.c:1793-1798; bytearrayobject.c:70-86, :99-106"
    ``BufC.AsWriteBufferBytes ``BufC.asWriteBufferBytes_proven
    "Wrong functions rejected on 3.15.2 (ctypes): bytes accepted (TypeError); the bytearray's length or pointer wrong (data pointer == PyByteArray_AsString, length 2 for bytearray(b'\\x01\\x02')); the export leaked (ob_exports 0 after).",
  p "abstract-get-pointer-exact" ab ["PyBuffer_GetPointer"]
    "PyBuffer_GetPointer, for every memory and every view whose strides, suboffsets (when not NULL) and indices have ndim entries, is the documented PIL-style get_item_pointer of Doc/c-api/buffer.rst: per dimension add strides[i]*indices[i], then dereference and add suboffsets[i] exactly when suboffsets[i] >= 0; with no suboffsets or only negative ones nothing is read and the pointer is buf + sum strides[i]*indices[i] (buf plus Buffer.lean's getPointer)."
    "abstract.c:544-556"
    ``BufC.GetPointerExact ``BufC.getPointerExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, a 512-byte arena with pointer cells): suboffsets[i] > 0 as the test (suboffset 0 dereferences: offset 300, the cell's target, not 116); the dereference before the stride (2-D strides (8, 4), indices (1, 3), suboffsets (5, -1) gives 217 = cell(108)+5+12); suboffsets ignored (the same case without dereference gives 120).",
  p "abstract-from-contiguous-exact" ab ["PyBuffer_FromContiguous"]
    "PyBuffer_FromContiguous, every branch over a byte memory, for every view with the documented Py_buffer invariants (Doc/c-api/buffer.rst: 0 <= ndim :159-161, 0 <= len :117-122, 0 < itemsize :133-136 and :388-399, shape/strides/suboffsets of ndim entries when not NULL :167-170 :180-184 :192-194, strides implies shape :289-299) and the documented caller contract 0 <= len <= the bytes of buf (:507): len cut to view->len; PyBuffer_IsContiguous's reads through NULL are outcomes where C makes them (Objects/abstract.c:469-481, :509-518, :531-538), and under these invariants the only one is order 'F' with shape and strides NULL, ndim >= 2, len != 0, no suboffsets, where _IsFortranContiguous reads shape[0] through NULL (abstract.c:479-481), the .ub outcome; otherwise a view contiguous in order (PyBuffer_IsContiguous) is one memcpy of len bytes at buf; otherwise PyMem_Malloc failing is the MemoryError, and the element loop runs len / itemsize times from the zero index, the Fortran odometer exactly for 'F' and the C odometer for any other order, each copy of itemsize bytes from source offset k*itemsize to PyBuffer_GetPointer of the index on the memory the earlier copies left (so an overwritten suboffset table is read); and on the loop path with strides NULL, ndim > 0 and at least one element (documented inputs: 'F' on a 2x2 PyBUF_ND view), the first PyBuffer_GetPointer reads strides[0] through NULL, the undefined-behaviour outcome of fromContiguousC (see abstract-from-contiguous-no-crash)."
    "abstract.c:627-677"
    ``BufC.FromContiguousExact ``BufC.fromContiguousExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, 256-byte arena): order ignored (a 2x2 view with strides (2, 1) gets 1 3 2 4 for 'F', 1 2 3 4 for 'C'); no cut (len 10 on a 4-byte contiguous view writes 4 bytes); 'A' on a non-contiguous view in Fortran order (strides (4, 1) gives 1 2 . . 3 4 for 'A', 1 3 . . 2 4 for 'F'); a partial item copied by the loop (len 5, itemsize 4, stride 8 writes 4 bytes). All four views satisfy the documented invariants (view->len = product(shape)*itemsize, src holds len bytes). NULL-shape reads, smoke-tested on 3.15.2 (ctypes, child processes; len 2, itemsize 1, shape/strides/suboffsets NULL): ndim 2 and ndim 3 with 'F' die with SIGSEGV, while 'C', 'A', ndim 1 'F' and len 0 'F' return 0 with the memcpy; so these wrong functions are rejected: a NULL shape read as no entries (the former model: memcpy for 'F', ndim 2), 'A' evaluated without the || short-circuit (.ub where C memcpys), the ndim <= 1 return dropped (.ub for ndim 1), the shape read before the len == 0 return (.ub for len 0), and (by the theorem alone) a shape read where suboffsets return 0 first (the strides[0] .ub of the loop instead). Hypotheses are only the documented ones (FromContViewInv, 0 <= len <= src.length); the strides-NULL loop case and the IsContiguous shape-NULL case are conjuncts with their NULL-read outcomes, both witnesses of abstract-from-contiguous-no-crash.",
  { id := "abstract-from-contiguous-no-crash", pyFile := ab,
    pyFns := ["PyBuffer_FromContiguous", "PyBuffer_GetPointer", "_IsFortranContiguous", "PyBuffer_IsContiguous"]
    statement := "For every view with the documented Py_buffer invariants, every len with 0 <= len <= the bytes of buf, every documented order ('C', 'F', 'A') and either allocation outcome, PyBuffer_FromContiguous returns (0, or -1 with MemoryError) without undefined behaviour. Refuted: a 2x2 PyBUF_ND view (strides NULL) with order 'F' is not Fortran-contiguous, and the element loop's PyBuffer_GetPointer reads strides[0] through NULL. A second witness (fromContiguousNoCrash_refuted_shape): shape and strides NULL with ndim 2 and order 'F', where PyBuffer_IsContiguous -> _IsFortranContiguous reads shape[0] through NULL (abstract.c:479-481)."
    source := "invariant: no crash on documented inputs; docs: Doc/c-api/buffer.rst:289-299, :372-373, :505-510"
    status := .refuted,
    prop := ``BufC.FromContiguousNoCrash, thm := some ``BufC.fromContiguousNoCrash_refuted,
    bug := some "typeobj-abstract-fromcontiguous-null-strides" },
  p "abstract-from-contiguous-order" ab ["PyBuffer_FromContiguous", "_Py_add_one_to_index_F", "_Py_add_one_to_index_C"]
    "The element loop of PyBuffer_FromContiguous visits the view in the requested order: for positive dimensions, the index of the k-th copy is the element of Fortran-order rank k (mod the element count) with the Fortran odometer and of C-order rank k with the C odometer, and stays in bounds, so the k-th source item lands in the k-th element in that order."
    "abstract.c:560-589, :657-673"
    ``BufC.FromContiguousOrder ``BufC.fromContiguousOrder_proven
    "Wrong functions rejected on 3.15.2: the C odometer for 'F' (strides (4, 1): 'F' writes 1 3 . . 2 4); the Fortran odometer for 'A' or an invalid order (1 2 . . 3 4); a copy before the first increment, as PyObject_CopyData does (the first item goes to index 0).",
  p "abstract-size-from-format-exact" ab ["PyBuffer_SizeFromFormat"]
    "PyBuffer_SizeFromFormat, every outcome for any outcome of importing struct.calcsize and any callable: the import or attribute error; PyUnicode_FromString's strict-UTF-8 UnicodeDecodeError; the call's exception; PyLong_AsSsize_t of its result ('an integer is required', the ssize_t OverflowError), whose value is returned as it is, a negative one included (the goto done is a jump to the next line). With the real struct.calcsize the result is calcsize of the decoded str (TextLibs struct model) and never negative."
    "abstract.c:592-624"
    ``BufC.SizeFromFormatExact ``BufC.sizeFromFormatExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes, struct.calcsize replaced or removed per case): Latin-1 decoding (b'\\xff' is the UnicodeDecodeError, and b'\\xc3\\xa9' reaches calcsize as 'é': ord 233, real calcsize 'non-ASCII character in struct format'); a negative result turned into -1 (a calcsize returning -5 gives -5 with no exception); the callable's exception replaced (ValueError('boom') propagates); a float accepted ('an integer is required'). sys.modules['struct'] = None is the ModuleNotFoundError 'import of struct halted; None in sys.modules'. The -5 case returns a negative value with no exception set, which the documentation's 'on error, raise an exception and return -1' does not foresee; it needs a replaced struct.calcsize, so it is not filed.",
  p "abstract-get-slice-exact" ab ["PySequence_GetSlice"]
    "PySequence_GetSlice(s, i1, i2), every outcome for any type: NULL s is null_error; a type with mp_subscript gets slice(i1, i2, None) of the raw indices (no length adjustment; MemoryError if building it fails) and its result and state; a type without is the TypeError ''%.200s' object is unsliceable' with no call."
    "abstract.c:1871-1890; sliceobject.c:168-184"
    ``BufC.GetSliceExact ``BufC.getSliceExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): negative indices adjusted by sq_length (PySequence_GetSlice([1, 2, 3], -1, 3) == [3]; a class sees start -1); step 1 (the class logs step None); PyObject_GetItem's message ('int' object is unsliceable, not 'not subscriptable'); __class_getitem__ consulted (PySequence_GetSlice(list, 1, 2) is the TypeError ''type' object is unsliceable' while list[1:2] is a GenericAlias, so the documented equivalence with o[i1:i2] holds for types with mp_subscript only). Scope: mp_subscript is a parameter (list, tuple and other C sequences are other files); the difftest uses classes whose __getitem__ logs the slice and returns or raises, and types without the slot.",
  p "abstract-ass-slice-exact" ab ["PySequence_SetSlice", "PySequence_DelSlice"]
    "PySequence_SetSlice and PySequence_DelSlice, every outcome for any type: NULL s is null_error; a type with mp_ass_subscript gets slice(i1, i2, None) of the raw indices and o as it is (SetSlice with NULL o deletes; DelSlice passes NULL); a type without is the TypeError ''%.200s' object doesn't support slice assignment' (resp. 'slice deletion') with no call."
    "abstract.c:1959-1979, :1982-2002; sliceobject.c:168-184"
    ``BufC.AssSliceExact ``BufC.assSliceExact_proven
    "Wrong functions rejected on 3.15.2 (ctypes): NULL o refused or stored (SetSlice with NULL o calls __delitem__ with slice(-1, 5, None)); the indices adjusted (-1 stays -1, -100 and 2**63-1 reach __delitem__ as they are); a fallback to __setitem__ for deletion (a class with only __setitem__ gives AttributeError '__delitem__' from slot_mp_ass_subscript); the wrong message ('tuple' object doesn't support slice assignment, 'str' object doesn't support slice deletion)." ]

def entries : List Entry := [
  { id := "abstract-inplace-multiply-exact", pyFile := "Objects/abstract.c"
    pyFns := ["PyNumber_InPlaceMultiply"]
    statement := "PyNumber_InPlaceMultiply(v, w): nb_inplace_multiply of v, then the nb_multiply slots in the order of *; if all decline and the type of v has sequence slots: v repeated by w with sq_inplace_repeat, else with sq_repeat, else TypeError; if it has none: w repeated by v with the sq_repeat of w, never its in-place slot; else the TypeError for *=. Each through sequence_repeat (the count from __index__, OverflowError, TypeError for a count that is no int)."
    source := "abstract.c:1330-1356"
    status := .proven, prop := ``Mend.InPlaceMultiply, thm := some ``Mend.inPlaceMultiply_proven
    notes := "TypeObj/Mend.lean, the twin of abstract-multiply-exact; typeobj-imul-matches-mul has the difference from *. Wrong functions refuted there: TypeError for every pair, *, the repeat of w whatever v has. The binary slots (binary_iop1, binary_op1, sequence_repeat) are helpers with entries of their own." },
  { id := "typeobj-super-get", pyFile := "Objects/typeobject.c"
    pyFns := ["super_descr_get"]
    statement := "super.__get__ of a super object: itself for no object, for None and when it is bound; for an unbound one with a type: a new super object with the type, the object and the class that supercheck answers, or supercheck's exception; for an instance of a subclass of super, what a call of that class with the type and the object gives."
    source := "typeobject.c:12886-12916"
    status := .proven, prop := ``Mend.SuperGet, thm := some ``Mend.superGet_proven
    notes := "TypeObj/Mend.lean. Wrong functions refuted there: the object itself in every case, no test for None, a bound one bound again. Limits: an instance of a subclass of super is not in the random test (checked by hand on 3.15.2: S(int).__get__(3) calls S(int, 3)); a super object without a type (super.__new__(super)) is left to typeobj-super-bind-null-type." },
  -- C3
  p "typeobj-c3-local-precedence" ty
    ["tail_contains", "pmerge", "mro_implementation_unlocked"]
    "For all bases and base MROs, a successful slow-path linearization lists the bases in their declared order."
    "typeobject.c:3271-3273 (local precedence order)"
    ``C3LocalPrecedence ``c3LocalPrecedence_proven,
  p "typeobj-c3-monotonic" ty ["pmerge", "mro_implementation_unlocked"]
    "For all bases and base MROs, the slow-path MRO extends the MRO of every base without reordering."
    "typeobject.c:3275-3277 (monotonicity)"
    ``C3Monotonic ``c3Monotonic_proven,
  p "typeobj-c3-monotonic-transitive" ty ["pmerge", "mro_implementation_unlocked"]
    "In every hierarchy linearized by mro_implementation, for every class t and every s in its MRO, the MRO of s is a sublist of the MRO of t."
    "typeobject.c:3275-3277; precondition Linearized is the type invariant of classes with the default mro()"
    ``C3MonotonicTransitive ``c3MonotonicTransitive_proven,
  p "typeobj-c3-self-head" ty []
    "In a linearized hierarchy each class is the first entry of its own MRO."
    "invariant: the fast path and pmerge both start with the class"
    ``C3SelfHead ``c3SelfHead_proven,
  p "typeobj-c3-terminates" ty ["pmerge"]
    "pmerge stops within as many steps as there are items, for all inputs: the `goto again` loop always removes one."
    "invariant: no hang"
    ``C3Terminates ``c3Terminates_proven,
  p "typeobj-c3-nodup" ty ["pmerge"]
    "A successful merge of duplicate-free lists has no duplicates."
    "invariant"
    ``C3NoDuplicates ``c3NoDuplicates_proven,
  p "typeobj-c3-complete" ty ["pmerge"]
    "A class is in the merge result exactly when it is in some input list."
    "invariant"
    ``C3Complete ``c3Complete_proven,
  p "typeobj-c3-fast-path" ty ["mro_implementation_unlocked"]
    "With one base whose MRO starts with it and has no repeats, the fast path at :3493-3513 gives what pmerge gives."
    "fast path vs slow path, typeobject.c:3493-3513"
    ``C3FastPathAgrees ``c3FastPathAgrees_proven
    "A custom mro() can break the precondition; class creation then fails or keeps the custom order. Reached only through a metaclass overriding mro().",
  p "typeobj-c3-failure-rule" ty ["pmerge", "set_mro_error"]
    "pmerge reports a conflict exactly when no list head is free of all tails while some list is non-empty."
    "typeobject.c:3459-3462"
    ``C3FailureRule ``c3FailureRule_proven,
  p "typeobj-c3-duplicate-bases" ty ["check_duplicates"]
    "A duplicate-free tuple of bases passes check_duplicates."
    "typeobject.c:3266-3267"
    ``C3DuplicateBaseRejected ``c3DuplicateBaseRejected_proven,
  p "typeobj-c3-exact" ty ["pmerge", "tail_contains"]
    "For all lists of classes, pmerge returns m exactly when the C3 rule (take the head of the earliest list whose head is in no tail, remove it from every list, repeat) linearizes them to m, and fails at remaining lists r exactly when that rule gets stuck at r."
    "typeobject.c:3431-3436 (earliest direct superclass) and the C3 paper cited at :3259"
    ``C3MergeExact ``c3MergeExact_proven,
  p "typeobj-check-duplicates-exact" ty ["check_duplicates"]
    "check_duplicates finds nothing exactly when the bases have no repeat, and otherwise reports the first base that occurs again later."
    "typeobject.c:3310-3338; docs: duplicate bases are an error (:3266-3267)"
    ``CheckDuplicatesExact ``checkDuplicatesExact_proven,
  p "typeobj-mro-impl-exact" ty ["mro_implementation_unlocked", "check_duplicates", "pmerge", "tail_contains"]
    "For every class, bases and base MROs: the first base without an MRO is reported first; one base gives the class then the base's MRO; several bases give the first duplicate, else the class then the C3 merge of the base MROs and the bases, or a conflict at the stuck state."
    "typeobject.c:3471-3556"
    ``MroImplementationExact ``mroImplementationExact_proven,
  p "typeobj-c3-example-earliest" ty ["mro_implementation_unlocked", "pmerge", "tail_contains"]
    "D(B(X), C(Y)) has MRO D B X C Y object, as on CPython 3.15.2; a merge scanning lists from the end would give D B C Y X object."
    "typeobject.c:3431-3436"
    ``C3ExampleEarliestBase ``c3ExampleEarliestBase_proven,
  p "typeobj-c3-example-conflict" ty ["mro_implementation_unlocked", "pmerge"]
    "X2(A, B2), Y2(B2, A), Z(X2, Y2) fails stuck with heads A and B2, the names CPython 3.15.2 prints."
    "typeobject.c:3459-3462"
    ``C3ExampleConflict ``c3ExampleConflict_proven,
  p "typeobj-mro-impl-errors" ty ["mro_implementation_unlocked", "class_name", "check_duplicates", "set_mro_error"]
    "mro_implementation_unlocked raises 'Cannot extend an incomplete type' for a base without an MRO, 'duplicate base class' with class_name of the duplicate (its str __name__, the bare message for a non-str __name__, its repr when __name__ is missing, or the lookup's exception), set_mro_error's error on a conflict, and returns the MRO with the world unchanged otherwise."
    "typeobject.c:3299-3307, :3316-3333, :3482-3491"
    ``MroImplementationErrors ``mroImplementationErrors_proven,
  p "typeobj-set-mro-error-message" ty ["set_mro_error"]
    "The MRO conflict TypeError is the first 999 bytes of 'Cannot create a consistent method resolution order (MRO) for bases' followed by the distinct heads of the remaining lists in first-seen order, each as ' ' and its str __name__ up to a NUL, or ' ?' for a non-str __name__, joined by ','; the candidates' names are read in order only while the names before fit in 999 bytes, an exception from any name read is raised instead, and once they reach 1000 bytes no later name is read."
    "typeobject.c:3350-3398; checked on 3.15.2 with metaclass properties returning 42, 'a\\x00b' and raising, two 600-character names (999-character message), and a 932- (933-) character first name before a raising one (read, KeyError; not read, TypeError)"
    ``SetMroErrorExact ``setMroErrorExact_proven
    "Scope: candidates are hashed by identity; a metaclass __hash__ or __name__ that re-enters can free the borrowed to_merge tuples (bugs/typeobj-set-mro-error-borrowed-mro.yaml).",
  p "typeobj-metaclass-exact" ty ["_PyType_CalculateMetaclass"]
    "The calculated metaclass is the given one or a base's metaclass and, under the subtype order, a subclass of all of them; the calculation fails exactly when some base's metaclass is unrelated to the winner of the bases before it, with the exact message."
    "typeobject.c:4213-4244"
    ``MetaclassExact ``metaclassExact_proven,
  p "typeobj-best-base-exact" ty ["find_best_base"]
    "find_best_base returns the first base whose solid base is below every base's solid base; acceptable bases with pairwise related solid bases always succeed; otherwise the first failing base in order decides: a non-class, a final class, or an acceptable class whose solid base is unrelated to an earlier one's (the lay-out conflict), whatever follows it."
    "typeobject.c:3743-3797 ('the first one that's on the path to the solid base')"
    ``FindBestBaseAll ``findBestBaseAll_proven,
  -- exact statements of single functions, every branch
  p "typeobj-maybe-call-special-exact" ty ["maybe_call_special_no_args", "maybe_call_special_one_arg", "lookup_maybe_method", "lookup_method_ex"]
    "For every rt and class structure: a special method missing from the type's MRO is missing; a method descriptor is called with self first; another descriptor is bound by __get__ (AttributeError from it counts as missing, other exceptions propagate) and called; a plain value is called; with attr_is_none, a found None is reported and not called."
    "typeobject.c:3038-3080, :3204-3243"
    ``MaybeCallSpecialExact ``maybeCallSpecialExact_proven,
  p "typeobj-slot-tp-hash-exact" ty ["slot_tp_hash"]
    "slot_tp_hash propagates an exception from __hash__ or its lookup, gives PyObject_HashNotImplemented for __hash__ = None or none usable, raises the exact TypeError for a non-int, returns an in-range int (with -1 as -2), and hashes an out-of-range int by long.__hash__ (sign times |i| mod 2**61-1, -1 as -2)."
    "typeobject.c:11002-11039"
    ``SlotTpHashExact ``slotTpHashExact_proven,
  p "typeobj-slot-nb-bool-exact" ty ["slot_nb_bool"]
    "slot_nb_bool: __bool__ = None raises; a bool result is the answer and any other result raises the exact TypeError; exceptions propagate; without __bool__ the truth of __len__()'s result decides, and without either the object is true."
    "typeobject.c:10903-10944"
    ``SlotNbBoolExact ``slotNbBoolExact_proven,
  p "typeobj-slot-sq-contains-exact" ty ["slot_sq_contains"]
    "slot_sq_contains: __contains__ = None raises 'not a container'; otherwise the truth of its result, its exception propagating; without __contains__, _PySequence_IterSearch decides."
    "typeobject.c:10790-10811"
    ``SlotSqContainsExact ``slotSqContainsExact_proven,
  p "typeobj-slot-tp-init-exact" ty ["slot_tp_init"]
    "slot_tp_init succeeds exactly when __init__ returns None, raises the exact TypeError for any other result, and propagates __init__'s exception."
    "typeobject.c:11279-11294"
    ``SlotTpInitExact ``slotTpInitExact_proven,
  p "typeobj-slot-tp-iter-exact" ty ["slot_tp_iter", "has_dunder_getitem"]
    "slot_tp_iter returns __iter__()'s result or exception; __iter__ = None raises 'not iterable' without looking up __getitem__; with no __iter__, a found __getitem__ gives a sequence iterator, a missing one or a failing lookup the 'not iterable' TypeError."
    "typeobject.c:11184-11216; checked on 3.15.2 with a __getitem__ descriptor whose __get__ raises"
    ``SlotTpIterExact ``slotTpIterExact_proven,
  p "typeobj-slot-sq-length-exact" ty ["slot_sq_length"]
    "slot_sq_length returns __len__()'s result through _PyNumber_Index when it is in [0, PY_SSIZE_T_MAX], raises ValueError for a negative one and OverflowError naming the result's type for a larger one, and propagates exceptions of __len__ and __index__."
    "typeobject.c:10718-10745; len() of I(2**70) for an int subclass I names 'I' on 3.15.2"
    ``SlotSqLengthExact ``slotSqLengthExact_proven,
  p "typeobj-align-up-layout" ty ["_align_up", "PyType_GetTypeDataSize"]
    "_align_up is the least multiple of ALIGNOF_MAX_ALIGN_T (16) at or above its argument; a type made from a spec with basicsize -n puts its data at the base size rounded up and has tp_basicsize that plus n rounded up (PyType_GetTypeDataSize n rounded up); a positive basicsize is kept and 0 inherits the base's."
    "typeobject.c:5193-5196, :5339-5344, :5626-5643, :6153-6160; _testlimitedcapi.make_sized_heaptypes(1, -1) gives __basicsize__ 48, data at 32, 16 bytes on 3.15.2"
    ``AlignUpLayout ``alignUpLayout_proven,
  p "typeobj-vectorcall-method-exact" ty ["vectorcall_method", "vectorcall_unbound"]
    "vectorcall_method looks the name up on type(args[0]): missing raises AttributeError(name); an unbound method descriptor is called with all the arguments, self first; anything else is bound by __get__ (its exception propagating) or taken as it is and called with the arguments after self, whatever their number."
    "typeobject.c:3086-3098, :3156-3172"
    ``VectorcallMethodExact ``vectorcallMethodExact_proven,
  p "typeobj-slot-nb-index-exact" ty ["slot_nb_index"]
    "slot_nb_index looks __index__ up on the type (missing: AttributeError('__index__')), binds or calls it as vectorcall_method does, and returns the call's result unchecked, whatever it is."
    "typeobject.c:3156-3175, :10948-10952"
    ``SlotNbIndexExact ``slotNbIndexExact_proven,
  p "typeobj-method-is-overloaded-exact" ty ["method_is_overloaded"]
    "method_is_overloaded is false when the right operand's type lacks the name, true when only the left one lacks it, the != of the two attributes by PyObject_RichCompareBool otherwise, and propagates lookup and comparison exceptions."
    "typeobject.c:10643-10670"
    ``MethodIsOverloadedExact ``methodIsOverloadedExact_proven,
  p "typeobj-wrap-binary-exact" ty ["wrap_binaryfunc_l", "wrap_binaryfunc_r"]
    "x.__add__(y) calls the slot with (x, y) and x.__radd__(y) with (y, x); any argument count but one raises check_num_args's TypeError."
    "typeobject.c:9996-10018"
    ``WrapBinaryExact ``wrapBinaryExact_proven,
  p "typeobj-type-call-exact" ty ["type_call"]
    "type_call: type(x) is type(x); type with another count than 1 or 3 raises; NULL tp_new raises 'cannot create'; tp_new's exception propagates; a result that is not an instance is returned without __init__; otherwise tp_init runs with the same arguments, its exception propagating and the object dropped."
    "typeobject.c:2470-2534"
    ``TypeCallExact ``typeCallExact_proven,
  p "typeobj-object-init-exact" ty ["object_init", "excess_args"]
    "object.__init__ accepts no arguments always, and arguments only when __init__ is not overridden but __new__ is; otherwise the exact message, which names the class when neither is overridden."
    "typeobject.c:7400-7459"
    ``ObjectInitExact ``objectInitExact_proven,
  p "typeobj-object-new-exact" ty ["object_new", "excess_args"]
    "object.__new__ rejects arguments when __new__ is overridden or neither is, with the exact messages; otherwise a non-abstract class gets a fresh instance of exactly that class, and an abstract one the 'Can't instantiate abstract class' TypeError with the sorted names, or the exception computing them."
    "typeobject.c:7400-7520"
    ``ObjectNewExact ``objectNewExact_proven,
  p "typeobj-abstract-names-exact" ty ["object_new"]
    "The abstract-method names are sorted before they are joined: str names come back in code-point order; a single non-str item raises the join's 'sequence item 0' TypeError; two items of different types are compared once before any join, so ['a', 1] raises the '<' not supported TypeError."
    "typeobject.c:7484-7502; checked on 3.15.2"
    ``AbstractNamesExact ``abstractNamesExact_proven,
  p "typeobj-object-richcompare-exact" ty ["object_richcompare", "_Py_BaseObject_RichCompare"]
    "object_richcompare: == is True for the same object and NotImplemented otherwise, by identity (distinct heap objects, and distinct values, are NotImplemented); != calls Py_TYPE(self)->tp_richcompare(self, other, ==), NotImplemented when that slot is NULL, and negates the truth of its result unless that is NotImplemented, propagating exceptions; orderings are NotImplemented."
    "typeobject.c:7576-7624; object.__eq__(int('1'*30), int('1'*30)) is NotImplemented, and object.__ne__(F(), E()) runs no E.__eq__, on 3.15.2"
    ``ObjectRichcompareAll ``objectRichcompareAll_proven,
  p "typeobj-object-format-exact" ty ["object___format___impl"]
    "object.__format__ raises the exact TypeError for a non-empty spec; for an empty one it is PyObject_Str(self) as an object: an exact str itself, else tp_str's result when it passes PyUnicode_Check (a str subclass instance stays one), the exact TypeError for any other result, tp_str's exception propagating."
    "typeobject.c:8501-8513; object.c:801-841; type(object.__format__(x, '')) is the str subclass __str__ returns, on 3.15.2"
    ``ObjectFormatExact ``objectFormatExact_proven,
  p "typeobj-get-new-arguments-exact" ty ["_PyObject_GetNewArguments"]
    "_PyObject_GetNewArguments calls __getnewargs_ex__ when the type has it (lookup and call exceptions propagating, __getnewargs__ never consulted), else __getnewargs__ (its result must be a tuple), else gives no arguments."
    "typeobject.c:8146-8234"
    ``GetNewArgumentsExact ``getNewArgumentsExact_proven,
  p "typeobj-check-newargs-ex-exact" ty ["_PyObject_GetNewArguments"]
    "__getnewargs_ex__'s result is checked in order: a tuple, of length 2, whose first item is a tuple and second a dict, each failure with its exact message."
    "typeobject.c:8164-8200"
    ``CheckNewargsExExact ``checkNewargsExExact_proven,
  p "typeobj-slot-names-exact" ty ["_PyType_GetSlotNames"]
    "_PyType_GetSlotNames returns a cached list or None and refuses another cached value; otherwise it calls copyreg._slotnames through the module, so a replaced function runs, its exception propagates, and a result that is neither a list nor None raises the exact TypeError."
    "typeobject.c:7930-7977; copyreg._slotnames = lambda cls: 42 raises it on 3.15.2"
    ``SlotNamesExact ``slotNamesExact_proven,
  p "typeobj-wrap-in-dict-exact" ty ["type_new_staticmethod", "type_new_classmethod"]
    "In the class namespace, __new__ (and __init_subclass__, __class_getitem__) as a plain function is replaced by a new staticmethod (classmethod) wrapping it, with the function's metadata copied; a missing key or a non-function value is left alone."
    "typeobject.c:4628-4679; funcobject.c:1806-1815, :1993-2006"
    ``WrapInDictExact ``wrapInDictExact_proven,
  p "typeobj-set-cell-exact" ty ["type_new_set_classcell", "type_new_set_classdictcell"]
    "__classcell__ (__classdictcell__): absent is a no-op; anything but a cell raises the exact TypeError with the repr of its type; a __classcell__ cell receives the class, a __classdictcell__ cell the class's namespace dict (a new dict object standing for tp_dict), and the key is deleted from the namespace."
    "typeobject.c:4808-4859, :4907; type(C.f()) is dict for def f(): return __classdict__ in a class body, on 3.15.2"
    ``TypeNewSetCellExact ``typeNewSetCellExact_proven
    "Scope: the model keeps a class's namespace in its type data, so the cell holds an object of type dict that stands for it; operations on that object are not modelled.",
  p "typeobj-type-new-exact" ty ["type_new"]
    "After its argument checks, type_new propagates type_new_get_bases's exception, returns as it is a class a more derived metaclass's tp_new created, and otherwise builds the class with type_new_impl from the namespace."
    "typeobject.c:5115-5167"
    ``TypeNewExact ``typeNewExact_proven,
  p "typeobj-same-slots-added-exact" ty ["same_slots_added"]
    "same_slots_added is 0 when either type is not a heap type; for two heap types it compares their slot tuples, when both have them, with PyObject_RichCompareBool (running a str subclass slot name's __eq__, an exception counting as 'differ'), and then checks that the base size plus the shared __dict__/__weakref__ pointers and slots is the basicsize of both; without slot tuples only that size check runs."
    "typeobject.c:7643-7670"
    ``SameSlotsAddedAll ``sameSlotsAddedAll_proven,
  p "typeobj-compatible-for-assignment-exact" ty ["compatible_for_assignment"]
    "For __class__ assignment: a different deallocator, then different layout flags or dict/weaklist offsets, raise their exact messages. For __bases__ assignment the old type is the class's tp_base, there is no deallocator check, the new base's flags must be a subset of the class's, and offsets are compared only where the new base sets them. Then, in both, equal highest compatible bases pass, bases with different tp_base fail, and otherwise same_slots_added decides."
    "typeobject.c:7683-7750, :1960"
    ``CompatibleForAssignmentAll ``compatibleForAssignmentAll_proven,
  p "typeobj-set-class-world-stopped-exact" ty ["object_set_class_world_stopped"]
    "Unless both types are ModuleType subclasses, an immutable old or new type is refused; otherwise compatible_for_assignment decides, and on success the object's type is the new one and nothing else changes; for a class, its metaclass becomes the new one and its type data is unchanged."
    "typeobject.c:7755-7853; m.__class__ = Mod for Mod(types.ModuleType), and C.__class__ = MB for heap metaclasses, succeed on 3.15.2"
    ``ObjectSetClassWorldStoppedAll ``objectSetClassWorldStoppedAll_proven,
  p "typeobj-set-class-exact" ty ["object_set_class"]
    "object_set_class refuses deletion and non-classes with their exact TypeErrors, then runs every audit hook for object.__setattr__ in order, the first exception aborting the assignment, then object_set_class_world_stopped decides; with hooks that only observe, whatever their number, it decides alone."
    "typeobject.c:7856-7894"
    ``ObjectSetClassAll ``objectSetClassAll_proven
    "Scope: reference counts are not modelled; the stale old type of :7881 is bugs/typeobj-set-class-reentrant-slot-eq.yaml.",
  p "typeobj-find-name-in-mro-exact" ty ["find_name_in_mro"]
    "find_name_in_mro returns the value of the first class of the MRO whose dict has the name, nothing when none has it, and nothing for a type without an MRO yet."
    "typeobject.c:6193-6243"
    ``FindNameInMroExact ``findNameInMroExact_proven
    "Scope: string-keyed class dicts and str names, so the hash and DKIX_ERROR paths, which CPython reports as not found, do not arise.",
  p "typeobj-call-attribute-exact" ty ["call_attribute"]
    "call_attribute calls a method descriptor with (self, name), binds another descriptor with __get__(self, type(self)) and calls the result with (name,), propagating a binding exception, and calls anything else with (name,)."
    "typeobject.c:11065-11088"
    ``CallAttributeExact ``callAttributeExact_proven,
  p "typeobj-getattr-hook-exact" ty ["_Py_slot_tp_getattr_hook"]
    "Without __getattr__ the hook calls __getattribute__; with __getattr__ and object's __getattribute__ it runs the generic lookup and calls __getattr__ only when the name is missing; with an overriding __getattribute__ it calls __getattr__ only after an AttributeError."
    "typeobject.c:11090-11139"
    ``GetattrHookExact ``getattrHookExact_proven,
  p "typeobj-getattr-hook-generic-test" ty ["_Py_slot_tp_getattr_hook"]
    "The hook takes the generic path when __getattribute__ is not found or is exactly a wrapper_descriptor wrapping PyObject_GenericGetAttr: for a wrapper descriptor, iff its slotdef fills tp_getattro and its function is object's, so object.__repr__, object.__setattr__ and type.__getattribute__ go through call_attribute."
    "typeobject.c:11116-11119"
    ``GenericGetattributeExact ``genericGetattributeExact_proven,
  p "typeobj-do-super-lookup-exact" ty ["do_super_lookup"]
    "do_super_lookup: when unbound or when nothing follows su_type in the MRO, the generic lookup runs on su, or for a NULL su on a new super(su_type, su_obj) made by calling super; a found method descriptor is returned unbound with *method = 1 when method is asked for; otherwise a plain value is returned and a descriptor bound with obj = NULL for a class-bound super and su_obj otherwise."
    "typeobject.c:12741-12790"
    ``DoSuperLookupExact ``doSuperLookupExact_proven,
  p "typeobj-py-super-lookup-exact" ty ["_PySuper_Lookup"]
    "_PySuper_Lookup (LOAD_SUPER_ATTR_ATTR, LOAD_SUPER_ATTR_METHOD) runs supercheck, its exception propagating, then do_super_lookup with a NULL su and the type supercheck gave."
    "typeobject.c:12874-12883"
    ``PySuperLookupExact ``pySuperLookupExact_proven,
  p "typeobj-super-getattro-exact" ty ["super_getattro"]
    "super_getattro sends __class__ to the generic lookup on the super object and every other name to do_super_lookup with the object's fields."
    "typeobject.c:12792-12805"
    ``SuperGetattroExact ``superGetattroExact_proven,
  p "typeobj-supercheck-exact" ty ["supercheck"]
    "supercheck accepts a subclass class, then an instance of a subclass, then a proxy whose __class__ is a different subclass (propagating the lookup's exception), and otherwise raises the exact TypeError naming 'type' or 'instance of'."
    "typeobject.c:12807-12871"
    ``SupercheckExact ``supercheckExact_proven,
  p "typeobj-type-getattro-exact" ty ["_Py_type_getattro_stackref", "_Py_type_getattro_impl"]
    "type.__getattribute__: a metaclass data descriptor wins; then the class's MRO, bound by __get__(None, C) or returned as it is; then a metaclass non-data descriptor bound by __get__(C, M) or a plain metaclass attribute; then nothing with suppress or the exact AttributeError."
    "typeobject.c:6591-6738"
    ``TypeGetattroExact ``typeGetattroExact_proven,
  p "typeobj-type-ready-set-hash-exact" ty ["type_ready_set_hash"]
    "type_ready_set_hash leaves a type with tp_hash, or with __hash__ in its dict, alone, and otherwise sets __hash__ = None and tp_hash = PyObject_HashNotImplemented, changing nothing else."
    "typeobject.c:9428-9449"
    ``TypeReadySetHashExact ``typeReadySetHashExact_proven,
  p "typeobj-getstate-default-exact" ty ["object_getstate_default"]
    "For an instance: with required, a variable-size type, then an oversized basicsize, raise the exact 'cannot pickle' TypeErrors; the state is None or the __dict__; slot names come from _PyType_GetSlotNames (exceptions propagate); with no slot names the state is returned, otherwise each name in turn is read with PyObject_GetOptionalAttr (a non-str name raising 'attribute name must be string, not '%.200s'', an exception propagating, a missing attribute skipped) and a found value stored under the name object by PyDict_SetItem, a resized __slotnames__ raising the RuntimeError, and the result is the state, or (state, slots) when any was set; with getters that leave __slotnames__'s length alone the loop is the rounds 0..n-1 in order, the first exception ending it."
    "typeobject.c:7979-8101"
    ``GetstateDefaultAll ``getstateDefaultAll_proven
    (notes := "Since the dict model carries its index table (review e24299de), the store round states the slots dict it starts from as fresh from PyDict_New (Py_EMPTY_KEYS, typeobject.c:8035), and its result as insert_to_emptydict's table."),
  -- metaclass
  p "typeobj-metaclass-winner" ty ["_PyType_CalculateMetaclass"]
    "Under a reflexive transitive subtype order, the winner is a subclass of the given metaclass and of the metaclass of every base."
    "typeobject.c:4211 (most derived metatype); SubtypeOrder holds for C3 hierarchies"
    ``MetaclassWinner ``metaclassWinner_proven,
  p "typeobj-metaclass-conflict" ty ["_PyType_CalculateMetaclass"]
    "A metaclass conflict means two metaclasses, neither a subclass of the other."
    "typeobject.c:4238"
    ``MetaclassConflictReal ``metaclassConflictReal_proven,
  -- hash and classes
  p "typeobj-hash-none-eq" ty ["type_ready_set_hash"]
    "A class with no tp_hash and no __hash__ in its dict gets __hash__ = None and tp_hash = PyObject_HashNotImplemented."
    "typeobject.c:9423-9427"
    ``HashNoneWhenEqDefined ``hashNoneWhenEqDefined_proven,
  p "typeobj-overrides-hash" ty []
    "A class dict with __eq__ or __hash__ blocks the joint inheritance of tp_richcompare and tp_hash."
    "typeobject.c:9015-9028"
    ``OverridesHashBlocksInherit ``overridesHashBlocksInherit_proven,
  p "typeobj-dunder-name" ty []
    "is_dunder_name accepts only names longer than 4 starting with two underscores."
    "typeobject.c:6252"
    ``IsDunderNameShape ``isDunderNameShape_proven,
  p "typeobj-mangle-dunders" ty []
    "_Py_Mangle leaves a __slots__ name unchanged unless it starts with __ and does not end with __."
    "language reference, private name mangling"
    ``MangleKeepsDunders ``mangleKeepsDunders_proven,
  p "typeobj-slots-must-be-str" ty []
    "A non-string __slots__ item raises TypeError with the message of :3870."
    "typeobject.c:4160-4164"
    ``SlotNotesIdentifier ``slotNotesIdentifier_proven,
  -- attribute lookup
  p "typeobj-lookup-first-in-mro" ty ["find_name_in_mro", "_PyType_Lookup"]
    "The type lookup of a name returns the value in the first class of the MRO whose dict has it."
    "docs: Customizing attribute access; typeobject.c:6224-6239"
    ``TypeLookupFirstInMro ``typeLookupFirstInMro_proven,
  p "typeobj-getattr-data-descr" ob ["_PyObject_GenericGetAttrWithDict"]
    "If the MRO provides a data descriptor, generic getattr calls its __get__ and never reads the instance dict, for every instance dict and __get__."
    "docs: Invoking Descriptors"
    ``GenericGetattrDataDescriptorFirst ``genericGetattrDataDescriptorFirst_proven,
  p "typeobj-getattr-instance-dict" ob ["_PyObject_GenericGetAttrWithDict", "_PyObject_GetDictPtr"]
    "With no data descriptor, a name in the instance dict is returned, with no __get__ call."
    "docs: Invoking Descriptors"
    ``GenericGetattrInstanceDictNext ``genericGetattrInstanceDictNext_proven,
  p "typeobj-inst-dict-get-exact" ob
    ["_PyObject_GetDictPtr", "_PyObject_GenericGetAttrWithDict"]
    "The dict the generic lookup reads: none when type(v)'s tp_dictoffset is 0 or v has no heap cell; an ordinary object's own dict (managed or at tp_dictoffset), looked up for the name, nothing before it exists; for a type object, a heap type's own tp_dict (not its bases') and nothing for a static builtin type, whose tp_dict field set_tp_dict leaves NULL."
    "object.c:1574-1623, 1935-1971; typeobject.c:569-580, 7384"
    ``InstDictGetExact ``instDictGetExact_proven,
  p "typeobj-getattr-nondata-descr" ob ["_PyObject_GenericGetAttrWithDict"]
    "With no data descriptor and nothing in the instance dict, a non-data descriptor is bound."
    "docs: Invoking Descriptors"
    ``GenericGetattrNonDataDescriptor ``genericGetattrNonDataDescriptor_proven,
  p "typeobj-getattr-class-attr" ob ["_PyObject_GenericGetAttrWithDict"]
    "A plain class attribute is returned unchanged when the instance dict lacks the name."
    "docs: Invoking Descriptors"
    ``GenericGetattrPlainClassAttr ``genericGetattrPlainClassAttr_proven,
  p "typeobj-getattr-suppress" ob ["_PyObject_GenericGetAttrWithDict"]
    "With suppress set, a missing name returns NULL with no exception."
    "object.c:1997-2003"
    ``GenericGetattrMissingSuppressed ``genericGetattrMissingSuppressed_proven,
  p "typeobj-type-getattro-meta-data" ty ["_Py_type_getattro_impl", "_Py_type_getattro_stackref"]
    "A data descriptor on the metaclass wins over the class's own attributes."
    "docs: Invoking Descriptors; typeobject.c:6660"
    ``TypeGetattroMetaDataDescriptorFirst ``typeGetattroMetaDataDescriptorFirst_proven,
  p "typeobj-type-getattro-class-attr" ty ["_Py_type_getattro_impl", "_Py_type_getattro_stackref"]
    "Without a metaclass data descriptor, the class's own attribute is bound with obj = NULL."
    "typeobject.c:6672-6695"
    ``TypeGetattroClassAttrNext ``typeGetattroClassAttrNext_proven,
  p "typeobj-setattr-descr" ob []
    "If the type has a descriptor with tp_descr_set, generic setattr calls it, for every instance dict state."
    "docs: Invoking Descriptors"
    ``GenericSetattrDescriptorFirst ``genericSetattrDescriptorFirst_proven,
  -- comparison
  p "typeobj-swapped-op" ob []
    "_Py_SwappedOp is an involution."
    "object.c:1039"
    ``SwappedInvolution ``swappedInvolution_proven,
  p "typeobj-richcomparebool-identity" ob ["PyObject_RichCompareBool"]
    "For every object, PyObject_RichCompareBool(x, x, ==) is true and (x, x, !=) false, with no user code run and the world unchanged."
    "object.c:1127-1134 (Guarantees that identity implies equality)"
    ``RichCompareBoolIdentity ``richCompareBoolIdentity_proven,
  p "typeobj-container-reflexive" "Objects/listobject.c" ["list_richcompare_impl", "tuple_richcompare"]
    "For every list of values, whatever their __eq__, xs == xs, not xs != xs, xs <= xs and not xs < xs, with no user code run."
    "docs: Comparisons (identity implies equality for container items)"
    ``ContainerEqReflexive ``containerEqReflexive_proven,
  p "typeobj-contains-identity" ab ["PySequence_Contains"]
    "A list or tuple membership test that returns False proves no item is identical to x."
    "docs: Membership test operations"
    ``ContainsIdentity ``containsIdentity_proven,
  p "typeobj-richcompare-subclass-first" ob ["do_richcompare", "PyObject_RichCompare"]
    "When type(u) is a proper subclass of type(v), the reflected comparison runs first and a non-NotImplemented result is final."
    "docs: Basic customization, __lt__ family; object.c:1055-1063"
    ``RichcompareSubclassFirst ``richcompareSubclassFirst_proven,
  p "typeobj-richcompare-left-first" ob ["do_richcompare"]
    "Otherwise the left operand's slot runs first and a non-NotImplemented result is final."
    "object.c:1064-1069"
    ``RichcompareLeftFirst ``richcompareLeftFirst_proven,
  p "typeobj-richcompare-defaults" ob ["do_richcompare", "object_richcompare", "_Py_BaseObject_RichCompare"]
    "For distinct objects of one type with object_richcompare, == is False and ordering raises the exact TypeError."
    "object.c:1076-1092"
    ``RichcompareDefaults ``richcompareDefaults_proven,
  p "typeobj-object-ne" ty ["object_richcompare"]
    "object.__ne__ negates the truth of tp_richcompare(==) unless that is NotImplemented."
    "typeobject.c:7591-7592"
    ``ObjectNeInvertsEq ``objectNeInvertsEq_proven,
  -- truth
  p "typeobj-istrue-singletons" ob []
    "True, False and None answer without any slot."
    "object.c:2063-2068"
    ``IsTrueSingletons ``isTrueSingletons_proven,
  p "typeobj-istrue-default" ob ["PyObject_IsTrue"]
    "An object with no nb_bool, mp_length and sq_length is true, with no user code run."
    "docs: Truth Value Testing"
    ``IsTrueDefaultTrue ``isTrueDefaultTrue_proven,
  p "typeobj-istrue-len" ob ["PyObject_IsTrue"]
    "With no nb_bool, truth is mp_length(x) > 0."
    "docs: Truth Value Testing"
    ``IsTrueLengthFallback ``isTrueLengthFallback_proven,
  p "typeobj-nb-bool-type" ty ["slot_nb_bool"]
    "A __bool__ returning a non-bool raises the exact TypeError."
    "typeobject.c:10936-10940"
    ``NbBoolMustReturnBool ``nbBoolMustReturnBool_proven,
  -- hash
  p "typeobj-slot-hash-not-minus-one" ty ["slot_tp_hash", "maybe_call_special_no_args"]
    "slot_tp_hash never returns -1, for every __hash__."
    "typeobject.c:11034 (-1 is reserved for errors)"
    ``SlotHashNotMinusOne ``slotHashNotMinusOne_proven,
  p "typeobj-slot-hash-range" ty ["slot_tp_hash"]
    "__hash__ results in Py_ssize_t range other than -1 are preserved."
    "typeobject.c:11021-11025"
    ``SlotHashPreservesRange ``slotHashPreservesRange_proven,
  p "typeobj-slot-hash-non-int" ty ["slot_tp_hash"]
    "A non-int __hash__ result raises the exact TypeError."
    "typeobject.c:11017"
    ``SlotHashNonInt ``slotHashNonInt_proven,
  p "typeobj-slot-hash-none" ty ["slot_tp_hash"]
    "__hash__ = None raises unhashable type."
    "docs: object.__hash__"
    ``SlotHashNoneUnhashable ``slotHashNoneUnhashable_proven,
  -- operators
  p "typeobj-binop-same-type" ab ["binary_op1"]
    "For operands of one type, a NotImplemented from the left slot is the result: the reflected method never runs."
    "docs: Emulating numeric types, note on identical types"
    ``BinaryOp1SameType ``binaryOp1SameType_proven,
  p "typeobj-binop-subclass-priority" ab ["binary_op1"]
    "If type(u) is a proper subclass of type(v) with a different slot, that slot runs first; a non-NotImplemented answer is final."
    "docs: Emulating numeric types, note on subclasses; abstract.c:957"
    ``BinaryOp1SubclassPriority ``binaryOp1SubclassPriority_proven,
  p "typeobj-binop-subclass-then-left" ab ["binary_op1"]
    "After the subclass slot says NotImplemented, only the left slot runs."
    "abstract.c:961-970"
    ``BinaryOp1SubclassThenLeft ``binaryOp1SubclassThenLeft_proven,
  p "typeobj-binop-left-then-right" ab ["binary_op1"]
    "For unrelated types the left slot runs, then the right."
    "abstract.c:919-927"
    ``BinaryOp1LeftThenRight ``binaryOp1LeftThenRight_proven,
  p "typeobj-binop-shared-slot" ab ["binary_op1"]
    "Operands sharing a slot function get one call."
    "abstract.c:947"
    ``BinaryOp1SharedSlotOnce ``binaryOp1SharedSlotOnce_proven,
  p "typeobj-binop-no-notimpl" ab ["binary_op", "binop_type_error"]
    "binary_op never returns NotImplemented."
    "invariant: NotImplemented is internal to the dispatch"
    ``BinaryOpNeverNotImplemented ``binaryOpNeverNotImplemented_proven,
  p "typeobj-add-concat" ab ["PyNumber_Add"]
    "sq_concat runs only after the number slots answered NotImplemented, and only for the left operand."
    "abstract.c:1128-1143"
    ``NumberAddConcatFallback ``numberAddConcatFallback_proven,
  p "typeobj-seq-repeat-index" ab []
    "A repeat count without __index__ raises the exact TypeError."
    "abstract.c:1157"
    ``SequenceRepeatNeedsIndex ``sequenceRepeatNeedsIndex_proven,
  p "typeobj-multiply-both-sides" ab ["PyNumber_Multiply"]
    "x * seq repeats seq by x when x has no sq_repeat."
    "abstract.c:1176-1178"
    ``NumberMultiplyBothSides ``numberMultiplyBothSides_proven,
  { id := "typeobj-imul-matches-mul", pyFile := ab, pyFns := ["PyNumber_InPlaceMultiply", "binary_iop1"]
    statement := "x *= seq takes the same sequence fallback as x * seq when x has no repeat slot."
    source := "the twin PyNumber_Multiply, abstract.c:1176, and the comment at abstract.c:1337-1339",
    status := .refuted, prop := ``InPlaceMultiplyMatchesMultiply,
    thm := some ``inPlaceMultiplyMatchesMultiply_refuted, bug := some "typeobj-imul-sequence-fallback" },
  -- conversions
  p "typeobj-index-identity" ab ["_PyNumber_Index"]
    "_PyNumber_Index of an int returns it without running __index__."
    "abstract.c:1406"
    ``IndexOfIntIdentity ``indexOfIntIdentity_proven,
  p "typeobj-index-required" ab ["_PyNumber_Index"]
    "Without __index__ the exact TypeError is raised."
    "abstract.c:1409-1413"
    ``IndexRequiresDunder ``indexRequiresDunder_proven,
  p "typeobj-index-result-int" ab ["_PyNumber_Index", "slot_nb_index"]
    "Whatever __index__ returns, _PyNumber_Index returns an int or raises."
    "abstract.c:1422-1427"
    ``IndexResultIsInt ``indexResultIsInt_proven,
  p "typeobj-as-ssize-clips" ab ["PyNumber_AsSsize_t"]
    "With err = NULL the result is the value clipped to Py_ssize_t range by sign."
    "abstract.c:1485-1494"
    ``AsSsizeClips ``asSsizeClips_proven,
  p "typeobj-len-range" ty ["slot_sq_length"]
    "For every __len__, slot_sq_length returns a value in [0, PY_SSIZE_T_MAX] or raises."
    "docs: object.__len__; typeobject.c:10734-10742"
    ``SlotLenInRange ``slotLenInRange_proven,
  p "typeobj-seq-getitem-negative" ab ["PySequence_GetItem"]
    "A negative index gets len(s) added once before sq_item."
    "abstract.c:1840-1849"
    ``SequenceGetItemNegativeIndex ``sequenceGetItemNegativeIndex_proven,
  p "typeobj-getitem-mapping-first" ab ["PyObject_GetItem"]
    "mp_subscript takes precedence over sq_item."
    "abstract.c:159-164"
    ``GetItemMappingFirst ``getItemMappingFirst_proven,
  p "typeobj-class-getitem" ab ["PyObject_GetItem"]
    "On a class without __getitem__ on its metaclass, C[k] calls C.__class_getitem__(k)."
    "docs: Emulating generic types"
    ``ClassGetitemFallback ``classGetitemFallback_proven,
  -- iteration
  p "typeobj-iter-checks" ab ["PyObject_GetIter"]
    "An __iter__ result that is not an iterator raises the exact TypeError."
    "abstract.c:2819-2825"
    ``GetIterChecksResult ``getIterChecksResult_proven,
  p "typeobj-iter-seq-fallback" ab ["PyObject_GetIter"]
    "A sequence with no tp_iter iterates through a seqiterobject."
    "abstract.c:2812-2814"
    ``GetIterSequenceFallback ``getIterSequenceFallback_proven,
  p "typeobj-iter-none" ty ["slot_tp_iter"]
    "__iter__ = None disables the __getitem__ fallback, and __getitem__ is not even looked up."
    "docs: object.__iter__, None blocks fallback; typeobject.c:11208"
    ``IterNoneNotIterable ``iterNoneNotIterable_proven,
  p "typeobj-seqiter-sticky" "Objects/iterobject.c" ["iter_iternext"]
    "An exhausted seqiterobject stays exhausted."
    "iterator protocol, docs: Iterator Types"
    ``SeqIterExhaustionSticky ``seqIterExhaustionSticky_proven,
  p "typeobj-contains-slot" ab []
    "x in y uses sq_contains when present."
    "abstract.c:2234"
    ``ContainsUsesSlot ``containsUsesSlot_proven,
  p "typeobj-contains-none" ty ["slot_sq_contains"]
    "__contains__ = None raises instead of falling back to iteration."
    "docs: object.__contains__; typeobject.c:10796"
    ``ContainsNoneNotContainer ``containsNoneNotContainer_proven,
  p "typeobj-itersearch-identity" ab ["_PySequence_IterSearch"]
    "An item identical to the searched object is found, whatever its __eq__."
    "abstract.c:2166"
    ``IterSearchIdentity ``iterSearchIdentity_proven,
  -- isinstance
  p "typeobj-isinstance-exact" ab ["object_recursive_isinstance"]
    "isinstance(x, type(x)) is true with no __instancecheck__ lookup."
    "abstract.c:2634-2637"
    ``IsinstanceExactType ``isinstanceExactType_proven,
  p "typeobj-isinstance-checker" ab ["object_recursive_isinstance"]
    "On a non-class second argument with __instancecheck__, the result is the truth of its call."
    "docs: Customizing instance and subclass checks"
    ``IsinstanceUsesChecker ``isinstanceUsesChecker_proven,
  p "typeobj-object-isinstance" ab ["object_isinstance"]
    "A real subtype answers true without reading __class__."
    "abstract.c:2600-2602"
    ``ObjectIsinstanceSubtype ``objectIsinstanceSubtype_proven,
  p "typeobj-issubclass-mro" ab ["recursive_issubclass"]
    "issubclass on classes is membership in the MRO."
    "abstract.c:2707-2709"
    ``RecursiveIssubclassMro ``recursiveIssubclassMro_proven,
  -- instance creation
  p "typeobj-excess-args" ty []
    "excess_args is false exactly when no argument was passed."
    "typeobject.c:7435"
    ``ExcessArgsIffAny ``excessArgsIffAny_proven,
  p "typeobj-object-new-init-table" ty ["object_new", "object_init", "excess_args"]
    "The table of excess-argument errors: overriding neither, __new__ only, or __init__ only gives the three behaviours of the comment before excess_args."
    "typeobject.c:7400-7440"
    ``ObjectNewInitTable ``objectNewInitTable_proven,
  p "typeobj-type-one-arg" ty []
    "type(x) returns the type of x with no __new__ call."
    "typeobject.c:2486-2494"
    ``TypeCallOneArg ``typeCallOneArg_proven,
  p "typeobj-init-skipped" ty ["type_call"]
    "__init__ is skipped when __new__ returns something that is not an instance of the class."
    "docs: object.__new__"
    ``TypeCallSkipsInit ``typeCallSkipsInit_proven,
  p "typeobj-init-result-type" ty ["type_call"]
    "tp_init comes from the type of the result of __new__."
    "typeobject.c:2522-2524"
    ``TypeCallInitsResultType ``typeCallInitsResultType_proven,
  p "typeobj-init-returns-none" ty ["slot_tp_init"]
    "A non-None __init__ result raises the exact TypeError."
    "docs: object.__init__"
    ``InitMustReturnNone ``initMustReturnNone_proven,
  -- binding
  p "typeobj-function-binding" "Objects/funcobject.c" []
    "A function binds from an instance and returns itself from the class."
    "docs: Functions and methods (descriptor howto)"
    ``FunctionBinding ``functionBinding_proven,
  p "typeobj-bound-method-self" "Objects/classobject.c" []
    "Calling a bound method calls the function with self prepended."
    "docs: Instance methods"
    ``BoundMethodPrependsSelf ``boundMethodPrependsSelf_proven,
  p "typeobj-classmethod-staticmethod" "Objects/funcobject.c" []
    "classmethod binds the class from class or instance; staticmethod returns the callable."
    "docs: Static Methods, Class Methods"
    ``ClassStaticBinding ``classStaticBinding_proven,
  p "typeobj-property-get" "Objects/descrobject.c" ["property_descr_get"]
    "A property from the class is itself, from an instance it calls fget."
    "docs: property"
    ``PropertyGet ``propertyGet_proven,
  { id := "typeobj-property-copy-doc", pyFile := "Objects/descrobject.c",
    pyFns := ["property_copy"]
    statement := "p.setter(f) keeps an explicit docstring of p, for property and its subclasses."
    source := "the twin behaviour of exact property; docs: property", status := .refuted,
    prop := ``PropertyCopyKeepsDoc, thm := some ``propertyCopyKeepsDoc_refuted,
    bug := some "typeobj-property-subclass-doc-lost" },
  { id := "typeobj-too-many-positional-bound", pyFile := "Python/ceval.c",
    pyFns := ["too_many_positional"]
    statement := "The minimum in the too-many-arguments message is not negative."
    source := "invariant", status := .refuted,
    prop := ``TooManyPositionalBound, thm := some ``tooManyPositionalBound_refuted,
    bug := some "typeobj-too-many-positional-negative-bound" },
  p "typeobj-special-lookup-type-only" ty []
    "If no class in the MRO has a special method, it is not found, even with the name in the instance dict."
    "docs: Special method lookup"
    ``SpecialLookupIgnoresInstance ``specialLookupIgnoresInstance_proven,
  p "typeobj-lookup-method-unbound" ty []
    "A method descriptor found on the type stays unbound and is called with self first."
    "typeobject.c:3050-3053"
    ``LookupMethodDescriptorUnbound ``lookupMethodDescriptorUnbound_proven,
  p "typeobj-missing-method" ty []
    "A missing method raises AttributeError(name) through lookup_method and gives NotImplemented through vectorcall_maybe."
    "typeobject.c:3043-3045, :3190"
    ``MissingMethodOutcomes ``missingMethodOutcomes_proven,
  p "typeobj-maybe-call-none" ty []
    "A special method set to None reads as defined-None for callers that pass attr_is_none."
    "typeobject.c:3213-3217"
    ``MaybeCallNone ``maybeCallNone_proven,
  p "typeobj-getattr-hook-found" ty ["_Py_slot_tp_getattr_hook"]
    "__getattr__ does not run when the default lookup finds the name."
    "docs: object.__getattr__"
    ``GetattrHookNotCalledWhenFound ``getattrHookNotCalledWhenFound_proven,
  p "typeobj-getattr-hook-missing" ty ["_Py_slot_tp_getattr_hook"]
    "__getattr__ runs, with the name, when the default lookup misses."
    "docs: object.__getattr__"
    ``GetattrHookCalledWhenMissing ``getattrHookCalledWhenMissing_proven,
  p "typeobj-getattribute-fallback" ty ["_Py_slot_tp_getattr_hook", "call_attribute"]
    "A __getattribute__ raising AttributeError falls back to __getattr__; any other exception propagates."
    "docs: object.__getattribute__"
    ``GetattributeAttributeErrorFallback ``getattributeAttributeErrorFallback_proven,
  p "typeobj-no-hook-dispatch" ty ["_Py_slot_tp_getattr_hook"]
    "With no __getattr__ the hook behaves as the plain dispatcher."
    "typeobject.c:11102-11108"
    ``NoHookSimpleDispatch ``noHookSimpleDispatch_proven,
  p "typeobj-optional-attr-agrees" ob ["_PyObject_GenericGetAttrWithDict"]
    "On a found attribute the suppressing and raising generic lookups return the same value and the same state."
    "fast path vs raising path, object.c:1405-1414, :1888-2008"
    ``OptionalAttrAgrees ``optionalAttrAgrees_proven,
  p "typeobj-slot-setattr" ty []
    "Assignment goes to __setattr__, deletion to __delattr__."
    "typeobject.c:11149-11155"
    ``SlotSetattrDispatch ``slotSetattrDispatch_proven,
  p "typeobj-slot-descr-set" ty []
    "Assignment goes to __set__, deletion to __delete__."
    "typeobject.c:11266-11272"
    ``SlotDescrSetDispatch ``slotDescrSetDispatch_proven,
  p "typeobj-slot-descr-get" ty []
    "__get__ receives None for a missing instance; a descriptor whose __get__ is gone returns itself."
    "typeobject.c:11231"
    ``SlotDescrGetArgs ``slotDescrGetArgs_proven,
  p "typeobj-slot-richcompare" ty []
    "A missing comparison method answers NotImplemented."
    "typeobject.c:11175-11180"
    ``SlotRichcompareMissing ``slotRichcompareMissing_proven,
  p "typeobj-slot-new" ty []
    "__new__ is found with getattr on the class and called with the class first."
    "typeobject.c:11297"
    ``SlotNewPrependsType ``slotNewPrependsType_proven,
  p "typeobj-slot1bin-same-type" ty []
    "Same operand types: NotImplemented from __op__ is final, __rop__ does not run."
    "typeobject.c:10703-10705"
    ``Slot1BinSameType ``slot1BinSameType_proven,
  p "typeobj-method-is-overloaded" ty ["method_is_overloaded"]
    "A right type lacking the name is not overloaded; having it while the left lacks it is."
    "typeobject.c:10651-10664"
    ``MethodIsOverloadedTable ``methodIsOverloadedTable_proven,
  p "typeobj-wrap-binary" ty ["wrap_binaryfunc_l", "wrap_binaryfunc_r"]
    "x.__op__(y) calls the slot with (x, y) and x.__rop__(y) with (y, x)."
    "typeobject.c:9996-10018"
    ``WrapBinarySwaps ``wrapBinarySwaps_proven,
  p "typeobj-wrap-arity" ty []
    "A zero-argument wrapper called with arguments raises the exact TypeError."
    "typeobject.c:9921-9923"
    ``WrapperArityChecked ``wrapperArityChecked_proven,
  p "typeobj-wrap-keywords" "Objects/descrobject.c" []
    "Wrappers other than __call__ and __init__ refuse keywords."
    "descrobject.c:526-531"
    ``WrapperRejectsKeywords ``wrapperRejectsKeywords_proven,
  p "typeobj-attr-string-forms" ob []
    "The C string forms equal the object-name forms."
    "object.c:1174-1232"
    ``AttrStringForms ``attrStringForms_proven,
  p "typeobj-hasattr" ob []
    "hasattr is whether PyObject_GetOptionalAttr found the name."
    "object.c:1417-1437"
    ``HasAttrIffOptional ``hasAttrIffOptional_proven,
  p "typeobj-not" ob []
    "PyObject_Not negates PyObject_IsTrue."
    "object.c:2088"
    ``NotNegates ``notNegates_proven,
  p "typeobj-callable" ob []
    "Calling an object whose type has no tp_call raises the exact TypeError."
    "call.c:196"
    ``CallableCheck ``callableCheck_proven,
  p "typeobj-py-is" ob []
    "Py_Is is reflexive."
    "object.c:3275"
    ``IsReflexive ``isReflexive_proven,
  p "typeobj-seq-concat" ab []
    "A non-sequence without sq_concat cannot be concatenated."
    "abstract.c:1728-1734"
    ``SequenceConcatFallback ``sequenceConcatFallback_proven,
  p "typeobj-seq-repeat" ab []
    "A non-sequence without sq_repeat cannot be repeated."
    "abstract.c:1754-1765"
    ``SequenceRepeatFallback ``sequenceRepeatFallback_proven,
  p "typeobj-seq-iconcat" ab []
    "sq_inplace_concat takes precedence."
    "abstract.c:1776"
    ``SequenceInPlaceConcatOrder ``sequenceInPlaceConcatOrder_proven,
  p "typeobj-mapping-optional" ab []
    "KeyError from __getitem__ reads as absent."
    "abstract.c:213-222"
    ``MappingOptionalItem ``mappingOptionalItem_proven,
  p "typeobj-call-object" ca []
    "NULL args call with no arguments; a tuple is unpacked."
    "call.c:460"
    ``CallObjectArgs ``callObjectArgs_proven,
  p "typeobj-call-family" ca []
    "The call helpers reduce to PyObject_Call."
    "call.c:102, :386, :478"
    ``CallFamily ``callFamily_proven,
  p "typeobj-vectorcall-nargs" ca ["PyVectorcall_NARGS"]
    "PyVectorcall_NARGS clears PY_VECTORCALL_ARGUMENTS_OFFSET and keeps the count."
    "call.c:1105"
    ``VectorcallNargs ``vectorcallNargs_proven,
  p "typeobj-best-base" ty ["find_best_base"]
    "Under the subtype order, best_base returns one of the bases, whose solid base is a subclass of every base's solid base."
    "typeobject.c:3743-3744"
    ``BestBaseMostDerived ``bestBaseMostDerived_proven,
  p "typeobj-best-base-final" ty ["find_best_base"]
    "A base without Py_TPFLAGS_BASETYPE is refused."
    "typeobject.c:3771"
    ``BestBaseRefusesFinal ``bestBaseRefusesFinal_proven,
  p "typeobj-no-slots-dict-weak" ty []
    "Without __slots__ a class adds a dict and a weakref unless its base provides them."
    "docs: __slots__"
    ``NoSlotsAddsDictWeak ``noSlotsAddsDictWeak_proven,
  p "typeobj-slots-string" ty []
    "A string __slots__ is one name."
    "docs: __slots__"
    ``SlotsStringIsOneName ``slotsStringIsOneName_proven,
  p "typeobj-slots-dict-twice" ty []
    "__dict__ twice in __slots__ raises the exact TypeError."
    "typeobject.c:4283"
    ``SlotDictTwiceRejected ``slotDictTwiceRejected_proven,
  p "typeobj-wrap-new-function" ty ["type_new_staticmethod", "type_new_classmethod"]
    "Only plain functions are wrapped."
    "typeobject.c:4638, :4665"
    ``WrapInDictOnlyFunctions ``wrapInDictOnlyFunctions_proven,
  p "typeobj-ready-new" ty []
    "An existing tp_new is kept."
    "typeobject.c:9495-9511"
    ``TypeReadyNewInherited ``typeReadyNewInherited_proven,
  p "typeobj-update-slot-cleared" ty ["update_one_slot", "fixup_slot_dispatchers", "update_slots_callback", "slotptr"]
    "If no special method of a slot exists in the MRO, the slot becomes NULL (except tp_iternext)."
    "typeobject.c:11964-11968"
    ``UpdateSlotCleared ``updateSlotCleared_proven,
  p "typeobj-update-hash-none" ty ["update_one_slot"]
    "__hash__ = None anywhere first in the MRO makes tp_hash PyObject_HashNotImplemented."
    "typeobject.c:12113-12118"
    ``UpdateHashNone ``updateHashNone_proven,
  p "typeobj-subtype-mro" ty []
    "For a finished class, subtyping is membership in the MRO."
    "typeobject.c:2947-2959"
    ``SubtypeIsMroMember ``subtypeIsMroMember_proven,
  p "typeobj-set-class-checks" ty ["object_set_class"]
    "Deleting __class__ and assigning a non-class raise the exact TypeErrors."
    "typeobject.c:7859-7869"
    ``SetClassChecks ``setClassChecks_proven,
  p "typeobj-set-class-immutable" ty ["object_set_class_world_stopped"]
    "__class__ assignment to or from an immutable type is refused."
    "typeobject.c:7809-7817"
    ``SetClassImmutable ``setClassImmutable_proven,
  p "typeobj-object-format" ty ["object___format___impl"]
    "A non-empty spec raises; the empty spec is str(self)."
    "typeobject.c:8506-8512"
    ``ObjectFormatSpec ``objectFormatSpec_proven,
  p "typeobj-type-init" ty []
    "type.__init__ takes one or three arguments."
    "typeobject.c:4187"
    ``TypeInitArity ``typeInitArity_proven,
  p "typeobj-type-two-args" ty []
    "type() with two arguments is refused."
    "typeobject.c:2499"
    ``TypeCallTwoArgs ``typeCallTwoArgs_proven,
  p "typeobj-new-wrapper" ty []
    "X.__new__ needs a type as first argument."
    "typeobject.c:10513"
    ``NewWrapperChecks ``newWrapperChecks_proven,
  p "typeobj-descr-check" "Objects/descrobject.c" []
    "A descriptor of C refuses an object that is not a C."
    "descrobject.c:80-91"
    ``DescrCheckRefuses ``descrCheckRefuses_proven,
  p "typeobj-descr-from-class" "Objects/descrobject.c" []
    "From the class a descriptor is itself."
    "descrobject.c:141, :166, :187, :207"
    ``DescriptorFromClass ``descriptorFromClass_proven,
  p "typeobj-slot-member-unset" "Objects/descrobject.c" []
    "An unset __slots__ member raises AttributeError."
    "docs: __slots__"
    ``SlotMemberUnset ``slotMemberUnset_proven,
  p "typeobj-buffer-fill-strides" ab ["PyBuffer_FillContiguousStrides", "_IsCContiguous", "_IsFortranContiguous"]
    "Strides filled for order F are F-contiguous and those for C are C-contiguous, for every shape."
    "docs: PyBuffer_FillContiguousStrides, PyBuffer_IsContiguous"
    ``FillStridesContiguous ``fillStridesContiguous_proven,
  p "typeobj-buffer-is-contiguous" ab ["PyBuffer_IsContiguous"]
    "A view with suboffsets is not contiguous, nor is one asked about an unknown order."
    "abstract.c:531, :539"
    ``IsContiguousGuards ``isContiguousGuards_proven,
  p "typeobj-buffer-odometer-range" ab ["_Py_add_one_to_index_F", "_Py_add_one_to_index_C"]
    "The index odometer keeps every digit within the shape."
    "invariant of PyBuffer_FromContiguous and PyObject_CopyData"
    ``AddOneInRange ``addOneInRange_proven,
  p "typeobj-buffer-odometer-wrap" ab ["_Py_add_one_to_index_F"]
    "From all-maximal indices the odometer wraps to zero."
    "abstract.c:554-562"
    ``AddOneWraps ``addOneWraps_proven,
  { id := "typeobj-copydata-exact", pyFile := ab, pyFns := ["PyObject_CopyData"]
    statement := "PyObject_CopyData(dest, src): without a buffer on either side, TypeError('both destination and source must be bytes-like objects') and nothing is called. Else dest is asked for PyBUF_FULL (its error is passed on), then src for PyBUF_FULL_RO (its error is passed on, after dest is released). With both: dest.len < src.len is BufferError('destination is too small to receive data from source') with no byte changed; two buffers contiguous in the same order get src.len bytes copied from start to start and no other byte changes; else, if the index array cannot be allocated, MemoryError with no byte changed; else, for views of equal ndim, the item at each index of src's shape is afterwards at the same index of dest, by the strides of each, and every byte outside those items is unchanged. In each of these cases dest is released first, then src."
    source := "Doc/c-api/buffer.rst, PyObject_CopyData; abstract.c:679-747", status := .proven
    prop := ``BufC.CopyDataExact, thm := some ``BufC.copyDataExact_proven
    notes := "Specification by outcome and order of calls, not by the loop. Limits: the sentence on the items is for two views with shape and strides, no suboffsets, no negative dimension, whose items do not overlap (neither those of dest among themselves nor with those of src); in the contiguous case, a memcpy, the two buffers do not overlap; for a dest of another shape the walk by src's shape can leave dest, which is typeobj-copydata-bounds; dest and src are not NULL. Wrong functions refuted: behind_wrong (one item just behind dest), flat_wrong (memcpy whatever the strides), short_wrong (one item too few), nothing_wrong, release_wrong (src released first), noCheck_wrong. Test: difftest/mend3_copydata_diff.py." },
  { id := "typeobj-copydata-bounds", pyFile := ab, pyFns := ["PyObject_CopyData"]
    statement := "With dest.len >= src.len, every element copied by PyObject_CopyData lands inside dest."
    source := "invariant: no out-of-bounds write; docs: PyObject_CopyData", status := .refuted,
    prop := ``CopyDataInBounds, thm := some ``copyDataInBounds_refuted,
    bug := some "typeobj-copydata-shape-mismatch" },
  p "typeobj-repr-str-result" ob ["PyObject_Repr"]
    "repr() of an object whose __repr__ returns a non-str raises the exact TypeError."
    "object.c:791-796"
    ``ReprMustReturnStr ``reprMustReturnStr_proven,
  p "typeobj-str-result" ob ["PyObject_Str"]
    "str() of an object whose __str__ returns a non-str raises the exact TypeError."
    "object.c:833-838"
    ``StrMustReturnStr ``strMustReturnStr_proven,
  p "typeobj-str-exact" ob []
    "str(s) of an exact str returns s with no slot call."
    "object.c:806"
    ``StrExactShortcut ``strExactShortcut_proven,
  p "typeobj-hash-no-slot" ob []
    "A type with no tp_hash is unhashable."
    "object.c:1170"
    ``HashNoSlot ``hashNoSlot_proven,
  p "typeobj-long-hash" "Objects/longobject.c" ["long_hash"]
    "hash(i) is never -1 for an int."
    "object.c docs: hash values"
    ``LongHashNotMinusOne ``longHashNotMinusOne_proven,
  p "typeobj-attr-context" ob []
    "Exceptions other than AttributeError pass through unchanged."
    "object.c:1266"
    ``AttrContextOnlyAttributeError ``attrContextOnlyAttributeError_proven,
  p "typeobj-setattr-no-slot" ob []
    "A type with tp_getattro and no tp_setattro has read-only attributes."
    "object.c:1480"
    ``SetAttrNoSlot ``setAttrNoSlot_proven,
  p "typeobj-get-method" ob ["_PyObject_GetMethod"]
    "LOAD_ATTR method form: a method descriptor stays unbound unless the instance dict shadows it."
    "object.c:1657-1746"
    ``GetMethodDescriptor ``getMethodDescriptor_proven,
  p "typeobj-setdict" ty []
    "__dict__ can only be set to a dict."
    "typeobject.c:4062"
    ``SetDictRequiresDict ``setDictRequiresDict_proven,
  p "typeobj-getdict" ty []
    "__dict__ on an object without one raises."
    "dictobject.c:8067"
    ``GetDictRequiresDictPtr ``getDictRequiresDictPtr_proven,
  p "typeobj-size-order" ab ["PyObject_Size", "PyMapping_Size"]
    "len() uses sq_length, then mp_length, then raises."
    "abstract.c:57-72"
    ``ObjectSizeOrder ``objectSizeOrder_proven,
  p "typeobj-size-protocols" ab ["PyMapping_Size"]
    "PySequence_Size refuses a pure mapping and PyMapping_Size a pure sequence."
    "abstract.c:1705, :2291"
    ``SizeProtocolsDistinct ``sizeProtocolsDistinct_proven,
  p "typeobj-length-hint-default" ab ["PyObject_LengthHint"]
    "With no __len__ and no __length_hint__ the default is returned."
    "abstract.c:88-92"
    ``LengthHintDefault ``lengthHintDefault_proven,
  p "typeobj-length-hint-notimpl" ab ["PyObject_LengthHint"]
    "NotImplemented from __length_hint__ means the default."
    "abstract.c:130"
    ``LengthHintNotImplemented ``lengthHintNotImplemented_proven,
  p "typeobj-setitem-mapping" ab []
    "Item assignment and deletion prefer mp_ass_subscript."
    "abstract.c:233"
    ``SetItemMappingFirst ``setItemMappingFirst_proven,
  p "typeobj-seq-setitem-negative" ab ["PySequence_SetItem", "PySequence_DelItem"]
    "Negative indices get len(s) added before sq_ass_item."
    "abstract.c:1893-1901"
    ``SequenceSetItemNegative ``sequenceSetItemNegative_proven,
  p "typeobj-ternary-no-slots" ab []
    "pow with no slot anywhere names two types when the modulus is None."
    "abstract.c:1091-1098"
    ``TernaryNoSlots ``ternaryNoSlots_proven,
  p "typeobj-inplace-first" ab ["binary_iop1", "binary_iop", "PyNumber_InPlaceAdd"]
    "__iop__ goes first, and a non-NotImplemented result is final."
    "abstract.c:1203-1215"
    ``InPlaceFirst ``inPlaceFirst_proven,
  p "typeobj-inplace-pow" ab ["ternary_iop", "PyNumber_InPlacePower", "_PyNumber_InPlacePowerNoMod", "slot_nb_inplace_power"]
    "__ipow__ gets two arguments, whatever the third operand; its result other than NotImplemented is the answer, its exception propagates, and NotImplemented falls back to the binary ** protocol."
    "typeobject.c:10971-10975"
    ``InplacePowerTwoArgs ``inplacePowerTwoArgs_proven,
  p "typeobj-number-long" ab ["PyNumber_Long"]
    "An exact int is returned; a non-int __int__ result raises the exact TypeError."
    "abstract.c:1529-1531, :1542-1545"
    ``NumberLongChecks ``numberLongChecks_proven,
  p "typeobj-number-check" ab []
    "PyNumber_Check tests the three conversion slots, then PyComplex_Check."
    "abstract.c:912-919"
    ``NumberCheckSlots ``numberCheckSlots_proven,
  p "typeobj-iter-next-stop" ab ["PyIter_Next"]
    "StopIteration means exhausted; other exceptions propagate."
    "abstract.c:2880"
    ``IterNextStop ``iterNextStop_proven,
  p "typeobj-iter-check" ab []
    "A type with _PyObject_NextNotImplemented is not an iterator."
    "abstract.c:2853"
    ``IterCheckNotImplemented ``iterCheckNotImplemented_proven,
  p "typeobj-tuple-of-tuple" ab []
    "tuple(t) of an exact tuple does not iterate."
    "abstract.c:2005"
    ``TupleOfTuple ``tupleOfTuple_proven,
  p "typeobj-abstract-issubclass" ab ["abstract_issubclass", "abstract_get_bases"]
    "A class is a subclass of itself; a class without __bases__ of nothing else."
    "abstract.c:2546-2555"
    ``AbstractIssubclass ``abstractIssubclass_proven,
  p "typeobj-isinstance-empty-tuple" ab ["object_recursive_isinstance"]
    "isinstance(x, ()) is False."
    "docs: isinstance"
    ``IsinstanceEmptyTuple ``isinstanceEmptyTuple_proven,
  p "typeobj-wrap-next" ty []
    "NULL from the slot with no exception raises StopIteration."
    "typeobject.c:10388"
    ``WrapNextStops ``wrapNextStops_proven,
  p "typeobj-wrap-descr-get" ty []
    "__get__(None, None) is refused."
    "typeobject.c:10406"
    ``WrapDescrGetNoneNone ``wrapDescrGetNoneNone_proven,
  p "typeobj-hackcheck" ty []
    "object.__setattr__ on an instance skips the type check."
    "typeobject.c:10272"
    ``HackcheckInstances ``hackcheckInstances_proven,
  p "typeobj-getindex" ty []
    "A non-negative index passes through getindex."
    "typeobject.c:10096"
    ``GetIndexNonNegative ``getIndexNonNegative_proven,
  p "typeobj-slot-call" ty []
    "slot_tp_call is __call__ on the type."
    "typeobject.c:11044"
    ``SlotCallDispatch ``slotCallDispatch_proven,
  p "typeobj-slot-repr" ty []
    "Without __repr__ on the type the default text is used."
    "typeobject.c:10997"
    ``SlotReprDefault ``slotReprDefault_proven,
  p "typeobj-supercheck" ty ["supercheck"]
    "A subclass of type gives itself; an instance gives its type."
    "typeobject.c:12812-12818"
    ``SupercheckCases ``supercheckCases_proven,
  p "typeobj-super-get-bound" ty []
    "__get__ of a bound super object returns it."
    "typeobject.c:12891"
    ``SuperGetBound ``superGetBound_proven,
  p "typeobj-compat-reflexive" ty []
    "Assigning __class__ to the same class passes the layout test."
    "invariant"
    ``CompatibleReflexive ``compatibleReflexive_proven,
  p "typeobj-special-attr-immutable" ty []
    "Special attributes of immutable types cannot be set."
    "typeobject.c:1519"
    ``TypeDocSet ``typeDocSet_proven,
  p "typeobj-wrapper-arity0" ty []
    "Zero-argument wrappers called with arguments raise the exact TypeError."
    "typeobject.c:9921"
    ``WrapperArity0 ``wrapperArity0_proven,
  p "typeobj-wrapper-arity1" ty []
    "One-argument wrappers called with another count raise the exact TypeError."
    "typeobject.c:9921"
    ``WrapperArity1 ``wrapperArity1_proven,
  p "typeobj-wrapper-pow" ty []
    "__pow__ wrappers accept one or two arguments."
    "typeobject.c:9942"
    ``WrapperArityPow ``wrapperArityPow_proven,
  p "typeobj-wrap-init" ty []
    "__init__ through the wrapper returns None."
    "typeobject.c:10509"
    ``WrapInitReturnsNone ``wrapInitReturnsNone_proven,
  p "typeobj-wrap-len-hash" ty []
    "__len__ and __hash__ wrappers return the slot result as an int."
    "typeobject.c:9967, :10329"
    ``WrapLenHash ``wrapLenHash_proven,
  p "typeobj-wrap-richcmp" ty []
    "__eq__ and friends apply tp_richcompare with their op."
    "typeobject.c:10353-10362"
    ``WrapRichcmp ``wrapRichcmp_proven,
  p "typeobj-wrapperdescr-self" "Objects/descrobject.c" []
    "An unbound slot wrapper refuses a first argument of another class."
    "descrobject.c:554"
    ``WrapperDescrSelfChecked ``wrapperDescrSelfChecked_proven,
  p "typeobj-type-new-args" ty ["type_new"]
    "type.__new__ argument count and name type are checked with the exact messages."
    "typeobject.c:5125-5137"
    ``TypeNewArgs ``typeNewArgs_proven,
  p "typeobj-type-new-empty-bases" ty []
    "Empty bases mean (object,)."
    "typeobject.c:5050-5058"
    ``TypeNewEmptyBases ``typeNewEmptyBases_proven,
  p "typeobj-type-new-mro-entries" ty []
    "type() refuses a base with __mro_entries__."
    "typeobject.c:5066-5075"
    ``TypeNewMroEntries ``typeNewMroEntries_proven,
  p "typeobj-classcell" ty ["type_new_set_classcell", "type_new_set_classdictcell"]
    "__classcell__ must be a cell."
    "typeobject.c:4821"
    ``ClassCellChecked ``classCellChecked_proven,
  p "typeobj-type-getters" ty []
    "__bases__ and __mro__ read tp_bases and tp_mro."
    "typeobject.c:1797-1816"
    ``TypeGetters ``typeGetters_proven,
  p "typeobj-type-name-getters" ty []
    "__name__ and __qualname__ of a heap type are ht_name and ht_qualname."
    "typeobject.c:1560, :1573"
    ``TypeNameGetters ``typeNameGetters_proven,
  p "typeobj-object-get-class" ty []
    "obj.__class__ through the descriptor is type(obj)."
    "typeobject.c:7627"
    ``ObjectGetClass ``objectGetClass_proven,
  p "typeobj-type-repr" ty []
    "repr of a heap class is <class 'module.qualname'>."
    "typeobject.c:2458"
    ``TypeReprHeap ``typeReprHeap_proven,
  p "typeobj-object-str" ty []
    "object.__str__ uses tp_repr."
    "typeobject.c:7566"
    ``ObjectStrUsesRepr ``objectStrUsesRepr_proven,
  { id := "typeobj-super-bind-null-type", pyFile := ty, pyFns := ["super_descr_get"]
    statement := "Binding the object super.__new__(super) allocates never reaches supercheck with a NULL type."
    source := "invariant: pure Python does not crash the interpreter", status := .refuted,
    prop := ``SuperBindHasType, thm := some ``superBindHasType_refuted,
    bug := some "typeobj-super-uninitialized-get" },
  p "typeobj-list-extend-loop" "Objects/listobject.c" ["list_extend_iter_lock_held"]
    "For every __next__, an item is in the list before __next__ runs again, and a raising __next__ ends the loop in the world it raised in."
    "listobject.c:1338-1359"
    ``ListExtendLoopStep ``listExtendLoopStep_proven,
  p "typeobj-list-extend-self" "Objects/listobject.c" ["_list_extend", "list_inplace_concat"]
    "Extending a list with itself doubles it and runs no Python code."
    "listobject.c:1483"
    ``ListExtendSelf ``listExtendSelf_proven,
  p "typeobj-list-reserve" "Objects/listobject.c" ["list_extend_iter_lock_held"]
    "A length hint that overflows m + n is ignored; otherwise an unservable total is a MemoryError."
    "listobject.c:1317-1335"
    ``ListReserveRule ``listReserveRule_proven,
  p "typeobj-list-extend-iter-first" "Objects/listobject.c" []
    "A failing __iter__ ends the extension before the length hint runs."
    "listobject.c:1303-1310"
    ``ListExtendIterFirst ``listExtendIterFirst_proven,
  p "typeobj-list-init-clears" "Objects/listobject.c" []
    "list.__init__ empties the list before it extends it."
    "listobject.c:3554-3560"
    ``ListInitClearsFirst ``listInitClearsFirst_proven,
  p "typeobj-dict-lookup-other-hash" "Objects/dictobject.c" ["compare_generic", "dictkeys_generic_lookup"]
    "A key that is no entry and shares no entry's hash is reported absent and no comparison runs, for every __eq__."
    "dictobject.c:1082-1123, 1187-1206"
    ``DictProbeSkipsOtherHashes ``dictProbeSkipsOtherHashes_proven
    (notes := "Restated over the index table (DictTable.lean) after review e24299de found the insertion-order scan unfaithful: the hypothesis that the walk ends is now that the hash's probe sequence meets a DKIX_EMPTY slot within the model's step bound (the invariant that ends do_lookup's for (;;)), instead of a count of entries. A lookup that compared every entry, or every slot's entry, would run __eq__ and change the world."),
  p "typeobj-dict-lookup-identity" "Objects/dictobject.c" ["compare_generic", "dictkeys_generic_lookup"]
    "A key object already in the dict is found without running Python code when every slot before its own on its hash's probe sequence is DKIX_DUMMY or holds an entry that is neither the key nor of its hash."
    "dictobject.c:1082-1123, 1187"
    ``DictProbeFindsIdentical ``dictProbeFindsIdentical_proven
    (notes := "Restated over the probe order of the table; the insertion-order reading is refuted (typeobj-dict-lookup-identity-insertion-order). A lookup that scanned entries in insertion order, or compared before testing identity, would run __eq__ and fail."),
  p "typeobj-dict-lookup-compare-raises" "Objects/dictobject.c" ["compare_generic", "dictkeys_generic_lookup"]
    "When every slot before slot s on the hash's probe sequence is passed over and slot s holds an entry of the key's hash that is not the key, the lookup compares that entry with the key, and an exception from the comparison is the lookup's, with the world the comparison left, for every __eq__."
    "dictobject.c:1082-1123, 1191-1197"
    ``DictProbeFirstCompareRaises ``dictProbeFirstCompareRaises_proven
    (notes := "Pins that the comparison runs and in probe order: a lookup that tested identity only, or met the entries in insertion order, would not raise this exception."),
  { id := "typeobj-dict-lookup-identity-insertion-order", pyFile := "Objects/dictobject.c"
    pyFns := ["compare_generic", "dictkeys_generic_lookup"]
    statement := "A key object already in the dict is found without running Python code when no entry inserted before it is the key or shares its hash."
    source := "the earlier statement of typeobj-dict-lookup-identity, which read 'earlier' as insertion order"
    status := .refuted, prop := ``DictProbeFindsIdenticalInsertionOrder,
    thm := some ``dictProbeFindsIdenticalInsertionOrder_refuted,
    bug := some "typeobj-dict-lookup-probe-order"
    notes := "Model correction, not a CPython defect: d[a]=1; d[c]=3; del d[a]; d[e]=4 with a, c, e of one hash puts e in a's freed slot, before c's on the probe sequence, so c in d runs e.__eq__(c) first. The scope record bugs/typeobj-dict-lookup-probe-order.yaml reproduces it." },
  p "typeobj-reduce-newargs-validated" ty ["_PyObject_GetNewArguments"]
    "Whatever __getnewargs_ex__ returned, only a pair of a tuple and a dict is accepted, and nothing else happens."
    "typeobject.c:8164-8200"
    ``NewargsExValidated ``newargsExValidated_proven,
  p "typeobj-slotnames-typed" ty ["_PyType_GetSlotNames"]
    "For every class and Rt, a value _PyType_GetSlotNames returns is None or a list."
    "invariant: typeobject.c:8007"
    ``SlotNamesWellTyped ``slotNamesWellTyped_proven,
  p "typeobj-getstate-guard" ty ["object_getstate_default"]
    "If the slot loop of object_getstate_default completes, __slotnames__ has its original size, for every getter."
    "typeobject.c:8066"
    ``GetstateSlotsGuard ``getstateSlotsGuard_proven,
  p "typeobj-best-base-decides" ty ["find_best_base"]
    "One acceptable base wins, an unacceptable base is the exact TypeError, and two unrelated solid bases are the layout conflict."
    "typeobject.c:3757-3795"
    ``BestBaseDecides ``bestBaseDecides_proven,
  p "typeobj-ready-hash-accepts" ty ["type_ready_set_hash"]
    "type_ready_set_hash leaves a type with tp_hash alone, and always succeeds."
    "typeobject.c:9429"
    ``TypeReadySetHashAccepts ``typeReadySetHashAccepts_proven,
  p "typeobj-exc-init-accepts" "Objects/exceptions.c"
    ["StopIteration_init", "SystemExit_init", "NameError_init", "AttributeError_init", "ImportError_init"]
    "These __init__s succeed on any positional arguments and the keywords they define."
    "exceptions.c:754-769"
    ``ExcInitAccepts ``excInitAccepts_proven,
  p "typeobj-exc-chain-accepts" "Objects/exceptions.c"
    ["BaseException___cause___set_impl", "BaseException___context___set_impl"]
    "__cause__ and __context__ accept None or an exception, and any other value is the exact TypeError."
    "exceptions.c:445-478"
    ``ExcChainSetAccepts ``excChainSetAccepts_proven,
  p "typeobj-getnewargs-order" ty ["_PyObject_GetNewArguments"]
    "__getnewargs_ex__ is checked first, __getnewargs__ only if it is absent and must give a tuple, and two absences give no arguments."
    "typeobject.c:8146-8235"
    ``GetNewArgumentsOrder ``getNewArgumentsOrder_proven,
  p "typeobj-super-null-branch" ty ["super_descr_get"]
    "The state superBindsNullType describes runs super_descr_get into the branch where C dereferences NULL."
    "typeobject.c:12902"
    ``SuperBindNullIsTheBranch ``superBindNullIsTheBranch_proven,
  p "typeobj-nan-never-equal" "Objects/floatobject.c" ["float_richcompare"]
    "A NaN compares unequal to every float object through do_richcompare, itself included."
    "floatobject.c:406; with PyObject_RichCompareBool's identity test, the rule for containers"
    ``NanNeverEqual ``nanNeverEqual_proven,
  p "typeobj-super-skips" ty ["_PySuper_LookupDescr", "do_super_lookup", "super_getattro"]
    "super looks strictly after __thisclass__ in the MRO of the object's type."
    "docs: super"
    ``SuperSkipsThisClass ``superSkipsThisClass_proven,
  p "typeobj-method-eq-by-binding" co ["method_richcompare", "method_hash"]
    "Binding one function to one object twice gives methods that compare equal and hash equal; bound to different objects they compare unequal."
    "data model: __hash__, equal objects hash equal; classobject.c:225, :281"
    ``BoundMethodEqualityByBinding ``boundMethodEqualityByBinding_proven,
  p "typeobj-func-descr-get-binds" fu ["func_descr_get"]
    "f.__get__(x) builds what types.MethodType(f, x) builds, and with no instance or None it returns f."
    "funcobject.c:1267" ``MethodNewAgreesWithBinding ``methodNewAgreesWithBinding_proven,
  p "typeobj-method-equal-hash-equal" co ["method_richcompare", "method_hash"]
    "Two methods that compare equal hash equal, for any two functions that compare and hash equal."
    "data model: __hash__" ``BoundMethodEqualHashEqual ``boundMethodEqualHashEqual_proven,
  p "typeobj-method-compare-protocol" co ["method_richcompare"]
    "A raising __eq__ of __func__ raises out of == and != even when the selves differ, != negates ==, and orderings or another type give NotImplemented."
    "classobject.c:225" ``MethodCompareProtocol ``methodCompareProtocol_proven,
  p "typeobj-method-hash-propagates" co ["method_hash"]
    "An unhashable __func__ makes the method unhashable with the same exception."
    "classobject.c:285-288" ``MethodHashPropagates ``methodHashPropagates_proven,
  p "typeobj-method-new-binding" co ["method_new_impl"]
    "types.MethodType(f, x) builds what f.__get__(x) builds when it accepts, and refuses a non-callable, then None, with the exact TypeError."
    "classobject.c:195 against funcobject.c:1267" ``MethodNewAgreesWithBinding ``methodNewAgreesWithBinding_proven,
  p "typeobj-cfunction-eq-by-binding" me ["meth_richcompare", "meth_hash"]
    "Two builtin methods are equal exactly when they are one C function on one object, and then their hashes agree."
    "methodobject.c:318, :343" ``CFunctionEqualityByBinding ``cFunctionEqualityByBinding_proven,
  p "typeobj-method-get-binds" de ["method_get"]
    "A method descriptor read through an instance builds a builtin method whose equality follows the C function and the instance."
    "descrobject.c:138" ``CFunctionEqualityByBinding ``cFunctionEqualityByBinding_proven,
  p "typeobj-wrapper-eq-by-binding" de ["wrapper_richcompare", "wrapper_hash", "wrapperdescr_get"]
    "Two method-wrappers are equal exactly when they wrap one descriptor on one object, and then their hashes agree."
    "descrobject.c:1344, :1370" ``WrapperEqualityByBinding ``wrapperEqualityByBinding_proven,
  p "typeobj-descr-gets-share-guard" de ["descr_check", "method_get", "wrapperdescr_get"]
    "With no instance the binding descriptors return themselves and do nothing; given an instance of the wrong type all four raise the same TypeError."
    "descrobject.c:80" ``DescrGetsShareGuard ``descrGetsShareGuard_proven,
  p "typeobj-reduce-getattr-method" co ["method___reduce___impl"]
    "__reduce__ of a bound method applied to itself is getattr(__self__, __func__.__name__), and a raising __name__ raises."
    "classobject.c:91" ``ReduceIsGetattr ``reduceIsGetattr_proven,
  p "typeobj-reduce-getattr-cfunction" me ["meth_reduce"]
    "__reduce__ of a builtin method applied to itself is getattr(__self__, name); with no __self__ it is the bare name."
    "methodobject.c:192" ``ReduceIsGetattr ``reduceIsGetattr_proven,
  p "typeobj-reduce-getattr-descr" de ["wrapper_reduce", "descr_reduce"]
    "__reduce__ of a method-wrapper or a descriptor applied to itself is getattr of the object or class and the name."
    "descrobject.c:630, :1393" ``ReduceIsGetattr ``reduceIsGetattr_proven,
  p "typeobj-classmethod-bindings-agree" fu ["cm_descr_get"]
    "cm.__get__(o), cm.__get__(o, type(o)) and cm.__get__(None, type(o)) build methods that compare equal."
    "funcobject.c:1535" ``ClassmethodBindingsAgree ``classmethodBindingsAgree_proven,
  p "typeobj-sequence-tuple" ab ["PySequence_Tuple"]
    "tuple(v) returns v itself for an exact tuple and otherwise a new tuple of exactly the items the iterable yields, in order, or the iterator's exception, for every number of items, below, at and above the eight-item stack buffer."
    "docs: tuple(iterable) has the iterable's items in the same order" ``SeqTuple.SeqTupleSpec ``SeqTuple.seqTupleSpec_proven
    "Checked on 3.15.2 for 0..24 items with and without a raising iterator, and for tuple(t) is t.",
  p "typeobj-structseq-reduce-round-trip" "Objects/structseq.c" []
    "For every struct sequence type (hidden fields after visible ones, unnamed fields visible, distinct hidden names) and every value, type(*s.__reduce__()[1]) rebuilds every field, hidden ones included."
    "invariant: pickling round-trips" ``StructSeq.ReduceRoundTrip ``StructSeq.reduceRoundTrip_proven
    "Over the abstract list model of StructSeq.lean (no size reads, no failing callbacks), so it covers no row: the C-level rows are typeobj-structseq-new-impl-spec and typeobj-structseq-reduce-spec.",
  p "typeobj-structseq-replace" "Objects/structseq.c" []
    "copy.replace(s, **kws) on a struct sequence type without unnamed fields gives every named field its new value and keeps every other field, hidden ones included; a name that is not a field raises TypeError."
    "docs: copy.replace (Doc/library/copy.rst) and struct sequences supporting it" ``StructSeq.ReplaceSpec ``StructSeq.replaceSpec_proven
    "Over the abstract model of StructSeq.lean, with exact-str keyword names compared by plain equality: a str-subclass key's __hash__/__eq__ (which PyDict_PopString runs) is outside it, so it covers no row; the C-level row is typeobj-structseq-replace-spec.",
  -- Objects/structseq.c in memory (TypeObj/StructSeqC.lean)
  p "typeobj-structseq-repr-shape" ss ["structseq_repr", "PyStructSequence_GetItem"]
    "For every struct sequence type and object, every behaviour of the items' __repr__ and every outcome of the writer's first allocation: ValueError when strlen(tp_name) + 1 + Py_SIZE * 5 + 1 wraps negative in Py_ssize_t, MemoryError when that buffer cannot be allocated, and otherwise repr(s) is exactly tp_name + '(' + ', '.join(name_i + '=' + repr(item_i)) + ')' over the Py_SIZE visible items, name_i being tp_members[i].name, with the whole tp_name (no truncation) and <NULL> for a NULL item, or else the first failure in that order (tp_name or a member name not UTF-8, an item's __repr__ raising, SystemError once the visible items outnumber the members). It never reads tp_members past its sentinel."
    "invariant: the repr's shape; structseq.c:273-339, Objects/unicode_writer.c:104-132, through the PyUnicodeWriter model of UnicodeObj/ObjectWriter.lean"
    ``StructSeq.ReprShape ``StructSeq.reprShape_proven
    "Hypothesis: member names are C strings (no NUL in their bytes). Scope: the writer's later growth cannot fail (the UnicodeObj model has no allocation failure). Checked on 3.15.2 through copy.replace after time.struct_time.n_sequence_fields = 2**40 (SystemError at member 11: the 5.5 TB buffer is granted by overcommit), 2**61 (ValueError) and 2**62 (MemoryError). Difftest ss_repr: real and ctypes-built types, items that return or raise, NULL items, rebound sizes, renamed types (names up to 700 characters, non-ASCII), the six static sys types.",
  { id := "typeobj-structseq-repr-labels", pyFile := ss,
    pyFns := ["structseq_repr", "count_members", "initialize_members", "_PyStructSequence_NewType", "PyStructSequence_NewType"]
    statement := "For every type PyStructSequence_NewType builds and every object of its visible size, each name=value pair a successful repr() prints has value == getattr(s, name), as namedtuple's repr does."
    source := "namedtuple's repr (name=value for each field and its own value); Doc/c-api/tuple.rst: the index in the field array determines the field described"
    status := .refuted, prop := ``StructSeq.ReprLabelsMatchAttrs, thm := some ``StructSeq.reprLabelsMatchAttrs_refuted,
    bug := some "typeobj-structseq-repr-unnamed-labels",
    notes := "repr labels visible item i with tp_members[i].name, but tp_members skips unnamed fields: os.stat_result(range(19)) prints st_atime=7 while .st_atime is 10. Duplicate of open gh-154387." },
  p "typeobj-structseq-newtype-layout" ss ["count_members", "initialize_members", "_PyStructSequence_NewType", "PyStructSequence_NewType"]
    "For every desc and every outcome of the rest of PyType_FromSpecWithBases, a type PyStructSequence_NewType builds has tp_name = desc.name; as tp_members exactly the named fields in order, each reading the slot of its own index; 0 <= n_in_sequence <= #fields; the size attributes (n_in_sequence, #fields, #unnamed); as __match_args__ the decoded names of the named visible fields; and tp_basicsize = 32 + 8 * hidden when hidden < 2^28 - 4."
    "Doc/c-api/tuple.rst (PyStructSequence_Desc; PyStructSequence_Field: the index determines the field); structseq.c:468-479, :539-570, :744-800"
    ``StructSeq.NewTypeLayout ``StructSeq.newTypeLayout_proven
    "The model has no tp_flags: PyStructSequence_NewType passes 0, and the Py_TPFLAGS_DISALLOW_INSTANTIATION that _curses passes is not modelled. Past 2^28 - 4 hidden fields the (int) cast at :775 wraps; the model computes it, the statement says nothing there. Difftest ss_newtype: ctypes descs with unnamed fields and invalid n_in_sequence (n+1..n+3, n+5 and more, negative), and every real heap and static type read back as its desc.",
  { id := "typeobj-structseq-newtype-in-bounds", pyFile := ss,
    pyFns := ["_PyStructSequence_NewType", "PyStructSequence_NewType", "count_members", "initialize_members"]
    statement := "PyStructSequence_NewType never reads past the NULL terminator of the desc's field array, whatever n_in_sequence is."
    source := "invariant: no out-of-bounds read; the function itself rejects n_in_sequence = #fields + 1..3 (TypeError) and >= #fields + 5 (SystemError)", status := .refuted,
    prop := ``StructSeq.NewTypeInBounds, thm := some ``StructSeq.newTypeInBounds_refuted,
    bug := some "typeobj-structseq-newtype-nseq-past-fields",
    notes := "n_in_sequence = #fields + 4 makes spec.basicsize 0, which PyType_FromSpecWithBases takes as inherit, so the __match_args__ loop reads 4 fields past the terminator." },
  p "typeobj-structseq-new-index-contract" ss
    ["PyStructSequence_New", "get_type_attr_as_size", "get_real_size", "PyStructSequence_SetItem", "PyStructSequence_GetItem"]
    "For every type whose size attributes are its own (fewer than 2^57 fields), PyStructSequence_New fails only with the allocator's MemoryError and otherwise returns Py_SIZE = n_sequence_fields, get_real_size = n_fields, n_fields NULL slots then n - v spare ones; SetItem/GetItem at every 0 <= i < n_fields write and read slot i alone, and, unchecked in a release build, any index outside the block is undefined behaviour."
    "Doc/c-api/tuple.rst:230-264 (New, GetItem, SetItem; bounds are asserted only in debug builds); structseq.c:27-113"
    ``StructSeq.NewIndexContract ``StructSeq.newIndexContract_proven
    "The block holds hidden + n_fields slots, since tp_basicsize already counts the hidden ones: n - v slots past get_real_size are allocated and never initialised. Difftest ss_capi: New, then SetItem/GetItem on real and ctypes types, with and without rebound sizes.",
  p "typeobj-structseq-new-reads-first" ss ["get_type_attr_as_size", "PyStructSequence_New"]
    "For every state of the type's dict, a size read gives the lookup's exception, TypeError naming the key and the type when it is missing, TypeError for a non-int (no __index__), OverflowError outside Py_ssize_t, NULL with nothing set for a negative int, else the value; and for every allocator PyStructSequence_New allocates nothing until n_fields and then n_sequence_fields have been read, the first failing read deciding its result."
    "structseq.c:27-42, :64-75; Objects/longobject.c:708-751"
    ``StructSeq.NewReadsFirst ``StructSeq.newReadsFirst_proven
    "Difftest ss_new rebinds each size attribute to a missing value, a float, a str, None, an object with __index__, bool, an int subclass, negative ints and ints outside Py_ssize_t.",
  { id := "typeobj-structseq-new-sets-exception", pyFile := ss, pyFns := ["PyStructSequence_New", "get_type_attr_as_size"]
    statement := "PyStructSequence_New never returns NULL without an exception set, for every state of the type's size attributes."
    source := "Doc/c-api/tuple.rst:235: Return NULL with an exception set on failure", status := .refuted,
    prop := ``StructSeq.NewSetsException, thm := some ``StructSeq.newSetsException_refuted,
    bug := some "typeobj-structseq-negative-size-no-exception",
    notes := "A negative int stored as n_fields passes get_type_attr_as_size without an error and the caller returns NULL. The constructor, __reduce__ and __replace__ then raise SystemError (... without setting an exception); the open PR gh-155361 adds the check." },
  { id := "typeobj-structseq-new-impl-in-bounds", pyFile := ss,
    pyFns := ["structseq_new_impl", "PyStructSequence_New", "get_type_attr_as_size"]
    statement := "The constructor never touches memory out of bounds when the type's size attributes are its own on entry, whatever Python code run by converting the sequence argument does."
    source := "invariant: pure Python does not crash the interpreter", status := .refuted,
    prop := ``StructSeq.NewImplInBounds, thm := some ``StructSeq.newImplInBounds_refuted,
    bug := some "typeobj-structseq-mutable-size-attrs",
    notes := "structseq_new_impl reads the sizes before PySequence_Fast and PyStructSequence_New reads them again after it; an iterable that sets n_fields = n_sequence_fields = 0 gets its items written past a block of no slots." },
  { id := "typeobj-structseq-reduce-in-bounds", pyFile := ss, pyFns := ["structseq_reduce", "get_type_attr_as_size", "get_real_size"]
    statement := "__reduce__ never touches memory out of bounds, for every object the constructor leaves and every state of the type's size attributes."
    source := "invariant: pure Python does not crash the interpreter", status := .refuted,
    prop := ``StructSeq.ReduceInBounds, thm := some ``StructSeq.reduceInBounds_refuted,
    bug := some "typeobj-structseq-mutable-size-attrs",
    notes := "n_unnamed_fields comes from the dict and indexes tp_members[i - n_unnamed_fields] unchecked." },
  p "typeobj-structseq-reduce-spec" ss ["structseq_reduce", "get_type_attr_as_size", "get_real_size"]
    "s.__reduce__() gives the failure of reading n_unnamed_fields, for every type and object; and while the type's sizes are honest (fewer than 2^57 fields), for every object whose n fields hold vals, exactly (vals[:v], [(tp_members[i - u].name, vals[i]) for each hidden field i]), or the first member name that is not UTF-8."
    "Doc/library/pickle.rst (__reduce__); structseq.c:342-385"
    ``StructSeq.ReduceSpecC ``StructSeq.reduceSpecC_proven
    "Hypothesis u <= v: structseq.c:23-24 allows unnamed fields only among the visible ones. NewType does not enforce it, and typeobj-structseq-reduce-in-bounds-built refutes the statement without it. Difftest ss_reduce.",
  { id := "typeobj-structseq-reduce-in-bounds-built", pyFile := ss,
    pyFns := ["structseq_reduce", "_PyStructSequence_NewType", "PyStructSequence_NewType", "count_members", "initialize_members"]
    statement := "For every type PyStructSequence_NewType builds and every object of it, __reduce__ never reads out of bounds while the size attributes are the ones NewType stored."
    source := "invariant: no out-of-bounds read", status := .refuted,
    prop := ``StructSeq.ReduceInBoundsBuilt, thm := some ``StructSeq.reduceInBoundsBuilt_refuted,
    bug := some "typeobj-structseq-newtype-nseq-past-fields",
    notes := "Fields x, unnamed, unnamed with n_in_sequence = 1: NewType accepts the unnamed hidden fields that structseq.c:23-24 forbids, and __reduce__ reads tp_members[-1] (:369); on 3.15.2 the reduce dict gets the key 'm.T' read from before the array." },
  { id := "typeobj-structseq-replace-in-bounds", pyFile := ss,
    pyFns := ["structseq_replace", "PyStructSequence_New", "get_type_attr_as_size", "get_real_size"]
    statement := "copy.replace never touches memory out of bounds, for every object the constructor leaves and every state of the type's size attributes."
    source := "invariant: pure Python does not crash the interpreter", status := .refuted,
    prop := ``StructSeq.ReplaceInBounds, thm := some ``StructSeq.replaceInBounds_refuted,
    bug := some "typeobj-structseq-mutable-size-attrs",
    notes := "The new object is sized from the dict (PyStructSequence_New) and filled over get_real_size of self (tp_basicsize): n_fields = n_sequence_fields = 0 gives a block of no slots that the loop writes." },
  p "typeobj-structseq-replace-spec" ss ["structseq_replace", "PyStructSequence_New", "get_type_attr_as_size", "get_real_size"]
    "While the type's sizes are honest (fewer than 2^57 fields), for every object whose n fields hold vals, every keyword dict (each PyDict_PopString an arbitrary outcome, as a str-subclass key's __eq__ can make it) and every allocator outcome, copy.replace refuses positional arguments, then a type with unnamed fields, then fails with the allocator's MemoryError; otherwise field i takes the value popped under tp_members[i].name or keeps vals[i], the first decoding or pop error wins, and keywords left over raise TypeError."
    "Doc/library/copy.rst (copy.replace); structseq.c:388-458"
    ``StructSeq.ReplaceSpecC ``StructSeq.replaceSpecC_proven
    "Checked on 3.15.2: a str-subclass keyword whose __eq__ raises makes copy.replace raise it; one hashing like 'tm_mon' with an __eq__ that matches replaces tm_mon. Difftest ss_replace (exact-str keywords).",
  p "typeobj-structseq-new-impl-spec" ss ["structseq_new_impl", "PyStructSequence_New", "get_type_attr_as_size"]
    "While the type's sizes are honest and the argument's conversion leaves them so (fewer than 2^57 fields), T(arg, dict) is exactly: the conversion's error; TypeError for a dict argument that is not a dict; the three length TypeErrors; the allocator's MemoryError; else the items followed, for each hidden field, by the value the dict argument holds under tp_members[i - u].name (each lookup an arbitrary outcome) or None, with TypeError when PyDict_GET_SIZE after the lookups (:255) exceeds the number found; an empty dict (:238) is no dict."
    "structseq.c:166-270; the struct sequence docs: T(sequence, dict) with hidden fields by name"
    ``StructSeq.NewImplSpecC ``StructSeq.newImplSpecC_proven
    "The two PyDict_GET_SIZE reads are separate: on 3.15.2 a key hashing like 'tm_zone' whose __eq__ clears the dict makes time.struct_time(range(9), d) succeed with tm_zone None, and one that adds keys makes it raise. Hypothesis u <= v as in typeobj-structseq-reduce-spec. Difftest ss_new.",
  p "typeobj-structseq-newtype-outcomes" ss ["count_members", "initialize_members", "_PyStructSequence_NewType", "PyStructSequence_NewType"]
    "For every desc, allocator and outcome of the rest of PyType_FromSpecWithBases, PyStructSequence_NewType raises MemoryError when tp_members cannot be allocated, then the rest's error; builds, for 0 <= n_in_sequence <= #fields and fewer than 2^28 - 4 hidden fields, the type with tp_members = the named fields at their own indices, tp_basicsize = 32 + 8 * hidden and the honest size attributes, unless a visible name is not UTF-8; raises TypeError for n_in_sequence = #fields + 1 .. #fields + 3, and SystemError for #fields + 5 and above and for a negative one (while hidden fits a C int); and raises SystemError for a named field called __weaklistoffset__, __dictoffset__ or __vectorcalloffset__ (the other cases are stated without such a field)."
    "Doc/c-api/tuple.rst (PyStructSequence_NewType, PyStructSequence_Desc); structseq.c:468-479, :539-570, :744-800; Objects/typeobject.c:5207-5212, :5272-5297, :5339-5344, :5443-5451, :5629-5665"
    ``StructSeq.NewTypeOutcomes ``StructSeq.newTypeOutcomes_proven
    "n_in_sequence = #fields + 4 is typeobj-structseq-newtype-in-bounds, hidden >= 2^28 - 4 is typeobj-structseq-newtype-basicsize-exact. The model has no tp_flags (PyStructSequence_NewType passes 0). Difftest ss_newtype.",
  { id := "typeobj-structseq-newtype-basicsize-exact", pyFile := ss,
    pyFns := ["_PyStructSequence_NewType", "PyStructSequence_NewType", "count_members", "initialize_members"]
    statement := "Every type PyStructSequence_NewType builds has tp_basicsize = 32 + 8 * (#fields - n_in_sequence), so that get_real_size counts its hidden fields."
    source := "invariant: tp_basicsize holds the hidden fields (structseq.c:58-61, :774-775)", status := .refuted,
    prop := ``StructSeq.NewTypeBasicsizeExact, thm := some ``StructSeq.newTypeBasicsizeExact_refuted,
    bug := some "typeobj-structseq-newtype-nseq-past-fields",
    notes := "2^29 unnamed fields, none visible: (int)(40 + (2^29 - 1) * 8) is 32, so the type has n_fields = 2^29 and tp_basicsize 32. Reproduced on 3.15.2 with a desc array mapped over one 2 MB page." },
  p "typeobj-structseq-static-twin" ss
    ["initialize_static_fields", "PyStructSequence_InitType2", "PyStructSequence_InitType", "count_members", "initialize_members"]
    "A type whose refcount is not 0 is refused with SystemError; for every valid desc (0 <= n_in_sequence <= #fields, fewer than 2^28 - 4 hidden fields) with no field named __weaklistoffset__, __dictoffset__ or __vectorcalloffset__, and every allocator, when the steps neither model mirrors succeed on both sides (each path has its own: the rest of PyType_FromSpecWithBases, and the unmirrored steps of PyType_Ready), PyStructSequence_InitType2 on a zeroed type gives exactly what PyStructSequence_NewType gives (the same exception, or the same name, tp_members, tp_basicsize, size attributes and __match_args__) and on success leaves the type ready with its members; PyStructSequence_InitType leaves no exception set exactly when InitType2 succeeds, and otherwise returns with InitType2's exception still set."
    "Doc/c-api/tuple.rst (PyStructSequence_InitType: 'Initializes a struct sequence type type from desc in place'; InitType2: 'Like PyStructSequence_InitType, but returns 0 on success and -1 with an exception set on failure'); structseq.c:573-611, :672-710"
    ``StructSeq.StaticTwin ``StructSeq.staticTwin_proven
    "The three offset names are excluded because only PyType_FromMetaclass refuses them (typeobj-structseq-static-twin-valid). Outside the model: the flags (the static type is immutable, Objects/typeobject.c:9719-9721, so its size attributes cannot be rebound and typeobj-structseq-mutable-size-attrs does not apply; the heap one is not), and __module__ for a name without a dot (builtins for the static type, none for the heap one; the docs require the module in the name). Checked on 3.15.2 through ctypes on a zeroed PyTypeObject. Difftest ss_inittype: InitType2, InitType and a second InitType2 on the same object, on ctypes descs and every real struct sequence type read back as its desc.",
  p "typeobj-structseq-inittype2-outcomes" ss ["PyStructSequence_InitType2", "initialize_static_fields", "count_members", "initialize_members"]
    "For every desc, refcount, allocator and outcome of the unmirrored steps of PyType_Ready, PyStructSequence_InitType2 returns, with what it leaves in the type: SystemError for a refcount other than 0; MemoryError when tp_members cannot be allocated; the exception of each failing PyType_Ready step (type immortal, members freed); once those succeed, for 0 <= n_in_sequence <= #fields the type with the named fields at their own indices, tp_basicsize = 32 + 8 * hidden and the honest size attributes, unless a visible name is not UTF-8; SystemError (tp_dictoffset that is too small) for n_in_sequence >= #fields + 5; SystemError from PyTuple_New for a negative one; and a read past the field array for #fields + 1 .. + 4 unless a name fails to decode first. No failure returns -1 without an exception."
    "Doc/c-api/tuple.rst (InitType2: returns 0 on success and -1 with an exception set on failure); structseq.c:573-611, :672-704; Objects/typeobject.c:8812-8813, :9571-9577, :9584-9668, :9711-9736"
    ``StructSeq.InitType2Outcomes ``StructSeq.initType2Outcomes_proven
    "Messages checked on 3.15.2 through ctypes: 'type m.S has a tp_dictoffset that is too small' (n_in_sequence = 7, two fields), 'Objects/tupleobject.c:40: bad argument to internal function' (-1), 'Objects/structseq.c:689: bad argument to internal function' (a second call, also after a failed PyType_Ready, which already made the type immortal), UnicodeDecodeError for a field name that is not UTF-8. Difftest ss_inittype.",
  { id := "typeobj-structseq-static-twin-all", pyFile := ss,
    pyFns := ["PyStructSequence_InitType2", "initialize_static_fields", "_PyStructSequence_NewType", "PyStructSequence_NewType"]
    statement := "PyStructSequence_InitType2 on a zeroed type and PyStructSequence_NewType give the same outcome for every desc."
    source := "Doc/c-api/tuple.rst: InitType2 is 'like' InitType, the static counterpart of NewType; the twin property", status := .refuted,
    prop := ``StructSeq.StaticTwinAll, thm := some ``StructSeq.staticTwinAll_refuted,
    bug := some "typeobj-structseq-newtype-nseq-past-fields",
    notes := "One field, n_in_sequence = 2: NewType's basicsize 24 is refused with TypeError, but PyType_Ready of a static type has no basicsize-versus-base check, so InitType2 reads the field array's terminator and crashes (+1 to +4 all crash on 3.15.2). The twins also differ at 2^29 hidden fields, where only NewType's (int) cast wraps." },
  { id := "typeobj-structseq-static-twin-valid", pyFile := ss,
    pyFns := ["PyStructSequence_InitType2", "_PyStructSequence_NewType", "PyStructSequence_NewType", "initialize_members"]
    statement := "On every valid desc (0 <= n_in_sequence <= #fields, fewer than 2^28 - 4 hidden fields), whatever its field names, PyStructSequence_InitType2 on a zeroed type and PyStructSequence_NewType give the same outcome when the steps neither model mirrors succeed."
    source := "Doc/c-api/tuple.rst: the two functions build the same struct sequence type from a desc, which reserves no field names", status := .refuted,
    prop := ``StructSeq.StaticTwinValid, thm := some ``StructSeq.staticTwinValid_refuted,
    bug := some "typeobj-structseq-twin-offset-member-names",
    notes := "Fields a, __dictoffset__: PyType_FromMetaclass refuses an object member under that name with SystemError (typeobject.c:5443-5451, :5272-5297); PyType_Ready never looks at member names, and InitType2 builds m.S(a=1, __dictoffset__=2). Checked on 3.15.2 and main for all three names. Recorded at P5: the names are reserved by the PyType_FromSpec API, so NewType's refusal is defensible and nothing crashes; the record exists for the twin disagreement and the unhelpful message." },
  { id := "typeobj-structseq-inittype2-no-dangling", pyFile := ss,
    pyFns := ["PyStructSequence_InitType2", "initialize_static_fields"]
    statement := "After a failing PyStructSequence_InitType2, no member descriptor in the type's dict points at a freed tp_members array."
    source := "invariant: a failing call leaves no live object pointing at memory it freed", status := .refuted,
    prop := ``StructSeq.InitType2NoDangling, thm := some ``StructSeq.initType2NoDangling_refuted,
    bug := some "typeobj-structseq-inittype2-dangling-members",
    notes := "Counterexample n_in_sequence = #fields + 5: type_ready has added the descriptors when its post check refuses the negative basicsize, keeps tp_dict on failure (typeobject.c:9665-9667), and :699-701 frees members. With n_in_sequence = -1 (initType2_dangling_ready) PyType_Ready succeeds and the dict fails at PyTuple_New(-1), leaving the type ready. In both cases reading a member descriptor's __doc__ crashes on 3.15.2." } ] ++ abstractEntries ++ excEntries ++ objProtoEntries ++ descrObjEntries ++ methObjEntries

end PyLean.TypeObj
