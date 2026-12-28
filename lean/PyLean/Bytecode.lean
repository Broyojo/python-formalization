import PyLean.Registry
import PyLean.Bytecode.Diff
import PyLean.Bytecode.CevalMend
import PyLean.Bytecode.Props
import PyLean.Bytecode.Frames
import PyLean.Bytecode.FrameProps
import PyLean.Bytecode.FrameSet
import PyLean.Bytecode.StackEffect
import PyLean.Bytecode.IterObj
import PyLean.Bytecode.IterObjMethods
import PyLean.Bytecode.CellObj
import PyLean.Bytecode.IterObjAnyWrong
import PyLean.Bytecode.EnumObjWrong
import PyLean.Bytecode.GenObj
import PyLean.Bytecode.SpecLocals
import PyLean.Bytecode.SpecToBool
import PyLean.Bytecode.SpecCompare
import PyLean.Bytecode.LawfulBuiltin
import PyLean.Bytecode.SpecCompareFloat
import PyLean.Bytecode.SpecSubscr
import PyLean.Bytecode.SpecCells
import PyLean.Bytecode.SpecForIter
import PyLean.Bytecode.SpecDict
import PyLean.Bytecode.GenericProps
import PyLean.Bytecode.SpecJumps
import PyLean.Bytecode.SpecUnpack
import PyLean.Bytecode.SpecBuild
import PyLean.Bytecode.SpecMisc
import PyLean.Bytecode.SpecCall
import PyLean.Bytecode.SpecCallGeneric
import PyLean.Bytecode.SpecClassFunc
import PyLean.Bytecode.SpecSuperCall
import PyLean.Bytecode.SpecLoadAttr
import PyLean.Bytecode.AttrRecursion
import PyLean.Bytecode.SpecImport
import PyLean.Bytecode.SpecCallPy
import PyLean.Bytecode.SpecCallPyFast
import PyLean.Bytecode.SpecExcMatch
import PyLean.Bytecode.SpecAsync
import PyLean.Bytecode.SpecCallBuiltin
import PyLean.Bytecode.SpecGen
import PyLean.Bytecode.KwDefaultsC
import PyLean.Bytecode.SpecBinding
import PyLean.Bytecode.SpecResume
import PyLean.Bytecode.SpecCevalMsgs
import PyLean.Bytecode.SpecSliceTemplate
import PyLean.Bytecode.SpecTier2
import PyLean.Bytecode.SpecDictSet
import PyLean.Bytecode.SpecIterTier2
import PyLean.Bytecode.SpecTraceUops
import PyLean.Bytecode.SpecInlineValues
import PyLean.Bytecode.SpecFramePushWrong

/-!
The bytecode virtual machine: `Python/bytecodes.c`, `Python/ceval.c`, `Python/intrinsics.c`,
`Objects/genobject.c`, `Objects/frameobject.c`, `Objects/iterobject.c`, `Objects/enumobject.c`,
`Objects/cellobject.c`, CPython 3.15.2.
-/

namespace PyLean.Bytecode

open PyLean.Registry

/-- Opcode names in the `opcode:NAME` form of `coverage/methods/Python__bytecodes.c.tsv`. -/
def op (n : String) : String := "opcode:" ++ n

/-- The difftest of the instructions that push a frame without a call. -/
def framePushNote : String :=
  "Difftest: python3 difftest/bytecode_pushframe_diff.py --cases 20000, seeds 1, 2, 3, 4 (whole programs, three quarters of them on the specialized forms): 100%. A generator that is dropped while suspended in a finally that prints is not generated there, because the machine runs no finalizer."

def entries : List Entry := GenObj.entries ++ [
  { id := "bytecode-load-name", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_NAME"]
    statement := "LOAD_NAME: with no locals SystemError('no locals found'); otherwise the locals by PyMapping_GetOptionalItem (any mapping; a raising __getitem__ propagates, KeyError means absent), then the globals by PyDict_GetItemRef on their storage (a dict, a frozendict, or the storage of a dict or frozendict subclass instance; __getitem__ and __missing__ are not called), then the builtins by PyMapping_GetOptionalItem, each in the runtime the previous left; PyMapping_GetOptionalItem is a plain lookup on an exact dict or exact frozendict and PyObject_GetItem otherwise; the first value found is resolved as a lazy import against the namespace that had it and pushed; a miss everywhere raises NameError carrying the name; the stack is unchanged on every failure; for any object model."
    source := "Python/bytecodes.c:2244-2249; _PyEval_LoadName, Python/ceval.c:3669-3707; PyDict_GetItemRef, Objects/dictobject.c:2564-2581; PyMapping_GetOptionalItem, Objects/abstract.c:208-225; _PyEval_FormatExcCheckArg, Python/ceval.c:3449-3475"
    status := .proven, prop := ``LoadNameFull, thm := some ``loadNameFull_proven
    notes := "Wrong functions rejected: asking the globals with __getitem__ (a dict subclass with __missing__ would answer), refusing frozendict globals in PyDict_GetItemRef (it takes PyAnyDict_Check), treating an exact frozendict locals as a generic mapping (PyAnyDict_CheckExact takes the lookup), swallowing a non-KeyError from the locals mapping, asking the builtins before the globals, pushing a lazy placeholder unresolved." },
  { id := "bytecode-name-roundtrip", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "STORE_NAME name then LOAD_NAME name pushes the stored value, on exact-dict locals, when the value is not a lazy import placeholder."
    source := "invariant: Python/bytecodes.c STORE_NAME, LOAD_NAME"
    status := .proven, prop := ``NameRoundTrip, thm := some ``nameRoundTrip_proven
    notes := "Credits no row: a round trip; bytecode-load-name and bytecode-store-name state the bodies." },
  { id := "bytecode-store-name", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_NAME"]
    statement := "STORE_NAME: with no locals SystemError('no locals found when storing %R'); exact-dict locals get PyDict_SetItem (the entry stored, no __setitem__); any other mapping gets PyObject_SetItem, whose exception propagates; the value is popped on every exit; for any object model."
    source := "Python/bytecodes.c:1998-2016"
    status := .proven, prop := ``StoreNameRules, thm := some ``storeNameRules_proven
    notes := "Wrong functions rejected: calling __setitem__ of a dict subclass through the dict fast path (exact check is PyDict_CheckExact), keeping the value on the stack when __setitem__ raises, the name in the message without repr." },
  { id := "bytecode-delete-name", pyFile := "Python/bytecodes.c"
    pyFns := [op "DELETE_NAME"]
    statement := "DELETE_NAME: with no locals SystemError('no locals when deleting %R'); otherwise PyObject_DelItem(locals, name), and any exception it raises is replaced by NameError(\"name '...' is not defined\") carrying the name; the stack is unchanged; for any object model."
    source := "Python/bytecodes.c:2018-2035; _PyEval_FormatExcCheckArg, Python/ceval.c:3449-3475"
    status := .proven, prop := ``DeleteNameFull, thm := some ``deleteNameFull_proven
    notes := "Wrong functions rejected: propagating the mapping's own exception (what LOAD_NAME does; see bytecode-delete-name-masks-errors), replacing only KeyError, raising NameError on success." },
  { id := "bytecode-delete-name-masks-errors", pyFile := "Python/bytecodes.c"
    pyFns := [op "DELETE_NAME"]
    statement := "A ValueError raised by the locals mapping's __delitem__ reaches the caller of del name, as from LOAD_NAME and del m[k]. False: DELETE_NAME turns it into NameError."
    source := "consistency: Python/bytecodes.c:2027-2033 against _PyEval_LoadName, Python/ceval.c:3669-3707"
    status := .refuted, prop := ``DeleteNamePropagates, thm := some ``deleteNamePropagates_refuted
    bug := some "bytecode-delete-name-masks-errors" },
  { id := "bytecode-load-locals", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_LOCALS"]
    statement := "LOAD_LOCALS pushes the frame's locals mapping itself (any mapping, nothing called), or raises SystemError('no locals found') and pushes nothing."
    source := "Python/bytecodes.c:2212-2220"
    status := .proven, prop := ``LoadLocalsRules, thm := some ``loadLocalsRules_proven
    notes := "Wrong functions rejected: pushing a copy (identity is the frame's own locals value), pushing the globals, pushing None when there are no locals." },
  { id := "bytecode-delete-global", pyFile := "Python/bytecodes.c"
    pyFns := [op "DELETE_GLOBAL"]
    statement := "DELETE_GLOBAL is PyDict_Pop on the globals: on a dict or a dict subclass instance it pops from the dict storage (__delitem__ is not called), a stored name's entry is removed and the keys version changes, an absent name raises NameError carrying the name; on a frozendict or frozendict subclass instance (exec accepts both since 3.15) it raises TypeError('frozendict object does not support item deletion') whether or not the name is there; the stack is unchanged on every exit."
    source := "Python/bytecodes.c:2198-2210; pop_lock_held and PyDict_Pop, Objects/dictobject.c:3277-3322; Python/bltinmodule.c:1211-1216"
    status := .proven, prop := ``DeleteGlobalFull, thm := some ``deleteGlobalFull_proven
    notes := "Wrong functions rejected: frozendict globals popped like a dict (DeleteGlobalFrozen gives TypeError), NameError for an absent name in a frozendict (the type check comes first), calling a dict subclass's __delitem__, leaving the version unchanged, silently succeeding on an absent name." },
  { id := "bytecode-load-from-dict-or-globals", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_FROM_DICT_OR_GLOBALS"]
    statement := "LOAD_FROM_DICT_OR_GLOBALS asks the mapping below with PyMapping_GetOptionalItem (a raising __getitem__ propagates), resolves a lazy import found against that mapping and pushes it in its place; on a miss it is LOAD_GLOBAL of the same name without the NULL, on the stack without the mapping; the mapping is popped on every exit."
    source := "Python/bytecodes.c:2222-2242; PyMapping_GetOptionalItem, Objects/abstract.c:208-225"
    status := .proven, prop := ``LoadFromDictOrGlobalsFull, thm := some ``loadFromDictOrGlobalsFull_proven
    notes := "OptItemRules pins the lookup: a plain lookup on an exact dict or exact frozendict, PyObject_GetItem otherwise. Wrong functions rejected: falling back to the globals when __getitem__ raises a non-KeyError, keeping the mapping on the stack, pushing the call-form NULL, sending an exact frozendict to __getitem__." },
  { id := "bytecode-load-global-module", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_GLOBAL_MODULE", op "_LOAD_GLOBAL_MODULE"]
    statement := "LOAD_GLOBAL_MODULE equals the generic LOAD_GLOBAL when the globals are not an exact dict, their keys version differs from the cache, or the cached index holds NULL or nothing; otherwise it pushes the value at the index unresolved, with a NULL above it for the call form."
    source := "Python/bytecodes.c:2299-2317, :2342-2346"
    status := .proven, prop := ``LoadGlobalModuleRules, thm := some ``loadGlobalModuleRules_proven
    notes := "Wrong functions rejected: no exact-dict check (a dict subclass would be read by index), no version check, pushing NULL for an emptied slot instead of deopting." },
  { id := "bytecode-load-global-builtin", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_GLOBAL_BUILTIN", op "_LOAD_GLOBAL_BUILTINS", op "_GUARD_GLOBALS_VERSION"]
    statement := "LOAD_GLOBAL_BUILTIN equals the generic LOAD_GLOBAL when the globals are not an exact dict or have another keys version, the builtins are not an exact dict or have another keys version, or the cached builtins index holds NULL or nothing; otherwise it pushes the builtins value at the index, with a NULL above it for the call form."
    source := "Python/bytecodes.c:2291-2297, :2319-2336, :2348-2352"
    status := .proven, prop := ``LoadGlobalBuiltinRules, thm := some ``loadGlobalBuiltinRules_proven
    notes := "Wrong functions rejected: skipping the globals version guard (a global shadowing the builtin would be missed), skipping the builtins exact check, reading the globals at the builtins index." },
  { id := "bytecode-load-common-constant", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_COMMON_CONSTANT"]
    statement := "LOAD_COMMON_CONSTANT i pushes entry i of opcode._common_constants (AssertionError, NotImplementedError, tuple, all, any, list, set, None, '', True, False, -1) for every i the list has, changing nothing else: the C table and the Python list the compiler and dis use agree."
    source := "Python/bytecodes.c:1980-1984; Python/pylifecycle.c:882-896; Include/internal/pycore_opcode_utils.h:71-82; Lib/opcode.py:42-47"
    status := .proven, prop := ``LoadCommonConstantRules, thm := some ``loadCommonConstantRules_proven
    notes := "Wrong functions rejected: a table off by one, builtins looked up by name in the frame's builtins (shadowable), pushing the constant twice." },
  { id := "bytecode-copy-free-vars", pyFile := "Python/bytecodes.c"
    pyFns := [op "COPY_FREE_VARS"]
    statement := "COPY_FREE_VARS n writes closure cell i into localsplus slot co_nlocalsplus - n + i for every i < n (within the frame), leaves every other slot, the size and the stack alone, and calls nothing; for a function whose closure is a tuple."
    source := "Python/bytecodes.c:2438-2450"
    status := .proven, prop := ``CopyFreeVarsRules, thm := some ``copyFreeVarsRules_proven
    notes := "Wrong functions rejected: writing from slot 0, writing the cells in reverse, copying only n - 1 cells." },
  { id := "bytecode-binary-slice", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_SLICE", op "_BINARY_SLICE"]
    statement := "BINARY_SLICE c[s:t]: for an exact list, tuple or str both indices go through _PyEval_SliceIndex (None the default, an exact int its value, any __index__ called, start before stop, an exception propagates), then the list is read after the conversions and a new list of the clamped range pushed, a tuple whose whole range is taken is pushed itself and otherwise a new tuple, a str gives the code points of the range; anything else is PyObject_GetItem(c, slice(s, t, None)) on a new slice; all three inputs are popped on every exit; for any object model."
    source := "Python/bytecodes.c:1079-1108; _PyEval_SliceIndex, Python/ceval.c:2948-2979; Objects/listobject.c:740-762; Objects/tupleobject.c:534-551; Objects/unicodeobject.c:12375-12419"
    status := .proven, prop := ``BinarySliceRules, thm := some ``binarySliceRules_proven
    notes := "SliceIndexRules (sliceIndexRules_proven) states _PyEval_SliceIndex alone. Wrong functions rejected: reading the list before calling __index__ (a mutating __index__ is then missed), converting stop before start, returning a copy for a whole-tuple slice, calling __getitem__ on an exact list." },
  { id := "bytecode-slice-index", pyFile := "Python/ceval.c"
    pyFns := []
    statement := "_PyEval_SliceIndex: None keeps the default and calls nothing; an exact compact int is its value; any other value with nb_index is PyNumber_AsSsize_t (clamped); anything else raises TypeError('slice indices must be integers or have an __index__ method')."
    source := "Python/ceval.c:2948-2979"
    status := .proven, prop := ``SliceIndexRules, thm := some ``sliceIndexRules_proven
    notes := "Credits no row here; part of bytecode-binary-slice." },
  { id := "bytecode-store-slice", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_SLICE", op "_STORE_SLICE"]
    statement := "STORE_SLICE c[s:t] = v is PyObject_SetItem(c, slice(s, t, None), v) on a new slice; all four inputs are popped whether it succeeds or raises; for any object model."
    source := "Python/bytecodes.c:1110-1132"
    status := .proven, prop := ``StoreSliceRules, thm := some ``storeSliceRules_proven
    notes := "Wrong functions rejected: converting the indices with __index__ before the call (C passes the objects unconverted), keeping the inputs on failure, a slice with step 1 instead of None." },
  { id := "bytecode-build-interpolation", pyFile := "Python/bytecodes.c"
    pyFns := [op "BUILD_INTERPOLATION"]
    statement := "BUILD_INTERPOLATION pushes a new Interpolation(value, expression, conversion, format_spec) with format_spec the popped spec when oparg & 1 and '' otherwise, and conversion None, 's', 'r', 'a' for oparg >> 2 = 0..3; any larger conversion raises SystemError(\"Interpolation() argument 'conversion' must be one of 's', 'a' or 'r'\"); all inputs are popped either way."
    source := "Python/bytecodes.c:2459-2481; _PyInterpolation_Build, Objects/interpolationobject.c:188-225"
    status := .proven, prop := ``BuildInterpolationRules, thm := some ``buildInterpolationRules_proven
    notes := "Wrong functions rejected: format_spec None when absent, conversion codes 2 and 3 swapped, conversion read from oparg & 3 (bit 1 is always set and ignored)." },
  { id := "bytecode-build-template", pyFile := "Python/bytecodes.c"
    pyFns := [op "BUILD_TEMPLATE"]
    statement := "BUILD_TEMPLATE pushes a new Template holding the strings tuple and the interpolations tuple, in that order, unchecked; both inputs are popped."
    source := "Python/bytecodes.c:2483-2491; _PyTemplate_Build, Objects/templateobject.c:406-418"
    status := .proven, prop := ``BuildTemplateRules, thm := some ``buildTemplateRules_proven
    notes := "Wrong functions rejected: the two tuples swapped, interleaving them into one args tuple, keeping the inputs." },
  { id := "bytecode-inplace-add-unicode", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_INPLACE_ADD_UNICODE", op "_BINARY_OP_INPLACE_ADD_UNICODE"]
    statement := "BINARY_OP_INPLACE_ADD_UNICODE (+ and +=), for any lawful object model: unless both operands are exact strs it is BINARY_OP on the same state; with strs and the next STORE_FAST's target not holding the left operand it is BINARY_OP too; otherwise it pushes the same left + right that BINARY_OP pushes and nulls the target local, which that STORE_FAST then overwrites."
    source := "Python/bytecodes.c:968-1009, :1069-1070"
    status := .proven, prop := ``InplaceAddUnicodeRules, thm := some ``inplaceAddUnicodeRules_proven
    notes := "Scope: strs are values, so 'the target holds left' is str equality, not identity; an equal but distinct str takes the fast path here where C exits, with the same result. Conditional on Lawful (LawfulBuiltin is not proven). Wrong functions rejected: no target check (a different local would be nulled), right + left, leaving the target untouched." },
  { id := "bytecode-global-roundtrip", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_GLOBAL"]
    statement := "STORE_GLOBAL name then LOAD_GLOBAL name pushes the stored value and nothing else, on exact-dict globals; every other name keeps its value."
    source := "invariant: Python/bytecodes.c STORE_GLOBAL, _LOAD_GLOBAL; PyDict_SetItem then PyDict_GetItemRef on a str key"
    status := .proven, prop := ``GlobalRoundTrip, thm := some ``globalRoundTrip_proven },
  { id := "bytecode-store-global", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_GLOBAL"]
    statement := "STORE_GLOBAL is PyDict_SetItem on the globals and pops the value on every exit: on a dict or a dict subclass instance it stores into the dict storage (__setitem__ is not called; an existing entry's value replaced, else an entry appended and the keys version changed); on a frozendict or frozendict subclass instance (exec accepts both since 3.15) it raises TypeError('frozendict object does not support item assignment') and changes nothing else."
    source := "Python/bytecodes.c:2191-2196; PyDict_SetItem, Objects/dictobject.c:2788-2806; Python/bltinmodule.c:1211-1216"
    status := .proven, prop := ``StoreGlobalRules, thm := some ``storeGlobalRules_proven
    notes := "Wrong functions rejected: frozendict globals stored into like a dict, keeping the value on the stack when PyDict_SetItem raises, calling a dict subclass's __setitem__, raising for every globals." },
  { id := "bytecode-load-global", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_GLOBAL", op "_LOAD_GLOBAL", op "_PUSH_NULL_CONDITIONAL"]
    statement := "LOAD_GLOBAL looks the name up in the globals then the builtins with PyMapping_GetOptionalItem (any mapping, a dict or frozendict subclass from exec included) and pushes the value, resolved as a lazy import against the namespace that had it, with a NULL after it for the call form; when neither has the name it raises NameError with the stack unchanged, and, when no exception is being handled (the case NameErrorName states), that NameError carries the name in .name (UnboundLocalError does not); a raising lookup propagates with the stack unchanged."
    source := "Python/bytecodes.c:2270-2289; _PyEval_LoadGlobalStackRef, Python/ceval.c:3597-3643; PyMapping_GetOptionalItem, Objects/abstract.c:208-225; _PyEval_FormatExcCheckArg, Python/ceval.c:3449-3475"
    status := .proven, prop := ``LoadGlobalFull, thm := some ``loadGlobalFull_proven
    notes := "OptItemRules pins each lookup: a plain lookup on an exact dict or exact frozendict (the 3.15 PyAnyDict_CheckExact fast path), PyObject_GetItem otherwise. Wrong functions rejected: asking the builtins before the globals, resolving a lazy import against the globals when the builtins had it, pushing the NULL below the value, sending an exact frozendict to __getitem__." },
  { id := "bytecode-attr-dispatch", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_ATTR", op "_STORE_ATTR", op "DELETE_ATTR", op "LOAD_ATTR", op "_LOAD_ATTR"]
    statement := "STORE_ATTR, DELETE_ATTR and LOAD_ATTR take the name from co_names, call PyObject_SetAttr, PyObject_DelAttr and getattr (or the method form with self_or_null on top), and pop their operands on success and failure, for any object model."
    source := "Python/bytecodes.c _STORE_ATTR, DELETE_ATTR, _LOAD_ATTR"
    status := .proven, prop := ``AttrRules, thm := some ``attrRules_proven },
  { id := "bytecode-dispatch", pyFile := "Python/bytecodes.c"
    pyFns := [op "CONTAINS_OP", op "_CONTAINS_OP", op "STORE_SUBSCR", op "_STORE_SUBSCR", op "DELETE_SUBSCR"]
    statement := "CONTAINS_OP asks the container (PySequence_Contains(c, x)) and inverts for not in, keeping both operands when the lookup raises; STORE_SUBSCR and DELETE_SUBSCR call PyObject_SetItem(c, k, v) and PyObject_DelItem(c, k) and pop their operands either way; for any object model."
    source := "Python/bytecodes.c _CONTAINS_OP (ERROR_NO_POP), _STORE_SUBSCR, DELETE_SUBSCR"
    status := .proven, prop := ``DispatchRules, thm := some ``dispatchRules_proven },
  { id := "bytecode-list-append", pyFile := "Python/bytecodes.c"
    pyFns := [op "LIST_APPEND"]
    statement := "LIST_APPEND n appends the top of the stack to the list n below it and pops only the value."
    source := "Python/bytecodes.c LIST_APPEND"
    status := .proven, prop := ``ListAppendRules, thm := some ``listAppendRules_proven },
  { id := "bytecode-build-slice", pyFile := "Python/bytecodes.c"
    pyFns := [op "BUILD_SLICE"]
    statement := "BUILD_SLICE 2 and 3 push a new slice of their operands in order, with step None for two."
    source := "Python/bytecodes.c BUILD_SLICE"
    status := .proven, prop := ``BuildSliceRules, thm := some ``buildSliceRules_proven },
  { id := "bytecode-build-string", pyFile := "Python/bytecodes.c"
    pyFns := [op "BUILD_STRING"]
    statement := "BUILD_STRING n on n strings pushes their concatenation in push order."
    source := "Python/bytecodes.c BUILD_STRING"
    status := .proven, prop := ``BuildStringRules, thm := some ``buildStringRules_proven },
  { id := "bytecode-get-len", pyFile := "Python/bytecodes.c"
    pyFns := [op "GET_LEN"]
    statement := "GET_LEN pushes len(o) above o and keeps o; when __len__ raises nothing is popped, for any object model."
    source := "Python/bytecodes.c GET_LEN"
    status := .proven, prop := ``GetLenRules, thm := some ``getLenRules_proven },
  { id := "bytecode-unary", pyFile := "Python/bytecodes.c"
    pyFns := [op "UNARY_NEGATIVE", op "UNARY_INVERT"]
    statement := "UNARY_NEGATIVE and UNARY_INVERT replace the operand with what __neg__ and __invert__ return, or propagate their exception with the operand still on the stack (ERROR_NO_POP, new in 3.15), for any object model; on an int ~x is -(x+1), as the language reference states."
    source := "Python/bytecodes.c:451-461, :604-614; Doc/reference/expressions.rst (bitwise inversion of x is -(x+1))"
    status := .proven, prop := ``UnaryRules, thm := some ``unaryRules_proven },
  { id := "bytecode-for-iter-range", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER_RANGE", op "_ITER_CHECK_RANGE", op "_ITER_JUMP_RANGE", op "_ITER_NEXT_RANGE"]
    statement := "FOR_ITER_RANGE equals FOR_ITER on every live stack GET_ITER could have left, given rangeiter_next; and the fast path itself, on a range iterator, pushes start and advances it by step while len > 0, jumps over END_FOR when len <= 0, and exits on anything that is not a range iterator."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:4053-4101 (_ITER_CHECK_RANGE .. FOR_ITER_RANGE); Objects/rangeobject.c rangeiter_next"
    status := .proven, prop := ``ForIterRangeRules, thm := some ``forIterRangeRules_proven },
  { id := "bytecode-for-iter-seq", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER_LIST", op "_ITER_CHECK_LIST", op "_ITER_JUMP_LIST", op "_ITER_NEXT_LIST", op "FOR_ITER_TUPLE", op "_ITER_CHECK_TUPLE", op "_ITER_JUMP_TUPLE", op "_ITER_NEXT_TUPLE"]
    statement := "FOR_ITER_LIST and FOR_ITER_TUPLE equal FOR_ITER on every live stack GET_ITER could have left; and on an exact list or tuple with a tagged index they push item i and bump the tag, or at the end jump over END_FOR with both slots kept, and exit on anything else."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3927-4051 (_ITER_CHECK_LIST .. FOR_ITER_TUPLE)"
    status := .proven, prop := ``ForIterSeqRules, thm := some ``forIterSeqRules_proven },
  { id := "bytecode-cells", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_DEREF", op "STORE_DEREF", op "DELETE_DEREF"]
    statement := "STORE_DEREF writes the cell and LOAD_DEREF reads back what was stored; DELETE_DEREF empties a bound cell; on an empty cell LOAD_DEREF and DELETE_DEREF raise the same exception with the stack and cell unchanged."
    source := "invariant: Python/bytecodes.c LOAD_DEREF, STORE_DEREF, DELETE_DEREF; _PyEval_FormatExcUnbound"
    status := .proven, prop := ``CellRules, thm := some ``cellRules_proven },
  { id := "bytecode-make-cell", pyFile := "Python/bytecodes.c"
    pyFns := [op "MAKE_CELL"]
    statement := "MAKE_CELL replaces the local with a new cell holding its value, which a following LOAD_DEREF reads back."
    source := "Python/bytecodes.c MAKE_CELL"
    status := .proven, prop := ``MakeCellRules, thm := some ``makeCellRules_proven },
  { id := "bytecode-build-seq", pyFile := "Python/bytecodes.c"
    pyFns := [op "BUILD_TUPLE", op "BUILD_LIST"]
    statement := "BUILD_TUPLE n and BUILD_LIST n pop their n operands and leave the rest of the stack alone. BUILD_LIST n always pushes a new list, and BUILD_TUPLE n for n > 0 a new tuple, holding the operands in push order; BUILD_TUPLE 0 pushes the shared tuple_empty singleton (the model creates it on first use), so every BUILD_TUPLE 0 pushes the same object."
    source := "Python/bytecodes.c:2493-2509 BUILD_TUPLE, BUILD_LIST; Objects/tupleobject.c:474-476 (n == 0 returns tuple_empty)"
    status := .proven, prop := ``BuildRules, thm := some ``buildRules_proven },
  { id := "bytecode-store-subscr-list-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_SUBSCR_LIST_INT", op "_STORE_SUBSCR_LIST_INT"]
    statement := "STORE_SUBSCR_LIST_INT equals STORE_SUBSCR on every live stack, negative indices included, given list_ass_subscript; and on an exact list and a compact int whose adjusted index is in range it stores in place and pops all three, exiting on every other stack."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:1420-1452 (3.15 counts a negative index from the end)"
    status := .proven, prop := ``StoreSubscrListIntRules, thm := some ``storeSubscrListIntRules_proven },
  { id := "bytecode-subscr-tuple-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_TUPLE_INT", op "_BINARY_OP_SUBSCR_TUPLE_INT", op "_GUARD_BINARY_OP_SUBSCR_TUPLE_INT_BOUNDS", op "_GUARD_NOS_TUPLE"]
    statement := "BINARY_OP_SUBSCR_TUPLE_INT equals BINARY_OP for [] on every live stack, given tuplesubscript; and its bounds guard passes exactly on a non-negative compact index below the length, the macro answers the item there and exits on every other stack."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:1230-1278"
    status := .proven, prop := ``SubscrTupleIntRules, thm := some ``subscrTupleIntRules_proven },
  { id := "bytecode-subscr-str-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_STR_INT", op "_BINARY_OP_SUBSCR_STR_INT", op "_GUARD_NOS_COMPACT_ASCII", op "BINARY_OP_SUBSCR_USTR_INT", op "_BINARY_OP_SUBSCR_USTR_INT"]
    statement := "BINARY_OP_SUBSCR_STR_INT and the 3.15 BINARY_OP_SUBSCR_USTR_INT equal BINARY_OP for [] on every stack, given unicode_subscript; and they answer the one-character str at a non-negative compact in-range index of an ASCII str (STR_INT) or of any str whose character there is ASCII (USTR_INT), exiting on every other stack."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:564-568, :1185-1228"
    status := .proven, prop := ``SubscrStrIntRules, thm := some ``subscrStrIntRules_proven },
  { id := "bytecode-compare-float", pyFile := "Python/bytecodes.c"
    pyFns := [op "COMPARE_OP_FLOAT", op "_COMPARE_OP_FLOAT"]
    statement := "COMPARE_OP_FLOAT equals COMPARE_OP on every stack for the operand the compiler emits, NaN, infinities and signed zeros included, given float_richcompare; and on two floats it answers the IEEE-754 relation oparg >> 5 of left with right, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3253, :3262-3278; COMPARISON_BIT, Include/internal/pycore_code.h:523"
    status := .proven, prop := ``CompareFloatRules, thm := some ``compareFloatRules_proven },
  { id := "bytecode-compare-fused", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "COMPARE_OP with the bool-coercion bit is COMPARE_OP without it followed by TO_BOOL, on every stack and for every object model, a raising __lt__ or __bool__ included."
    source := "compiler contract: COMPARE_OP fuses TO_BOOL (oparg & 16); Python/bytecodes.c:3232-3249"
    status := .proven, prop := ``CompareFused, thm := some ``compareFused_proven
    notes := "Credits no row by itself: COMPARE_OP and _COMPARE_OP are credited through bytecode-compare-op, which includes this statement." },
  { id := "bytecode-compare-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "COMPARE_OP_INT", op "_COMPARE_OP_INT"]
    statement := "COMPARE_OP_INT equals COMPARE_OP on every stack for the operand the compiler emits, given long_richcompare; and on two compact ints it answers the comparison oparg >> 5 of left with right, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3256, :3280-3300"
    status := .proven, prop := ``CompareIntRules, thm := some ``compareIntRules_proven },
  { id := "bytecode-compare-str", pyFile := "Python/bytecodes.c"
    pyFns := [op "COMPARE_OP_STR", op "_COMPARE_OP_STR"]
    statement := "COMPARE_OP_STR equals COMPARE_OP for == and != on every stack, given unicode_compare_eq; and on two strs it answers a == b or a != b, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3259, :3302-3318"
    status := .proven, prop := ``CompareStrRules, thm := some ``compareStrRules_proven },
  { id := "bytecode-to-bool-generic", pyFile := "Python/bytecodes.c"
    pyFns := [op "TO_BOOL", op "_TO_BOOL"]
    statement := "Generic TO_BOOL pushes the truth value __bool__ or __len__ gives, and when either raises it pops the value and propagates the exception, for any object model."
    source := "Python/bytecodes.c:486-511"
    status := .proven, prop := ``ToBoolGeneric, thm := some ``toBoolGeneric_proven },
  { id := "bytecode-to-bool-specialized", pyFile := "Python/bytecodes.c"
    pyFns := [op "TO_BOOL_BOOL", op "TO_BOOL_INT", op "_TO_BOOL_INT", op "TO_BOOL_NONE", op "TO_BOOL_STR", op "_TO_BOOL_STR", op "TO_BOOL_LIST", op "_TO_BOOL_LIST", op "_GUARD_TOS_LIST"]
    statement := "TO_BOOL_BOOL, _INT, _NONE, _STR and _LIST equal TO_BOOL for every value on every stack, given the builtin bool slots; and each answers by itself on its own type (a compact int for TO_BOOL_INT since 3.15, None, a str, a list, a bool) and exits with the stack unchanged on every other value. TO_BOOL_STR's identity test against the empty-string singleton agreed with emptiness for all 77 constructors probed on 3.15.2 and main."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:514-589"
    status := .proven, prop := ``ToBoolRules, thm := some ``toBoolRules_proven },
  { id := "bytecode-fast-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_TOS_INT", op "_GUARD_NOS_INT", op "_GUARD_TOS_FLOAT", op "_GUARD_NOS_FLOAT",
              op "_GUARD_TOS_UNICODE", op "_GUARD_NOS_UNICODE", op "_GUARD_NOS_COMPACT_ASCII",
              op "_GUARD_TOS_LIST", op "_GUARD_NOS_LIST", op "_GUARD_NOS_TUPLE", op "_GUARD_TOS_TUPLE",
              op "_GUARD_TOS_SLICE", op "TO_BOOL_BOOL"]
    statement := "Each type guard of the BINARY_OP, COMPARE_OP, TO_BOOL and STORE_SUBSCR families passes, changing nothing, exactly on the values it asks for (a compact exact int, an exact float, an exact str, an exact ASCII str, an exact list, an exact tuple, a slice, a bool) and exits with the state unchanged on every other live value."
    source := "Python/bytecodes.c:514-517, :530-543, :564-578, :635-643, :768-776, :1230-1238"
    status := .proven, prop := ``GuardRules, thm := some ``guardRules_proven },
  { id := "bytecode-load-fast", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "LOAD_FAST and LOAD_FAST_BORROW push the local and change nothing else, for every state."
    source := "invariant: Python/bytecodes.c:283-291"
    status := .proven, prop := ``LoadFastPushes, thm := some ``loadFastPushes_proven
    notes := "Credits no row: LOAD_FAST and LOAD_FAST_BORROW are one branch-free read of a local, excluded as trivial: in the inventory." },
  { id := "bytecode-load-fast-check", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_FAST_CHECK"]
    statement := "LOAD_FAST_CHECK is LOAD_FAST on a bound local, and on an unbound one raises UnboundLocalError naming the variable with the stack and locals unchanged."
    source := "Python/bytecodes.c:271-281, UNBOUNDLOCAL_ERROR_MSG at Python/ceval_macros.h:399"
    status := .proven, prop := ``LoadFastCheckRules, thm := some ``loadFastCheckRules_proven },
  { id := "bytecode-load-clear-store", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_FAST_AND_CLEAR", op "STORE_FAST"]
    statement := "LOAD_FAST_AND_CLEAR pushes the local and unbinds it, and STORE_FAST then restores the state exactly, also for an unbound local."
    source := "PEP 709: comprehension inlining saves and restores a name; Python/bytecodes.c:293-296, :323-330"
    status := .proven, prop := ``LoadClearStoreRestores, thm := some ``loadClearStoreRestores_proven },
  { id := "bytecode-store-fast", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_FAST"]
    statement := "STORE_FAST moves the top of the stack into the local, and LOAD_FAST reads back what was stored."
    source := "invariant: Python/bytecodes.c:323-330"
    status := .proven, prop := ``StoreFastRules, thm := some ``storeFastRules_proven },
  { id := "bytecode-load-superinstructions", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_FAST_LOAD_FAST", op "LOAD_FAST_BORROW_LOAD_FAST_BORROW"]
    statement := "A load superinstruction is the two loads it replaces, high nibble first."
    source := "compiler contract: Python/flowgraph.c insert_superinstructions; Python/bytecodes.c:298-310"
    status := .proven, prop := ``SuperinstructionsExpand, thm := some ``superinstructionsExpand_proven },
  { id := "bytecode-store-superinstructions", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_FAST_STORE_FAST", op "STORE_FAST_LOAD_FAST"]
    statement := "A store superinstruction is the store then the second operation it replaces, including when both operands name the same local."
    source := "compiler contract: Python/bytecodes.c:336-357"
    status := .proven, prop := ``StoreSuperExpand, thm := some ``storeSuperExpand_proven },
  { id := "bytecode-delete-fast", pyFile := "Python/bytecodes.c"
    pyFns := [op "DELETE_FAST"]
    statement := "DELETE_FAST unbinds a bound local, and on an unbound one raises the same UnboundLocalError as LOAD_FAST_CHECK, with the stack unchanged."
    source := "Python/bytecodes.c:2354-2362"
    status := .proven, prop := ``DeleteFastRules, thm := some ``deleteFastRules_proven },
  { id := "bytecode-load-const", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "LOAD_CONST pushes co_consts[oparg] and LOAD_SMALL_INT pushes the int oparg."
    source := "Python/bytecodes.c:312-321"
    status := .proven, prop := ``LoadConstRules, thm := some ``loadConstRules_proven
    notes := "Credits no row: LOAD_CONST and LOAD_SMALL_INT return one constant with no branch, excluded as trivial: in the inventory." },
  { id := "bytecode-stack-drops", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "POP_TOP, END_FOR and POP_ITER drop their operands, END_SEND keeps the value and drops what was below it, and PUSH_NULL then POP_TOP changes nothing."
    source := "Python/bytecodes.c:359-361, :389-407, :428-434"
    status := .proven, prop := ``StackDrops, thm := some ``stackDrops_proven
    notes := "Credits no row: POP_TOP, POP_ITER, END_SEND and PUSH_NULL are branch-free moves excluded as trivial:, and END_FOR is credited through bytecode-end-for." },
  { id := "bytecode-copy", pyFile := "Python/bytecodes.c"
    pyFns := [op "COPY"]
    statement := "COPY n pushes a duplicate of the nth item from the top and changes nothing else."
    source := "Python/bytecodes.c:5906-5908"
    status := .proven, prop := ``CopyRules, thm := some ``copyRules_proven },
  { id := "bytecode-swap", pyFile := "Python/bytecodes.c"
    pyFns := [op "SWAP"]
    statement := "SWAP n exchanges the top with the nth item, and doing it twice changes nothing."
    source := "Python/bytecodes.c:5942-5947"
    status := .proven, prop := ``SwapRules, thm := some ``swapRules_proven },
  { id := "bytecode-jumps", pyFile := "Python/bytecodes.c"
    pyFns := [op "JUMP_FORWARD", op "JUMP_BACKWARD_NO_INTERRUPT", op "JUMP_BACKWARD", op "_CHECK_PERIODIC"]
    statement := "Fetched by the dispatch loop, JUMP_FORWARD and JUMP_BACKWARD_NO_INTERRUPT at offset p continue at the target Lib/dis.py's _get_jump_target reports (p + 1 + caches +/- the oparg dis accumulates over EXTENDED_ARG prefixes), with only instr_ptr and next_instr changed: stack, heap and a pending eval-breaker event (left for the innermost generator, bpo-30039) are untouched. JUMP_BACKWARD runs _CHECK_PERIODIC first: with nothing pending it jumps back, and when the pending handler raises it propagates that exception with the stack unchanged and without jumping."
    source := "Python/bytecodes.c:158-161, :3494-3496, :3544-3548, :3656-3664, :6054-6060; check_periodics, Python/ceval_macros.h:540-548; _get_jump_target and _unpack_opargs, Lib/dis.py"
    status := .proven, prop := ``JumpFull, thm := some ``jumpFull_proven },
  { id := "bytecode-branches", pyFile := "Python/bytecodes.c"
    pyFns := [op "POP_JUMP_IF_TRUE", op "POP_JUMP_IF_FALSE", op "POP_JUMP_IF_NONE", op "POP_JUMP_IF_NOT_NONE", op "_POP_JUMP_IF_TRUE", op "_POP_JUMP_IF_FALSE", op "_IS_NONE"]
    statement := "Each conditional branch jumps exactly when its condition holds, skips a NOT_TAKEN on fall-through, and pops the value it tested."
    source := "Python/bytecodes.c:3621-3654"
    status := .proven, prop := ``BranchRules, thm := some ``branchRules_proven },
  { id := "bytecode-unary-not", pyFile := "Python/bytecodes.c"
    pyFns := [op "UNARY_NOT"]
    statement := "UNARY_NOT flips a bool, doing it twice changes nothing, and `not x` (TO_BOOL then UNARY_NOT) pushes the negation of PyObject_IsTrue(x) or propagates its exception with x popped, for any object model."
    source := "Python/bytecodes.c:477-482, :505-512"
    status := .proven, prop := ``UnaryNotFull, thm := some ``unaryNotFull_proven },
  -- Specialized binary operators equal their generic form, over all stacks and all lawful models.
  { id := "bytecode-binary-op-add-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_ADD_INT", op "_BINARY_OP_ADD_INT"]
    statement := "BINARY_OP_ADD_INT steps as BINARY_OP for + and += on every stack and lawful model; and it answers left + right exactly when both operands and the sum are compact ints, exiting otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:672-685, :705; _PyCompactLong_Add, Objects/longobject.c:3870"
    status := .proven, prop := ``BinaryAddIntRules, thm := some ``binaryAddIntRules_proven },
  { id := "bytecode-binary-op-sub-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBTRACT_INT", op "_BINARY_OP_SUBTRACT_INT"]
    statement := "BINARY_OP_SUBTRACT_INT steps as BINARY_OP for every stack and lawful model; and it answers left - right exactly when both operands and the difference are compact ints, exiting otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:687-700, :708; Objects/longobject.c:3915"
    status := .proven, prop := ``BinarySubIntRules, thm := some ``binarySubIntRules_proven },
  { id := "bytecode-binary-op-mul-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_MULTIPLY_INT", op "_BINARY_OP_MULTIPLY_INT"]
    statement := "BINARY_OP_MULTIPLY_INT steps as BINARY_OP for every stack and lawful model; and it answers left * right exactly when both operands and the product are compact ints, exiting otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:657-670, :702; Objects/longobject.c:4362"
    status := .proven, prop := ``BinaryMulIntRules, thm := some ``binaryMulIntRules_proven },
  { id := "bytecode-binary-op-add-float", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_ADD_FLOAT", op "_BINARY_OP_ADD_FLOAT"]
    statement := "BINARY_OP_ADD_FLOAT steps as BINARY_OP for every stack and lawful model; and it answers the binary64 sum of two exact floats, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:798-816, :840"
    status := .proven, prop := ``BinaryAddFloatRules, thm := some ``binaryAddFloatRules_proven },
  { id := "bytecode-binary-op-sub-float", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBTRACT_FLOAT", op "_BINARY_OP_SUBTRACT_FLOAT"]
    statement := "BINARY_OP_SUBTRACT_FLOAT steps as BINARY_OP for every stack and lawful model; and it answers the binary64 difference left - right of two exact floats, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:818-836, :842"
    status := .proven, prop := ``BinarySubFloatRules, thm := some ``binarySubFloatRules_proven },
  { id := "bytecode-binary-op-mul-float", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_MULTIPLY_FLOAT", op "_BINARY_OP_MULTIPLY_FLOAT"]
    statement := "BINARY_OP_MULTIPLY_FLOAT steps as BINARY_OP for every stack and lawful model; and it answers the binary64 product of two exact floats, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:778-796, :838"
    status := .proven, prop := ``BinaryMulFloatRules, thm := some ``binaryMulFloatRules_proven },
  { id := "bytecode-binary-op-add-unicode", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_ADD_UNICODE", op "_BINARY_OP_ADD_UNICODE"]
    statement := "BINARY_OP_ADD_UNICODE steps as BINARY_OP for every stack and lawful model; and it answers the concatenation left + right of two exact strs, exiting with the stack unchanged otherwise."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:945-963"
    status := .proven, prop := ``BinaryAddUnicodeRules, thm := some ``binaryAddUnicodeRules_proven },
  { id := "bytecode-binary-op-subscr-list-int", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_LIST_INT", op "_BINARY_OP_SUBSCR_LIST_INT"]
    statement := "BINARY_OP_SUBSCR_LIST_INT steps as BINARY_OP (NB_SUBSCR) for every stack of live values and every lawful model, any index; and on an exact list and a compact int it answers the item, a negative index counting from the end, exiting on any other stack or an index outside the list."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:1134-1162"
    status := .proven, prop := ``SubscrListIntRules, thm := some ``subscrListIntRules_proven },
  -- The unary uops and the tier-2 arithmetic uops (SpecTier2.lean).
  { id := "bytecode-unary-uops", pyFile := "Python/bytecodes.c"
    pyFns := [op "_UNARY_NEGATIVE", op "_UNARY_INVERT"]
    statement := "_UNARY_NEGATIVE and _UNARY_INVERT push the result of PyNumber_Negative/PyNumber_Invert with the operand above it, or propagate the call's exception with the operand kept (ERROR_NO_POP), for every object model and operand; UNARY_NEGATIVE and UNARY_INVERT are each that uop followed by POP_TOP on every stack."
    source := "Python/bytecodes.c:451-461, :604-614"
    status := .proven, prop := ``UnaryUopRules, thm := some ``unaryUopRules_proven
    notes := "Wrong functions rejected by the statement: popping the operand when __neg__ raises (the 3.14 ERROR_IF form), pushing the result without the operand above it (the macro's POP_TOP would then drop the result), calling __invert__ for _UNARY_NEGATIVE. Which of the first two runs is not visible from Python (the handler unwinds the stack either way); the values are smoke-tested on 3.15.2: -x and ~x of ints, bools, floats and a class whose __neg__ raises match bytecode_diff.py's cases." },
  { id := "bytecode-unary-negative-float-inplace", pyFile := "Python/bytecodes.c"
    pyFns := [op "_UNARY_NEGATIVE_FLOAT_INPLACE"]
    statement := "The tier-2 _UNARY_NEGATIVE_FLOAT_INPLACE on an exact float x pushes -x (sign bit flipped: 0.0 gives -0.0, a NaN keeps its payload) with NULL above it and cannot fail; with the POP_TOP after it, it is _UNARY_NEGATIVE + POP_TOP for every object model whose float negation is float_neg, as the builtin model's is. The operand object is reused, which the optimizer allows only for a uniquely referenced operand, so only the value is observable."
    source := "Python/bytecodes.c:465-475; float_neg, Objects/floatobject.c:807-812"
    status := .proven, prop := ``NegFloatInplaceRules, thm := some ``negFloatInplaceRules_proven
    notes := "Smoke-tested on 3.15.2 built with --enable-experimental-jit=interpreter (the default build has no tier 2): -(x * 1.0) in a warm loop ran this uop (seen in _opcode.get_executor) and gave the bits of the default build for 0.0, -0.0, ±inf, ±nan, subnormals and ±1e308. Wrong functions rejected: 0.0 - x (gives +0.0 for 0.0), returning x unchanged, pushing the result without the NULL slot." },
  { id := "bytecode-overflowed-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOS_OVERFLOWED", op "_GUARD_TOS_OVERFLOWED"]
    statement := "_GUARD_NOS_OVERFLOWED and _GUARD_TOS_OVERFLOWED, on the exact int their assert requires, pass with nothing changed exactly when the int is compact (one 30-bit digit) and exit with the state unchanged otherwise, so on an exact int each is the _GUARD_NOS_INT/_GUARD_TOS_INT it replaces in a trace."
    source := "Python/bytecodes.c:645-655; Python/optimizer_bytecodes.c:207-229"
    status := .proven, prop := ``OverflowedGuardRules, thm := some ``overflowedGuardRules_proven
    notes := "Smoke-tested on the tier-2 build with ints at 2**30 - 1, 2**30, -(2**30 - 1), -2**30 flowing through a warm (x + 0) + y loop (the trace held _GUARD_NOS_OVERFLOWED): results equal the default build. Wrong functions rejected: passing a two-digit int (would run the compact-int uop on it), exiting on a compact int, testing 'non-negative compact' (exits on -1)." },
  { id := "bytecode-int-inplace", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_ADD_INT_INPLACE", op "_BINARY_OP_SUBTRACT_INT_INPLACE", op "_BINARY_OP_MULTIPLY_INT_INPLACE",
              op "_BINARY_OP_ADD_INT_INPLACE_RIGHT", op "_BINARY_OP_SUBTRACT_INT_INPLACE_RIGHT", op "_BINARY_OP_MULTIPLY_INT_INPLACE_RIGHT"]
    statement := "Each tier-2 compact-int _INPLACE uop, on compact operands a (left) and b (right) and for both answers of _Py_IsImmortal(target): a non-immortal target with a result that is not a small int (-5..1024) and fits one digit is overwritten, its slot reading the result; an immortal target or a small-int result takes FUNC and leaves both operands; a result beyond one digit exits; and with the two pops after it the uop is _BINARY_OP_ADD_INT/_SUBTRACT_INT/_MULTIPLY_INT whenever the result is compact. The 64-bit unsigned one-digit test of INT_INPLACE_OP is proved equal to _PyLong_IsCompact on every value the operations can produce."
    source := "Python/bytecodes.c:711-766; INT_INPLACE_OP, Python/ceval_macros.h:650-679; _PY_IS_SMALL_INT, Include/internal/pycore_long.h:67-68"
    status := .proven, prop := ``IntInplaceRules, thm := some ``intInplaceRules_proven
    notes := "Identity: the target object is reused only when the optimizer proved it uniquely referenced, and a small-int result always comes from FUNC (the cached singleton, as in the generic path), so only values are observable; the model's ints are values. Smoke-tested on the tier-2 build (all six uops seen in executors) with operands 0, ±1, ±5, -6, 1023-1025, 2**29, 2**15, ±46341, ±(2**30 - 1), ±2**30 against the default build, and a keep-list check that ints held elsewhere never change (0 corrupted of 20000). Wrong functions rejected: writing the digit without the one-digit test (2**30 - 1 + 1 would read 0), writing a small-int result in place (would corrupt the cached singleton), treating the left operand as the target in the _RIGHT forms (the l slot pins it)." },
  { id := "bytecode-float-inplace", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_ADD_FLOAT_INPLACE", op "_BINARY_OP_SUBTRACT_FLOAT_INPLACE", op "_BINARY_OP_MULTIPLY_FLOAT_INPLACE",
              op "_BINARY_OP_ADD_FLOAT_INPLACE_RIGHT", op "_BINARY_OP_SUBTRACT_FLOAT_INPLACE_RIGHT", op "_BINARY_OP_MULTIPLY_FLOAT_INPLACE_RIGHT"]
    statement := "Each tier-2 float _INPLACE uop on exact floats a (left) and b (right) leaves the binary64 a + b, a - b or a * b as res, NULL in the target's slot and the other operand as it was; with the two pops after it, it is _BINARY_OP_ADD_FLOAT/_SUBTRACT_FLOAT/_MULTIPLY_FLOAT. NaN sign and payload are outside the model."
    source := "Python/bytecodes.c:845-896; FLOAT_INPLACE_OP, Python/ceval_macros.h:599-613"
    status := .proven, prop := ``FloatInplaceRules, thm := some ``floatInplaceRules_proven
    notes := "Smoke-tested on the tier-2 build ((x * 1.0) op y and y op (x * 1.0) in warm loops; all six seen in executors) over 0.0, -0.0, ±1, ±1e308, ±5e-324, ±inf, ±nan, 0.1: bits equal the default build except nan + (-nan) and nan * (-nan) in the _RIGHT forms, where GCC's operand order gives the other NaN (scope note in FloatInplace). Wrong functions rejected: right - left in the _RIGHT subtraction, NULL in the wrong slot, a result rounded through float32." },
  { id := "bytecode-truediv-float-tier2", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_TRUEDIV_FLOAT", op "_BINARY_OP_TRUEDIV_FLOAT_INPLACE", op "_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT"]
    statement := "The three tier-2 float division uops on exact floats a and b: a divisor that is not zero (NaN and infinities included) leaves the binary64 quotient a / b with the uop's l and r slots, and with the two pops after it each is the generic BINARY_OP for / of the builtin object model; a zero divisor (0.0 or -0.0) raises ZeroDivisionError('float division by zero') with both operands kept on the stack (ERROR_NO_POP)."
    source := "Python/bytecodes.c:900-943; FLOAT_INPLACE_DIVOP, Python/ceval_macros.h:617-637; float_div, Objects/floatobject.c:572-584"
    status := .proven, prop := ``TruedivTier2Rules, thm := some ``truedivTier2Rules_proven
    notes := "The narrowed form of the refuted bytecode-truediv-float-zero-msg*: agreement with the generic / holds exactly off a zero divisor. Wrong functions rejected on the tier-2 build (the reproducer of bytecode-truediv-float-zero-msg drives all three in warm loops): testing divisor == 0 by bits (-0.0 also raises), returning an inf for a zero divisor, raising float_div's message (the observed message is 'float division by zero'); non-zero quotients matched the default build in the smoke test. Popping the operands on the error is rejected by the statement but not visible from Python." },
  { id := "bytecode-truediv-float-zero-msg", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_TRUEDIV_FLOAT"]
    statement := "_BINARY_OP_TRUEDIV_FLOAT followed by the two pops behaves as the generic BINARY_OP for / on every pair of floats. It does not: on a zero divisor it raises ZeroDivisionError('float division by zero'), the message float_div had before 3.14, where the generic path (float_div) now raises ZeroDivisionError('division by zero')."
    source := "invariant: a tier-2 uop refines the instruction it replaces; Python/bytecodes.c:907-911; Objects/floatobject.c:577-581"
    status := .refuted, prop := ``TruedivFloatAgrees, thm := some ``truedivFloatAgrees_refuted
    bug := some "bytecode-truediv-float-zero-msg" },
  { id := "bytecode-truediv-float-zero-msg-inplace", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_TRUEDIV_FLOAT_INPLACE"]
    statement := "_BINARY_OP_TRUEDIV_FLOAT_INPLACE followed by the two pops behaves as the generic BINARY_OP for / on every pair of floats. It does not: FLOAT_INPLACE_DIVOP raises ZeroDivisionError('float division by zero') on a zero divisor, the generic path 'division by zero'."
    source := "invariant: a tier-2 uop refines the instruction it replaces; Python/ceval_macros.h:628-633; Objects/floatobject.c:577-581"
    status := .refuted, prop := ``TruedivFloatInplaceAgrees, thm := some ``truedivFloatInplaceAgrees_refuted
    bug := some "bytecode-truediv-float-zero-msg" },
  { id := "bytecode-truediv-float-zero-msg-inplace-right", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT"]
    statement := "_BINARY_OP_TRUEDIV_FLOAT_INPLACE_RIGHT followed by the two pops behaves as the generic BINARY_OP for / on every pair of floats. It does not, for the same message."
    source := "invariant: a tier-2 uop refines the instruction it replaces; Python/ceval_macros.h:628-633; Objects/floatobject.c:577-581"
    status := .refuted, prop := ``TruedivFloatInplaceRightAgrees, thm := some ``truedivFloatInplaceRightAgrees_refuted
    bug := some "bytecode-truediv-float-zero-msg" },
  -- Stack effects against the generated metadata.
  { id := "bytecode-stack-effects", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "Every opcode that completes in the same frame pops exactly _PyOpcode_num_popped(op, oparg) values and pushes _PyOpcode_num_pushed(op, oparg), leaving the rest of the stack unchanged, for every stack and oparg."
    source := "invariant: stack effect matches Include/internal/pycore_opcode_metadata.h (stack_effect / flowgraph.c)"
    status := .open, prop := ``StackEffects
    notes := "Withdrawn from proven. stackEffects_proven covers ten opcodes and reads only the (pop, push) annotation of the stk wrapper, so it holds for any body. The prop is that sample, not the statement. A real proof needs the effect of each body, including the opcodes that peek and dispatch." },
  { id := "bytecode-send-gen-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "SEND_GEN", op "_SEND_GEN_FRAME", op "_PUSH_FRAME"]
    statement := "SEND_GEN steps as the generic SEND. It does not: the generic path runs the generator frame through _PyEval_EvalFrame (gen_send_ex2), which enters start_frame and enforces the Python recursion limit, while SEND_GEN's _PUSH_FRAME pushes the generator frame with no _CHECK_RECURSION_REMAINING, so a deep resume that the generic form stops with RecursionError proceeds."
    source := "invariant: specialized opcode refines its generic form"
    status := .refuted, prop := ``SendGenAgrees, thm := some ``sendGenAgrees_refuted
    bug := some "bytecode-push-frame-gen-recursion" }
  ,
  { id := "bytecode-call-alloc-abstract", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_ALLOC_AND_ENTER_INIT", op "_CHECK_OBJECT", op "_ALLOCATE_OBJECT", op "_CREATE_INIT_FRAME"]
    statement := "Calling a class with a non-empty __abstractmethods__ always raises TypeError without allocating. It does not once specialized to CALL_ALLOC_AND_ENTER_INIT, which allocates with PyType_GenericAlloc and skips object_new's abstract-class check."
    source := "invariant: the specialized call refines the generic one, which reaches object_new"
    status := .refuted, prop := ``AbstractNeverAllocates, thm := some ``abstractNeverAllocates_refuted
    bug := some "bytecode-call-alloc-abstract" },
  { id := "bytecode-flineno-stack-swap", pyFile := "Objects/frameobject.c"
    pyFns := ["stack_swap", "mark_stacks", "compatible_stack", "frame_lineno_set_impl", "push_value",
              "pop_value", "top_of_stack", "peek", "pop_to_level", "compatible_kind"]
    statement := "mark_stacks's stack_swap computes a 64-bit stack. It does not: stack_swap is declared to return Kind (32-bit), truncating the stack, so a f_lineno jump analysed over a >32-bit stack (deep nesting with a SWAP) is approved wrongly and the interpreter resumes with a corrupt stack."
    source := "invariant: f_lineno from a trace function must not corrupt the interpreter"
    status := .refuted, prop := ``FrameObj.StackSwapKeepsStack, thm := some ``FrameObj.stackSwapKeepsStack_refuted
    bug := some "bytecode-flineno-stack-swap-truncation" },
  { id := "bytecode-flineno-swap-overflow", pyFile := "Objects/frameobject.c"
    pyFns := ["stack_swap"]
    statement := "An OVERFLOWED stack stays OVERFLOWED across a SWAP in the jump analysis. It does not: stack_swap's 32-bit truncation turns OVERFLOWED (-1) into a positive stack of invalid kinds, losing the 'too deep to analyze' marker."
    source := "invariant: OVERFLOWED is absorbing (push_value/pop_value preserve it)"
    status := .refuted, prop := ``FrameObj.SwapKeepsOverflowed, thm := some ``FrameObj.swapKeepsOverflowed_refuted
    bug := some "bytecode-flineno-stack-swap-truncation" },
  { id := "bytecode-flineno-null-on-stack", pyFile := "Objects/frameobject.c"
    pyFns := ["mark_stacks", "compatible_stack", "frame_lineno_set_impl"]
    statement := "The jump analysis never lets a jump land where a NULL on the eval stack is required to be an object. It does: LOAD_SPECIAL's self_or_null slot is modelled as Object, so a jump into a `with` body is approved and the interpreter reads a NULL as an object (segfault on 3.15.2 and main)."
    source := "invariant: f_lineno from a trace function must not corrupt the interpreter"
    status := .refuted, prop := ``FrameObj.JumpKeepsObjects, thm := some ``FrameObj.jumpKeepsObjects_refuted
    bug := some "bytecode-flineno-null-on-stack" },
  { id := "bytecode-flineno-iter-index-as-object", pyFile := "Objects/frameobject.c"
    pyFns := ["mark_stacks", "compatible_kind", "compatible_stack", "first_line_not_before",
              "frame_lineno_set_impl", "push_value", "pop_value", "top_of_stack", "peek"]
    statement := "No approved f_lineno jump keeps the second output of GET_ITER in a slot the target needs to be an object, for every function. It does: that slot holds a tagged index or NULL (Python/ceval.c:1136, :1139), mark_stacks gives it the kind Iterator, and compatible_kind lets Iterator flow into Object, so a jump from a for body to a line that resumes mid-expression lands on BUILD_LIST with the index as an operand (segfault on 3.15.2 and main; 3.14.7 had one slot there and rejected that target)."
    source := "invariant: f_lineno from a trace function must not corrupt the interpreter"
    status := .refuted, prop := ``FrameObj.JumpKeepsIterIndex, thm := some ``FrameObj.jumpKeepsIterIndex_refuted
    bug := some "bytecode-flineno-iter-index-as-object" },
  { id := "bytecode-anext-default-restarts-await", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_getiter", "anextawaitable_iternext"]
    statement := "await anext(a, default) awaits a.__anext__() once, like await a.__anext__(). It does not when __anext__ returns a non-coroutine awaitable: anextawaitable_iternext rebuilds the iterator via __await__ on every resume, so a multi-step __await__ never finishes."
    source := "Doc/library/functions.rst: anext returns the next item, or default if exhausted"
    status := .refuted, prop := ``IterObj.AnextAwaitsOnce, thm := some ``IterObj.anextAwaitsOnce_refuted
    bug := some "bytecode-anext-default-restarts-await" },
  -- iterobject / enumobject / cellobject properties.
  { id := "bytecode-iter-exhausted-sticky", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_iternext"]
    statement := "Once iter(seq) is exhausted (it_seq == NULL) it returns NULL without calling __getitem__ again, for every sequence."
    source := "iter_iternext, Objects/iterobject.c:52-83"
    status := .proven, prop := ``IterObj.IterExhaustedSticky, thm := some ``IterObj.iterExhaustedSticky_proven },
  { id := "bytecode-iter-step", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_iternext"]
    statement := "iter(seq).__next__() advances the index by one on success, stops permanently on IndexError or StopIteration, and leaves the iterator unchanged (retryable) on any other exception, for every __getitem__."
    source := "iter_iternext, Objects/iterobject.c:52-83"
    status := .proven, prop := ``IterObj.IterStep, thm := some ``IterObj.iterStep_proven },
  { id := "bytecode-calliter-ends", pyFile := "Objects/iterobject.c"
    pyFns := ["calliter_iternext"]
    statement := "iter(callable, sentinel) ends permanently on a sentinel match or StopIteration, and keeps running on any other exception, for every callable and comparison."
    source := "calliter_iternext, Objects/iterobject.c:223-254"
    status := .proven, prop := ``IterObj.CalliterEnds, thm := some ``IterObj.calliterEnds_proven },
  { id := "bytecode-enum-counts", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_next", "enum_next_long", "increment_longindex_lock_held"]
    statement := "enumerate(iterable, start) yields the indices start, start+1, ... for every start and length, across the Py_ssize_t fast path and the PyLong slow path and their switch at PY_SSIZE_T_MAX."
    source := "enum_next/enum_next_long, Objects/enumobject.c:179-272"
    status := .proven, prop := ``IterObj.EnumCounts, thm := some ``IterObj.enumCounts_proven
    notes := "The indices alone; bytecode-enum-next-any and bytecode-enum-numbers have the iterator, the items and the failures." },
  { id := "bytecode-pycell-new", pyFile := "Objects/cellobject.c"
    pyFns := ["PyCell_New"]
    statement := "PyCell_New(obj) returns a new cell: an address where there was no cell before, which holds obj, that very object, or is empty when obj is NULL; every other cell is as it was. So two calls give two cells, and a write to one is not seen in the other. When the memory cannot be allocated the result is a MemoryError and nothing has changed."
    source := "PyCell_New, Objects/cellobject.c:11-22; docs: c-api/cell"
    status := .proven, prop := ``CellObj.PyCellNewAny, thm := some ``CellObj.pyCellNewAny_proven
    notes := "CellObj.lean pyCellNew, over any allocator that gives an address not in use or fails. pyCellNew_unique: only this function satisfies the statement. Refuted there: one cell for all calls, no cell for NULL, the value not kept, a cell without memory. Reference counts and GC tracking have no part in it. Difftest typeobj_func_diff.py calls PyCell_New itself." },
  { id := "bytecode-cell-new", pyFile := "Objects/cellobject.c"
    pyFns := ["cell_new", "PyCell_New"]
    statement := "types.CellType(*args, **kwargs): any keyword gives TypeError('cell() takes no keyword arguments'), whatever the arguments are; then more than one argument gives TypeError('cell expected at most 1 argument, got N'); neither makes a cell. Otherwise the result is that of PyCell_New: a new cell that holds the argument, that very object, or an empty one for no argument, or a MemoryError."
    source := "cell_new, Objects/cellobject.c:37-53; _PyArg_NoKeywords and PyArg_UnpackTuple, Python/getargs.c:2835-2959; docstring of cell"
    status := .proven, prop := ``CellObj.CellNewAny, thm := some ``CellObj.cellNewAny_proven
    notes := "CellObj.lean cellNew. cellNew_unique: only this function satisfies the statement. Refuted there: the count before the keywords, another exception, extra arguments ignored, cell() refused, an empty dict of keywords refused. As in every call from Python, args is a tuple and kwargs NULL or a dict: the SystemErrors for anything else, which only C code can cause, are not modelled. Difftest typeobj_func_diff.py." },
  -- Frame-switching and unwinding invariants.
  { id := "bytecode-return-value", pyFile := "Python/bytecodes.c"
    pyFns := [op "RETURN_VALUE", op "_RETURN_VALUE", "_PyEval_FrameClearAndPop", "clear_thread_frame", "clear_gen_frame"]
    statement := "RETURN_VALUE pops the frame, restores the Python recursion budget, and resumes the caller at instr_ptr + return_offset with the returned value on top, for every caller stack; from a generator's frame it also marks the generator FRAME_CLEARED, gives tstate->exc_info back to the item below the generator's, clears the generator's handled exception and drops its frame's locals."
    source := "RETURN_VALUE, Python/bytecodes.c:1573-1593; clear_gen_frame and _PyEval_FrameClearAndPop, Python/ceval.c:2001-2030"
    status := .proven, prop := ``ReturnValueRules, thm := some ``returnValueRules_proven
    notes := "clear_thread_frame only drops the frame's references and pops the data stack: the machine has no reference counts, finalizers or PyFrameObject, so the frame object's take_ownership copy (sys._getframe, tracebacks) is out of scope. clear_gen_frame's 3.15 store of generator_return_kind = GENERATOR_RETURN is what gen_send_ex2 reads to tell a return from a yield; the machine tells them apart by the frame state it sets here." },
  { id := "bytecode-unwind-to-handler", pyFile := "Python/bytecodes.c"
    pyFns := ["get_exception_handler", "scan_back_to_entry_start", "skip_to_next_entry"]
    statement := "exception_unwind truncates the stack to the handler's recorded depth, pushes lasti if the entry says so, pushes the exception, and jumps to the handler; every value below the recorded level survives."
    source := "exception_unwind, Python/bytecodes.c:6485-6524; get_exception_handler, Python/ceval.h:457-510"
    status := .proven, prop := ``UnwindToHandler, thm := some ``unwindToHandler_proven },
  { id := "bytecode-unwind-no-handler", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "With no handler, exception_unwind pops the frame, restores the recursion budget, and continues the search in the caller; the frame's own stack is discarded."
    source := "exception_unwind / exit_unwind, Python/bytecodes.c:6493-6577"
    status := .proven, prop := ``UnwindNoHandler, thm := some ``unwindNoHandler_proven },
  { id := "bytecode-unwind-exit", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "With no handler in the last frame above the entry frame, _PyEval_EvalFrameDefault returns NULL with the exception set, leaving the heap as it was."
    source := "exit_unwind, Python/bytecodes.c:6543-6573"
    status := .proven, prop := ``UnwindExit, thm := some ``unwindExit_proven },
  { id := "bytecode-exc-info-nests", pyFile := "Python/bytecodes.c"
    pyFns := [op "POP_EXCEPT"]
    statement := "PUSH_EXC_INFO then POP_EXCEPT restores tstate->exc_info->exc_value, so except blocks nest: the handled exception after a block is the one before it."
    source := "PUSH_EXC_INFO/POP_EXCEPT, Python/bytecodes.c:1911-1916, :4213-4226"
    status := .proven, prop := ``ExcInfoNests, thm := some ``excInfoNests_proven },
  { id := "bytecode-for-iter-exhausted", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "FOR_ITER on an exhausted iterator jumps over END_FOR with iter and index_or_null left on the stack for the POP_ITER at the target, with the runtime the last step left, for every iterator and both forms of the slot."
    source := "_FOR_ITER, Python/bytecodes.c:3810-3821"
    status := .proven, prop := ``ForIterExhausted, thm := some ``forIterExhausted_proven
    notes := "Credits no row by itself: FOR_ITER and _FOR_ITER are credited through bytecode-for-iter, which includes this statement." },
  { id := "bytecode-for-iter-next", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "FOR_ITER with a next item writes the new index_or_null back to its slot and pushes the item above it, with the runtime the step left, for every iterator."
    source := "_FOR_ITER, Python/bytecodes.c:3810-3821; _PyForIter_VirtualIteratorNext, Python/ceval.c:3709-3739"
    status := .proven, prop := ``ForIterNext, thm := some ``forIterNext_proven
    notes := "Credits no row by itself: FOR_ITER is credited through bytecode-for-iter, which includes this statement." },
  { id := "bytecode-for-iter", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER", op "_FOR_ITER"]
    statement := "FOR_ITER over an iterator object (NULL slot) calls tp_iternext once: an item is pushed above both slots with the runtime that one call left, NULL with no exception ends the loop (jump over END_FOR, both slots kept), StopIteration ends it the same way after clearing, and any other exception propagates with both slots kept (ERROR_NO_POP); over an exact list or tuple with a tagged index it pushes item i of the sequence as it is now and tags i + 1, or ends past the end; for every object model, so for stateful and Python-level __next__."
    source := "_FOR_ITER, Python/bytecodes.c:3810-3823; _PyForIter_VirtualIteratorNext, Python/ceval.c:3709-3739"
    status := .proven, prop := ``ForIterRules, thm := some ``forIterRules_proven },
  { id := "bytecode-binary-op", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP", op "_BINARY_OP"]
    statement := "BINARY_OP calls _PyEval_BinaryOps[oparg](lhs, rhs) with lhs the second value and replaces both operands with the result, and when the slot raises it propagates the exception with both operands still on the stack (ERROR_NO_POP); for every object model, oparg and operands."
    source := "Python/bytecodes.c:5924-5940"
    status := .proven, prop := ``BinaryOpRules, thm := some ``binaryOpRules_proven },
  { id := "bytecode-compare-op", pyFile := "Python/bytecodes.c"
    pyFns := [op "COMPARE_OP", op "_COMPARE_OP"]
    statement := "COMPARE_OP calls PyObject_RichCompare(left, right, oparg >> 5) with left the second value and pushes the result, or with bit 16 its truth value as a bool; when either call raises both operands are popped and the exception propagates. With bit 16 it is COMPARE_OP without it followed by TO_BOOL. For every object model."
    source := "Python/bytecodes.c:3232-3251"
    status := .proven, prop := ``CompareOpFull, thm := some ``compareOpFull_proven },
  { id := "bytecode-push-exc-info", pyFile := "Python/bytecodes.c"
    pyFns := [op "PUSH_EXC_INFO"]
    statement := "PUSH_EXC_INFO makes the exception on top of the stack the handled one (exc_info->exc_value) and pushes the previous handled exception, or None, below it; followed by POP_EXCEPT it restores the previous one."
    source := "Python/bytecodes.c:4213-4226, :1911-1916"
    status := .proven, prop := ``PushExcInfoFull, thm := some ``pushExcInfoFull_proven },
  { id := "bytecode-raise-varargs", pyFile := "Python/bytecodes.c"
    pyFns := [op "RAISE_VARARGS"]
    statement := "RAISE_VARARGS 1 raises the top of the stack and RAISE_VARARGS 2 the second value with the top as its cause, through do_raise, popping the operands; RAISE_VARARGS 0 re-raises the handled exception through exception_unwind, or raises RuntimeError when there is none."
    source := "Python/bytecodes.c:1531-1542; do_raise, Python/ceval.c"
    status := .proven, prop := ``RaiseVarargsRules, thm := some ``raiseVarargsRules_proven },
  { id := "bytecode-create-init-frame", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CREATE_INIT_FRAME"]
    statement := "_CREATE_INIT_FRAME raises in the caller, with its operands consumed, no shim frame left, return_offset and the recursion counter untouched, when __init__'s frame cannot be built; otherwise the _Py_InitCleanup shim holding self becomes the frame __init__ returns to, the caller records return_offset 1 + INLINE_CACHE_ENTRIES_CALL, and one recursion unit is taken."
    source := "Python/bytecodes.c:4790-4813"
    status := .proven, prop := ``CreateInitFrameRules, thm := some ``createInitFrameRules_proven },
  { id := "bytecode-end-for", pyFile := "Python/bytecodes.c"
    pyFns := [op "END_FOR"]
    statement := "END_FOR is no_save_ip: dispatching it leaves frame->instr_ptr unchanged, where POP_TOP with the same body records its own address; then it pops its operand."
    source := "Python/bytecodes.c:393-398"
    status := .proven, prop := ``EndForRules, thm := some ``endForRules_proven },
  { id := "bytecode-frame-swap-shallow", pyFile := "Objects/frameobject.c"
    pyFns := ["stack_swap", "peek", "push_value", "top_of_stack"]
    statement := "On a stack of at most ten entries stack_swap(stack, n), for n from 1 to 10, is a swap: read back through peek at every depth from 1 to 21, the old entry n is on top, the old top is at depth n, and every other depth is unchanged, so the 32-bit narrowing of the return value loses nothing there. peek reads the entries in push order at those depths: kind 0 on the empty stack, and after a push_value that does not overflow, of a three-bit kind, a non-negative int64 with that kind at depth 1 and every earlier entry one deeper. top_of_stack is peek at depth 1 on every stack. As before, the model's truncating stack_swap equals its 64-bit computation whenever that result fits 32 bits."
    source := "peek and stack_swap, Objects/frameobject.c:1232-1249; push_value, :1207-1216; top_of_stack, :1226-1230"
    status := .proven, prop := ``FrameObj.StackSwapShallow, thm := some ``FrameObj.stackSwapShallow_proven },
  { id := "bytecode-frame-first-line", pyFile := "Objects/frameobject.c"
    pyFns := ["first_line_not_before"]
    statement := "For every table of lines and every request, first_line_not_before returns the smallest line of the table that is not before the request and below INT_MAX, or -1 when there is none; a line INT_MAX counts as absent."
    source := "first_line_not_before, Objects/frameobject.c:1606-1619"
    status := .proven, prop := ``FrameObj.FirstLineAll, thm := some ``FrameObj.firstLineAll_proven
    notes := "FrameObj.firstLine_unique: only this function satisfies the statement. Refuted in FrameStack.lean: -1 always, the greatest line, the first in table order, the smallest line after the request." },
  { id := "bytecode-frame-compatible-kind", pyFile := "Objects/frameobject.c"
    pyFns := ["compatible_kind"]
    statement := "For every pair of kinds: nothing is compatible with kind 0; everything but Null with Object; everything with Null; and any other kind only with itself."
    source := "compatible_kind, Objects/frameobject.c:1183-1195"
    status := .proven, prop := ``FrameObj.CompatibleKind, thm := some ``FrameObj.compatibleKind_proven
    notes := "FrameObj.compatibleKind_unique. Refuted: no rule for the other kinds, equality only, Null accepted as Object." },
  { id := "bytecode-frame-push-value", pyFile := "Objects/frameobject.c"
    pyFns := ["push_value"]
    statement := "For every int64 stack and three-bit kind: below 2^60 (at most 20 entries) push_value makes the kind the lowest digit in base 8 above the old stack; from 2^60 on, and for every negative stack (OVERFLOWED and UNINITIALIZED included), it returns OVERFLOWED."
    source := "push_value, Objects/frameobject.c:1197-1216"
    status := .proven, prop := ``FrameObj.PushValueAll, thm := some ``FrameObj.pushValueAll_proven
    notes := "The hypotheses are the C types (int64_t, a kind of three bits). FrameObj.pushValue_unique. Refuted: the push dropped, no overflow, UNINITIALIZED on overflow, a signed comparison." },
  { id := "bytecode-frame-stack-swap", pyFile := "Objects/frameobject.c"
    pyFns := ["stack_swap"]
    statement := "For every int64 stack and 1 <= n <= 11, stack_swap returns the low 32 bits of the swapped stack, zero extended: between 0 and 2^32, with the entries of the swap at depths 1 to 10 and the two low bits of entry 11, for OVERFLOWED too."
    source := "stack_swap, Objects/frameobject.c:1239-1249"
    status := .proven, prop := ``FrameObj.StackSwapAll, thm := some ``FrameObj.stackSwapAll_proven
    notes := "What it does, not what mark_stacks needs: bytecode-flineno-stack-swap and bytecode-flineno-swap-overflow refute that. Limit n <= 11: from 12 on `MASK << shift` shifts an int by more than its width, undefined in C, and the model shifts unbounded numbers. FrameObj.stackSwap_unique. Refuted: the 64-bit swap, no change, the entry copied to the top only, OVERFLOWED kept." },
  { id := "bytecode-frame-pop-to-level", pyFile := "Objects/frameobject.c"
    pyFns := ["pop_to_level"]
    statement := "For every int64 stack and level <= 21: level 0 gives the empty stack; a negative stack is returned as it is; otherwise entries are popped until the number is at most 7 * 8^(level-1) and no further, which for a stack of real entries (kinds 1 to 6) leaves its lowest `level` entries, or all of them when there are no more."
    source := "pop_to_level, Objects/frameobject.c:1251-1262"
    status := .proven, prop := ``FrameObj.PopToLevelAll, thm := some ``FrameObj.popToLevelAll_proven
    notes := "Limit level <= 21: beyond, the shift of max_item overflows int64_t. FrameObj.popToLevel_unique. Refuted: the stack unchanged, always empty, one entry too many popped, the top entries kept." },
  { id := "bytecode-frame-compatible-stack", pyFile := "Objects/frameobject.c"
    pyFns := ["compatible_stack"]
    statement := "For every pair of int64 stacks: false when either is negative; otherwise from_stack loses entries until, as a number, it is at most to_stack, and no more, and then the answer is true exactly when at every depth both have an entry or neither has, and the kinds are compatible."
    source := "compatible_stack, Objects/frameobject.c:1533-1552"
    status := .proven, prop := ``FrameObj.CompatibleStackAll, thm := some ``FrameObj.compatibleStackAll_proven
    notes := "The cut compares numbers, not depths: from [Lasti] to [Null] pops the entry and answers 0. FrameObj.compatibleStack_unique. Refuted: a negative target accepted, only the tops compared, the deeper stack not cut, the rest of the target ignored." },
  { id := "bytecode-frame-marklines", pyFile := "Objects/frameobject.c"
    pyFns := ["marklines"]
    statement := "For every line table, first line and length, marklines gives one entry per code unit: unit u has the line l exactly when an address range with line l starts there and the last range before it that has a line has another one (or none has); every other unit is -1."
    source := "marklines, Objects/frameobject.c:1580-1604; advance and get_line_delta, Objects/codeobject.c:597-643, :1181-1199, :1292-1301"
    status := .proven, prop := ``FrameObj.MarkLinesAll, thm := some ``FrameObj.markLinesAll_proven
    notes := "The ranges are those of the mirrored _PyLineTable_NextAddressRange. Limits: the int sum of the lines does not overflow; the NULL result of PyMem_New is in bytecode-frame-set-lineno. FrameObj.marklines_unique. Refuted in FrameLines.lean: every range marked, a range without a line resets the last line, each line marked once, nothing marked. Difftest frame_lines: co_lines() on random and standard library tables." },
  { id := "bytecode-frame-mark-stacks", pyFile := "Objects/frameobject.c"
    pyFns := ["mark_stacks"]
    statement := "For every code and exception table in which control goes to starts of instructions only: mark_stacks gives len + 1 stacks; a unit has a stack only if some path from the entry (empty stack) comes there, by the rule of each opcode, the EXTENDED_ARG prefixes and the handlers, and then it is the stack of such a path; every unit a path reaches has one, so the others are UNINITIALIZED; and where all paths to a unit agree, its stack is that one."
    source := "mark_stacks, Objects/frameobject.c:1315-1531; its asserts at :1364-1367, :1374-1375, :1381-1382, :1388-1393, :1410-1411, :1507-1511"
    status := .proven, prop := ``FrameObj.MarkStacksAll, thm := some ``FrameObj.markStacksAll_proven
    notes := "The hypothesis and the agreement of the paths are what the asserts say of compiled code; difftest frame_mark checks both on code objects of the standard library. The scan ends after at most len + 2 passes (go_done). Limits: a target outside the code, which the asserts exclude, is ignored; the failures of _PyCode_GetCode and PyMem_New are in bytecode-frame-set-lineno. The rules are those of the C code, not of the interpreter: see bytecode-flineno-null-on-stack and bytecode-flineno-iter-index-as-object. FrameObj.markStacks_unique. Refuted in FrameMark.lean: a single pass, no exception table, no Lasti entry, unreached units given the empty stack, Null taken for Object." },
  { id := "bytecode-frame-set-lineno", pyFile := "Objects/frameobject.c"
    pyFns := ["frame_lineno_set_impl"]
    statement := "For every value, event, code, frame and warning hook, frame.f_lineno = value makes its checks in this order, each with its exact text and with nothing changed: an exact int; a trace function running; the event (allowed, a call, a new frame, an event that is not a line, an unexpected one); 'lineno out of range'; 'line %d comes before the current code block'; '... after ...'; and a unit starting the smallest line not before the request whose stack the current one can become, else the message for the current stack or for the first such unit. The target is the one with the greatest stack, the first of them. Unbound locals give the RuntimeWarning 'assigning None to %d unbound local%s'; if it raises, that is the result and nothing is bound or popped, else every local unbound after it becomes None. Then the fewest entries are popped that bring the current stack (without the value a suspended frame yielded) to the target's or below, each popped Except entry becomes the handled exception (None clears it), f_lineno is 0 and instr_ptr is the target."
    source := "frame_lineno_set_impl, Objects/frameobject.c:1651-1843; explain_incompatible_stack, :1554-1578"
    status := .proven, prop := ``FrameObj.SetLinenoAll, thm := some ``FrameObj.setLinenoAll_proven
    notes := "Says which jumps are accepted and what they leave, not that the frame can go on (three refuted entries on this function). The warning is an arbitrary function of the frame; the stack to pop from is the one computed before it, as in C. When marklines cannot allocate, the setter returns -1 without an exception (PyMem_New at :1588-1591 without PyErr_NoMemory); when mark_stacks fails its exception is passed on. FrameObj.setLineno_unique. Refuted in FrameSet.lean: any value taken for a number, the range checked before the event, every event allowed, a raising warning ignored, no entry popped, locals left unbound. Difftest frame_set: every event but C_RAISE (17) and BRANCH (18), and every text but the two for a re-raising block and for unreachable current code, which are checked against the source only; ordinary code, suspended generators, warnings recorded, raised, and with a hook that binds a local." },
  { id := "bytecode-flineno-marklines-no-memoryerror", pyFile := "Objects/frameobject.c"
    pyFns := ["marklines", "frame_lineno_set_impl"]
    statement := "Whenever frame.f_lineno = value fails, an exception is set. It is not when marklines cannot allocate its array: it returns NULL without PyErr_NoMemory, and the assignment ends in SystemError 'error return without exception set'."
    source := "Doc/c-api/exceptions.rst: a failing function sets the error indicator; Objects/frameobject.c:1588-1591, :1741-1744"
    status := .refuted, prop := ``FrameObj.SetLinenoRaises, thm := some ``FrameObj.setLinenoRaises_refuted
    bug := some "bytecode-flineno-marklines-no-memoryerror" },
  { id := "bytecode-iter-setstate", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_setstate"]
    statement := "iter(seq).__setstate__(state), for every state and iterator: a non-int (float, str, an object with only __index__) is TypeError('an integer is required') and an int outside Py_ssize_t is OverflowError, both raised before the iterator is looked at and with nothing changed, exhausted or not; an exhausted iterator ignores a valid index; a live one takes max(0, state). So it never revives an exhausted iterator and never leaves a negative index."
    source := "iter_setstate, Objects/iterobject.c:128-140; PyLong_AsSsize_t, Objects/longobject.c:708-751"
    status := .proven, prop := ``IterObj.IterSetstate, thm := some ``IterObj.iterSetstate_proven },
  { id := "bytecode-iter-len-reduce", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_len", "iter_reduce", "iter_setstate"]
    statement := "iter(seq).__length_hint__() is never negative, whatever __len__ does to the iterator, and __reduce__ then iter(seq) and __setstate__(index) gives back the live iterator __reduce__ saw, for every index a seqiterobject can hold."
    source := "invariant: iter_len/iter_reduce/iter_setstate, Objects/iterobject.c:86-140"
    status := .proven, prop := ``IterObj.IterLenReduce, thm := some ``IterObj.iterLenReduce_proven },
  { id := "bytecode-iter-len-hint", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_len"]
    statement := "iter(seq).__length_hint__(), for every sequence, __len__ and iterator state: 0 for an exhausted iterator and NotImplemented for a sequence without a length slot, neither calling anything; an error from len(seq) propagates unchanged; otherwise max(0, len(seq) - index) with index read after __len__ returned (so a __len__ that moves the iterator is seen). For a list it equals the number of items the iterator still yields."
    source := "length_hint_doc, Objects/iterobject.c:107 (estimate of len(list(it))); iter_len :86-105"
    status := .proven, prop := ``IterObj.IterLenHint, thm := some ``IterObj.iterLenHint_proven },
  { id := "bytecode-iter-reduce", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_reduce"]
    statement := "iter(seq).__reduce__(), for every builtins mapping and iterator state: an error from looking up iter in the frame's builtins propagates, a missing iter is AttributeError('iter'), and otherwise the result is (builtins['iter'], (seq,), index) for a live iterator or (builtins['iter'], ((),)) for an exhausted one, judged on the iterator as the lookup left it (gh-101765)."
    source := "reduce_doc, Objects/iterobject.c:125; iter_reduce :110-123; _PyEval_GetBuiltin, Python/ceval.c:2651-2658"
    status := .proven, prop := ``IterObj.IterReduceProp, thm := some ``IterObj.iterReduceProp_proven },
  { id := "bytecode-anext-send-tuple-unpacked", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_send", "anextawaitable_proxy", "anextawaitable_getiter"]
    statement := "anext(aiter, default).send(v) sends v into the wrapped iterator, for every v. It does not when v is a tuple: anextawaitable_proxy passes v through PyObject_CallMethod(.., \"O\", v), which spreads a tuple into separate arguments, so send((1, 2)) calls it.send(1, 2) (TypeError on an async generator or coroutine)."
    source := "send_doc, Objects/iterobject.c:464-466: send 'arg' into the wrapped iterator"
    status := .refuted, prop := ``IterObj.AnextSendForwards, thm := some ``IterObj.anextSendForwards_refuted
    bug := some "bytecode-anext-send-tuple-unpacked" },
  { id := "bytecode-anext-send", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_send", "anextawaitable_proxy", "anextawaitable_getiter"]
    statement := "anext(aiter, default).send(v), for every awaitable, value and state: fetch the iterator of the wrapped awaitable afresh (its error passes untranslated), call its send with v as the one argument when v is not a tuple and with v's items when it is, and pass the result and every error through except StopAsyncIteration, which becomes StopIteration(default); a missing or non-callable send gives its AttributeError or TypeError."
    source := "send_doc, Objects/iterobject.c:464-466; the comment at :428-432"
    status := .proven, prop := ``IterObj.AnextSend, thm := some ``IterObj.anextSend_proven },
  { id := "bytecode-anext-throw", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_throw", "anextawaitable_proxy", "anextawaitable_getiter"]
    statement := "anext(aiter, default).throw(*args), for every argument tuple, awaitable and state: it.throw(*args) on the wrapped awaitable's iterator fetched afresh, with the results and errors of send, StopAsyncIteration becoming StopIteration(default)."
    source := "throw_doc, Objects/iterobject.c:469-476; the comment at :428-432"
    status := .proven, prop := ``IterObj.AnextThrow, thm := some ``IterObj.anextThrow_proven },
  { id := "bytecode-anext-close", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_close", "anextawaitable_proxy", "anextawaitable_getiter"]
    statement := "anext(aiter, default).close(), for every awaitable and state: it.close() with no arguments on the wrapped awaitable's iterator fetched afresh; an iterator without close gives its AttributeError; StopAsyncIteration becomes StopIteration(default)."
    source := "close_doc, Objects/iterobject.c:479-480; the comment at :428-432"
    status := .proven, prop := ``IterObj.AnextClose, thm := some ``IterObj.anextClose_proven },
  { id := "bytecode-anext-coroutine", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_iternext", "anextawaitable_getiter"]
    statement := "For a coroutine from __anext__ (state kept in the object), await anext(a, default) drives it to completion like await a.__anext__(), when it does not raise StopAsyncIteration."
    source := "anextawaitable_iternext, Objects/iterobject.c:370-408"
    status := .open, prop := ``IterObj.AnextCoroutine
    notes := "Proof did not survive; needs induction over runAnext and runAwait. The refuted bytecode-anext-default-restarts-await is the non-coroutine case." },
  { id := "bytecode-enum-reduce", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_reduce"]
    statement := "Pickling enumerate and rebuilding continues the count unbroken, in both the fast and the slow index state."
    source := "enum_reduce, Objects/enumobject.c:275-289"
    status := .proven, prop := ``IterObj.EnumReduce, thm := some ``IterObj.EnumAny.enumReduceCounter_proven
    notes := "About the counter alone; bytecode-enum-reduce-any has the body and bytecode-enum-numbers the whole loop." },
  { id := "bytecode-reversed-setstate", pyFile := "Objects/enumobject.c"
    pyFns := ["reversed_setstate", "reversed_len"]
    statement := "reversed.__setstate__ clamps the index to [-1, n-1] and leaves an exhausted iterator alone; __length_hint__ is then in [0, n]."
    source := "reversed_setstate/reversed_len, Objects/enumobject.c:466-520"
    status := .open, prop := ``IterObj.RevSetstate
    notes := "Proof did not survive; needs the clamp arithmetic of reversed_setstate." },
  { id := "bytecode-yield-suspends", pyFile := "Python/bytecodes.c"
    pyFns := [op "YIELD_VALUE", op "_YIELD_VALUE"]
    statement := "For every object model and state in the frame of generator a called from caller, with the generator's handled-exception item on top of exc_info: YIELD_VALUE saves the frame in the generator with instr_ptr advanced and its stack below the value, sets gi_frame_state to FRAME_SUSPENDED + oparg, puts exc_info back to the previous item with the generator's exc_value kept in the generator, gives the recursion counter back, and resumes the caller at instr_ptr + 2 (after the SEND or FOR_ITER and its cache) with the value on top; nothing raises."
    source := "Python/bytecodes.c:1851-1891"
    status := .proven, prop := ``YieldSuspends, thm := some ``yieldSuspends_proven
    notes := "_MAKE_HEAP_SAFE (:1566-1568) only changes the stackref's ownership tag, outside the model. generator_return_kind = GENERATOR_YIELD is what gen_send_ex2 reads; the model's genSendEx2 reads the frame state, which on one thread says the same." },
  -- frameobject stack analysis facts.,
  { id := "bytecode-frame-push-pop", pyFile := "Objects/frameobject.c"
    pyFns := ["pop_value", "top_of_stack"]
    statement := "For every value, pop_value removes exactly the lowest digit in base 8, which is top_of_stack: it undoes every push_value that does not overflow, the kind pushed being the top; the empty stack stays empty and OVERFLOWED stays OVERFLOWED."
    source := "pop_value/top_of_stack, Objects/frameobject.c:1218-1230"
    status := .proven, prop := ``FrameObj.PopValueAll, thm := some ``FrameObj.popValueAll_proven
    notes := "FrameObj.popValue_unique. Refuted in FrameStack.lean: two entries popped, nothing popped, a logical shift." },
  { id := "bytecode-lawful-builtin", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "The concrete object model satisfies Lawful, the laws every bytecode specialization theorem assumes, so those theorems hold of the model the difftest runs."
    source := "the hypothesis of bytecode-binary-op-*, bytecode-to-bool-specialized and bytecode-compare-*; Objects/abstract.c, Objects/longobject.c, Objects/floatobject.c, Objects/unicodeobject.c"
    status := .proven, prop := ``LawfulBuiltin, thm := some ``lawfulBuiltin_proven
    notes := "Two laws were restated to make them true: subscr needed the model's generic subscript to call PyObject_GetItem at the same depth, as _PyEval_BinaryOps[NB_SUBSCR] does, and the indexing laws now require the index to fit a Py_ssize_t, as indexSsize does." },
  { id := "bytecode-gap-str-percent", pyFile := "Objects/unicodeobject.c"
    pyFns := []
    statement := "str % args and bytes % args with a conversion in the template format their arguments."
    source := "PyUnicode_Format, unicode_format.c:1031; _PyBytes_FormatEx, bytesobject.c:618"
    status := .open, prop := ``FormatRuns
    notes := "The model has no conversions and faults. bytecode_diff.py exclusion: str-percent-conversion. Not started." },
  { id := "bytecode-gap-float-pow-complex", pyFile := "Objects/floatobject.c"
    pyFns := []
    statement := "A negative float to a non-integer power gives a complex."
    source := "float_pow, floatobject.c:686-803"
    status := .open, prop := ``FloatPowRuns
    notes := "The machine has no complex value and faults. bytecode_diff.py exclusion: float-pow-complex." },
  { id := "bytecode-gap-huge-shift", pyFile := "Objects/longobject.c"
    pyFns := []
    statement := "A nonzero int shifted left by 2**24 or more behaves as in long_lshift."
    source := "long_lshift, longobject.c"
    status := .open, prop := ``HugeShiftRuns
    notes := "The model faults rather than allocate. bytecode_diff.py exclusion: huge-shift." },
  { id := "bytecode-gap-huge-int-pow", pyFile := "Objects/longobject.c"
    pyFns := []
    statement := "int ** int with a large result behaves as in long_pow, including MemoryError."
    source := "long_pow, longobject.c"
    status := .open, prop := ``NotYetStated
    notes := "Allocation failure is not modelled. bytecode_diff.py exclusion: huge-int-pow." },
  { id := "bytecode-gap-huge-seq-repeat", pyFile := "Objects/abstract.c"
    pyFns := []
    statement := "A sequence repeated by a count past Py_ssize_t raises OverflowError, and an unallocatable repeat raises MemoryError."
    source := "sequence_repeat, abstract.c:1147-1163"
    status := .open, prop := ``NotYetStated
    notes := "PyNumber_AsSsize_t overflow and allocation failure are not modelled. bytecode_diff.py exclusion: huge-seq-repeat." },
  { id := "bytecode-gap-is-on-immediates", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "`is` on ints, floats and strs agrees with CPython."
    source := "IS_OP, Py_Is"
    status := .open, prop := ``NotYetStated
    notes := "Those values have no address in the machine: IS_OP asks the Rt.sameImmediate oracle for two equal ones (bytecode-is-op), and the difftest's runtime answers false, while CPython's answer depends on its small-int cache, interning, constant merging and on copies of one object. bytecode_diff.py exclusion: is-on-immediates." },
  { id := "bytecode-is-op", pyFile := "Python/bytecodes.c"
    pyFns := [op "IS_OP", op "_IS_OP"]
    statement := "IS_OP replaces both operands by the bool of Py_Is(left, right) ^ oparg, for any two values: heap objects are identical exactly when they share an address, differing values never are, equal singletons (None, bools, builtin types and functions) always are, and two equal ints, floats, strs or bytes are as the runtime's sameImmediate oracle says, not by value equality."
    source := "Python/bytecodes.c:3320-3328; Py_Is, Include/object.h:185"
    status := .proven, prop := ``IsOpRules, thm := some ``isOpRules_proven },
  { id := "bytecode-gap-set-iteration-order", pyFile := "Objects/setobject.c"
    pyFns := []
    statement := "Set iteration order agrees with CPython."
    source := "set_next, setobject.c"
    status := .open, prop := ``NotYetStated
    notes := "The model keeps insertion order, not the hash table. bytecode_diff.py exclusion: set-iteration-order." },
  { id := "bytecode-gap-refcount-finalizers", pyFile := "Objects/genobject.c"
    pyFns := []
    statement := "Finalizers run when CPython runs them."
    source := "_PyGen_Finalize; reference counting"
    status := .open, prop := ``NotYetStated
    notes := "The machine has no reference counts. bytecode_diff.py exclusion: refcount-finalizer-order." },
  -- Unpacking.
  { id := "bytecode-unpack-sequence", pyFile := "Python/bytecodes.c"
    pyFns := [op "UNPACK_SEQUENCE", op "_UNPACK_SEQUENCE", op "UNPACK_SEQUENCE_TWO_TUPLE",
      op "_UNPACK_SEQUENCE_TWO_TUPLE", op "UNPACK_SEQUENCE_TUPLE", op "_UNPACK_SEQUENCE_TUPLE",
      op "UNPACK_SEQUENCE_LIST", op "_UNPACK_SEQUENCE_LIST", "_PyEval_UnpackIterableStackRef"]
    statement := "UNPACK_SEQUENCE n, for every object model, calls PyIter_Next on iter(v) one item at a time: with exactly n items and then the end it replaces v by them, item 0 on top, in the runtime the exhausting call left; fewer gives ValueError 'not enough values to unpack (expected n, got k)'; one more gives 'too many values to unpack (expected n, got len)' for an exact list, tuple or dict longer than n (its size read after the extra call) and '(expected n)' otherwise; an exception from __next__ propagates; a TypeError from iter() on a value with neither tp_iter nor the sequence protocol becomes 'cannot unpack non-iterable T object'; v is popped on every error. UNPACK_SEQUENCE_TUPLE, _LIST and _TWO_TUPLE unpack an exact tuple or list of exactly n (2) items the same way and on every other value are the generic UNPACK_SEQUENCE."
    source := "Python/bytecodes.c:2057-2146; _PyEval_UnpackIterableStackRef, Python/ceval.c:2357-2459"
    status := .proven, prop := ``UnpackRules, thm := some ``unpackRules_proven },
  { id := "bytecode-unpack-ex", pyFile := "Python/bytecodes.c"
    pyFns := [op "UNPACK_EX", "_PyEval_UnpackIterableStackRef"]
    statement := "UNPACK_EX (before | after << 8), for every object model: the first `before` items come one PyIter_Next call at a time; then PySequence_List(it) makes a new empty list L and calls _PyList_Extend(L, it) on the iterator itself (the object model's listExtend, which is where PyObject_GetIter(it), PyObject_LengthHint(it, 8) and the loop live), and the stack gets the first items (item 0 on top), L cut to all but its last `after` items, and those last items in order; too few items gives 'not enough values to unpack (expected at least before+after, got k)' with k counted as CPython counts it in each loop; exceptions from __next__ and from _PyList_Extend propagate; an exception from iter(v) propagates unless it is a TypeError on a value with neither tp_iter nor the sequence protocol, which becomes 'cannot unpack non-iterable T object' (a TypeError of an iterable value is kept); v is popped on every error."
    source := "Python/bytecodes.c:2148-2153; _PyEval_UnpackIterableStackRef, Python/ceval.c:2357-2451 (GetIter failure :2368-2378); PySequence_List, Objects/abstract.c:2081-2101"
    status := .proven, prop := ``UnpackExFull, thm := some ``unpackExFull_proven },
  -- Builders.
  { id := "bytecode-builders", pyFile := "Python/bytecodes.c"
    pyFns := [op "LIST_EXTEND", op "_LIST_EXTEND", op "SET_UPDATE", op "_SET_UPDATE", op "DICT_UPDATE",
      op "_DICT_UPDATE", op "DICT_MERGE", op "_DICT_MERGE", op "SET_ADD", op "MAP_ADD", op "BUILD_SET",
      op "BUILD_MAP", "_PyEval_FormatKwargsError"]
    statement := "For every object model: LIST_EXTEND, SET_UPDATE, DICT_UPDATE and DICT_MERGE call _PyList_Extend, _PySet_Update, PyDict_Update and _PyDict_MergeUniq on the container oparg below the top, pop only the top on success and keep every operand on failure (ERROR_NO_POP); LIST_EXTEND rewrites a TypeError on a non-iterable to 'Value after * must be an iterable, not T'; DICT_UPDATE rewrites an AttributeError to \"'T' object is not a mapping\" exactly when update has no keys, restores it when it has, and chains it as __context__ when the probe raises; DICT_MERGE reports the duplicate key of _PyDict_MergeUniq as 'F got multiple values for keyword argument K' (F the _PyObject_FunctionStr or 'function'), and its AttributeError as 'Value after ** must be a mapping, not T' under the same keys rule, every other exception (a mapping's own KeyError included) unchanged. _PyObject_FunctionStr looks up __qualname__, then __module__, compares it with 'builtins', and only then runs str() of the module and of the qualname, returning NULL at the first exception (a raising lookup, Py_NE comparison or its truth test, str(module), str(qualname) in every branch, or str(x) with no __qualname__; so a raising __module__ lookup never calls str(qualname)); a raising str(dupkey) makes DICT_MERGE raise that exception, since _PyErr_FormatV sets nothing when PyUnicode_FromFormatV fails. SET_ADD refuses anything but an exact set with \"'T' object is not a set\" (3.15, gh-154902); on failure SET_ADD pops only the value and MAP_ADD only key and value, leaving the container and the items above it for the comprehension's cleanup handler. BUILD_SET and BUILD_MAP add the values (pairs) to a new set (dict) from the bottom up, each add in the runtime the previous left, stopping at the first failure with every value popped."
    source := "Python/bytecodes.c:1380-1392, :2511-2581, :2610-2667; Python/generated_cases.c.h:10292-10293, :11384-11396; _PyEval_FormatKwargsError, Python/ceval.c:3414-3446; _PyObject_FunctionStr, Objects/object.c:976-1009; _PyErr_FormatV, Python/errors.c:1219-1234"
    status := .proven, prop := ``BuildersRules, thm := some ``buildersRules_proven },
  { id := "bytecode-get-iter", pyFile := "Python/bytecodes.c"
    pyFns := [op "GET_ITER", op "_GET_ITER", op "GET_ITER_SELF", op "_GUARD_ITERATOR", op "GET_ITER_VIRTUAL",
      op "_GUARD_ITER_VIRTUAL", op "_PUSH_TAGGED_ZERO"]
    statement := "GET_ITER, for every object model: on a type with _tp_iteritem (exact list, tuple, str, bytes) it keeps the value and pushes a tagged 0 without calling __iter__; otherwise on a type whose tp_iter is PyObject_SelfIter it keeps the value and pushes NULL; otherwise it replaces the value by PyObject_GetIter's result with NULL above, or propagates its exception with the value popped; a coroutine in a plain generator's yield from raises TypeError 'cannot 'yield from' a coroutine object in a non-coroutine generator'. GET_ITER_VIRTUAL and GET_ITER_SELF give GET_ITER's result on the values their guards accept and are GET_ITER on every other value."
    source := "Python/bytecodes.c:3720-3774; _PyEval_GetIter, Python/ceval.c:1131-1163"
    status := .proven, prop := ``GetIterRules, thm := some ``getIterRules_proven },
  { id := "bytecode-format", pyFile := "Python/bytecodes.c"
    pyFns := [op "CONVERT_VALUE", op "FORMAT_SIMPLE", op "FORMAT_WITH_SPEC"]
    statement := "CONVERT_VALUE 1/2/3 replaces the value by PyObject_Str/Repr/ASCII of it (!s, !r, !a); FORMAT_SIMPLE keeps an exact str without calling anything and replaces anything else by PyObject_Format(v, NULL); FORMAT_WITH_SPEC replaces value and spec by PyObject_Format(v, spec); every failure propagates with the operands popped. For every object model."
    source := "Python/bytecodes.c:5873-5904"
    status := .proven, prop := ``FormatRules, thm := some ``formatRules_proven },
  { id := "bytecode-intrinsics", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_INTRINSIC_1", op "_CALL_INTRINSIC_1", op "CALL_INTRINSIC_2", op "_CALL_INTRINSIC_2"]
    statement := "CALL_INTRINSIC_1 calls _PyIntrinsics_UnaryFunctions[oparg] on the value and CALL_INTRINSIC_2 calls _PyIntrinsics_BinaryFunctions[oparg](value2, value1) with value2 the deeper operand, replacing the operands by the result; when the intrinsic fails both leave through ERROR_NO_POP with the operands kept (new in 3.15). For every object model and oparg."
    source := "Python/bytecodes.c:1498-1529"
    status := .proven, prop := ``IntrinsicRules, thm := some ``intrinsicRules_proven
    notes := "The intrinsic functions themselves are Python/intrinsics.c rows." },
  { id := "bytecode-call-builtins", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_PERIODIC_AT_END", op "_GUARD_NOS_NULL", op "_GUARD_THIRD_NULL",
      op "_GUARD_CALLABLE_TYPE_1", op "_CALL_TYPE_1", op "CALL_TYPE_1", op "_GUARD_CALLABLE_STR_1", op "_CALL_STR_1",
      op "CALL_STR_1", op "_GUARD_CALLABLE_TUPLE_1", op "_CALL_TUPLE_1", op "CALL_TUPLE_1", op "CALL_LEN",
      op "_GUARD_CALLABLE_LEN", op "_CALL_LEN", op "_GUARD_CALLABLE_ISINSTANCE", op "_CALL_ISINSTANCE",
      op "CALL_ISINSTANCE", op "CALL_LIST_APPEND", op "_GUARD_CALLABLE_LIST_APPEND", op "_CALL_LIST_APPEND"]
    statement := "For every object model: with a NULL self_or_null and the builtin type, str, tuple, len or isinstance itself as the callable, CALL_TYPE_1, CALL_STR_1, CALL_TUPLE_1, CALL_LEN and CALL_ISINSTANCE push Py_TYPE(arg), PyObject_Str(arg), tuple(arg), len(arg) as an int, or the bool of isinstance(inst, cls) in place of their operands, keep every operand when that slot raises (ERROR_NO_POP), and CALL_STR_1/CALL_TUPLE_1 end with _CHECK_PERIODIC_AT_END; CALL_LIST_APPEND with list.append and an exact list as self appends and leaves None; on every stack a guard rejects, each is the generic CALL. _CHECK_PERIODIC_AT_END handles a pending event like _CHECK_PERIODIC except right after a LOAD_SPECIAL code unit, where it leaves it pending."
    source := "Python/bytecodes.c:163-166, :1753-1755, :4671-4756, :4988-5090; check_periodics_at_end, Python/ceval_macros.h:550-563"
    status := .proven, prop := ``CallSpecRules, thm := some ``callSpecRules_proven },
  { id := "bytecode-call-generic", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL", op "_MAYBE_EXPAND_METHOD", op "_DO_CALL", op "CALL_KW", op "_MAYBE_EXPAND_METHOD_KW",
      op "_DO_CALL_KW", op "CALL_FUNCTION_EX", op "_MAKE_CALLARGS_A_TUPLE", op "_DO_CALL_FUNCTION_EX",
      "_Py_Check_ArgsIterable"]
    statement := "For every object model and every live callable: CALL and CALL_KW first split a bound method object with a NULL self_or_null into im_func and im_self and are then exactly themselves on the split stack; a function object is inlined (operands popped, _PyEvalFramePushAndInit on self then the arguments, with kwnames for CALL_KW, return_offset = INSTRUCTION_SIZE, DISPATCH_INLINED), its frame-building error raised with the operands consumed; anything else goes to PyObject_Vectorcall, whose result replaces the operands (then _CHECK_PERIODIC_AT_END for CALL) and whose error pops them. CALL_FUNCTION_EX makes a non-tuple callargs a tuple after the 'Value after * must be an iterable, not T' check, keeping every operand on either failure, and is then itself on the tuple; with a tuple it inlines a function object with the kwargs dict unpacked after the positional items by _PyStack_UnpackDict, which takes every key whose type has Py_TPFLAGS_UNICODE_SUBCLASS (an exact str or any str-subclass instance, kept as the key object for initialize_locals to compare with PyObject_RichCompareBool) and otherwise raises 'keywords must be strings' after the loop, and hands anything else to PyObject_Call with the dict itself, result then _CHECK_PERIODIC_AT_END, error popping the operands."
    source := "Python/bytecodes.c:4373-4457, :5407-5472, :5565-5569, :5620-5732; _Py_Check_ArgsIterable, Python/ceval.c:3403-3412; _PyEvalFramePushAndInit_Ex, Python/ceval.c:2074-2125; _PyStack_UnpackDict, Objects/call.c:1013-1080; _PyObject_Call, Objects/call.c:333-367"
    status := .proven, prop := ``CallGenericFull, thm := some ``callGenericFull_proven },
  { id := "bytecode-attr-specialized", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_SLOT", op "_LOAD_ATTR_SLOT", op "LOAD_ATTR_MODULE", op "_LOAD_ATTR_MODULE",
      op "LOAD_ATTR_CLASS", op "_CHECK_ATTR_CLASS", op "_LOAD_ATTR_CLASS", op "LOAD_ATTR_CLASS_WITH_METACLASS_CHECK",
      op "STORE_ATTR_SLOT", op "_STORE_ATTR_SLOT", op "_GUARD_TYPE_VERSION"]
    statement := "For every object model: LOAD_ATTR_SLOT, under the owner's cached type version, replaces an instance by the non-NULL value in its cached slot (a NULL above it for the method form) and is the generic LOAD_ATTR on another version or an empty slot; LOAD_ATTR_MODULE replaces a module by the non-NULL value at the cached index of its dict under the cached keys version, and is LOAD_ATTR on anything but a module, another version or a NULL value; LOAD_ATTR_CLASS replaces a class object with the cached version by the cached descriptor and is LOAD_ATTR otherwise; LOAD_ATTR_CLASS_WITH_METACLASS_CHECK asks the metaclass version first and then the class version, each mismatch being LOAD_ATTR; STORE_ATTR_SLOT stores the value in the cached slot of an instance under the cached type version, popping both, and is the generic STORE_ATTR on another version."
    source := "Python/bytecodes.c:2862-2866, :2918-2948, :2999-3054, :3193-3212"
    status := .proven, prop := ``AttrSpecRules, thm := some ``attrSpecRules_proven
    notes := "A slot index and a dict entry index stand for C's byte offset and DK_UNICODE_ENTRIES index. The machine's builtin types carry no tp_version_tag, so _CHECK_ATTR_CLASS exits on them where CPython could pass." },
  { id := "bytecode-property-frame-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_PROPERTY", op "_LOAD_ATTR_PROPERTY_FRAME"]
    statement := "With the recursion budget spent (py_recursion_remaining <= 1), LOAD_ATTR_PROPERTY does not enter the getter's frame, as every CALL form that pushes a Python frame checks with _CHECK_RECURSION_REMAINING. It does: _GUARD_TYPE_VERSION, the function-version and stack-space exits of _LOAD_ATTR_PROPERTY_FRAME, _SAVE_RETURN_OFFSET and _PUSH_FRAME pass, and _PUSH_FRAME tests nothing, so a recursive property passes the limit once its site has specialized."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3056-3077, :4611-4613, :4628-4642"
    status := .refuted, prop := ``PropertyFrameChecksRecursion, thm := some ``propertyFrameChecksRecursion_refuted
    bug := some "bytecode-attr-frame-recursion" },
  { id := "bytecode-getattribute-frame-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN", op "_LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME"]
    statement := "With the recursion budget spent, LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN does not enter the overriding __getattribute__'s frame. It does, by the same _PUSH_FRAME with no _CHECK_RECURSION_REMAINING."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:3079-3105, :4628-4642"
    status := .refuted, prop := ``GetattributeFrameChecksRecursion, thm := some ``getattributeFrameChecksRecursion_refuted
    bug := some "bytecode-attr-frame-recursion" },
  { id := "bytecode-import", pyFile := "Python/bytecodes.c"
    pyFns := [op "IMPORT_NAME", op "IMPORT_FROM"]
    statement := "For every object model: IMPORT_NAME takes the name co_names[oparg >> 2]; without bit 1 it calls _PyEval_LazyImportName with bit 0 as the lazy flag (PEP 810), with bit 1 _PyEval_ImportName, on fromlist and level, and pops both on success and failure; IMPORT_FROM keeps the module and pushes _PyEval_LazyImportFrom of a lazy import object, _PyEval_ImportFrom of anything else, keeping the module on failure."
    source := "Python/bytecodes.c:3456-3492; Python/codegen.c:2936-2946"
    status := .proven, prop := ``ImportRules, thm := some ``importRules_proven
    notes := "What _PyEval_LazyImportName, _PyEval_ImportName and the lazy import object do is Python/ceval.c, Python/import.c and Objects/lazyimportobject.c; the difftest model imports nothing and has no lazy import." },
  { id := "bytecode-null-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOS_NOT_NULL", op "_GUARD_TOS_NOT_NULL", op "_GUARD_NOS_NULL", op "_GUARD_THIRD_NULL"]
    statement := "_GUARD_NOS_NOT_NULL exits exactly when the second value is NULL and _GUARD_TOS_NOT_NULL exactly when the top is; _GUARD_NOS_NULL and _GUARD_THIRD_NULL exit exactly when their slot is not NULL; each leaves the stack unchanged, for every stack."
    source := "Python/bytecodes.c:1753-1755, :3868-3870, :4671-4677"
    status := .proven, prop := ``NullGuardRules, thm := some ``nullGuardRules_proven },
  { id := "bytecode-match", pyFile := "Python/bytecodes.c"
    pyFns := [op "MATCH_CLASS", op "_MATCH_CLASS", op "MATCH_MAPPING", op "MATCH_SEQUENCE", op "MATCH_KEYS"]
    statement := "MATCH_CLASS replaces subject, type and names by _PyEval_MatchClass's attribute tuple, or None on no match, keeping all three when it raises (ERROR_NO_POP, 3.15); MATCH_MAPPING and MATCH_SEQUENCE push above the subject whether its type has Py_TPFLAGS_MAPPING / Py_TPFLAGS_SEQUENCE; MATCH_KEYS pushes _PyEval_MatchKeys(subject, keys) above both and keeps both when it raises. For every object model."
    source := "Python/bytecodes.c:3675-3717"
    status := .proven, prop := ``MatchRules, thm := some ``matchRules_proven
    notes := "_PyEval_MatchClass and _PyEval_MatchKeys themselves are Python/ceval.c rows." }
,
  -- The specialized Python calls against their generic forms (SpecCallPy.lean).
  { id := "bytecode-call-py-general", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_PY_GENERAL", op "_CHECK_FUNCTION_VERSION", op "_CHECK_RECURSION_REMAINING",
      op "_PY_FRAME_GENERAL", op "_SAVE_RETURN_OFFSET", op "_PUSH_FRAME"]
    statement := "For every live callable, self_or_null, argument list, runtime and object model, and next_instr = this_instr + INSTRUCTION_SIZE: what the machine does after CALL_PY_GENERAL (carry on, raise, return, stop) is what it does after the generic CALL. It exits to CALL on a non-function or a stale func_version and when py_recursion_remaining <= 1; otherwise _PyEvalFramePushAndInit builds the same frame (or fails the same way, operands consumed) and _SAVE_RETURN_OFFSET + _PUSH_FRAME leave exactly the state CALL's return_offset = INSTRUCTION_SIZE + DISPATCH_INLINED + start_frame leave, recursion counter decremented once. _PyEvalFramePushAndInit is proven to leave py_recursion_remaining alone (KeepsRec), so the check before it and start_frame's after it see the same budget. The body on its own (before execOp's withDeopt restart, CallPyGeneralFast): a non-function or a function whose func_version differs from the cached one exits with the stack unchanged; a matching version with py_recursion_remaining <= 1 exits; otherwise it is .ok in exactly enteredSt of the frame _PyEvalFramePushAndInit builds, or that builder's error with the operands consumed."
    source := "Python/bytecodes.c:4460-4506, :4611-4613, :4628-4642, :6136-6140; DISPATCH_INLINED, Python/ceval_macros.h; _PyEvalFramePushAndInit, Python/ceval.c:2033-2068"
    status := .proven, prop := ``CallPyGeneralSpec, thm := some ``callPyGeneralSpec_proven
    notes := "No PEP 523 eval-frame hook is modelled, so _CHECK_PEP_523 never exits; it is not listed." },
  { id := "bytecode-call-bound-method-general", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_BOUND_METHOD_GENERAL", op "_CHECK_METHOD_VERSION", op "_EXPAND_METHOD"]
    statement := "For every live callable whose method objects are well formed (im_self not NULL, im_func live), every runtime and object model: what the machine does after CALL_BOUND_METHOD_GENERAL is what it does after CALL. It exits unless the callable is a method object whose im_func is a function with the cached version and self_or_null is NULL, and with py_recursion_remaining <= 1; otherwise it splits the method into im_func and im_self as CALL's _MAYBE_EXPAND_METHOD does and builds and enters the same frame. The body on its own (CallBoundMethodGeneralFast): every stack _CHECK_METHOD_VERSION rejects, a method whose im_func has another func_version included, exits with the stack unchanged; past it, with py_recursion_remaining <= 1 it exits on the split stack (im_func, im_self), and otherwise it is .ok in exactly enteredSt of the frame built on im_func, or that builder's error with the operands consumed."
    source := "Python/bytecodes.c:4508-4539"
    status := .proven, prop := ``CallBoundMethodGeneralSpec, thm := some ``callBoundMethodGeneralSpec_proven },
  { id := "bytecode-call-py-exact-args", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_PY_EXACT_ARGS", op "_CHECK_FUNCTION_EXACT_ARGS", op "_CHECK_STACK_SPACE",
      op "_INIT_CALL_PY_EXACT_ARGS"]
    statement := "For every live callable, runtime and object model, when the function the version guard lets through has SIMPLE_FUNCTION code (no *args, **kwargs or keyword-only parameters, CO_OPTIMIZED: the invariant specialize_py_call maintains): what the machine does after CALL_PY_EXACT_ARGS is what it does after CALL. It exits on a non-function, a stale version, co_argcount != oparg + (self_or_null != NULL), no data-stack space and py_recursion_remaining <= 1; otherwise the frame _INIT_CALL_PY_EXACT_ARGS fills by copying the arguments (NULL locals) is the frame _PyEvalFramePushAndInit/initialize_locals builds, entered the same way. The body on its own, for any code (CallPyExactArgsFast): each of the four guards exits with the stack unchanged on exactly the stacks it rejects, in that order, and with all passing it is .ok in exactly enteredSt of exactFrame (_PyFrame_PushUnchecked, NULL locals, self then the arguments copied)."
    source := "Python/bytecodes.c:4596-4626, :4659-4669; function_kind and specialize_py_call, Python/specialize.c:1472-1481, :1754-1792"
    status := .proven, prop := ``CallPyExactArgsSpec, thm := some ``callPyExactArgsSpec_proven
    notes := "The SIMPLE_FUNCTION hypothesis is necessary: the copy leaves a *args or keyword-only local NULL where initialize_locals fills it." },
  { id := "bytecode-call-bound-method-exact-args", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_BOUND_METHOD_EXACT_ARGS", op "_CHECK_CALL_BOUND_METHOD_EXACT_ARGS",
      op "_INIT_CALL_BOUND_METHOD_EXACT_ARGS"]
    statement := "For every live callable with well-formed method objects whose im_func satisfies the SIMPLE_FUNCTION invariant: what the machine does after CALL_BOUND_METHOD_EXACT_ARGS is what it does after CALL. It exits unless the callable is a method object and self_or_null is NULL; otherwise it splits the method and is then CALL_PY_EXACT_ARGS on im_func and im_self, its later exits restarting CALL on the split stack (the flush), which CALL would have made itself. The body on its own (CallBoundMethodExactArgsFast with CallPyExactArgsFast): a non-method or a non-NULL self_or_null exits with the stack unchanged, and a method object makes it the CALL_PY_EXACT_ARGS body on im_func, im_self, whose guard and completion clauses are stated."
    source := "Python/bytecodes.c:4577-4590, :4644-4657"
    status := .proven, prop := ``CallBoundMethodExactArgsSpec, thm := some ``callBoundMethodExactArgsSpec_proven },
  { id := "bytecode-call-kw-py", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_KW_PY", op "_CHECK_FUNCTION_VERSION_KW", op "_PY_FRAME_KW"]
    statement := "For every live callable, argument list and kwnames tuple of names, every runtime and object model: what the machine does after CALL_KW_PY is what it does after CALL_KW. It exits on a non-function, a stale version and py_recursion_remaining <= 1 (the check python/cpython#137887 added); otherwise it builds the frame with the keyword names and enters it as CALL_KW does, or fails as it does. The body on its own (CallKwPyFast): a non-function or a stale func_version exits with the stack unchanged, a matching one with py_recursion_remaining <= 1 exits, and otherwise it is .ok in exactly enteredSt of _PY_FRAME_KW's frame, or its error with the operands consumed."
    source := "Python/bytecodes.c:5474-5519"
    status := .proven, prop := ``CallKwPySpec, thm := some ``callKwPySpec_proven },
  { id := "bytecode-call-kw-bound-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_KW_BOUND_METHOD", op "_CHECK_METHOD_VERSION_KW", op "_EXPAND_METHOD_KW", op "_PY_FRAME_KW"]
    statement := "CALL_KW_BOUND_METHOD completes exactly when CALL_KW does. False: it has no _CHECK_RECURSION_REMAINING, so with py_recursion_remaining = 0 it pushes the method's frame where CALL_KW's start_frame raises RecursionError (python/cpython#155151, fix in PR 156346)."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:5521-5551, :4628-4642"
    status := .refuted, prop := ``CallKwBoundMethodRefines, thm := some ``callKwBoundMethodRefines_refuted
    bug := some "bytecode-call-ex-kw-bound-recursion" },
  { id := "bytecode-call-kw-bound-budget", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_KW_BOUND_METHOD", op "_CHECK_METHOD_VERSION_KW", op "_EXPAND_METHOD_KW", op "_PY_FRAME_KW"]
    statement := "The narrowing of bytecode-call-kw-bound-recursion: with py_recursion_remaining > 0, for every live callable with well-formed method objects, every argument list and kwnames tuple, runtime and object model, what the machine does after CALL_KW_BOUND_METHOD is what it does after CALL_KW: it exits unless the callable is a method object with a function im_func of the cached version and a NULL self_or_null, and otherwise splits it and builds and enters CALL_KW's frame. The body on its own, at any budget (CallKwBoundMethodFast): every stack _CHECK_METHOD_VERSION_KW rejects (a stale im_func version included) exits with the stack unchanged, and past it the body is .ok in exactly enteredSt of the frame built on im_func, im_self and the keyword names, with no recursion check, or that builder's error with the operands consumed."
    source := "Python/bytecodes.c:5521-5551"
    status := .proven, prop := ``CallKwBoundMethodSpec, thm := some ``callKwBoundMethodSpec_proven },
  { id := "bytecode-call-ex-py-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_EX_PY", op "_CHECK_IS_PY_CALLABLE_EX", op "_PY_FRAME_EX"]
    statement := "CALL_EX_PY completes exactly when CALL_FUNCTION_EX does. False: it has no _CHECK_RECURSION_REMAINING, so with py_recursion_remaining = 0 it pushes the function's frame where CALL_FUNCTION_EX's start_frame raises RecursionError (python/cpython#155151, fix in PR 156346)."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:5734-5771, :4628-4642"
    status := .refuted, prop := ``CallExPyRefines, thm := some ``callExPyRefines_refuted
    bug := some "bytecode-call-ex-kw-bound-recursion" },
  { id := "bytecode-call-ex-py-budget", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_EX_PY", op "_CHECK_IS_PY_CALLABLE_EX", op "_PY_FRAME_EX", op "_MAKE_CALLARGS_A_TUPLE"]
    statement := "The narrowing of bytecode-call-ex-py-recursion: with an exact tuple as callargs and py_recursion_remaining > 0, for every live callable, every kwargs (NULL or a dict), runtime and object model, what the machine does after CALL_EX_PY is what it does after CALL_FUNCTION_EX: it exits on anything but a Python function; on one it unpacks the dict with _PyStack_UnpackDict (refusing non-str keys the same way) and builds and enters CALL_FUNCTION_EX's frame with _PyEvalFramePushAndInit_Ex, or fails as it does. Every other callargs goes through CALL_EX_PY's own _MAKE_CALLARGS_A_TUPLE first (CallExPyFast): the 'Value after * must be an iterable, not T' TypeError and a failing tuple() keep every operand and are what CALL_FUNCTION_EX raises, and a successful conversion makes the body and the dispatch exactly themselves on the stack with that tuple, so tuple(callargs) runs once even when _CHECK_IS_PY_CALLABLE_EX then exits (JUMP_TO_PREDICTED keeps the converted stack). The body on its own: on an exact tuple anything but a Python function exits with the stack unchanged; a function gets _PyStack_UnpackDict's error with the operands consumed, or the frame entered (enteredSt) at any budget, or the builder's error."
    source := "Python/bytecodes.c:5734-5771; _PyEvalFramePushAndInit_Ex, Python/ceval.c:2074-2125"
    status := .proven, prop := ``CallExPySpec, thm := some ``callExPySpec_proven },
  -- The exception-handling instructions (SpecExcMatch.lean).
  { id := "bytecode-check-exc-match", pyFile := "Python/bytecodes.c"
    pyFns := [op "CHECK_EXC_MATCH"]
    statement := "For every object model: CHECK_EXC_MATCH on (left, right) raises _PyEval_CheckExceptTypeValid(right)'s error with both operands kept (ERROR_NO_POP), and otherwise replaces right by the bool of PyErr_GivenExceptionMatches(left, right), keeping left; the type check comes first. Both use PyTuple_Check, so an instance of a tuple subclass is checked and matched exactly as the exact tuple of its items (except T((KeyError, ValueError)) catches a ValueError)."
    source := "Python/bytecodes.c:3441-3453; _PyEval_CheckExceptTypeValid, Python/ceval.c:3340-3363; PyErr_GivenExceptionMatches, Python/errors.c:331-370"
    status := .proven, prop := ``CheckExcMatchSpec, thm := some ``checkExcMatchSpec_proven },
  { id := "bytecode-check-eg-match", pyFile := "Python/bytecodes.c"
    pyFns := [op "CHECK_EG_MATCH", "_PyEval_ExceptionGroupMatch"]
    statement := "For every object model: CHECK_EG_MATCH on (exc_value, match_type) raises _PyEval_CheckExceptStarTypeValid's error, then _PyEval_ExceptionGroupMatch's, with both operands popped; otherwise (match, rest) replace them, match on top, and a match that is not None becomes tstate->exc_info->exc_value, whatever it is. _PyEval_ExceptionGroupMatch gives (None, None) for None; on a full PyErr_GivenExceptionMatches match, the group itself or the naked exception wrapped by _PyExc_CreateExceptionGroup, rest None; for a group that does not match, it calls the group's split attribute with match_type and requires an exact tuple (TypeError 'T.split must return a tuple, not U') of at least two items (TypeError 'T.split must return a 2-tuple, got tuple of size n'), whose first two items are (match, rest) unchecked; the attribute's and the call's errors propagate; anything else gives (None, exc_value)."
    source := "Python/bytecodes.c:3415-3439; _PyEval_ExceptionGroupMatch, Python/ceval.c:2263-2348; _PyErr_SetHandledException, Python/errors.c:619-622"
    status := .proven, prop := ``CheckEgMatchSpec, thm := some ``checkEgMatchSpec_proven
    notes := "The wrapping of a naked exception (PyTuple_Pack, _PyExc_CreateExceptionGroup, the traceback from the frame) is the egWrap oracle." },
  { id := "bytecode-eg-match-handled", pyFile := "Python/bytecodes.c"
    pyFns := [op "CHECK_EG_MATCH", "_PyEval_ExceptionGroupMatch"]
    statement := "CHECK_EG_MATCH keeps the handled exception (tstate->exc_info->exc_value) NULL or an exception instance. False: for an ExceptionGroup subclass whose split() returns (1, None) the int 1 is installed by PyErr_SetHandledException, sys.exception() returns it, and the next raise in the handler crashes in PyException_GetContext."
    source := "invariant: sys.exception() returns the exception instance being handled; Python/ceval.c:2339-2340, Python/bytecodes.c:3434-3436"
    status := .refuted, prop := ``EgMatchHandledIsException, thm := some ``egMatchHandledIsException_refuted
    bug := some "bytecode-eg-match-split-items-unchecked" },
  { id := "bytecode-reraise", pyFile := "Python/bytecodes.c"
    pyFns := [op "RERAISE"]
    statement := "For every stack (values[oparg], exc): RERAISE re-raises exc through exception_unwind (no traceback entry for this instruction), leaving the oparg values; with oparg != 0 it first sets frame->instr_ptr to the offset tagged in values[0] (lasti), with oparg = 0 it leaves the frame alone."
    source := "Python/bytecodes.c:1918-1929"
    status := .proven, prop := ``ReraiseRules, thm := some ``reraiseRules_proven },
  { id := "bytecode-cleanup-throw", pyFile := "Python/bytecodes.c"
    pyFns := [op "CLEANUP_THROW"]
    statement := "For every object model: CLEANUP_THROW on (sub_iter, null_in, last_sent_val, exc_value) replaces the four by (None, null_in, exc_value.value) when PyErr_GivenExceptionMatches(exc_value, StopIteration) (a subclass included), and otherwise re-raises exc_value through exception_unwind (the model pops the four first; in C the unwinding to the handler's depth, below them, pops them)."
    source := "Python/bytecodes.c:1960-1978"
    status := .proven, prop := ``CleanupThrowRules, thm := some ``cleanupThrowRules_proven },
  -- `async for` (SpecAsync.lean).
  { id := "bytecode-get-aiter", pyFile := "Python/bytecodes.c"
    pyFns := [op "GET_AITER"]
    statement := "For every object model, GET_AITER replaces obj by am_aiter's result and pops it on failure; and for every inner object model, the protocol (getAIterImpl): a type with no am_aiter gives TypeError \"'async for' requires an object with __aiter__ method, got T\" (%.100s), the slot's error propagates, a result whose type has no am_anext gives TypeError \"'async for' received an object from __aiter__ that does not implement __anext__: U\", and otherwise the result is pushed as it is. An async generator's am_aiter is PyObject_SelfIter, with no call and no effect, and its type has am_anext, so GET_AITER gives it back unchanged; for anything else am_aiter is the class's __aiter__ (slot_am_aiter) and am_anext is there exactly when the class defines __anext__."
    source := "Python/bytecodes.c:1607-1641; async_gen_as_async, Objects/genobject.c:1833-1838; slot_am_aiter, Objects/typeobject.c"
    status := .proven, prop := ``GetAIterRules, thm := some ``getAIterRules_proven },
  { id := "bytecode-get-anext", pyFile := "Python/bytecodes.c"
    pyFns := [op "GET_ANEXT", "_PyEval_GetANext"]
    statement := "For every object model, GET_ANEXT pushes _PyEval_GetANext(aiter) above aiter and keeps aiter when it fails (ERROR_NO_POP); and for every inner object model, _PyEval_GetANext (getANextImpl): an exact async generator takes the PyAsyncGen_CheckExact fast path, async_gen_anext with no awaitable check; otherwise no am_anext gives TypeError \"'async for' requires an iterator with __anext__ method, got T\", the slot's error propagates, the result goes through _PyCoro_GetAwaitableIter and any exception it raises (not only a TypeError) becomes __cause__ and __context__ of TypeError \"'async for' received an invalid object from __anext__: U\", raised without further chaining (_PyErr_FormatFromCause). async_gen_anext runs the hooks once (ag_hooks_inited set before firstiter is called, firstiter's error the result) and then makes a fresh AWAITABLE_STATE_INIT asend with no send value."
    source := "Python/bytecodes.c:1643-1649; _PyEval_GetANext, Python/ceval.c:3557-3594; async_gen_anext, async_gen_init_hooks, Objects/genobject.c:1669-1713; _PyErr_FormatFromCause, Python/errors.c"
    status := .proven, prop := ``GetANextRules, thm := some ``getANextRules_proven
    notes := "async_gen_anext and async_gen_init_hooks are credited by gen-async-methods-create and gen-async-hooks-once of the GenObj model; the machine's own copy (Builtins.lean) is what the difftest runs under async for." },
  { id := "bytecode-load-special", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_SPECIAL", op "_LOAD_SPECIAL", op "_INSERT_NULL"]
    statement := "For every object model, LOAD_SPECIAL replaces owner by the (method, self) _PyObject_LookupSpecialMethod finds, self on top; keeps owner and raises its error (ERROR_NO_POP); and when nothing is found raises TypeError with _Py_SpecialMethods[oparg].error, or .error_suggestion when _PyEval_SpecialMethodCanSuggest holds, formatted with %T of owner (the __qualname__ of a __main__ class). type_has_special_method counts a name only when what _PyType_Lookup finds has tp_descr_get: a function does, an int or a builtin function does not."
    source := "Python/bytecodes.c:4125-4151; _Py_SpecialMethods, Python/ceval.c:375-422; type_has_special_method, _PyEval_SpecialMethodCanSuggest, Python/ceval.c:3742-3769"
    status := .proven, prop := ``LoadSpecialRules, thm := some ``loadSpecialRules_proven
    notes := "On a failed lookup C leaves NULL, owner in the two slots and the model owner alone; exception_unwind pops to the handler's depth, below both. The model used tp_name for %T and counted any attribute as a special method before." },
  { id := "bytecode-to-bool-always-true", pyFile := "Python/bytecodes.c"
    pyFns := [op "TO_BOOL_ALWAYS_TRUE", op "_REPLACE_WITH_TRUE"]
    statement := "For every object model and value v, with cache [type_version]: _REPLACE_WITH_TRUE leaves True with v above it; TO_BOOL_ALWAYS_TRUE, when tp_version_tag of type(v) is the cached version, replaces v by True calling nothing, and otherwise is the generic TO_BOOL on the same state."
    source := "Python/bytecodes.c:591-595, :597-602; Python/specialize.c:2899-2916"
    status := .proven, prop := ``ToBoolAlwaysTrueRules, thm := some ``toBoolAlwaysTrueRules_proven
    notes := "SMOKE on python3 3.15.2: class T: pass, `'T' if x else 'F'` warmed 2000 times specialises to TO_BOOL_ALWAYS_TRUE and gives T; after T.__bool__ = lambda s: False it gives F; after deleting __bool__ and setting T.__len__ = lambda s: 0, F. Wrong functions rejected: an always-exit body (the cached-version clause), a guard that ignores the version (stays True after __bool__, the mismatch clause together with typeModified), pushing True below v or keeping v (_REPLACE_WITH_TRUE clause). The specializer (_PyType_Validate(check_type_always_true)) is modelled in Specialize.lean as heap classes whose MRO has no builtin with __bool__/__len__. Difftest family p_inline_attrs (tb accessor, __bool__/__len__ patches on the class and on a base)." },
  { id := "bytecode-load-attr-instance-value", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_INSTANCE_VALUE", op "_LOAD_ATTR_INSTANCE_VALUE", op "_CHECK_MANAGED_OBJECT_HAS_VALUES"]
    statement := "For every object model, with cache [type_version, index]: on another tp_version_tag LOAD_ATTR_INSTANCE_VALUE is the generic LOAD_ATTR; under the cached version, for an instance, invalid inline values (_CHECK_MANAGED_OBJECT_HAS_VALUES) and an empty (NULL) slot at index are LOAD_ATTR, and a filled slot replaces owner by that very value, with NULL above it when oparg & 1."
    source := "Python/bytecodes.c:2883-2888, :2890-2906, :2908-2916"
    status := .proven, prop := ``LoadAttrInstanceValueRules, thm := some ``loadAttrInstanceValueRules_proven
    notes := "SMOKE on python3 3.15.2: class A with __init__ setting x, y; o.x warmed is LOAD_ATTR_INSTANCE_VALUE and gives 1; after a.x = 'new' it gives 'new'; after del a.x it raises \"'A' object has no attribute 'x'\"; after a.__dict__ is read the site stays LOAD_ATTR_INSTANCE_VALUE and a.__dict__['x'] = 'via dict' is seen; A.x = property(...) gives the property. Wrong functions rejected: always exit (the filled-slot clause), returning the slot without the NULL test (pushes NULL where C deopts and raises), reading the slot by name rather than by the cached index, pushing owner below the value, ignoring valid (difftest mutation check: pushing a constant instead of the slot value made 43 of 300 p_inline_attrs cases disagree). Machinery (State.lean, ObjModel.lean, Protocol.lean): ClassObj has tp_version_tag, Py_TPFLAGS_INLINE_VALUES, the ht_cached_keys key list (seeded from __static_attributes__, at most SHARED_KEYS_MAX_SIZE 30, dk_usable), its dk_version and tp_versions_used; InstObj has the inline values, their valid flag and insertion order, and the managed dict. typeModified gives a modified class and its subclasses fresh versions, none (0) after MAX_VERSIONS_PER_CLASS; insert_split_key gives the keys a fresh dk_version. _PyObject_StoreInstanceAttribute, _PyObject_TryGetInstanceAttribute and the instance steps of GenericGetAttr/GetMethod/GenericSetAttr read and write the values. Scope: _PyObject_MaterializeManagedDict makes a combined dict and invalidates the values, where C makes a split dict sharing them (values stay valid); so the machine never has valid values and a dict at once, a state in which C refuses the specializations (Python/specialize.c:709-728, and :676-679 for a split dict). The machine's specializer caches only indices of keys seeded from __static_attributes__ (ClassObj.staticKeys), so that the quick difftest, which replays a specialised program from a fresh heap, never meets an index a run-time key took later; C caches any shared-key index. Difftest family p_inline_attrs: seeds 221, 222, 223 x 17500 at 100%." },
  { id := "bytecode-load-attr-with-hint", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_WITH_HINT", op "_LOAD_ATTR_WITH_HINT"]
    statement := "For every object model, with cache [type_version, hint] and name co_names[oparg >> 1]: on another tp_version_tag LOAD_ATTR_WITH_HINT is the generic LOAD_ATTR; under the cached version, for an instance, no managed dict is LOAD_ATTR, and with one the entry at hint replaces owner by its value (NULL above it when oparg & 1) when hint < dk_nentries, the keys are DICT_KEYS_UNICODE, the entry is live with key identical to name and a non-NULL value; every other dict is LOAD_ATTR."
    source := "Python/bytecodes.c:2950-2988, :2990-2997"
    status := .proven, prop := ``LoadAttrWithHintRules, thm := some ``loadAttrWithHintRules_proven
    notes := "SMOKE on python3 3.15.2: class H with __init__ setting x, then 40 more attributes (the shared keys overflow and the values are invalidated): o.x warmed is LOAD_ATTR_WITH_HINT and gives 'hx'; h.__dict__['x'] = 'changed' gives 'changed'; after del h.x it raises \"'H' object has no attribute 'x'\"; a str-subclass key K('x') replacing the dict's contents is still found (by the generic path). Wrong functions rejected: always exit (the hit clause), skipping the key identity test (would return another key's value after the dict is cleared and refilled), skipping the NULL test, reading by name instead of by hint. Key identity is me_key == name, pointer equality of str objects, modelled by keyIsName (Val equality and the Rt.sameImmediate oracle); the difftest's oracle answers false, so there the fast path always exits to LOAD_ATTR and the difftest checks only that the exits are right. Machinery (State.lean, ObjModel.lean, Protocol.lean): ClassObj has tp_version_tag, Py_TPFLAGS_INLINE_VALUES, the ht_cached_keys key list (seeded from __static_attributes__, at most SHARED_KEYS_MAX_SIZE 30, dk_usable), its dk_version and tp_versions_used; InstObj has the inline values, their valid flag and insertion order, and the managed dict. typeModified gives a modified class and its subclasses fresh versions, none (0) after MAX_VERSIONS_PER_CLASS; insert_split_key gives the keys a fresh dk_version. _PyObject_StoreInstanceAttribute, _PyObject_TryGetInstanceAttribute and the instance steps of GenericGetAttr/GetMethod/GenericSetAttr read and write the values. Scope: _PyObject_MaterializeManagedDict makes a combined dict and invalidates the values, where C makes a split dict sharing them (values stay valid); so the machine never has valid values and a dict at once, a state in which C refuses the specializations (Python/specialize.c:709-728, and :676-679 for a split dict). " },
  { id := "bytecode-store-attr-instance-value", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_ATTR_INSTANCE_VALUE", op "_STORE_ATTR_INSTANCE_VALUE", op "_GUARD_DORV_NO_DICT", op "_GUARD_TYPE_VERSION_LOCKED"]
    statement := "For every object model, on (value, owner) with cache [type_version, index]: on another tp_version_tag (_GUARD_TYPE_VERSION_LOCKED) STORE_ATTR_INSTANCE_VALUE is the generic STORE_ATTR; under the cached version, for an instance with a managed dict or invalid inline values (_GUARD_DORV_NO_DICT) it is STORE_ATTR; otherwise value goes into inline slot index, which joins the insertion order when it was empty (_PyDictValues_AddToInsertionOrder), the rest of the heap unchanged, and both operands are popped."
    source := "Python/bytecodes.c:2868-2876, :3107-3117, :3119-3136, :3142-3149; Python/ceval_macros.h:321-322"
    status := .proven, prop := ``StoreAttrInstanceValueRules, thm := some ``storeAttrInstanceValueRules_proven
    notes := "SMOKE on python3 3.15.2: class S with __init__ setting x; o.x = v warmed is STORE_ATTR_INSTANCE_VALUE; then sx(s, 'w') gives s.x 'w' and __dict__ items [('x', 'w')]; a fresh S whose __dict__ was read stores into the dict ({'x': 'v2'}); after S.x = property(...) the store raises \"property '<lambda>' of 'S' object has no setter\". Wrong functions rejected: always exit (the store clause), storing when a dict exists (the DORV clause), not appending to the insertion order (a deleted-then-restored key moves to the end of __dict__ in CPython, checked by the difftest's del/re-insert mutations), storing the wrong operand (difftest mutation check: storing a constant instead of v made 43 of 300 p_inline_attrs cases disagree). LOCK_OBJECT/UNLOCK_OBJECT are (1) and a no-op on the GIL build. Machinery (State.lean, ObjModel.lean, Protocol.lean): ClassObj has tp_version_tag, Py_TPFLAGS_INLINE_VALUES, the ht_cached_keys key list (seeded from __static_attributes__, at most SHARED_KEYS_MAX_SIZE 30, dk_usable), its dk_version and tp_versions_used; InstObj has the inline values, their valid flag and insertion order, and the managed dict. typeModified gives a modified class and its subclasses fresh versions, none (0) after MAX_VERSIONS_PER_CLASS; insert_split_key gives the keys a fresh dk_version. _PyObject_StoreInstanceAttribute, _PyObject_TryGetInstanceAttribute and the instance steps of GenericGetAttr/GetMethod/GenericSetAttr read and write the values. Scope: _PyObject_MaterializeManagedDict makes a combined dict and invalidates the values, where C makes a split dict sharing them (values stay valid); so the machine never has valid values and a dict at once, a state in which C refuses the specializations (Python/specialize.c:709-728, and :676-679 for a split dict). " },
  { id := "bytecode-store-attr-with-hint", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_ATTR_WITH_HINT", op "_STORE_ATTR_WITH_HINT"]
    statement := "For every object model, on (value, owner) with cache [type_version, hint] and name co_names[oparg]: on another tp_version_tag STORE_ATTR_WITH_HINT is the generic STORE_ATTR; under the cached version, for an instance, no managed dict is STORE_ATTR; with one, when hint < dk_nentries, the keys are DICT_KEYS_UNICODE, the entry at hint is live with key identical to name and a non-NULL old value, that entry gets value (keys, order and the rest unchanged) and both operands are popped; otherwise STORE_ATTR."
    source := "Python/bytecodes.c:3151-3184, :3186-3191"
    status := .proven, prop := ``StoreAttrWithHintRules, thm := some ``storeAttrWithHintRules_proven
    notes := "SMOKE on python3 3.15.2: the H instance of bytecode-load-attr-with-hint; o.x = v warmed is STORE_ATTR_WITH_HINT; shx(h, 'stored') gives h.__dict__['x'] 'stored' with x still the first key; after del h.x a store re-adds x at the end of the dict (generic path). Wrong functions rejected: always exit (the hit clause), appending a new entry instead of overwriting (moves the key), storing over a deleted (NULL) entry (C deopts; the generic path appends), skipping the identity test. _PyDict_NotifyEvent informs C-level dict watchers only (PyDict_AddWatcher has no Python API), out of scope. Machinery (State.lean, ObjModel.lean, Protocol.lean): ClassObj has tp_version_tag, Py_TPFLAGS_INLINE_VALUES, the ht_cached_keys key list (seeded from __static_attributes__, at most SHARED_KEYS_MAX_SIZE 30, dk_usable), its dk_version and tp_versions_used; InstObj has the inline values, their valid flag and insertion order, and the managed dict. typeModified gives a modified class and its subclasses fresh versions, none (0) after MAX_VERSIONS_PER_CLASS; insert_split_key gives the keys a fresh dk_version. _PyObject_StoreInstanceAttribute, _PyObject_TryGetInstanceAttribute and the instance steps of GenericGetAttr/GetMethod/GenericSetAttr read and write the values. Scope: _PyObject_MaterializeManagedDict makes a combined dict and invalidates the values, where C makes a split dict sharing them (values stay valid); so the machine never has valid values and a dict at once, a state in which C refuses the specializations (Python/specialize.c:709-728, and :676-679 for a split dict). " },
  { id := "bytecode-load-attr-with-values", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_METHOD_WITH_VALUES", op "_LOAD_ATTR_METHOD_WITH_VALUES", op "LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES", op "_LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES", op "_GUARD_DORV_VALUES_INST_ATTR_FROM_DICT", op "_GUARD_KEYS_VERSION"]
    statement := "For every object model, with cache [type_version, keys_version, descr]: on another tp_version_tag each of LOAD_ATTR_METHOD_WITH_VALUES and LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES is the generic LOAD_ATTR; under the cached version, for an instance of a Python class c, invalid inline values are LOAD_ATTR, and with valid ones a dk_version of c's shared keys other than keys_version is LOAD_ATTR, and the cached one makes the method form leave descr with owner above it as self and the other replace owner by descr."
    source := "Python/bytecodes.c:4228-4233, :4235-4240, :4242-4251, :4253-4259, :4279-4285, :4287-4293; Python/specialize.c:1280-1291"
    status := .proven, prop := ``MethodWithValuesRules, thm := some ``methodWithValuesRules_proven
    notes := "SMOKE on python3 3.15.2: class M with k = 'classk' and a method m, instance with v set in __init__; o.m() and o.k warmed are LOAD_ATTR_METHOD_WITH_VALUES and LOAD_ATTR_NONDESCRIPTOR_WITH_VALUES, giving ('m', 1) and 'classk'; o.m = lambda: 'inst m' and o.k = 'inst k' (new shared keys, a new dk_version) give the instance values; another instance still gets the class values; M.m and M.k patched give the patched values. Wrong functions rejected: always exit (the cached-version clauses), no keys-version guard (would return the class attribute after the instance shadows it), no valid guard, pushing owner below descr, pushing self for the non-descriptor form. Machinery (State.lean, ObjModel.lean, Protocol.lean): ClassObj has tp_version_tag, Py_TPFLAGS_INLINE_VALUES, the ht_cached_keys key list (seeded from __static_attributes__, at most SHARED_KEYS_MAX_SIZE 30, dk_usable), its dk_version and tp_versions_used; InstObj has the inline values, their valid flag and insertion order, and the managed dict. typeModified gives a modified class and its subclasses fresh versions, none (0) after MAX_VERSIONS_PER_CLASS; insert_split_key gives the keys a fresh dk_version. _PyObject_StoreInstanceAttribute, _PyObject_TryGetInstanceAttribute and the instance steps of GenericGetAttr/GetMethod/GenericSetAttr read and write the values. Scope: _PyObject_MaterializeManagedDict makes a combined dict and invalidates the values, where C makes a split dict sharing them (values stay valid); so the machine never has valid values and a dict at once, a state in which C refuses the specializations (Python/specialize.c:709-728, and :676-679 for a split dict). Difftest family p_inline_attrs (gm/gk accessors with instance shadowing and class patches); mutation check: bodies pushing a constant instead of descr (together with a wrong _REPLACE_WITH_TRUE) made 272 of 600 p_inline_attrs cases disagree." },
  { id := "bytecode-tier2-type-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_TYPE", op "_GUARD_BUILTINS_IS_CANONICAL"]
    statement := "For every object model and state: _GUARD_TYPE passes, changing nothing, exactly when Py_TYPE(owner) is the cached type object and otherwise exits with the state unchanged; _GUARD_BUILTINS_IS_CANONICAL passes exactly when the frame's f_builtins is the interpreter's builtins dict and otherwise exits."
    source := "Python/bytecodes.c:2338-2340, :2878-2881; Python/ceval_macros.h:326"
    status := .proven, prop := ``Tier2TypeGuardRules, thm := some ``tier2TypeGuardRules_proven
    notes := "Both are tier 2 only (Python/optimizer_bytecodes.c:1420, :2527) and the pod's 3.15.2 has no tier-2 build (sys._jit.is_available() is False), so they were checked against the C source, not run. What a wrong guard would break was run on 3.15.2: a warmed len('ab') loop gives 6000 under the real builtins and 300000 in a function made with globals {'__builtins__': {'len': ...}}; type(o) is P separates P and Q instances. Wrong functions rejected: always pass, always exit, comparing type names rather than type objects (P and Q of the same name in two scopes), comparing f_globals instead of f_builtins." },
  { id := "bytecode-attr-method-no-dict", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_METHOD_NO_DICT", op "_LOAD_ATTR_METHOD_NO_DICT", op "LOAD_ATTR_NONDESCRIPTOR_NO_DICT",
      op "_LOAD_ATTR_NONDESCRIPTOR_NO_DICT", op "LOAD_ATTR_METHOD_LAZY_DICT", op "_CHECK_ATTR_METHOD_LAZY_DICT",
      op "_LOAD_ATTR_METHOD_LAZY_DICT"]
    statement := "For every object model, with cache [type_version, descr]: on another tp_version_tag each of LOAD_ATTR_METHOD_NO_DICT, LOAD_ATTR_NONDESCRIPTOR_NO_DICT and LOAD_ATTR_METHOD_LAZY_DICT is the generic LOAD_ATTR on the same state; under the cached version the method forms leave the cached descriptor with owner above it as self and the non-descriptor form replaces owner by it, LOAD_ATTR_METHOD_LAZY_DICT only while the instance's __dict__ has not been created (otherwise, or on a non-instance, it is LOAD_ATTR)."
    source := "Python/bytecodes.c:4261-4333"
    status := .proven, prop := ``MethodLoadNoDictRules, thm := some ``methodLoadNoDictRules_proven
    notes := "That the cached descriptor is what the generic lookup finds under that version is the specializer's invariant (Python/specialize.c), as for bytecode-attr-specialized; the dict pointer at MANAGED_DICT_OFFSET + dictoffset is the instance's dict field." },
  { id := "bytecode-get-awaitable", pyFile := "Python/bytecodes.c"
    pyFns := [op "GET_AWAITABLE", "_PyEval_GetAwaitable", "_PyEval_FormatAwaitableError"]
    statement := "For every object model, GET_AWAITABLE replaces iterable by _PyEval_GetAwaitable(iterable, oparg) and pops it on failure; and for every inner object model, _PyEval_GetAwaitable (getAwaitableImpl): a non-coroutine result of _PyCoro_GetAwaitableIter is returned, a coroutine too unless it is suspended in a yield from (FRAME_SUSPENDED_YIELD_FROM), which raises RuntimeError 'coroutine is being awaited already'; on its exception _PyEval_FormatAwaitableError's TypeError, if it raises one, replaces it, else the original is raised. _PyEval_FormatAwaitableError raises nothing for a type with __await__ or a coroutine, and otherwise the 'async with' received an object from __aenter__ (oparg 1) or __aexit__ (oparg 2) that does not implement __await__ TypeError with %.100s of tp_name, nothing for another oparg."
    source := "Python/bytecodes.c:1651-1656; _PyEval_GetAwaitable, Python/ceval.c:3645-3667; _PyEval_FormatAwaitableError, Python/ceval.c:3495-3511"
    status := .proven, prop := ``GetAwaitableRules, thm := some ``getAwaitableRules_proven
    notes := "_PyCoro_GetAwaitableIter itself is gen-awaitable-iter-result; its %T messages now use the qualified name (O.R.__await__() ...), its last message %.100s of tp_name." },
  { id := "bytecode-call-builtin-fn", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_BUILTIN_O", op "_GUARD_CALLABLE_BUILTIN_O", op "_CALL_BUILTIN_O", op "_CHECK_RECURSION_LIMIT",
              op "CALL_BUILTIN_FAST", op "_GUARD_CALLABLE_BUILTIN_FAST", op "_CALL_BUILTIN_FAST",
              op "CALL_BUILTIN_FAST_WITH_KEYWORDS", op "_GUARD_CALLABLE_BUILTIN_FAST_WITH_KEYWORDS",
              op "_CALL_BUILTIN_FAST_WITH_KEYWORDS", op "CALL_BUILTIN_CLASS", op "_GUARD_CALLABLE_BUILTIN_CLASS",
              op "_CALL_BUILTIN_CLASS", "_Py_BuiltinCallFast_StackRef", "_Py_BuiltinCallFastWithKeywords_StackRef",
              "_Py_CallBuiltinClass_StackRef"]
    statement := "For every object model and every (callable, self_or_null, args[oparg]) stack, with A the arguments with self in front when set: CALL_BUILTIN_O, when PyCFunction_CheckExact holds with ml_flags exactly METH_O and A has one item and the C stack is not past its soft limit, runs ml_meth(m_self, A[0]); CALL_BUILTIN_FAST with exactly METH_FASTCALL and CALL_BUILTIN_FAST_WITH_KEYWORDS with exactly METH_FASTCALL|METH_KEYWORDS run ml_meth(m_self, A) whatever the C stack; CALL_BUILTIN_CLASS on a type with tp_vectorcall runs it on A. The result replaces the operands and _CHECK_PERIODIC_AT_END follows; an exception keeps every operand (ERROR_NO_POP). On every other stack, and for CALL_BUILTIN_O past the C stack limit, each is the generic CALL."
    source := "Python/bytecodes.c:4835-4986, :5130-5132; Python/ceval.c:827-867, :912-926; invariant: specialized opcode refines its generic form"
    status := .proven, prop := ``CallBuiltinFnRules, thm := some ``callBuiltinFnRules_proven
    notes := "ml_meth is ObjModel.mlMeth, an arbitrary fallible callable; PyCFunction_CheckExact and ml_flags are ObjModel.cfuncOf, a read of the heap. _Py_ReachedRecursionLimit is the oracle Rt.cRecursionReached. _Py_LeaveRecursiveCallTstate is a no-op on 3.15. The generic path's cfunction_vectorcall_FASTCALL(_KEYWORDS) enters cfunction_enter_call, which checks the C stack (Objects/methodobject.c), and the specialized FAST forms do not: not stated as a twin property, since the difftest model's call has no C stack." },
  { id := "bytecode-call-method-descriptor", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_METHOD_DESCRIPTOR_O", op "_GUARD_CALLABLE_METHOD_DESCRIPTOR_O", op "_CALL_METHOD_DESCRIPTOR_O",
              op "CALL_METHOD_DESCRIPTOR_NOARGS", op "_GUARD_CALLABLE_METHOD_DESCRIPTOR_NOARGS",
              op "_CALL_METHOD_DESCRIPTOR_NOARGS", op "CALL_METHOD_DESCRIPTOR_FAST",
              op "_GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST", op "_CALL_METHOD_DESCRIPTOR_FAST",
              op "CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS", op "_GUARD_CALLABLE_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS",
              op "_CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS", "_PyCallMethodDescriptorFast_StackRef",
              "_PyCallMethodDescriptorFastWithKeywords_StackRef"]
    statement := "For every object model and every (callable, self_or_null, args[oparg]) stack, with A the arguments with self in front when set: each CALL_METHOD_DESCRIPTOR_* form, when the callable's type is PyMethodDescr_Type with ml_flags exactly its convention (METH_O with two items in A, METH_NOARGS with one, METH_FASTCALL and METH_FASTCALL|METH_KEYWORDS with at least one) and A[0] has exactly the type d_type (Py_IS_TYPE: a subclass instance is refused), runs ml_meth(A[0], rest of A); the METH_O and METH_NOARGS forms are the generic CALL instead when the C stack is past its soft limit, the other two are not. The result replaces the operands and _CHECK_PERIODIC_AT_END follows; an exception keeps every operand. On every stack the guard rejects (not a method descriptor, other flags, a refused count, a self of another type) each is the generic CALL."
    source := "Python/bytecodes.c:5090-5379; Python/ceval.c:870-909; invariant: specialized opcode refines its generic form"
    status := .proven, prop := ``CallMethodDescrRules, thm := some ``callMethodDescrRules_proven
    notes := "d_type is compared as a type object (Val equality of typeOf), not by tp_name." },
  { id := "bytecode-call-method-descriptor-inline", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CALL_METHOD_DESCRIPTOR_O_INLINE", op "_CALL_METHOD_DESCRIPTOR_NOARGS_INLINE",
              op "_CALL_METHOD_DESCRIPTOR_FAST_INLINE", op "_CALL_METHOD_DESCRIPTOR_FAST_WITH_KEYWORDS_INLINE"]
    statement := "The tier-2 _INLINE forms, whose ml_meth is an operand read at trace time: with the operand read from the callable itself and self in the self_or_null slot (counted in oparg by the O and NOARGS forms, which assert oparg 2 and 1), each is exactly the tier-1 body on the same stack, in result and in what an error keeps."
    source := "Python/bytecodes.c:5134-5151, :5210-5227, :5278-5294, :5352-5370"
    status := .proven, prop := ``CallDescrInlineRules, thm := some ``callDescrInlineRules_proven
    notes := "That the optimizer only emits these after the guards, with the operand from the guarded callable, is the tier-2 optimizer's invariant (Python/optimizer_bytecodes.c), not stated here." },
  { id := "bytecode-send-async-gen", pyFile := "Python/bytecodes.c"
    pyFns := [op "SEND_ASYNC_GEN", op "_GUARD_3OS_ASYNC_GEN_ASEND", op "_SEND_ASYNC_GEN", "_PyAsyncGenASend_Send"]
    statement := "For every object model, SEND_ASYNC_GEN on (iter, null_or_index, v) exits to the generic SEND unless iter is exactly an async_generator_asend, and otherwise runs its am_send on v: PYGEN_NEXT replaces v by the value, PYGEN_RETURN does too and jumps by oparg, and an exception keeps all three (ERROR_NO_POP). In the difftest object model, _PyAsyncGenASend_Send is async_gen_asend_send with a StopIteration (or nothing) read as PYGEN_RETURN with its value and any other exception as PYGEN_ERROR."
    source := "Python/bytecodes.c:1801-1830; _PyAsyncGenASend_Send, Objects/genobject.c:2011-2021"
    status := .proven, prop := ``SendAsyncGenRules, thm := some ``sendAsyncGenRules_proven },
  { id := "bytecode-return-generator", pyFile := "Python/bytecodes.c"
    pyFns := [op "RETURN_GENERATOR"]
    statement := "For every object model, RETURN_GENERATOR in the frame of a function called from caller allocates, by the masked co_flags, a generator (exactly CO_GENERATOR), an async generator (exactly CO_ASYNC_GENERATOR) or a coroutine (any other value, no flag or two at once included) with the function's __name__ and __qualname__ and, for a coroutine while the coroutine origin tracking depth d is not 0, cr_origin from the first d complete frames of the caller chain (innermost first, as code and lasti); it copies the frame into it with instr_ptr past the instruction, its stack as it is, owner FRAME_OWNED_BY_GENERATOR and gi_frame_state FRAME_CREATED, pops the frame without clearing it, gives the recursion counter back, and resumes the caller at instr_ptr + return_offset with the new object on top."
    source := "Python/bytecodes.c:5839-5861; _Py_MakeCoro, Objects/genobject.c:1117-1162; _PyCoro_ComputeOrigin, :1540-1570"
    status := .proven, prop := ``ReturnGeneratorRules, thm := some ``returnGeneratorRules_proven
    notes := "3.15 relaxed the stack assert to STACK_LEVEL() <= 2; the model copies whatever is there. The flag choice was checked on 3.15.2 (release build) with code.replace(co_flags=...): 0, CO_GENERATOR|CO_COROUTINE, CO_GENERATOR|CO_ASYNC_GENERATOR and all three give a coroutine. cr_origin keeps (code, lasti) per frame, from which CPython reads (co_filename, lineno, co_name); the machine has no line table. Not modelled: the allocation failures of _Py_MakeCoro (ERROR_IF) and of _PyCoro_ComputeOrigin." },
  { id := "bytecode-send", pyFile := "Python/bytecodes.c"
    pyFns := [op "SEND", op "_SEND"]
    statement := "For every object model, the generic SEND on (receiver, null_or_index, v): an exact generator or coroutine that is not running gets v on its frame, FRAME_EXECUTING, its exc_info item on top, return_offset = INSTRUCTION_SIZE + oparg, and runs inline with the other two left; otherwise with an index and v None (a virtual iterator) the next item and index replace them, the end jumps by oparg with the stack unchanged, an error keeps it; otherwise _PyIter_Send: the value replaces v, PYGEN_RETURN also jumps by oparg, an error keeps the stack. PyIter_Send answers through am_send when the type has one, else tp_iternext for None to an iterator and receiver.send(v) otherwise, a StopIteration (or NULL with nothing set) being PYGEN_RETURN with its value and any other exception PYGEN_ERROR."
    source := "Python/bytecodes.c:1676-1722; PyIter_Send, Objects/abstract.c:2930-2953; _PyForIter_VirtualIteratorNext, Python/ceval.c"
    status := .proven, prop := ``SendRules, thm := some ``sendRules_proven
    notes := "PyIter_Send itself is bytecode-iter-send. No PEP 523 hook is modelled (IS_PEP523_HOOKED is false)." },
  { id := "bytecode-iter-send", pyFile := "Objects/abstract.c"
    pyFns := []
    statement := "PyIter_Send, as SEND uses it, for every object model: am_send when the type has it; otherwise tp_iternext for None to an iterator, else the send method; a value is PYGEN_NEXT, NULL with nothing set or a StopIteration (a subclass included) PYGEN_RETURN with its value, anything else PYGEN_ERROR."
    source := "Objects/abstract.c:2930-2953"
    status := .proven, prop := ``IterSendRules, thm := some ``iterSendRules_proven
    notes := "Credits no row: Objects/abstract.c belongs to another module's inventory." },
  { id := "bytecode-traceback-here", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "label(error) adds the frame's traceback entry (PyTraceBack_Here) before exception_unwind, and RERAISE goes to exception_unwind without one; PyTraceBack_Here on an exception instance in a complete frame makes a new traceback object (tb_next the old traceback, the frame's code and instr_ptr) its __traceback__, and in an incomplete frame (before _co_firsttraceable, not a generator's) adds none."
    source := "Python/bytecodes.c:6460-6482; _PyFrame_IsIncomplete, Include/internal/pycore_interpframe.h:259-268; PyTraceBack_Here, Python/traceback.c"
    status := .proven, prop := ``TracebackRules, thm := some ``tracebackRules_proven
    notes := "Credits no row: the labels have no inventory rows, and PyTraceBack_Here is in Python/traceback.c. tb_frame is the frame's code only; frame objects are not modelled." },
  { id := "bytecode-with-except-start", pyFile := "Python/bytecodes.c"
    pyFns := [op "WITH_EXCEPT_START"]
    statement := "For every object model, WITH_EXCEPT_START on (exit_func, exit_self, lasti, prev_exc, val) with val an exception instance calls exit_func with exit_self first when it is not NULL, then type(val), val and val.__traceback__ (None for NULL), pushes the result above the five, and on an error leaves the stack as it was."
    source := "Python/bytecodes.c:4153-4187"
    status := .proven, prop := ``WithExceptStartRules, thm := some ``withExceptStartRules_proven },
  { id := "bytecode-end-async-for", pyFile := "Python/bytecodes.c"
    pyFns := [op "END_ASYNC_FOR", op "_END_ASYNC_FOR"]
    statement := "For every object model, END_ASYNC_FOR on (awaitable, exc) drops both when exc matches StopAsyncIteration (PyErr_GivenExceptionMatches, a subclass included), and otherwise re-raises exc through exception_unwind, with no traceback entry."
    source := "Python/bytecodes.c:1931-1958"
    status := .proven, prop := ``EndAsyncForRules, thm := some ``endAsyncForRules_proven
    notes := "The JUMPBY(0) is for monitoring only. On the re-raise the model drops the two before unwinding; the C unwinding to the handler's depth, below them, drops them." },
  { id := "bytecode-bind-keywords", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "For every object model, code object, function, **kwargs dict and keyword list, initialize_locals' keyword loop raises 'Q() keywords must be strings' for a keyword that is not a str, propagates an error of the slot lookup, raises 'Q() got multiple values for argument K' (K by PyObject_Str) for a keyword naming a parameter already set and otherwise binds it; a keyword naming no parameter goes into **kwargs with PyDict_SetItem of the keyword object, or, with no **kwargs, raises the positional-only error first when there are positional-only parameters and a keyword names one, else the unexpected keyword error."
    source := "Python/ceval.c:1803-1903"
    status := .proven, prop := ``BindKeywordsRules, thm := some ``bindKeywordsRules_proven
    notes := "Every keyword, an exact str too, is stored with PyDict_SetItem (KwHooks.setItem, the generic comparison), so a str-subclass key already in **kwargs gets its __eq__ run. Python code run by a hook gives the recursion counter back (keepRecursion), as every completed call does." },
  { id := "bytecode-find-kw-slot", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "For every object model and code object, the parameter a keyword names: an exact str by its text with nothing run; any other keyword object (a str subclass from a ** mapping) by PyObject_RichCompareBool(keyword, varname, Py_EQ) against co_varnames[co_posonlyargcount:total_args] in order, the first true comparison being the slot whatever the texts and an error being the result (kw_fail)."
    source := "Python/ceval.c:1819-1839"
    status := .proven, prop := ``FindKwSlotRules, thm := some ``findKwSlotRules_proven
    notes := "Checked on 3.15.2 with class S(str) whose __eq__ returns True, False, raises, or compares the text: f(**{S('zz'): 1}) binds abc when __eq__ is always true and raises its ValueError when it raises." },
  { id := "bytecode-initialize-locals", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "For every object model, code object, function object, frame, arguments and keywords, initialize_locals runs its stages in source order: with **kwargs a fresh dict is made first and stored at localsplus[total_args] (total_args + 1 with *args), and the keyword loop fills that dict; the positional arguments are copied, and with *args the rest are packed into a tuple at localsplus[total_args]; the keyword loop's error is the result even with too many positional arguments; too many without *args is then too_many_positional on the frame the keywords left, with func_defaults and func_qualname read after the loop; otherwise the defaults stage and then the keyword-only stage."
    source := "Python/ceval.c:1738-1966"
    status := .proven, prop := ``InitializeLocalsRules, thm := some ``initializeLocalsRules_proven },
  { id := "bytecode-defaults-fill", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "The positional defaults stage of initialize_locals: with argcount >= co_argcount nothing changes; otherwise m = co_argcount - defcount is a signed Py_ssize_t, an empty slot among argcount..m is missing_arguments, and with none the defaults i from max(n - m, 0) fill the empty slots m + i."
    source := "Python/ceval.c:1912-1940"
    status := .proven, prop := ``DefaultsFillRules, thm := some ``defaultsFillRules_proven },
  { id := "bytecode-kwonly-defaults", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "The keyword-only stage of initialize_locals: with keyword-only parameters, each unset slot of localsplus[co_argcount:total_args] takes __kwdefaults__[varname] by PyDict_GetItemRef (func_kwdefaults read again at each slot; a colliding key's __eq__ runs and its error is the result), else counts as missing; a missing one is missing_arguments (keyword-only) with func_qualname read then, and with none the frame is the result."
    source := "Python/ceval.c:1942-1966"
    status := .proven, prop := ``KwonlyDefaults, thm := some ``kwonlyDefaults_proven },
  { id := "bytecode-too-many-positional", pyFile := "Python/ceval.c"
    pyFns := ["too_many_positional"]
    statement := "For every code object, count, defaults tuple and frame, too_many_positional raises 'Q() takes S positional argument(s) but G[ positional argument(s) (and K keyword-only argument(s))] was/were given': S is 'from ATLEAST to N' with ATLEAST = co_argcount - defcount signed and the plural when there are defaults, else N with the plural for N != 1; the keyword-only part appears when K, the keyword-only locals already set, is not 0; 'was' only for G = 1 and K = 0."
    source := "Python/ceval.c:1616-1671"
    status := .proven, prop := ``TooManyPositionalMsg, thm := some ``tooManyPositionalMsg_proven
    notes := "The negative ATLEAST for a __defaults__ longer than the parameters is the refuted typeobj-too-many-positional-bound." },
  { id := "bytecode-posonly-keyword", pyFile := "Python/ceval.c"
    pyFns := ["positional_only_passed_as_keyword"]
    statement := "For every object model, code object and keyword list, positional_only_passed_as_keyword counts, positional-only name by name and in keyword order, an exact str keyword whose text is the name and any other keyword object for which PyObject_RichCompareBool(posonly_name, kwname, Py_EQ) is true, whose error is the result; the keywords counted are joined with ', ' into 'Q() got some positional-only arguments passed as keyword arguments: 'A, B'', and with none it changes nothing; on exact str keywords no Python code runs."
    source := "Python/ceval.c:1674-1735"
    status := .proven, prop := ``PosonlyKeywordRules, thm := some ``posonlyKeywordRules_proven },
  { id := "bytecode-unexpected-keyword", pyFile := "Python/ceval.c"
    pyFns := []
    statement := "For every object model, code object and keyword, the unexpected keyword TypeError is 'Q() got an unexpected keyword argument 'K'', followed by '. Did you mean 'S'?' exactly when _Py_CalculateSuggestions finds S among the names that may be passed by keyword; S is always such a name (never positional-only) and never K; for a keyword object that is not an exact str the suggestion is made from its str data and K is its PyObject_Str, whose error is the result."
    source := "Python/ceval.c:1851-1876; Python/suggestions.c:122-180"
    status := .proven, prop := ``UnexpectedKeywordRules, thm := some ``unexpectedKeywordRules_proven
    notes := "Part of initialize_locals (bytecode-bind-keywords). The suggestion model is TypeObj.calcSuggestion, shared with getargs.c's message; checked on 3.15.2: h(abd=1) for h(abc, *, defg=1) suggests 'abc', h(1, xyz=3) suggests nothing." },
  { id := "bytecode-missing-arguments", pyFile := "Python/ceval.c"
    pyFns := ["missing_arguments", "format_missing"]
    statement := "For every code object, defaults count, fast locals and qualname: when some required parameter is unset, missing_arguments raises TypeError 'Q() missing N required K argument[s]: L' where K is 'positional' (parameters 0..argcount-defcount) or 'keyword-only' (argcount..argcount+kwonlyargcount), the unset names are taken in parameter order, each rendered by PyObject_Repr (so quotes and non-printable characters are escaped as repr does), and L joins them as 'A', 'A and B', or 'A, B, ..., and Z' (format_missing's comma rule)."
    source := "Python/ceval.c:1513-1613"
    status := .proven, prop := ``CevalMsgs.MissingArgumentsMsg, thm := some ``CevalMsgs.missingArgumentsMsg_proven
    notes := "Wrong-function test: a different joiner, a missing Oxford comma, str() instead of repr() of a name or the wrong range all change the message. Checked on 3.15.2: f() for f(a,b,c,d,e) gives \"'a', 'b', 'c', 'd', and 'e'\"; a ZWJ in a name prints as '\\u200d'. Difftest family p_ceval." },
  { id := "bytecode-format-exc-check-arg", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_FormatExcCheckArg", "_PyEval_FormatExcUnbound"]
    statement := "For every code object, oparg and runtime: _PyEval_FormatExcUnbound raises UnboundLocalError 'cannot access local variable 'n' where it is not associated with a value' for an index below the first free variable and NameError 'cannot access free variable 'n' where it is not associated with a value in enclosing scope' otherwise, where n is the co_localsplusnames entry up to its first NUL ('%s' of PyUnicode_AsUTF8); _PyEval_FormatExcCheckArg allocates the args tuple and then the exception object and raises it, setting .name to the whole name only for NameError (UnboundLocalError's name stays None)."
    source := "Python/ceval.c:3449-3492; Python/ceval_macros.h:399-403; unicode_fromformat_write_utf8, Objects/unicodeobject.c:2623-2649; PyUnstable_Code_GetFirstFree, Objects/codeobject.c"
    status := .proven, prop := ``CevalMsgs.FormatExcUnboundRules, thm := some ``CevalMsgs.formatExcUnboundRules_proven
    notes := "The heap-level effect of _PyEval_FormatExcCheckArg is the companion theorem CevalMsgs.formatExcCheckArgRules_proven (FormatExcCheckArgRules). The _PyErr_Occurred guard at :3480 is unreachable from the three callers in bytecodes.c (they call it right after a NULL load with no error set), so it is not modelled. Checked on 3.15.2 with code.replace: co_varnames ('a\\x00b',) gives \"cannot access local variable 'a' ...\", a free 'a\\x00b' gives \"... free variable 'a' ...\" with .name 'a\\x00b' (refutation bytecode-format-exc-whole-name); difftest p_scope has NUL names. Scope: names are Lean Strings, so a lone surrogate (PyUnicode_AsUTF8 fails and its UnicodeEncodeError is the result, :3457-3459, probe) is outside the model's inputs." },
  { id := "bytecode-format-exc-whole-name", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_FormatExcUnbound", "_PyEval_FormatExcCheckArg"]
    statement := "For every code object, oparg below the first free variable and runtime, _PyEval_FormatExcUnbound's UnboundLocalError message names the whole co_localsplusnames entry."
    source := "Python/ceval.c:3449-3492", status := .refuted
    prop := ``CevalMsgs.FormatExcUnboundWholeName, thm := some ``CevalMsgs.formatExcUnboundWholeName_refuted
    bug := some "bytecode-unbound-name-nul-cut"
    notes := "co_varnames ('a\\x00b',): the message says 'a' (%s stops at the NUL)." },
  { id := "bytecode-check-except-type", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_CheckExceptTypeValid", "_PyEval_CheckExceptStarTypeValid"]
    statement := "For every right operand: _PyEval_CheckExceptTypeValid accepts an exception class, or a tuple (PyTuple_Check, subclasses included) all of whose items are exception classes, and otherwise raises TypeError 'catching classes that do not inherit from BaseException is not allowed'; _PyEval_CheckExceptStarTypeValid first runs that check (its error is the result) and then raises TypeError 'catching ExceptionGroup with except* is not allowed. Use except instead.' when the class, or any tuple item, is a subclass of BaseExceptionGroup."
    source := "Python/ceval.c:3341-3400"
    status := .proven, prop := ``CevalMsgs.CheckExceptStarRules, thm := some ``CevalMsgs.checkExceptStarRules_proven
    notes := "The plain check alone is CevalMsgs.checkExceptTypeValidRules_proven (CheckExceptTypeValidRules), stated for any classifier p that isExcClass computes, so 'always accept' or 'check only the first item' fail it. Difftest family p_ceval." },
  { id := "bytecode-check-except-type-valid", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_CheckExceptTypeValid"]
    statement := "_PyEval_CheckExceptTypeValid(right), for every value and state: right is a tuple (PyTuple_Check, subclasses included): accepted when every item is an exception class, and TypeError 'catching classes that do not inherit from BaseException is not allowed' at the first item that is not (a nested tuple is not); right is not a tuple: accepted when it is an exception class and the same TypeError otherwise. The state does not change apart from the exception."
    source := "Python/ceval.c:3341-3363"
    status := .proven, prop := ``CevalMsgs.CheckExceptTypeValidRules, thm := some ``CevalMsgs.checkExceptTypeValidRules_proven
    notes := "Wrong functions proven to fail (CevalMend.lean): accepting everything, looking only at the first item, one exception class in the tuple being enough, refusing every tuple. PyExceptionClass_Check and PyTuple_Check are isExcClass and tupleCheckItems? of the model, used as given. Difftest family p_ceval." },
  { id := "bytecode-match-class", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_MatchClass", "match_class_attr"]
    statement := "For every object model, subject, type, keyword names and count: a non-type is TypeError 'class pattern must refer to a class'; an isinstance error propagates and false is no match; with no positional sub-pattern the keyword attributes are looked up in order with no duplicate check (3.15: seen is NULL); with positional ones __match_args__ that is not an exact tuple is 'T.__match_args__ must be a tuple (got U)', a tuple of L < nargs items is 'T() accepts L positional sub-pattern[s] (nargs given)', and otherwise the names M[:nargs] ++ K are looked up in order: distinct names give the attributes, and the first name seen before is 'T() got multiple sub-patterns for attribute 'n'' after the lookups before it; with no __match_args__ only a _Py_TPFLAGS_MATCH_SELF type (bool, bytearray, bytes, dict, float, frozendict, frozenset, int, list, set, str, tuple or a subclass) accepts one positional sub-pattern, the subject itself."
    source := "Python/ceval.c:528-669"
    status := .proven, prop := ``CevalMsgs.MatchClassRules, thm := some ``CevalMsgs.matchClassRules_proven
    notes := "Rewritten for 3.15.2 (message, nattrs==0 early return, seen only when nargs > 0 and nattrs > 1, MATCH_SELF inherited by subclasses). Checked on 3.15.2: a duplicated keyword with no positional pattern matches; a duplicate across __match_args__ and a keyword is the TypeError. Difftest family p_ceval." },
  { id := "bytecode-match-keys", pyFile := "Python/ceval.c"
    pyFns := ["_PyEval_MatchKeys"]
    statement := "For every object model, mapping and keys tuple: no keys is the empty tuple and nothing is looked up; the error of looking up map.get is the result; then per key, PySet_Contains hashes it (an exact TypeError becomes 'cannot use 'T' as a set element (S)') and a key already seen is ValueError 'mapping pattern checks duplicate key (R)' with R its repr; otherwise PySet_Add hashes and looks it up again, adding it only if absent; then get(key, dummy) is called (with the bound self first) and a dummy result is None at once, other results are kept; after the last key the values in key order."
    source := "Python/ceval.c:440-523; set_unhashable_type, Objects/setobject.c:346-359"
    status := .proven, prop := ``CevalMsgs.MatchKeysRules, thm := some ``CevalMsgs.matchKeysRules_proven
    notes := "The hash-error translation is CevalMsgs.setKeyHashRules_proven (SetKeyHashRules). The double hash is observable: a key's __hash__ runs twice per key, which the difftest prints. The seen set compares the stored key first (set_compare_entry), as the shared Ceval.setContains (_PySet_Contains) now does too. Difftest family p_ceval." },
  { id := "bytecode-resume", pyFile := "Python/bytecodes.c"
    pyFns := [op "RESUME", op "_CHECK_PERIODIC_IF_NOT_YIELD_FROM", op "RESUME_CHECK",
              op "_RESUME_CHECK", op "RESUME_CHECK_JIT"]
    statement := "For every state, RESUME checks the eval breaker (a pending exception is raised with nothing popped, else nothing changes) exactly when its location bits are below RESUME_AFTER_YIELD_FROM, and does nothing otherwise; RESUME_CHECK and RESUME_CHECK_JIT do nothing with no event pending and otherwise run RESUME."
    source := "Python/bytecodes.c:168-248; Include/internal/pycore_opcode_utils.h:86-92"
    status := .proven, prop := ``ResumeRules, thm := some ``resumeRules_proven
    notes := "No monitoring tool is active in the machine, so _MAYBE_INSTRUMENT never re-instruments and the breaker's version bits equal the code's. A pending event whose handlers succeed is pendingExc = .null; RESUME_CHECK's deopt to RESUME then has the same effect as going on. _QUICKEN_RESUME is the quickening relation; _JIT is a no-op without tier 2." },
  { id := "bytecode-kwonly-defaults-borrowed", pyFile := "Python/ceval.c"
    pyFns := ["initialize_locals"]
    statement := "The keyword-only defaults loop of initialize_locals never reads freed memory, whatever the __eq__ of a key stored in __kwdefaults__ does to f.__kwdefaults__. It does not: func->func_kwdefaults is passed borrowed to PyDict_GetItemRef, so a non-str key with the parameter name's hash whose __eq__ sets f.__kwdefaults__ = None frees the dict, and compare_generic then reads mp->ma_keys of the freed dict."
    source := "invariant: no crash from pure-Python code; Python/ceval.c:1942-1966, Objects/dictobject.c:1182-1207, Objects/funcobject.c:875-906"
    status := .refuted, prop := ``KwDefC.KwonlyDefaultsNoCrash, thm := some ``KwDefC.kwonlyDefaultsNoCrash_refuted
    bug := some "bytecode-kwonly-defaults-borrowed-dict"
    notes := "Modelled in KwDefaultsC.lean over a reference-counted C heap (the machine's initializeLocals looks __kwdefaults__ up through KwHooks.dictGet, PyDict_GetItemRef with the generic comparison, so the key's __eq__ runs and the value is read after it, but its heap never frees). KwonlyDefaultsFixedOnUaf: holding a strong reference across the lookup turns the same state into the missing-argument TypeError." },
  -- The dict, frozendict and set specializations and BINARY_OP_SUBSCR_LIST_SLICE (SpecDictSet.lean).
  { id := "bytecode-dictset-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOS_DICT_SUBSCRIPT", op "_GUARD_NOS_DICT_STORE_SUBSCRIPT", op "_GUARD_TOS_ANY_DICT",
              op "_GUARD_TOS_DICT", op "_GUARD_TOS_FROZENDICT", op "_GUARD_TOS_ANY_SET", op "_GUARD_TOS_SET",
              op "_GUARD_TOS_FROZENSET"]
    statement := "On every stack, _GUARD_NOS_DICT_SUBSCRIPT admits an exact dict and an exact frozendict and _GUARD_NOS_DICT_STORE_SUBSCRIPT an exact dict only; _GUARD_TOS_ANY_DICT admits dict and frozendict, _GUARD_TOS_DICT dict, _GUARD_TOS_FROZENDICT frozendict, _GUARD_TOS_ANY_SET set and frozenset, _GUARD_TOS_SET set, _GUARD_TOS_FROZENSET frozenset; the TOS guards exit on any subclass instance, the NOS guards admit a subclass instance exactly when its mp_subscript / mp_ass_subscript is still dict's (never one without dict storage), and all exit on any other object or immediate, leaving the stack unchanged."
    source := "Python/bytecodes.c:1280-1305, :3363-3376; Python/specialize.c:1614-1618, :2458-2462; Objects/dictobject.c:3805-3809, :8318-8321"
    status := .proven, prop := ``DictSetGuards, thm := some ``dictSetGuards_proven
    notes := "SMOKE: a frozendict-warm d[k] site specialises to BINARY_OP_SUBSCR_DICT (3.14 required an exact dict); a dict subclass with its own __getitem__ never runs the dict path (its __getitem__ answers, the site becomes BINARY_OP_SUBSCR_GETITEM); d[k] = v on a frozendict after a dict-warm site gives \"'frozendict' object does not support item assignment\"; a subclass overriding __setitem__ gets its own method called; k in frozendict and k in frozenset specialise to CONTAINS_OP_DICT / CONTAINS_OP_SET. Wrong functions rejected: NOS_DICT_SUBSCRIPT admitting only an exact dict, admitting every dict subclass, STORE guard admitting frozendict, TOS_ANY_DICT using PyAnyDict_Check (admits a subclass), TOS_DICT admitting frozendict, TOS_SET admitting frozenset. _GUARD_TOS_DICT/_FROZENDICT/_SET/_FROZENSET are tier 2 only (Python/optimizer_bytecodes.c) and the pod has no tier-2 build, so those four were checked against the C source and the type tests (type(x) is dict etc.), not run. Subclass slot inspection (mpSubscriptIsDict) is covered by the difftest family p_dictset (MD, GD, MDB, SD, DD, FD classes)." },
  { id := "bytecode-dictset-guards-imm", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOS_DICT_SUBSCRIPT", op "_GUARD_NOS_DICT_STORE_SUBSCRIPT", op "_GUARD_TOS_ANY_DICT",
              op "_GUARD_TOS_DICT", op "_GUARD_TOS_FROZENDICT", op "_GUARD_TOS_ANY_SET", op "_GUARD_TOS_SET",
              op "_GUARD_TOS_FROZENSET"]
    statement := "Each of the eight dict and set guards exits with the stack unchanged when the value it tests is an immediate (int, str, None, float, ...)."
    source := "Python/bytecodes.c:1280-1305, :3363-3376"
    status := .proven, prop := ``DictSetGuardsImm, thm := some ``dictSetGuardsImm_proven },
  { id := "bytecode-subscr-dict", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_DICT", op "_BINARY_OP_SUBSCR_DICT", op "_BINARY_OP_SUBSCR_DICT_KNOWN_HASH"]
    statement := "_BINARY_OP_SUBSCR_DICT leaves _PyDict_Subscript(dict, sub) below both operands and keeps both on failure (ERROR_NO_POP); the KNOWN_HASH form does the same with _PyDict_SubscriptKnownHash and no hash() call, and equals it given the key's hash; BINARY_OP_SUBSCR_DICT runs it after the guard and pops both operands, is BINARY_OP when the guard refuses, and is BINARY_OP whenever the object model's [] on the container is _PyDict_Subscript."
    source := "Python/bytecodes.c:1307-1339; Python/optimizer_bytecodes.c:631-644; Python/optimizer_analysis.c:370-394"
    status := .proven, prop := ``SubscrDictOps, thm := some ``subscrDictOps_proven
    notes := "SMOKE (see bytecode-dictset-guards for the method); the site stays BINARY_OP_SUBSCR_DICT across a KeyError and a TypeError. Wrong functions rejected: popping the operands on failure (ERROR_IF), pushing the result above the operands, the KNOWN_HASH form calling hash(). _BINARY_OP_SUBSCR_DICT_KNOWN_HASH is tier 2 only and was not run (no tier-2 build on the pod); its theorem ties it to the tier-1 uop, which was. GenericSlotsShareBodies proves the builtin model's slot is _PyDict_Subscript." },
  { id := "bytecode-subscr-dict-body", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_SUBSCR_DICT", op "_BINARY_OP_SUBSCR_DICT_KNOWN_HASH", op "BINARY_OP_SUBSCR_DICT"]
    statement := "For every object model, _PyDict_Subscript on an exact dict or frozendict hashes the key first (an exact TypeError from hash() becomes TypeError(\"cannot use '<qualname>' as a dict key (<str(e)>)\"), \"frozendict key\" for a frozendict, any other exception re-raised), then runs _Py_dict_lookup on the index table as hash() left it, whose steps (DictLookupSteps) are do_lookup's: the slot at hash & mask, then mask & (i*5 + (perturb >>= 5) + 1) in size_t, DKIX_EMPTY ends not found, DKIX_DUMMY goes on, an entry is the key itself (identity), a different hash (skipped, nothing called) or the same hash (stored == key called; its error is the result; afterwards compare_generic's re-check dk == mp->ma_keys && ep->me_key == startkey (DictRecheckRules, for every allocator choice Rt.keysReuse): the same keys object passes while the entry is there; a table a resize made (allocated while the old was live), Py_EMPTY_KEYS, or a new table not at the freed one's address fails; a new table the allocator put at the freed address passes, with the same size and kind, exactly when its slot of the same C index holds the same key object (another size or kind stops the model); a failure restarts the lookup, and on a pass true is found at the entry ep now is and false goes on); a found value is the result, nothing found raises KeyError(key). Consequences: hash 224 over {x: v} with hash(x) == 224 compares x twice, the second answer deciding when the first is false; hash -2 (= hash(-1)) compares thirteen times before KeyError; a comparison after which the re-check fails (a resize, a removed entry, a new table elsewhere) restarts the lookup and the next comparison alone decides; a true answer after which it holds gives the value of the entry it holds at, in a new table at the old address that table's value."
    source := "Objects/dictobject.c:3755-3794, :2442-2460, :1081-1123, :1161-1173, :1182-1207, :1328-1391, :329, :794-863, :1126-1151, :2184, :2297, :3081-3106"
    status := .proven, prop := ``DictSubscriptBody, thm := some ``dictSubscriptBody_proven
    notes := "SMOKE on python3 3.15.2, `K('X', h) in d` for d = {K('A', h): 'v'} (one key, hash h, __eq__ always False, counted): h = 224 gives 2 comparisons, h = -2 gives 13, h = -1 gives 13 (hashed as -2), h = 15, 0, 7 give 1, h = 2**61-2 gives 12; with 2 keys of hash 224, 3; a False-then-True __eq__ at hash 224 makes d[K] return 'v' after two calls; d[K('X', -2)] = 1 makes 13 comparisons, then len 2; an __eq__ that inserts 10 keys (resizing) is called twice, the second deciding. The model keeps C's table (Ceval index-table section): dk_log2_size, the index array of DKIX_EMPTY/DKIX_DUMMY/entry slots, entries in insertion order, dk_usable, the unicode/general kind and the keys object's identity; the probe is do_lookup's in size_t (i = hash & mask; perturb >>= 5; i = mask & (i*5 + perturb + 1)), so a sequence can revisit a slot; compare_generic's identity test, then hash test, then __eq__ (stored key on the left), then the dk == mp->ma_keys && ep->me_key == startkey re-check (dictRecheck: dk == mp->ma_keys is a pointer test, so after an __eq__ that frees the table (dict.clear(), a resize) and makes another, the allocator may have given the new table the old address; that choice is the oracle Rt.keysReuse, consulted only when the new table was allocated after the old one was freed (not a resize's own table, which is allocated first, nor Py_EMPTY_KEYS), and the model then reads the slot of the same C index in the new table, kept as DictObj.slots, stopping on another size or kind), else DKIX_KEY_CHANGED and _Py_dict_lookup starts again; compare_unicode_unicode for an exact str key in a unicode table. Insertion: insert_to_emptydict into Py_EMPTY_KEYS (8 slots, kind from the key), insert_combined_dict (unicode to general resize, resize at dk_usable 0 to calculate_log2_keysize(3*used), find_empty_slot reusing DUMMY slots as the GIL build's is_unusable_slot does), delitem_common leaving DKIX_DUMMY, BUILD_MAP presized (dict_new_presized, more than 5 items). Wrong functions rejected: an identity-only lookup (fails the found clause), always-True (finds on the first false answer of the 224 clause), always-False (misses on the second true answer), keeping the first answer (the 224 clause with c1 false, c2 true), comparing each entry once (the 224 and -2 counts), a linear scan of same-hash entries in insertion order (the probe step clauses), ignoring the resize restart (DictRecheckRules: a table whose prevKeys is the old one is changed whatever the oracle), restarting whenever the keys object differs (fails the reuse clause of DictRecheckRules, and seed 7 of p_dictprobe, where CPython returned the re-added value), passing a reused address without the slot test or across sizes and kinds (the reuse and fault clauses), comparing key == stored (DictLookupSteps puts the stored key left). Also rejected: the 3.14 message, \"dict key\" for a frozendict, reformatting a TypeError subclass, KeyError(*key) for a tuple. Scope: split tables (instance __dict__) are not modelled; dictresize's MemoryError for log2 >= 64 (more than 2**62 entries) is not; dict(), dict.copy(), kwargs dicts and frozendict() start from Py_EMPTY_KEYS in the model rather than a presized or cloned table, so their probe positions can differ from C's after growth (the theorems quantify over any table, so they do not depend on this); the model's str/None/tuple/object hashes are stand-ins, so the concrete clauses are about int-valued __hash__ (224, -2 and -1 are hash(224), hash(-2), hash(-1)). Difftest: for p_dictprobe and p_dictset the model also runs each program with keysReuse true and CPython may match either outcome (bytecode_diff.py, allocator note); seed 7 x 3000 p_dictprobe 3000/3000 (one case matched the reuse outcome), seeds 207, 208 x 17000 17000/17000. " },
  { id := "bytecode-subscr-dict-subclass", pyFile := "Python/bytecodes.c"
    pyFns := [op "_BINARY_OP_SUBSCR_DICT", op "_BINARY_OP_SUBSCR_DICT_KNOWN_HASH"]
    statement := "For every object model, _PyDict_Subscript on an instance of a dict or frozendict subclass names a frozendict key for a frozendict subclass when hash() raises a TypeError; then, with the storage's _Py_dict_lookup (the index-table walk of bytecode-subscr-dict-body), a found value is the result and its error the result; nothing found looks up __missing__ on the type and returns its call with the key (self first for an unbound method), propagates the lookup's error, and without __missing__ raises KeyError(key)."
    source := "Objects/dictobject.c:3755-3783, :2442-2460"
    status := .proven, prop := ``DictSubscriptSubclass, thm := some ``dictSubscriptSubclass_proven
    notes := "SMOKE: MD(dict) and FD(frozendict) with __missing__ both specialise and call __missing__ ('missing', 'zz'); __missing__ = 5 gives \"'int' object is not callable\". The lookup is the table walk of bytecode-subscr-dict-body (probe, identity/hash/__eq__ checks, resize restart). Wrong functions rejected: KeyError without trying __missing__ on a subclass, looking __missing__ up on the instance dict, calling __missing__ for an exact dict or frozendict (the exact-dict clause of bytecode-subscr-dict-body)." },
  { id := "bytecode-store-subscr-dict", pyFile := "Python/bytecodes.c"
    pyFns := [op "STORE_SUBSCR_DICT", op "_STORE_SUBSCR_DICT", op "_STORE_SUBSCR_DICT_KNOWN_HASH"]
    statement := "_STORE_SUBSCR_DICT pushes the dict back after _PyDict_SetItem_Take2(dict, sub, value) and pops all three inputs when it fails; the KNOWN_HASH form does the same with the known-hash insertion and equals it given the key's hash; STORE_SUBSCR_DICT runs it after _GUARD_NOS_DICT_STORE_SUBSCRIPT and pops the dict, and is STORE_SUBSCR when the guard refuses or whenever the object model's container[sub] = value is _PyDict_SetItem_Take2."
    source := "Python/bytecodes.c:1454-1488; Python/optimizer_bytecodes.c:193-201"
    status := .proven, prop := ``StoreDictOps, thm := some ``storeDictOps_proven
    notes := "SMOKE: a dict-warm d[k] = v site is STORE_SUBSCR_DICT and stays so after an unhashable key and a frozendict. Wrong functions rejected: keeping the operands on failure (ERROR_NO_POP), leaving the dict on the stack after the macro, the KNOWN_HASH form calling hash(). _STORE_SUBSCR_DICT_KNOWN_HASH is tier 2 only and was not run (no tier-2 build)." },
  { id := "bytecode-store-subscr-dict-body", pyFile := "Python/bytecodes.c"
    pyFns := [op "_STORE_SUBSCR_DICT", op "_STORE_SUBSCR_DICT_KNOWN_HASH", op "STORE_SUBSCR_DICT"]
    statement := "For every object model, _PyDict_SetItem_Take2 on a dict or a dict-subclass instance hashes the key first (an exact TypeError reformatted as \"cannot use '<qualname>' as a dict key (...)\", any other exception re-raised); then into Py_EMPTY_KEYS it inserts with insert_to_emptydict and no lookup, and otherwise runs the live lookup of bytecode-subscr-dict-body (DictLookupSteps): its error is the result with nothing stored, a found entry gets the value in place (stored key kept, no new keys version), nothing found appends through insert_combined_dict (DictAppendRules: first EMPTY or DUMMY slot of the probe; a non-str key into a unicode table rebuilds it general at 2**calculate_log2_keysize(3*used) slots; dk_usable 0 rebuilds it at that size; USABLE_FRACTION(8) = 5). Consequences: hash 224 over a one-entry 8-slot table compares twice, the second answer deciding between replacing and appending; hash -2 compares thirteen times and appends; a comparison after which compare_generic's re-check fails (DictRecheckRules) restarts and the next comparison alone decides; a true answer after which it holds replaces the value of the entry it holds at (in a new table at the old address, that table's entry)."
    source := "Objects/dictobject.c:2733-2770, :2001-2049, :2054-2095, :1833-1909, :2156-2305, :2442-2460, :1081-1123, :1182-1207, :1328-1391, :581-628, :794-863, :1126-1151, :2184, :2297, :3081-3106"
    status := .proven, prop := ``DictStoreBody, thm := some ``dictStoreBody_proven
    notes := "SMOKE on python3 3.15.2, `K('X', h) in d` for d = {K('A', h): 'v'} (one key, hash h, __eq__ always False, counted): h = 224 gives 2 comparisons, h = -2 gives 13, h = -1 gives 13 (hashed as -2), h = 15, 0, 7 give 1, h = 2**61-2 gives 12; with 2 keys of hash 224, 3; a False-then-True __eq__ at hash 224 makes d[K] return 'v' after two calls; d[K('X', -2)] = 1 makes 13 comparisons, then len 2; an __eq__ that inserts 10 keys (resizing) is called twice, the second deciding. Store: d = {1: 'x'}; d[True] = 'y' leaves {1: 'y'}; sys.getsizeof is 224 for one to five keys and 352 at the sixth (8 slots, then calculate_log2_keysize(15) = 4), stays 224 when a key is inserted after deleting four of five (the full table is rebuilt from used = 1 at 8 slots, not from the 5 entries at 16), and goes from 184 to 224 when an int key joins {'a': 1} (unicode to general); after del d[A] in {A: 1, B: 2} (same hash 0) a new same-hash C takes A's DUMMY slot, so a lookup compares C before B (log ['C==X', 'B==X']); an __eq__ that resizes the dict is called twice, the second answer deciding (KeyError for (c1, c2) = (True, False)). The model keeps C's table (Ceval index-table section): dk_log2_size, the index array of DKIX_EMPTY/DKIX_DUMMY/entry slots, entries in insertion order, dk_usable, the unicode/general kind and the keys object's identity; the probe is do_lookup's in size_t (i = hash & mask; perturb >>= 5; i = mask & (i*5 + perturb + 1)), so a sequence can revisit a slot; compare_generic's identity test, then hash test, then __eq__ (stored key on the left), then the dk == mp->ma_keys && ep->me_key == startkey re-check (dictRecheck: dk == mp->ma_keys is a pointer test, so after an __eq__ that frees the table (dict.clear(), a resize) and makes another, the allocator may have given the new table the old address; that choice is the oracle Rt.keysReuse, consulted only when the new table was allocated after the old one was freed (not a resize's own table, which is allocated first, nor Py_EMPTY_KEYS), and the model then reads the slot of the same C index in the new table, kept as DictObj.slots, stopping on another size or kind), else DKIX_KEY_CHANGED and _Py_dict_lookup starts again; compare_unicode_unicode for an exact str key in a unicode table. Insertion: insert_to_emptydict into Py_EMPTY_KEYS (8 slots, kind from the key), insert_combined_dict (unicode to general resize, resize at dk_usable 0 to calculate_log2_keysize(3*used), find_empty_slot reusing DUMMY slots as the GIL build's is_unusable_slot does), delitem_common leaving DKIX_DUMMY, BUILD_MAP presized (dict_new_presized, more than 5 items). Wrong functions rejected: an identity-only lookup (fails the found clause), always-True (finds on the first false answer of the 224 clause), always-False (misses on the second true answer), keeping the first answer (the 224 clause with c1 false, c2 true), comparing each entry once (the 224 and -2 counts), a linear scan of same-hash entries in insertion order (the probe step clauses), ignoring the resize restart (DictRecheckRules: a table whose prevKeys is the old one is changed whatever the oracle), restarting whenever the keys object differs (fails the reuse clause of DictRecheckRules, and seed 7 of p_dictprobe, where CPython returned the re-added value), passing a reused address without the slot test or across sizes and kinds (the reuse and fault clauses), comparing key == stored (DictLookupSteps puts the stored key left). Also rejected for the store: appending a duplicate entry for an existing key, a new keys version on a replacement, storing before the comparison error, storing the new key over the stored one (dictReplaced keeps it), appending without resizing at dk_usable 0, a new slot instead of a reused DUMMY one (DictAppendRules' no-resize clause pins the first EMPTY-or-DUMMY probe slot), a looked-up insertion into Py_EMPTY_KEYS. Scope: split tables (instance __dict__) are not modelled; dictresize's MemoryError for log2 >= 64 (more than 2**62 entries) is not; dict(), dict.copy(), kwargs dicts and frozendict() start from Py_EMPTY_KEYS in the model rather than a presized or cloned table, so their probe positions can differ from C's after growth (the theorems quantify over any table, so they do not depend on this); the model's str/None/tuple/object hashes are stand-ins, so the concrete clauses are about int-valued __hash__ (224, -2 and -1 are hash(224), hash(-2), hash(-1)). Difftest: for p_dictprobe and p_dictset the model also runs each program with keysReuse true and CPython may match either outcome (bytecode_diff.py, allocator note); seed 7 x 3000 p_dictprobe 3000/3000 (one case matched the reuse outcome), seeds 207, 208 x 17000 17000/17000. " },
  { id := "bytecode-contains-dictset", pyFile := "Python/bytecodes.c"
    pyFns := [op "CONTAINS_OP_DICT", op "_CONTAINS_OP_DICT", op "CONTAINS_OP_SET", op "_CONTAINS_OP_SET"]
    statement := "_CONTAINS_OP_DICT and _CONTAINS_OP_SET leave b = (res ^ oparg) != 0 below both operands and keep both operands on failure (ERROR_NO_POP); the macros run them after _GUARD_TOS_ANY_DICT / _GUARD_TOS_ANY_SET and pop both operands, and are CONTAINS_OP when the guard refuses or whenever the object model's in on the container is dict_contains / _PySet_Contains."
    source := "Python/bytecodes.c:3378-3413"
    status := .proven, prop := ``ContainsOps, thm := some ``containsOps_proven
    notes := "SMOKE: frozendict- and frozenset-warm sites specialise; not in gives the negation (oparg 1). Wrong functions rejected: ignoring oparg, popping the operands on failure, pushing b above the operands." },
  { id := "bytecode-contains-dict-body", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CONTAINS_OP_DICT", op "CONTAINS_OP_DICT"]
    statement := "For every object model, PyDict_Contains on a dict, frozendict or instance of a subclass of either hashes the key first (an exact TypeError reformatted naming a dict or frozendict key, any other exception re-raised), then runs the live lookup of bytecode-subscr-dict-body (DictLookupSteps) in the storage as hash() left it: true when it finds a value, false when not, its error the result. Consequences: hash 224 over a one-entry 8-slot table answers c1 || c2 after two comparisons; hash -2 answers false after thirteen; a comparison after which compare_generic's re-check fails (DictRecheckRules) restarts and the next comparison alone decides; a true answer after which it holds answers true."
    source := "Objects/dictobject.c:5235-5292, :2442-2460, :1081-1123, :1161-1173, :1182-1207, :1328-1391, :794-863, :1126-1151, :2184, :2297, :3081-3106"
    status := .proven, prop := ``DictContainsBody, thm := some ``dictContainsBody_proven
    notes := "SMOKE on python3 3.15.2, `K('X', h) in d` for d = {K('A', h): 'v'} (one key, hash h, __eq__ always False, counted): h = 224 gives 2 comparisons, h = -2 gives 13, h = -1 gives 13 (hashed as -2), h = 15, 0, 7 give 1, h = 2**61-2 gives 12; with 2 keys of hash 224, 3; a False-then-True __eq__ at hash 224 makes d[K] return 'v' after two calls; d[K('X', -2)] = 1 makes 13 comparisons, then len 2; an __eq__ that inserts 10 keys (resizing) is called twice, the second deciding. Contains: [] in frozendict(a=1) gives the frozendict-key message; True in {1: 'x'} is True. The model keeps C's table (Ceval index-table section): dk_log2_size, the index array of DKIX_EMPTY/DKIX_DUMMY/entry slots, entries in insertion order, dk_usable, the unicode/general kind and the keys object's identity; the probe is do_lookup's in size_t (i = hash & mask; perturb >>= 5; i = mask & (i*5 + perturb + 1)), so a sequence can revisit a slot; compare_generic's identity test, then hash test, then __eq__ (stored key on the left), then the dk == mp->ma_keys && ep->me_key == startkey re-check (dictRecheck: dk == mp->ma_keys is a pointer test, so after an __eq__ that frees the table (dict.clear(), a resize) and makes another, the allocator may have given the new table the old address; that choice is the oracle Rt.keysReuse, consulted only when the new table was allocated after the old one was freed (not a resize's own table, which is allocated first, nor Py_EMPTY_KEYS), and the model then reads the slot of the same C index in the new table, kept as DictObj.slots, stopping on another size or kind), else DKIX_KEY_CHANGED and _Py_dict_lookup starts again; compare_unicode_unicode for an exact str key in a unicode table. Insertion: insert_to_emptydict into Py_EMPTY_KEYS (8 slots, kind from the key), insert_combined_dict (unicode to general resize, resize at dk_usable 0 to calculate_log2_keysize(3*used), find_empty_slot reusing DUMMY slots as the GIL build's is_unusable_slot does), delitem_common leaving DKIX_DUMMY, BUILD_MAP presized (dict_new_presized, more than 5 items). Wrong functions rejected: an identity-only lookup (fails the found clause), always-True (finds on the first false answer of the 224 clause), always-False (misses on the second true answer), keeping the first answer (the 224 clause with c1 false, c2 true), comparing each entry once (the 224 and -2 counts), a linear scan of same-hash entries in insertion order (the probe step clauses), ignoring the resize restart (DictRecheckRules: a table whose prevKeys is the old one is changed whatever the oracle), restarting whenever the keys object differs (fails the reuse clause of DictRecheckRules, and seed 7 of p_dictprobe, where CPython returned the re-added value), passing a reused address without the slot test or across sizes and kinds (the reuse and fault clauses), comparing key == stored (DictLookupSteps puts the stored key left). Also rejected for contains: the dict wording for a frozendict, swallowing the comparison error. Scope: split tables (instance __dict__) are not modelled; dictresize's MemoryError for log2 >= 64 (more than 2**62 entries) is not; dict(), dict.copy(), kwargs dicts and frozendict() start from Py_EMPTY_KEYS in the model rather than a presized or cloned table, so their probe positions can differ from C's after growth (the theorems quantify over any table, so they do not depend on this); the model's str/None/tuple/object hashes are stand-ins, so the concrete clauses are about int-valued __hash__ (224, -2 and -1 are hash(224), hash(-2), hash(-1)). Difftest: for p_dictprobe and p_dictset the model also runs each program with keysReuse true and CPython may match either outcome (bytecode_diff.py, allocator note); seed 7 x 3000 p_dictprobe 3000/3000 (one case matched the reuse outcome), seeds 207, 208 x 17000 17000/17000. " },
  { id := "bytecode-contains-set-body", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CONTAINS_OP_SET", op "CONTAINS_OP_SET"]
    statement := "For every object model, _PySet_Contains on a set or frozenset hashes the key first; when hash() raises, a key passing PySet_Check (a set or set subclass, not a frozenset) with a TypeError pending (subclasses included) is looked up with frozenset_hash_impl(key), a TypeError for any other key becomes TypeError(\"cannot use '<qualname>' as a set element (...)\"), and any other exception is re-raised; then the lookup answers false with no entry of that hash, true when the first entry with the hash holds the key itself, and the error of stored == key (stored key on the left) when it holds another."
    source := "Objects/setobject.c:2544-2564, :345-359, :413-434, :136-192, :221-251"
    status := .proven, prop := ``SetContainsBody, thm := some ``setContains_proven
    notes := "SMOKE: S({1}) in {frozenset({1})} and S4 (hash raises a TypeError subclass) give True; S2 (ValueError) propagates; a frozenset subclass with __hash__ = None gives \"cannot use 'FS' as a set element (unhashable type: 'FS')\"; the stored key's __eq__ runs. Wrong functions rejected: PySet_CheckExact (no retry for a subclass), an exact-TypeError test for the retry, PyAnySet_Check (would retry the frozenset subclass), comparing key == stored. Scope (Ceval.frozenProbe): C tests identity before the hash on a frozenset, so a key stored under a hash that has changed is found when its slot lies on the new probe sequence; the model, with no table layout, looks only at entries with the same hash. A smoke test with a hash changed from 1 to 2 gives False on both set and frozenset, as the model does." },
  { id := "bytecode-subscr-list-slice", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_LIST_SLICE", op "_BINARY_OP_SUBSCR_LIST_SLICE"]
    statement := "For every object model, _PyList_SliceSubscript on an exact list and a slice converts the step first: a zero step raises ValueError('slice step cannot be zero') and a failing step conversion is the result, before the start's __index__ runs; with None or compact-int parts it answers a new list of the items at RangeSlice.listSlicePositions for the list's length. The uop leaves that list below both operands and keeps them on failure; the macro, after its two guards, pops both and is BINARY_OP whenever the object model's [] on these operands is _PyList_SliceSubscript."
    source := "Python/bytecodes.c:1164-1183; Objects/listobject.c:3654-3709; Objects/sliceobject.c:219-304"
    status := .proven, prop := ``ListSliceBody, thm := some ``listSliceBody_proven
    notes := "SMOKE: a warm l[s] site is BINARY_OP_SUBSCR_LIST_SLICE; slice(I(raising), None, 0) raises the ValueError with no __index__ call, slice(I(raising), None, I(raising)) raises the step's error after one __index__ call, an __index__ that clears the list gives [] (Py_SIZE read after the conversions), and [::-2], [-3:100:2], [2**62:-2**62:-3] agree. Wrong functions rejected: converting start before step, reading the length before the conversions (difftest family p_dictset), step 1 for a negative step. Uop and macro shapes are ListSliceOps (bytecode-subscr-list-slice-ops)." },
  { id := "bytecode-subscr-list-slice-ops", pyFile := "Python/bytecodes.c"
    pyFns := [op "BINARY_OP_SUBSCR_LIST_SLICE", op "_BINARY_OP_SUBSCR_LIST_SLICE"]
    statement := "On an exact list and a slice, _BINARY_OP_SUBSCR_LIST_SLICE leaves _PyList_SliceSubscript(list, sub) below both operands and keeps both on failure (ERROR_NO_POP); BINARY_OP_SUBSCR_LIST_SLICE passes both guards, pops both operands after a success, and is BINARY_OP whenever the object model's [] on these operands is _PyList_SliceSubscript."
    source := "Python/bytecodes.c:1164-1183"
    status := .proven, prop := ``ListSliceOps, thm := some ``listSliceOps_proven },
  { id := "bytecode-dictset-generic-slots", pyFile := "Python/bytecodes.c"
    pyFns := []
    statement := "The builtin object model's generic slots call the bodies the fast paths call, for every inner model: [] on an exact dict or frozendict is _PyDict_Subscript and in is dict_contains, container[k] = v on an exact dict is _PyDict_SetItem_Take2, in on a set or frozenset is _PySet_Contains, and [] on an exact list with a slice is _PyList_SliceSubscript."
    source := "Objects/dictobject.c:3805-3809, :8318-8321; Objects/setobject.c; Objects/listobject.c:3724-3726"
    status := .proven, prop := ``GenericSlotsShareBodies, thm := some ``genericSlotsShareBodies_proven
    notes := "With the slot hypotheses of bytecode-subscr-dict, bytecode-store-subscr-dict, bytecode-contains-dictset and bytecode-subscr-list-slice-ops, this makes each fast path equal to its generic instruction up to the object model's fuel layer." },
  { id := "bytecode-load-build-class", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_BUILD_CLASS"]
    statement := "For every object model and every builtins mapping: LOAD_BUILD_CLASS asks the frame's builtins for '__build_class__' with _PyMapping_GetOptionalItem2 (a storage lookup on an exact dict or frozendict; __getitem__ on anything else, a KeyError meaning absent, so a dict subclass's __missing__ runs), propagates that error with the stack unchanged, raises NameError('__build_class__ not found') when absent, and pushes the value found."
    source := "Python/bytecodes.c:1986-1996; PyMapping_GetOptionalItem, Objects/abstract.c"
    status := .proven, prop := ``LoadBuildClassFull, thm := some ``loadBuildClassFull_proven
    notes := "SMOKE on python3 3.15.2 (exec with a builtins mapping): {} gives NameError '__build_class__ not found'; a mapping whose __getitem__ raises ValueError propagates it; KeyError gives the NameError; a dict subclass's __missing__ is called; a custom __build_class__ is used. Wrong functions rejected: reading the module's builtins instead of the frame's (difftest names family, B mapping printing 'B get __build_class__'), turning every lookup error into NameError, a storage-only lookup on a non-dict mapping. Difftest: p_names (inner class statement under each builtins/globals/locals kind)." },
  { id := "bytecode-setup-annotations", pyFile := "Python/bytecodes.c"
    pyFns := [op "SETUP_ANNOTATIONS"]
    statement := "For every object model: SETUP_ANNOTATIONS with no locals raises SystemError('no locals found when setting up annotations'); otherwise it asks the locals for '__annotations__' with _PyMapping_GetOptionalItem2, propagating that error; when present (any value) it does nothing more; when absent it stores a new empty dict with PyObject_SetItem, whose error propagates; the stack is unchanged on every exit."
    source := "Python/bytecodes.c:2583-2604"
    status := .proven, prop := ``SetupAnnotationsFull, thm := some ``setupAnnotationsFull_proven
    notes := "SMOKE: emitted only for code compiled with from __future__ import annotations (module and class bodies); a locals mapping whose get raises propagates; one whose setitem raises propagates; an existing __annotations__ = 5 is left alone. Wrong functions rejected: always storing a fresh dict (overwrites 5), PyDict_SetItem on a non-dict mapping (bypasses L.__setitem__), treating a non-dict value as absent. Difftest: p_names with the inner code compiled with the annotations future flag (30% of names cases), so SETUP_ANNOTATIONS runs on dict, L-mapping and frozendict locals." },
  { id := "bytecode-load-from-dict-or-deref", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_FROM_DICT_OR_DEREF"]
    statement := "For every object model: LOAD_FROM_DICT_OR_DEREF oparg asks the mapping on top for co_localsplusnames[oparg] first (PyMapping_GetOptionalItem), keeping the mapping on its error; a value found replaces the mapping, after _PyLazyImport_Reify when it is a lazy import placeholder (whose error keeps the mapping); when absent the contents of the cell in local oparg replace it, and an empty cell raises the unbound free-variable NameError with the mapping kept."
    source := "Python/bytecodes.c:2393-2422"
    status := .proven, prop := ``LoadFromDictOrDerefFull, thm := some ``loadFromDictOrDerefFull_proven
    notes := "SMOKE: a class body reading a deleted enclosing variable gives NameError \"cannot access free variable 'x' where it is not associated with a value in enclosing scope\"; a __prepare__ mapping is consulted first (its get runs before the cell); a raising mapping propagates. Wrong functions rejected: reading the cell first, popping the mapping on error, ignoring the lazy-import reification (3.15 change). Difftest: p_classfunc (outer() with x bound, rebound or deleted before a second class body)." },
  { id := "bytecode-make-function", pyFile := "Python/bytecodes.c"
    pyFns := [op "_MAKE_FUNCTION", op "MAKE_FUNCTION"]
    statement := "For every object model: MAKE_FUNCTION on a code object calls PyFunction_New(code, frame globals): the docstring is the str first constant under CO_HAS_DOCSTRING and None otherwise; __module__ is the globals' '__name__' looked up in their storage (its lookup error is the result, absent gives NULL, shown as None); the builtins come from _PyDict_LoadBuiltinsFromGlobals (the globals' '__builtins__' entry, a module replaced by its dict, absent giving the current frame's builtins, a lookup error the result); the new function has no defaults, kwdefaults, closure or annotate. On error the code object stays (ERROR_NO_POP); otherwise func_version is set to co_version and _MAKE_FUNCTION leaves (func, code), MAKE_FUNCTION the function."
    source := "Python/bytecodes.c:5807-5824; Objects/funcobject.c:157-249, :376-379; Objects/dictobject.c:2695-2726; Python/ceval.c:2633-2640"
    status := .proven, prop := ``MakeFunctionFull, thm := some ``makeFunctionFull_proven
    notes := "SMOKE: exec with globals {} gives f.__module__ None and f.__builtins__ is the frame's builtins; __name__ 'mm' or 5 in the globals becomes __module__; with __builtins__ = {'len': lambda x: 99} in the globals, a function defined there sees len as 99 (its builtins come from the globals, not the frame); a string that is not the first statement gives __doc__ None; a dict-subclass globals' __getitem__ is not called for __name__. Wrong functions rejected: hard-coded '__main__' module (the earlier model), the frame's builtins, PyObject_GetItem for __name__, the first constant as docstring without the flag. Difftest: p_names ('def f' with __doc__, __module__, type(__builtins__)) and p_classfunc." },
  { id := "bytecode-set-function-attribute", pyFile := "Python/bytecodes.c"
    pyFns := [op "SET_FUNCTION_ATTRIBUTE"]
    statement := "SET_FUNCTION_ATTRIBUTE oparg on (attr, func) sets in place exactly the field _Py_FunctionAttributeOffsets[oparg] names (0x01 __defaults__, 0x02 __kwdefaults__, 0x04 func_annotations, 0x08 __closure__, 0x10 __annotate__), no other field, and pushes the same function back."
    source := "Python/bytecodes.c:5826-5837; Python/ceval.c:426-432; Include/internal/pycore_opcode_utils.h:64-68"
    status := .proven, prop := ``SetFunctionAttributeRules, thm := some ``setFunctionAttributeRules_proven
    notes := "SMOKE: the 3.15 compiler emits 0x02, 0x01, 0x08 and 0x10 (0x04 is never emitted); def f(x=a, *, y=a+1) -> int in a closure gives __defaults__ (2,), __kwdefaults__ {'y': 3}, one closure cell and a non-None __annotate__. Wrong functions rejected: a swapped defaults/kwdefaults map, a new function object (identity), clearing other fields. Difftest: p_classfunc (mk/p/lambda attributes)." },
  { id := "bytecode-exit-init-check", pyFile := "Python/bytecodes.c"
    pyFns := [op "EXIT_INIT_CHECK"]
    statement := "EXIT_INIT_CHECK pops None; on anything else it raises TypeError(\"__init__() should return None, not '%.200s'\") with the type's tp_name and keeps the value on the stack (ERROR_NO_POP)."
    source := "Python/bytecodes.c:4825-4833"
    status := .proven, prop := ``ExitInitCheckRules, thm := some ``exitInitCheckRules_proven
    notes := "SMOKE: a warm I(v) site (CALL_ALLOC_AND_ENTER_INIT) gives the message with 'int', 'str', 'list', 'float' for 1, 'x', [], 2.5, and None passes. Wrong functions rejected: accepting any falsy value, the value's repr instead of its type name, popping on error. Difftest: p_classfunc (warm I(v) with each return kind)." },
  { id := "bytecode-unpack-unique", pyFile := "Python/bytecodes.c"
    pyFns := [op "_UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE", op "_UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE", op "_UNPACK_SEQUENCE_UNIQUE_TUPLE"]
    statement := "On a tuple of 2, 3 or oparg items, the tier-2 uops _UNPACK_SEQUENCE_UNIQUE_TWO_TUPLE, _UNPACK_SEQUENCE_UNIQUE_THREE_TUPLE and _UNPACK_SEQUENCE_UNIQUE_TUPLE replace it by its items with item 0 on top, and the two- and oparg-item forms equal the tier-1 _UNPACK_SEQUENCE_TWO_TUPLE and _UNPACK_SEQUENCE_TUPLE they replace on the same state."
    source := "Python/bytecodes.c:2080-2087, :2089-2097, :2114-2126; Python/optimizer_bytecodes.c:2133-2146"
    status := .proven, prop := ``UnpackUniqueRules, thm := some ``unpackUniqueRules_proven
    notes := "Tier 2 only (the pod interpreter has no JIT, so they cannot run there); the only C difference from the tier-1 uops is _PyStolenTuple_Free of a tuple with no other reference, unobservable, and the model's heap does not free. Wrong functions rejected by the equalities with the tier-1 uops whose behaviour the difftest covers (p_unpack, p_classfunc): reversed order (item 0 at the bottom), dropping the last item, leaving the tuple." },
  { id := "bytecode-load-super-attr", pyFile := "Python/bytecodes.c"
    pyFns := [op "_LOAD_SUPER_ATTR", op "LOAD_SUPER_ATTR"]
    statement := "For every object model, LOAD_SUPER_ATTR (not instrumented) on (global_super, class, self): with oparg & 2 it calls global_super(class, self); without it and global_super not the super type, global_super(); without it and the super type, super_init_without_args on the current frame (RuntimeError 'super(): no arguments' for co_argcount 0, 'super(): arg[0] deleted' for a NULL first local or an empty first-local cell under CO_FAST_CELL, the first free variable named __class__ found by a scan from PyUnstable_Code_GetFirstFree, 'super(): bad __class__ cell' for a NULL slot, 'super(): empty __class__ cell', 'super(): __class__ is not a type (%s)', 'super(): __class__ cell not found') then super(type, first argument). The call's error pops the three operands; then PyObject_GetAttr(super, co_names[oparg >> 2]), whose error pops them and whose result replaces them, with NULL above it when oparg & 1."
    source := "Python/bytecodes.c:2692-2743; Objects/typeobject.c:12919-12998, :13019-13059, :13090-13128"
    status := .proven, prop := ``LoadSuperAttrFull, thm := some ``loadSuperAttrFull_proven
    notes := "SMOKE: nonlocal __class__ rebound to 5 gives RuntimeError 'super(): __class__ is not a type (int)' (the earlier model passed the stack's class instead of reading the frame, and got this wrong); a shadowing global super (an exec globals entry the compiler cannot see) is called with no arguments for super() and two for super(B, self); del self gives UnboundLocalError first (LOAD_FAST_CHECK). Wrong functions rejected: substituting (class, self) from the stack for the zero-argument call, calling a shadowing super with (class, self), popping nothing on error, no NULL for the method form. The instrumented opcode is out of scope (monitoring events). Note: a module that binds or merely uses the name super at top level compiles super() in methods as an ordinary CALL, whose zero-argument form the concrete object model does not have, so the difftest avoids it. Difftest: p_classfunc, p_class, p_names (SHADOW)." },
  { id := "bytecode-load-super-attr-attr", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_SUPER_ATTR_ATTR"]
    statement := "For every object model, LOAD_SUPER_ATTR_ATTR on (global_super, class, self) exits when global_super is not the super type or class is not a type, and dispatch then runs LOAD_SUPER_ATTR on the same state; otherwise _PySuper_Lookup(class, self, co_names[oparg >> 2], NULL) replaces the operands, its error popping them."
    source := "Python/bytecodes.c:2745-2759"
    status := .proven, prop := ``LoadSuperAttrAttrRules, thm := some ``loadSuperAttrAttrRules_proven
    notes := "SMOKE: a warm super().x site is LOAD_SUPER_ATTR_ATTR and gives the class attribute; a warm super(B, self).f() site, after B is rebound to 5, exits and the generic call raises 'super() argument 1 must be a type, not int'. Wrong functions rejected: no exit for a non-type class (would call _PySuper_Lookup on 5), keeping operands on error, always exiting (fails the success clause)." },
  { id := "bytecode-load-super-attr-method", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_SUPER_ATTR_METHOD", op "_GUARD_LOAD_SUPER_ATTR_METHOD", op "_LOAD_SUPER_ATTR_METHOD"]
    statement := "For every object model, LOAD_SUPER_ATTR_METHOD on (global_super, class, self) exits like LOAD_SUPER_ATTR_ATTR (to LOAD_SUPER_ATTR on the same state); otherwise _PySuper_Lookup(class, self, name, p) with the method-found flag p exactly when Py_TYPE(self)->tp_getattro is PyObject_GenericGetAttr; its error keeps all three operands (ERROR_NO_POP); its result attr replaces them with self above it when a method was found and NULL otherwise."
    source := "Python/bytecodes.c:2761-2765, :2774-2810"
    status := .proven, prop := ``LoadSuperAttrMethodRules, thm := some ``loadSuperAttrMethodRules_proven
    notes := "SMOKE: a warm super().f() site is LOAD_SUPER_ATTR_METHOD; a class with __getattribute__ gives the same result through the NULL-flag path; super().nope raises \"'super' object has no attribute 'nope'\". Wrong functions rejected: popping on error (the 3.15 body keeps operands), pushing self when no method was found, ignoring the tp_getattro test." },
  { id := "bytecode-call-non-py", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_IS_NOT_PY_CALLABLE", op "_CALL_NON_PY_GENERAL", op "CALL_NON_PY_GENERAL"]
    statement := "For every object model and live callable, with len(args) = oparg: CALL_NON_PY_GENERAL exits when the callable is exactly a function or a bound method; otherwise _Py_VectorCall_StackRefSteal(callable, [self] + args, NULL) replaces the operands before _CHECK_PERIODIC_AT_END and its error pops them; and dispatch always gives what CALL gives on the same state."
    source := "Python/bytecodes.c:4541-4575, :4457; Python/ceval.c:729-765"
    status := .proven, prop := ``CallNonPyRules, thm := some ``callNonPyRules_proven
    notes := "SMOKE: a warm c(x) site with a callable instance is CALL_NON_PY_GENERAL and returns its result; its ValueError propagates; then a function and a bound method give their results through the exit. Wrong functions rejected: always exiting (fails the result clause), dropping self_or_null, keeping operands on error. Scope: _Py_VectorCall_StackRefSteal's stack conversion fails only on memory exhaustion, not modelled. Difftest: p_classfunc (site/sitek/sitex warm, then fn), p_call_generic." },
  { id := "bytecode-call-kw-non-py", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_IS_NOT_PY_CALLABLE_KW", op "_CALL_KW_NON_PY", op "CALL_KW_NON_PY"]
    statement := "For every object model and live callable, with len(args) = oparg and a kwnames tuple: CALL_KW_NON_PY exits to CALL_KW when the callable is exactly a function or a bound method; otherwise _Py_VectorCall_StackRefSteal(callable, [self] + args, kwnames) replaces the operands before _CHECK_PERIODIC_AT_END (CALL_KW's result followed by a periodic check CALL_KW lacks) and its error pops them, as CALL_KW's does."
    source := "Python/bytecodes.c:5565-5569, :5578-5613"
    status := .proven, prop := ``CallKwNonPyRules, thm := some ``callKwNonPyRules_proven
    notes := "SMOKE: a warm c(x, q=1) site is CALL_KW_NON_PY and passes q; errors propagate; functions and methods go through the exit. Wrong functions rejected: dropping kwnames, treating the keyword values as positional, popping nothing on error. The extra _CHECK_PERIODIC_AT_END only moves when a pending signal or async exception is raised." },
  { id := "bytecode-call-ex-non-py", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_IS_NOT_PY_CALLABLE_EX", op "_CALL_FUNCTION_EX_NON_PY_GENERAL", op "CALL_EX_NON_PY_GENERAL"]
    statement := "For every object model, CALL_EX_NON_PY_GENERAL on (func, NULL, callargs, kwargs) exits to CALL_FUNCTION_EX when func is exactly a function, before callargs is converted; otherwise it raises 'Value after * must be an iterable, not T' for a non-iterable and propagates a failing tuple(), keeping every operand, continues on the converted tuple, and with a tuple calls PyObject_Call(func, callargs, kwargs), whose result replaces the operands before _CHECK_PERIODIC_AT_END and whose error pops them, exactly as CALL_FUNCTION_EX does for a non-function."
    source := "Python/bytecodes.c:5620-5635, :5773-5799; Python/ceval.c:3402-3412"
    status := .proven, prop := ``CallExNonPyRules, thm := some ``callExNonPyRules_proven
    notes := "SMOKE: a warm c(*x) site is CALL_EX_NON_PY_GENERAL; c(*5) gives 'Value after * must be an iterable, not int'; a function and a bound method give their results. after warming with a callable instance, a function given It() (an iterable that prints when iterated) iterates it once through the exit. Wrong functions rejected: passing the iterable unconverted, popping on the conversion error, always exiting (fails the result clause). Scope: the model's functions all have vectorcall == _PyFunction_Vectorcall (PyFunction_SetVectorcall is C API only)." }
  ,
  -- Iteration uops and their tier-2 forms (SpecIterTier2.lean).
  { id := "bytecode-get-iter-trad", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GET_ITER_TRAD"]
    statement := "For every object model, _GET_ITER_TRAD replaces the iterable by PyObject_GetIter's iterator with NULL above it, and when PyObject_GetIter raises propagates the exception with the iterable popped (ERROR_IF); on every live value the optimizer gives it (no _tp_iteritem, tp_iter not PyObject_SelfIter, so not a coroutine) it equals _GET_ITER for every oparg."
    source := "Python/bytecodes.c:3776-3782; _PyEval_GetIter, Python/ceval.c:1131-1163; Python/optimizer_bytecodes.c:1427-1440"
    status := .proven, prop := ``GetIterTradRules, thm := some ``getIterTradRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: pushing a tagged 0 instead of NULL (the success clause), keeping the iterable on error (ERROR_NO_POP, the error clause), calling PyObject_GetIter on a coroutine in a plain generator's yield from without the TypeError (cannot arise: the optimizer requires tp_iter, and the equality with _GET_ITER is stated only off coroutines)." },
  { id := "bytecode-for-iter-tier-two", pyFile := "Python/bytecodes.c"
    pyFns := [op "_FOR_ITER_TIER_TWO"]
    statement := "For every object model and state, _FOR_ITER_TIER_TWO with the exit target the translator gives it (jump_target + 1, the code unit after END_FOR, for an instruction with at most one EXTENDED_ARG) equals _FOR_ITER: the same _PyForIter_VirtualIteratorNext call, the item pushed with the new index, an error kept on the stack (ERROR_NO_POP), and at the end tier 1 resumes exactly where JUMPBY(oparg + 1) goes with both slots kept."
    source := "Python/bytecodes.c:3825-3836, :3810-3821; Python/optimizer.c:494-514, :994-1022"
    status := .proven, prop := ``ForIterTierTwo, thm := some ``forIterTierTwo_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: exiting to the FOR_ITER instruction (target = this, which would call tp_iternext a second time: next_instr differs), ERROR_IF instead of ERROR_NO_POP (pops the slots), exiting before pushing an item." },
  { id := "bytecode-iter-next-inline", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_TYPE_ITER", op "_ITER_NEXT_INLINE"]
    statement := "For every object model, on a stack with NULL in the index slot: _ITER_NEXT_INLINE fn, with fn the iterator's tp_iternext and the exit target past END_FOR, equals FOR_ITER (item pushed, slot unchanged; StopIteration or a bare NULL ends the loop past END_FOR with both slots kept; any other exception propagates with them kept); _GUARD_TYPE_ITER T passes unchanged exactly when the iterator's type is T and otherwise exits with the state unchanged; and the pair is FOR_ITER either way."
    source := "Python/bytecodes.c:3838-3861; _PyForIter_VirtualIteratorNext, Python/ceval.c:3709-3739; Python/optimizer_bytecodes.c:1456-1477"
    status := .proven, prop := ``IterNextInlineRules, thm := some ``iterNextInlineRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: propagating StopIteration instead of ending the loop, treating a bare NULL as an error, replacing the index slot by the item (the slot is untouched), a guard that also passes on another type (the T' != T clause)." },
  { id := "bytecode-guard-nos-iter-virtual", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOS_ITER_VIRTUAL"]
    statement := "For every live value under the top, _GUARD_NOS_ITER_VIRTUAL exits with the stack unchanged exactly when that value's type has no _tp_iteritem (not an exact list, tuple, str or bytes; subclasses have none), and passes changing nothing otherwise."
    source := "Python/bytecodes.c:3863-3866"
    status := .proven, prop := ``GuardNosIterVirtual, thm := some ``guardNosIterVirtual_proven
    notes := "No optimizer pass of 3.15.2 emits it (it appears only in the generated tables). Wrong functions rejected: the inverted test, testing tp_iter == PyObject_SelfIter (a list would exit), testing PyList_CheckExact (a str would exit)." },
  { id := "bytecode-for-iter-virtual", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER_VIRTUAL", op "_FOR_ITER_VIRTUAL", op "_FOR_ITER_VIRTUAL_TIER_TWO", op "_GUARD_TOS_NOT_NULL"]
    statement := "For every object model, stated of the body itself and not through dispatch: with a tagged index FOR_ITER_VIRTUAL does not exit; when _tp_iteritem(iter, i) (read afresh) gives an item and the next index it pushes the item with that index tagged, when it gives none it jumps by oparg + 1 with both slots kept, and either way it gives what FOR_ITER gives; with NULL in the slot it exits with the state unchanged (_GUARD_TOS_NOT_NULL passes on a tagged index and exits on NULL) and dispatch runs FOR_ITER; _FOR_ITER_VIRTUAL_TIER_TWO pushes the same item and index as FOR_ITER and at the end exits with the state unchanged to the instruction (its target, since it is not in is_for_iter_test), where FOR_ITER gives the same jump."
    source := "Python/bytecodes.c:3868-3870, :3872-3888, :3890-3893, :3895-3911; _PyForIter_VirtualIteratorNext, Python/ceval.c:3709-3739; Python/optimizer.c:494-514, :994-1022"
    status := .proven, prop := ``ForIterVirtualRules, thm := some ``forIterVirtualRules_proven
    notes := "SMOKE (python3 3.15.2 and main): a warm for over 'xé' is GET_ITER_VIRTUAL + FOR_ITER_VIRTUAL and stays FOR_ITER_VIRTUAL after iter([1, 2]) and a generator went through the exit; results 'abc', b'ab', [] and '' as expected. Wrong functions rejected: always exiting (ForIterVirtualBody is stated of the body, not through withDeopt; forIterVirtual_alwaysExit_rejected proves it fails), keeping the old index (fails the item clause, which pushes the index _tp_iteritem returns), jumping by oparg instead of oparg + 1 (fails the end clause), dropping _GUARD_TOS_NOT_NULL (the NULL clause: the body would fault instead of exiting). The tier-2 exit target is the instruction although the comment at :3906 says past END_FOR; rereading the exhausted slot gives the same jump. The negative index of _tp_iteritem (ERROR_NO_POP) is unicode_iteritem's MemoryError, not modelled. _GUARD_TOS_NOT_NULL is also credited by bytecode-null-guards." },
  { id := "bytecode-send-virtual", pyFile := "Python/bytecodes.c"
    pyFns := [op "SEND_VIRTUAL", op "_SEND_VIRTUAL", op "_SEND_VIRTUAL_TIER_TWO", op "_GUARD_TOS_IS_NONE"]
    statement := "For every object model, stated of the guard and body themselves and not through dispatch: _GUARD_TOS_IS_NONE passes unchanged on None and exits unchanged on anything else; sending None over a tagged index SEND_VIRTUAL does not exit: when _tp_iteritem(iter, i) gives an item and the next index the item replaces the None with that index tagged, when it gives none it jumps by oparg with the None left as the value, and over an exact list, tuple, str or bytes it gives what SEND gives; sending anything else, or with NULL in the slot, it exits with the state unchanged and dispatch runs SEND; _SEND_VIRTUAL_TIER_TWO pushes the same item and index as SEND and at the end exits to the SEND instruction with the state unchanged."
    source := "Python/bytecodes.c:1747-1749, :1753-1755, :1757-1775, :1777-1793, :1795-1799; _SEND, Python/bytecodes.c:1676-1720; Python/optimizer.c:494-505"
    status := .proven, prop := ``SendVirtualRules, thm := some ``sendVirtualRules_proven
    notes := "SMOKE (python3 3.15.2 and main): a warm r = yield from s site is SEND_VIRTUAL; yield from 'xy', b'z', [1, 2] end with r None; x.send(5) into a str gives AttributeError \"'str' object has no attribute 'send'\" through the exit, and the site stays SEND_VIRTUAL. Wrong functions rejected: a body that always exits and a _GUARD_TOS_IS_NONE that always exits (SendVirtualBody is stated of them, not through withDeopt; sendVirtual_alwaysExit_rejected and guardTosIsNone_alwaysExit_rejected prove both fail), a guard that never exits (ignores a non-None value, would yield the next item instead of the AttributeError; also proven to fail), pushing the item without the None popped (fails the item clause), jumping by oparg + 1 (skips END_SEND; fails the end clause)." },
  { id := "bytecode-not-exhausted", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_NOT_EXHAUSTED_LIST", op "_GUARD_NOT_EXHAUSTED_TUPLE", op "_GUARD_NOT_EXHAUSTED_RANGE", op "_ITER_NEXT_LIST_TIER_TWO"]
    statement := "With the exit target the translator gives them (past END_FOR), _GUARD_NOT_EXHAUSTED_LIST, _TUPLE and _RANGE equal the _ITER_JUMP_LIST, _TUPLE and _RANGE they replace on every state (pass unchanged inside the sequence, resume past END_FOR at the end with both slots kept); _ITER_NEXT_LIST_TIER_TWO on a list with a tagged index inside it pushes the item and tags the next index; and the trace's guard + next is FOR_ITER_LIST's jump + next on every state."
    source := "Python/bytecodes.c:3956-3962, :3988-4004, :4032-4036, :4076-4080; Python/optimizer.c:494-514, :994-1022"
    status := .proven, prop := ``NotExhaustedRules, thm := some ``notExhaustedRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: exiting to the instruction (next_instr differs), testing index > size (would read past the end at index = size), a range guard on len < 0 (would yield at len = 0). Tier 1 also writes TagInt(-1) into the slot before jumping; POP_ITER discards it unread." },
  { id := "bytecode-for-iter-gen-recursion", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER_GEN", op "_FOR_ITER_GEN_FRAME"]
    statement := "FOR_ITER_GEN steps as the generic FOR_ITER wherever the generic path's tp_iternext on a generator enforces the recursion limit (gen_iternext enters the frame through start_frame's _Py_EnterRecursivePy). It does not: _FOR_ITER_GEN_FRAME pushes None onto the generator's frame and marks it executing, and _PUSH_FRAME enters it with no _CHECK_RECURSION_REMAINING, so a resume the generic form stops with RecursionError proceeds."
    source := "invariant: specialized opcode refines its generic form; Python/bytecodes.c:4103-4123, :4628-4642, :6579-6583"
    status := .refuted, prop := ``ForIterGenAgrees, thm := some ``forIterGenAgrees_refuted
    bug := some "bytecode-push-frame-gen-recursion"
    notes := "The reproducer's FOR_ITER half (a chain of for-loop generators deeper than the limit: generic RecursionError, specialized 1) runs these two rows on python3 3.15.2 and main." },
  -- Tier-2 guard and stack uops (SpecTraceUops.lean).
  { id := "bytecode-tier2-branch-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_IS_TRUE_POP", op "_GUARD_IS_FALSE_POP", op "_GUARD_IS_NONE_POP", op "_GUARD_IS_NOT_NONE_POP"]
    statement := "For each of POP_JUMP_IF_FALSE, _TRUE, _NONE, _NOT_NONE and each recorded outcome, the guard BRANCH_TO_GUARD[op][outcome] with the other successor as exit target, on a bool (the TRUE/FALSE forms) or any value (the None forms): when tier 1 goes the recorded way it pops the value and the trace goes on; otherwise it pops the value and exits, and tier 1 resumes at exactly the state POP_JUMP_IF_* leaves (value popped, next_instr at the jump target or past the NOT_TAKEN)."
    source := "Python/bytecodes.c:6074-6084, :6108-6121, :3621-3654; Python/optimizer.c:516-526, :912-932; AT_END_EXIT_IF, Tools/cases_generator/tier2_generator.py:168-190"
    status := .proven, prop := ``BranchGuardRules, thm := some ``branchGuardRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: exiting before the pop (EXIT_IF: the flag would stay on the stack), the inverted test, swapping the table's columns (a guard that exits on the recorded outcome), exit target without the NOT_TAKEN skip (computed_next_instr_without_modifiers)." },
  { id := "bytecode-tier2-bit-guards", pyFile := "Python/bytecodes.c"
    pyFns := [op "_GUARD_BIT_IS_SET_POP", op "_GUARD_BIT_IS_UNSET_POP"]
    statement := "For every word layout of the build and every bit b in 4..7 in which the stack references of True and False differ, the guard the optimizer chooses (_SET_ when the bit is set in True, for _GUARD_IS_TRUE_POP; the other for _GUARD_IS_FALSE_POP) behaves as the guard it replaces on every bool flag, with the same exit target."
    source := "Python/bytecodes.c:6086-6106; Python/optimizer_bytecodes.c:1961-1999; get_test_bit_for_bools, test_bit_set_in_true, Python/optimizer_analysis.c:515-541"
    status := .proven, prop := ``BitGuardRules, thm := some ``bitGuardRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: testing bits & oparg instead of bits & (1 << oparg), the SET/UNSET choice swapped, not popping the flag. Scope: only bool flags (POP_JUMP_IF_TRUE/FALSE assert PyStackRef_BoolCheck); the bits of another object are a fact of the allocator." },
  { id := "bytecode-swap-fast", pyFile := "Python/bytecodes.c"
    pyFns := [op "_SWAP_FAST"]
    statement := "On a frame whose localsplus has slot oparg, _SWAP_FAST stores the top into the local and leaves the local's old value (NULL when unbound) in its place; STORE_FAST is _SWAP_FAST + POP_TOP on every such stack."
    source := "Python/bytecodes.c:323-330"
    status := .proven, prop := ``SwapFastRules, thm := some ``swapFastRules_proven
    notes := "Tier 1 through STORE_FAST, which the difftest runs everywhere. Wrong functions rejected: pushing the new value instead of the old one, not storing, reading the local after the store (would give the new value)." },
  { id := "bytecode-rrot-3", pyFile := "Python/bytecodes.c"
    pyFns := [op "_RROT_3"]
    statement := "_RROT_3 moves the top of three values to the bottom and the other two up one, changing nothing else; three rotations are the identity."
    source := "Python/bytecodes.c:6196-6201"
    status := .proven, prop := ``Rrot3Rules, thm := some ``rrot3Rules_proven
    notes := "Tier 2 only, and no optimizer pass of 3.15.2 emits it. Wrong functions rejected: the left rotation (top = bottom), swapping only top and bottom (fails the exact result), the identity (fails the exact result)." },
  { id := "bytecode-set-ip", pyFile := "Python/bytecodes.c"
    pyFns := [op "_SET_IP"]
    statement := "_SET_IP sets frame->instr_ptr and changes nothing else; with the instruction's own address, which the translator gives it, it leaves instr_ptr where tier-1 dispatch puts it before the body (for every opcode but END_FOR, which does not save its position)."
    source := "Python/bytecodes.c:6127-6129; Python/optimizer.c:907-909"
    status := .proven, prop := ``SetIpRules, thm := some ``setIpRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: setting instr_ptr to the next instruction (this + 1 + caches), leaving it unchanged, also moving next_instr." },
  { id := "bytecode-check-stack-space-operand", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_STACK_SPACE_OPERAND"]
    statement := "_CHECK_STACK_SPACE_OPERAND never raises; it passes changing nothing when the data stack has room for the callee's frame and exits with the state unchanged otherwise; it is _CHECK_STACK_SPACE, which the optimizer replaces by it, on every state."
    source := "Python/bytecodes.c:6131-6134, :4604-4609; Python/optimizer_bytecodes.c:1537-1544"
    status := .proven, prop := ``CheckStackSpaceOperandRules, thm := some ``checkStackSpaceOperandRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: raising RecursionError or MemoryError when there is no room, the inverted test, passing always. Whether the chunk has room is the stackSpace oracle, as for _CHECK_STACK_SPACE." },
  { id := "bytecode-check-validity", pyFile := "Python/bytecodes.c"
    pyFns := [op "_CHECK_VALIDITY"]
    statement := "_CHECK_VALIDITY passes changing nothing while the executor is valid; when it is not it exits with the state unchanged to the instruction, so dispatch runs the instruction in tier 1 and the rest of the trace never runs."
    source := "Python/bytecodes.c:6184-6186; Python/optimizer.c:905"
    status := .proven, prop := ``CheckValidityRules, thm := some ``checkValidityRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: running the rest of an invalid trace, the inverted test, raising instead of exiting." },
  { id := "bytecode-tier2-resume-check", pyFile := "Python/bytecodes.c"
    pyFns := [op "_TIER2_RESUME_CHECK", op "_HANDLE_PENDING_AND_DEOPT"]
    statement := "_TIER2_RESUME_CHECK is _CHECK_PERIODIC on every state (nothing pending: pass unchanged; a pending handler that raises: its exception with the event consumed and the stack unchanged) and _CHECK_PERIODIC_AT_END wherever the instruction before is not LOAD_SPECIAL (where the translator emits _NOP instead); _HANDLE_PENDING_AND_DEOPT raises what the handler raises and with nothing to raise exits to the instruction with the state unchanged."
    source := "Python/bytecodes.c:6233-6238, :6253-6261, :158-166; check_periodics, check_periodics_at_end, Python/ceval_macros.h:540-564; Python/optimizer.c:942-948, :994-1006"
    status := .proven, prop := ``Tier2ResumeCheckRules, thm := some ``tier2ResumeCheckRules_proven
    notes := "Tier 2 only: the pod's python3 3.15.2 is built without --enable-experimental-jit, so no trace is built and this uop cannot run there; the theorem ties it to the tier-1 behaviour the trace stands for, which the difftest covers. Wrong functions rejected: passing with a pending exception (swallows a KeyboardInterrupt), exiting without running the handler when it raises (the model's error clause), checking after LOAD_SPECIAL (the hypothesis excludes it as the translator does)." },
  { id := "bytecode-jump-backward-no-jit", pyFile := "Python/bytecodes.c"
    pyFns := [op "JUMP_BACKWARD_NO_JIT"]
    statement := "JUMP_BACKWARD_NO_JIT (_CHECK_PERIODIC + JUMP_BACKWARD_NO_INTERRUPT) gives what JUMP_BACKWARD gives on every state and oparg: the pending-event check first, raising with the stack unchanged and without jumping, then the jump back by oparg."
    source := "Python/bytecodes.c:3544-3553, :158-161, :3656-3664"
    status := .proven, prop := ``JumpBackwardNoJit, thm := some ``jumpBackwardNoJit_proven
    notes := "SMOKE (python3 3.15.2 and main): a warm while loop is JUMP_BACKWARD_NO_JIT (the interpreter's JIT is off); a SIGUSR1 handler that raises, signalled inside a warm while True loop, raises at the backward jump instead of the loop running on. Wrong functions rejected: no periodic check (the loop would return 'no check'), jumping by oparg + 1, checking after the jump." },
  { id := "bytecode-seqiter-new-any", pyFile := "Objects/iterobject.c"
    pyFns := ["PySeqIter_New"]
    statement := "PySeqIter_New(seq), for every object and state: PySequence_Check false gives the SystemError of PyErr_BadInternalCall; otherwise a new iterator that holds exactly seq at index 0, or the MemoryError of the allocation. No Python code runs and nothing else changes."
    source := "PySeqIter_New, Objects/iterobject.c:17-33"
    status := .proven, prop := ``IterObj.Any.SeqNewAny, thm := some ``IterObj.Any.seqNewAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. seqNew_unique: the statement fixes the function. Wrong functions refuted in IterObjAnyWrong.lean: taking any object, another first index, an exhausted iterator. The MemoryError branch is not reached by the difftest." },
  { id := "bytecode-seqiter-next-any", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_iternext"]
    statement := "next(iter(seq)), for every sequence, iterator state and exception, and whatever __getitem__ does to the iterator that calls it: an exhausted iterator ends with nothing called; at PY_SSIZE_T_MAX it is OverflowError('iter index too large') with nothing called; otherwise PySequence_GetItem is called once with the sequence and the index, its object is the result and one is added (wrapping) to the index as that call left it; IndexError or StopIteration (subclasses too) is cleared and exhausts the iterator; any other exception passes with the iterator as the call left it. Exhaustion is for good, whatever happens to the rest of the state between later calls."
    source := "iter_iternext, Objects/iterobject.c:52-83"
    status := .proven, prop := ``IterObj.Any.SeqNextAny, thm := some ``IterObj.Any.seqNextAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. seqNext_unique: the statement fixes the function. Wrong functions refuted: the index or the liveness of before the call written back, index + 1 read, every exception ending the iterator, only IndexError ending it, not exhausting at the end, no check of the maximum. Limit: reference counts are not modelled. :80 releases it_seq, which the called code may have released already by exhausting the iterator; the difftest does not run a __getitem__ that exhausts its iterator and then raises IndexError or StopIteration." },
  { id := "bytecode-calliter-new-any", pyFile := "Objects/iterobject.c"
    pyFns := ["PyCallIter_New"]
    statement := "PyCallIter_New(callable, sentinel), for every two objects: a new live iterator that holds exactly these, or the MemoryError of the allocation. Neither is called, compared or checked."
    source := "PyCallIter_New, Objects/iterobject.c:192-203"
    status := .proven, prop := ``IterObj.Any.CallNewAny, thm := some ``IterObj.Any.callNewAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. callNew_unique: the statement fixes the function. Wrong functions refuted: the two swapped, an exhausted iterator, calling the callable at once. The MemoryError branch is not reached by the difftest." },
  { id := "bytecode-calliter-next-any", pyFile := "Objects/iterobject.c"
    pyFns := ["calliter_iternext"]
    statement := "next(iter(callable, sentinel)), for every callable, sentinel, exception and iterator state, and whatever the callable and __eq__ do to the iterator that calls them: an exhausted iterator ends with nothing called; the callable is called once; StopIteration from it (a subclass too) is cleared and exhausts the iterator, any other exception passes with the iterator as the call left it; if the call exhausted the iterator the result is dropped; otherwise the sentinel, read after the call, is compared with the result in this order: unequal gives the result itself, equal exhausts the iterator, and an exception of the comparison passes, StopIteration too, with nothing exhausted. Exhaustion is for good when the iterator has both objects or neither."
    source := "calliter_iternext, Objects/iterobject.c:223-254"
    status := .proven, prop := ``IterObj.Any.CallNextAny, thm := some ``IterObj.Any.callNextAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. callNext_unique: the statement fixes the function. The both-or-neither hypothesis of the last sentence is an invariant of the type: PyCallIter_New sets both fields and :243-244, :249-250 clear both. Wrong functions refuted: returning the sentinel, result == sentinel, a swallowed __eq__ exception, always ending, the sentinel read before the call, StopIteration passed on. Limit: reference counts are not modelled; :237 hands on it_sentinel without holding it, and the difftest keeps the sentinel alive." },
  { id := "bytecode-calliter-reduce-any", pyFile := "Objects/iterobject.c"
    pyFns := ["calliter_reduce"]
    statement := "iter(callable, sentinel).__reduce__(), for every builtins mapping and iterator: the lookup of iter in the builtins of the frame comes first, its exception passes and a missing one is AttributeError('iter'); then the iterator as the lookup left it (gh-101765) gives (iter, (callable, sentinel)) when it is live and (iter, ((),)) when it is not."
    source := "calliter_reduce, Objects/iterobject.c:256-270; _PyEval_GetBuiltin, Python/ceval.c:2650-2658"
    status := .proven, prop := ``IterObj.Any.CallReduceAny, thm := some ``IterObj.Any.callReduceAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. callReduce_unique: the statement fixes the function. Wrong functions refuted: the iterator read before the lookup, always the exhausted form, the pair swapped." },
  { id := "bytecode-anext-new-any", pyFile := "Objects/iterobject.c"
    pyFns := ["PyAnextAwaitable_New"]
    statement := "PyAnextAwaitable_New(awaitable, default), for every two objects: a new object that holds exactly these, or the MemoryError of the allocation. __await__ is not called and nothing is checked."
    source := "PyAnextAwaitable_New, Objects/iterobject.c:530-542"
    status := .proven, prop := ``IterObj.Any.AnextNewAny, thm := some ``IterObj.Any.anextNewAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. anextNew_unique: the statement fixes the function. Wrong functions refuted: the two swapped, __await__ called at once, the awaitable as its own default. The MemoryError branch is not reached by the difftest." },
  { id := "bytecode-anext-getiter-any", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_getiter"]
    statement := "The iterator that anext(aiter, default) steps, for every awaitable and state: the exception of _PyCoro_GetAwaitableIter passes; an object with tp_iternext is returned as it is; else its am_await is called, its exception passes, an iterator is returned and anything else is TypeError('anext_awaitable.__await__() must return an iterable, not T'). With _PyCoro_GetAwaitableIter its own body: a coroutine gives its coroutine_wrapper, a types.coroutine generator itself, any other object what its __await__ returns if that is an iterator and no coroutine, and the three TypeErrors of Objects/genobject.c otherwise."
    source := "anextawaitable_getiter, Objects/iterobject.c:339-368; _PyCoro_GetAwaitableIter, Objects/genobject.c:1245-1284"
    status := .proven, prop := ``IterObj.Any.GetiterAny, thm := some ``IterObj.Any.getiterAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. getiter_unique: the first part fixes the function. CoroSlots.Lawful holds the type invariants of the second: PyIter_Check asks for tp_iternext, a generator has it, a coroutine has not, and coro_await returns an iterator. Wrong functions refuted: the awaitable itself, no am_await on a coroutine, no check of its result. The TypeError of :358-365 needs an object with am_await that _PyCoro_GetAwaitableIter returned without tp_iternext and that is no coroutine, so Python code does not reach it and the difftest does not either." },
  { id := "bytecode-anext-next-any", pyFile := "Objects/iterobject.c"
    pyFns := ["anextawaitable_iternext"]
    statement := "One step of await anext(aiter, default), for every awaitable, default, exception and state: the iterator is fetched afresh and an exception of that, StopAsyncIteration too, passes untranslated; then it takes one step: a yielded object is the result, an end without an exception stays one, StopAsyncIteration (a subclass too) becomes StopIteration(default) with the default whole, a tuple too, and any other exception passes."
    source := "anextawaitable_iternext, Objects/iterobject.c:370-408"
    status := .proven, prop := ``IterObj.Any.AnextNextAny, thm := some ``IterObj.Any.anextNextAny_proven
    notes := "Difftest: bytecode_iterany_diff.py. anextNext_unique: the statement fixes the function. Wrong functions refuted: StopAsyncIteration from __await__ translated too, StopAsyncIteration passed on, every exception giving the default, the default yielded." },
  { id := "bytecode-seqiter-index-in-range", pyFile := "Objects/iterobject.c"
    pyFns := ["iter_iternext"]
    statement := "The index of iter(seq) never becomes negative, for every __getitem__ that leaves it in the range iter_setstate keeps it in. It does: a __getitem__ that calls it.__setstate__(sys.maxsize) and returns an object gets past the check, which reads the index before the call, and it_index++ wraps to -2**63."
    source := "invariant: the check at Objects/iterobject.c:64-68 and the clamp in iter_setstate, :135-136"
    status := .refuted, prop := ``IterObj.Any.SeqIndexInRange, thm := some ``IterObj.Any.seqIndexInRange_refuted
    bug := some "bytecode-seqiter-index-wraps" },
  { id := "bytecode-enum-new-any", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_new_impl"]
    statement := "enum_new_impl(type, iterable, start), for every two objects and state: the object is allocated; start is converted by PyNumber_Index (an int as it is, else __index__ called once, with the TypeErrors for an object without one and for a result that is no int, the DeprecationWarning for an instance of a subclass, and every exception of the call); only then iter(iterable) is taken (__iter__ called once, with the TypeErrors for no iterable and for a result that is no iterator); and the new object has the type it was asked for, that iterator, a pair (None, None) of its own, and start as its counter, in en_index when it fits a Py_ssize_t and else in en_longindex with en_index at PY_SSIZE_T_MAX. A start left out is 0. The first step that raises ends it."
    source := "enum_new_impl, Objects/enumobject.c:48-88; PyNumber_Index, Objects/abstract.c:1409-1463; PyObject_GetIter, :2812-2834"
    status := .proven, prop := ``IterObj.EnumAny.EnumNewAny, thm := some ``IterObj.EnumAny.enumNewAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. enumNew_unique: the statement fixes the function. Wrong functions refuted in EnumObjWrong.lean: iter(iterable) before start, start ignored, a big start clipped, iterable kept without iter(). Allocations can fail in the model, and the difftest does not reach that. The half-made object is taken to be out of reach of __index__ and __iter__, which only gc.get_objects() contradicts." },
  { id := "bytecode-enum-check-keyword-any", pyFile := "Objects/enumobject.c"
    pyFns := ["check_keyword"]
    statement := "check_keyword(kwnames, index, name): nothing happens when the keyword is name; any other is TypeError(\"'kw' is an invalid keyword argument for enumerate()\") with str(kw) in it, which calls the __str__ of an instance of a subclass of str, whose exception replaces the TypeError."
    source := "check_keyword, Objects/enumobject.c:90-100"
    status := .proven, prop := ``IterObj.EnumAny.CheckKeywordAny, thm := some ``IterObj.EnumAny.checkKeywordAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. checkKeyword_unique: the statement fixes the function. Wrong functions refuted: every keyword passes, str() not called, the expected name in the text. Limit: a keyword is a Lean String, so one with a lone surrogate is outside." },
  { id := "bytecode-enum-vectorcall-any", pyFile := "Objects/enumobject.c"
    pyFns := ["enumerate_vectorcall", "check_keyword"]
    statement := "enumerate(*pos, **kw), for every list of positional arguments and of keywords in every order: with one or two arguments in all, the iterable and the start are the ones in that place or of that name (start before iterable too) and enum_new_impl gets them, and the first keyword that is not the name that may stand there is the TypeError of check_keyword; with no argument, or three and more that are all keywords, it is TypeError(\"enumerate() missing required argument 'iterable'\"); every other call is TypeError('enumerate() takes at most 2 arguments (N given)') with N the number of all arguments, whatever the keywords are."
    source := "enumerate_vectorcall, Objects/enumobject.c:104-153"
    status := .proven, prop := ``IterObj.EnumAny.VectorcallAny, thm := some ``IterObj.EnumAny.vectorcallAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. vectorcall_unique: the statement fixes the function; enum_new_impl is bytecode-enum-new-any. Wrong functions refuted: arguments by position whatever the keywords, the two swapped, start ignored, too many arguments said of three keywords. The difftest runs 0 to 5 arguments, with instances of subclasses of str as keywords." },
  { id := "bytecode-enum-incr-any", pyFile := "Objects/enumobject.c"
    pyFns := ["increment_longindex_lock_held"]
    statement := "increment_longindex_lock_held(en), with NULL for en_longindex standing for PY_SSIZE_T_MAX: the value it had is returned and that value plus one is stored. When the int for PY_SSIZE_T_MAX cannot be made nothing changes; when the sum cannot be made en_longindex keeps the value it had (PY_SSIZE_T_MAX for NULL); in both cases the exception is the outcome."
    source := "increment_longindex_lock_held, Objects/enumobject.c:179-197"
    status := .proven, prop := ``IterObj.EnumAny.IncrAny, thm := some ``IterObj.EnumAny.incrAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. incr_unique: the statement fixes the function. Wrong functions refuted: the new value returned, nothing stored, the counter moved on a failure. Allocations can fail in the model, and the difftest does not reach that. The critical section of the free-threaded build is not modelled." },
  { id := "bytecode-enum-next-long-any", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_next_long"]
    statement := "enum_next_long(en, item): the result is the pair of the index that increment_longindex_lock_held gives and the item, in this order: the tuple of the enumerate with these two in it when nobody else holds a reference to that tuple, and else a new tuple, with no other pair changed. When the increment or the new tuple fails, its exception is the outcome and the item is dropped; in the second case the counter has moved."
    source := "enum_next_long, Objects/enumobject.c:200-230"
    status := .proven, prop := ``IterObj.EnumAny.NextLongAny, thm := some ``IterObj.EnumAny.nextLongAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. nextLong_unique: the statement fixes the function. Wrong functions refuted: a held tuple written, the index stuck at PY_SSIZE_T_MAX, a failure read as the end. Allocations can fail in the model, and the difftest does not reach that. A finalizer of the item that a reused pair drops (:226) is not modelled (finalization scope)." },
  { id := "bytecode-enum-next-any", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_next"]
    statement := "next(en), for every wrapped iterator, exception and state, and whatever the iterator does with the enumerate that calls it: the iterator is stepped once, first; its end and its exception are the outcome, and the counter has not moved. After an item the counter is read as that call left it: below PY_SSIZE_T_MAX the result is the pair (counter, item) and the counter goes up by one, at PY_SSIZE_T_MAX it is enum_next_long(en, item). The pair is the tuple of the enumerate when nobody else holds it, and else a new one."
    source := "enum_next, Objects/enumobject.c:233-272"
    status := .proven, prop := ``IterObj.EnumAny.NextAny, thm := some ``IterObj.EnumAny.nextAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. next_unique: the statement fixes the function. Wrong functions refuted: the counter read before the call, a number taken by an exception, a held tuple written, an exception read as the end, no switch at PY_SSIZE_T_MAX. Allocations can fail in the model, and the difftest does not reach that. A finalizer of the item that a reused pair drops (:267) is not modelled (finalization scope)." },
  { id := "bytecode-enum-kept-pairs", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_next", "enum_next_long"]
    statement := "A pair that somebody holds never changes: for every wrapped iterator and state, next(en) leaves every tuple that is held after the step of the iterator as it was then, and never returns such a tuple."
    source := "invariant: tuples are immutable; Objects/enumobject.c:216-229, :258-271"
    status := .proven, prop := ``IterObj.EnumAny.KeptPairs, thm := some ``IterObj.EnumAny.keptPairs_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. Held means a reference of somebody besides the enumerate." },
  { id := "bytecode-enum-numbers", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_new_impl", "enum_next", "enum_next_long", "increment_longindex_lock_held", "enum_reduce"]
    statement := "enumerate(it, start) is it with its items numbered start, start + 1, ..., for every int start, past PY_SSIZE_T_MAX too, and every sequence of items, ends and exceptions of it: the pairs are exactly (number, item), an end or an exception comes through in its place and takes no number, and the next item after one has the number that was due. After any number of steps __reduce__() is (type, (it, start + the number of items so far)), so enumerate(it, that) goes on with the numbers."
    source := "enumerate docstring, Objects/enumobject.c:38-44; Doc/library/functions.rst, enumerate"
    status := .proven, prop := ``IterObj.EnumAny.Numbers, thm := some ``IterObj.EnumAny.numbers_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. For an iterator that does not itself use this enumerate and with memory enough: bytecode-enum-next-any has the other cases. Other code may do anything to the rest of the state between the steps, keeping or dropping pairs included." },
  { id := "bytecode-enum-reduce-any", pyFile := "Objects/enumobject.c"
    pyFns := ["enum_reduce"]
    statement := "enumerate.__reduce__() is (type(en), (the wrapped iterator, index)), where the index is en_longindex when there is one and else en_index, or the exception of a failed allocation; nothing changes."
    source := "enum_reduce, Objects/enumobject.c:275-289"
    status := .proven, prop := ``IterObj.EnumAny.ReduceAny, thm := some ``IterObj.EnumAny.reduceAny_proven
    notes := "EnumObj.lean. Difftest: bytecode_enumany_diff.py. reduce_unique: the statement fixes the function. Wrong functions refuted: en_index only, the index of the last pair, always 0. Allocations can fail in the model, and the difftest does not reach that. " },
  { id := "bytecode-send-gen", pyFile := "Python/bytecodes.c"
    pyFns := [op "SEND_GEN", op "_SEND_GEN_FRAME"]
    statement := "For every state and object model, on (receiver, null, v): _SEND_GEN_FRAME exits with nothing changed unless the receiver is exactly a generator or a coroutine whose gi_frame_state is below FRAME_EXECUTING (so not running and not finished); else v is taken off the stack and put on the generator's own, the generator is marked FRAME_EXECUTING, its gi_exc_state goes on top of tstate->exc_info, return_offset becomes INSTRUCTION_SIZE + oparg, and its frame comes back. SEND_GEN then makes that frame current: the caller is saved with receiver and null on its stack, py_recursion_remaining is one less, the next instruction is the generator's own. With the exits going to SEND, and while py_recursion_remaining is above 0, the state left is the one that the generic SEND leaves, for every live receiver and every v. INSTRUCTION_SIZE + oparg is at most 65535, which SEND_GEN asserts."
    source := "Python/bytecodes.c:1724-1745, SEND at :1676-1722, _PUSH_FRAME at :4628-4642; specialized opcode refines its generic form"
    status := .proven, prop := ``SendGenSpec, thm := some ``sendGenSpec_proven
    notes := "Without recursion budget SEND raises RecursionError and SEND_GEN goes on: bytecode-send-gen-recursion. Refuted in Lean: None sent for v, return_offset 0, no exc_info link, v left on the caller's stack, an instruction that does nothing, one that always exits, one with a recursion check. " ++ framePushNote },
  { id := "bytecode-for-iter-gen", pyFile := "Python/bytecodes.c"
    pyFns := [op "FOR_ITER_GEN", op "_FOR_ITER_GEN_FRAME"]
    statement := "For every state and object model, on (iter, null): _FOR_ITER_GEN_FRAME exits with nothing changed unless iter is exactly a generator (a coroutine exits) whose gi_frame_state is below FRAME_EXECUTING; else None goes on the generator's stack, the generator is marked FRAME_EXECUTING, its gi_exc_state goes on top of tstate->exc_info, return_offset becomes INSTRUCTION_SIZE + oparg, and iter and null stay. FOR_ITER_GEN then makes the frame current as SEND_GEN does. While py_recursion_remaining is above 0 this is the state in which the generic SEND of None to that generator, on (iter, null, None), leaves the machine. INSTRUCTION_SIZE + oparg is at most 65535: the specializer asks oparg <= SHRT_MAX (Python/specialize.c:2733)."
    source := "Python/bytecodes.c:4103-4123, SEND at :1676-1722, _PUSH_FRAME at :4628-4642"
    status := .proven, prop := ``ForIterGenSpec, thm := some ``forIterGenSpec_proven
    notes := "The generic FOR_ITER runs the generator inside tp_iternext (gen_iternext, a call that returns after the yield), which the object model leaves open, so the comparison is with the generic SEND, which enters the frame in the same way; FOR_ITER itself is compared by the difftest only. Without recursion budget: bytecode-for-iter-gen-recursion. Refuted in Lean: accepting a coroutine, no None on the generator's stack, return_offset without the instruction's size, an instruction that does nothing, one that pops the iterator, one that does not count the frame. " ++ framePushNote },
  { id := "bytecode-load-attr-property", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_PROPERTY", op "_LOAD_ATTR_PROPERTY_FRAME"]
    statement := "For every state and object model, on (owner), with the cached getter a function whose code is in the program: LOAD_ATTR_PROPERTY exits with nothing changed when the tp_version_tag of the owner's type is not the cached one, then when the getter's func_version is not the cached one, then when the data stack has no room; else the owner is taken off the stack and the getter's frame is entered with the owner in its first local, all other locals NULL, f_locals NULL, the function's globals and builtins, return_offset the size of the instruction, and one frame counted. When the getter is a simple function of one parameter, as the specializer demands, that frame is the one _PyEvalFramePushAndInit builds for the call fget(owner)."
    source := "Python/bytecodes.c:3056-3077, _GUARD_TYPE_VERSION at :2862-2866, _PUSH_FRAME at :4628-4642; the specializer's demand, Python/specialize.c:834, :1484-1506"
    status := .proven, prop := ``LoadAttrPropertySpec, thm := some ``loadAttrPropertySpec_proven
    notes := "The generic LOAD_ATTR calls the getter inside property.__get__, which the object model leaves open: the statement compares the frame with the one of the generic call, and the difftest compares the values. Without recursion budget: bytecode-property-frame-recursion. Refuted in Lean: no owner in the frame, the owner left on the stack, no look at the function's version, an instruction that does nothing, no return offset, no guard of the type. " ++ framePushNote },
  { id := "bytecode-load-attr-getattribute", pyFile := "Python/bytecodes.c"
    pyFns := [op "LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN", op "_LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN_FRAME"]
    statement := "For every state, object model and name, on (owner), with the cached __getattribute__ a function whose code is in the program and co_names[oparg >> 1] the name: LOAD_ATTR_GETATTRIBUTE_OVERRIDDEN exits with nothing changed when the tp_version_tag of the owner's type is not the cached one, then when the function's func_version is not the cached one, then when the data stack has no room; else the owner is taken off the stack and the function's frame is entered with the owner in the first local and the name in the second, all others NULL, return_offset the size of the instruction, and one frame counted. When it is a simple function of two parameters that frame is the one _PyEvalFramePushAndInit builds for the call __getattribute__(owner, name)."
    source := "Python/bytecodes.c:3079-3105, _GUARD_TYPE_VERSION at :2862-2866, _PUSH_FRAME at :4628-4642"
    status := .proven, prop := ``LoadAttrGetattributeSpec, thm := some ``loadAttrGetattributeSpec_proven
    notes := "The generic LOAD_ATTR calls it inside slot_tp_getattr_hook, which the object model leaves open: as for bytecode-load-attr-property. The specializer installs the instruction only for a function of two parameters (Python/specialize.c:914). Without recursion budget: bytecode-getattribute-frame-recursion. Refuted in Lean: name and owner exchanged, no name, no look at the function's version, an instruction that does nothing, no return offset, no guard of the type. " ++ framePushNote },
  { id := "bytecode-call-alloc-init", pyFile := "Python/bytecodes.c"
    pyFns := [op "CALL_ALLOC_AND_ENTER_INIT", op "_CHECK_OBJECT", op "_ALLOCATE_OBJECT", op "_CREATE_INIT_FRAME"]
    statement := "For every state and object model, on (callable, self_or_null, args[oparg]): _CHECK_OBJECT exits, with nothing changed, exactly when self_or_null is not NULL, the callable is no class, or its tp_version_tag is not the cached one. _ALLOCATE_OBJECT exits with nothing changed when the data stack has no room; else it puts the class's cached __init__ in the callable's place and a new instance of the class, its slots NULL and its inline values valid and empty, in the place of NULL, the arguments staying. CALL_ALLOC_AND_ENTER_INIT takes these exits in the order class, recursion budget (py_recursion_remaining <= 1), stack space, always before anything is allocated; else _PyEvalFramePushAndInit binds (self, *args) to __init__: its exception goes out with the operands consumed and no frame left, and otherwise __init__'s frame is current, below it the frame of _Py_InitCleanup with the new object on its stack, below that the caller without the operands and with return_offset 4, and two frames are counted. For a simple __init__ of oparg + 1 parameters the frame has self and the arguments in its first locals. The class's shared keys lose one usable entry with each instance made."
    source := "Python/bytecodes.c:4758-4823, _CHECK_RECURSION_REMAINING at :4611-4613, _PUSH_FRAME at :4628-4642"
    status := .proven, prop := ``AllocInitSpec, thm := some ``allocInitSpec_proven
    notes := "The generic CALL makes the instance inside type_call, which the object model leaves open; the difftest compares the results. A class with abstract methods is instantiated here and not by CALL: bytecode-call-alloc-abstract. Not modelled: a failed allocation (MemoryError, ERROR_NO_POP), as everywhere in this machine. _spec_cache.init is read as the __init__ that the type lookup finds under the same version. Refuted in Lean: a check that never exits, one that ignores the version, one that ignores self_or_null, one that always exits; an allocation that leaves the class on the stack, makes an instance of another class, or ignores the stack space; a call that does nothing, leaves out the cleanup frame, counts one frame, or allocates before the recursion check. " ++ framePushNote }
]

end PyLean.Bytecode
