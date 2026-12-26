import PyLean.Registry
import PyLean.TypeObj.FuncObj

/-! Registry entries of `MethObj.lean` and `FuncObj.lean` (`Objects/funcobject.c`): built-in methods (`Objects/methodobject.c`) and bound methods (`Objects/classobject.c`)
over arbitrary objects, compared by identity, whose callbacks may change the state or raise. -/

namespace PyLean.TypeObj

open PyLean.Registry

private def m (file id : String) (fns : List String) (statement source : String) (prop thm : Lean.Name) (notes : String) : Entry :=
  { id := id, pyFile := file, pyFns := fns, statement := statement, source := source, status := .proven, prop := prop,
    thm := some thm, notes := notes ++ " Difftest typeobj_meth_diff.py." }

private abbrev cf := m "Objects/methodobject.c"
private abbrev bm := m "Objects/classobject.c"

private def fu (id fn statement source : String) (prop thm : Lean.Name) (notes : String) : Entry :=
  { id := id, pyFile := "Objects/funcobject.c", pyFns := [fn], statement := statement, source := source, status := .proven, prop := prop,
    thm := some thm, notes := notes ++ " Difftest typeobj_func_diff.py." }

def methObjEntries : List Entry := [
  cf "typeobj-cfunction-richcompare-any" ["meth_richcompare"]
    "For every two objects and every operator: an ordering, or a side that is not a builtin_function_or_method (or of its subtype builtin_method), gives NotImplemented. Otherwise == is True exactly when both have the same __self__, by identity (or both have none), and the same C function, whatever their names; != is the opposite. No Python code runs."
    "docs: Built-in functions and methods (reference/datamodel); methodobject.c:317-340"
    ``MethObj.MethCompareAny ``MethObj.methCompareAny_proven
    "MethObj.methCompare_unique: only this function satisfies the statement. Refuted in MethObjWrong.lean: __self__ compared by value, the names compared, False for NotImplemented, builtin_method refused, != like ==. The difftest calls the slot on methods made with PyCMethod_New, a NULL m_self included.",
  cf "typeobj-cfunction-hash-any" ["meth_hash", "meth_richcompare"]
    "hash(m) of a built-in method is the xor of Py_HashPointer of __self__ (0 when there is none) and of the address of the C function (each the 64-bit address rotated right by 4, with -1 turned into -2), and -1 turned into -2 again. __hash__ of __self__ is never called, nothing is raised, and equal built-in methods hash equal."
    "docs: object.__hash__; methodobject.c:342-353, pyhash.c:132-146"
    ``MethObj.MethHashAny ``MethObj.methHashAny_proven
    "MethObj.methHash_unique. Refuted: a constant, __self__ left out, the C function left out, -1 returned as it is. The difftest runs the slot on a method made in a buffer with any two addresses, xor -1 included.",
  cf "typeobj-cfunction-reduce-any" ["meth_reduce"]
    "m.__reduce__() of a built-in method without __self__, or whose __self__ is a module (len), is its bare name, with nothing looked up. Otherwise getattr is looked up once in the builtins of the frame, which may run code: an exception of the lookup is passed on, a missing one is AttributeError('getattr'), and otherwise the result is (f, (__self__, name)) with f whatever is bound there."
    "docs: object.__reduce__; methodobject.c:191-200, _PyEval_GetBuiltin ceval.c:2650-2658"
    ``MethObj.MethReduceAny ``MethObj.methReduceAny_proven
    "MethObj.methReduce_unique. Refuted: (getattr, (module, name)) for a function of a module, the name always, a lookup error turned into AttributeError, getattr looked up for a function of a module too.",
  cf "typeobj-cfunction-enter-call" ["cfunction_enter_call"]
    "Before a built-in function runs: with room on the C stack the result is its C function, ml_meth, for the caller to run, and nothing changes. Otherwise there is no function to run and the exception is RecursionError('Stack overflow (used N kB) while calling a Python object')."
    "docs: RecursionError; methodobject.c:425-432, pycore_ceval.h:211-236, ceval.c:329-332"
    ``MethObj.EnterCallAny ``MethObj.enterCallAny_proven
    "MethObj.enterCall_unique. Refuted: the stack not looked at, the text without its ending, every call refused. Whether there is room, and N, are a parameter (World.stack). The difftest calls four C functions, and recurses through min() until the call of min is refused.",
  cf "typeobj-cfunction-dealloc" ["meth_dealloc"]
    "When a built-in method dies, the callbacks of all its weak references run first, the newest first, each once and with the reference already dead; an exception of one goes to sys.unraisablehook and stops nothing. Only then are the defining class (for a METH_METHOD function), __self__ and __module__ released, in this order, each if there is one, which may run finalizers."
    "docs: weakref.ref; methodobject.c:166-189, PyCFunction_GET_CLASS cpython/methodobject.h:59-65, PyObject_ClearWeakRefs weakrefobject.c:1035-1117"
    ``MethObj.MethDeallocAny ``MethObj.methDeallocAny_proven
    "The statement gives the result for every input. Refuted: the releases before the callbacks, the callbacks stopping at the first exception, the callbacks seeing the object, no callback at all, the class released whatever the flags say. Callbacks and releases are arbitrary functions of the state. Not modelled: a weak reference that is itself dying (:1091) and MemoryError (:1076). The difftest logs callbacks, finalizers and unraisable exceptions.",
  bm "typeobj-method-richcompare-any" ["method_richcompare"]
    "For every two objects and every operator: an ordering, or a side whose type is not method, gives NotImplemented. Otherwise __func__ == __func__ is asked once (the same function is equal without a call of __eq__): its exception is passed on by == and !=; if it is false the methods are unequal, and if it is true they are equal exactly when __self__ is the same object. != is the opposite of ==. Two methods of the same function and the same object are equal without any call."
    "docs: Instance methods (reference/datamodel); classobject.c:224-250"
    ``MethObj.MethodCompareAny ``MethObj.methodCompareAny_proven
    "MethObj.methodCompare_unique. Refuted: the functions compared by identity, only __self__ compared, only the functions compared, an exception read as False, False for NotImplemented. __eq__ and the truth value of its result are arbitrary and may raise (pyObjectRichCompareBool, ObjProto.lean).",
  bm "typeobj-method-hash-any" ["method_hash", "method_richcompare"]
    "hash(m) of a bound method asks hash(__func__) once and passes its exception on; otherwise it is the xor of that value and Py_HashPointer of __self__ (the 64-bit address rotated right by 4, with -1 turned into -2), with -1 turned into -2 again. __hash__ of __self__ is never called. Two equal methods hash equal in every state in which their functions do."
    "docs: object.__hash__; classobject.c:280-295, pyhash.c:132-146"
    ``MethObj.MethodHashAny ``MethObj.methodHashAny_proven
    "MethObj.methodHash_unique. Refuted: a constant, __self__ left out, hash(__self__) called, an unhashable function hashed as 0, -1 returned as it is. The difftest runs the slot on a method made in a buffer with any address, xor -1 included.",
  bm "typeobj-method-dealloc" ["method_dealloc"]
    "When a bound method dies, the callbacks of all its weak references run first, the newest first, each once and with the reference already dead; an exception of one goes to sys.unraisablehook and stops nothing. Only then are __func__ and __self__ released, in this order, which may run finalizers."
    "docs: weakref.ref; classobject.c:212-222, PyObject_ClearWeakRefs weakrefobject.c:1035-1117"
    ``MethObj.MethodDeallocAny ``MethObj.methodDeallocAny_proven
    "The statement gives the result for every input. Refuted: the releases before the callbacks, the callbacks stopping at the first exception, no callback at all, __self__ released before __func__. Callbacks and releases are arbitrary functions of the state. Not modelled: a weak reference that is itself dying (:1091) and MemoryError (:1076).",
  fu "typeobj-func-dealloc" "func_dealloc"
    "When a function dies, the watchers of PyFunction_AddWatcher are told first (a watcher that raises an exception is out of scope); if one of them keeps the function, nothing else happens. Otherwise the callbacks of all its weak references run, the newest first, each once and with the reference already dead; an exception goes to sys.unraisablehook and stops nothing. Only then are its objects released, each if there is one, which may run finalizers: __globals__, __builtins__, __module__, __defaults__, __kwdefaults__, __doc__, __dict__, __closure__, the annotations, __annotate__, __type_params__, __name__, __qualname__, __code__, in this order."
    "docs: weakref.ref, PyFunction_AddWatcher; funcobject.c:1218-1234, func_clear :1184-1215, PyObject_ClearWeakRefs weakrefobject.c:1035-1117"
    ``FuncObj.FuncDeallocAny ``FuncObj.funcDeallocAny_proven
    "FuncObj.lean. funcDealloc_unique: only this function satisfies the statement. Refuted there: the objects released before the callbacks, no callback, a kept function taken apart, the callbacks still seeing the function, the watchers told last, the code released first. Watchers, callbacks and releases are arbitrary functions of the state. Not modelled: a weak reference that is itself dying (:1091) and MemoryError (:1076). The watchers of the difftest set __module__ or keep the function; one that raises is out of scope and not tested: the interpreter was seen to crash there.",
  fu "typeobj-classmethod-get" "cm_descr_get"
    "classmethod.__get__(obj, type) returns a new method whose __func__ is the callable that the classmethod holds now and whose __self__ is type, whatever obj is; without a type it is type(obj), the real one and not obj.__class__. No Python code runs; a MemoryError is passed on. __get__(None, None) never gets here: its wrapper raises TypeError (typeobject.c:10406-10410), and C code always gives an object or a type."
    "docs: Class Methods (descriptor howto), classmethod; funcobject.c:1535-1541, PyMethod_New classobject.c:65-84"
    ``FuncObj.CmGetAny ``FuncObj.cmGetAny_proven
    "FuncObj.lean. cmGet_unique: only this function satisfies the statement. Refuted there: type ignored, bound to the object, bound to obj.__class__, the classmethod itself as __func__. The difftest calls the slot by address, with NULL for either argument, on a classmethod that __init__ has changed too." ]

end PyLean.TypeObj
