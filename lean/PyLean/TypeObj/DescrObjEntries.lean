import PyLean.Registry
import PyLean.TypeObj.DescrObjWrong

/-! Registry entries of `DescrObj.lean`: descriptors, method-wrappers and properties of
`Objects/descrobject.c` over arbitrary objects, whose callbacks may change the state or raise. -/

namespace PyLean.TypeObj

open PyLean.Registry

private def d (id : String) (fns : List String) (statement source : String)
    (prop thm : Lean.Name) (notes : String) : Entry :=
  { id := id, pyFile := "Objects/descrobject.c", pyFns := fns, statement := statement,
    source := source, status := .proven, prop := prop, thm := some thm,
    notes := notes ++ " Difftest typeobj_descr_diff.py calls the slot through ctypes." }

def descrObjEntries : List Entry := [
  d "typeobj-descr-check-any" ["descr_check"]
    "For every descriptor and object: an object whose real type (not __class__) is d_type or a subtype is accepted with nothing changed, and any other is the TypeError \"descriptor '%V' for '%.100s' objects doesn't apply to a '%.100s' object\", the name being '?' when d_name is NULL or not a str."
    "docs: Descriptor HowTo; descrobject.c:79-92, descr_name :33-39"
    ``DescrObj.DescrCheckAny ``DescrObj.descrCheckAny_proven
    "DescrObj.descrCheck_unique: only this function satisfies the statement. Refuted in DescrObjWrong.lean: every object refused, every object accepted, subtypes refused, __class__ asked, a name that is not a str shown.",
  d "typeobj-method-get-any" ["method_get"]
    "For every method descriptor, obj and type, either of which may be NULL: no obj gives the descriptor itself; an obj descr_check refuses gives its error; else the result is a new builtin method of this C function on this obj, with no module and, for a METH_METHOD function, holding d_type (not type). For a METH_METHOD function a type that is given and is not a type is the TypeError \"descriptor '%V' needs a type, not '%s', as arg 2\"; other functions ignore type. A calling convention PyCMethod_New does not know is SystemError '%s() method: bad call flags', and no memory is MemoryError."
    "docs: Descriptor HowTo; descrobject.c:137-160, PyCMethod_New methodobject.c:46-122"
    ``DescrObj.MethodGetAny ``DescrObj.methodGetAny_proven
    "DescrObj.methodGet_unique. Refuted: every object refused, always the descriptor, the object not checked, type not checked, type required, type held instead of d_type, no class held. PyDescr_NewMethod (:927-970) refuses unknown calling conventions, so the SystemError needs ml_flags changed afterwards (the difftest does that). The MemoryError is not in the difftest.",
  d "typeobj-wrapperdescr-get-any" ["wrapperdescr_get"]
    "For every slot wrapper, obj and type: no obj gives the descriptor itself; an obj descr_check refuses gives its error; else the result is a new method-wrapper of this descriptor and this obj (or MemoryError). type is never looked at."
    "docs: Descriptor HowTo; descrobject.c:203-214, PyWrapper_New :1511-1529"
    ``DescrObj.WrapperdescrGetAny ``DescrObj.wrapperdescrGetAny_proven
    "DescrObj.wrapperdescrGet_unique. Refuted: every object refused, always the descriptor, the object not checked, the wrapper bound to type. The MemoryError is not in the difftest.",
  d "typeobj-descr-reduce-any" ["descr_reduce"]
    "descr.__reduce__() looks getattr up once in the builtins of the frame, which may run code: an exception of the lookup is passed on, a missing one is AttributeError('getattr'), and otherwise the result is (f, (d_type, d_name)) with f whatever is bound there."
    "docs: object.__reduce__; descrobject.c:629-635, _PyEval_GetBuiltin ceval.c:2650-2658"
    ``DescrObj.DescrReduceAny ``DescrObj.descrReduceAny_proven
    "DescrObj.descrReduce_unique. Refuted: the real getattr always, a lookup error turned into AttributeError, KeyError for a missing one, the descriptor in the place of d_type. A NULL d_name, which descr_new never leaves, is a SystemError.",
  d "typeobj-wrapper-reduce-any" ["wrapper_reduce"]
    "wrapper.__reduce__() looks getattr up once in the builtins of the frame: an exception of the lookup is passed on, a missing one is AttributeError('getattr'), and otherwise the result is (f, (self, name)) with f whatever is bound there, the wrapped object and the name of the wrapped descriptor."
    "docs: object.__reduce__; descrobject.c:1392-1398, _PyEval_GetBuiltin ceval.c:2650-2658"
    ``DescrObj.WrapperReduceAny ``DescrObj.wrapperReduceAny_proven
    "DescrObj.wrapperReduce_unique. Refuted: a lookup error turned into AttributeError, KeyError for a missing one, (d_type, d_name) of the descriptor.",
  d "typeobj-wrapper-richcompare-any" ["wrapper_richcompare"]
    "For every pair of objects and operator: an ordering, or a side whose type is not exactly method-wrapper, gives NotImplemented; else == is True exactly when both wrap the same descriptor and the same object, by identity, and != is the opposite. No __eq__ of the wrapped objects is called."
    "docs: object.__eq__; descrobject.c:1343-1367"
    ``DescrObj.WrapperCompareAny ``DescrObj.wrapperCompareAny_proven
    "DescrObj.wrapperCompare_unique. Refuted: False for an ordering, the right side not checked, the object alone compared, the descriptor alone compared, != like ==.",
  d "typeobj-wrapper-hash-any" ["wrapper_hash"]
    "hash(wrapper) is the xor of Py_HashPointer of the wrapped object and of the descriptor (the 64-bit address rotated right by 4, with -1 turned into -2), and -1 turned into -2 again. The wrapped object's own __hash__ is never called, nothing is raised, and equal wrappers hash equal."
    "docs: object.__hash__; descrobject.c:1369-1380, pyhash.c:132-146, pycore_pyhash.h:9-21"
    ``DescrObj.WrapperHashAny ``DescrObj.wrapperHashAny_proven
    "DescrObj.wrapperHash_unique. Refuted: a constant, the hash of the object alone, a call of its __hash__, -1 returned as it is. The difftest runs the slot on a wrapper made in a buffer with any two addresses, xor -1 included.",
  d "typeobj-property-get-any" ["property_descr_get"]
    "For every property, obj and type: no obj, or None, gives the property itself; with a getter the result is that of the getter called once with obj, its exception passed on; without one it is AttributeError 'property %R of %R object has no getter' (prop_name, then the qualified name of the type of obj), or 'property of %R object has no getter' when prop_name is not set. An exception of either repr is raised instead, the one of the name first. type is never looked at."
    "docs: property; descrobject.c:1684-1718, property_name :1670-1682, _PyErr_FormatV errors.c:1219-1234"
    ``DescrObj.PropertyGetAny ``DescrObj.propertyGetAny_proven
    "DescrObj.propertyGet_unique. Refuted: None passed to the getter, the property itself with no getter, the name never shown, a repr error swallowed, a getter error translated. property_name looks __name__ up on the getter only when there is one, so with no getter its error branch (:1694-1696) cannot be taken. 'property has no getter' needs the type's name to fail for lack of memory; it is modelled and not in the difftest.",
  d "typeobj-property-copy-any" ["property_copy"]
    "property_copy(old, get, set, del), behind getter, setter and deleter: each accessor that is NULL or None is taken from old (None if it has none); doc is None when old took its docstring from its getter and the chosen getter is not None, else the prop_doc of old, or None; the class of old, a subclass too, is called once with (get, set, del, doc) and its exception passed on; the result is returned whatever it is, and when it is a property (or an instance of a subclass) it first gets the prop_name that old has after the call."
    "docs: property.getter, setter, deleter; descrobject.c:1785-1821"
    ``DescrObj.PropertyCopyAny ``DescrObj.propertyCopyAny_proven
    "DescrObj.propertyCopy_unique. Refuted: old returned, None clears the getter, an exact property always, the old docstring always, the name read before the call, the name not copied, the name stored on any result. An explicit docstring of a subclass is lost this way: typeobj-property-copy-doc."
]

end PyLean.TypeObj
