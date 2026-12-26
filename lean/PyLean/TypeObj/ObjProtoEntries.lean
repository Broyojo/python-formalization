import PyLean.Registry
import PyLean.TypeObj.ObjProtoWrong
import PyLean.TypeObj.ObjAttrWrong
import PyLean.TypeObj.ObjMisc

/-! Registry entries of `ObjProto.lean`, `ObjAttr.lean` and `ObjMisc.lean`: the functions of
`Objects/object.c` over arbitrary objects, whose slots may be missing, return anything, change the
state (the operands' classes included) or raise. -/

namespace PyLean.TypeObj

open PyLean.Registry

private def o (id : String) (fns : List String) (statement source : String)
    (prop thm : Lean.Name) (notes : String) : Entry :=
  { id := id, pyFile := "Objects/object.c", pyFns := fns, statement := statement, source := source,
    status := .proven, prop := prop, thm := some thm, notes := notes }

private def lim := " Scope: pending signals and the C stack check are arbitrary functions of the state (the difftest leaves both idle; the texts of the stack errors were checked by deep nesting); an allocation of a new str does not fail. Difftest typeobj_obj_diff.py calls the C function through ctypes."

private def alim := " Scope: the dict is one abstract lookup that finds, misses or raises; the getattro of type and of module are single steps; PyType_Ready is an oracle; 64-bit build with the GIL. Difftest typeobj_obj_diff.py calls the C function through ctypes."

def objProtoEntries : List Entry := [
  o "typeobj-obj-repr-any" ["PyObject_Repr"]
    "For every object, state and tp_repr: an exception of a signal handler comes first; NULL gives '<NULL>'; a type without tp_repr gives '<%s object at %p>'; else the C stack is checked ('Stack overflow (used %d kB) while getting the repr of an object') and tp_repr called once: its exception is passed on, a str (or an instance of a subclass) is returned as that object, anything else is the TypeError '%T.__repr__() must return a str, not %T', with the types as they are after the call."
    "docs: object.__repr__ ('must be a str object'); object.c:760-798"
    ``ObjProto.ObjectReprAny ``ObjProto.objectReprAny_proven
    ("ObjProto.repr_unique: only this function satisfies the statement. Refuted in ObjProtoWrong.lean: no signal check, no stack check, an unchecked result, a refusal of every result, a swallowed exception." ++ lim),
  o "typeobj-obj-str-any" ["PyObject_Str"]
    "For every object, state and tp_str: an exception of a signal handler comes first; NULL gives '<NULL>'; an exact str is returned itself with no slot called; a type without tp_str gives PyObject_Repr(v); else the C stack is checked (' while getting the str of an object') and tp_str called once: its exception is passed on, a str or subclass instance is returned as that object, anything else is the TypeError '%T.__str__() must return a str, not %T'."
    "docs: object.__str__; object.c:801-841"
    ``ObjProto.ObjectStrAny ``ObjProto.objectStrAny_proven
    ("ObjProto.str_unique. Refuted: a str subclass returned itself, an unchecked result, tp_repr always, no fallback to tp_repr." ++ lim),
  o "typeobj-obj-do-richcompare-any" ["do_richcompare"]
    "For every pair of objects, operator and pair of tp_richcompare slots (missing, raising, NotImplemented, any value): the right operand is asked first, with the reflected operator, exactly when its type is a proper subtype of the left one's and has the slot; then the left; then the right, unless it was already asked. The first exception or answer other than NotImplemented is final and nothing later is called; each call runs in the state the one before left. If all decline, == and != answer by identity and an ordering is the TypeError \"'%s' not supported between instances of '%.100s' and '%.100s'\"."
    "docs: Basic customization, object.__lt__ ... ; object.c:1049-1094"
    ``ObjProto.DoRichcompareAny ``ObjProto.doRichcompareAny_proven
    ("ObjProto.doRichcompare_unique. Refuted: left always first, right always first, no reflected call, the subclass asked twice, a swallowed exception, == False for the same object." ++ lim),
  o "typeobj-obj-richcompare-any" ["PyObject_RichCompare"]
    "A NULL operand gives SystemError 'Objects/object.c:1107: bad argument to internal function', unless an exception is already set, which stays; else the C stack is checked (' in comparison') and the result, exception and state of do_richcompare are handed on."
    "Doc/c-api/object.rst PyObject_RichCompare; object.c:1100-1117"
    ``ObjProto.ObjectRichCompareAny ``ObjProto.objectRichCompareAny_proven
    ("ObjProto.richCompare_unique. Refuted: no stack check, a pending exception replaced, an identity shortcut." ++ lim),
  o "typeobj-obj-richcomparebool-any" ["PyObject_RichCompareBool"]
    "For the same object, == is 1 and != is 0 with nothing called; every other case, orderings of the same object included, is PyObject_RichCompare: its exception gives -1, an exact bool is read directly, and any other result goes through PyObject_IsTrue, whose exception is passed on."
    "Doc/c-api/object.rst PyObject_RichCompareBool; object.c:1122-1148"
    ``ObjProto.ObjectRichCompareBoolAny ``ObjProto.objectRichCompareBoolAny_proven
    ("ObjProto.richCompareBool_unique. Refuted: a constant by operator, no identity shortcut, a shortcut for <= too, a swallowed exception, any object true." ++ lim),
  o "typeobj-obj-istrue-any" ["PyObject_IsTrue"]
    "True is 1, False and None are 0. For any other object the first slot present of nb_bool, mp_length and sq_length is called once and no other: its exception is passed on, and the answer is whether its result is positive; with none of the three the object is true."
    "docs: Truth Value Testing; object.c:2139-2161"
    ``ObjProto.ObjectIsTrueAny ``ObjProto.objectIsTrueAny_proven
    ("ObjProto.isTrue_unique. Refuted: length first, no sq_length, a swallowed exception, None true, the next slot asked after a false one." ++ lim),
  o "typeobj-obj-generic-getattr-any" ["_PyObject_GenericGetAttrWithDict"]
    "For every object, name, dict passed or not, and suppress: a name that is not a str is a TypeError and a failing PyType_Ready is passed on; then a data descriptor of the type is called before any dict is read; then the dict (the one passed, the inline values, the managed or the computed one); then the __get__ of another descriptor; then the class attribute itself; else, with suppress = 0, AttributeError \"'%.100s' object has no attribute '%U'\" with name and obj set, and with suppress = 1 NULL and no exception. With suppress = 1 an AttributeError (subclasses included) of a descriptor is cleared and gives NULL, one of the dict lookup is cleared and the lookup goes on; every other exception is passed on."
    "docs: Descriptor HowTo, Invocation from an instance; object.c:1888-2008"
    ``ObjProto.ObjectGenericGetAttrAny ``ObjProto.objectGenericGetAttrAny_proven
    ("Uniqueness is proven in ObjAttrProps.lean. Refuted in ObjAttrWrong.lean: the dict first, every exception swallowed, suppress ignored, the passed dict ignored, any object as name." ++ alim),
  o "typeobj-obj-getattr-any" ["PyObject_GetAttr"]
    "A name that is not a str is TypeError \"attribute name must be string, not '%.200s'\" with no slot called; tp_getattro is called when there is one, else tp_getattr with the UTF-8 name (a name that has none is the UnicodeEncodeError, without the context step), else AttributeError \"'%.100s' object has no attribute '%U'\". A result is handed on; a failure is passed on after the context step, which sets name and obj on an AttributeError that has neither, and whose own failure replaces the exception."
    "docs: getattr; object.c:1283-1309, :1311-1342"
    ``ObjProto.ObjectGetAttrAny ``ObjProto.objectGetAttrAny_proven
    ("Uniqueness is proven in ObjAttrProps.lean. Refuted: None for a missing name, no context, the generic lookup always, no tp_getattr." ++ alim),
  o "typeobj-obj-optional-attr-any" ["PyObject_GetOptionalAttr"]
    "For every object and slot the result is one of three: 1 with the value; 0 with NULL and no exception, exactly when the attribute is missing, the lookup raised an AttributeError (subclasses included) or the type has neither slot; -1 with any other exception, the TypeError for a name that is not a str included. The generic, type and module getattro are asked with their exception suppressed, any other tp_getattro or tp_getattr is called and its AttributeError cleared."
    "Doc/c-api/object.rst PyObject_GetOptionalAttr; object.c:1393-1458"
    ``ObjProto.ObjectGetOptionalAttrAny ``ObjProto.objectGetOptionalAttrAny_proven
    ("Uniqueness is proven in ObjAttrProps.lean. Refuted: raising for a missing name, swallowing every exception, clearing only the exact AttributeError." ++ alim),
  o "typeobj-obj-dictptr-any" ["_PyObject_GetDictPtr"]
    "Without Py_TPFLAGS_MANAGED_DICT the result is the computed place: NULL for tp_dictoffset 0, the offset when positive, and the end of the variable-size object plus the offset, rounded up to a pointer, when negative. With the flag it is the managed slot; when that holds no dict and the type has inline values the dict is created first, and if that fails the exception is cleared and the result is NULL."
    "Doc/c-api/object.rst _PyObject_GetDictPtr; object.c:1574-1623"
    ``ObjProto.ObjectGetDictPtrAny ``ObjProto.objectGetDictPtrAny_proven
    ("Uniqueness is proven in ObjAttrProps.lean. Refuted: no dict created, the exception left set, the raw offset, a negative ob_size not made positive. The difftest compares the address with the object's, and does not make the creation of a dict fail." ++ alim),
  o "typeobj-obj-get-method-any" ["_PyObject_GetMethod"]
    "A type whose tp_getattro is not the generic one, or a name that is not an exact str, gives PyObject_GetAttr and 0. Else, in this order: a data descriptor (that is not flagged a method descriptor) is called, 0; an instance dict hit is returned, 0, and an exception of the lookup passed on; a method descriptor is returned unbound, 1; another descriptor is called, 0; a class attribute is returned, 0; else AttributeError \"'%.100s' object has no attribute '%U'\" with name and obj set. 1 is returned only for an unbound method; an error is 0 with *method NULL and the exception set."
    "object.c:1624-1746 (the comment above the function)"
    ``ObjProto.ObjectGetMethodAny ``ObjProto.objectGetMethodAny_proven
    ("Uniqueness is proven in ObjMethodProps.lean. Refuted in ObjAttrWrong.lean: a data descriptor left unbound, no shadowing by the dict, None for a missing name, 0 for an unbound method." ++ alim),
  o "typeobj-obj-get-method-stackref-any" ["_PyObject_GetMethodStackRef"]
    "The same lookup as _PyObject_GetMethod, with the outcome in the return code: -1 with the exception and *self cleared on every error; 1 with *self kept for a method descriptor; 1 with *self the type and *method the wrapped callable for an exact classmethod, and 0 with the wrapped callable for an exact staticmethod, without calling __get__; 0 with *self cleared in every other case. A subclass of classmethod or staticmethod goes through its __get__."
    "object.c:1748-1882"
    ``ObjProto.ObjectGetMethodStackRefAny ``ObjProto.objectGetMethodStackRefAny_proven
    ("Uniqueness is proven in ObjMethodProps.lean. Refuted: 0 on an error, *self kept with 0, no classmethod shortcut, *self the instance for a classmethod. The function is not exported: the difftest reaches it through PyObject_VectorcallMethod and compares the callable, its arguments and the exception." ++ alim),
  o "typeobj-obj-is-immortal" ["PyUnstable_IsImmortal"]
    "For every value of the word that holds the reference count, the answer is whether its low 32 bits are at least 2^31, whatever the bits above; an immortal object stays so under every sequence of Py_INCREF and Py_DECREF, and an object with count c < 2^31 becomes immortal after exactly 2^31 - c more references."
    "Doc/c-api/object.rst PyUnstable_IsImmortal, visible as sys._is_immortal; object.c:3489-3495; Include/refcount.h:126-136, :285-292, :414-427"
    ``ObjProto.IsImmortalAny ``ObjProto.isImmortalAny_proven
    "ObjProto.isImmortal_unique. Refuted in ObjMisc.lean: the whole word tested, the initial immortal count as bound, the flag bits tested. Scope: 64-bit build with the GIL. Difftest obj_immortal on a word in a ctypes buffer, with up to three Py_IncRef.",
  o "typeobj-obj-reftracer-pair" ["PyRefTracer_SetTracer", "PyRefTracer_GetTracer"]
    "PyRefTracer_GetTracer returns the installed function and stores its data, or nothing through a NULL pointer. PyRefTracer_SetTracer first calls the function installed before, if any, with NULL, PyRefTracer_TRACKER_REMOVED and its own data; when that leaves an exception it returns -1 and installs nothing; else it returns 0 and Get then gives the new function and data, whatever the old function did, NULL included."
    "Doc/c-api/profiling.rst PyRefTracer_SetTracer, PyRefTracer_GetTracer; object.c:3412-3435"
    ``ObjProto.TracerPair ``ObjProto.tracerPair_proven
    "Refuted in ObjMisc.lean: three wrong Get (data through NULL, data only when a tracer is set, always NULL) and three wrong Set (the old tracer not told, installed in spite of an exception, told with the new data). Scope: one thread (the C code stops the world around the store). Difftest obj_tracer uses C functions without effect as tracers, so the exception path is checked against the source only."
]

end PyLean.TypeObj
