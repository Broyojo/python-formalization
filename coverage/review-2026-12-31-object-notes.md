# Review of Osv and Oat (object.c, 54 rows), null_error, three rows of genericaliasobject.c: 52 FAITHFUL, 6 HOLLOW
In the five modelled HOLLOW rows the step law (Law) is right; an English sentence or a deep law is not.

## HOLLOW
1. _PyObject_GenericSetAttrWithDict, PyObject_GenericSetAttr (object-attr-generic). Input: `class C: pass; c = C(); del c.a`.
   Deep.kept has the hypothesis Plain; Plain.absent says that _PyObject_StoreInstanceAttribute() raises a KeyError. For an exact
   str with a place in the shared keys it raises the AttributeError itself (dictobject.c:7454-7459), with name and obj. KeyError
   comes only when the shared keys are full, for a str subclass, or for a dict of its own. So no ordinary object is Plain, and all
   of kept (storing too) says nothing about one. Real.lean has the KeyError as well, and the difftest cannot see it: same text.
   Mend: let absent be a KeyError, or an AttributeError with this text, name and obj; state the end of kept for both; make Real
   raise what C raises for inline values.
2. PyObject_Hash (object-hash-truth). Input: `class C: __hash__ = None`. Deep.unhashable (tp_hash NULL, class ready) says "as the
   documented `__hash__ = None` leaves it". Run: tp_hash is the address of PyObject_HashNotImplemented there, not NULL. The registry
   statement and notes say it rightly and so contradict it. Mend: hypothesis hashSlot = some (hashNot of x), or another sentence.
3. PyObject_Dump (object-text). Input: 5. "The six lines" are five: address, refcount, type, type name, repr. Mend: one word.
4. PyObject_Bytes (object-text). "(bytes(x) asks more, for a str and an int, before it comes here.)" bytes(x) never comes here
   (bytesobject.c:2907-2910 says why) and asks for `__bytes__` first: an int subclass with `__bytes__` gives the answer of this (run).
   Mend: "bytes(x) is another function, which asks for a str and an int behind `__bytes__`".
5. PyUnstable_SetImmortal, excluded as reference count bookkeeping. It answers 0 for a str or an object that is not uniquely
   referenced, else 1, and sys._is_immortal(x) is True behind it (run). PyUnstable_IsImmortal is a modelled row.
   Mend: a small entry: both refusals change nothing; else 1 and immortal.
_PyObject_VisitType: the exclusion is allowed (GC traversal).

## Limits of the author
- Classes that are not ready, no frame, no thread dict, signals, recursion limit, refcount 0: named, exotic, allowed; read by hand: right.
- Slots for C strings and classes without setters by ctypes: named; no Python class has them.
- "Each class of a program is known" to the collector: true, also with __slots__ = () over object, int, str, bytes, float (run).

## Notes only
- Guard (Osv/Deep) needs the list under 'Py_Repr' to be there already; the first repr() of a thread has the step law only.
- _PyObject_SetAttributeErrorContext: "neither name nor obj" means NULL; AttributeError('x', name=None) counts as having one (read only).
- PyObject_GET_WEAKREFS_LISTPTR of an object without weak references (offset 0) is v itself; the statement does not say so.
- Oat/Model cites pycore_object.h for _PyObject_VAR_SIZE(); it is in Include/cpython/objimpl.h:23.
- _PyUnicode_InternMortal() is an outside step; "the name is interned" is not checked for a str subclass.
- null_error: the callers are right: with NULL they take an exception that is set or not, without NULL none is set, and the frame says so.
- Main differs: PyObject_CallFinalizer() marks before the call; PyObject_Repr/_Str/_Bytes copy an instance of a subclass to an exact
  str or bytes; Py_GetConstant() knows many more ids. These are no defects of the model of 3.15.2.
- No counted row was found wrong. No new CPython bug was found.

## Not checked
lake, lean, Audit, difftests; proofs were only skimmed; Wrong.lean of Osv in part, that of Oat not at all; Gal/RealDeep.lean not read
in full, only the statements of Gal/Deep.lean; free-threaded build; MemoryError; the diff to main for genericaliasobject.c.
