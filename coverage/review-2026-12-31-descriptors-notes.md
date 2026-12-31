# Review of Objects/descrobject.c, 76 rows: 76 FAITHFUL, 0 HOLLOW

The Lean laws are `for all y, law y <-> the function gives y`, so each fixes result, state, order of steps and exceptions.
builtin_sorted (blt-sorted) still holds: the answer is the object of PySequence_List() itself, the sort's answer is dropped, and
SortedNew says it was not there before (hypothesis NewLists, named in its notes).

## To correct before the merge (no row turns HOLLOW, but registered text is false)
1. dsc-property, English of getter()/setter()/deleter(): "the doc of p" is false for a subclass with a doc of its own.
   `class P(property): pass; p = P(g, None, None, "given"); p.setter(g)` calls P(g, g, None, None): p.__doc__ is "given", that of the copy None (run on 3.15.2).
   C hands on the field prop_doc, NULL for a subclass. CopyAt says this correctly (N.fields p s).doc. Mend: "the doc in the field of p, so None for
   a subclass, whose own doc is lost"; the refuted entry typeobj-property-copy-doc (bugs/typeobj-property-subclass-doc-lost.yaml) says just this. If you count false English as HOLLOW: property_getter, property_setter, property_deleter.
2. dsc-property-twin (credits no row), TwinAt.getter/setter/deleter: false about CPython for subclasses. Property hands on self.__doc__, C the field prop_doc;
   the model puts both in `Fields.doc`. `class Q(Property): pass; Q(g, None, None, "given").setter(g).__doc__` is "given", with property as base None (run).
   Mend: hypothesis `N.exact p = true`, as `init` has, and name the difference in the English. The difftest runs Property itself only, no subclass.
3. Same entry, same three conjuncts: they exclude getterDoc = true, but the English says "the doc of p is not the one of its getter". After `p.__doc__ = "new"` the note
   stays set, so C drops "new" and takes the getter's doc (run); Property hands "new" on. Say "the note is not set".
4. dsc-property cites Doc/library/functions.rst, which does not exist in 3.15.2; it is Doc/builtins/functions.rst.

## Missing limits (sentences, not defects of a row)
- dsc-descr-access: "without an object" and "not given" mean NULL in the C slot. From Python `d.__get__(None, None)` is TypeError('__get__(None, None) is invalid') by
  wrap_descr_get() in typeobject.c, not the text "needs either an object or a type"; one None there is NULL.
- dsc-property-twin says "but for these differences", which are not all: Property has no __isabstractmethod__, no __name__ from the getter, no checks of __set_name__ of its own
  text, writable fget/fset/fdel, and getter(None) drops the getter where C keeps it (only implied).
- dsc-mappingproxy, `a | b`: the law is about the slot. A left side whose own `__or__` takes a proxy (ChainMap | proxy) answers first, and the slot never runs.
- METH_VARARGS|METH_KEYWORDS: the keyword dict is built before the recursion guard, in the model behind it. Visible only with a str subclass as keyword whose `__hash__` raises.
- pxGet_ has a mark "NOT REACHED" for no arguments; get0 shows it is unreachable, but the notes of the entry do not name it.
- The new descriptors and proxies are "new" by the meaning of the env fields newDescr/newWrapper/newProxy; there is no conjunct like SortedNew.

## CPython (main read today, nothing filed)
- Doc of a property subclass lost by a copy: property_copy() is the same on main. Already on record here (typeobj-property-subclass-doc-lost); related issues, both closed:
  gh-68954, gh-69943 (doc= of a subclass in __init__).
- descr_get_qualname() of 3.15.2: when a metaclass's `__qualname__` reads the same descriptor's `__qualname__` again, the value stored inside is overwritten without a
  release (a leak). Main now uses Py_XSETREF. On main, if the outer lookup then raises, the function seems to return the stored value with an exception set. From reading only.
- wrapperdescr_call, mappingproxy_new, property.__set_name__ have changed on main; the rows describe 3.15.2, as they should.

## Already modelled rows
descr_check, method_get, wrapperdescr_get, descr_reduce, wrapper_richcompare/hash/reduce, property_descr_get, property_copy: read as English against C only; nothing wrong found.

## Not checked
No Lean build, audit or difftest was run; the proofs were read, not compiled. The 100% figures are the entry's own. The outside steps (_PyObject_FunctionStr, PyMember_GetOne/SetOne,
PyCMethod_New, the two doc helpers of typeobject.c) were taken as steps. The Lean definitions behind the already modelled rows and corelibs_descr_shim.c were not read.
