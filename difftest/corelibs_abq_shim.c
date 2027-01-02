/* The C side of difftest/corelibs_abq.py. Modules/_abc.c of CPython 3.15.2 is compiled as a whole, as it is. The functions that it calls are stand-ins: each tells the test its name and its arguments, and the test says what it answers, which exception is set after it, and what the counter and the fields of each _abc_data are then. Sizes, items, types and flags are asked too, but they change nothing. The type checks PyType_Check(), PyTuple_Check(), PyList_Check() and PyLong_CheckExact() are the real ones. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_moduleobject.h"
#include "pycore_object.h"
#include "pycore_runtime.h"
#include "pycore_setobject.h"
#include "pycore_weakref.h"
#include "pycore_typeobject.h"
#include <setjmp.h>

static PyObject *nul, *told, *tell, *the_exc, *pool[3], *the_module;
static long long number;
static void *module_state;
static int has_state;
static jmp_buf out_of_it;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static PyObject *fields(void);
static int set_fields(PyObject *);
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *o, *e, *f, *t = args ? PyObject_CallFunction(told, "sNON", name, args, OBJ(the_exc), fields()) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OLOO", &o, &number, &e, &f) || !set_fields(f)) { PyErr_Print(); Py_FatalError("told"); }
    o = PTR(o); Py_XINCREF(o); Py_INCREF(e);
    the_exc = PTR(e);
    Py_DECREF(t);
    return o;
}
/* what the world is now, without a change; the object is borrowed */
static PyObject *know(const char *name, PyObject *args)
{
    PyObject *o, *t = args ? PyObject_CallFunction(tell, "sN", name, args) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OL", &o, &number)) { PyErr_Print(); Py_FatalError("tell"); }
    o = PTR(o); Py_XINCREF(o); Py_DECREF(t);
    return o;
}
static long long num(PyObject *o) { Py_XDECREF(o); return number; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) ((int)num(ASK(__VA_ARGS__)))
#define KNOW(name, ...) know(name, Py_BuildValue(__VA_ARGS__))
static int is(PyObject *k, const char *t) { return PyUnicode_Check(k) && !PyUnicode_CompareWithASCIIString(k, t); }

static PyObject *here_getattr(PyObject *o, PyObject *k) { return ASK("getattr", "(OO)", o, k); }
static PyObject *here_items(PyObject *o) { return ASK("items", "(O)", o); }
static PyObject *here_fast(PyObject *o, const char *t) { return ASK("fast", "(Os)", o, t); }
static PyObject *here_newset(PyObject *o) { return ASK("newset", "(O)", OBJ(o)); }
static PyObject *here_newfrozen(PyObject *o) { return ASK("newfrozen", "(O)", OBJ(o)); }
static PyObject *here_ref(PyObject *o, PyObject *cb) { return ASK("ref", "(OO)", o, OBJ(cb)); }
static PyObject *here_callback(PyMethodDef *d, PyObject *wr, PyObject *m) { if (strcmp(d->ml_name, "_destroy") || d->ml_flags != METH_O || m) abort(); return ASK("callback", "(O)", wr); }
static PyObject *here_iter(PyObject *o) { return ASK("iter", "(O)", o); }
static PyObject *here_next(PyObject *o) { return ASK("next", "(O)", o); }
static PyObject *here_call(PyObject *o, PyObject *n, PyObject *a) { return ASK("call", "(OOO)", o, n, a); }
static PyObject *here_subclasses(PyObject *o, const char *n, const char *f) { if (strcmp(n, "__subclasses__") || f) abort(); return ASK("subclasses", "(O)", o); }
static PyObject *here_item(PyObject *l, Py_ssize_t i) { return ASK("item", "(On)", l, i); }
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n) { if (n) abort(); return ASK("alloc", "(O)", (PyObject *)t); }
static PyObject *here_pack(const char *f, PyObject *a, PyObject *b, PyObject *c, unsigned long long n) { if (strcmp(f, "NNNK")) abort(); return ASK("pack", "(OOOK)", OBJ(a), OBJ(b), OBJ(c), n); }
static PyObject *here_typespec(PyObject *m, PyType_Spec *s, PyObject *b);
static PyObject *here_int(unsigned long long n) { return ASK("int", "(K)", n); }
static int here_contains(PyObject *s, PyObject *x) { return NUM("contains", "(OO)", s, x); }
static int here_add(PyObject *s, PyObject *x) { return NUM("add", "(OO)", s, x); }
static int here_discard(PyObject *s, PyObject *x) { return NUM("discard", "(OO)", s, x); }
static int here_clear(PyObject *s) { return NUM("clear", "(O)", s); }
static int here_isabstract(PyObject *o) { return NUM("isabstract", "(O)", o); }
static int here_issubclass(PyObject *a, PyObject *b) { return NUM("issubclass", "(OO)", a, b); }
static int here_istrue(PyObject *o) { return NUM("istrue", "(O)", o); }
static int here_setattr(PyObject *o, PyObject *k, PyObject *v) { return NUM("setattr", "(OOO)", o, k, v); }
static long here_aslong(PyObject *o) { return (long)num(ASK("aslong", "(O)", o)); }
static int got(PyObject *o, PyObject **p) { *p = o; return (int)number; }
static int here_attr(PyObject *o, PyObject *k, PyObject **p) { return got(ASK("attr", "(OO)", o, k), p); }
static int here_pop(PyObject *d, PyObject *k, PyObject **p) { if (!is(k, "__abc_tpflags__")) abort(); return got(ASK("pop", "(O)", d), p); }
static int here_deref(PyObject *w, PyObject **p) { return got(ASK("deref", "(O)", w), p); }
static PyTypeObject *here_typeof(PyObject *o) { PyObject *t = KNOW("typeof", "(O)", o); Py_DECREF(t); return (PyTypeObject *)t; }
static Py_ssize_t here_size(PyObject *o) { return num(KNOW("size", "(O)", o)); }
static PyObject *here_at(PyObject *o, Py_ssize_t i) { PyObject *r = KNOW("at", "(On)", o, i); Py_DECREF(r); return r; }
static int here_entry(PyObject *s, Py_ssize_t *i, PyObject **k, Py_hash_t *h) { PyObject *r = KNOW("entry", "(On)", s, *i); if (!r) return 0; Py_DECREF(r); ++*i; *k = r; *h = 0; return 1; }
static PyObject *here_alive(PyObject *w) { return KNOW("alive", "(O)", w); }
static int here_issubtype(PyObject *a, PyObject *b) { return (int)num(KNOW("issubtype", "(OO)", a, b)); }
static unsigned long here_getflags(PyObject *o) { return (unsigned long)num(KNOW("collection", "(O)", o)); }
static void here_setflags(PyObject *o, unsigned long mask, unsigned long on) { if (mask) abort(); num(KNOW("flags", "(Ok)", o, on)); }
static void here_setflagsrec(PyObject *o, unsigned long mask, unsigned long on) { if (mask != (Py_TPFLAGS_SEQUENCE | Py_TPFLAGS_MAPPING)) abort(); num(KNOW("flagsbelow", "(Ok)", o, on)); }
static void *here_modulestate(PyObject *m) { if (m != the_module) abort(); return module_state; }
static void *here_typestate(PyTypeObject *t) { return has_state ? module_state : NULL; }
/* the real checks, which have to read the real type */
#define CHECK(f) static int here_##f(PyObject *o) { return f(o); }
CHECK(PyType_Check) CHECK(PyTuple_Check) CHECK(PyList_Check) CHECK(PyLong_CheckExact)
static void here_seterror(PyObject *c, const char *t) { the_exc = PyObject_CallFunction(c, "s", t); }
static int here_matches(PyObject *c) { return the_exc && PyErr_GivenExceptionMatches(the_exc, c); }

#undef PyType_Check
#undef PyTuple_Check
#undef PyList_Check
#undef PyLong_CheckExact
#define PyType_Check(o) here_PyType_Check((PyObject *)(o))
#define PyTuple_Check(o) here_PyTuple_Check((PyObject *)(o))
#define PyList_Check(o) here_PyList_Check((PyObject *)(o))
#define PyLong_CheckExact(o) here_PyLong_CheckExact((PyObject *)(o))
#undef PyErr_Occurred
#undef PyErr_Clear
#define PyErr_Occurred() the_exc
#define PyErr_Clear() (void)(the_exc = NULL)
#define PyErr_SetString here_seterror
#define PyErr_ExceptionMatches here_matches
#define PyObject_GetAttr here_getattr
#define PyMapping_Items here_items
#define PySequence_Fast here_fast
#define PySet_New here_newset
#define PyFrozenSet_New here_newfrozen
#define PyWeakref_NewRef here_ref
#undef PyCFunction_NewEx
#define PyCFunction_NewEx here_callback
#define PyObject_GetIter here_iter
#define PyIter_Next here_next
#define PyObject_CallMethodOneArg here_call
#define PyObject_CallMethod here_subclasses
#define PyList_GetItemRef here_item
#undef Py_BuildValue
#define Py_BuildValue here_pack
#define PyType_FromModuleAndSpec here_typespec
#define PyLong_FromUnsignedLongLong here_int
#define PySet_Contains here_contains
#define PySet_Add here_add
#define PySet_Discard here_discard
#define PySet_Clear here_clear
#define _PyObject_IsAbstract here_isabstract
#define PyObject_IsSubclass here_issubclass
#define PyObject_IsTrue here_istrue
#undef PyObject_SetAttr
#define PyObject_SetAttr here_setattr
#define PyLong_AsLong here_aslong
#define PyObject_GetOptionalAttr here_attr
#define PyDict_Pop here_pop
#define PyWeakref_GetRef here_deref
#undef Py_TYPE
#define Py_TYPE(o) here_typeof((PyObject *)(o))
#undef Py_IS_TYPE
#define Py_IS_TYPE(o, t) (here_typeof((PyObject *)(o)) == (t))
#undef PySet_GET_SIZE
#undef PyList_GET_SIZE
#undef PyTuple_GET_SIZE
#undef PySequence_Fast_GET_SIZE
#define PySet_GET_SIZE(o) here_size((PyObject *)(o))
#define PyList_GET_SIZE(o) here_size((PyObject *)(o))
#define PyTuple_GET_SIZE(o) here_size((PyObject *)(o))
#define PySequence_Fast_GET_SIZE(o) here_size((PyObject *)(o))
#undef PyList_GET_ITEM
#undef PyTuple_GET_ITEM
#undef PySequence_Fast_GET_ITEM
#define PyList_GET_ITEM(o, i) here_at((PyObject *)(o), i)
#define PyTuple_GET_ITEM(o, i) here_at((PyObject *)(o), i)
#define PySequence_Fast_GET_ITEM(o, i) here_at((PyObject *)(o), i)
#define _PySet_NextEntry here_entry
#define _PyWeakref_GET_REF here_alive
#define PyType_IsSubtype(a, b) here_issubtype((PyObject *)(a), (PyObject *)(b))
#define PyType_GetFlags(o) here_getflags((PyObject *)(o))
#define _PyType_SetFlags(o, m, f) here_setflags((PyObject *)(o), m, f)
#define _PyType_SetFlagsRecursive(o, m, f) here_setflagsrec((PyObject *)(o), m, f)
#define _PyType_GetDict(o) ((PyObject *)(o))
#define _PyModule_GetState here_modulestate
#define _PyType_GetModuleState here_typestate
#define PyInit__abc here_init
#define PyModuleDef_Init here_def
static PyObject *here_def(PyModuleDef *);
#include "Modules/_abc.c"
#undef Py_BuildValue
#undef PyErr_Clear
#undef PyErr_Occurred
#undef PyLong_FromUnsignedLongLong

#undef PyModuleDef_Init
static PyObject *here_def(PyModuleDef *d) { if (d != &_abcmodule) abort(); return ASK("moduledef", "()"); }
static _abcmodule_state st;
#define D(i) ((_abc_data *)pool[i])
static PyObject *here_typespec(PyObject *m, PyType_Spec *s, PyObject *b) { if (s != &_abc_data_type_spec || b) abort(); return ASK("typespec", "(O)", m); }
static PyObject *fields(void)
{
    PyObject *l = PyList_New(0);
    PyList_Append(l, PyLong_FromUnsignedLongLong(st.abc_invalidation_counter));
    PyList_Append(l, OBJ(st._abc_data_type));
    for (int i = 0; i < 3; i++) PyList_Append(l, Py_BuildValue("(OOOK)", OBJ(D(i)->_abc_registry), OBJ(D(i)->_abc_cache), OBJ(D(i)->_abc_negative_cache), (unsigned long long)D(i)->_abc_negative_cache_version));
    return l;
}
static int set_fields(PyObject *l)
{
    PyObject *t; unsigned long long n, v[3]; PyObject *a[3], *b[3], *c[3];
    if (!PyArg_ParseTuple(l, "KO(OOOK)(OOOK)(OOOK)", &n, &t, a, b, c, v, a + 1, b + 1, c + 1, v + 1, a + 2, b + 2, c + 2, v + 2)) return 0;
    st.abc_invalidation_counter = n; st._abc_data_type = (PyTypeObject *)PTR(t); Py_INCREF(t);
    for (int i = 0; i < 3; i++) {
        Py_INCREF(a[i]); Py_INCREF(b[i]); Py_INCREF(c[i]);
        D(i)->_abc_registry = PTR(a[i]); D(i)->_abc_cache = PTR(b[i]); D(i)->_abc_negative_cache = PTR(c[i]); D(i)->_abc_negative_cache_version = v[i];
    }
    return 1;
}

/* setup(NULL, module): makes the type and three _abc_data, whose tp_alloc() is a stand-in */
static PyObject *setup(PyObject *self, PyObject *args)
{
    if (!PyArg_ParseTuple(args, "OO", &nul, &the_module)) return NULL;
    Py_INCREF(nul); Py_INCREF(the_module);
    module_state = &st;
    PyTypeObject *t = (PyTypeObject *)PyType_FromSpec(&_abc_data_type_spec);
    if (!t) return NULL;
    /* not for the collector, which would call abc_data_traverse() of this file */
    for (int i = 0; i < 3; i++) { if (!(pool[i] = PyType_GenericAlloc(t, 0))) return NULL; PyObject_GC_UnTrack(pool[i]); }
    t->tp_alloc = here_alloc;
    return Py_BuildValue("(OOOO)", t, pool[0], pool[1], pool[2]);
}

/* run(function, a, b, impl, field, version, type has a state, exception, fields, told, tell) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, field; PyObject *a, *b, *impl, *e, *f; unsigned long long v;
    if (!PyArg_ParseTuple(args, "iOOOiKpOOOO", &which, &a, &b, &impl, &field, &v, &has_state, &e, &f, &told, &tell) || !set_fields(f)) return NULL;
    the_exc = PTR(e); Py_XINCREF(the_exc);
    Py_INCREF(a); Py_INCREF(b); Py_INCREF(impl);
    _abc_data *d = (_abc_data *)impl;
    PyObject **p = field == 0 ? &d->_abc_registry : field == 1 ? &d->_abc_cache : &d->_abc_negative_cache, *r = NULL, *x = NULL;
    unsigned long long u = 0; long long i = 0; int kind = 0;
    switch (which) {
    case 0: kind = 1; i = get_abc_state(a) == module_state; break;
    case 1: kind = 2; u = get_invalidation_counter(&st); break;
    case 2: kind = 1; increment_invalidation_counter(&st); break;
    case 3: kind = 2; u = get_cache_version(d); break;
    case 4: kind = 1; set_cache_version(d, v); break;
    case 5: r = abc_data_new((PyTypeObject *)a, NULL, NULL); break;
    case 6: r = (PyObject *)_get_impl(the_module, a); break;
    case 7: kind = 1; i = _in_weak_set(d, p, a); break;
    case 8: r = _destroy(a, b); break;
    case 9: kind = 1; i = _add_to_weak_set(d, p, a); break;
    case 10: r = _abc__reset_registry(the_module, a); break;
    case 11: r = _abc__reset_caches(the_module, a); break;
    case 12: r = _abc__get_dump(the_module, a); break;
    case 13: kind = 1; i = compute_abstract_methods(a); break;
    case 14: r = _abc__abc_init(the_module, a); break;
    case 15: r = _abc__abc_register_impl(the_module, a, b); break;
    case 16: r = _abc__abc_instancecheck_impl(the_module, a, b); break;
    case 17: kind = 3; i = subclasscheck_check_registry(d, a, &x); break;
    case 18: r = _abc__abc_subclasscheck_impl(the_module, a, b); break;
    case 19: r = _abc_get_cache_token_impl(the_module); break;
    case 21: r = here_init(); break;
    case 20: kind = 1; i = _abcmodule_exec(the_module); break;
    }
    PyObject *out = kind == 0 ? Py_NewRef(OBJ(r)) : kind == 2 ? PyLong_FromUnsignedLongLong(u) : kind == 3 ? Py_BuildValue("(LO)", i, OBJ(x)) : PyLong_FromLongLong(i);
    return Py_BuildValue("(NON)", out, OBJ(the_exc), fields());
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"setup", setup, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_abq_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_abq_shim(void) { return PyModule_Create(&def); }
