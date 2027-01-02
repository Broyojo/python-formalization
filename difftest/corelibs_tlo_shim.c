/* The C side of difftest/corelibs_tlo.py: _thread._local of Modules/_threadmodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers and which field another piece of code has changed in the meantime. Objects are those of the test, but the local object is a struct of this file with a type of this file. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
#include "pycore_fileutils.h"
#include "pycore_interp.h"
#include "pycore_lock.h"
#include "pycore_modsupport.h"
#include "pycore_moduleobject.h"
#include "pycore_object_deferred.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_runtime_structs.h"
#include "pycore_time.h"
#include "pycore_weakref.h"
#include "pycore_pythread.h"
#include "pycore_structseq.h"
#include "pycore_gc.h"
#include "pycore_tuple.h"
#include "pycore_dict.h"
#include <stdarg.h>
#include <stddef.h>
#include <signal.h>


static PyObject *told, *self_, **field[6];
/* an argument: the name of the local object, None for NULL, or an object of the test */
static PyObject *nm(void *o) { return o == NULL ? Py_NewRef(Py_None) : o == (void *)self_ ? PyUnicode_FromString("self") : Py_NewRef((PyObject *)o); }
static long tell(PyObject *args, PyObject **got)
{
    PyObject *e = PyErr_GetRaisedException(), *o, *change, *v; long n; int i;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "lOO", &n, &o, &change)) { PyErr_Print(); Py_FatalError("told"); }
    if (change != Py_None) {
        if (!PyArg_ParseTuple(change, "iO", &i, &v)) Py_FatalError("change");
        if (field[i]) *field[i] = v == Py_None ? NULL : Py_NewRef(v);
    }
    if (got) *got = n < 0 ? NULL : Py_NewRef(o);
    PyErr_SetRaisedException(e);
    return n;
}
#define INT(...) ((int)tell(Py_BuildValue(__VA_ARGS__), NULL))
static PyObject *obj(PyObject *args) { PyObject *o; tell(args, &o); return o; }
#define OBJ(...) obj(Py_BuildValue(__VA_ARGS__))
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }

static PyTypeObject here_type, here_dummy;
static void *here_state[64];
static PyThreadState here_tstate;
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n)
{
    fatal(n != 0 || t != &here_type && t != &here_dummy);
    PyObject *o = OBJ("ss", "alloc", t == &here_type ? "t" : "_thread._localdummy");
    return o && t == &here_type ? self_ : o;
}
static int here_init(PyObject *s, PyObject *a, PyObject *k) { return INT("sNNN", "init", nm(s), nm(a), nm(k)); }
static void here_tpfree(void *o) { INT("sN", "free", nm(o)); }
static PyObject *here_cfunction(PyMethodDef *d, PyObject *s, PyCFunction f) { fatal(d->ml_meth != f || d->ml_flags != METH_O || strcmp(d->ml_name, "clear_locals")); return OBJ("sN", "clearlocals", nm(s)); }
static int here_find(PyObject *d, PyObject *k, PyObject **v)
{
    PyObject *o; int n = tell(Py_BuildValue("sNN", "find", nm(d), nm(k)), &o);
    *v = n > 0 ? o : NULL;
    return n < 0 ? -1 : n > 0;
}
static PyObject *here_getexc(void) { INT("(s)", "getexc"); return PyUnicode_FromString("exc"); }
static void here_setexc(PyObject *e) { INT("sO", "setexc", e); }
static void here_clear(const char *what, PyObject **o) { PyObject *x = *o; *o = NULL; if (x && strcmp(what, "tstate->threading_local_key")) INT("sN", "decref", nm(x)); }
static void here_decref(const char *what, void *o) { if (!strcmp(what, "self")) INT("sN", "decref", nm(o)); else if (!strcmp(what, "tp")) { fatal(o != &here_type); INT("ss", "decreftype", "self"); } }
static PyObject *here_format(PyObject *c, const char *f, ...)
{
    va_list v;
    va_start(v, f);
    fatal(va_arg(v, const char *) != here_type.tp_name);
    INT("sssN", "error", ((PyTypeObject *)c)->tp_name, f, nm(va_arg(v, PyObject *)));
    va_end(v);
    return NULL;
}
static int here_isdict(PyObject *a, PyObject *b, int op) { fatal(op != Py_EQ || PyUnicode_CompareWithASCIIString(b, "__dict__")); return INT("sN", "isdict", nm(a)); }

#undef PyErr_GetRaisedException
#define PyErr_GetRaisedException here_getexc
#define PyErr_SetRaisedException here_setexc
#define PyErr_SetString(c, t) INT("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#define PyErr_Format here_format
#define PyErr_FormatUnraisable(f, x) INT("ssN", "unraisable", f, nm(x))
#define PyType_GetModuleByDef(t, d) ((PyObject *)&here_type)
#define _PyModule_GetState(m) ((void *)here_state)
#define PyThreadState_Get() (&here_tstate)
#define _PyThreadState_GET() (&here_tstate)
#define PyWeakref_NewRef(o, c) OBJ("sNN", "weakref", nm(o), nm(c))
#define _PyTuple_FromPairSteal(a, b) OBJ("sNN", "pair", nm(a), nm(b))
#undef PyCFunction_New
#define PyCFunction_New(d, s) here_cfunction(d, s, clear_locals)
#define PyObject_IsTrue(o) INT("sN", "istrue", nm(o))
#define PyDict_New() OBJ("(s)", "newdict")
#define PySet_New(x) (fatal((x) != NULL), OBJ("(s)", "newset"))
#define _PyObject_SetDeferredRefcount(o) ((void)0)
#define PyDict_SetItem(d, k, v) INT("sNNN", "setitem", nm(d), nm(k), nm(v))
#define PyDict_DelItem(d, k) INT("sNN", "delitem", nm(d), nm(k))
#define PyDict_GetItemRef here_find
#define PyDict_Pop(d, k, r) (fatal((r) != NULL), INT("sNN", "pop", nm(d), nm(k)))
#define PySet_Add(s, x) INT("sNN", "add", nm(s), nm(x))
#define PySet_Discard(s, x) INT("sNN", "discard", nm(s), nm(x))
#define PyObject_RichCompareBool here_isdict
#define _PyObject_GenericSetAttrWithDict(o, n, v, d) INT("sNNNN", "set", nm(o), nm(n), nm(v), nm(d))
#define _PyObject_GenericGetAttrWithDict(o, n, d, s) (fatal((s) != 0), OBJ("sNNN", "get", nm(o), nm(n), nm(d)))
#define _PyWeakref_GET_REF(r) (OBJ("sN", "deref", nm(r)) ? self_ : NULL)
#define PyObject_ClearWeakRefs(o) INT("sN", "clearweakrefs", nm(o))
#define PyObject_GC_UnTrack(o) INT("sN", "untrack", nm(o))
#undef Py_CLEAR
#define Py_CLEAR(x) here_clear(#x, (PyObject **)&(x))
#undef Py_DECREF
#define Py_DECREF(x) here_decref(#x, x)
#include "Modules/_threadmodule.c"
#undef PyErr_GetRaisedException
#undef PyErr_SetString
#undef Py_DECREF

/* run(told, name, (key, sentinel, args, kw, dicts, dogs), weak references or not, a tp_init or not, the type itself or not, (a, b, c)): an int or an object or None, and the fields */
static PyObject *run(PyObject *m, PyObject *args)
{
    static localobject it; static localdummyobject dummy;
    const char *f; PyObject *x[6], *y[3], *r; int weak, init, exact;
    if (!PyArg_ParseTuple(args, "Os(OOOOOO)iii(OOO)", &told, &f, &x[0], &x[1], &x[2], &x[3], &x[4], &x[5], &weak, &init, &exact, &y[0], &y[1], &y[2])) return NULL;
    for (int i = 0; i < 6; i++) x[i] = x[i] == Py_None ? NULL : Py_NewRef(x[i]);
    for (int i = 0; i < 3; i++) y[i] = y[i] == Py_None ? NULL : Py_NewRef(y[i]);
    here_type.tp_name = "t"; here_type.tp_alloc = here_dummy.tp_alloc = here_alloc; here_type.tp_free = here_tpfree;
    here_type.tp_init = init ? here_init : PyBaseObject_Type.tp_init;
    thread_module_state *st = (thread_module_state *)here_state;
    fatal(sizeof here_state < sizeof *st);
    st->local_type = exact ? &here_type : &here_dummy; st->local_dummy_type = &here_dummy;
    memset(&it, 0, sizeof it); memset(&dummy, 0, sizeof dummy);
    self_ = (PyObject *)&it;
    Py_SET_REFCNT(self_, 1); Py_SET_TYPE(self_, &here_type);
    here_tstate.threading_local_key = x[0]; here_tstate.threading_local_sentinel = x[1];
    it.args = x[2]; it.kw = x[3]; it.localdicts = x[4]; it.thread_watchdogs = x[5];
    it.weakreflist = weak ? Py_None : NULL;
    field[0] = &here_tstate.threading_local_key; field[1] = &here_tstate.threading_local_sentinel;
    field[2] = &it.args; field[3] = &it.kw; field[4] = &it.localdicts; field[5] = &it.thread_watchdogs;
#define IS(s) (!strcmp(f, s))
    if (IS("dummydealloc")) { self_ = (PyObject *)&dummy; Py_SET_TYPE(self_, &here_type); dummy.weakreflist = it.weakreflist; localdummy_dealloc(self_); r = Py_BuildValue("s", "void"); }
    else if (IS("watch")) r = nm(create_sentinel_wr(&it));
    else if (IS("dummies")) r = Py_BuildValue("i", create_localdummies(st));
    else if (IS("made")) { PyObject *a = NULL, *b = NULL; int n = create_localsdict(&it, st, &a, &b); r = n < 0 ? Py_NewRef(Py_None) : Py_BuildValue("(NN)", nm(a), nm(b)); }
    else if (IS("new")) r = nm(local_new(&here_type, y[0], y[1]));
    else if (IS("clear")) r = Py_BuildValue("i", local_clear(self_));
    else if (IS("dealloc")) { local_dealloc(self_); r = Py_BuildValue("s", "void"); }
    else if (IS("dict")) r = nm(_ldict(&it, st));
    else if (IS("setattro")) r = Py_BuildValue("i", local_setattro(self_, y[0], y[1]));
    else if (IS("getattro")) r = nm(local_getattro(self_, y[0]));
    else if (IS("callback")) { PyObject *t = PyTuple_Pack(2, y[0], y[1]); r = clear_locals(t, y[2]); fatal(r != Py_None); r = Py_BuildValue("s", "void"); }
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    return Py_BuildValue("(N(NNNNNN))", r, nm(*field[0]), nm(*field[1]), nm(*field[2]), nm(*field[3]), nm(*field[4]), nm(*field[5]));
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tlo_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tlo_shim(void) { return PyModule_Create(&shim_def); }
