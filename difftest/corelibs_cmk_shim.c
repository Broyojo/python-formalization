/* The C side of difftest/corelibs_cmk.py. It includes the source Objects/codeobject.c of CPython 3.15.2, for the static functions and for _PyCode_New(), which the interpreter does not export; what the interpreter exports is that of the interpreter. */
#define Py_BUILD_CORE 1
#include "Python.h"
/* _PyCode_New() has the one use of PyObject_NewVar(): with refusing set there is no memory for the code object, as for the real function. */
static int refusing;
#undef PyObject_NewVar
#define PyObject_NewVar(type, typeobj, n) (refusing ? (type *)PyErr_NoMemory() : (type *)_PyObject_NewVar((typeobj), (n)))
#include "Objects/codeobject.c"

_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyObject *nul, *log_;
#define PTR(o) ((o) == nul ? NULL : (o))
/* The interpreter does not export this one; here it notes how it is called, and the units stay. The code is not run. */
void _PyCode_Quicken(_Py_CODEUNIT *u, Py_ssize_t size, int on, int flags)
{
    PyObject *e = PyUnicode_FromFormat("quicken %zd %d %d", size, on, flags);
    PyList_Append(log_, e); Py_DECREF(e);
}
/* consts(tuple, m): intern_constants(); m is *modified, NULL for -1. It gives *modified. */
static PyObject *consts(PyObject *self, PyObject *args)
{
    PyObject *t; int m;
    if (!PyArg_ParseTuple(args, "Oi", &t, &m)) return NULL;
    int null = m < 0;
    int r = intern_constants(t, null ? NULL : &m);
    if (r < 0) return NULL;
    return PyLong_FromLong(m);
}
static PyObject *fields(PyObject *self, PyObject *o)
{
    PyCodeObject *c = (PyCodeObject *)o;
    int extras = !c->_co_monitoring && !c->_co_instrumentation_version && !c->co_weakreflist && !c->co_extra && !c->_co_cached && !c->co_executors;
    return Py_BuildValue("[OOOOOOOOO][iiiiiiiiiiiiIi]N", c->co_consts, c->co_names, c->co_exceptiontable, c->co_localsplusnames, c->co_localspluskinds, c->co_filename, c->co_name, c->co_qualname, c->co_linetable,
        c->co_flags, c->co_argcount, c->co_posonlyargcount, c->co_kwonlyargcount, c->co_stacksize, c->co_firstlineno, c->co_nlocalsplus, c->co_framesize, c->co_nlocals, c->co_ncellvars, c->co_nfreevars, c->_co_firsttraceable, c->co_version, extras,
        PyBytes_FromStringAndSize(c->co_code_adaptive, _PyCode_NBYTES(c)));
}
/* version(), version(n): the next version number for a function or a code object, and setting it; it gives the old one. */
static PyObject *version(PyObject *self, PyObject *args)
{
    uint32_t old = _Py_tss_interp->func_state.next_version;
    unsigned int n;
    if (PyTuple_GET_SIZE(args)) { if (!PyArg_ParseTuple(args, "I", &n)) return NULL; _Py_tss_interp->func_state.next_version = n; }
    return PyLong_FromUnsignedLong(old);
}
/* setup(ranges, special): config.code_debug_ranges and opt_config.specialization_enabled; it gives the old ones. */
static PyObject *setup(PyObject *self, PyObject *args)
{
    PyConfig *c = (PyConfig *)_Py_GetConfig();
    int a = c->code_debug_ranges, b = _Py_tss_interp->opt_config.specialization_enabled, x, y;
    if (!PyArg_ParseTuple(args, "ii", &x, &y)) return NULL;
    c->code_debug_ranges = x; _Py_tss_interp->opt_config.specialization_enabled = y;
    return Py_BuildValue("ii", a, b);
}
/* make(ints, objects, refuse): _PyCode_New(), without memory for the code object when refuse is not 0 */
static PyObject *make(PyObject *self, PyObject *args)
{
    struct _PyCodeConstructor c = {0};
    int refuse;
    if (!PyArg_ParseTuple(args, "(iiiiii)(OOOOOOOOOO)i", &c.flags, &c.firstlineno, &c.argcount, &c.posonlyargcount, &c.kwonlyargcount, &c.stacksize,
        &c.filename, &c.name, &c.qualname, &c.code, &c.linetable, &c.consts, &c.names, &c.localsplusnames, &c.localspluskinds, &c.exceptiontable, &refuse)) return NULL;
    refusing = refuse;
    PyCodeObject *co = _PyCode_New(&c);
    refusing = 0;
    return (PyObject *)co;
}
/* pos(ints, objects, how): PyUnstable_Code_NewWithPosOnlyArgs(), or PyUnstable_Code_New() with how 1, which has no posonlyargcount */
static PyObject *pos(PyObject *self, PyObject *args)
{
    int a, p, k, n, st, f, line, how; PyObject *o[11];
    if (!PyArg_ParseTuple(args, "(iiiiiii)(OOOOOOOOOOO)i", &a, &p, &k, &n, &st, &f, &line, o, o+1, o+2, o+3, o+4, o+5, o+6, o+7, o+8, o+9, o+10, &how)) return NULL;
    for (int i = 0; i < 11; i++) o[i] = PTR(o[i]);
    if (how) return (PyObject *)PyUnstable_Code_New(a, k, n, st, f, o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7], o[8], line, o[9], o[10]);
    return (PyObject *)PyUnstable_Code_NewWithPosOnlyArgs(a, p, k, n, st, f, o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7], o[8], line, o[9], o[10]);
}
static PyObject *empty(PyObject *self, PyObject *args)
{
    const char *f, *n; int line;
    if (!PyArg_ParseTuple(args, "yyi", &f, &n, &line)) return NULL;
    return (PyObject *)PyCode_NewEmpty(f, n, line);
}
static PyObject *hook_;
static int watch(PyCodeEvent e, PyCodeObject *co)
{
    if (hook_ == NULL || hook_ == Py_None) return 0;
    PyObject *r = PyObject_CallFunction(hook_, "iO", (int)e, co);
    if (!r) return -1;
    Py_DECREF(r);
    return 0;
}
/* hook(f): f(event, co) is called by the watcher of this module; None: no longer. */
static PyObject *hook(PyObject *self, PyObject *f)
{
    static int id = -1;
    if (id < 0 && (id = PyCode_AddWatcher(watch)) < 0) return NULL;
    Py_XSETREF(hook_, Py_NewRef(f));
    Py_RETURN_NONE;
}
/* generation(): how many code objects went away */
static PyObject *generation(PyObject *self, PyObject *o) { return PyLong_FromUnsignedLongLong(_Py_tss_interp->_code_object_generation); }
/* The free functions of four places of co_extra; the second has none. */
static void freed(int i, void *p) { PyObject *e = PyUnicode_FromFormat("free %d %zd", i, (Py_ssize_t)p); PyList_Append(log_, e); Py_DECREF(e); }
static void free0(void *p) { freed(0, p); }
static void free2(void *p) { freed(2, p); }
static void free3(void *p) { freed(3, p); }
static Py_ssize_t places[4] = {-1};
/* extra(co, i, n): n becomes the pointer of place i. */
static PyObject *extra(PyObject *self, PyObject *args)
{
    PyObject *co; int i; Py_ssize_t n;
    if (!PyArg_ParseTuple(args, "Oin", &co, &i, &n)) return NULL;
    if (places[0] < 0) {
        freefunc f[4] = {free0, NULL, free2, free3};
        for (int k = 0; k < 4; k++) if ((places[k] = PyUnstable_Eval_RequestCodeExtraIndex(f[k])) != k) { PyErr_SetString(PyExc_RuntimeError, "the places are taken"); return NULL; }
    }
    if (PyUnstable_Code_SetExtra(co, places[i], (void *)n) < 0) return NULL;
    return PyLong_FromSsize_t(((_PyCodeObjectExtra *)((PyCodeObject *)co)->co_extra)->ce_size);
}
static PyObject *caches(PyObject *self, PyObject *o) { return PyBytes_FromStringAndSize((const char *)_PyOpcode_Caches, 256); }
static PyMethodDef methods[] = {{"consts", consts, METH_VARARGS}, {"fields", fields, METH_O}, {"version", version, METH_VARARGS}, {"setup", setup, METH_VARARGS}, {"make", make, METH_VARARGS}, {"pos", pos, METH_VARARGS}, {"empty", empty, METH_VARARGS}, {"hook", hook, METH_O}, {"generation", generation, METH_NOARGS}, {"extra", extra, METH_VARARGS}, {"caches", caches, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_cmk_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_cmk_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    log_ = PyList_New(0);
    PyModule_AddObjectRef(m, "NULL", nul);
    PyModule_AddObjectRef(m, "log", log_);
    return m;
}
