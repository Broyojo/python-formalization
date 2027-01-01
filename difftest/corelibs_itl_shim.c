/* The C side of difftest/corelibs_itl.py. itl_source.h has the text of the functions that start and end the import state, cut out of Python/import.c of CPython 3.15.2 by the test, with the macros for the fields of an interpreter. Each function that they call is a stand-in: it tells the test its name and its arguments, and the test says what it answers, which exception it sets and what else it changes. The interpreters are pieces of memory of this file, objects and exceptions are str, and there is one exception. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"

static PyObject *nul, *told, *exc;
static PyInterpreterState *interps[2];
static PyThreadState *threads[3];
static Py_ssize_t here_inittab, here_table, here_inittab_copy;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static int place(PyThreadState *t) { for (int i = 1; i < 3; i++) if (threads[i] == t) return i; return -1; }
static int home(PyInterpreterState *p) { for (int i = 0; i < 2; i++) if (interps[i] == p) return i; return -1; }
static PyObject **field(int i, int f)
{
    struct _import_state *s = &interps[i]->imports;
    PyObject **l[] = {&s->modules, &s->modules_by_index, &s->importlib, &s->import_func, &s->lazy_import_func, &s->lazy_pending_submodules, &s->lazy_modules, &s->lazy_imports_filter};
    return l[f];
}
/* (exception, INITTAB, PyImport_Inittab, inittab_copy, the 16 fields) */
static PyObject *state(void)
{
    PyObject *t = PyTuple_New(20);
    PyTuple_SET_ITEM(t, 0, Py_NewRef(OBJ(exc)));
    PyTuple_SET_ITEM(t, 1, PyLong_FromSsize_t(here_inittab)); PyTuple_SET_ITEM(t, 2, PyLong_FromSsize_t(here_table)); PyTuple_SET_ITEM(t, 3, PyLong_FromSsize_t(here_inittab_copy));
    for (int i = 0; i < 16; i++) PyTuple_SET_ITEM(t, 4 + i, Py_NewRef(OBJ(*field(i / 8, i % 8))));
    return t;
}
static void restore(PyObject *t)
{
    exc = PTR(PyTuple_GET_ITEM(t, 0));
    here_inittab = PyLong_AsSsize_t(PyTuple_GET_ITEM(t, 1)); here_table = PyLong_AsSsize_t(PyTuple_GET_ITEM(t, 2)); here_inittab_copy = PyLong_AsSsize_t(PyTuple_GET_ITEM(t, 3));
    for (int i = 0; i < 16; i++) *field(i / 8, i % 8) = PTR(PyTuple_GET_ITEM(t, 4 + i));
}
/* told(name, arguments, state) gives (object, number, state) */
static int number;
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *o, *s, *t = args ? PyObject_CallFunction(told, "sNN", name, args, state()) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OiO", &o, &number, &s)) { PyErr_Print(); Py_FatalError("told"); }
    o = PTR(o); Py_XINCREF(o);
    restore(s);
    Py_DECREF(t);
    return o;
}
static int num(PyObject *o) { int n = number; Py_XDECREF(o); return n; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
static PyObject *here_text(const char *t) { return ASK("text", "(s)", t); }
static PyObject *here_build(const char *f, const char *k, PyObject *o) { if (strcmp(f, "{sO}")) abort(); return ASK("attrs", "(sO)", k, o); }
static PyObject *here_namespace(PyObject *o) { return ASK("namespace", "(O)", o); }
static PyObject *here_create(PyThreadState *t, PyObject *n, PyObject *s, PyModInitFunction f) { return ASK("createbuiltin", "(iOOn)", place(t), n, s, (Py_ssize_t)f); }
static PyObject *here_addmodule(const char *t) { return ASK("addmodule", "(s)", t); }
static PyObject *here_method(PyObject *o, const char *name, const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *l = PyList_New(0);
    for (; *f; f++) { if (*f != 'O') abort(); PyList_Append(l, va_arg(v, PyObject *)); }
    va_end(v);
    return ASK("method", "(OsN)", OBJ(o), name, l);
}
static PyObject *here_sysattr(const char *t) { return ASK("sysattr", "(s)", t); }
static PyObject *here_importattr(const char *m, const char *t) { return ASK("importattr", "(ss)", m, t); }
static int here_inittable(void) { return NUM("inittable", "()"); }
static int here_frozen(const char *t) { return NUM("importfrozen", "(s)", t); }
static int here_exec(PyObject *m) { return NUM("exec", "(O)", m); }
static int here_setmodule(const char *t, PyObject *m) { return NUM("setmodule", "(sO)", t, m); }
static int here_insert(PyObject *l, Py_ssize_t i, PyObject *o) { return NUM("insert", "(OnO)", l, i, o); }
static int here_clearattr(PyInterpreterState *p, const char *t, int verbose) { return NUM("clearattr", "(isi)", home(p), t, verbose); }
static void here_format(const char *t) { NUM("stderr", "(is)", 1, t); }
static void here_write(const char *t) { NUM("stderr", "(is)", 0, t); }
static void here_print(PyThreadState *t) { NUM("print", "(i)", place(t)); }
static void here_print0(void) { NUM("print", "(i)", 0); }
static void here_unraisable(const char *t) { NUM("unraisable", "(s)", t); }
static void here_drop(PyObject *o) { NUM("drop", "(O)", o); }
static void here_cacheclear(void) { NUM("cacheclear", "()"); }
static void here_finitable(void) { NUM("finitable", "()"); }
static void here_free(void *p) { NUM("free", "(n)", (Py_ssize_t)p); }
static void here_clear(PyThreadState *t) { if (place(t) < 1) abort(); exc = NULL; }

#undef Py_BuildValue
#undef PyObject_CallMethod
#undef Py_CLEAR
#define Py_BuildValue here_build
#define PyUnicode_FromString here_text
#define _PyNamespace_New here_namespace
#define create_builtin here_create
#define PyImport_AddModuleRef here_addmodule
#define PyObject_CallMethod here_method
#define PySys_GetAttrString here_sysattr
#define PyImport_ImportModuleAttrString here_importattr
#define init_builtin_modules_table here_inittable
#define PyImport_ImportFrozenModule here_frozen
#define exec_builtin_or_dynamic here_exec
#define _PyImport_SetModuleString here_setmodule
#define PyList_Insert here_insert
#define _PySys_ClearAttrString here_clearattr
#define PySys_FormatStderr here_format
#define PySys_WriteStderr here_write
#define _PyErr_Print here_print
#define PyErr_Print here_print0
#define PyErr_FormatUnraisable here_unraisable
#define _extensions_cache_clear_all here_cacheclear
#define fini_builtin_modules_table here_finitable
#define _PyMem_DefaultRawFree here_free
#define _PyErr_Clear here_clear
#define _PyInterpreterState_GetConfig(i) (&(i)->config)
/* The field is NULL before the reference goes, as in Py_CLEAR(). */
#define Py_CLEAR(f) do { PyObject *o_ = (PyObject *)(f); if (o_ != NULL) { (f) = NULL; if (in_core) here_drop(o_); } } while (0)
static int in_core;
#define INITTAB (*(struct _inittab **)&here_inittab)
#define PyImport_Inittab (*(struct _inittab **)&here_table)
#define inittab_copy (*(struct _inittab **)&here_inittab_copy)
#define _PyImport_Inittab ((struct _inittab *)1000)
#define _PyImport_Init tested_init
#define _PyImport_Fini tested_fini
#define _PyImport_Fini2 tested_fini2
#define _PyImport_InitCore tested_initcore
#define _PyImport_IsInitialized tested_isinit
#define _PyImport_ClearCore tested_clearcore
#define _PyImport_FiniCore tested_finicore
#define _PyImport_InitExternal tested_initexternal
#define _PyImport_FiniExternal tested_finiexternal
#include "itl_source.h"
#undef Py_BuildValue
#undef PyErr_Print

/* run(function, thread, sysmod, importlib, verbose, state, told): (answer, state) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, t, lib, v0, v1, rc = 0, nr = 0; PyObject *sysmod, *s, *o = NULL, *out; PyStatus st = {0};
    if (!PyArg_ParseTuple(args, "iiOi(ii)OO", &which, &t, &sysmod, &lib, &v0, &v1, &s, &told)) return NULL;
    ((PyConfig *)&interps[0]->config)->verbose = v0; ((PyConfig *)&interps[1]->config)->verbose = v1;
    PyThreadState *ts = threads[t]; PyInterpreterState *p = ts->interp;
    restore(s);
    in_core = which == 8 || which == 9;
    switch (which) {
    case 0: o = bootstrap_imp(ts); break;
    case 1: rc = init_importlib(ts, sysmod); nr = 1; break;
    case 2: rc = init_importlib_external(p); nr = 1; break;
    case 3: st = tested_init(); nr = 2; break;
    case 4: tested_fini(); nr = 3; break;
    case 5: tested_fini2(); nr = 3; break;
    case 6: st = tested_initcore(ts, sysmod, lib); nr = 2; break;
    case 7: rc = tested_isinit(p); nr = 1; break;
    case 8: tested_clearcore(p); nr = 3; break;
    case 9: tested_finicore(p); nr = 3; break;
    case 10: rc = init_zipimport(ts, lib); nr = 1; break;
    case 11: st = tested_initexternal(ts); nr = 2; break;
    case 12: tested_finiexternal(p); nr = 3; break;
    }
    if (nr == 0) out = Py_NewRef(OBJ(o));
    else if (nr == 1) out = PyUnicode_FromFormat("%d", rc);
    else if (nr == 3) out = PyUnicode_FromFormat("None");
    else if (st._type == _PyStatus_TYPE_OK) out = PyUnicode_FromFormat("ok");
    else if (st._type == _PyStatus_TYPE_ERROR) out = PyUnicode_FromFormat("error %s: %s", st.func ? st.func : "NULL", st.err_msg);
    else abort();
    return Py_BuildValue("(NN)", out, state());
}
static PyObject *immortal(PyObject *self, PyObject *o) { o->ob_refcnt = _Py_IMMORTAL_INITIAL_REFCNT; Py_RETURN_NONE; }
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"immortal", immortal, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_itl_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_itl_shim(void)
{
    for (int i = 0; i < 2; i++) interps[i] = calloc(1, sizeof(PyInterpreterState));
    for (int i = 1; i < 3; i++) { threads[i] = calloc(1, sizeof(_PyThreadStateImpl)); threads[i]->interp = interps[i - 1]; }
    PyObject *m = PyModule_Create(&def);
    nul = PyUnicode_FromFormat("NULL");
    nul->ob_refcnt = _Py_IMMORTAL_INITIAL_REFCNT;
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
