/* The C side of difftest/corelibs_iml.py. iml_source.h has the text of import_find_and_load_with_name(), import_find_and_load() and PyImport_ImportModuleLevelObject(), cut out of Python/import.c of CPython 3.15.2 by the test, and the macro _IMPORT_TIME_HEADER. Each function that they call and that can fail or has an effect is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. The fields of the interpreter are its own ones; they are set for a case and put back after it. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define PyImport_ImportModuleLevelObject tested_level
#include "Python.h"
#include "pycore_import.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_object.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_time.h"
#include "pycore_unicodeobject.h"
#include "pydtrace.h"
#include <stdbool.h>

static PyObject *nul, *told;
static PyInterpreterState *here;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static PyObject *importfunc2;
/* ask(name, format, ...): told(name, arguments, exception) gives (answer, exception or None, changes). The exception that was set stays, or this one comes in its place. */
static PyObject *asked(const char *name, PyObject *args)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e, *c;
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OOO!", &a, &e, &PyList_Type, &c)) { PyErr_Print(); Py_FatalError("told"); }
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(c); i++) {
        PyObject *x = PyList_GET_ITEM(c, i), *v = PyTuple_GET_ITEM(x, 1);
        const char *f = PyUnicode_AsUTF8(PyTuple_GET_ITEM(x, 0));
        if (!strcmp(f, "importfunc")) { here->imports.import_func = v == Py_None ? NULL : importfunc2; continue; }
        long long n = PyLong_AsLongLong(v);
        if (!strcmp(f, "accumulated")) here->imports.find_and_load.accumulated = n;
        else if (!strcmp(f, "level")) here->imports.find_and_load.import_level = (int)n;
        else if (!strcmp(f, "header")) here->imports.find_and_load.header = (int)n;
        else if (!strcmp(f, "lazy")) here->imports.has_lazy_submodules = (int)n;
    }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    return a;
}
static PyObject *ask(const char *name, const char *format, ...)
{
    PyObject *old = PyErr_GetRaisedException();
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v);
    va_end(v);
    PyErr_SetRaisedException(old);
    return asked(name, args);
}
static long long asknum(PyObject *o) { PyObject *e = PyErr_GetRaisedException(); long long r = PyLong_AsLongLong(o); Py_DECREF(o); PyErr_SetRaisedException(e); return r; }
#define NUM(...) asknum(ask(__VA_ARGS__))
static PyObject *here_method(PyObject *o, PyObject *n, ...)
{
    PyObject *old = PyErr_GetRaisedException(), *l = PyList_New(0), *a;
    PyList_Append(l, o); PyList_Append(l, n);
    va_list v; va_start(v, n);
    while ((a = va_arg(v, PyObject *))) PyList_Append(l, a);
    va_end(v);
    PyObject *args = PyList_AsTuple(l);
    Py_DECREF(l);
    PyErr_SetRaisedException(old);
    return asked("method", args);
}
static PyObject *here_timename(PyObject *n) { return ask("timename", "(O)", n); }
static PyObject *here_absname(PyThreadState *t, PyObject *n, PyObject *g, int l) { return ask("absname", "(OOi)", n, OBJ(g), l); }
static PyObject *here_lookup(PyThreadState *t, PyObject *n) { return ask("lookup", "(O)", n); }
static PyObject *here_substring(PyObject *o, Py_ssize_t a, Py_ssize_t b) { return ask("substring", "(Onn)", o, a, b); }
static int here_ensure(PyInterpreterState *i, PyObject *m, PyObject *n) { return NUM("ensure", "(OO)", m, n); }
static int here_clearlazy(PyThreadState *t, PyObject *n, int b) { return NUM("clearlazy", "(Oi)", n, b); }
static int here_istrue(PyObject *o) { return NUM("istrue", "(O)", o); }
static int here_hasattr(PyObject *o, PyObject *n) { return NUM("hasattr", "(OO)", o, n); }
static Py_ssize_t here_find(PyObject *o, Py_UCS4 c, Py_ssize_t a, Py_ssize_t b, int d) { return NUM("find", "(O)", o) < 0 ? -2 : PyUnicode_FindChar(o, c, a, b, d); }
static int here_clock(PyTime_t *t) { *t = NUM("clock", "()"); return *t ? 0 : -1; }
static int here_fputs(const char *t, FILE *f) { if (f != stderr) abort(); NUM("fputs", "(s)", t); return 0; }
static int here_fprintf(FILE *f, const char *t, long a, long b, int w, const char *p, const char *x) { if (f != stderr) abort(); NUM("fprintf", "(slliss#)", t, a, b, w, p, x, (Py_ssize_t)strlen(x)); return 0; }
static int startenabled, doneenabled;
static void here_start(const char *o) { NUM("loadstart", "(O)", (PyObject *)o); }
static void here_done(const char *o, int f) { NUM("loaddone", "(Oi)", (PyObject *)o, f); }
static void here_error(PyThreadState *t, PyObject *c, const char *x) { NUM("error", "(Os)", c, x); }
static PyObject *here_format(PyThreadState *t, PyObject *c, const char *x, PyObject *o) { NUM("error", "(OsO)", c, x, o); return NULL; }
static void here_trim(PyThreadState *t) { NUM("trim", "()"); }
static const PyConfig *here_config(PyInterpreterState *interp) { return &interp->config; }
#define _PyInterpreterState_GetConfig here_config
#define PyObject_CallMethodObjArgs here_method
#define get_importtime_name here_timename
#define _PyImport_GetAbsName here_absname
#define import_get_module here_lookup
#define PyUnicode_Substring here_substring
#define import_ensure_initialized here_ensure
#define _PyImport_ClearLazySubmodule here_clearlazy
#define PyObject_IsTrue here_istrue
#define PyObject_HasAttrWithError here_hasattr
#define PyUnicode_FindChar here_find
#define PyTime_PerfCounterRaw here_clock
#undef fputs
#undef fprintf
#define fputs here_fputs
#define fprintf here_fprintf
#undef PyDTrace_IMPORT_FIND_LOAD_START_ENABLED
#undef PyDTrace_IMPORT_FIND_LOAD_DONE_ENABLED
#undef PyDTrace_IMPORT_FIND_LOAD_START
#undef PyDTrace_IMPORT_FIND_LOAD_DONE
#define PyDTrace_IMPORT_FIND_LOAD_START_ENABLED() startenabled
#define PyDTrace_IMPORT_FIND_LOAD_DONE_ENABLED() doneenabled
#define PyDTrace_IMPORT_FIND_LOAD_START here_start
#define PyDTrace_IMPORT_FIND_LOAD_DONE here_done
#define PyUnicode_AsUTF8(o) ((const char *)(o))
#define _PyErr_SetString here_error
#define _PyErr_Format here_format
#define remove_importlib_frames here_trim
#include "iml_source.h"
#undef PyUnicode_AsUTF8
#undef PyImport_ImportModuleLevelObject
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;

/* run(which, pending, name, b, c, d, level, (importtime, header, level, accumulated, lazy), (importfunc, importfunc2, importlib), (start, done), told): (object or NULL, exception or None, (header, level, accumulated, lazy, importfunc)) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *pending, *a, *b, *c, *d, *f, *lib, *out = NULL; int which, level, importtime, header, level0, lazy; long long accumulated;
    if (!PyArg_ParseTuple(args, "iOOOOOi(iiiLi)(OOO)(ii)O", &which, &pending, &a, &b, &c, &d, &level, &importtime, &header, &level0, &accumulated, &lazy, &f, &importfunc2, &lib, &startenabled, &doneenabled, &told)) return NULL;
    a = PTR(a); b = PTR(b); c = PTR(c); d = PTR(d);
    PyThreadState *t = PyThreadState_Get();
    here = t->interp;
    PyConfig *config = (PyConfig *)_PyInterpreterState_GetConfig(here);
    int importtime1 = config->import_time, header1 = here->imports.find_and_load.header, level1 = here->imports.find_and_load.import_level, lazy1 = here->imports.has_lazy_submodules;
    PyTime_t accumulated1 = here->imports.find_and_load.accumulated;
    PyObject *f1 = here->imports.import_func, *lib1 = here->imports.importlib;
    config->import_time = importtime;
    here->imports.find_and_load.header = header; here->imports.find_and_load.import_level = level0; here->imports.find_and_load.accumulated = accumulated;
    here->imports.has_lazy_submodules = lazy; here->imports.import_func = PTR(f); here->imports.importlib = lib;
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    switch (which) {
    case 0: out = import_find_and_load_with_name(t, a, b, c); break;
    case 1: out = import_find_and_load(t, a); break;
    case 2: out = tested_level(a, b, c, d, level); break;
    }
    PyObject *exc = PyErr_GetRaisedException();
    PyObject *end = Py_BuildValue("(iiLiO)", here->imports.find_and_load.header, here->imports.find_and_load.import_level, (long long)here->imports.find_and_load.accumulated, here->imports.has_lazy_submodules, OBJ(here->imports.import_func));
    config->import_time = importtime1;
    here->imports.find_and_load.header = header1; here->imports.find_and_load.import_level = level1; here->imports.find_and_load.accumulated = accumulated1;
    here->imports.has_lazy_submodules = lazy1; here->imports.import_func = f1; here->imports.importlib = lib1;
    return Py_BuildValue("NNN", out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), end);
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_iml_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_iml_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
