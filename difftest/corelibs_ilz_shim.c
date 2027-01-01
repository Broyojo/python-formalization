/* The C side of difftest/corelibs_ilz.py. ilz_source.h has the text of the functions for lazy imports, cut out of Python/import.c of CPython 3.15.2 by the test, and the macros for the fields that they use. Each function that they call and that can fail or has an effect is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. The interpreter that they see is a piece of memory of this file with three fields set: lazy_modules, lazy_pending_submodules and lazy_imports_filter. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define _PyImport_ClearLazySubmodule tested_clear
#define _PyImport_TryLoadLazySubmodule tested_try
#define _PyImport_LazyImportModuleLevelObject tested_lazy
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_critical_section.h"
#include "pycore_dict.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_interpframe.h"
#include "pycore_lazyimportobject.h"
#include "pycore_moduleobject.h"
#include "pycore_object.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_unicodeobject.h"
#include <stdbool.h>

static PyObject *nul, *told;
static PyInterpreterState *here;
static PyThreadState *thread;
static _PyInterpreterFrame *frame;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static int number;
/* told(name, arguments, exception) gives (answer, number, exception or None or NULL for "none is set", changes). The exception that was set stays, or this one comes in its place. */
static PyObject *asked(const char *name, PyObject *args)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e, *c;
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OiOO!", &a, &number, &e, &PyList_Type, &c)) { PyErr_Print(); Py_FatalError("told"); }
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(c); i++) {
        PyObject *x = PyList_GET_ITEM(c, i), *v = PTR(PyTuple_GET_ITEM(x, 1));
        const char *f = PyUnicode_AsUTF8(PyTuple_GET_ITEM(x, 0));
        if (!strcmp(f, "lazy")) here->imports.lazy_modules = v;
        else if (!strcmp(f, "pending")) here->imports.lazy_pending_submodules = v;
        else here->imports.lazy_imports_filter = v;
    }
    a = PTR(a); Py_XINCREF(a);
    if (e == nul) Py_CLEAR(old);
    else if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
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
static int num(PyObject *o) { int n = number; Py_XDECREF(o); return n; }
#define NUM(...) num(ask(__VA_ARGS__))
static int got(PyObject *o, PyObject **p) { *p = o; return number; }
static PyObject *here_lookup(PyThreadState *t, PyObject *n) { return ask("lookup", "(O)", n); }
static PyObject *here_getmodule(PyObject *n) { return ask("getmodule", "(O)", n); }
static PyObject *here_findwith(PyThreadState *t, PyObject *n, PyObject *f, PyObject *no) { return ask("findwith", "(OOO)", n, f, no); }
static PyObject *here_loadchild(PyThreadState *t, PyObject *s, PyObject *n) { return ask("loadchild", "(OO)", s, n); }
static PyObject *here_newdict(void) { return ask("newdict", "()"); }
static PyObject *here_join(const char *f, PyObject *a, PyObject *b) { if (strcmp(f, "%U.%U")) abort(); return ask("join", "(OO)", a, b); }
static PyObject *here_pack(Py_ssize_t n, PyObject *a) { if (n != 1) abort(); return ask("pack", "(O)", a); }
static PyObject *here_absname(PyThreadState *t, PyObject *n, PyObject *g, int l) { return ask("absname", "(OOi)", n, OBJ(g), l); }
static PyObject *here_vector(PyObject *f, PyObject **a, size_t n, PyObject *k) { if (n != 3 || k) abort(); return ask("vector", "(OOOO)", f, a[0], a[1], a[2]); }
static PyObject *here_importlevel(PyObject *n, PyObject *g, PyObject *l, PyObject *f, int i) { return ask("importlevel", "(OOOOi)", n, OBJ(g), OBJ(l), OBJ(f), i); }
static PyObject *here_newlazy(_PyInterpreterFrame *f, PyObject *b, PyObject *n, PyObject *l) { return ask("newlazy", "(iOOO)", f == frame, OBJ(b), n, OBJ(l)); }
static int here_setadd(PyObject *s, PyObject *o) { return NUM("setadd", "(OO)", s, o); }
static int here_setitem(PyObject *d, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", d, k, v); }
static int here_setitem2(PyDictObject *d, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", d, k, v); }
static int here_setdefault(PyObject *d, PyObject *k, PyObject *v, PyObject **r) { if (r) abort(); return NUM("setdefault", "(OOO)", d, k, v); }
static int here_contains(PyObject *d, PyObject *k) { return NUM("contains", "(OO)", d, k); }
static int here_pop(PyObject *d, PyObject *k, PyObject **r) { if (r) abort(); return NUM("pop", "(OO)", d, k); }
static int here_delitemif(PyObject *d, PyObject *k, int (*test)(PyObject *, void *), void *x) { return NUM("delitemif", "(OOiiO)", d, k, test(x, x), test(nul, x), (PyObject *)x); }
static int here_isinitializing(PyObject *o) { return NUM("isinitializing", "(O)", o); }
static int here_istrue(PyObject *o) { return NUM("istrue", "(O)", o); }
static int here_discard(PyInterpreterState *i, PyObject *n) { return NUM("discard", "(O)", n); }
static int here_item(PyObject *d, PyObject *k, PyObject **v) { return got(ask("item", "(OO)", d, k), v); }
static int here_item2(PyDictObject *d, PyObject *k, PyObject **v) { return got(ask("item", "(OO)", d, k), v); }
static int here_attr(PyObject *o, PyObject *k, PyObject **v) { return got(ask("attr", "(OO)", o, k), v); }
static bool here_inline(PyObject *o, PyObject *k, PyObject **v) { int n = got(ask("inline", "(OO)", o, k), v); return n; }
static int here_active(PyObject *o) { return NUM("active", "(O)", o); }
static PyObject *here_dict(PyObject *o) { PyObject *d = ask("dictof", "(O)", o); Py_DECREF(d); return d; }
static Py_ssize_t here_find(PyObject *o, Py_UCS4 c, Py_ssize_t a, Py_ssize_t b, int d) { if (c != '.' || a || d != -1) abort(); return NUM("find", "(On)", o, b) < 0 ? -2 : PyUnicode_FindChar(o, c, a, b, d); }
static PyObject *here_substring(PyObject *o, Py_ssize_t a, Py_ssize_t b) { return ask("substring", "(Onn)", o, a, b); }
static void here_error(PyObject *c, const char *x) { NUM("error", "(Os)", c, x); }
static void here_error2(PyThreadState *t, PyObject *c, const char *x) { NUM("error", "(Os)", c, x); }
static PyObject *here_format(PyThreadState *t, PyObject *c, const char *x, const void *o) { if (strstr(x, "%T")) NUM("format", "(OsO)", c, x, (PyObject *)o); else NUM("format", "(Oss)", c, x, (const char *)o); return NULL; }
static void here_trim(PyThreadState *t) { NUM("trim", "()"); }
static PyObject *here_filter(void) { return Py_XNewRef(here->imports.lazy_imports_filter); }
static _PyInterpreterFrame *here_frame(void) { return frame; }
#define import_get_module here_lookup
#define PyImport_GetModule here_getmodule
#define import_find_and_load_with_name here_findwith
#define _PyLazyImport_LoadChild here_loadchild
#define PyDict_New here_newdict
#define PyUnicode_FromFormat here_join
#define PyTuple_Pack here_pack
#define _PyImport_GetAbsName here_absname
#define PyObject_Vectorcall here_vector
#define PyImport_ImportModuleLevelObject here_importlevel
#define _PyLazyImport_New here_newlazy
#define PySet_Add here_setadd
#define PyDict_SetItem here_setitem
#define _PyDict_SetItem_LockHeld here_setitem2
#define PyDict_SetDefaultRef here_setdefault
#define PyDict_Contains here_contains
#define PyDict_Pop here_pop
#define _PyDict_DelItemIf here_delitemif
#define _PyModuleSpec_IsInitializing here_isinitializing
#define PyObject_IsTrue here_istrue
#define _PyImport_DiscardLazyModule here_discard
#define PyDict_GetItemRef here_item
#define _PyDict_GetItemRef_Unicode_LockHeld here_item2
#define PyObject_GetOptionalAttr here_attr
#define _PyObject_TryGetInstanceAttribute here_inline
#define _PyLazyImport_IsActive here_active
#define _PyModule_GetDict here_dict
#define PyUnicode_FindChar here_find
#define PyUnicode_Substring here_substring
#define PyErr_SetString here_error
#define _PyErr_SetString here_error2
#define _PyErr_Format here_format
#define remove_importlib_frames here_trim
#define PyImport_GetLazyImportsFilter here_filter
#define _PyEval_GetFrame here_frame
#define _PyThreadState_GET() thread
#define _PyInterpreterState_GET() here
#include "ilz_source.h"
#undef _PyThreadState_GET
#undef _PyInterpreterState_GET

/* run(which, pending exception, a, b, c, d, e, number, (lazy_modules, lazy_pending_submodules, filter), (f_globals, f_locals) or None, told): (answer or NULL, number, second object or NULL or None, exception or None, the three fields) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *exc, *a, *b, *c, *d, *e, *f[3], *fr, *out = NULL, *second = NULL; int which, n, rc = 0;
    if (!PyArg_ParseTuple(args, "iOOOOOOi(OOO)OO", &which, &exc, &a, &b, &c, &d, &e, &n, &f[0], &f[1], &f[2], &fr, &told)) return NULL;
    a = PTR(a); b = PTR(b); c = PTR(c); d = PTR(d); e = PTR(e);
    here->imports.lazy_modules = PTR(f[0]); here->imports.lazy_pending_submodules = PTR(f[1]); here->imports.lazy_imports_filter = PTR(f[2]);
    _PyInterpreterFrame room;
    frame = NULL;
    if (fr != Py_None) { memset(&room, 0, sizeof(room)); room.f_globals = PTR(PyTuple_GET_ITEM(fr, 0)); room.f_locals = PTR(PyTuple_GET_ITEM(fr, 1)); frame = &room; }
    if (exc != Py_None) PyErr_SetRaisedException(Py_NewRef(exc));
    switch (which) {
    case 0: { PyObject *p = self; rc = lazy_modules_add(thread, a, n ? &p : NULL); second = !n || p == self ? Py_NewRef(Py_None) : p ? p : Py_NewRef(nul); break; }
    case 1: out = ensure_lazy_pending_submodules((PyDictObject *)a, b); break;
    case 2: rc = register_lazy_on_parent(thread, a, b); break;
    case 3: rc = register_from_lazy_on_parent(thread, a, b, c); break;
    case 4: rc = tested_clear(thread, a, n); break;
    case 5: rc = 77; out = tested_try(a, b, n, &rc); break;
    case 6: out = tested_lazy(thread, a, b, c, d, e, n); break;
    case 7: out = _imp__set_lazy_attributes_impl(a, b, c); break;
    }
    PyObject *x = PyErr_GetRaisedException();
    return Py_BuildValue("NiNN(OOO)", out ? out : Py_NewRef(nul), rc, second ? second : Py_NewRef(Py_None), x ? x : Py_NewRef(Py_None), OBJ(here->imports.lazy_modules), OBJ(here->imports.lazy_pending_submodules), OBJ(here->imports.lazy_imports_filter));
}
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ilz_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ilz_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    here = calloc(1, sizeof(*here)); thread = calloc(1, sizeof(_PyThreadStateImpl));
    thread->interp = here;
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
