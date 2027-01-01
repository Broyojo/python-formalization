/* The C side of difftest/corelibs_imw.py. imw_source.h has the text of the tested functions and of the macros for interp->imports, cut out of Python/import.c of CPython 3.15.2 by the test. Each function that they call is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "imw_names.h"
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_interp.h"
#include "pycore_object.h"
#include "pycore_pyatomic_ft_wrappers.h"
#include "pycore_pyerrors.h"
#include "pycore_pyhash.h"
#include "pycore_pystate.h"
#include "pycore_sysmodule.h"
#include "pycore_unicodeobject.h"

static PyObject *nul, *told;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* The fields of the interpreter that the tested functions read and change; Python code runs with the real ones. */
typedef struct { PyObject *filter, *func, *lazy; int mode, dlopen, frozen, multi; } Fields;
static Fields realfields;
static Fields fields(const Fields *new)
{
    PyInterpreterState *i = PyInterpreterState_Get();
    Fields old = {i->imports.lazy_imports_filter, i->imports.import_func, i->imports.lazy_import_func, i->imports.lazy_imports_mode, i->imports.dlopenflags, i->imports.override_frozen_modules, i->imports.override_multi_interp_extensions_check};
    i->imports.lazy_imports_filter = new->filter; i->imports.import_func = new->func; i->imports.lazy_import_func = new->lazy; i->imports.lazy_imports_mode = new->mode;
    i->imports.dlopenflags = new->dlopen; i->imports.override_frozen_modules = new->frozen; i->imports.override_multi_interp_extensions_check = new->multi;
    return old;
}
/* ask(name, format, ...): told(name, arguments) gives (answer, exception or None). The exception that was set stays, or this one comes in its place. */
static PyObject *ask(const char *name, const char *format, ...)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e;
    Fields f = fields(&realfields);
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v);
    va_end(v);
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OO", &a, &e)) { PyErr_Print(); Py_FatalError("told"); }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    fields(&f);
    return a;
}
static long asknum(PyObject *o) { PyObject *e = PyErr_GetRaisedException(); long r = PyLong_AsLong(o); Py_DECREF(o); PyErr_SetRaisedException(e); return r; }
#define NUM(...) asknum(ask(__VA_ARGS__))
static void wrong(const char *t) { fprintf(stderr, "%s\n", t); abort(); }
static int failed(void) { return NUM("failed?", "()"); }
/* A borrowed reference; the test keeps the object. */
static PyObject *lent(PyObject *o) { Py_XDECREF(o); return o; }

static PyObject *here_str(const char *t) { return ask("str", "(s)", t); }
static PyObject *here_newlist(Py_ssize_t n) { if (n) wrong("PyList_New"); return ask("newlist", "()"); }
static PyObject *here_newdict(void) { return ask("newdict", "()"); }
static PyObject *here_long(long n) { return ask("long", "(l)", n); }
static PyObject *here_bytes(const char *b, Py_ssize_t n) { return ask("bytes", "(y#)", b, n); }
static PyObject *here_globals(void) { return lent(ask("globals", "()")); }
static int here_builtins(PyThreadState *t, PyObject *g, PyObject **b) { *b = ask("ensurebuiltins", "(O)", g); return *b ? 0 : -1; }
static PyObject *here_getitem(PyObject *o, PyObject *k) { return ask("getitem", "(OO)", o, k); }
static PyObject *here_getattr(PyObject *o, PyObject *k) { return ask("getattr", "(OO)", o, k); }
static PyObject *here_callfunction(PyObject *f, const char *format, ...)
{
    PyObject *a, *b, *c, *d, *end; int i;
    va_list v; va_start(v, format);
    a = va_arg(v, PyObject *); b = va_arg(v, PyObject *); c = va_arg(v, PyObject *); d = va_arg(v, PyObject *); i = va_arg(v, int);
    va_end(v);
    return ask("callfunction", "(OsOOOOi)", f, format, a, b, c, d, i);
}
static PyObject *here_call(PyObject *f, PyObject *a) { return ask("call", "(OO)", f, a); }
static PyObject *here_method(PyObject *o, PyObject *k, PyObject *a) { return ask("method", "(OOO)", o, k, a); }
static PyObject *here_lookup(PyThreadState *t, PyObject *n) { return ask("lookup", "(O)", n); }
static PyObject *here_getmodule(PyObject *n) { return ask("getmodule", "(O)", n); }
static PyObject *here_addmodule(PyThreadState *t, PyObject *n) { return ask("addmodule", "(O)", n); }
static PyObject *here_levelobject(PyObject *n, PyObject *g, PyObject *l, PyObject *f, int i) { return ask("importlevel", "(OOOOi)", n, OBJ(g), OBJ(l), OBJ(f), i); }
static PyObject *here_sysattr(const char *t) { return ask("sysattr", "(s)", t); }
static PyObject *here_listitem(PyObject *l, Py_ssize_t i) { return lent(ask("listitem", "(On)", l, i)); }
static int here_warn(PyObject *c, const char *t, Py_ssize_t n) { if (c != PyExc_DeprecationWarning) wrong("PyErr_WarnEx"); return NUM("warn", "(sn)", t, n); }
static int here_setitem(PyObject *d, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", d, k, v); }
static int here_append(PyObject *l, PyObject *o) { return NUM("append", "(OO)", l, o); }
static Py_ssize_t here_listsize(PyObject *l) { return NUM("listsize", "(O)", l); }
static int here_frozen(PyObject *n) { return NUM("frozen", "(O)", n); }
static int here_getref(PyObject *d, PyObject *k, PyObject **r) { *r = ask("getref", "(OO)", d, k); return *r ? 1 : failed() ? -1 : 0; }
static int here_getrefstring(PyObject *d, const char *k, PyObject **r) { if (d != PyInterpreterState_Get()->builtins) wrong("builtins"); *r = ask("getrefstring", "(ss)", "builtins", k); return *r ? 1 : failed() ? -1 : 0; }
static void here_seterror(PyThreadState *t, PyObject *c, PyObject *v) { if (c != PyExc_KeyError) wrong("_PyErr_SetObject"); Py_DECREF(ask("keyerror", "(O)", v)); }
static void here_lock(PyInterpreterState *i) { Py_DECREF(ask("lock", "()")); }
static void here_unlock(PyInterpreterState *i) { Py_DECREF(ask("unlock", "()")); }
static uint64_t here_hash(uint64_t k, const void *p, Py_ssize_t n) { for (Py_ssize_t i = 0; i < n; i++) k = k * 257 + ((const unsigned char *)p)[i] + 1; return k; }
static const char *here_table[20];
static int islocked, ismine, ismain;

#define PyUnicode_FromString here_str
#define PyList_New here_newlist
#define PyDict_New here_newdict
#define PyLong_FromLong here_long
#define PyBytes_FromStringAndSize here_bytes
#define PyEval_GetGlobals here_globals
#define _PyEval_EnsureBuiltinsWithModule here_builtins
#define PyObject_GetItem here_getitem
#define PyObject_GetAttr here_getattr
#define PyObject_CallFunction here_callfunction
#define PyObject_CallOneArg here_call
#define PyObject_CallMethodOneArg here_method
#define import_get_module here_lookup
#define PyImport_GetModule here_getmodule
#define import_add_module here_addmodule
#define PyImport_ImportModuleLevelObject here_levelobject
#define PySys_GetAttrString here_sysattr
#define PyList_GetItem here_listitem
#define PyErr_WarnEx here_warn
#define PyDict_SetItem here_setitem
#define PyList_Append here_append
#define PyList_Size here_listsize
#define PyImport_ImportFrozenModuleObject here_frozen
#define PyDict_GetItemRef here_getref
#define PyDict_GetItemStringRef here_getrefstring
#define _PyErr_SetObject here_seterror
#define _PyImport_AcquireLock here_lock
#define _PyImport_ReleaseLock here_unlock
#define _Py_KeyedHash here_hash
#define _PyImport_DynLoadFiletab here_table
#define PyMutex_IsLocked(m) ((m) == &PyInterpreterState_Get()->imports.lock.mutex ? islocked : (wrong("lock"), 0))
#define _PyRecursiveMutex_IsLockedByCurrentThread(m) ((m) == &PyInterpreterState_Get()->imports.lock ? ismine : (wrong("lock"), 0))
#define _Py_IsMainInterpreter(i) ismain
#undef PyDict_Check
#define PyDict_Check(o) NUM("dict?", "()")
#undef PyList_Check
#define PyList_Check(o) NUM("list?", "()")
#include "imw_source.h"
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
#undef PyUnicode_FromString

/* run(which, pending, (filter, import_func, lazy_import_func), (mode, dlopenflags, override_frozen, override_multi), (locked, mine, main), a, b, c, d, text, text2, number, suffixes, source, told): (object or NULL, number or None, exception or None, the fields) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *pending, *a, *b, *c, *d, *suffixes, *out = NULL, *end = NULL; const char *text, *text2; int which; long n; Py_buffer source;
    Fields f = {0};
    if (!PyArg_ParseTuple(args, "iO(OOO)(iiii)(iii)OOOOsslO!y*O", &which, &pending, &f.filter, &f.func, &f.lazy, &f.mode, &f.dlopen, &f.frozen, &f.multi, &islocked, &ismine, &ismain, &a, &b, &c, &d, &text, &text2, &n, &PyTuple_Type, &suffixes, &source, &told)) return NULL;
    f.filter = PTR(f.filter); f.func = PTR(f.func); f.lazy = PTR(f.lazy);
    Py_XINCREF(f.filter); Py_XINCREF(f.func); Py_XINCREF(f.lazy);
    a = PTR(a); b = PTR(b); c = PTR(c); d = PTR(d);
    Py_ssize_t k = PyTuple_GET_SIZE(suffixes);
    for (Py_ssize_t i = 0; i < k; i++) here_table[i] = PyUnicode_AsUTF8(PyTuple_GET_ITEM(suffixes, i));
    here_table[k] = NULL;
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    realfields = fields(&f);
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
#define NUMBER(x) { int r = (x); char b[30]; snprintf(b, sizeof(b), "%d", r); PyObject *e = PyErr_GetRaisedException(); end = PyUnicode_FromString(b); PyErr_SetRaisedException(e); }
    switch (which) {
    case 0: out = PyImport_Import(a); break;
    case 1: out = PyImport_ImportModule(text); break;
    case 2: out = PyImport_ImportModuleNoBlock(text); break;
    case 3: out = PyImport_ImportModuleLevel(text, b, c, d, n); break;
    case 4: out = PyImport_ImportModuleAttr(a, b); break;
    case 5: out = PyImport_ImportModuleAttrString(text, text2); break;
    case 6: out = PyImport_ReloadModule(a); break;
    case 7: out = get_path_importer(t, b, c, a); break;
    case 8: out = PyImport_GetImporter(a); break;
    case 9: NUMBER(PyImport_SetLazyImportsFilter(b)); break;
    case 10: out = PyImport_GetLazyImportsFilter(); break;
    case 11: NUMBER(PyImport_SetLazyImportsMode(n)); break;
    case 12: NUMBER(PyImport_GetLazyImportsMode()); break;
    case 13: NUMBER(_PyImport_GetDLOpenFlags(interp)); break;
    case 14: _PyImport_SetDLOpenFlags(interp, n); break;
    case 15: NUMBER(_PyImport_InitDefaultImportFunc(interp)); break;
    case 16: NUMBER(_PyImport_IsDefaultImportFunc(interp, b)); break;
    case 17: NUMBER(_PyImport_IsDefaultLazyImportFunc(interp, b)); break;
    case 18: out = _imp_lock_held_impl(NULL); break;
    case 19: out = _imp_acquire_lock_impl(NULL); break;
    case 20: out = _imp_release_lock_impl(NULL); break;
    case 21: out = _imp_extension_suffixes_impl(NULL); break;
    case 22: out = _imp_init_frozen_impl(NULL, a); break;
    case 23: out = _imp__override_frozen_modules_for_tests_impl(NULL, n); break;
    case 24: out = _imp__override_multi_interp_extensions_check_impl(NULL, n); break;
    case 25: out = _imp_source_hash_impl(NULL, n, &source); break;
    }
    Fields g = fields(&realfields);
    PyObject *exc = PyErr_GetRaisedException();
    PyBuffer_Release(&source);
    PyObject *r = Py_BuildValue("NNNOOOiiii", out ? out : Py_NewRef(nul), end ? end : Py_NewRef(Py_None), exc ? exc : Py_NewRef(Py_None), OBJ(g.filter), OBJ(g.func), OBJ(g.lazy), g.mode, g.dlopen, g.frozen, g.multi);
    Py_XDECREF(g.filter); Py_XDECREF(g.func); Py_XDECREF(g.lazy);
    return r;
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_imw_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_imw_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
