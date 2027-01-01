/* The C side of difftest/corelibs_imd.py. It includes the source Python/import.c of CPython 3.15.2, in which each function that the tested ones call is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
/* The names that the interpreter exports would be looked up there, not here. */
#define _PyImport_AcquireLock tested__PyImport_AcquireLock
#define _PyImport_ReleaseLock tested__PyImport_ReleaseLock
#define _PyImport_ReInitLock tested__PyImport_ReInitLock
#define _PyImport_InitModules tested__PyImport_InitModules
#define _PyImport_GetModules tested__PyImport_GetModules
#define _PyImport_GetModulesRef tested__PyImport_GetModulesRef
#define _PyImport_ClearModules tested__PyImport_ClearModules
#define PyImport_GetModuleDict tested_PyImport_GetModuleDict
#define _PyImport_SetModule tested__PyImport_SetModule
#define _PyImport_SetModuleString tested__PyImport_SetModuleString
#define _PyImport_InitLazyModules tested__PyImport_InitLazyModules
#define _PyImport_ClearLazyModules tested__PyImport_ClearLazyModules
#define PyImport_GetModule tested_PyImport_GetModule
#define PyImport_AddModuleRef tested_PyImport_AddModuleRef
#define PyImport_AddModuleObject tested_PyImport_AddModuleObject
#define PyImport_AddModule tested_PyImport_AddModule
#include "Python.h"
#include "pycore_audit.h"
#include "pycore_ceval.h"
#include "pycore_critical_section.h"
#include "pycore_dict.h"
#include "pycore_hashtable.h"
#include "pycore_import.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_interpframe.h"
#include "pycore_lazyimportobject.h"
#include "pycore_magic_number.h"
#include "pycore_moduleobject.h"
#include "pycore_namespace.h"
#include "pycore_object.h"
#include "pycore_pyatomic_ft_wrappers.h"
#include "pycore_pyerrors.h"
#include "pycore_pyhash.h"
#include "pycore_pylifecycle.h"
#include "pycore_pymem.h"
#include "pycore_pystate.h"
#include "pycore_setobject.h"
#include "pycore_sysmodule.h"
#include "pycore_time.h"
#include "pycore_unicodeobject.h"
#include "pycore_weakref.h"
#include "marshal.h"
#include "pycore_importdl.h"
#include "pydtrace.h"
#include <stdbool.h>
#include <fcntl.h>
#include <setjmp.h>

static PyObject *nul, *told;
#define _PyInterpreterState_GetConfig(i) (&(i)->config)
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* The fields of the interpreter that the tested functions read and change; Python code runs with the real ones. */
typedef struct { PyObject *modules, *lazy, *pending, *importlib; PyThread_ident_t thread; int header, level, time; } Fields;
static Fields realfields;
static Fields fields(const Fields *new)
{
    PyInterpreterState *i = PyInterpreterState_Get();
    PyConfig *c = (PyConfig *)_PyInterpreterState_GetConfig(i);
    Fields old = {i->imports.modules, i->imports.lazy_modules, i->imports.lazy_pending_submodules, i->imports.importlib, i->imports.lock.thread, i->imports.find_and_load.header, i->imports.find_and_load.import_level, c->import_time};
    i->imports.modules = new->modules; i->imports.lazy_modules = new->lazy; i->imports.lazy_pending_submodules = new->pending; i->imports.importlib = new->importlib;
    i->imports.lock.thread = new->thread; i->imports.find_and_load.header = new->header; i->imports.find_and_load.import_level = new->level; c->import_time = new->time;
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
#define VOID(...) ((void)asknum(ask(__VA_ARGS__)))
static jmp_buf fatal; static char fataltext[300];
_Py_NO_RETURN static void here_fatal(const char *f, const char *t) { snprintf(fataltext, sizeof(fataltext), "%s: %s", f, t); longjmp(fatal, 1); }
static int ison(const char *name) { return NUM(name, "()"); }

static PyObject *here_newdict(void) { return ask("newdict", "()"); }
static PyObject *here_newset(PyObject *o) { return ask("newset", "()"); }
static PyObject *here_str(const char *t) { return ask("str", "(s)", t); }
static PyObject *here_newmodule(PyObject *o) { return ask("newmodule", "(O)", o); }
static PyObject *here_weakref(PyObject *o, PyObject *c) { return ask("weakref", "(O)", o); }
static PyObject *here_target(PyObject *o) { return ask("target", "(O)", o); }
static PyObject *here_encode(PyObject *o, const char *a, const char *b) { return ask("encode", "(Oss)", o, a, b); }
static PyObject *here_method(PyObject *o, PyObject *n, PyObject *a) { return ask("method", "(OOO)", o, n, a); }
static int here_setitem(PyObject *m, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", m, k, v); }
static int here_setitemstring(PyObject *m, const char *k, PyObject *v) { return NUM("setitemstring", "(OsO)", m, k, v); }
static int here_dictpop(PyObject *m, PyObject *k, PyObject **r) { if (r) here_fatal("test", "pop"); return NUM("dictpop", "(OO)", m, k); }
static int here_delitem(PyObject *m, PyObject *k) { return NUM("delitem", "(OO)", m, k); }
static int here_isinitializing(PyObject *o) { return NUM("isinitializing", "(O)", OBJ(o)); }
/* The number for an object that was given: -1 when it is NULL with an exception of this call, which `failed` tells. */
static int failed(void) { return ison("failed?"); }
static int here_getitem(PyObject *m, PyObject *k, PyObject **r) { *r = ask("getitem", "(OO)", m, k); return *r ? 1 : failed() ? -1 : 0; }
static int here_getattr(PyObject *o, PyObject *k, PyObject **r) { *r = ask("getattr", "(OO)", o, k); return *r ? 1 : failed() ? -1 : 0; }
static void here_lock(_PyRecursiveMutex *m) { if (m != &PyInterpreterState_Get()->imports.lock) here_fatal("test", "lock"); VOID("lock", "()"); }
static void here_unlock(_PyRecursiveMutex *m) { if (m != &PyInterpreterState_Get()->imports.lock) here_fatal("test", "lock"); VOID("unlock", "()"); }
static int here_fputs(const char *t, FILE *f) { if (f != stderr) here_fatal("test", "file"); return NUM("fputs", "(s)", t); }
static int here_fprintf(FILE *f, const char *t, ...) { va_list v; va_start(v, t); int w = va_arg(v, int); const char *x = va_arg(v, const char *); va_end(v); if (f != stderr) here_fatal("test", "file"); return NUM("fprintf", "(sis)", t, w, x); }
static int here_ismodule(PyObject *o) { return NUM("ismodule?", "(O)", o); }
static int here_dictexact(PyObject *o) { return ison("dictexact?"); }
static const char *here_bytes(PyObject *o) { static char b[2000]; PyObject *t = ask("bytes?", "(O)", o); snprintf(b, sizeof(b), "%s", PyBytes_AsString(t)); Py_DECREF(t); return b; }
static int here_trim(PyObject *e, PyObject *tb) { VOID("trim", "()"); return 0; }

#define PyDict_New here_newdict
#define PySet_New here_newset
#define PyUnicode_FromString here_str
#define PyModule_NewObject here_newmodule
#define PyWeakref_NewRef here_weakref
#define _PyWeakref_GET_REF here_target
#define PyUnicode_AsEncodedString here_encode
#define PyObject_CallMethodOneArg here_method
#define PyObject_SetItem here_setitem
#define PyMapping_SetItemString here_setitemstring
#define PyDict_Pop here_dictpop
#undef PyMapping_DelItem
#define PyMapping_DelItem here_delitem
#define _PyModuleSpec_IsInitializing here_isinitializing
#define PyMapping_GetOptionalItem here_getitem
#define PyObject_GetOptionalAttr here_getattr
#define _PyRecursiveMutex_Lock here_lock
#define _PyRecursiveMutex_Unlock here_unlock
#undef fputs
#undef fprintf
#define fputs here_fputs
#define fprintf here_fprintf
#undef PyModule_Check
#define PyModule_Check(o) here_ismodule((PyObject *)(o))
#undef PyDict_CheckExact
#define PyDict_CheckExact(o) here_dictexact((PyObject *)(o))
#undef PyBytes_AS_STRING
#define PyBytes_AS_STRING(o) here_bytes(o)
#define PyException_SetTraceback here_trim
#define PyThread_get_thread_ident_ex() 1
#undef Py_FatalError
#define Py_FatalError(t) here_fatal(__func__, t)
#include "Python/import.c"
struct _inittab _PyImport_Inittab[] = {{NULL, NULL}};
const char *_PyImport_DynLoadFiletab[] = {NULL};
const struct _frozen *_PyImport_FrozenBootstrap, *_PyImport_FrozenStdlib, *_PyImport_FrozenTest;
const struct _module_alias *_PyImport_FrozenAliases;
const char *_PySys_ImplCacheTag;
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
#undef PyDict_New
#undef PyUnicode_FromString
#undef Py_FatalError

/* run(which, pending, (modules, lazy_modules, lazy_pending_submodules, importlib), (header, import_level, import_time), name, object, text, fatal, told): (object or NULL, number or text or None, exception or None, modules, lazy_modules, lazy_pending_submodules, header, thread) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *pending, *name, *o; const char *text; int which, isfatal;
    PyObject *volatile out = NULL, *volatile end = NULL;
    Fields f = {0};
    if (!PyArg_ParseTuple(args, "iO(OOOO)(iii)OOsiO", &which, &pending, &f.modules, &f.lazy, &f.pending, &f.importlib, &f.header, &f.level, &f.time, &name, &o, &text, &isfatal, &told)) return NULL;
    f.modules = PTR(f.modules); f.lazy = PTR(f.lazy); f.pending = PTR(f.pending);
    Py_XINCREF(f.modules); Py_XINCREF(f.lazy); Py_XINCREF(f.pending);
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    realfields = fields(&f);
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
#define NUMBER(x) { int r = (x); char b[30]; snprintf(b, sizeof(b), "%d", r); PyObject *e = PyErr_GetRaisedException(); end = PyUnicode_FromString(b); PyErr_SetRaisedException(e); }
    if (setjmp(fatal)) end = PyUnicode_FromString(fataltext);
    else switch (which) {
    case 0: _PyImport_AcquireLock(interp); break;
    case 1: _PyImport_ReleaseLock(interp); break;
    case 2: _PyImport_ReInitLock(interp); break;
    case 3: out = Py_XNewRef(_PyImport_InitModules(interp)); break;
    case 4: out = Py_XNewRef(_PyImport_GetModules(interp)); break;
    case 5: out = _PyImport_GetModulesRef(interp); break;
    case 6: _PyImport_ClearModules(interp); break;
    case 7: out = Py_XNewRef(get_modules_dict(t, isfatal)); break;
    case 8: out = Py_XNewRef(PyImport_GetModuleDict()); break;
    case 9: NUMBER(_PyImport_SetModule(name, o)); break;
    case 10: NUMBER(_PyImport_SetModuleString(text, o)); break;
    case 11: out = import_get_module(t, name); break;
    case 12: out = Py_XNewRef(_PyImport_InitLazyModules(interp)); break;
    case 13: _PyImport_ClearLazyModules(interp); break;
    case 14: out = get_importtime_name(name); break;
    case 15: NUMBER(import_ensure_initialized(interp, o, name)); break;
    case 16: out = PyImport_GetModule(name); break;
    case 17: out = import_add_module_lock_held(o, name); break;
    case 18: out = import_add_module(t, name); break;
    case 19: out = PyImport_AddModuleRef(text); break;
    case 20: out = Py_XNewRef(PyImport_AddModuleObject(name)); break;
    case 21: out = Py_XNewRef(PyImport_AddModule(text)); break;
    case 22: remove_module(t, name); break;
    }
    Fields g = fields(&realfields);
    PyObject *exc = PyErr_GetRaisedException();
    PyObject *r = Py_BuildValue("NNNOOOii", out ? out : Py_NewRef(nul), end ? end : Py_NewRef(Py_None), exc ? exc : Py_NewRef(Py_None), OBJ(g.modules), OBJ(g.lazy), OBJ(g.pending), g.header, (int)g.thread);
    Py_XDECREF(g.modules); Py_XDECREF(g.lazy); Py_XDECREF(g.pending);
    return r;
}
/* swap(modules): another object is interp->imports.modules; the old one */
static PyObject *swap(PyObject *self, PyObject *o) { PyInterpreterState *i = PyInterpreterState_Get(); PyObject *old = i->imports.modules; i->imports.modules = Py_NewRef(o); return old; }
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"swap", swap, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_imd_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_imd_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
