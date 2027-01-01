/* The C side of difftest/corelibs_ibx.py. ibx_source.h has the text of the functions for built-in and extension modules, cut out of Python/import.c of CPython 3.15.2 by the test, with the variable PKGCONTEXT. Each function that they call and that can fail or has an effect is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. The interpreter that they see is a piece of memory of this file. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define _PyImport_ResolveNameWithPackageContext tested_resolve
#define _PyImport_SwapPackageContext tested_swap
#define _PyImport_CheckSubinterpIncompatibleExtensionAllowed tested_allowed
#define PyImport_CreateModuleFromInitfunc tested_from
#include "Python.h"
#include "pycore_global_objects.h"
#include "pycore_global_strings.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_magic_number.h"
#include "pycore_moduleobject.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include <stdbool.h>

static PyObject *nul, *told;
static PyInterpreterState *here;
static PyThreadState *thread;
static int is_main;
static wchar_t *mode;
static PyObject *here_modules;
static int number;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* told(name, arguments, exception) gives (answer, number, exception or None). The exception that was set stays, or this one comes in its place. */
static PyObject *ask(const char *name, const char *format, ...)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e;
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v);
    va_end(v);
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OiO", &a, &number, &e)) { PyErr_Print(); Py_FatalError("told"); }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    return a;
}
static int num(PyObject *o) { int n = number; Py_XDECREF(o); return n; }
#define NUM(...) num(ask(__VA_ARGS__))
/* an address as the test has it: a number */
static void *address(PyObject *o) { void *p = o ? PyLong_AsVoidPtr(o) : NULL; Py_XDECREF(o); return p; }
struct _inittab;
struct extensions_cache_value;
typedef struct _Py_ext_module_loader_info info_t;
#define INFO(i) (i)->name, OBJ((i)->path), OBJ((i)->filename), (i)->newcontext
static int fill(info_t *i, PyObject *t)
{
    if (!t) return -1;
    memset(i, 0, sizeof(*i));
    i->name = PyTuple_GET_ITEM(t, 0); i->path = PyTuple_GET_ITEM(t, 1); i->filename = PTR(PyTuple_GET_ITEM(t, 2));
    i->newcontext = PyTuple_GET_ITEM(t, 3) == Py_None ? NULL : PyLong_AsVoidPtr(PyTuple_GET_ITEM(t, 3));
    return 0;
}
static int here_builtin(info_t *i, PyObject *n) { return fill(i, ask("infobuiltin", "(O)", n)); }
static int here_spec(info_t *i, PyObject *s) { return fill(i, ask("infospec", "(O)", s)); }
static void here_clear(info_t *i) { }
static PyObject *here_find(PyThreadState *t, info_t *i, struct extensions_cache_value **c) { PyObject *m = ask("find", "(OOOz)", INFO(i)); *c = number ? (void *)1 : NULL; return m; }
static void here_delete(PyObject *p, PyObject *n) { NUM("cachedelete", "(OO)", p, n); }
static struct _inittab *here_lookup(const info_t *i) { static struct _inittab e; PyObject *o = ask("entry", "(OOOz)", INFO(i)); if (!number) { Py_XDECREF(o); return NULL; } e.initfunc = address(o); return &e; }
static void here_notfound(PyObject *n) { NUM("notfound", "(O)", n); }
static PyObject *here_addmodule(PyThreadState *t, PyObject *n) { return ask("addmodule", "(O)", n); }
static PyObject *here_run(PyThreadState *t, PyModInitFunction f, info_t *i, PyObject *s, PyObject *m) { return ask("runextension", "(nOOOOOz)", (Py_ssize_t)f, s, m, INFO(i)); }
static PyObject *here_export(PyThreadState *t, PyModExportFunction f, info_t *i, PyObject *s) { return ask("runmodexport", "(nOOOOz)", (Py_ssize_t)f, s, INFO(i)); }
static PyObject *here_dict(PyThreadState *t, bool fatal) { if (!fatal) abort(); return here_modules; }
static PyObject *here_getattr(PyObject *o, PyObject *n) { return ask("getattr", "(OO)", o, n); }
static PyObject *here_getattrs(PyObject *o, const char *n) { return ask("getattrstring", "(Os)", o, n); }
static const char *here_utf8(PyObject *o) { return address(ask("utf8", "(O)", o)); }
static FILE *here_fopen(PyObject *o, const char *m) { return address(ask("fopen", "(Os)", o, m)); }
static int here_fclose(FILE *f) { return NUM("fclose", "(n)", (Py_ssize_t)f); }
static int here_audit(const char *e, const char *f, PyObject *a, PyObject *b, PyObject *c, PyObject *d, PyObject *g) { if (strcmp(e, "import") || strcmp(f, "OOOOO")) abort(); return NUM("audit", "(OOOOO)", a, b, c, d, g); }
static void here_hooks(info_t *i, FILE *f, PyModInitFunction *p, PyModExportFunction *x) { PyObject *t = ask("hooks", "(nOOOz)", (Py_ssize_t)f, INFO(i)); *p = PyLong_AsVoidPtr(PyTuple_GET_ITEM(t, 0)); *x = PyLong_AsVoidPtr(PyTuple_GET_ITEM(t, 1)); Py_DECREF(t); }
static int here_exec(PyObject *m) { return NUM("exec", "(O)", m); }
static void *here_state(PyObject *m) { return NUM("state", "(O)", m) ? m : NULL; }
static int here_add(PyObject *m, const char *n, PyObject *v) { return NUM("add", "(OsO)", m, n, OBJ(v)); }
static int here_addint(PyObject *m, const char *n, long v) { return NUM("addint", "(Osl)", m, n, v); }
static PyObject *here_wide(const wchar_t *t, Py_ssize_t n) { if (n != -1) abort(); return ask("fromwide", "(u)", t); }
static PyObject *here_format(PyObject *c, const char *f, ...) { va_list v; va_start(v, f); void *o = strchr(f, '%') ? va_arg(v, void *) : NULL; va_end(v); if (!o) NUM("error", "(Os)", c, f); else if (strstr(f, "%T")) NUM("format", "(OsO)", c, f, (PyObject *)o); else NUM("format", "(Osy)", c, f, (const char *)o); return NULL; }
static void here_bad(const char *file, int line) { NUM("badcall", "(i)", line); }
#undef PyErr_BadInternalCall
#define PyErr_BadInternalCall() here_bad(__FILE__, __LINE__)
#define _Py_ext_module_loader_info_init_for_builtin here_builtin
#define _Py_ext_module_loader_info_init_from_spec here_spec
#define _Py_ext_module_loader_info_clear here_clear
#define import_find_extension here_find
#define _extensions_cache_delete here_delete
#define lookup_inittab_entry here_lookup
#define _PyErr_SetModuleNotFoundError here_notfound
#define import_add_module here_addmodule
#define import_run_extension here_run
#define import_run_modexport here_export
#define get_modules_dict here_dict
#define PyObject_GetAttr here_getattr
#define PyObject_GetAttrString here_getattrs
#define PyUnicode_AsUTF8 here_utf8
#define Py_fopen here_fopen
#define fclose here_fclose
#define PySys_Audit here_audit
#define _PyImport_GetModuleExportHooks here_hooks
#define PyModule_Exec here_exec
#define PyModule_GetState here_state
#define PyModule_Add here_add
#define PyModule_AddIntConstant here_addint
#define PyUnicode_FromWideChar here_wide
#define PyErr_Format here_format
#define assert_singlephase(c)
#define _PyThreadState_GET() thread
#define _PyErr_Occurred(t) PyErr_Occurred()
#define _PyInterpreterState_GET() here
#define _Py_IsMainInterpreter(i) is_main
#define _PyInterpreterState_HasFeature(i, f) (((i)->feature_flags & (f)) != 0)
static PyConfig config;
#define _Py_GetConfig() (&config)
#define OVERRIDE_MULTI_INTERP_EXTENSIONS_CHECK(interp) (interp)->imports.override_multi_interp_extensions_check
#include "ibx_source.h"
#undef _PyThreadState_GET
#undef _PyInterpreterState_GET
#undef PyModule_AddIntConstant
#undef PyModule_Add

/* run(which, pending exception, a, b, c, function, (main, flags, own_gil, override), mode, context or None, told): (answer or NULL, number, exception or None, context) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *exc, *a, *b, *c, *x, *wide, *out = NULL; int which, gil, over; unsigned long flags; Py_ssize_t f, rc = 0;
    if (!PyArg_ParseTuple(args, "iOOOOn(pkii)OOOO", &which, &exc, &a, &b, &c, &f, &is_main, &flags, &gil, &over, &wide, &x, &here_modules, &told)) return NULL;
    a = PTR(a); b = PTR(b); c = PTR(c);
    here->feature_flags = flags; here->ceval.own_gil = gil; here->imports.override_multi_interp_extensions_check = over;
    config.check_hash_pycs_mode = mode = PyUnicode_AsWideCharString(wide, NULL);
    PKGCONTEXT = x == Py_None ? NULL : PyLong_AsVoidPtr(x);
    if (exc != Py_None) PyErr_SetRaisedException(Py_NewRef(exc));
    switch (which) {
    case 0: rc = is_interpreter_isolated(here); break;
    case 1: rc = (Py_ssize_t)tested_resolve((const char *)f); break;
    case 2: rc = (Py_ssize_t)tested_swap((const char *)f); break;
    case 3: rc = exec_builtin_or_dynamic(a); break;
    case 4: rc = check_multi_interp_extensions(here); break;
    case 5: rc = tested_allowed((const char *)f); break;
    case 6: out = create_builtin(thread, a, b, (PyModInitFunction)f); break;
    case 7: out = tested_from(a, (PyModInitFunction)f); break;
    case 8: out = _imp_create_builtin(b, a); break;
    case 9: out = _imp_create_dynamic_impl(b, a, c); break;
    case 10: rc = _imp_exec_dynamic_impl(b, a); break;
    case 11: rc = _imp_exec_builtin_impl(b, a); break;
    case 12: rc = imp_module_exec(a); break;
    }
    PyObject *e = PyErr_GetRaisedException();
    PyMem_Free(mode);
    return Py_BuildValue("NnNn", out ? out : Py_NewRef(nul), rc, e ? e : Py_NewRef(Py_None), (Py_ssize_t)PKGCONTEXT);
}
/* definition(address of a PyModuleDef): (name, doc, size, names of the methods, slots as (number, value or 0 for a pointer that is none of 1, 2)) */
static PyObject *definition(PyObject *self, PyObject *o)
{
    PyModuleDef *d = PyLong_AsVoidPtr(o);
    PyObject *m = PyList_New(0), *s = PyList_New(0);
    for (PyMethodDef *p = d->m_methods; p->ml_name; p++) PyList_Append(m, PyUnicode_FromString(p->ml_name));
    for (PyModuleDef_Slot *p = d->m_slots; p->slot; p++) PyList_Append(s, Py_BuildValue("(in)", p->slot, (Py_ssize_t)p->value < 16 ? (Py_ssize_t)p->value : 0));
    return Py_BuildValue("ssnNN", d->m_name, d->m_doc, d->m_size, m, s);
}
/* The init functions of two extension modules m: one makes the module itself, with the name m alone, the other gives its definition */
static struct PyModuleDef single = {PyModuleDef_HEAD_INIT, "m", NULL, -1, NULL};
static PyObject *init_single(void) { return PyModule_Create(&single); }
static PyModuleDef_Slot no_slots[] = {{Py_mod_gil, Py_MOD_GIL_NOT_USED}, {0, NULL}};
static struct PyModuleDef multi = {PyModuleDef_HEAD_INIT, "m", NULL, 0, NULL, no_slots};
static PyObject *init_multi(void) { return PyModuleDef_Init(&multi); }
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"definition", definition, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ibx_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ibx_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    here = calloc(1, sizeof(*here)); thread = calloc(1, sizeof(_PyThreadStateImpl));
    thread->interp = here;
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    PyModule_AddIntConstant(m, "exec_slot", Py_mod_exec); PyModule_AddIntConstant(m, "abi_slot", Py_mod_abi); PyModule_AddIntConstant(m, "interpreters_slot", Py_mod_multiple_interpreters); PyModule_AddIntConstant(m, "gil_slot", Py_mod_gil);
    PyModule_AddObject(m, "init_single", PyLong_FromVoidPtr(init_single)); PyModule_AddObject(m, "init_multi", PyLong_FromVoidPtr(init_multi));
    PyModule_AddIntConstant(m, "main_obmalloc", Py_RTFLAGS_USE_MAIN_OBMALLOC); PyModule_AddIntConstant(m, "multi_interp", Py_RTFLAGS_MULTI_INTERP_EXTENSIONS);
    return m;
}
