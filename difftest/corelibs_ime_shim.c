/* The C side of difftest/corelibs_ime.py. ime_source.h has the text of the tested functions and of the types of frozen modules, cut out of Python/import.c of CPython 3.15.2 by the test. Each function that they call is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "ime_names.h"
#include "Python.h"
#include "pycore_code.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_magic_number.h"
#include "pycore_object.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_unicodeobject.h"
#include <setjmp.h>
#include <stdbool.h>

static PyObject *nul, *told;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* ask(name, format, ...): told(name, arguments) gives (answer, exception or None). The exception that was set stays, or this one comes in its place. */
static PyObject *asked(const char *name, PyObject *args)
{
    PyObject *old = PyErr_GetRaisedException(), *a, *e;
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OO", &a, &e)) { PyErr_Print(); Py_FatalError("told"); }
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
static long asknum(PyObject *o) { PyObject *e = PyErr_GetRaisedException(); long r = PyLong_AsLong(o); Py_DECREF(o); PyErr_SetRaisedException(e); return r; }
#define NUM(...) asknum(ask(__VA_ARGS__))
static void wrong(const char *t) { fprintf(stderr, "%s\n", t); abort(); }
/* A borrowed reference; the test keeps the object. */
static PyObject *lent(PyObject *o) { Py_XDECREF(o); return o; }
static jmp_buf fatal;
static char fataltext[200];
static void here_fatal(const char *f, const char *t) { snprintf(fataltext, sizeof(fataltext), "%s: %s", f, t); longjmp(fatal, 1); }
static PyObject *importlib;
static int hasinterp;

static PyObject *here_str(const char *t) { return ask("str", "(y)", t); }
static PyObject *here_intern(const char *t) { return ask("intern", "(y)", t); }
static PyObject *here_decode(const char *t) { return ask("decodefs", "(y)", t); }
static PyObject *here_newlist(Py_ssize_t n) { if (n) wrong("PyList_New"); return ask("newlist", "()"); }
static PyObject *here_addmodule(PyThreadState *t, PyObject *n) { return ask("addmodule", "(O)", n); }
static PyObject *here_lookup(PyThreadState *t, PyObject *n) { return ask("lookup", "(O)", n); }
static PyObject *here_getattr(PyObject *o, const char *n) { return ask("getattr", "(Oy)", o, n); }
static PyObject *here_methodone(PyObject *o, PyObject *n, PyObject *a) { return ask("methodone", "(OOO)", o, n, a); }
static PyObject *here_methodobjs(PyObject *o, PyObject *n, ...)
{
    PyObject *old = PyErr_GetRaisedException(), *l = PyList_New(0), *a;
    PyList_Append(l, o); PyList_Append(l, n);
    va_list v; va_start(v, n);
    while ((a = va_arg(v, PyObject *))) PyList_Append(l, a);
    va_end(v);
    PyObject *args = PyList_AsTuple(l);
    Py_DECREF(l);
    PyErr_SetRaisedException(old);
    return asked("methodobjs", args);
}
static PyObject *here_methodformat(PyObject *o, const char *n, const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *a = va_arg(v, PyObject *);
    va_end(v);
    if (strcmp(f, "O")) wrong("PyObject_CallMethod");
    return ask("methodformat", "(OyyO)", o, n, f, a);
}
static PyObject *here_eval(PyObject *c, PyObject *g, PyObject *l) { return ask("eval", "(OOO)", c, g, l); }
/* One reference more stays: PyImport_ImportFrozenModuleObject() gives one back when __path__ cannot be made. */
static PyObject *here_dict(PyObject *m) { return ask("dict", "(O)", m); }
static PyObject *here_builtins(void) { return lent(ask("builtins", "()")); }
static int here_contains(PyObject *d, PyObject *k) { return NUM("contains", "(OO)", d, k); }
static int here_setitem(PyObject *d, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", d, k, OBJ(v)); }
static int here_setitemstring(PyObject *d, const char *k, PyObject *v) { return NUM("setitemstring", "(OyO)", d, k, v); }
static void here_remove(PyThreadState *t, PyObject *n) { NUM("remove", "(O)", n); }
static PyObject *here_format(PyThreadState *t, PyObject *c, const char *f, PyObject *o) { if (c != PyExc_ImportError) wrong("_PyErr_Format"); NUM("format", "(sO)", f, o); return NULL; }
#define PyUnicode_FromString here_str
#define PyUnicode_InternFromString here_intern
#define PyUnicode_DecodeFSDefault here_decode
#define PyList_New here_newlist
#define import_add_module here_addmodule
#define import_get_module here_lookup
#define PyObject_GetAttrString here_getattr
#define PyObject_CallMethodOneArg here_methodone
#define PyObject_CallMethodObjArgs here_methodobjs
#define PyObject_CallMethod here_methodformat
#define PyEval_EvalCode here_eval
#define PyModule_GetDict here_dict
#define PyEval_GetBuiltins here_builtins
#define PyDict_Contains here_contains
#define PyDict_SetItem here_setitem
#define PyDict_SetItemString here_setitemstring
#define remove_module here_remove
#define _PyErr_Format here_format
#undef Py_FatalError
#define Py_FatalError(t) here_fatal(__func__ + (strncmp(__func__, "tested_", 7) ? 0 : 7), t)
#undef IMPORTLIB
#define IMPORTLIB(interp) importlib
#define find_frozen here_find
#define set_frozen_error here_frozenerror
#define unmarshal_frozen_code here_unmarshal
#include "ime_types.h"
static int status, ispackage;
static const char *origname;
static PyObject *therest;
static frozen_status here_find(PyObject *n, struct frozen_info *info)
{
    static const frozen_status all[] = {FROZEN_OKAY, FROZEN_BAD_NAME, FROZEN_NOT_FOUND, FROZEN_DISABLED, FROZEN_EXCLUDED, FROZEN_INVALID};
    NUM("find", "(O)", n);
    memset(info, 0, sizeof(*info));
    info->nameobj = therest; info->is_package = ispackage; info->origname = origname;
    return all[status];
}
static void here_frozenerror(frozen_status s, PyObject *n)
{
    NUM("frozenerror", "(sO)", s == FROZEN_OKAY ? "okay" : s == FROZEN_BAD_NAME ? "badName" : s == FROZEN_NOT_FOUND ? "notFound" : s == FROZEN_DISABLED ? "disabled" : s == FROZEN_EXCLUDED ? "excluded" : "invalid", n);
}
static PyObject *here_unmarshal(PyInterpreterState *i, struct frozen_info *info) { return ask("unmarshal", "(O)", info->nameobj); }
static inline PyInterpreterState *here_interp(void) { return hasinterp ? _PyInterpreterState_GET() : NULL; }
#define _PyInterpreterState_GET here_interp
#include "ime_source.h"
#undef _PyInterpreterState_GET
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
#undef PyUnicode_FromString

/* run(which, pending, name, code, pathname or NULL, cpathname or NULL, text, text or None, text or None, (interpreter, status, is_package), origname or None, importlib, the rest of info, told): (object or NULL, number or text or None, exception or None) */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *pending, *a, *co, *p, *cp; PyObject *volatile out = NULL, *volatile end = NULL; PyObject *ob, *oc, *on; const char *text, *path, *cpath; int which;
    if (!PyArg_ParseTuple(args, "iOOOOOyOO(iii)OOOO", &which, &pending, &a, &co, &p, &cp, &text, &ob, &oc, &hasinterp, &status, &ispackage, &on, &importlib, &therest, &told)) return NULL;
#define TEXT(x) ((x) == Py_None ? NULL : PyBytes_AsString(x))
    path = TEXT(ob); cpath = TEXT(oc); origname = TEXT(on);
    p = PTR(p); cp = PTR(cp);
    PyThreadState *t = PyThreadState_Get();
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
#define NUMBER(x) { int r = (x); char b[30]; snprintf(b, sizeof(b), "%d", r); PyObject *e = PyErr_GetRaisedException(); end = PyUnicode_FromString(b); PyErr_SetRaisedException(e); }
    if (setjmp(fatal)) { PyObject *e = PyErr_GetRaisedException(); end = PyUnicode_FromString(fataltext); PyErr_SetRaisedException(e); }
    else switch (which) {
    case 0: out = module_dict_for_exec(t, a); break;
    case 1: out = exec_code_in_module(t, a, p, co); break;
    case 2: out = PyImport_ExecCodeModuleObject(a, co, p, cp); break;
    case 3: out = PyImport_ExecCodeModuleWithPathnames(text, co, path, cpath); break;
    case 4: out = PyImport_ExecCodeModule(text, co); break;
    case 5: out = PyImport_ExecCodeModuleEx(text, co, path); break;
    case 6: NUMBER(PyImport_ImportFrozenModuleObject(a)); break;
    case 7: NUMBER(PyImport_ImportFrozenModule(text)); break;
    case 8: out = _PyImport_GetImportlibLoader(t->interp, text); break;
    case 9: out = _PyImport_GetImportlibExternalLoader(t->interp, text); break;
    case 10: out = _PyImport_BlessMyLoader(t->interp, a); break;
    case 11: out = _PyImport_ImportlibModuleRepr(t->interp, a); break;
    }
    PyObject *exc = PyErr_GetRaisedException();
    return Py_BuildValue("NNN", out ? out : Py_NewRef(nul), end ? end : Py_NewRef(Py_None), exc ? exc : Py_NewRef(Py_None));
}
/* update(code, old, new): update_code_filenames() */
static PyObject *update(PyObject *self, PyObject *args)
{
    PyObject *co, *old, *new;
    if (!PyArg_ParseTuple(args, "O!UU", &PyCode_Type, &co, &old, &new)) return NULL;
    update_code_filenames((PyCodeObject *)co, old, new);
    Py_RETURN_NONE;
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"update", update, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ime_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ime_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
