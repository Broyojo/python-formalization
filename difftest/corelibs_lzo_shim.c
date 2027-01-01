/* The C side of difftest/corelibs_lzo.py. It includes Objects/lazyimportobject.c of CPython 3.15.2 as it is, under another name for the type, with stand-ins for the functions that it calls: each tells the test its name and its arguments, and the test says what it answers and which exception it sets. There is one exception. A text is made by the real functions, and then the test says whether it is made. The sets, PyUnicode_Compare(), PyModule_Check(), PyDict_CheckExact() and the fields of a type and of an exception are the real ones. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define PyLazyImport_Type tested_Type
#define _PyLazyImport_New tested_new
#define _PyEval_LazyImportFrom tested_lazyfrom
#define _PyLazyImport_IsResolving tested_isresolving
#define _PyImport_LoadLazyImportTstate tested_load
#define _PyLazyImport_LoadChild tested_child
#define _PyLazyImport_IsActive tested_isactive
#define _PyLazyImport_Reify tested_reify
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_dict.h"
#include "pycore_gc.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_interpframe.h"
#include "pycore_lazyimportobject.h"
#include "pycore_long.h"
#include "pycore_moduleobject.h"
#include "pycore_pyatomic_ft_wrappers.h"
#include "pycore_pyerrors.h"
#include "pycore_traceback.h"
#include "pycore_tstate.h"
#include <stdarg.h>

static PyObject *nul, *told, *the_exc, *the_modules, *the_globals, *standard, *frame_code;
static int frame_lasti;
static Py_ssize_t number;
static _PyThreadStateImpl *thread;
static PyInterpreterState *here;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* told(name, arguments, exception) gives (object, number, exception) */
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *o, *e, *t = args ? PyObject_CallFunction(told, "sNO", name, args, OBJ(the_exc)) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OnO", &o, &number, &e)) { PyErr_Print(); Py_FatalError("told"); }
    o = PTR(o); Py_XINCREF(o); Py_INCREF(e);
    the_exc = PTR(e);
    Py_DECREF(t);
    return o;
}
static Py_ssize_t num(PyObject *o) { Py_ssize_t n = number; Py_XDECREF(o); return n; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
static int got(PyObject *o, PyObject **p) { *p = o; return (int)number; }
/* the numbers of the lazy imports */
#define MANY 4096
static PyObject *objs[MANY]; static int count;
static Py_ssize_t id_of(PyObject *o) { for (int i = 0; i < count; i++) if (objs[i] == o) return i; return -1; }
static PyObject *here_new(PyTypeObject *t) { if (!NUM("new", "()") || count == MANY) return NULL; PyObject *o = _PyObject_GC_New(t); objs[count++] = Py_NewRef(o); return o; }
static PyObject *made(PyObject *o) { if (!o) { PyErr_Print(); Py_FatalError("text"); } return NUM("str", "(O)", o) ? o : NULL; }
static PyObject *here_format(const char *f, ...) { va_list v; va_start(v, f); PyObject *o = PyUnicode_FromFormatV(f, v); va_end(v); return made(o); }
static PyObject *here_substring(PyObject *o, Py_ssize_t a, Py_ssize_t b) { return made(PyUnicode_Substring(o, a, b)); }
static Py_ssize_t here_find(PyObject *o, Py_UCS4 c, Py_ssize_t a, Py_ssize_t b, int d) { if (c != '.') abort(); return NUM("find", "(O)", o) ? PyUnicode_FindChar(o, c, a, b, d) : -2; }
static const char *here_utf8(PyObject *o) { return NUM("utf8", "(O)", o) ? PyUnicode_AsUTF8(o) : NULL; }
static int here_enter(const char *t) { return NUM("enter", "(s)", t) ? 0 : -1; }
static int here_entert(PyThreadState *s, const char *t) { return here_enter(t); }
static void here_leave(void) { NUM("leave", "()"); }
static void here_leavet(PyThreadState *s) { here_leave(); }
static PyObject *here_newset(PyObject *o) { if (o) abort(); return NUM("newset", "()") ? PySet_New(NULL) : NULL; }
static int here_setadd(PyObject *s, PyObject *o) { return NUM("setadd", "(n)", id_of(o)) ? PySet_Add(s, o) : -1; }
static int here_setdiscard(PyObject *s, PyObject *o) { return NUM("discard", "(n)", id_of(o)) ? PySet_Discard(s, o) : -1; }
static PyObject *here_pack(Py_ssize_t n, PyObject *a) { if (n != 1) abort(); return NUM("tuple", "(O)", a) ? PyTuple_Pack(1, a) : NULL; }
static Py_ssize_t here_tail(PyObject *o, PyObject *t, Py_ssize_t a, Py_ssize_t b, int d) { return NUM("tail", "(O)", o) ? PyUnicode_Tailmatch(o, t, a, b, d) : -1; }
static PyObject *here_generic(PyObject *o, PyObject *n, PyObject *d, int s) { if (d || s != 1) abort(); return ASK("generic", "(OO)", o, n); }
static PyObject *here_import(PyThreadState *t, PyObject *f, PyObject *g, PyObject *l, PyObject *n, PyObject *fl, PyObject *level) { if (g != l || PyLong_AsLong(level)) abort(); return ASK("import", "(OOOO)", f, g, n, fl); }
static PyObject *here_importfrom(PyThreadState *t, PyObject *o, PyObject *n) { return ASK("importfrom", "(OO)", o, n); }
static PyObject *here_callone(PyObject *c, PyObject *m) { if (c != PyExc_ImportError) abort(); return ASK("importerror", "(O)", m); }
static int here_item(PyObject *d, PyObject *k, PyObject **v) { return got(ASK("item", "(OO)", d, k), v); }
static int here_dictitem(PyObject *d, PyObject *k, PyObject **v) { return got(ASK("dictitem", "(OO)", d, k), v); }
static int here_attr(PyObject *d, PyObject *k, PyObject **v) { return got(ASK("attr", "(OO)", d, k), v); }
static int here_isinit(PyObject *o) { return NUM("isinitializing", "(O)", OBJ(o)); }
static int here_contains(PyObject *d, PyObject *k) { return NUM("contains", "(OO)", d, k); }
static int here_seq(PyObject *d, PyObject *k) { return NUM("notescontain", "(OO)", d, k); }
static int here_clearsub(PyThreadState *t, PyObject *n, int b) { if (b) abort(); return NUM("clearsub", "(O)", n); }
static int here_discardlazy(PyInterpreterState *i, PyObject *n) { return NUM("discardlazy", "(O)", n); }
static int here_replaceif(PyObject *d, PyObject *k, PyObject *a, PyObject *b) { return NUM("replaceif", "(OOOO)", d, k, a, b); }
static int here_setitem(PyObject *d, PyObject *k, PyObject *v) { return NUM("setitem", "(OOO)", d, k, v); }
static void here_error(PyObject *c, const char *t) { NUM("error", "(Os)", c, t); }
static PyObject *here_errorf(PyObject *c, const char *f, PyObject *a, PyObject *b)
{
    PyObject *q = ASK("repr", "(O)", a), *w = PyObject_Repr(b), *g, *t;
    if (!q) return NULL;
    /* the same format, with the repr of the first one in its place */
    if (strncmp(f, "cannot access attribute %R", 26)) abort();
    g = PyUnicode_FromFormat("cannot access attribute %U%s", q, f + 26);
    t = PyUnicode_Replace(g, PyUnicode_FromString("%R"), w, 1);
    NUM("error", "(OO)", c, t);
    return NULL;
}
static PyObject *here_cycle(PyObject *c, PyObject *m, PyObject *n, PyObject *p) { if (c != PyExc_ImportCycleError || p) abort(); NUM("cycle", "(OO)", m, n); return NULL; }
static int here_note(PyObject *e, PyObject *t) { NUM("note", "(OO)", e, t); return 0; }
static void here_traceback(const char *a, const char *b, int l) { NUM("traceback", "(ssi)", a, b, l); }
static void here_setcause(PyObject *e, PyObject *c) { NUM("setcause", "(OO)", e, OBJ(c)); }
static PyObject *here_raised(void) { PyObject *e = the_exc; the_exc = NULL; return e; }
static int here_line(PyCodeObject *c, int i) { return c->co_firstlineno + i; }

#undef PyObject_GC_New
#define PyObject_GC_New(T, t) ((T *)here_new(t))
#undef _PyObject_GC_TRACK
#define _PyObject_GC_TRACK(o) (void)(o)
#undef _PyObject_GC_UNTRACK
#define _PyObject_GC_UNTRACK(o) (void)(o)
#undef PyThreadState_GET
#define PyThreadState_GET() (&thread->base)
#define _PyFrame_GetCode(f) frame_code
#undef _PyInterpreterFrame_LASTI
#define _PyInterpreterFrame_LASTI(f) frame_lasti
#define PyErr_Occurred() the_exc
#define PyErr_Clear() (void)(the_exc = NULL)
#define PyErr_ExceptionMatches(c) (the_exc && PyErr_GivenExceptionMatches(the_exc, c))
#define _PyErr_GetRaisedException(t) here_raised()
#define _PyErr_SetRaisedException(t, e) (void)(the_exc = (e))
#define _PyImport_GetModules(i) the_modules
#define PyEval_GetGlobals() the_globals
#define _PyImport_IsDefaultImportFunc(i, f) ((f) == standard)
#define PyUnicode_FromFormat here_format
#define PyUnicode_Substring here_substring
#define PyUnicode_FindChar here_find
#define PyUnicode_AsUTF8 here_utf8
#define _Py_EnterRecursiveCall here_enter
#define _Py_EnterRecursiveCallTstate here_entert
#define _Py_LeaveRecursiveCall here_leave
#define _Py_LeaveRecursiveCallTstate here_leavet
#define PySet_New here_newset
#define PySet_Add here_setadd
#define PySet_Discard here_setdiscard
#define PyTuple_Pack here_pack
#define PyUnicode_Tailmatch here_tail
#define _PyObject_GenericGetAttrWithDict here_generic
#define _PyEval_ImportNameWithImport here_import
#define _PyEval_ImportFrom here_importfrom
#define PyObject_CallOneArg here_callone
#define PyMapping_GetOptionalItem here_item
#define PyDict_GetItemRef here_dictitem
#define PyObject_GetOptionalAttr here_attr
#define _PyModuleSpec_IsInitializing here_isinit
#define PyDict_Contains here_contains
#define PySequence_Contains here_seq
#define _PyImport_ClearLazySubmodule here_clearsub
#define _PyImport_DiscardLazyModule here_discardlazy
#define _PyDict_ReplaceItemIf here_replaceif
#define PyObject_SetItem here_setitem
#define PyErr_SetString here_error
#define PyErr_Format here_errorf
#define PyErr_SetImportErrorSubclass here_cycle
#define _PyException_AddNote here_note
#define _PyTraceback_Add here_traceback
#define PyException_SetCause here_setcause
#define PyCode_Addr2Line here_line
#include "Objects/lazyimportobject.c"
#undef PyUnicode_FromFormat
#undef PyErr_Occurred
#undef PySet_New
#undef PySet_Add

/* put(builtins, from, attr, code or NULL, offset): a lazy import with these fields, and its number */
static PyObject *put(PyObject *self, PyObject *args)
{
    PyObject *b, *f, *a, *c; int i;
    if (!PyArg_ParseTuple(args, "OOOOi", &b, &f, &a, &c, &i)) return NULL;
    PyLazyImportObject *m = (PyLazyImportObject *)_PyObject_GC_New(&tested_Type);
    m->lz_builtins = Py_XNewRef(PTR(b)); m->lz_from = Py_NewRef(f); m->lz_attr = Py_XNewRef(PTR(a)); m->lz_code = (PyCodeObject *)Py_XNewRef(PTR(c)); m->lz_instr_offset = i; m->lz_active = 0;
    objs[count++] = Py_NewRef(m);
    return (PyObject *)m;
}
static PyObject *reset(PyObject *self, PyObject *args) { while (count) Py_CLEAR(objs[--count]); Py_RETURN_NONE; }
static PyObject *fields(PyObject *self, PyObject *o)
{
    if (!Py_IS_TYPE(o, &tested_Type)) Py_RETURN_NONE;
    PyLazyImportObject *m = (PyLazyImportObject *)o;
    return Py_BuildValue("(nOOOOii)", id_of(o), OBJ(m->lz_builtins), m->lz_from, OBJ(m->lz_attr), OBJ(m->lz_code), m->lz_instr_offset, m->lz_active);
}
/* run(function, lazy import, a, b, c, d, number, (sys.modules, globals, default import, builtins of the interpreter, code of the frame, offset), set of the thread or NULL, exception, told): (answer, *imported_module or number, exception, set, has_lazy_submodules) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, n; PyObject *z, *a, *b, *c, *d, *e, *s, *out = NULL, *more = NULL, *fc, *ib, *set;
    if (!PyArg_ParseTuple(args, "iOOOOOi(OOOOOi)OOO", &which, &z, &a, &b, &c, &d, &n, &the_modules, &the_globals, &standard, &ib, &fc, &frame_lasti, &s, &e, &told)) return NULL;
    the_exc = PTR(e); the_modules = PTR(the_modules); the_globals = PTR(the_globals); frame_code = PTR(fc); here->builtins = ib;
    here->imports.has_lazy_submodules = 0;
    thread->lazy_imports = NULL;
    if (s != nul) { thread->lazy_imports = PySet_New(NULL); for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(s); i++) PySet_Add(thread->lazy_imports, PyTuple_GET_ITEM(s, i)); }
    PyThreadState *t = &thread->base; _PyInterpreterFrame *f = frame_code ? (_PyInterpreterFrame *)8 : NULL;
    PyLazyImportObject *m = (PyLazyImportObject *)z;
    a = PTR(a); b = PTR(b); c = PTR(c); d = PTR(d);
#define RC(x) { int rc = (x); more = PyLong_FromLong(rc); break; }
    switch (which) {
    case 0: out = tested_new(f, a, b, c); break;
    case 1: out = lazy_import_get_loaded_attr(t, a, b); break;
    case 2: out = tested_lazyfrom(t, f, z, a); break;
    case 3: out = lazy_import_path(m); break;
    case 4: out = lazy_import_name(m); break;
    case 5: out = lazy_import_repr(z); break;
    case 6: out = lazy_import_getattro(z, a); break;
    case 7: RC(tested_isresolving(t, z))
    case 8: m->lz_active = n; RC(tested_isactive(z))
    case 9: out = lazy_import_resolve_result(t, Py_XNewRef(a)); break;
    case 10: out = lazy_import_replay_from(t, a, m); break;
    case 11: lazy_import_add_exception_cause(t, m); break;
    case 12: { PyObject *k = NULL; out = lazy_import_resolve_impl(t, z, n ? &k : NULL); more = k ? k : Py_NewRef(nul); break; }
    case 13: out = tested_load(t, z); break;
    case 14: out = lazy_import_resolve(z, a); break;
    case 15: out = tested_child(t, z, a); break;
    case 16: RC(lazy_import_replace_child(t, z, a, b, c, d))
    case 17: out = tested_reify(t, z, a, b); break;
    }
    set = thread->lazy_imports ? thread->lazy_imports : Py_NewRef(nul);
    return Py_BuildValue("(NNONi)", out ? out : Py_NewRef(nul), more ? more : Py_NewRef(Py_None), OBJ(the_exc), set, here->imports.has_lazy_submodules);
}
static PyObject *number_of(PyObject *self, PyObject *o) { return PyLong_FromSsize_t(id_of(o)); }
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {"put", put, METH_VARARGS}, {"reset", reset, METH_NOARGS}, {"fields", fields, METH_O}, {"number", number_of, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_lzo_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_lzo_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    here = calloc(1, sizeof(*here)); thread = calloc(1, sizeof(_PyThreadStateImpl));
    thread->base.interp = here;
    /* repr() of the tested type must not reach the stand-ins */
    tested_Type.tp_repr = PyBaseObject_Type.tp_repr; tested_Type.tp_getattro = PyObject_GenericGetAttr;
    if (PyType_Ready(&tested_Type) < 0) return NULL;
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
