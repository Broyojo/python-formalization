/* The C side of difftest/corelibs_pex.py. pex_source.h has the text of Python/pythonrun.c of CPython 3.15.2 from parse_exit_code() to PyErr_DisplayException(), cut out by the test as it is. Here the functions that it calls are stand-ins: each tells the test its name and its arguments, and the test says what it answers and which exception it sets; what cannot fail is told only. The checks of types, the fields of an exception, PyLong_AsLongLong(), and the set with its addresses are the real ones. real_print() and real_display() call the functions of python3 itself. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_fileutils.h"
#include "pycore_initconfig.h"
#include "pycore_interp.h"
#include "pycore_pyatomic_ft_wrappers.h"
#include "pycore_pyerrors.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include "pycore_sysmodule.h"
#include "pycore_traceback.h"
#include "pycore_unicodeobject.h"
#include <setjmp.h>
#include <stdarg.h>
#include <stdbool.h>

/* real_print(exception, set_sys_last_vars): PyErr_PrintEx() of python3; the number below 0 stands for PyErr_Print() */
static PyObject *real_print(PyObject *self, PyObject *args)
{
    PyObject *e; int n;
    if (!PyArg_ParseTuple(args, "Oi", &e, &n)) return NULL;
    PyErr_SetRaisedException(Py_NewRef(e));
    if (n < 0) PyErr_Print(); else PyErr_PrintEx(n);
    return PyBool_FromLong(PyErr_Occurred() == NULL);
}
/* real_display(unused, value, traceback): PyErr_Display(), and PyErr_DisplayException() for a traceback of 0 */
static PyObject *real_display(PyObject *self, PyObject *args)
{
    PyObject *v, *tb, *un;
    if (!PyArg_ParseTuple(args, "OOO", &un, &v, &tb)) return NULL;
    if (PyLong_Check(tb)) PyErr_DisplayException(v); else PyErr_Display(un, v, tb);
    return PyBool_FromLong(PyErr_Occurred() == NULL);
}

static PyObject *nul, *told, *the_exc, *overflow;
static Py_ssize_t number;
static PyConfig config;
static PyThreadState fake;
static int exit_code, interrupted;
static jmp_buf out_of_it;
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
static int num(PyObject *o) { Py_XDECREF(o); return (int)number; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
/* -1 for a failure and else 0 */
#define TRY(...) (NUM(__VA_ARGS__) ? 0 : -1)
static int got(PyObject *o, PyObject **p) { *p = o; return (int)number; }
static int here_writes(const char *t, PyObject *f) { return TRY("writestring", "(sO)", t, f); }
static int here_writeo(PyObject *v, PyObject *f, int flag) { if (flag != Py_PRINT_RAW) abort(); return TRY("write", "(OO)", v, f); }
static int here_print(PyObject *v, FILE *f, int flag) { if (flag != Py_PRINT_RAW || f != stderr) abort(); return TRY("print", "(O)", v); }
static int here_setsys(PyObject *k, PyObject *v) { return TRY("setsys", "(OO)", k, v); }
static int here_audit(PyThreadState *t, const char *event, const char *f, PyObject *a, PyObject *b, PyObject *c, PyObject *d) { if (t != &fake || strcmp(event, "sys.excepthook") || strcmp(f, "OOOO")) abort(); return TRY("audit", "(OOOO)", a, b, c, d); }
static int here_flush(PyObject *f) { return TRY("flush", "(O)", f); }
static int here_tbprint(PyObject *tb, const char *h, PyObject *f) { return TRY("traceback", "(OsO)", tb, h, f); }
static int here_enter(const char *t) { return TRY("enter", "(s)", t); }
static PyObject *here_newset(PyObject *o) { if (o) abort(); return NUM("newset", "()") ? PySet_New(NULL) : NULL; }
static PyObject *asked;
static PyObject *here_id(void *p) { asked = p; return NUM("idof", "(O)", (PyObject *)p) ? PyLong_FromVoidPtr(p) : NULL; }
static int here_add(PyObject *s, PyObject *k) { if (PyLong_AsVoidPtr(k) != (void *)asked) abort(); return NUM("add", "(O)", asked) ? PySet_Add(s, k) : -1; }
static int here_contains(PyObject *s, PyObject *k) { if (PyLong_AsVoidPtr(k) != (void *)asked) abort(); return NUM("contains", "(O)", asked) ? PySet_Contains(s, k) : -1; }
static PyObject *here_getattr(PyObject *o, PyObject *k) { return ASK("attr", "(OO)", o, k); }
static PyObject *here_vector(PyObject *h, PyObject **a, size_t n, PyObject *kw) { if (n != 3 || kw) abort(); return ASK("hook", "(OOOO)", h, a[0], a[1], a[2]); }
static PyObject *here_one(PyObject *f, PyObject *v) { return ASK("one", "(OO)", f, v); }
static PyObject *here_import(const char *m, const char *n) { return ASK("import", "(ss)", m, n); }
static PyObject *here_qualname(PyTypeObject *t) { return ASK("qualname", "(O)", t); }
static PyObject *here_str(PyObject *o) { return ASK("str", "(O)", o); }
static int here_sys(PyObject *k, PyObject **v) { return got(ASK("sys", "(O)", k), v); }
static int here_optattr(PyObject *o, PyObject *k, PyObject **v) { return got(ASK("optattr", "(OO)", o, k), v); }
static PyObject *here_format(const char *f, PyObject *o, Py_ssize_t n)
{
    PyObject *t = ASK("strof", "(O)", o);
    if (!t) return NULL;
    /* the same format, where %S has the str() that the test gives */
    PyObject *s = PyUnicode_FromFormat(f, t, n);
    if (!s) abort();
    return s;
}
static int here_fflush(FILE *f) { NUM("fflush", "(s)", f == stdout ? "stdout" : f == stderr ? "stderr" : "?"); return 0; }
static void here_fprintf(FILE *f, const char *t) { if (f != stderr) abort(); NUM("cstderr", "(s)", t); }
static void here_sysstderr(const char *t) { NUM("sysstderr", "(s)", t); }
static void here_dump(PyObject *o) { NUM("dump", "(O)", OBJ(o)); }
static void here_unraisable(const char *t) { NUM("unraisable", "(Os)", OBJ(the_exc), t); the_exc = NULL; }
static int here_settb(PyObject *v, PyObject *tb) { NUM("settraceback", "(OO)", v, tb); return PyException_SetTraceback(v, tb); }
static void here_leave(void) { NUM("leave", "()"); }
static void here_exit(int n) { exit_code = n; longjmp(out_of_it, 1); }
static PyObject *here_raised(void) { PyObject *e = the_exc; the_exc = NULL; return Py_XNewRef(e); }
static PyObject *here_raisedt(PyThreadState *t) { if (t != &fake) abort(); return here_raised(); }
static void here_cleart(PyThreadState *t) { if (t != &fake) abort(); the_exc = NULL; }
static long long here_longlong(PyObject *o) { long long n = PyLong_AsLongLong(o); if (n == -1 && PyErr_Occurred()) { PyErr_Clear(); the_exc = overflow; } return n; }
static void here_store(int *p, int v) { if (p != &_PyRuntime.signals.unhandled_keyboard_interrupt || v != 1) abort(); interrupted = 1; }
static int here_matches(PyObject *c) { return the_exc && PyErr_GivenExceptionMatches(the_exc, c); }

#define _Py_HandleSystemExitAndKeyboardInterrupt tested_handle
#define _PyErr_Print tested_print1
#define PyErr_PrintEx tested_pyprintex
#define PyErr_Print tested_pyprint
#define _PyErr_Display tested_display
#define PyErr_Display tested_pydisplay
#define _PyErr_DisplayException tested_displayexc
#define PyErr_DisplayException tested_pydisplayexc
#define PyErr_Occurred() the_exc
#define PyErr_Clear() (void)(the_exc = NULL)
#define _PyErr_Clear here_cleart
#define PyErr_GetRaisedException here_raised
#define _PyErr_GetRaisedException here_raisedt
#define PyErr_ExceptionMatches here_matches
#undef _PyThreadState_GET
#define _PyThreadState_GET() (&fake)
#define _Py_GetConfig() (&config)
#define _Py_atomic_store_int here_store
#define PyLong_AsLongLong here_longlong
#define Py_Exit here_exit
#undef fflush
#define fflush here_fflush
#undef fprintf
#define fprintf here_fprintf
#define PyFile_WriteString here_writes
#define PyFile_WriteObject here_writeo
#define PyObject_Print here_print
#define _PySys_SetAttr here_setsys
#define _PySys_Audit here_audit
#define _PyFile_Flush here_flush
#define _PyTraceBack_Print here_tbprint
#define _Py_EnterRecursiveCall here_enter
#define _Py_LeaveRecursiveCall here_leave
#define PySet_New here_newset
#define PySet_Add here_add
#define PySet_Contains here_contains
#define PyLong_FromVoidPtr here_id
#define PyObject_GetAttr here_getattr
#define PyObject_Vectorcall here_vector
#define PyObject_CallOneArg here_one
#define PyImport_ImportModuleAttrString here_import
#define PyType_GetQualName here_qualname
#define PyObject_Str here_str
#define PySys_GetOptionalAttr here_sys
#define PyObject_GetOptionalAttr here_optattr
#define PyUnicode_FromFormat here_format
#define PySys_WriteStderr here_sysstderr
#define PyObject_Dump here_dump
#define PyErr_FormatUnraisable here_unraisable
#define PyException_SetTraceback here_settb
int tested_handle(int *);
void tested_print1(PyThreadState *);
void tested_pyprintex(int);
void tested_pyprint(void);
void tested_display(PyObject *, PyObject *, PyObject *, PyObject *);
void tested_pydisplay(PyObject *, PyObject *, PyObject *);
void tested_displayexc(PyObject *, PyObject *);
void tested_pydisplayexc(PyObject *);
#include "pex_source.h"
#undef PySet_New
#undef PySet_Add
#undef PyLong_FromVoidPtr

/* run(function, a, b, c, d, number, inspect, seen or NULL, exception, told): (number, second number or None, exception, unhandled_keyboard_interrupt, seen, how it ended) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, n, inspect; PyObject *a, *b, *c, *d, *e, *s, *volatile seen = NULL;
    if (!PyArg_ParseTuple(args, "iOOOOiiOOO", &which, &a, &b, &c, &d, &n, &inspect, &s, &e, &told)) return NULL;
    the_exc = PTR(e); config.inspect = inspect; interrupted = 0;
    a = PTR(a); b = PTR(b); c = PTR(c); d = PTR(d);
    struct exception_print_context ctx = {a, NULL};
    if (s != nul) { ctx.seen = PySet_New(NULL); for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(s); i++) PySet_Add(ctx.seen, PyLong_FromVoidPtr(PyTuple_GET_ITEM(s, i))); }
    volatile int r = 0, more = 0, has = 0; const char *volatile how = "returns";
    if (setjmp(out_of_it)) { r = exit_code; how = "exits"; }
    else switch (which) {
    case 0: { int k = -77; r = parse_exit_code(a, &k); more = k; has = k != -77; break; }
    case 1: { int k = -77; r = tested_handle(&k); more = k; has = k != -77; break; }
    case 2: handle_system_exit(); break;
    case 3: r = print_exception_invalid_type(&ctx, b); break;
    case 4: r = print_exception_traceback(&ctx, b); break;
    case 5: { PyObject *v = b; r = print_exception_file_and_line(&ctx, &v); if (v != b) abort(); break; }
    case 6: r = print_exception_message(&ctx, c, b); break;
    case 7: r = print_exception(&ctx, b); break;
    case 8: r = print_chained(&ctx, b, PyUnicode_AsUTF8(c), PyUnicode_AsUTF8(d)); break;
    case 9: r = print_exception_seen_lookup(&ctx, b); break;
    case 10: r = print_exception_cause_and_context(&ctx, b); break;
    case 11: r = print_exception_recursive(&ctx, b); break;
    case 12: tested_display(a, c, b, d); break;
    case 13: tested_pydisplay(c, b, d); break;
    case 14: tested_displayexc(a, b); break;
    case 15: tested_pydisplayexc(b); break;
    case 16: _PyErr_PrintEx(&fake, n); break;
    case 17: tested_pyprintex(n); break;
    case 18: tested_print1(&fake); break;
    case 19: tested_pyprint(); break;
    }
    return Py_BuildValue("(iNOiOs)", r, has ? PyLong_FromLong(more) : Py_NewRef(Py_None), OBJ(the_exc), interrupted, OBJ(ctx.seen), how);
}
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {"real_print", real_print, METH_VARARGS}, {"real_display", real_display, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_pex_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_pex_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    overflow = PyObject_CallFunction(PyExc_OverflowError, "s", "of the conversion");
    PyModule_AddObjectRef(m, "NULL", nul);
    PyModule_AddObjectRef(m, "OVERFLOW", overflow);
    return m;
}
