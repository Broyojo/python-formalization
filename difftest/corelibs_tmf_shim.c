/* The C side of difftest/corelibs_tmf.py: small functions of _thread and its excepthook, of Modules/_threadmodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers. An object is a number as a pointer, but for None, SystemExit and the argument of excepthook(). */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
#include "pycore_fileutils.h"
#include "pycore_interp.h"
#include "pycore_lock.h"
#include "pycore_modsupport.h"
#include "pycore_moduleobject.h"
#include "pycore_object_deferred.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_runtime_structs.h"
#include "pycore_time.h"
#include "pycore_weakref.h"
#include "pycore_pythread.h"
#include "pycore_structseq.h"
#include "pycore_gc.h"
#include "pycore_tuple.h"
#include "pycore_dict.h"
#include <stdarg.h>
#include <stddef.h>
#include <signal.h>



static PyObject *told;
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }
static unsigned long long two;
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(); long long n;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LK", &n, &two)) { PyErr_Print(); Py_FatalError("told"); }
    PyErr_SetRaisedException(e);
    return n;
}
#define T(...) tell(Py_BuildValue(__VA_ARGS__))
static unsigned long long no(void *o) { return o == Py_None ? 1 : o == PyExc_SystemExit ? 2 : (unsigned long long)(uintptr_t)o; }
static PyObject *ob(unsigned long long n) { return n == 1 ? Py_None : n == 2 ? PyExc_SystemExit : (PyObject *)(uintptr_t)n; }
#define N(o) no((void *)(o))
#define O(...) (T(__VA_ARGS__), ob(two))

static PyInterpreterState here_interp;
static int here_main;
static PyTypeObject here_lock;
static void *here_getstate(PyObject *m);
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n);
static int here_find(PyObject **r, PyObject *args) { long long n = tell(args); *r = n > 0 ? ob(two) : NULL; return n < 0 ? -1 : n > 0; }
static int here_parse(PyObject *args, const char *f, ...)
{
    va_list v; va_start(v, f);
    int r = PyArg_VaParse(args, f, v);
    va_end(v);
    T("ss", "parse", f);
    PyErr_Clear();
    return r;
}
static PyObject *here_error(PyObject *c, const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *s = PyUnicode_FromFormatV(f, v);
    va_end(v);
    T("ssN", "raise", ((PyTypeObject *)c)->tp_name, s);
    return NULL;
}
static PyObject *here_format(const char *f, ...)
{
    va_list v; va_start(v, f);
    unsigned long long n = va_arg(v, unsigned long long);
    va_end(v);
    fatal(strcmp(f, "%llu"));
    return O("sK", "format", n);
}
#undef _PyInterpreterState_GET
#define _PyInterpreterState_GET() (&here_interp)
#define _Py_IsMainInterpreter(i) (fatal((i) != &here_interp), here_main)
#define _PyModule_GetState here_getstate
#define PyType_GetModuleByDef(c, d) (fatal((d) != &thread_module), O("sK", "moduleof", N(c)))
#define PyErr_SetString(c, t) T("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#define PyErr_SetNone(c) T("ss", "raisenone", ((PyTypeObject *)c)->tp_name)
#define PyErr_Format here_error
#define PyErr_Clear() T("(s)", "clear")
#define PyErr_SetInterruptEx(n) ((int)T("si", "interrupt", n))
#define PyArg_ParseTuple here_parse
#define PyThread_get_thread_ident_ex() (T("(s)", "myident"), two)
#define PyThread_get_thread_native_id() (T("(s)", "nativeid"), two)
#define PyLong_FromUnsignedLongLong(n) O("sK", "ofnat", (unsigned long long)(n))
#define PyLong_FromUnsignedLong(n) O("sK", "ofnat", (unsigned long long)(n))
#define PyLong_FromSsize_t(n) O("sn", "ofint", (Py_ssize_t)(n))
#define PyThread_get_stacksize() ((size_t)T("(s)", "getstack"))
#define PyThread_set_stacksize(n) ((int)T("sn", "setstack", (Py_ssize_t)(n)))
#define PyFile_WriteString(s, f) ((int)T("ssK", "writetext", s, N(f)))
#define PyFile_WriteObject(o, f, k) (fatal((k) != Py_PRINT_RAW), (int)T("sKK", "writestr", N(o), N(f)))
#define PyObject_GetOptionalAttr(o, n, r) here_find(r, Py_BuildValue("sKO", "optionalattr", N(o), n))
#define PyObject_GetAttrString(o, n) O("sKs", "attr", N(o), n)
#define PyUnicode_FromFormat here_format
#define _PyErr_Display(f, t, v, b) T("sKKKK", "display", N(f), N(t), N(v), N(b))
#define _PyFile_Flush(f) ((int)T("sK", "flush", N(f)))
#define PySys_GetOptionalAttr(n, r) (fatal(PyUnicode_CompareWithASCIIString(n, "stderr")), here_find(r, Py_BuildValue("(s)", "stderr")))
#undef Py_DECREF
#undef Py_XDECREF
#define Py_DECREF(o) ((void)(o))
#define Py_XDECREF(o) ((void)(o))
#include "Modules/_threadmodule.c"
#undef PyErr_SetString
#undef PyErr_Clear
#undef PyArg_ParseTuple

static thread_module_state the_state;
static lockobject lock;
static unsigned long long state_number;
/* any number as the state of the module; the lock type is looked up in it */
static void *here_getstate(PyObject *m) { T("sK", "modulestate", N(m)); state_number = two; return &the_state; }
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n) { fatal(t != &here_lock || n); T("sK", "newlock", state_number); if (!two) return NULL; lock.lock._bits = 77; return (PyObject *)&lock; }

/* run(told, name, (x, type, value, traceback, thread), arguments, flags, count, main, main thread): a number, True or False */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; unsigned long long a[5], mt; long flags; Py_ssize_t count; PyObject *margs, *r; long long k;
    if (!PyArg_ParseTuple(args, "Os(KKKKK)OlniK", &told, &f, &a[0], &a[1], &a[2], &a[3], &a[4], &margs, &flags, &count, &here_main, &mt)) return NULL;
    here_interp.feature_flags = flags; here_interp.threads.count = count;
    here_lock.tp_alloc = here_alloc; the_state.lock_type = &here_lock;
#define IS(x) (!strcmp(f, x))
#define OB(x) (r = (x), PyLong_FromUnsignedLongLong_(no(r)))
#define PyLong_FromUnsignedLongLong_(n) Py_BuildValue("K", (unsigned long long)(n))
#define BO(x) (r = (x), Py_BuildValue("s", r == Py_True ? "True" : r == Py_False ? "False" : "?"))
    if (IS("state")) { void *p = get_thread_state(ob(a[0])); fatal(p != &the_state); return Py_BuildValue("K", state_number); }
    if (IS("bycls")) { void *p = get_thread_state_by_cls((PyTypeObject *)ob(a[0])); return Py_BuildValue("K", p ? state_number : 0ULL); }
    if (IS("daemon")) return BO(thread_daemon_threads_allowed(NULL, NULL));
    if (IS("exit")) return OB(thread_PyThread_exit_thread(NULL, NULL));
    if (IS("interrupt")) return OB(thread_PyThread_interrupt_main(NULL, margs));
    if (IS("lock")) { r = thread_PyThread_allocate_lock(ob(a[0]), NULL); fatal(r && (r != (PyObject *)&lock || lock.lock._bits != 0)); return Py_BuildValue("K", r ? two : 0ULL); }
    if (IS("ident")) return OB(thread_get_ident(NULL, NULL));
    if (IS("native")) return OB(thread_get_native_id(NULL, NULL));
    if (IS("count")) return OB(thread__count(NULL, NULL));
    if (IS("stack")) return OB(thread_stack_size(NULL, margs));
    if (IS("ismain")) return BO(thread__is_main_interpreter(NULL, NULL));
    if (IS("mainident")) {
        unsigned long long keep = _PyRuntime.main_thread;
        _PyRuntime.main_thread = mt;
        r = thread__get_main_thread_ident(NULL, NULL);
        _PyRuntime.main_thread = keep;
        return PyLong_FromUnsignedLongLong_(no(r));
    }
    if (IS("file")) { k = thread_excepthook_file(ob(a[0]), ob(a[1]), ob(a[2]), ob(a[3]), ob(a[4])); return Py_BuildValue("L", k); }
    if (IS("hook")) {
        /* the items are numbers, so this is no real tuple */
        static struct { PyObject_VAR_HEAD PyObject *hash; PyObject *i[4]; } t;
        _Static_assert(offsetof(PyTupleObject, ob_item) == sizeof(PyVarObject) + sizeof(PyObject *), "the head of a tuple");
        Py_SET_TYPE(&t, &here_lock);
        for (int i = 0; i < 4; i++) ((PyTupleObject *)&t)->ob_item[i] = ob(a[i + 1]);
        the_state.excepthook_type = a[0] ? &here_lock : &PyTuple_Type;
        return OB(thread_excepthook(NULL, (PyObject *)&t));
    }
    PyErr_SetString(PyExc_LookupError, f);
    return NULL;
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tmf_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tmf_shim(void) { return PyModule_Create(&shim_def); }
