/* The C side of difftest/corelibs_sgh.py: the handlers of signals, the waits with a siginfo_t and the module of Modules/signalmodule.c of CPython 3.15.2, compiled as a whole, as it is, but that the functions which the interpreter exports have another name here; and _Py_Sigset_Converter(), cut out of Modules/posixmodule.c. Each call out of these functions is a stand-in that is told to the test with its arguments, which says what it answers and what else it changes. The fields of _PyRuntime.signals are those of a struct of this file. Objects are real ones, of a table, and the calls name their places in it. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
#include "pycore_call.h"
#include "pycore_ceval.h"
#include "pycore_emscripten_signal.h"
#include "pycore_fileutils.h"
#include "pycore_interpframe.h"
#include "pycore_moduleobject.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime_structs.h"
#include "pycore_signal.h"
#include "pycore_time.h"
#include "pycore_tuple.h"
#include "Modules/posixmodule.h"
#include <unistd.h>
#include <signal.h>
#include <pthread.h>
#include <sys/syscall.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <stdarg.h>

static struct { struct _signals_runtime_state signals; } my_runtime;
#define _PyRuntime my_runtime
#define OBJECTS 100
static PyObject *object_at[OBJECTS];
static PyObject *told;
static void fatal(int bad) { if (bad) Py_FatalError("another argument"); }
static PyObject *(*build)(const char *, ...) = Py_BuildValue;
static PyObject *(*format_text)(const char *, va_list) = PyUnicode_FromFormatV;
static long long A[6];
static int place(const void *o) { for (int i = 0; i < OBJECTS; i++) if (object_at[i] == (PyObject *)o) return i; Py_FatalError("no object of the table"); }
static void change(int kind, int i, int v);
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(); long long n; int err, kind, i, v;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLLLLLLiiii", &n, A, A + 1, A + 2, A + 3, A + 4, A + 5, &err, &kind, &i, &v)) { PyErr_Print(); Py_FatalError("told"); }
    change(kind, i, v);
    PyErr_SetRaisedException(e);
    errno = err;
    return n;
}
#define T(...) tell(build(__VA_ARGS__))
#define N(o) place((const void *)(o))
#define O(...) object_at[T(__VA_ARGS__)]
static void told_raise(PyObject *c, const char *f, ...)
{
    int e = errno; va_list v; va_start(v, f); PyObject *t = format_text(f, v); va_end(v);
    fatal(!t); errno = e;
    if (c == NULL) T("sO", "unraisable", t); else T("ssO", "raise", ((PyTypeObject *)c)->tp_name, t);
}
static int told_warn(PyObject *c, Py_ssize_t level, const char *f, ...)
{
    va_list v; va_start(v, f); PyObject *t = format_text(f, v); va_end(v);
    fatal(!t || c != PyExc_RuntimeWarning || level != 1);
    return (int)T("sO", "warn", t);
}
static PyObject *told_errno(PyObject *c) { int e = errno; fatal(c != PyExc_OSError); T("si", "fromerrno", e); return NULL; }
static unsigned long long mask_of(const sigset_t *s) { unsigned long long k; memcpy(&k, s, 8); return k; }
static siginfo_t info_of(const long long *x) { siginfo_t s; memset(&s, 0, sizeof s); s.si_signo = (int)x[0]; s.si_errno = (int)x[1]; s.si_code = (int)x[2]; s.si_pid = (int)x[3]; s.si_uid = (unsigned)x[4]; s.si_status = (int)x[5]; return s; }
static int here_sigwaitinfo(const sigset_t *k, siginfo_t *s) { int r = (int)T("sK", "sigwaitinfo", mask_of(k)); *s = info_of(A); return r; }
static int here_sigtimedwait(const sigset_t *k, siginfo_t *s, const struct timespec *t) { int r = (int)T("sKLL", "sigtimedwait", mask_of(k), (long long)t->tv_sec, (long long)t->tv_nsec); *s = info_of(A); return r; }
#define ACT(f) ((f) == SIG_DFL ? 0 : (f) == SIG_IGN ? 1 : 2)
static void other_handler(int n) { }
static const char *fields_of(PyStructSequence_Desc *d)
{
    static char b[300]; strcpy(b, d->name); strcat(b, "(");
    for (PyStructSequence_Field *f = d->fields; f->name; f++) { if (f != d->fields) strcat(b, " "); strcat(b, f->name); }
    sprintf(b + strlen(b), ")%d", d->n_in_sequence); return b;
}
static void *here_getstate(PyObject *m);

/* The names that the interpreter exports */
#define PyErr_CheckSignals my_CheckSignals
#define _PyErr_CheckSignalsTstate my_CheckSignalsTstate
#define _PyErr_CheckSignals my_CheckSignalsPrivate
#define PyErr_SetInterruptEx my_SetInterruptEx
#define PyErr_SetInterrupt my_SetInterrupt
#define _Py_RestoreSignals my_RestoreSignals
#define _PySignal_Init my_SignalInit
#define _PySignal_Fini my_SignalFini
#define _PyOS_InterruptOccurred my_InterruptOccurred
#define PyOS_InterruptOccurred my_InterruptOccurredPublic
#define _PySignal_AfterFork my_AfterFork
#define _PyOS_IsMainThread my_IsMainThread
#define PySignal_SetWakeupFd my_SetWakeupFd
#define PyInit__signal my_init_signal
#define _Py_Sigset_Converter my_Sigset_Converter
int my_CheckSignals(void); int my_CheckSignalsTstate(PyThreadState *); int my_CheckSignalsPrivate(void); void my_SetInterrupt(void); int my_SetInterruptEx(int);
int my_Sigset_Converter(PyObject *, void *);

#define _PyModule_GetState here_getstate
#define _Py_ThreadCanHandleSignals(i) (fatal((i) != PyInterpreterState_Get()), (int)T("(s)", "canhandle"))
#define _Py_IsMainInterpreter(i) (fatal((i) != PyInterpreterState_Get()), (int)T("(s)", "maininterp"))
#define _PyErr_SetString(t, c, s) told_raise(c, "%s", s)
#define PyErr_SetString(c, s) told_raise(c, "%s", s)
#define _PyErr_Format(t, c, ...) told_raise(c, __VA_ARGS__)
#define PyErr_Format(c, ...) told_raise(c, __VA_ARGS__)
#define PyErr_FormatUnraisable(...) told_raise(NULL, __VA_ARGS__)
#define PyErr_WarnFormat told_warn
#define PyErr_SetFromErrno told_errno
#define PyErr_GetRaisedException() O("(s)", "getraised")
#define PyErr_SetRaisedException(o) T("si", "setraised", N(o))
#define PyErr_Occurred() ((PyObject *)(intptr_t)T("(s)", "occurred"))
#undef PyCallable_Check
#define PyCallable_Check(o) ((int)T("si", "callable", N(o)))
#undef Py_NewRef
#define Py_NewRef(o) ({ PyObject *o_ = (PyObject *)(o); T("si", "incref", N(o_)); o_; })
#undef Py_DECREF
#define Py_DECREF(o) T("si", "decref", N(o))
#undef Py_XDECREF
#define Py_XDECREF(o) do { PyObject *x_ = (PyObject *)(o); if (x_ != NULL) Py_DECREF(x_); } while (0)
#define PyLong_FromLong(n) O("sL", "long", (long long)(n))
#define _PyLong_FromUid(n) O("sL", "uid", (long long)(n))
#define PyLong_FromVoidPtr(p) O("sL", "voidptr", (long long)(intptr_t)(p))
#define PyOS_setsig(n, f) (T("sii", "setsig", (int)(n), ACT(f)) == -1 ? SIG_ERR : SIG_DFL)
#define PyOS_getsig(n) ({ int r_ = (int)T("si", "getsig", (int)(n)); r_ == 0 ? SIG_DFL : r_ == 1 ? SIG_IGN : r_ == 2 ? signal_handler : other_handler; })
#define _PyThreadState_GetFrame(t) ((_PyInterpreterFrame *)O("(s)", "frame"))
#define _PyFrame_GetFrameObject(f) ((PyFrameObject *)O("si", "frameobject", N(f)))
#define Py_BuildValue(f, i, o) (fatal(strcmp(f, "(iO)")), O("sii", "args", (int)(i), N(o)))
#define _PyObject_Call(t, f, a, k) (fatal((k) != NULL || (t) != PyThreadState_Get()), O("sii", "call", N(f), N(a)))
#define _PyEval_SignalReceived() T("(s)", "received")
#define _Py_write_noraise(fd, b, n) ((Py_ssize_t)T("siii", "write", (int)(fd), (int)*(unsigned char *)(b), (int)(n)))
#define _PyEval_AddPendingCall(i, f, d, g) (fatal((i) != _PyInterpreterState_Main() || (f) != report_wakeup_write_error || (g) != _Py_PENDING_MAINTHREADONLY), T("si", "pending", (int)(intptr_t)(d)))
#define PyLong_AsInt(o) ((int)T("si", "asint", N(o)))
#define _Py_fstat(fd, s) ((int)T("si", "fstat", (int)(fd)))
#define _Py_get_blocking(fd) ((int)T("si", "blocking", (int)(fd)))
#define _Py_atomic_load_uintptr_relaxed(p) (fatal((p) != &PyThreadState_Get()->eval_breaker), T("(s)", "breaker"), (uintptr_t)A[0])
#define _Py_unset_eval_breaker_bit(t, b) (fatal((b) != (1U << 4)), T("(s)", "unsetgc"))
#define _Py_RunGC(t) T("(s)", "rungc")
#define _PyEval_RaiseAsyncExc(t) ((int)T("(s)", "raiseasync"))
#define _PyRunRemoteDebugger(t) T("(s)", "remote")
#define PyImport_ImportModule(n) O("ss", "import", n)
#define PyModule_AddIntConstant(m, n, v) ((int)T("sisL", "intconst", N(m), n, (long long)(v)))
#define PyModule_GetDict(m) O("si", "dict", N(m))
#define PyDict_SetItemString(d, n, o) ((int)T("sisi", "setitem", N(d), n, N(o)))
#define PyMapping_GetItemString(d, n) O("sis", "getitem", N(d), n)
#define PyErr_NewException(n, b, d) (fatal((b) != PyExc_OSError || (d) != NULL), O("ss", "newexception", n))
#define PyStructSequence_NewType(d) ((PyTypeObject *)O("ss", "newstructtype", fields_of(d)))
#define PyModule_AddType(m, t) ((int)T("sii", "addtype", N(m), N(t)))
#define PyModuleDef_Init(d) (fatal((d)->m_size != sizeof(_signal_module_state) || (d)->m_slots != signal_slots), O("ss", "definit", (d)->m_name))
#define PyStructSequence_New(t) O("si", "structnew", N(t))
#undef PyStructSequence_SET_ITEM
#define PyStructSequence_SET_ITEM(o, i, v) ({ PyObject *v_ = (v); T("siii", "slot", N(o), (int)(i), N(v_)); })
#define PyEval_SaveThread() ((PyThreadState *)(intptr_t)(T("(s)", "detach") * 0))
#define PyEval_RestoreThread(t) T("(s)", "attach")
#define sigwaitinfo here_sigwaitinfo
#define sigtimedwait here_sigtimedwait
#define _PyTime_FromSecondsObject(t, o, r) ({ int r_ = (int)T("sii", "fromseconds", N(o), (int)(r)); *(t) = A[0]; r_; })
#define _PyDeadline_Init(t) (T("sL", "deadlineinit", (long long)(t)), (PyTime_t)A[0])
#define _PyDeadline_Get(t) (T("sL", "deadlineget", (long long)(t)), (PyTime_t)A[0])
#define _PyTime_AsTimespec(t, s) ({ int r_ = (int)T("sL", "astimespec", (long long)(t)); (s)->tv_sec = A[0]; (s)->tv_nsec = A[1]; r_; })
#include "Modules/signalmodule.c"
/* _Py_Sigset_Converter() only */
#undef sigemptyset
#define sigemptyset(m) ({ int r_ = (int)T("(s)", "emptyset"); memset(m, 0, sizeof *(m)); r_; })
#define sigaddset(m, n) ({ int n_ = (n); int r_ = (int)T("si", "addsig", n_); int e_ = errno; if (r_ == 0) *(unsigned long long *)(m) |= 1ull << (n_ - 1); errno = e_; r_; })
#define PyObject_GetIter(o) O("si", "iter", N(o))
#define PyIter_Next(o) O("si", "next", N(o))
#define PyLong_AsLongAndOverflow(o, p) ({ T("si", "aslong", N(o)); *(p) = (int)A[1]; (long)A[0]; })
#include "converter_text.h"
#undef is_tripped
#undef wakeup
#undef PyErr_SetString
#undef PyErr_Occurred

static _signal_module_state the_state;
static void *here_getstate(PyObject *m) { T("si", "modulestate", N(m)); return &the_state; }
static void change(int kind, int i, int v)
{
    struct _signals_runtime_state *s = &my_runtime.signals;
    switch (kind) {
    case 1: s->handlers[i].tripped = v; break;
    case 2: s->handlers[i].func = object_at[v]; break;
    case 3: s->is_tripped = v; break;
    case 4: s->wakeup.fd = v; break;
    case 5: s->wakeup.warn_on_full_buffer = v; break;
    case 6: s->default_handler = object_at[v]; break;
    case 7: s->ignore_handler = object_at[v]; break;
    case 8: the_state.itimer_error = object_at[v]; break;
    case 9: the_state.siginfo_type = (PyTypeObject *)object_at[v]; break;
    case 10: the_state.default_handler = object_at[v]; break;
    case 11: the_state.ignore_handler = object_at[v]; break;
    }
}

static PyObject *set_objects(PyObject *self, PyObject *l) { for (int i = 1; i < OBJECTS; i++) { object_at[i] = PyList_GetItem(l, i); Py_INCREF(object_at[i]); } return PyLong_FromLongLong(OBJECTS); }
/* run(told, name, n, m, o, p, mask, [[i, tripped, func]], [the other fields, errno], siginfo): the answer, the handlers and the fields */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; int n, m, o, p, err; unsigned long long k; long long x[6]; PyObject *hs, *fields, *r = NULL; PyThreadState *t = PyThreadState_Get();
    struct _signals_runtime_state *s = &my_runtime.signals;
    if (!PyArg_ParseTuple(args, "OsiiiiKOO(LLLLLL)", &told, &f, &n, &m, &o, &p, &k, &hs, &fields, x, x + 1, x + 2, x + 3, x + 4, x + 5)) return NULL;
    for (int i = 0; i < 65; i++) { s->handlers[i].tripped = 0; s->handlers[i].func = object_at[2]; }
    for (Py_ssize_t i = 0; i < PyList_Size(hs); i++) { int a, b, c; if (!PyArg_ParseTuple(PyList_GetItem(hs, i), "iii", &a, &b, &c)) return NULL; s->handlers[a].tripped = b; s->handlers[a].func = object_at[c]; }
    { int v[9]; if (!PyArg_ParseTuple(fields, "iiiiiiiiii", v, v + 1, v + 2, v + 3, v + 4, v + 5, v + 6, v + 7, v + 8, &err)) return NULL;
      s->is_tripped = v[0]; s->wakeup.fd = v[1]; s->wakeup.warn_on_full_buffer = v[2]; change(6, 0, v[3]); change(7, 0, v[4]); change(10, 0, v[5]); change(11, 0, v[6]); change(8, 0, v[7]); change(9, 0, v[8]); }
    PyObject *mod = object_at[9]; sigset_t set; memset(&set, 0, sizeof set); memcpy(&set, &k, 8); siginfo_t si = info_of(x);
#define IS(y) (!strcmp(f, y))
#define REF(y) { errno = err; PyObject *q = (y); err = errno; r = build("i", place(q)); }
#define INT(y) { errno = err; long q = (y); err = errno; r = build("l", q); }
#define VOID(y) { errno = err; y; err = errno; r = build("s", "void"); }
    if (IS("get")) REF(get_handler(n))
    else if (IS("set")) VOID(set_handler(n, object_at[o]))
    else if (IS("compare")) INT(compare_handler(object_at[o], object_at[p]))
    else if (IS("report")) INT(report_wakeup_write_error((void *)(intptr_t)n))
    else if (IS("trip")) VOID(trip_signal(n))
    else if (IS("handler")) VOID(signal_handler(n))
    else if (IS("signal")) REF(signal_signal_impl(mod, n, object_at[o]))
    else if (IS("getsignal")) REF(signal_getsignal_impl(mod, n))
    else if (IS("wakeup")) REF(signal_set_wakeup_fd_impl(mod, object_at[o], m))
    else if (IS("capiwakeup")) INT(my_SetWakeupFd(n))
    else if (IS("checksignals")) INT(my_CheckSignals())
    else if (IS("checktstate")) INT(my_CheckSignalsTstate(t))
    else if (IS("checkprivate")) INT(my_CheckSignalsPrivate())
    else if (IS("interruptex")) INT(my_SetInterruptEx(n))
    else if (IS("interrupt")) VOID(my_SetInterrupt())
    else if (IS("occurred")) INT(my_InterruptOccurred(t))
    else if (IS("capioccurred")) INT(my_InterruptOccurredPublic())
    else if (IS("clearpending")) VOID(_clear_pending_signals())
    else if (IS("afterfork")) VOID(my_AfterFork())
    else if (IS("ismain")) INT(my_IsMainThread())
    else if (IS("install")) INT(signal_install_handlers())
    else if (IS("restore")) VOID(my_RestoreSignals())
    else if (IS("init")) INT(my_SignalInit(m))
    else if (IS("fini")) VOID(my_SignalFini())
    else if (IS("constants")) INT(signal_add_constants(mod))
    else if (IS("getset")) INT(signal_get_set_handlers(s, object_at[o]))
    else if (IS("exec")) INT(signal_module_exec(mod))
    else if (IS("clear")) INT(_signal_module_clear(mod))
    else if (IS("free")) VOID(_signal_module_free(mod))
    else if (IS("initmodule")) REF(my_init_signal())
    else if (IS("fill")) REF(fill_siginfo(&the_state, &si))
    else if (IS("waitinfo")) REF(signal_sigwaitinfo_impl(mod, set))
    else if (IS("timedwait")) REF(signal_sigtimedwait_impl(mod, set, object_at[o]))
    else if (IS("converter")) { sigset_t out; errno = err; int q = my_Sigset_Converter(object_at[o], &out); err = errno; r = q ? build("K", mask_of(&out)) : build("s", "no"); }
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    PyObject *l = PyList_New(0);
    for (int i = 0; i < 65; i++) PyList_Append(l, build("(iii)", i, s->handlers[i].tripped, place(s->handlers[i].func)));
    return build("NN(iiiiiiiiii)", r, l, s->is_tripped, (int)s->wakeup.fd, s->wakeup.warn_on_full_buffer, N(s->default_handler), N(s->ignore_handler), N(the_state.default_handler), N(the_state.ignore_handler), N(the_state.itimer_error), N(the_state.siginfo_type), err);
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {"set_objects", set_objects, METH_O}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_sgh_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_sgh_shim(void) { return PyModule_Create(&shim_def); }
