/* The C side of difftest/corelibs_sgt.py: the timers, the sets of signals and the functions that send a signal or wait for one of Modules/signalmodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of these functions is a stand-in that is told to the test with its arguments, which says what it answers. An object is a number as a pointer, but for None. A set of signals is real. */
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

static PyObject *told;
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }
static PyObject *(*build)(const char *, ...) = Py_BuildValue;
static long long A, B, C_, D; static char TEXT[200]; static int HAS, ERRNO;
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(); long long n; const char *s;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLLLLzi", &n, &A, &B, &C_, &D, &s, &ERRNO)) { PyErr_Print(); Py_FatalError("told"); }
    HAS = s != NULL; if (s) strcpy(TEXT, s);
    PyErr_SetRaisedException(e);
    errno = 33;
    return n;
}
#define T(...) tell(build(__VA_ARGS__))
static unsigned long long no(const void *o) { return o == Py_None ? 1 : (unsigned long long)(uintptr_t)o; }
#define N(o) no((const void *)(o))
static PyObject *object_of(long long n) { return n == 1 ? Py_None : (PyObject *)(uintptr_t)n; }
#define O(...) object_of(T(__VA_ARGS__))
static unsigned long long mask_of(const sigset_t *s) { unsigned long long k = 0; for (int i = 1; i < 65; i++) { if (sigismember(s, i) == 1) k |= 1ull << (i - 1); } return k; }
/* glibc refuses its own two signals in sigaddset() */
static void set_of(sigset_t *s, unsigned long long k) { memset(s, 0, sizeof *s); memcpy(s, &k, 8); fatal(mask_of(s) != k); }
static long long bits(double d) { long long b; memcpy(&b, &d, 8); return b; }
static const int *TIMER_ERROR;
static int here_action(int n, const struct sigaction *new, struct sigaction *old)
{
    if (old) { fatal(new != NULL); int r = (int)T("si", "getaction", n); memset(old, 0, sizeof *old); old->sa_flags = (int)(unsigned)A; memcpy(&old->sa_mask, &B, 8); old->sa_handler = (void (*)(int))(intptr_t)B; return r; }
    long long rest; memcpy(&rest, &new->sa_mask, 8); fatal(rest != (long long)(intptr_t)new->sa_handler);
    return (int)T("siIL", "setaction", n, (unsigned)new->sa_flags, rest);
}
static void tv(struct itimerval *v) { v->it_value.tv_sec = A; v->it_value.tv_usec = B; v->it_interval.tv_sec = C_; v->it_interval.tv_usec = D; }
static int here_setitimer(int w, const struct itimerval *n, struct itimerval *o) { int r = (int)T("siLLLL", "setitimer", w, (long long)n->it_value.tv_sec, (long long)n->it_value.tv_usec, (long long)n->it_interval.tv_sec, (long long)n->it_interval.tv_usec); tv(o); return r; }
static int here_getitimer(int w, struct itimerval *o) { int r = (int)T("si", "getitimer", w); tv(o); return r; }
static int here_astimeval(PyTime_t t, struct timeval *v, int round) { int r = (int)T("sLi", "astimeval", (long long)t, round); v->tv_sec = A; v->tv_usec = B; return r; }
static int here_sigmask(int how, const sigset_t *k, sigset_t *p) { int r = (int)T("siK", "sigmask", how, mask_of(k)); set_of(p, (unsigned long long)A); return r; }
static int here_sigpending(sigset_t *p) { int r = (int)T("(s)", "sigpending"); set_of(p, (unsigned long long)A); return r; }
static int here_sigwait(const sigset_t *k, int *n) { int r = (int)T("sK", "sigwait", mask_of(k)); *n = (int)B; return r; }
static int here_empty(sigset_t *p) { int r = (int)T("(s)", "emptyset"); memset(p, 0, sizeof *p); return r; }
static int here_fill(sigset_t *p) { int r = (int)T("(s)", "fillset"); set_of(p, (unsigned long long)A); return r; }
static char *here_strsignal(int n) { int e = errno; T("si", "strsignal", n); fatal(e); errno = ERRNO; return HAS ? TEXT : NULL; }
static PyObject *here_errno(PyObject *c) { int e = errno; fatal(c != PyExc_OSError && c != (PyObject *)77); T("sii", "fromerrno", c == (PyObject *)77, e); return NULL; }
static void *here_getstate(PyObject *m);

#define _PyModule_GetState here_getstate
#define PyErr_SetFromErrno here_errno
#define PyErr_SetString(c, t) T("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#define PyErr_SetNone(c) (fatal((c) != PyExc_KeyboardInterrupt), T("(s)", "interrupt"))
#define PyEval_SaveThread() ((PyThreadState *)(intptr_t)(T("(s)", "detach") * 0))
#define PyEval_RestoreThread(t) T("(s)", "attach")
#define alarm(n) ((unsigned)(T("si", "alarm", (int)(n)), A))
#define pause() ((int)T("(s)", "pause"))
#define raise(n) ((int)T("si", "raisesig", (int)(n)))
#define strsignal here_strsignal
#define sigaction(a, b, c) here_action(a, b, c)
#define _PyTime_FromSecondsObject(t, o, r) ({ int r_ = (int)T("sKi", "fromseconds", N(o), (int)(r)); *(t) = A; r_; })
#define _PyTime_AsTimeval here_astimeval
#define setitimer here_setitimer
#define getitimer here_getitimer
#define PySet_New(x) (fatal((x) != 0), O("(s)", "newset"))
#define PyLong_FromLong(n) O("sL", "long", (long long)(n))
#define PySet_Add(v, o) ((int)T("sKK", "setadd", N(v), N(o)))
#define PyFloat_FromDouble(d) O("sL", "float", bits(d))
#define _PyTuple_FromPairSteal(a, b) O("sKK", "pair", N(a), N(b))
#define PyUnicode_FromString(t) O("ss", "str", t)
#undef Py_DECREF
#define Py_DECREF(o) T("sK", "decref", N(o))
#define pthread_sigmask here_sigmask
#define sigpending here_sigpending
#define sigwait here_sigwait
#undef sigemptyset
#define sigemptyset here_empty
#define sigfillset here_fill
#define PySys_Audit(e, f, t, n) (fatal(strcmp(e, "signal.pthread_kill") || strcmp(f, "ki")), (int)T("ski", "audit", t, n))
#define pthread_kill(t, n) ((int)T("ski", "kill", (unsigned long)(t), (int)(n)))
/* the calls of PyErr_CheckSignals() are told, and the definition with (void) has another name */
#define CHECK_ ((int)T("(s)", "checksignals"))
#define CHECK_void real_check(void)
#define PyErr_CheckSignals(x) CHECK_##x
#include "Modules/signalmodule.c"
#undef PyErr_SetString

static _signal_module_state the_state;
static void *here_getstate(PyObject *m) { T("sK", "modulestate", N(m)); return &the_state; }

/* run(told, name, n, m, t, u, k, o, i): the answer */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; int n, m; long long t, u; unsigned long long k, o, i; PyObject *r, *mod = (PyObject *)9;
    if (!PyArg_ParseTuple(args, "OsiiLLKKK", &told, &f, &n, &m, &t, &u, &k, &o, &i)) return NULL;
    the_state.itimer_error = (PyObject *)77;
    sigset_t set; set_of(&set, k);
    PyObject *object = object_of((long long)o), *other = object_of((long long)i);
#define IS(x) (!strcmp(f, x))
#define REF(x) (r = (x), build("K", no(r)))
    if (IS("state")) { void *p = get_signal_state(mod); fatal(p != &the_state); return build("s", "state"); }
    if (IS("time")) { struct timeval v; return timeval_from_double(object, &v) < 0 ? build("(i)", -1) : build("(LL)", (long long)v.tv_sec, (long long)v.tv_usec); }
    if (IS("double")) { struct timeval v = {t, u}; return build("L", bits(double_from_timeval(&v))); }
    if (IS("retval")) { struct itimerval v = {.it_value = {n, m}, .it_interval = {t, u}}; return REF(itimer_retval(&v)); }
    if (IS("defaultint")) return REF(signal_default_int_handler_impl(mod, n, object));
    if (IS("alarm")) return build("l", signal_alarm_impl(mod, n));
    if (IS("pause")) return REF(signal_pause_impl(mod));
    if (IS("raise")) return REF(signal_raise_signal_impl(mod, n));
    if (IS("strsignal")) return REF(signal_strsignal_impl(mod, n));
    if (IS("siginterrupt")) return REF(signal_siginterrupt_impl(mod, n, m));
    if (IS("setitimer")) return REF(signal_setitimer_impl(mod, n, object, other));
    if (IS("getitimer")) return REF(signal_getitimer_impl(mod, n));
    if (IS("setof")) return REF(sigset_to_set(set));
    if (IS("sigmask")) return REF(signal_pthread_sigmask_impl(mod, n, set));
    if (IS("sigpending")) return REF((signal_sigpending_impl)(mod));
    if (IS("sigwait")) return REF(signal_sigwait_impl(mod, set));
    if (IS("valid")) return REF(signal_valid_signals_impl(mod));
    if (IS("kill")) return REF(signal_pthread_kill_impl(mod, (unsigned long)k, n));
    PyErr_SetString(PyExc_LookupError, f);
    return NULL;
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_sgt_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_sgt_shim(void) { return PyModule_Create(&shim_def); }
