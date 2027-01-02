/* The C side of difftest/corelibs_tmc.py: the clocks and sleep() of Modules/timemodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers. An object is a number as a pointer, but for None. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
#include "pycore_fileutils.h"
#include "pycore_moduleobject.h"
#include "pycore_namespace.h"
#include "pycore_runtime.h"
#include "pycore_time.h"
#include <time.h>
#include <sys/times.h>
#include <sys/types.h>
#include <sys/resource.h>
#include <pthread.h>
#include <stdarg.h>

static PyObject *told;
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }
/* an answer: the number, what is stored, a double and a text */
static long long A, B, C_, D; static double X; static char TEXT[200];
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(); long long n; const char *t_;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLLLLds", &n, &A, &B, &C_, &D, &X, &t_)) { PyErr_Print(); Py_FatalError("told"); }
    strcpy(TEXT, t_);
    PyErr_SetRaisedException(e);
    return n;
}
#define T(...) tell(Py_BuildValue(__VA_ARGS__))
static unsigned long long no(const void *o) { return o == Py_None ? 1 : (unsigned long long)(uintptr_t)o; }
#define N(o) no((const void *)(o))
#define O(...) ((PyObject *)(intptr_t)T(__VA_ARGS__))

static _PyTimeFraction *clock_base_, *times_base_;
static int of_times(const _PyTimeFraction *b) { fatal(b != clock_base_ && b != times_base_); return b == times_base_; }
static long long sys(long long r) { errno = r ? 33 : 0; return r; }
static int here_time(const char *what, PyTime_t *t, _Py_clock_info_t *i) { int r = (int)T("(s)", what); *t = A; if (i) { char *s = malloc(strlen(TEXT) + 1); strcpy(s, TEXT); i->implementation = s; i->monotonic = (int)B; i->adjustable = (int)C_; i->resolution = X; } return r; }
static int here_ts(const char *what, long long clk, struct timespec *ts) { int r = (int)sys(T("sL", what, clk)); ts->tv_sec = A; ts->tv_nsec = B; return r; }
static int here_rusage(int who, struct rusage *u) { fatal(who != RUSAGE_SELF); int r = (int)sys(T("(s)", "getrusage")); u->ru_utime.tv_sec = A; u->ru_utime.tv_usec = B; u->ru_stime.tv_sec = C_; u->ru_stime.tv_usec = D; return r; }
static clock_t here_times(struct tms *t) { clock_t r = sys(T("(s)", "times")); memset(t, 0x55, sizeof *t); t->tms_utime = A; t->tms_stime = B; return r; }
static int here_fromts(PyTime_t *t, const struct timespec *ts) { int r = (int)T("sLL", "fromtimespec", (long long)ts->tv_sec, (long long)ts->tv_nsec); *t = A; return r; }
static int here_fromtv(PyTime_t *t, const struct timeval *ts) { int r = (int)T("sLL", "fromtimeval", (long long)ts->tv_sec, (long long)ts->tv_usec); *t = A; return r; }
static int here_asts(PyTime_t t, struct timespec *ts) { int r = (int)T("sL", "astimespec", (long long)t); ts->tv_sec = A; ts->tv_nsec = B; return r; }
static int here_cpuclock(pthread_t t, clockid_t *c) { int r = (int)T("sL", "getcpuclock", (long long)t); errno = 99; *c = (clockid_t)A; return r; }
static int here_nanosleep(clockid_t c, int f, const struct timespec *ts, struct timespec *left) { fatal(left != NULL); int r = (int)T("siiLL", "nanosleep", (int)c, f, (long long)ts->tv_sec, (long long)ts->tv_nsec); errno = 99; return r; }
static long long bits(double d) { long long b; memcpy(&b, &d, 8); return b; }
static double here_res(const _PyTimeFraction *b) { T("si", "resolution", of_times(b)); return X; }
static PyObject *here_error(PyObject *c, const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *s = PyUnicode_FromFormatV(f, v);
    va_end(v);
    T("ssN", "raise", ((PyTypeObject *)c)->tp_name, s);
    return NULL;
}
static const char *here_typename(void *o) { T("sK", "typename", N(o)); return TEXT; }
/* the real parser, on ints that stand for the objects */
static int here_parse(PyObject *args, const char *f, ...)
{
    va_list v, u; va_start(v, f); va_copy(u, v);
    int r = PyArg_VaParse(args, f, v);
    va_end(v);
    PyErr_Clear();
    T("ss", "parse", f);
    va_arg(u, void *);
    if (r && f[1] == 'O') { void **o = va_arg(u, void **); *o = (void *)(uintptr_t)PyLong_AsUnsignedLongLong((PyObject *)*o); }
    va_end(u);
    return r;
}
#define PyArg_ParseTuple here_parse

static void *here_getstate(PyObject *m);
#define _PyModule_GetState here_getstate
#define PyTime_Time(t) here_time("time", t, NULL)
#define PyTime_Monotonic(t) here_time("monotonic", t, NULL)
#define PyTime_PerfCounter(t) here_time("perfcounter", t, NULL)
#define _PyTime_TimeWithInfo(t, i) here_time("timeinfo", t, i)
#define _PyTime_MonotonicWithInfo(t, i) here_time("monotonicinfo", t, i)
#define _PyTime_PerfCounterWithInfo(t, i) here_time("perfcounterinfo", t, i)
#define PyFloat_FromDouble(d) O("sL", "float", bits(d))
#define PyLong_FromInt64(n) O("sL", "int64", (long long)(n))
#define PyLong_FromLong(n) O("sL", "long", (long long)(n))
#define PyUnicode_FromString(t) O("ss", "str", t)
#define PyBool_FromLong(n) O("sL", "bool", (long long)(n))
#define clock_gettime(c, t) here_ts("gettime", c, t)
#define clock_getres(c, t) here_ts("getres", c, t)
#define clock_settime(c, t) ((int)sys(T("sLLL", "settime", (long long)(c), (long long)(t)->tv_sec, (long long)(t)->tv_nsec)))
#define getrusage here_rusage
#define times here_times
#define clock() ((clock_t)T("(s)", "clock"))
#define _PyTimeFraction_Resolution here_res
#define _PyTimeFraction_Mul(n, b) ((PyTime_t)T("siL", "fraction", of_times(b), (long long)(n)))
#define _PyTime_FromTimespec here_fromts
#define _PyTime_FromTimeval here_fromtv
#define _PyTime_AsTimespec here_asts
#define PyErr_SetFromErrno(c) (fatal((c) != PyExc_OSError), (PyObject *)(intptr_t)(T("si", "fromerrno", errno) * 0))
#define PyErr_SetString(c, t) T("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#define PyErr_Format here_error
#define PyErr_Occurred() T("(s)", "occurred")
#define PyLong_AsInt(o) ((int)T("sK", "asint", N(o)))
#undef Py_TYPE
#define Py_TYPE(o) ((void *)(o))
#define _PyType_Name here_typename
#define pthread_getcpuclockid here_cpuclock
#define _PyTime_FromSecondsObject(t, o, r) ({ int r_ = (int)T("sKi", "fromseconds", N(o), (int)(r)); *(t) = A; r_; })
#define PyLong_AsInt64(o, t) ({ int r_ = (int)T("sK", "asint64", N(o)); *(t) = A; r_; })
#define PySys_Audit(e, f, o) ((int)T("sssK", "audit", e, f, N(o)))
#define PyEval_SaveThread() ((PyThreadState *)(intptr_t)(T("(s)", "detach") * 0))
#define PyEval_RestoreThread(t) T("(s)", "attach")
#define clock_nanosleep here_nanosleep
#define PyErr_CheckSignals() ((int)T("(s)", "checksignals"))
#define PyDict_New() O("(s)", "newdict")
#define PyDict_SetItemString(d, k, o) ((int)T("sKsK", "dictset", N(d), k, N(o)))
#define _PyNamespace_New(d) O("sK", "namespace", N(d))
#undef Py_DECREF
#define Py_DECREF(o) T("sK", "decref", N(o))
#undef Py_XDECREF
#define Py_XDECREF(o) do { if (o) T("sK", "decref", N(o)); } while (0)
#include "Modules/timemodule.c"
#undef PyErr_SetString
#undef PyArg_ParseTuple

static time_module_state the_state;
static unsigned long long state_number;
static void *here_getstate(PyObject *m) { state_number = T("sK", "modulestate", N(m)); return &the_state; }
static PyObject *out(int r, PyTime_t t, _Py_clock_info_t *i) { return Py_BuildValue("(iLsiiL)", r, (long long)t, i->implementation, i->monotonic, i->adjustable, bits(i->resolution)); }

/* run(told, name, n, object, info?, arguments): the answer */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; long long n; unsigned long long o; int with; PyObject *margs, *r; int k;
    if (!PyArg_ParseTuple(args, "OsLKiO", &told, &f, &n, &o, &with, &margs)) return NULL;
    clock_base_ = &the_state.clock_base; times_base_ = &the_state.times_base;
    PyTime_t t = -12345; _Py_clock_info_t info = {"given", 7, 8, 0.5}, *i = with ? &info : NULL;
    PyObject *obj = o == 1 ? Py_None : (PyObject *)(uintptr_t)o, *mod = (PyObject *)9;
#define IS(x) (!strcmp(f, x))
#define REF(x) (r = (x), Py_BuildValue("K", no(r)))
    if (IS("state")) { void *p = get_time_state(mod); fatal(p != &the_state); return Py_BuildValue("K", state_number); }
    if (IS("float")) return REF(_PyFloat_FromPyTime(n));
    if (IS("time")) return REF(time_time(NULL, NULL));
    if (IS("timens")) return REF(time_time_ns(NULL, NULL));
    if (IS("mono")) return REF(time_monotonic(NULL, NULL));
    if (IS("monons")) return REF(time_monotonic_ns(NULL, NULL));
    if (IS("perf")) return REF(time_perf_counter(NULL, NULL));
    if (IS("perfns")) return REF(time_perf_counter_ns(NULL, NULL));
    if (IS("ticks")) return k = py_clock(&the_state, &t, i), out(k, t, &info);
    if (IS("times")) return k = process_time_times(&the_state, &t, i), out(k, t, &info);
    if (IS("process")) return k = py_process_time(&the_state, &t, i), out(k, t, &info);
    if (IS("thread")) return k = _PyTime_GetThreadTimeWithInfo(&t, i), out(k, t, &info);
    if (IS("processtime")) return REF(time_process_time(mod, NULL));
    if (IS("processtimens")) return REF(time_process_time_ns(mod, NULL));
    if (IS("threadtime")) return REF(time_thread_time(mod, NULL));
    if (IS("threadtimens")) return REF(time_thread_time_ns(mod, NULL));
    if (IS("clockid")) { clockid_t c = 77; k = time_clockid_converter(obj, &c); return Py_BuildValue("(ii)", k, (int)c); }
    if (IS("gettime")) return REF(time_clock_gettime_impl(mod, (clockid_t)n));
    if (IS("gettimens")) return REF(time_clock_gettime_ns_impl(mod, (clockid_t)n));
    if (IS("settime")) return REF(time_clock_settime(mod, margs));
    if (IS("settimens")) return REF(time_clock_settime_ns(mod, margs));
    if (IS("getres")) return REF(time_clock_getres(mod, margs));
    if (IS("cpuclock")) return REF(time_pthread_getcpuclockid(mod, margs));
    if (IS("pause")) return Py_BuildValue("i", pysleep(n));
    if (IS("sleep")) return REF(time_sleep(mod, obj));
    if (IS("info")) return REF(time_get_clock_info(mod, margs));
    PyErr_SetString(PyExc_LookupError, f);
    return NULL;
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tmc_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tmc_shim(void) { return PyModule_Create(&shim_def); }
