/* The C side of difftest/corelibs_ptm.py: Python/pytime.c of CPython 3.15.2 as a whole, as it is. ptm_names.h gives each of its functions another name, so that none is taken for that of the interpreter. Only the functions of the system, and five of the C API, are stand-ins that tell each call. */
#define Py_BUILD_CORE 1
#include "ptm_names.h"
#include "Python.h"
#include "pycore_initconfig.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include "pycore_time.h"
#include <time.h>
#include <sys/time.h>
#include <errno.h>
#include <string.h>
#include <stdint.h>

static PyObject *the_log, *the_tape;
static Py_ssize_t at;
static void tell(PyObject *o) { if (!o || PyList_Append(the_log, o)) abort(); Py_DECREF(o); }
/* an answer of the system: (works, a, b, errno) */
static int answer(long long *a, long long *b)
{
    PyObject *e = PyErr_GetRaisedException();
    int ok, no;
    if (at >= PyList_GET_SIZE(the_tape) || !PyArg_ParseTuple(PyList_GET_ITEM(the_tape, at++), "pLLi", &ok, a, b, &no)) abort();
    PyErr_SetRaisedException(e);
    if (!ok) errno = no;
    return ok;
}
static int here_clock(const char *what, int i, struct timespec *t)
{
    long long a, b;
    tell(PyUnicode_FromFormat("%s %d", what, i));
    if (!answer(&a, &b)) return -1;
    t->tv_sec = a; t->tv_nsec = b;
    return 0;
}
static struct tm *here_tm(const char *what, const time_t *t, struct tm *tm)
{
    long long a, b;
    tell(PyUnicode_FromFormat("%s %lld %d", what, (long long)*t, errno));
    if (!answer(&a, &b)) return NULL;
    tm->tm_year = (int)a;
    return tm;
}
static PyObject *here_fromerrno(PyObject *c)
{
    int no = errno;
    if (c != PyExc_OSError) abort();
    tell(PyUnicode_FromString("fromerrno"));
    errno = no;
    return PyErr_SetFromErrno(c);
}
static long long here_ll(PyObject *o) { tell(PyUnicode_FromString("longlong")); return PyLong_AsLongLong(o); }
static double here_double(PyObject *o) { tell(PyUnicode_FromString("double")); return PyFloat_AsDouble(o); }
static PyObject *here_fromll(long long v)
{
    long long a, b;
    tell(PyUnicode_FromFormat("fromlonglong %lld", v));
    if (!answer(&a, &b)) { PyErr_NoMemory(); return NULL; }
    return PyLong_FromLongLong(v);
}

#define clock_gettime(i, t) here_clock("gettime", i, t)
#define clock_getres(i, t) here_clock("getres", i, t)
#define localtime_r(t, m) here_tm("localtime", t, m)
#define gmtime_r(t, m) here_tm("gmtime", t, m)
#define PyErr_SetFromErrno here_fromerrno
#define PyLong_AsLongLong here_ll
#define PyFloat_AsDouble here_double
#define PyLong_FromLongLong here_fromll
#include "Python/pytime.c"
#undef PyLong_AsLongLong
#undef PyFloat_AsDouble
#undef PyLong_FromLongLong

/* what an out parameter has before the call */
#define OLD 0x5a5a5a5a5a5a5a5aLL
static PyObject *num(long long v) { return v == OLD ? Py_NewRef(Py_None) : PyLong_FromLongLong(v); }
static PyObject *dbl(double d) { uint64_t u; memcpy(&u, &d, 8); return PyLong_FromUnsignedLongLong(u); }
/* A resolution that is not set: the bits of a NaN that no sum gives */
static double unset(void) { uint64_t n = 0x7ff8000000005e75; double d; memcpy(&d, &n, 8); return d; }
static int isunset(double d) { double n = unset(); return memcmp(&d, &n, 8) == 0; }
static PyObject *info(_Py_clock_info_t *i) { return i->implementation ? Py_BuildValue("(siiN)", i->implementation, i->monotonic, i->adjustable, isunset(i->resolution) ? Py_NewRef(Py_None) : dbl(i->resolution)) : Py_NewRef(Py_None); }

static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; long long a, b, c; int m, r, i, no; unsigned long long bits; PyObject *o, *exc, *out = NULL, *after;
    double d;
    if (!PyArg_ParseTuple(args, "sLLLippKOOOiO", &f, &a, &b, &c, &m, &r, &i, &bits, &o, &exc, &the_tape, &no, &the_log)) return NULL;
    memcpy(&d, &bits, 8);
    at = 0;
    long long t = OLD, u = OLD, v = OLD; int code, w = 77;
    time_t tt = OLD; long ll = OLD;
    _PyTimeFraction fr = {OLD, OLD};
    struct timespec ts = {OLD, OLD};
    struct timeval tv = {OLD, OLD};
    _Py_clock_info_t inf = {NULL, 77, 77, unset()}, *pi = i ? &inf : NULL;
    struct tm tm; tm.tm_year = 77;
    PyTime_t T = OLD, U = OLD;
    if (exc != Py_None) PyErr_SetRaisedException(Py_NewRef(exc));
    errno = no;
#define IS(n) (!strcmp(f, n))
#define SET(...) do { no = errno; after = PyErr_GetRaisedException(); out = Py_BuildValue(__VA_ARGS__); } while (0)
    if (IS("gcd")) { a = _PyTime_GCD(a, b); SET("(N)", num(a)); }
    else if (IS("fracset")) { code = _PyTimeFraction_Set(&fr, a, b); SET("(iNN)", code, num(fr.numer), num(fr.denom)); }
    else if (IS("resolution")) { fr.numer = a; fr.denom = b; d = _PyTimeFraction_Resolution(&fr); SET("(N)", dbl(d)); }
    else if (IS("timetoverflow")) { pytime_time_t_overflow(); SET("()"); }
    else if (IS("overflow")) { pytime_overflow(); SET("()"); }
    else if (IS("add")) { T = a; code = pytime_add(&T, b); SET("(Ni)", num(T), code); }
    else if (IS("Add")) { a = _PyTime_Add(a, b); SET("(N)", num(a)); }
    else if (IS("mulcheck")) { code = pytime_mul_check_overflow(a, b); SET("(i)", code); }
    else if (IS("mul")) { T = a; code = pytime_mul(&T, b); SET("(Ni)", num(T), code); }
    else if (IS("Mul")) { a = _PyTime_Mul(a, b); SET("(N)", num(a)); }
    else if (IS("fracmul")) { fr.numer = b; fr.denom = c; a = _PyTimeFraction_Mul(a, &fr); SET("(N)", num(a)); }
    else if (IS("astimet")) { a = _PyLong_AsTime_t(o); SET("(N)", num(a)); }
    else if (IS("fromtimet")) { PyObject *x = _PyLong_FromTime_t(a); SET("(N)", x ? x : Py_NewRef(Py_None)); }
    else if (IS("narrow")) { code = _PyTime_AsTime_t(a, &tt); SET("(iN)", code, num(tt)); }
    else if (IS("halfeven")) { d = pytime_round_half_even(d); SET("(N)", dbl(d)); }
    else if (IS("round")) { d = pytime_round(d, m); SET("(N)", dbl(d)); }
    else if (IS("doubleto")) { code = pytime_double_to_denominator(d, &tt, &ll, c, m); SET("(iNN)", code, num(tt), num(ll)); }
    else if (IS("objectto")) { code = pytime_object_to_denominator(o, &tt, &ll, c, m); SET("(iNN)", code, num(tt), num(ll)); }
    else if (IS("objecttotimet")) { code = _PyTime_ObjectToTime_t(o, &tt, m); SET("(iN)", code, num(tt)); }
    else if (IS("objecttotimespec")) { code = _PyTime_ObjectToTimespec(o, &tt, &ll, m); SET("(iNN)", code, num(tt), num(ll)); }
    else if (IS("objecttotimeval")) { code = _PyTime_ObjectToTimeval(o, &tt, &ll, m); SET("(iNN)", code, num(tt), num(ll)); }
    else if (IS("fromseconds")) { a = _PyTime_FromSeconds((int)a); SET("(N)", num(a)); }
    else if (IS("frommicroseconds")) { a = _PyTime_FromMicrosecondsClamp(a); SET("(N)", num(a)); }
    else if (IS("fromtimespec")) { ts.tv_sec = a; ts.tv_nsec = b; code = pytime_fromtimespec(&T, &ts, r); SET("(iN)", code, num(T)); }
    else if (IS("Fromtimespec")) { ts.tv_sec = a; ts.tv_nsec = b; code = _PyTime_FromTimespec(&T, &ts); SET("(iN)", code, num(T)); }
    else if (IS("fromtimeval")) { tv.tv_sec = a; tv.tv_usec = b; code = pytime_fromtimeval(&T, &tv, r); SET("(iN)", code, num(T)); }
    else if (IS("Fromtimeval")) { tv.tv_sec = a; tv.tv_usec = b; code = _PyTime_FromTimeval(&T, &tv); SET("(iN)", code, num(T)); }
    else if (IS("fromdouble")) { code = pytime_from_double(&T, d, m, c); SET("(iN)", code, num(T)); }
    else if (IS("fromobject")) { code = pytime_from_object(&T, o, m, c); SET("(iN)", code, num(T)); }
    else if (IS("fromsecondsobject")) { code = _PyTime_FromSecondsObject(&T, o, m); SET("(iN)", code, num(T)); }
    else if (IS("frommillisecondsobject")) { code = _PyTime_FromMillisecondsObject(&T, o, m); SET("(iN)", code, num(T)); }
    else if (IS("assecondsdouble")) { d = PyTime_AsSecondsDouble(a); SET("(N)", dbl(d)); }
    else if (IS("fromsecondsdouble")) { code = _PyTime_FromSecondsDouble(d, m, &T); SET("(iN)", code, num(T)); }
    else if (IS("divideup")) { a = pytime_divide_round_up(a, c); SET("(N)", num(a)); }
    else if (IS("divide")) { a = pytime_divide(a, c, m); SET("(N)", num(a)); }
    else if (IS("divmod")) { code = pytime_divmod(a, c, &T, &U); SET("(iNN)", code, num(T), num(U)); }
    else if (IS("asmicroseconds")) { a = _PyTime_AsMicroseconds(a, m); SET("(N)", num(a)); }
    else if (IS("asmilliseconds")) { a = _PyTime_AsMilliseconds(a, m); SET("(N)", num(a)); }
    else if (IS("timeval")) { code = pytime_as_timeval(a, &T, &w, m); SET("(iNi)", code, num(T), w); }
    else if (IS("timevalstruct")) { code = pytime_as_timeval_struct(a, &tv, m, r); SET("(iNN)", code, num(tv.tv_sec), num(tv.tv_usec)); }
    else if (IS("astimeval")) { code = _PyTime_AsTimeval(a, &tv, m); SET("(iNN)", code, num(tv.tv_sec), num(tv.tv_usec)); }
    else if (IS("astimevalclamp")) { _PyTime_AsTimeval_clamp(a, &tv, m); SET("(NN)", num(tv.tv_sec), num(tv.tv_usec)); }
    else if (IS("astimevaltimet")) { code = _PyTime_AsTimevalTime_t(a, &tt, &w, m); SET("(iNi)", code, num(tt), w); }
    else if (IS("timespec")) { code = pytime_as_timespec(a, &ts, r); SET("(iNN)", code, num(ts.tv_sec), num(ts.tv_nsec)); }
    else if (IS("astimespecclamp")) { _PyTime_AsTimespec_clamp(a, &ts); SET("(NN)", num(ts.tv_sec), num(ts.tv_nsec)); }
    else if (IS("astimespec")) { code = _PyTime_AsTimespec(a, &ts); SET("(iNN)", code, num(ts.tv_sec), num(ts.tv_nsec)); }
    else if (IS("system")) { code = py_get_system_clock(&T, pi, r); SET("(iNN)", code, num(T), info(&inf)); }
    else if (IS("time")) { code = PyTime_Time(&T); SET("(iN)", code, num(T)); }
    else if (IS("timeraw")) { code = PyTime_TimeRaw(&T); SET("(iN)", code, num(T)); }
    else if (IS("timewithinfo")) { code = _PyTime_TimeWithInfo(&T, pi); SET("(iNN)", code, num(T), info(&inf)); }
    else if (IS("init")) { struct _Py_time_runtime_state st, old; memset(&st, 90, sizeof st); old = st; PyStatus s = _PyTime_Init(&st); SET("(i)", s._type == _PyStatus_TYPE_OK && !memcmp(&st, &old, sizeof st)); }
    else if (IS("monotonic")) { code = py_get_monotonic_clock(&T, pi, r); SET("(iNN)", code, num(T), info(&inf)); }
    else if (IS("Monotonic")) { code = PyTime_Monotonic(&T); SET("(iN)", code, num(T)); }
    else if (IS("monotonicraw")) { code = PyTime_MonotonicRaw(&T); SET("(iN)", code, num(T)); }
    else if (IS("monotonicwithinfo")) { code = _PyTime_MonotonicWithInfo(&T, pi); SET("(iNN)", code, num(T), info(&inf)); }
    else if (IS("perfwithinfo")) { code = _PyTime_PerfCounterWithInfo(&T, pi); SET("(iNN)", code, num(T), info(&inf)); }
    else if (IS("perf")) { code = PyTime_PerfCounter(&T); SET("(iN)", code, num(T)); }
    else if (IS("perfraw")) { code = PyTime_PerfCounterRaw(&T); SET("(iN)", code, num(T)); }
    else if (IS("localtime")) { code = _PyTime_localtime(a, &tm); SET("(iN)", code, tm.tm_year == 77 ? Py_NewRef(Py_None) : PyLong_FromLong(tm.tm_year)); }
    else if (IS("gmtime")) { code = _PyTime_gmtime(a, &tm); SET("(iN)", code, tm.tm_year == 77 ? Py_NewRef(Py_None) : PyLong_FromLong(tm.tm_year)); }
    else if (IS("deadlineinit")) { a = _PyDeadline_Init(a); SET("(N)", num(a)); }
    else if (IS("deadlineget")) { a = _PyDeadline_Get(a); SET("(N)", num(a)); }
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    if (!out) return NULL;
    return Py_BuildValue("(NNin)", out, after ? after : Py_NewRef(Py_None), no, at);
}

static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ptm_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ptm_shim(void) { return PyModule_Create(&def); }
