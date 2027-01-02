/* The C side of difftest/corelibs_tmk.py: the conversions, strftime(), the time zone and the module of Modules/timemodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers. An object is a number as a pointer, but for None; the two blocks of memory of strftime() are here, with a number each. */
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

#include <wchar.h>

static PyObject *told;
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }
static PyObject *(*build)(const char *, ...) = Py_BuildValue;
/* an answer: a number, what is stored, nine ints, a text of wide characters, a time and its zone */
static long long V; static int XS[9]; static wchar_t WIDE[300]; static int WLEN; static struct tm TM;
static char *ring(const char *s) { static char r[64][64]; static int i; i = (i + 1) % 64; strcpy(r[i], s); return r[i]; }
static void read_tm(PyObject *l, PyObject *zone, struct tm *t)
{
    long long gmtoff; memset(t, 0, sizeof *t);
    if (!PyArg_ParseTuple(l, "iiiiiiiiiL", &t->tm_year, &t->tm_mon, &t->tm_mday, &t->tm_hour, &t->tm_min, &t->tm_sec, &t->tm_wday, &t->tm_yday, &t->tm_isdst, &gmtoff)) { PyErr_Print(); Py_FatalError("tm"); }
    t->tm_gmtoff = gmtoff;
    t->tm_zone = zone == Py_None ? NULL : ring(PyBytes_AS_STRING(zone));
}
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(); long long n; PyObject *xs, *w, *tm, *zone;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLO!O!O!O", &n, &V, &PyTuple_Type, &xs, &PyTuple_Type, &w, &PyTuple_Type, &tm, &zone)) { PyErr_Print(); Py_FatalError("told"); }
    for (int i = 0; i < 9; i++) XS[i] = (int)PyLong_AsLong(PyTuple_GET_ITEM(xs, i));
    WLEN = (int)PyTuple_GET_SIZE(w);
    for (int i = 0; i < WLEN; i++) WIDE[i] = (wchar_t)PyLong_AsLong(PyTuple_GET_ITEM(w, i));
    read_tm(tm, zone, &TM);
    if (PyErr_Occurred()) { PyErr_Print(); Py_FatalError("told"); }
    PyErr_SetRaisedException(e);
    errno = 55;
    return n;
}
#define T(...) tell(build(__VA_ARGS__))

/* the two blocks: outbuf and the format */
static wchar_t OUT[300], FORMAT[300]; static unsigned long long out_number, format_number;
static PyObject *chars;
static unsigned long long no(const void *o) { return o == Py_None ? 1 : o == (void *)OUT ? out_number : o == (void *)FORMAT ? format_number : (unsigned long long)(uintptr_t)o; }
#define N(o) no((const void *)(o))
static PyObject *object_of(long long n) { return n == 1 ? Py_None : (PyObject *)(uintptr_t)n; }
#define O(...) object_of(T(__VA_ARGS__))
static PyObject *list(const wchar_t *s, Py_ssize_t n) { PyObject *t = PyTuple_New(n); for (Py_ssize_t i = 0; i < n; i++) PyTuple_SET_ITEM(t, i, PyLong_FromLong((long)s[i])); return t; }
static PyObject *tm_(const struct tm *t) { return build("(iiiiiiiiiyL)", t->tm_year, t->tm_mon, t->tm_mday, t->tm_hour, t->tm_min, t->tm_sec, t->tm_wday, t->tm_yday, t->tm_isdst, t->tm_zone, (long long)t->tm_gmtoff); }
static long long bits(double d) { long long b; memcpy(&b, &d, 8); return b; }

static void *the_type(void);
static void *here_getstate(PyObject *m);
static void *here_malloc(size_t n) { format_number = T("sn", "malloc", (Py_ssize_t)n); return format_number ? FORMAT : NULL; }
static void *here_realloc(void *p, size_t n) { fatal(p && p != OUT); unsigned long long o = T("sKK", "realloc", N(p), (unsigned long long)n); if (o) out_number = o; return o ? OUT : NULL; }
static size_t here_wcsftime(wchar_t *b, size_t n, const wchar_t *f, const struct tm *t) { fatal(b != OUT); T("sKNN", "wcsftime", (unsigned long long)n, list(f, (Py_ssize_t)wcslen(f)), tm_(t)); wmemcpy(b, WIDE, WLEN); return WLEN; }
static PyObject *here_fromformat(const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *s = PyUnicode_FromFormatV(f, v);
    va_end(v);
    return O("sN", "str", s);
}
static PyObject *here_error(PyObject *c, const char *f, ...)
{
    va_list v; va_start(v, f);
    PyObject *s = PyUnicode_FromFormatV(f, v);
    va_end(v);
    T("ssN", "raise", ((PyTypeObject *)c)->tp_name, s);
    return NULL;
}
static PyObject *METHOD_ARGS;
static int here_parse(PyObject *args, const char *f, ...)
{
    va_list v; va_start(v, f); int r;
    if (args != METHOD_ARGS) {
        r = (int)T("sKs", "parseof", N(args), f);
        if (r) for (int i = 0; i < 9; i++) *va_arg(v, int *) = XS[i];
    }
    else {
        r = (int)T("ss", "parse", f);
        if (r && f[0] == 'U') *va_arg(v, PyObject **) = (PyObject *)8;
        if (r && V) *va_arg(v, PyObject **) = object_of(V);
    }
    va_end(v);
    return r;
}
static int here_unpack(PyObject *args, const char *n, Py_ssize_t a, Py_ssize_t b, PyObject **p) { fatal(args != METHOD_ARGS); int r = (int)T("ssnn", "unpack", n, a, b); if (r && V) *p = object_of(V); return r; }
static int here_tm(const char *what, time_t t, struct tm *p) { int e = errno; int r = (int)T("sL", what, (long long)t); fatal(what[0] == 'g' && e); *p = TM; return r; }
static time_t here_mktime(struct tm *t) { time_t r = T("sN", "mktime", tm_(t)); *t = TM; return r; }
static const char *here_utf8(PyObject *o) { return T("sK", "asutf8", N(o)) ? NULL : TM.tm_zone ? TM.tm_zone : ""; }
static int ints_are(const _PyTimeFraction *b);

#define PyArg_ParseTuple here_parse
#define PyArg_UnpackTuple here_unpack
#define _PyModule_GetState here_getstate
#define PyStructSequence_New(t) (fatal((void *)(t) != the_type()), O("(s)", "newstruct"))
#undef PyStructSequence_SET_ITEM
#define PyStructSequence_SET_ITEM(v, i, o) T("sKiK", "setitem", N(v), (int)(i), N(o))
#undef PyStructSequence_GET_ITEM
#define PyStructSequence_GET_ITEM(v, i) O("sKi", "getitem", N(v), (int)(i))
#define PyLong_FromLong(n) O("sL", "long", (long long)(n))
#define PyFloat_FromDouble(d) O("sL", "float", bits(d))
#define PyUnicode_DecodeLocale(z, e) (fatal(strcmp(e, "surrogateescape")), O("sy", "decodelocale", z))
#define PyUnicode_FromFormat here_fromformat
#undef Py_DECREF
#define Py_DECREF(o) here_decref(o)
static void here_decref(void *o);
#define time(p) (fatal((p) != NULL), (time_t)T("(s)", "time"))
#define _PyTime_ObjectToTime_t(o, t, r) ({ int r_ = (int)T("sKi", "totimet", N(o), (int)(r)); *(t) = V; r_; })
#define _PyTime_gmtime(t, p) here_tm("gmtime", t, p)
#define _PyTime_localtime(t, p) here_tm("localtime", t, p)
#define mktime here_mktime
#undef PyTuple_Check
#define PyTuple_Check(o) ((int)T("sK", "istuple", N(o)))
#undef Py_IS_TYPE
#define Py_IS_TYPE(o, t) (fatal((void *)(t) != the_type()), (int)T("sK", "isstruct", N(o)))
#define PyUnicode_AsUTF8 here_utf8
#define PyLong_AsLong(o) ((long)T("sK", "aslong", N(o)))
#define PyErr_Occurred() T("(s)", "occurred")
#define PyErr_SetString(c, t) T("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#define PyErr_Format here_error
#define PyErr_NoMemory() T("(s)", "nomemory")
#undef PyMem_Malloc
#define PyMem_Malloc here_malloc
#undef PyMem_Realloc
#define PyMem_Realloc here_realloc
#undef PyMem_Free
#define PyMem_Free(p) T("sK", "free", N(p))
#define wcsftime here_wcsftime
#define PyUnicode_FromWideChar(b, n) O("sN", "fromwide", list(b, (Py_ssize_t)(n)))
#undef PyUnicode_GET_LENGTH
#define PyUnicode_GET_LENGTH(o) (fatal((uintptr_t)(o) != 8), PyTuple_GET_SIZE(chars))
#undef PyUnicode_READ_CHAR
#define PyUnicode_READ_CHAR(o, i) ((Py_UCS4)(PyLong_AsLong)(PyTuple_GET_ITEM(chars, i)))
#define PyUnicodeWriter_Create(n) (fatal((n) != 0), (PyUnicodeWriter *)O("(s)", "writer"))
#define PyUnicodeWriter_WriteStr(w, o) ((int)T("sKK", "writestr", N(w), N(o)))
#define PyUnicodeWriter_WriteSubstring(w, o, i, j) ((int)T("sKKnn", "writesub", N(w), N(o), i, j))
#define PyUnicodeWriter_Finish(w) O("sK", "finish", N(w))
#define PyUnicodeWriter_Discard(w) T("sK", "discard", N(w))
#define PyImport_ImportModuleAttrString(m, n) O("sss", "importattr", m, n)
#define PyObject_Call(f, a, k) (fatal((k) != NULL), O("sKK", "call", N(f), N(a)))
#define PyImport_ImportModule(n) O("ss", "import", n)
#define tzset() T("(s)", "tzset")
#define PyModule_AddIntConstant(m, n, v) ((int)T("sKsL", "addint", N(m), n, (long long)(v)))
#define Py_BuildValue(f, a, b) (fatal(strcmp(f, "(zz)")), O("syy", "pair", a, b))
#define PyModule_Add(m, n, o) ({ unsigned long long o_ = N(o); (int)T("sKsK", "add", N(m), n, o_); })
#define PyModule_AddType(m, o) (fatal((void *)(o) != the_type()), (int)T("sKK", "addtype", N(m), N(o)))
#define PyStructSequence_NewType(d) (fatal((d) != &struct_time_type_desc), (PyTypeObject *)O("(s)", "newtype"))
#define _Py_GetTicksPerSecond(p) ({ int r_ = (int)T("(s)", "ticks"); *(p) = V; r_; })
#define _PyTimeFraction_Set(b, n, d) ((int)T("siLL", "fraction", ints_are(b), (long long)(n), (long long)(d)))
#define PyModuleDef_Init(d) O("ss", "moduledef", (d)->m_name)
#define PyInit_time here_init
#include "Modules/timemodule.c"
#undef Py_BuildValue
#undef PyArg_ParseTuple
#undef PyErr_SetString
#undef PyTuple_Check

static time_module_state the_state; static int clearing;
static void *the_type(void) { return the_state.struct_time_type; }
static void *here_getstate(PyObject *m) { T("sK", "modulestate", N(m)); return &the_state; }
static void here_decref(void *o) { fatal(clearing && the_state.struct_time_type != NULL); T("sK", "decref", N(o)); }
static int ints_are(const _PyTimeFraction *b) { fatal(b != &the_state.clock_base && b != &the_state.times_base); return b == &the_state.times_base; }

/* run(told, name, n, object, characters, time, zone): the answer */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; long long n; unsigned long long o; PyObject *r, *tmt, *zone; int k; struct tm t;
    if (!PyArg_ParseTuple(args, "OsLKO!OO", &told, &f, &n, &o, &PyTuple_Type, &chars, &tmt, &zone)) return NULL;
    read_tm(tmt, zone, &t);
    memset(&the_state, 0, sizeof the_state); clearing = 0;
    the_state.struct_time_type = (PyTypeObject *)7;
    PyObject *object = object_of(o), *mod = (PyObject *)9, *margs = METHOD_ARGS = (PyObject *)6;
#define IS(x) (!strcmp(f, x))
#define REF(x) (r = (x), build("K", no(r)))
#define STATE(k) build("(iK)", k, no(the_state.struct_time_type))
    if (IS("tuple")) return REF(tmtotuple(&the_state, &t));
    if (IS("seconds")) { time_t w = 0; k = parse_time_t_args(margs, "|O:some", &w); return build("(iL)", k, (long long)w); }
    if (IS("gmtime")) return REF(time_gmtime(mod, margs));
    if (IS("localtime")) return REF(time_localtime(mod, margs));
    if (IS("fromtuple")) return gettmarg(&the_state, object, &t, "iiiiiiiii;some text") ? tm_(&t) : build("i", 0);
    if (IS("check")) return checktm(&t) ? tm_(&t) : build("i", 0);
    if (IS("grow")) {
        wchar_t *b = o ? OUT : NULL; size_t size = (size_t)n; Py_ssize_t l = PyTuple_GET_SIZE(chars); out_number = o;
        for (Py_ssize_t i = 0; i < l; i++) FORMAT[i] = (wchar_t)(PyLong_AsLong)(PyTuple_GET_ITEM(chars, i));
        FORMAT[l] = 0;
        r = time_strftime1(&b, &size, FORMAT, (size_t)l, &t);
        return build("(KKK)", no(r), no(b), (unsigned long long)size);
    }
    if (IS("strftime")) return REF(time_strftime(mod, margs));
    if (IS("strptime")) return REF(time_strptime(mod, object));
    if (IS("asctimeof")) return REF(_asctime(&t));
    if (IS("asctime")) return REF(time_asctime(mod, margs));
    if (IS("ctime")) return REF(time_ctime(mod, margs));
    if (IS("mktime")) return REF(time_mktime(mod, object));
    if (IS("zone")) { char z[20]; memset(z, 'x', 20); get_zone(z, (int)n, &t); fatal(z[n] != 'x'); z[n] = 0; return build("y", z); }
    if (IS("gmtoff")) return build("L", (long long)get_gmtoff((time_t)n, &t));
    if (IS("initzone")) return build("i", init_timezone(mod));
    if (IS("tzset")) return REF(time_tzset(mod, NULL));
    the_state.struct_time_type = (PyTypeObject *)object;
    if (IS("exec")) { k = time_exec(mod); return STATE(k); }
    clearing = 1;
    if (IS("clear")) { k = time_module_clear(mod); return STATE(k); }
    if (IS("free")) { time_module_free(mod); return STATE(-12345); }
    if (IS("init")) return REF(here_init());
    PyErr_SetString(PyExc_LookupError, f);
    return NULL;
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tmk_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tmk_shim(void) { return PyModule_Create(&shim_def); }
