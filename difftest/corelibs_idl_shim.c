/* The C side of difftest/corelibs_idl.py. It includes Python/importdl.c and Python/dynload_shlib.c of CPython 3.15.2 as they are, with stand-ins for the functions that they call: each tells the test its name and its arguments, and the test says what it answers and which exception it sets. There is one exception. PyUnicode_Check(), PyBytes_AS_STRING(), PyObject_TypeCheck(), PyModule_Check(), PyOS_snprintf() and strchr() are the real ones. A read from NULL is caught, and the answer is "crash". */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_call.h"
#include "pycore_fileutils.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_interp.h"
#include "pycore_moduleobject.h"
#include "pycore_pyerrors.h"
#include "pycore_pystate.h"
#include "pycore_runtime.h"
#include <dlfcn.h>
#include <setjmp.h>
#include <signal.h>
#include <stdbool.h>
#include <sys/stat.h>
#include <sys/types.h>

static PyObject *nul, *told, *exc, *raw_mark;
static PyObject raw;
static int number, flags;
static sigjmp_buf out_of_it;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* told(name, arguments, exception) gives (object, number, exception) */
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *o, *e, *t = args ? PyObject_CallFunction(told, "sNO", name, args, OBJ(exc)) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OiO", &o, &number, &e)) { PyErr_Print(); Py_FatalError("told"); }
    o = PTR(o); Py_XINCREF(o); Py_INCREF(e);
    exc = PTR(e);
    Py_DECREF(t);
    return o;
}
static int num(PyObject *o) { int n = number; Py_XDECREF(o); return n; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
static int here_matches(PyObject *c) { return exc && PyErr_GivenExceptionMatches(exc, c); }
static PyObject *here_raised(void) { PyObject *e = exc; exc = NULL; return e; }
static Py_ssize_t here_length(PyObject *o) { return NUM("length", "(O)", o); }
static Py_ssize_t here_find(PyObject *o, Py_UCS4 c, Py_ssize_t a, Py_ssize_t b, int d) { return NUM("findchar", "(OCnni)", o, (int)c, a, b, d); }
static PyObject *here_substring(PyObject *o, Py_ssize_t a, Py_ssize_t b) { return ASK("substring", "(Onn)", o, a, b); }
static PyObject *here_encode(PyObject *o, const char *c, const char *errors) { if (errors) abort(); return ASK("encode", "(Oy)", o, c); }
static PyObject *here_replace(PyObject *o, PyObject *name, const char *f, int a, int b) { if (strcmp(f, "cc") || PyUnicode_CompareWithASCIIString(name, "replace")) abort(); return ASK("replace", "(Occ)", o, a, b); }
static const char *here_utf8(PyObject *o) { return (const char *)(Py_ssize_t)NUM("utf8", "(O)", o); }
static PyObject *here_encodefs(PyObject *o) { return ASK("encodefs", "(O)", o); }
static PyObject *here_attr(PyObject *o, const char *t) { return ASK("attr", "(Oy)", o, t); }
static PyModuleDef *here_defof(PyObject *o) { return (PyModuleDef *)ASK("defof", "(O)", o); }
static PyObject *here_text(const char *f, const char *a, const char *b, const char *c, const char *d) { return ASK("text", "(yyyyy)", f, a, b, c, d); }
static PyObject *here_locale(const char *t, const char *e) { return ASK("decodelocale", "(yy)", t, e); }
static PyObject *here_str(const char *t) { return ASK("str", "(y)", t); }
static PyObject *here_decodefs(const char *t) { return ASK("decodefs", "(y)", t); }
static void here_settext(PyObject *c, const char *t) { if (c != PyExc_TypeError) abort(); NUM("typeerror", "(y)", t); }
/* PyErr_Format() reads its format first. */
static PyObject *here_format(PyObject *c, const char *f, const char *n) { if (!f) { raise(SIGSEGV); } if (c != PyExc_SystemError) abort(); NUM("format", "(yy)", f, n); return NULL; }
static PyObject *here_cause(PyObject *c, const char *f, const char *n) { if (c != PyExc_SystemError) abort(); NUM("fromcause", "(yy)", f, n); return NULL; }
static PyObject *here_importerror(PyObject *m, PyObject *n, PyObject *p) { NUM("importerror", "(OOO)", m, n, OBJ(p)); return NULL; }
static void here_drop(PyObject *o) { NUM("drop", "(O)", o); }
static int here_fstat(int f, struct _Py_stat_struct *s) { return NUM("fstat", "(i)", f); }
static void *here_dlopen(const char *p, int f) { return (void *)(Py_ssize_t)NUM("dlopen", "(yi)", p, f); }
static char *here_dlerror(void)
{
    static char keep[200];
    PyObject *o = ASK("dlerror", "()");
    if (!o) return NULL;
    PyOS_snprintf(keep, sizeof keep, "%s", PyBytes_AsString(o)); Py_DECREF(o);
    return keep;
}
static void *here_dlsym(void *h, const char *n) { return (void *)(Py_ssize_t)NUM("dlsym", "(iy)", (int)(Py_ssize_t)h, n); }
static const char *here_swap(const char *c) { return (const char *)(Py_ssize_t)NUM("swap", "(n)", (Py_ssize_t)c); }
static Py_ssize_t which_init;
static PyObject *init_it(void) { PyObject *o = ASK("init", "(n)", which_init); return o == raw_mark ? &raw : o; }

#undef Py_CLEAR
#define Py_CLEAR(f) do { PyObject *o_ = (PyObject *)(f); if (o_ != NULL) { (f) = NULL; here_drop(o_); } } while (0)
#undef _PyInterpreterState_GET
#define _PyInterpreterState_GET() NULL
#define PyErr_Occurred() exc
#define PyErr_Clear() (void)(exc = NULL)
#define PyErr_ExceptionMatches here_matches
#define PyErr_GetRaisedException here_raised
#define PyErr_SetRaisedException(e) (void)(exc = (e))
#define PyUnicode_GetLength here_length
#define PyUnicode_FindChar here_find
#define PyUnicode_Substring here_substring
#define PyUnicode_AsEncodedString here_encode
#define _PyObject_CallMethod here_replace
#define PyUnicode_AsUTF8 here_utf8
#undef PyUnicode_EncodeFSDefault
#define PyUnicode_EncodeFSDefault here_encodefs
#define PyObject_GetAttrString here_attr
#define _PyModule_GetDefOrNull here_defof
#define PyUnicode_FromFormat here_text
#define PyUnicode_DecodeLocale here_locale
#define PyUnicode_FromString here_str
#define PyUnicode_DecodeFSDefault here_decodefs
#define PyErr_SetString here_settext
#define PyErr_Format here_format
#define _PyErr_FormatFromCause here_cause
#define PyErr_SetImportError here_importerror
#define _PyImport_SwapPackageContext here_swap
#define _PyImport_GetDLOpenFlags(i) flags
#define _Py_fstat here_fstat
#undef fileno
#define fileno(f) ((int)(Py_ssize_t)(f))
#define dlopen here_dlopen
#define dlerror here_dlerror
#define dlsym here_dlsym
#define SOABI "test"
#include "Python/importdl.c"
#include "Python/dynload_shlib.c"
#undef PyUnicode_FromFormat
#undef PyErr_Occurred

typedef struct _Py_ext_module_loader_info info_t;
typedef struct _Py_ext_module_loader_result res_t;
static PyObject *prefix(const struct hook_prefixes *h) { return PyLong_FromLong(h == NULL ? 0 : h == &ascii_only_prefixes ? 1 : h == &nonascii_prefixes ? 2 : -1); }
static PyObject *info_shown(info_t *i) { return Py_BuildValue("(OOOOOiNn)", OBJ(i->filename), OBJ(i->filename_encoded), OBJ(i->name), OBJ(i->name_encoded), OBJ(i->path), (int)i->origin, prefix(i->hook_prefixes), (Py_ssize_t)i->newcontext); }
static PyObject *res_shown(res_t *r)
{
    if (r->err && r->err != &r->_err) abort();
    return Py_BuildValue("(OOiiO)", OBJ(r->def), OBJ(r->module), (int)r->kind, r->err ? (int)r->err->kind : -1, r->err ? OBJ(r->err->exc) : nul);
}
static void caught(int s) { siglongjmp(out_of_it, 1); }
/* run(function, name, filename, origin, info, result, kind, texts, file, p0, flags, exception, told): (answer, what is written, exception) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, origin, kind, fp; PyObject *name, *filename, *in, *re, *e, *out = NULL, *more = NULL; Py_ssize_t p0; const char *t1, *t2, *t3;
    if (!PyArg_ParseTuple(args, "iOOiOOi(yyy)iniOO", &which, &name, &filename, &origin, &in, &re, &kind, &t1, &t2, &t3, &fp, &p0, &flags, &e, &told)) return NULL;
    exc = PTR(e);
    info_t i = {0}, w; int pre, o; Py_ssize_t ctx;
    if (!PyArg_ParseTuple(in, "OOOOOiin", &i.filename, &i.filename_encoded, &i.name, &i.name_encoded, &i.path, &o, &pre, &ctx)) return NULL;
    i.filename = PTR(i.filename); i.filename_encoded = PTR(i.filename_encoded); i.name = PTR(i.name); i.name_encoded = PTR(i.name_encoded); i.path = PTR(i.path);
    i.origin = o; i.hook_prefixes = pre == 0 ? NULL : pre == 1 ? &ascii_only_prefixes : &nonascii_prefixes; i.newcontext = (const char *)ctx;
    res_t r = {0}, old_r; int ek, k; PyObject *ee, *d;
    if (!PyArg_ParseTuple(re, "OOiiO", &d, &r.module, &k, &ek, &ee)) return NULL;
    r.def = (PyModuleDef *)PTR(d); r.module = PTR(r.module); r.kind = k;
    if (ek >= 0) { r.err = &r._err; r._err.kind = ek; r._err.exc = PTR(ee); }
    memset(&w, 0xee, sizeof w); info_t old_w = w; memset(&old_r, 0xee, sizeof old_r);
    struct sigaction a = {.sa_handler = caught}, old[2];
    sigaction(SIGSEGV, &a, &old[0]); sigaction(SIGILL, &a, &old[1]);
    if (sigsetjmp(out_of_it, 1)) { out = PyUnicode_InternFromString("crash"); more = Py_NewRef(Py_None); goto done; }
    PyModInitFunction mi = (PyModInitFunction)77; PyModExportFunction me = (PyModExportFunction)77; const struct hook_prefixes *h = NULL;
#define RC(x) { int rc = (x); out = PyLong_FromLong(rc); more = memcmp(&w, &old_w, sizeof w) ? info_shown(&w) : Py_NewRef(Py_None); break; }
    switch (which) {
    case 0: { PyObject *x = get_encoded_name(name, &h); out = Py_NewRef(OBJ(x)); more = prefix(h); break; }
    case 1: _Py_ext_module_loader_info_clear(&i); out = Py_NewRef(Py_None); more = info_shown(&i); break;
    case 2: RC(_Py_ext_module_loader_info_init(&w, name, PTR(filename), origin))
    case 3: RC(_Py_ext_module_loader_info_init_for_builtin(&w, name))
    case 4: RC(_Py_ext_module_loader_info_init_for_core(&w, name))
    case 5: RC(_Py_ext_module_loader_info_init_from_spec(&w, name))
    case 6: _Py_ext_module_loader_result_clear(&r); out = Py_NewRef(Py_None); more = res_shown(&r); break;
    case 7: r.err = NULL; r._err.exc = NULL; _Py_ext_module_loader_result_set_error(&r, kind); out = Py_NewRef(Py_None); more = res_shown(&r); break;
    case 8: _Py_ext_module_loader_result_apply_error(&r, t1); out = Py_NewRef(Py_None); more = res_shown(&r); break;
    case 9: { dl_funcptr f = _PyImport_FindSharedFuncptr(t1, t2, t3, (FILE *)(Py_ssize_t)fp); out = PyLong_FromVoidPtr(f); more = Py_NewRef(Py_None); break; }
    case 10: { dl_funcptr f = findfuncptr(t1, t2, &i, (FILE *)(Py_ssize_t)fp); out = PyLong_FromVoidPtr(f); more = Py_NewRef(Py_None); break; }
    case 11: { int rc = _PyImport_GetModuleExportHooks(&i, (FILE *)(Py_ssize_t)fp, &mi, &me); out = PyLong_FromLong(rc); more = Py_BuildValue("(NN)", PyLong_FromVoidPtr(mi), PyLong_FromVoidPtr(me)); break; }
    case 12: { which_init = p0; int rc = _PyImport_RunModInitFunc(init_it, &i, &r); out = PyLong_FromLong(rc); more = res_shown(&r); break; }
    }
done:
    sigaction(SIGSEGV, &old[0], NULL); sigaction(SIGILL, &old[1], NULL);
    return Py_BuildValue("(NNO)", out, more, OBJ(exc));
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_idl_shim", NULL, -1, methods};
static PyModuleDef other = {PyModuleDef_HEAD_INIT, "other", NULL, 0, NULL};
PyMODINIT_FUNC PyInit_corelibs_idl_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type); raw_mark = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul); PyModule_AddObjectRef(m, "RAW", raw_mark);
    PyModule_AddObjectRef(m, "DEF", PyModuleDef_Init(&other));
    return m;
}
