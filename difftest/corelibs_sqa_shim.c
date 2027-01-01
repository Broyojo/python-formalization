/* The C side of difftest/corelibs_sqa.py, corelibs_sin.py and corelibs_sag.py. It includes the source Python/sysmodule.c of CPython 3.15.2, in which each function that the tested ones call is a stand-in: it tells the test its name and its arguments, and the test says what it answers and which exception it sets. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define ABIFLAGS "t"
#define PLATLIBDIR "lib"
#define MULTIARCH "x86_64-linux-gnu"
/* The names that the interpreter exports would be looked up there, not here. */
#define PySys_SetPath tested_PySys_SetPath
#define PySys_GetOptionalAttr tested_PySys_GetOptionalAttr
#define PySys_SetArgvEx tested_PySys_SetArgvEx
#define PySys_SetArgv tested_PySys_SetArgv
#define _PySys_ReadPreinitWarnOptions tested__PySys_ReadPreinitWarnOptions
#define _PySys_ReadPreinitXOptions tested__PySys_ReadPreinitXOptions
#define _PySys_UpdateConfig tested__PySys_UpdateConfig
#define _PySys_Create tested__PySys_Create
#define _PySys_FiniTypes tested__PySys_FiniTypes
#include "Python.h"
#include "pycore_audit.h"
#include "pycore_call.h"
#include "pycore_ceval.h"
#include "pycore_frame.h"
#include "pycore_import.h"
#include "pycore_initconfig.h"
#include "pycore_interpframe.h"
#include "pycore_long.h"
#include "pycore_modsupport.h"
#include "pycore_namespace.h"
#include "pycore_object.h"
#include "pycore_optimizer.h"
#include "pycore_pathconfig.h"
#include "pycore_pyerrors.h"
#include "pycore_pylifecycle.h"
#include "pycore_pymath.h"
#include "pycore_pymem.h"
#include "pycore_pystate.h"
#include "pycore_pystats.h"
#include "pycore_runtime.h"
#include "pycore_structseq.h"
#include "pycore_sysmodule.h"
#include "pycore_unicodeobject.h"
#include "pydtrace.h"
#include "osdefs.h"
#include <setjmp.h>

static PyObject *nul, *told, *realdict;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
static PyConfig testconfig;
/* ask(name, format, ...): told(name, arguments) gives (answer, exception or None). The exception that was set stays, or this one comes in its place. NULL for the object shim.NULL. */
static PyObject *ask(const char *name, const char *format, ...)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    PyObject *old = PyErr_GetRaisedException(), *dict = interp->sysdict, *a, *e;
    interp->sysdict = realdict;
    va_list v; va_start(v, format);
    PyObject *args = Py_VaBuildValue(format, v);
    va_end(v);
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : Py_None) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OO", &a, &e)) { PyErr_Print(); Py_FatalError("told"); }
    a = PTR(a); Py_XINCREF(a);
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    Py_DECREF(t);
    PyErr_SetRaisedException(old);
    interp->sysdict = dict;
    return a;
}
static long asknum(PyObject *o) { PyObject *e = PyErr_GetRaisedException(); long r = PyLong_AsLong(o); Py_DECREF(o); PyErr_SetRaisedException(e); return r; }
#define NUM(...) asknum(ask(__VA_ARGS__))
#define VOID(...) ((void)asknum(ask(__VA_ARGS__)))
static const char *file(FILE *f) { return f == stdin ? "stdin" : f == stderr ? "stderr" : "file"; }

/* corelibs_sqa.py */
Py_ssize_t here_blocks(void) { return NUM("blocks", "()"); }
Py_ssize_t here_immortal(void) { return NUM("immortal", "()"); }
Py_ssize_t here_interned(void) { return NUM("interned", "()"); }
int here_mallocstats(FILE *f) { return NUM("mallocstats", "(s)", file(f)); }
int here_fputc(int c, FILE *f) { return NUM("fputc", "(is)", c, file(f)); }
void here_typestats(FILE *f) { VOID("typestats", "(s)", file(f)); }
int here_warn(PyObject *c, const char *t, Py_ssize_t n) { return NUM("warn", "(Osn)", c, t, n); }
unsigned here_cleartypes(void) { return NUM("cleartypes", "()"); }
int here_runfile(FILE *f, const char *n, int c, PyCompilerFlags *x) { return NUM("runfile", "(ssiii)", file(f), n, c, x->cf_flags, x->cf_feature_version); }
FILE *here_fopen(PyObject *p, const char *m) { PyObject *o = ask("fopen", "(Os)", p, m); Py_XDECREF(o); return o ? stdout : NULL; }
int here_dump(FILE *f) { return NUM("dump", "(s)", file(f)); }
int here_fclose(FILE *f) { return NUM("fclose", "(s)", file(f)); }
int here_setfilter(PyObject *o) { return NUM("setfilter", "(O)", o); }
PyObject *here_getfilter(void) { return ask("getfilter", "()"); }
int here_setmode(PyImport_LazyImportsMode m) { return NUM("setmode", "(i)", (int)m); }
PyImport_LazyImportsMode here_getmode(void) { return NUM("getmode", "()"); }
PyHash_FuncDef *here_funcdef(void)
{
    static char room[sizeof(PyHash_FuncDef)];
    PyObject *o = ask("funcdef", "()");
    PyHash_FuncDef d = {NULL, PyBytes_AS_STRING(PyTuple_GET_ITEM(o, 0)), PyLong_AsLong(PyTuple_GET_ITEM(o, 1)), PyLong_AsLong(PyTuple_GET_ITEM(o, 2))};
    memcpy(room, &d, sizeof(d));
    return (PyHash_FuncDef *)room;
}
/* Objects that are made */
PyObject *here_str(const char *t) { return ask("str", "(y)", t); }
PyObject *here_long(long n) { return ask("long", "(l)", n); }
PyObject *here_ssize(Py_ssize_t n) { return ask("ssize", "(n)", n); }
PyObject *here_newseq(PyTypeObject *t);
void here_setseq(PyObject *o, Py_ssize_t i, PyObject *v) { VOID("setitem", "(OnO)", o, i, OBJ(v)); Py_XDECREF(v); }
/* Only a new one is read, and it is empty. */
PyObject *here_getseq(PyObject *o, Py_ssize_t i) { return NULL; }
PyObject *here_wstr(const wchar_t *t, Py_ssize_t n) { return ask("wstr", "(N)", PyUnicode_FromWideChar(t, n)); }
PyObject *here_newlist(Py_ssize_t n) { return ask("newlist", "(n)", n); }
void here_setlist(PyObject *o, Py_ssize_t i, PyObject *v) { VOID("setitem", "(OnO)", o, i, OBJ(v)); Py_XDECREF(v); }

/* corelibs_sin.py */
PyObject *here_getkey(PyObject *o, const char *k) { return ask("getkey", "(Os)", o, k); }
int here_setkey(PyObject *o, const char *k, PyObject *v) { return NUM("setkey", "(OsO)", o, k, v); }
int here_setobj(PyObject *o, PyObject *k, PyObject *v) { return NUM("setkey", "(OOO)", o, k, v); }
PyObject *here_build(const char *f, const char *a, const char *b, const char *c) { return ask("build", "(ssss)", f, a, b, c); }
PyObject *here_monitoring(void) { return ask("monitoring", "()"); }
PyObject *here_make(const char *name) { return ask(name, "()"); }
int here_init(PyInterpreterState *interp, PyTypeObject *t, PyStructSequence_Desc *d, unsigned long flags);
int here_sort(PyObject *l) { return NUM("sort", "(O)", l); }
PyObject *here_astuple(PyObject *l) { return ask("astuple", "(O)", l); }
PyObject *here_newtuple(Py_ssize_t n) { return ask("newtuple", "(n)", n); }
PyObject *here_call(PyObject *f, const char *format, PyObject *a) { return ask("call", "(OsO)", f, format, a); }
PyObject *here_namespace(PyObject *d) { return ask("namespace", "(O)", d); }
static PyObject *strings(const PyWideStringList *l)
{
    PyObject *t = PyTuple_New(l->length);
    for (Py_ssize_t i = 0; i < l->length; i++) PyTuple_SET_ITEM(t, i, PyUnicode_FromWideChar(l->items[i], -1));
    return t;
}
PyObject *here_aslist(const PyWideStringList *l) { return ask("aslist", "(N)", strings(l)); }
PyObject *here_xoptions(const PyConfig *c) { return ask("xoptions", "(N)", strings(&c->xoptions)); }
static wchar_t *stdlibdir;
const wchar_t *here_stdlibdir(void) { return stdlibdir; }
int here_fileno(FILE *f) { return NUM("fileno", "(s)", file(f)); }
PyObject *here_printer(int fd) { return ask("printer", "(i)", fd); }
PyObject *here_module(PyModuleDef *d, int v) { return ask("module", "(ssi)", d->m_name, d->m_doc ? "doc" : "no doc", v); }
PyObject *here_moduledict(PyObject *m) { PyObject *o = ask("moduledict", "(O)", m); Py_XDECREF(o); return o; }
PyObject *here_copy(PyObject *d) { return ask("copy", "(O)", d); }
int here_fixup(PyThreadState *t, PyObject *m, const char *n, PyObject *d) { return NUM("fixup", "(OsO)", m, n, d); }
void here_fini(PyInterpreterState *interp, PyTypeObject *t);

/* corelibs_sag.py */
void here_runtime(void) { Py_XDECREF(ask("runtime", "()")); }
/* What was given and not taken back; the entries among it */
static void *given[200]; static int isentry[200], ngiven;
static void *give(size_t n, int entry) { void *p = PyMem_RawCalloc(1, n); given[ngiven] = p; isentry[ngiven++] = entry; return p; }
static wchar_t *givetext(const wchar_t *t) { wchar_t *c = give((wcslen(t) + 1) * sizeof(wchar_t), 0); return wcscpy(c, t); }
void *here_calloc(size_t n, size_t size) { return NUM("calloc", "()") ? give(n * size, 1) : NULL; }
wchar_t *here_wcsdup(const wchar_t *t) { return NUM("wcsdup", "(N)", PyUnicode_FromWideChar(t, -1)) ? givetext(t) : NULL; }
void here_free(void *p)
{
    int i = 0;
    while (i < ngiven && given[i] != p) i++;
    if (i == ngiven) Py_FatalError("free");
    VOID("free", "(N)", isentry[i] ? PyUnicode_FromString("an entry") : PyUnicode_FromWideChar(p, -1));
    given[i] = given[--ngiven]; isentry[i] = isentry[ngiven];
    PyMem_RawFree(p);
}
PyStatus here_append(PyWideStringList *l, const wchar_t *t)
{
    if (!NUM("append", "(sN)", l == &testconfig.xoptions ? "xoptions" : "options", PyUnicode_FromWideChar(t, -1))) return (PyStatus){._type = _PyStatus_TYPE_ERROR, .func = "told", .err_msg = "no"};
    return (PyStatus){._type = _PyStatus_TYPE_OK};
}
/* An answer of a number and an object; the exception that is set stays */
static int pair(PyObject *o, PyObject **p) { PyObject *e = PyErr_GetRaisedException(), *v; int r; if (!PyArg_ParseTuple(o, "iO", &r, &v)) Py_FatalError("pair"); *p = Py_XNewRef(PTR(v)); PyErr_SetRaisedException(e); return r; }
int here_path0(const PyWideStringList *l, PyObject **p)
{
    return pair(ask("path0", "(N)", strings(l)), p);
}
int here_insert(PyObject *l, Py_ssize_t i, PyObject *v) { return NUM("insert", "(OnO)", l, i, v); }
PyObject *here_intern(const char *t) { return ask("intern", "(s)", t); }
int here_getref(PyObject *d, PyObject *k, PyObject **v) { return pair(ask("getref", "(OO)", d, k), v); }
static jmp_buf fatal;
static char fataltext[200];
void here_fatal(const char *func, const char *text) { if (!strncmp(func, "tested_", 7)) func += 7; snprintf(fataltext, 200, "%s: %s", func, text); longjmp(fatal, 1); }

#define _Py_GetGlobalAllocatedBlocks here_blocks
#define _PyUnicode_InternedSize_Immortal here_immortal
#define _PyUnicode_InternedSize here_interned
#define _PyObject_DebugMallocStats here_mallocstats
#undef fputc
#define fputc here_fputc
#define _PyObject_DebugTypeStats here_typestats
#define PyErr_WarnEx here_warn
#define PyType_ClearCache here_cleartypes
#undef PyRun_AnyFileExFlags
#define PyRun_AnyFileExFlags here_runfile
#define Py_fopen here_fopen
#define _PyDumpExecutors here_dump
#define fclose here_fclose
#define PyImport_SetLazyImportsFilter here_setfilter
#define PyImport_GetLazyImportsFilter here_getfilter
#define PyImport_SetLazyImportsMode here_setmode
#define PyImport_GetLazyImportsMode here_getmode
#define PyHash_GetFuncDef here_funcdef
#define PyUnicode_FromString here_str
#define PyLong_FromLong here_long
#define PyLong_FromSsize_t here_ssize
#define PyStructSequence_New here_newseq
#undef PyStructSequence_SET_ITEM
#define PyStructSequence_SET_ITEM here_setseq
#undef PyStructSequence_GET_ITEM
#define PyStructSequence_GET_ITEM here_getseq
#define PyUnicode_FromWideChar here_wstr
#define PyList_New here_newlist
#undef PyList_SET_ITEM
#define PyList_SET_ITEM(o, i, v) here_setlist(o, i, v)
#define PyMapping_GetItemString here_getkey
#define PyDict_SetItemString here_setkey
#define PyDict_SetItem here_setobj
#define Py_BuildValue(f, a, b, c) here_build(f, (const char *)(a), (const char *)(b), (const char *)(c))
#define PyFloat_GetInfo() here_make("floatinfo")
#define PyLong_GetInfo() here_make("intinfo")
#define PyThread_GetInfo() here_make("threadinfo")
#define PyDict_New() here_make("newdict")
#define _PyImport_GetBuiltinModuleNames() here_make("builtinnames")
#define _PyStructSequence_InitBuiltin(i, t, d) here_init(i, t, d, 0)
#define _PyStructSequence_InitBuiltinWithFlags here_init
#define PyList_Sort here_sort
#define PyList_AsTuple here_astuple
#define PyTuple_New here_newtuple
#undef PyTuple_SET_ITEM
#define PyTuple_SET_ITEM(o, i, v) here_setlist(o, i, v)
#undef PyObject_CallFunction
#define PyObject_CallFunction here_call
#define _PyNamespace_New here_namespace
#define _PyWideStringList_AsList here_aslist
#define _PyConfig_CreateXOptionsDict here_xoptions
#define _Py_GetStdlibDir here_stdlibdir
#undef fileno
#define fileno here_fileno
#define PyFile_NewStdPrinter here_printer
#define _PyModule_CreateInitialized here_module
#define PyModule_GetDict here_moduledict
#define PyDict_Copy here_copy
#define _PyImport_InitModules(i) here_lent("modules")
#define _PyImport_InitLazyModules(i) here_lent("lazymodules")
#define _PyImport_FixupBuiltin here_fixup
#define _Py_CreateMonitoringObject here_monitoring
#define _PyStructSequence_FiniBuiltin here_fini
#define Py_GetVersion() "VERSION"
#define Py_GetCopyright() "COPYRIGHT"
#define Py_GetPlatform() "PLATFORM"
#define _Py_gitidentifier() "GITID"
#define _Py_gitversion() "GITVERSION"
#define _PYTHONFRAMEWORK "FRAMEWORK"
#define _PyInterpreterState_GetConfig(i) (&testconfig)
#define _Py_GetConfig() (&testconfig)
#define _PyRuntime_Initialize here_runtime
#define _PyMem_DefaultRawCalloc here_calloc
#define _PyMem_DefaultRawWcsdup here_wcsdup
#define _PyMem_DefaultRawFree here_free
#define PyWideStringList_Append here_append
#define _PyPathConfig_ComputeSysPath0 here_path0
#define PyList_Insert here_insert
#define PyUnicode_InternFromString here_intern
#define PyDict_GetItemRef here_getref
#undef Py_FatalError
#define Py_FatalError(text) here_fatal(__func__, text)
/* The answer is a borrowed reference; the test keeps the object. */
static PyObject *here_lent(const char *name) { PyObject *o = ask(name, "()"); Py_XDECREF(o); return o; }
/* The table of names is cut after `names` items. */
static Py_ssize_t names = 3;
static Py_ssize_t here_length(const char *a, Py_ssize_t n) { return strcmp(a, "_Py_stdlib_module_names") || n < names ? n : names; }
#undef Py_ARRAY_LENGTH
#define Py_ARRAY_LENGTH(a) here_length(#a, sizeof(a) / sizeof((a)[0]))
#include "Python/sysmodule.c"
#undef PyUnicode_FromWideChar
#undef Py_BuildValue
#undef PyTuple_SET_ITEM
#undef PyTuple_New
#undef PyObject_CallFunction
#undef PyList_New
#undef PyLong_FromLong
#undef PyLong_FromSsize_t
#undef PyUnicode_FromString
#undef PyDict_SetItem
#undef PyDict_SetItemString
#undef Py_FatalError

static const char *kind(PyTypeObject *t) { return t == &Hash_InfoType ? "hash_info" : t == &VersionInfoType ? "version_info" : t == &FlagsType ? "flags" : t == &AsyncGenHooksType ? "asyncgen_hooks" : "?"; }
static const char *kindd(PyStructSequence_Desc *t) { return t == &hash_info_desc ? "hash_info" : t == &version_info_desc ? "version_info" : t == &flags_desc ? "flags" : t == &asyncgen_hooks_desc ? "asyncgen_hooks" : "?"; }
PyObject *here_newseq(PyTypeObject *t) { return ask("newseq", "(s)", kind(t)); }
int here_init(PyInterpreterState *interp, PyTypeObject *t, PyStructSequence_Desc *d, unsigned long flags) { return NUM("init", "(ssk)", kind(t), kindd(d), flags); }
void here_fini(PyInterpreterState *interp, PyTypeObject *t) { VOID("fini", "(s)", kind(t)); }

_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
_PyPerf_Callbacks _Py_perfmap_callbacks, _Py_perfmap_jit_callbacks;
static PyObject *result(Py_ssize_t r, PyObject *out)
{
    PyObject *exc = PyErr_GetRaisedException();
    return Py_BuildValue("nNN", r, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None));
}
/* quick(which, pending, number, object, (finalizing, cpu_count, jit, executor), told): (number, object or NULL, exception or None) */
static PyObject *quick(PyObject *self, PyObject *args)
{
    PyObject *pending, *o, *out = NULL; int which, n, fin, cpu, jit, ex; Py_ssize_t r = 0;
    if (!PyArg_ParseTuple(args, "iOiO(iiii)O", &which, &pending, &n, &o, &fin, &cpu, &jit, &ex, &told)) return NULL;
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    void *oldex = t->current_executor; int oldjit = interp->jit;
    realdict = interp->sysdict;
    testconfig.cpu_count = cpu; interp->jit = jit; t->current_executor = ex ? (void *)nul : NULL;
    if (fin) _PyRuntimeState_SetFinalizing(&_PyRuntime, t);
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    switch (which) {
    case 0: r = sys_getallocatedblocks_impl(NULL); break;
    case 1: r = sys_getunicodeinternedsize_impl(NULL, n); break;
    case 2: out = sys__debugmallocstats_impl(NULL); break;
    case 3: out = sys__clear_type_cache_impl(NULL); break;
    case 4: out = sys__clear_internal_caches_impl(NULL); break;
    case 5: out = sys_is_finalizing_impl(NULL); break;
    case 6: r = sys__get_cpu_count_config_impl(NULL); break;
    case 7: out = sys__baserepl_impl(NULL); break;
    case 8: r = sys__is_gil_enabled_impl(NULL); break;
    case 9: out = sys__dump_tracelets_impl(NULL, o); break;
    case 10: r = _jit_is_available_impl(NULL); break;
    case 11: r = _jit_is_enabled_impl(NULL); break;
    case 12: r = _jit_is_active_impl(NULL); break;
    case 13: out = sys_set_lazy_imports_filter_impl(NULL, o); break;
    case 14: out = sys_get_lazy_imports_filter_impl(NULL); break;
    case 15: out = sys_set_lazy_imports_impl(NULL, o); break;
    case 16: out = sys_get_lazy_imports_impl(NULL); break;
    case 17: out = get_hash_info(t); break;
    }
    if (fin) _PyRuntimeState_SetFinalizing(&_PyRuntime, NULL);
    interp->jit = oldjit; t->current_executor = oldex;
    return result(r, out);
}
static wchar_t *wide(PyObject *o) { return o == Py_None ? NULL : PyUnicode_AsWideCharString(o, NULL); }
static void widelist(PyWideStringList *l, PyObject *t)
{
    l->length = PyTuple_GET_SIZE(t);
    l->items = PyMem_Calloc(l->length + 1, sizeof(wchar_t *));
    for (Py_ssize_t i = 0; i < l->length; i++) l->items[i] = wide(PyTuple_GET_ITEM(t, i));
}
static void freelist(PyWideStringList *l) { for (Py_ssize_t i = 0; i < l->length; i++) PyMem_Free(l->items[i]); PyMem_Free(l->items); }
static PyObject *entries(_Py_PreInitEntry e)
{
    PyObject *l = PyList_New(0);
    for (; e; e = e->next) PyList_Append(l, PyUnicode_FromWideChar(e->value, -1));
    return l;
}
static PyObject *status(PyStatus s)
{
    if (s._type == _PyStatus_TYPE_OK) return PyUnicode_FromString("OK");
    return PyUnicode_FromFormat("%s: %s", strncmp(s.func, "tested_", 7) ? s.func : s.func + 7, s.err_msg);
}
/* argv(which, pending, dict of sys or NULL, entries, text, number, arguments or NULL, update, isolated, told): (text or number, object or NULL, exception or None, the entries, those of the other list, what was given and is not reached from them) */
static PyObject *argv(PyObject *self, PyObject *args)
{
    PyObject *pending, *dict, *list, *text, *av; int which, n, update, isolated;
    PyObject *volatile out = NULL, *volatile end = NULL;
    if (!PyArg_ParseTuple(args, "iOOOOiOiiO", &which, &pending, &dict, &list, &text, &n, &av, &update, &isolated, &told)) return NULL;
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    realdict = interp->sysdict;
    int oldiso = Py_IsolatedFlag;
    wchar_t *w = wide(text);
    PyWideStringList l = {0}, options = {0};
    if (av != nul) widelist(&l, av);
    ngiven = 0;
    _Py_PreInitEntry first = NULL, *last = &first, x;
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(list); i++) { wchar_t *v = wide(PyTuple_GET_ITEM(list, i)); *last = give(sizeof(**last), 1); (*last)->value = givetext(v); last = &(*last)->next; PyMem_Free(v); }
    wchar_t other[] = L"other"; struct _preinit_entry o = {other, NULL};
    _preinit_warnoptions = which == 4 ? &o : first; _preinit_xoptions = which == 4 ? first : &o;
    interp->sysdict = PTR(dict);
    Py_IsolatedFlag = isolated;
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    if (setjmp(fatal)) end = PyUnicode_FromString(fataltext);
    else switch (which) {
    case 0: x = _alloc_preinit_entry(w); end = x ? PyUnicode_FromWideChar(x->value, -1) : PyUnicode_FromString("NULL"); if (x && x->next) Py_FatalError("next"); if (x) ngiven -= 2; break;
    case 1: end = PyUnicode_FromFormat("%d", _append_preinit_entry(&_preinit_warnoptions, w)); break;
    case 2: _clear_preinit_entries(&_preinit_warnoptions); end = PyUnicode_FromString("-"); break;
    case 3: end = status(_PySys_ReadPreinitWarnOptions(&options)); break;
    case 4: end = status(_PySys_ReadPreinitXOptions(&testconfig)); break;
    case 5: out = makepathobject(w, n); break;
    case 6: PySys_SetPath(w); break;
    case 7: out = make_sys_argv(n, l.items); break;
    case 8: PySys_SetArgvEx(n, av == nul ? NULL : l.items, update); break;
    case 9: PySys_SetArgv(n, av == nul ? NULL : l.items); break;
    }
    interp->sysdict = realdict;
    Py_IsolatedFlag = oldiso;
    PyObject *exc = PyErr_GetRaisedException();
    PyObject *a = entries(which == 4 ? _preinit_xoptions : _preinit_warnoptions), *b = entries(which == 4 ? _preinit_warnoptions : _preinit_xoptions);
    if (!end) end = PyUnicode_FromString(which > 5 && which != 7 ? "returns" : "-");
    _preinit_warnoptions = _preinit_xoptions = NULL;
    int left = ngiven - 2 * PyList_GET_SIZE(a);
    while (ngiven) PyMem_RawFree(given[--ngiven]);
    PyMem_Free(w);
    freelist(&l);
    return Py_BuildValue("NNNNNi", end, out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), a, b, left);
}
/* start(which, pending, whole numbers of the configuration, texts, (module_search_paths, argv, orig_argv, warnoptions, xoptions), cache tag, how many names, dict, object, told): (text, object or NULL, exception or None, interp->sysdict and sysdict_copy as the function leaves them) */
static PyObject *start(PyObject *self, PyObject *args)
{
    PyObject *pending, *ints, *texts, *lists, *dict, *o, *out = NULL, *end = NULL, *mod = NULL; const char *tag; int which, r = 0;
    if (!PyArg_ParseTuple(args, "iOOOOznOOO", &which, &pending, &ints, &texts, &lists, &tag, &names, &dict, &o, &told)) return NULL;
    PyThreadState *t = PyThreadState_Get();
    PyInterpreterState *interp = t->interp;
    PyConfig *c = &testconfig;
    int *fields[] = {&c->parser_debug, &c->inspect, &c->interactive, &c->optimization_level, &c->write_bytecode, &c->user_site_directory, &c->site_import, &c->use_environment, &c->verbose, &c->bytes_warning, &c->quiet, &c->use_hash_seed, NULL, &c->isolated, &c->dev_mode, NULL, &c->warn_default_encoding, &c->safe_path, &c->int_max_str_digits, &c->thread_inherit_context, &c->context_aware_warnings, &c->lazy_imports, &c->module_search_paths_set};
    wchar_t **strs[] = {&c->executable, &c->base_executable, &c->prefix, &c->base_prefix, &c->exec_prefix, &c->base_exec_prefix, &c->platlibdir, &c->pycache_prefix, &stdlibdir};
    PyWideStringList *ls[] = {&c->module_search_paths, &c->argv, &c->orig_argv, &c->warnoptions, &c->xoptions};
    PyPreConfig *pre = &interp->runtime->preconfig;
    int oldmode = pre->utf8_mode;
    for (int i = 0; i < 23; i++) { unsigned long v = PyLong_AsUnsignedLongMask(PyTuple_GET_ITEM(ints, i)); if (i == 12) c->hash_seed = v; else if (i == 15) pre->utf8_mode = (int)v; else *fields[i] = (int)v; }
    for (int i = 0; i < 9; i++) *strs[i] = wide(PyTuple_GET_ITEM(texts, i));
    for (int i = 0; i < 5; i++) widelist(ls[i], PyTuple_GET_ITEM(lists, i));
    const char *oldtag = _PySys_ImplCacheTag;
    _PySys_ImplCacheTag = tag;
    PyObject *copy = interp->sysdict_copy;
    realdict = interp->sysdict;
    interp->sysdict = which == 10 ? NULL : dict; interp->sysdict_copy = NULL;
    if (pending != Py_None) PyErr_SetRaisedException(Py_NewRef(pending));
    switch (which) {
    case 0: out = make_version_info(t); break;
    case 1: r = set_flags_from_config(interp, o); end = PyUnicode_FromFormat("%d", r); break;
    case 2: out = make_flags(interp); break;
    case 3: out = make_impl_info(o); break;
    case 4: out = make_abi_info(); break;
    case 5: out = list_builtin_module_names(); break;
    case 6: out = list_stdlib_module_names(); break;
    case 7: end = status(_PySys_SetPreliminaryStderr(dict)); break;
    case 8: end = status(_PySys_InitCore(t, dict)); break;
    case 9: r = _PySys_UpdateConfig(t); end = PyUnicode_FromFormat("%d", r); break;
    case 10: end = status(_PySys_Create(t, &mod)); out = mod; break;
    case 11: _PySys_FiniTypes(interp); end = PyUnicode_FromString("-"); break;
    }
    PyObject *d = interp->sysdict, *k = interp->sysdict_copy;
    interp->sysdict = realdict; interp->sysdict_copy = copy;
    _PySys_ImplCacheTag = oldtag;
    pre->utf8_mode = oldmode;
    PyObject *exc = PyErr_GetRaisedException();
    for (int i = 0; i < 9; i++) PyMem_Free(*strs[i]);
    for (int i = 0; i < 5; i++) freelist(ls[i]);
    return Py_BuildValue("NNNOO", end ? end : PyUnicode_FromString("-"), out ? out : Py_NewRef(nul), exc ? exc : Py_NewRef(Py_None), OBJ(d), OBJ(k));
}
/* The whole table of names */
static PyObject *table(PyObject *self, PyObject *u)
{
    PyObject *l = PyList_New(0);
    for (size_t i = 0; i < sizeof(_Py_stdlib_module_names) / sizeof(char *); i++) PyList_Append(l, PyUnicode_FromString(_Py_stdlib_module_names[i]));
    return l;
}
static PyMethodDef methods[] = {{"quick", quick, METH_VARARGS}, {"argv", argv, METH_VARARGS}, {"start", start, METH_VARARGS}, {"table", table, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_sqa_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_sqa_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
