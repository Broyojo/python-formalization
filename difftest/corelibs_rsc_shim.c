/* The C side of difftest/corelibs_rsc.py. rsc_source.h has the text of Python/pythonrun.c of CPython 3.15.2 for the functions that run and compile source, cut out by the test as it is. The functions that it calls are stand-ins: each tells the test its name and its arguments, and the test says what it answers, which exception is set after it, and the flags and the count that it leaves. The checks of types, the reading of a file name, and the contents of bytes and bytearray are the real ones. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#include "Python.h"
#include "pycore_ast.h"
#include "pycore_ceval.h"
#include "pycore_compile.h"
#include "pycore_fileutils.h"
#include "pycore_import.h"
#include "pycore_interp.h"
#include "pycore_object.h"
#include "pycore_parser.h"
#include "pycore_pyarena.h"
#include "pycore_pyerrors.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_pythonrun.h"
#include "pycore_sysmodule.h"
#include "pycore_unicodeobject.h"
#include "marshal.h"
#include <setjmp.h>
#include <stdarg.h>
#include <stdbool.h>

static PyObject *nul, *told, *the_exc, *cs[2];
static const char *cp[2];
static Py_ssize_t number;
static PyThreadState fake;
static PyInterpreterState the_interp;
static PyCompilerFlags cf, *now = &cf;
static jmp_buf out_of_it;
#define PTR(o) ((o) == nul ? NULL : (o))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)
/* told(name, arguments, exception, flags, count) gives (object, number, exception, flags, count) */
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *o, *e, *t = args ? PyObject_CallFunction(told, "sNOin", name, args, OBJ(the_exc), now->cf_flags, the_interp._interactive_src_count) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OnOin", &o, &number, &e, &now->cf_flags, &the_interp._interactive_src_count)) { PyErr_Print(); Py_FatalError("told"); }
    o = PTR(o); Py_XINCREF(o); Py_INCREF(e);
    the_exc = PTR(e);
    Py_DECREF(t);
    return o;
}
static Py_ssize_t num(PyObject *o) { Py_XDECREF(o); return number; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
static PyObject *cstr(const char *s) { for (int i = 0; i < 2; i++) if (s == cp[i]) return cs[i]; abort(); }
static int fl(PyCompilerFlags *f) { if (f && f != now) abort(); return f != NULL; }

static PyArena *here_arena(void) { return (PyArena *)ASK("newarena", "()"); }
static void here_free(PyArena *a) { NUM("free", "(O)", (PyObject *)a); }
static PyObject *here_fromstring(const char *s) { return strcmp(s, ".pyc") || s == cp[0] ? ASK("fromc", "(O)", cstr(s)) : ASK("lit", "(s)", s); }
static PyObject *here_decode(const char *s) { return ASK("decode", "(O)", cstr(s)); }
static mod_ty here_parse(const char *s, PyObject *name, int start, PyCompilerFlags *f, PyArena *a, PyObject *m) { return (mod_ty)ASK("parse", "(OOiiOO)", cstr(s), name, start, fl(f), (PyObject *)a, OBJ(m)); }
static mod_ty here_parsefile(FILE *fp, PyObject *name, const char *enc, int start, const char *p1, const char *p2, PyCompilerFlags *f, int *err, PyArena *a) { if (enc || p1 || p2 || err) abort(); return (mod_ty)ASK("parsefile", "(OOiiO)", (PyObject *)fp, name, start, fl(f), (PyObject *)a); }
static PyCodeObject *here_compile(mod_ty m, PyObject *name, PyCompilerFlags *f, int opt, PyArena *a, PyObject *module) { return (PyCodeObject *)ASK("compile", "(OOiiOO)", (PyObject *)m, name, fl(f), opt, (PyObject *)a, OBJ(module)); }
static int here_preprocess(mod_ty m, PyObject *name, PyCompilerFlags *f, int opt, PyArena *a, int only, PyObject *module) { if (!fl(f)) abort(); return NUM("preprocess", "(OOiOiO)", (PyObject *)m, name, opt, (PyObject *)a, only != 0, OBJ(module)); }
static PyObject *here_tree(mod_ty m) { return ASK("treeof", "(O)", (PyObject *)m); }
static PyObject *here_import(const char *m, const char *n) { return ASK("import", "(ss)", m, n); }
static PyObject *here_call(PyObject *f, const char *fmt, ...)
{
    va_list v; va_start(v, fmt); PyObject *r;
    if (!strcmp(fmt, "OOO")) { PyObject *a = va_arg(v, PyObject *), *b = va_arg(v, PyObject *), *c = va_arg(v, PyObject *); r = ASK("register", "(OOOO)", f, a, b, c); }
    else if (!strcmp(fmt, "sO")) { const char *s = va_arg(v, const char *); if (strcmp(s, "__main__")) abort(); r = ASK("loader", "(OO)", f, va_arg(v, PyObject *)); }
    else abort();
    va_end(v);
    return r;
}
static PyObject *here_eval(PyObject *co, PyObject *g, PyObject *l) { return ASK("eval", "(OOO)", co, g, OBJ(l)); }
static PyObject *here_sub(PyObject *o, Py_ssize_t i, Py_ssize_t j) { return ASK("sub", "(Onn)", o, i, j); }
static PyObject *here_format(const char *fmt, PyObject *o, Py_ssize_t n)
{
    int angle = !strcmp(fmt, "<%U-%zd>");
    if (!angle && strcmp(fmt, "%U-%zd")) abort();
    return ASK("format", "(sON)", angle ? "<" : "", o, PyUnicode_FromFormat("-%zd%s", n, angle ? ">" : ""));
}
static PyObject *here_main(const char *n) { if (strcmp(n, "__main__")) abort(); return ASK("main", "()"); }
static FILE *here_fopen(PyObject *n, const char *mode) { if (strcmp(mode, "rb")) abort(); return (FILE *)ASK("reopen", "(O)", n); }
static PyObject *here_loadertype(PyInterpreterState *i, const char *n) { if (i != &the_interp) abort(); return ASK("loadertype", "(s)", n); }
static PyObject *here_readlast(FILE *f) { return ASK("readlast", "(O)", (PyObject *)f); }
static int here_contains(PyObject *d, const char *k) { return NUM("contains", "(Os)", d, k); }
static int here_setitem(PyObject *d, const char *k, PyObject *v) { return NUM("setitem", "(OsO)", d, k, v); }
static int here_pop(PyObject *d, const char *k, PyObject **r) { if (r) abort(); return NUM("pop", "(Os)", d, k); }
static int here_audit(PyThreadState *t, const char *e, const char *f, void *co) { if (t != &fake || strcmp(e, "exec") || strcmp(f, "O")) abort(); return NUM("audit", "(O)", (PyObject *)co); }
static int here_flush(PyObject *f) { return NUM("flush", "(O)", f); }
static Py_ssize_t here_tail(PyObject *n, PyObject *e, Py_ssize_t i, Py_ssize_t j, int d) { if (i || j != PY_SSIZE_T_MAX || d != 1) abort(); return NUM("tail", "(OO)", n, e); }
static long here_readlong(FILE *f) { return NUM("readlong", "(O)", (PyObject *)f); }
static long here_tell(FILE *f) { return NUM("tell", "(O)", (PyObject *)f); }
static size_t here_read(void *p, size_t a, size_t n, FILE *f) { if (a != 1 || n != 2) abort(); PyObject *b = ASK("fread", "(O)", (PyObject *)f); size_t k = PyBytes_GET_SIZE(b); memcpy(p, PyBytes_AS_STRING(b), k); return k; }
static int here_got(PyObject *o, PyObject **p) { *p = o; return (int)number; }
static int here_item(PyObject *d, const char *k, PyObject **p) { return here_got(ASK("item", "(Os)", d, k), p); }
static int here_sys(PyObject *k, PyObject **p) { return here_got(ASK("sys", "(O)", k), p); }
static int here_fclose(FILE *f) { NUM("fclose", "(O)", (PyObject *)f); return 0; }
static void here_rewind(FILE *f) { NUM("rewind", "(O)", (PyObject *)f); }
static void here_fprintf(FILE *f, const char *t) { if (f != stderr) abort(); NUM("cstderr", "(s)", t); }
static void here_print(void) { if (!NUM("pyerrprint", "()")) longjmp(out_of_it, 1); }
static const char *here_utf8(PyObject *o, Py_ssize_t *n) { PyObject *b = ASK("utf8", "(O)", o); if (!b) return NULL; *n = PyBytes_GET_SIZE(b); return PyBytes_AS_STRING(b); }
static int here_buffer(PyObject *o, Py_buffer *v, int flags) { if (flags != PyBUF_SIMPLE) abort(); PyObject *b = ASK("buffer", "(O)", o); return b ? PyBuffer_FillInfo(v, o, PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b), 1, PyBUF_SIMPLE) : -1; }
static void here_release(Py_buffer *v) { PyObject *o = v->obj; NUM("release", "(O)", o); v->obj = NULL; Py_DECREF(o); }
static PyObject *here_newbytes(const char *p, Py_ssize_t n) { PyObject *b = PyBytes_FromStringAndSize(p, n), *r = ASK("newbytes", "(O)", b); Py_DECREF(b); return r; }
static void here_seterror(PyObject *c, const char *t) { the_exc = PyObject_CallFunction(c, "s", t); }
static void here_errformat(PyObject *c, const char *fmt, ...) { va_list v; va_start(v, fmt); PyObject *t = PyUnicode_FromFormatV(fmt, v); va_end(v); the_exc = PyObject_CallOneArg(c, t); }
static PyObject *here_raised(PyThreadState *t) { if (t != &fake) abort(); PyObject *e = the_exc; the_exc = NULL; return e; }
static void here_setraised(PyThreadState *t, PyObject *e) { if (t != &fake) abort(); the_exc = e; }
static void flush_io(void);
static PyObject *run_mod(mod_ty, PyObject *, PyObject *, PyObject *, PyCompilerFlags *, PyArena *, PyObject*, int);
static PyObject *run_pyc_file(FILE *, PyObject *, PyObject *, PyCompilerFlags *);
static PyObject *tested_runstring(const char *str, PyObject* name, int start, PyObject *globals, PyObject *locals, PyCompilerFlags *flags, int generate_new_source);
static PyObject *tested_runfile(FILE *fp, PyObject *filename, int start, PyObject *globals, PyObject *locals, int closeit, PyCompilerFlags *flags);

#define _PyRun_String tested_runstring
#define _PyRun_File tested_runfile
#define _PyRun_SimpleFile tested_simplefile
#define PyRun_SimpleFileExFlags tested_simplefileex
#define _PyRun_SimpleString tested_simplestring
#define PyRun_SimpleStringFlags tested_simplestringflags
#define PyRun_StringFlags tested_stringflags
#define PyRun_FileExFlags tested_fileex
#define Py_CompileStringObject tested_compileobject
#define _Py_CompileString tested_compile
#define Py_CompileStringExFlags tested_compileex
#define _PyObject_SupportedAsScript tested_supported
#define _Py_SourceAsString tested_source
#define PyErr_Occurred() the_exc
#define PyErr_Clear() (void)(the_exc = NULL)
#define PyErr_Print here_print
#define PyErr_SetString here_seterror
#define PyErr_Format here_errformat
#define _PyErr_GetRaisedException here_raised
#define _PyErr_SetRaisedException here_setraised
#undef _PyThreadState_GET
#define _PyThreadState_GET() (&fake)
#undef _PyInterpreterState_GET
#define _PyInterpreterState_GET() (&the_interp)
#define _PyArena_New here_arena
#define _PyArena_Free here_free
#define _PyParser_ASTFromString here_parse
#define _PyParser_ASTFromFile here_parsefile
#define _PyAST_Compile here_compile
#define _PyCompile_AstPreprocess here_preprocess
#define PyAST_mod2obj here_tree
#define PyImport_ImportModuleAttrString here_import
#define PyObject_CallFunction here_call
#define PyEval_EvalCode here_eval
#define PyUnicode_Substring here_sub
#define PyUnicode_FromString here_fromstring
#define PyUnicode_FromFormat here_format
#define PyUnicode_DecodeFSDefault here_decode
#define PyUnicode_Tailmatch here_tail
#define PyUnicode_AsUTF8AndSize here_utf8
#define PyImport_AddModuleRef here_main
#define Py_fopen here_fopen
#define _PyImport_GetImportlibExternalLoader here_loadertype
#define PyMarshal_ReadLastObjectFromFile here_readlast
#define PyMarshal_ReadLongFromFile here_readlong
#define PyDict_ContainsString here_contains
#define PyDict_SetItemString here_setitem
#define PyDict_PopString here_pop
#define PyDict_GetItemStringRef here_item
#define _PySys_Audit here_audit
#define PySys_GetOptionalAttr here_sys
#define _PyFile_Flush here_flush
#define PyObject_GetBuffer here_buffer
#define PyBuffer_Release here_release
#define PyBytes_FromStringAndSize here_newbytes
#undef ftell
#define ftell here_tell
#undef fread
#define fread here_read
#undef rewind
#define rewind here_rewind
#undef fclose
#define fclose here_fclose
#undef fprintf
#define fprintf here_fprintf
PyObject *tested_stringflags(const char *, int, PyObject *, PyObject *, PyCompilerFlags *);
PyObject *tested_fileex(FILE *, const char *, int, PyObject *, PyObject *, int, PyCompilerFlags *);
PyObject *tested_simplefile(FILE *, PyObject *, int, PyCompilerFlags *);
int tested_simplefileex(FILE *, const char *, int, PyCompilerFlags *);
PyObject *tested_simplestring(const char *, PyObject *, PyCompilerFlags *);
int tested_simplestringflags(const char *, PyCompilerFlags *);
PyObject *tested_compileobject(const char *, PyObject *, int, PyCompilerFlags *, int);
PyObject *tested_compile(const char *, PyObject *, int, PyCompilerFlags *, int, PyObject *);
PyObject *tested_compileex(const char *, const char *, int, PyCompilerFlags *, int);
#include "rsc_source.h"
/* the functions with fewer arguments, whose names the text begins with #undef for */
#define PyRun_File tested_file
#define PyRun_FileEx tested_fileclose
#define PyRun_FileFlags tested_fileflags
#define PyRun_SimpleFile tested_simplefile0
#define PyRun_SimpleFileEx tested_simplefileclose
#define PyRun_String tested_string
#define PyRun_SimpleString tested_simplestring0
#define Py_CompileString tested_compilestring
#define Py_CompileStringFlags tested_compileflags
#undef PyAPI_FUNC
#define PyAPI_FUNC(t) t
#include "rsc_short.h"
#undef PyObject_CallFunction
#undef PyUnicode_FromFormat
#undef PyBytes_FromStringAndSize
#undef PyErr_Print

/* run(function, a, b, c, d, e, n, m, k, flags or NULL's -1, flags, count, exception, told) */
static PyObject *run(PyObject *self, PyObject *args)
{
    int which, n, m, k, has; PyObject *a, *b, *g, *l, *x, *e; Py_ssize_t count;
    if (!PyArg_ParseTuple(args, "iOOOOOiiiiinOO", &which, &a, &b, &g, &l, &x, &n, &m, &k, &has, &cf.cf_flags, &count, &e, &told)) return NULL;
    the_exc = PTR(e); Py_XINCREF(the_exc); the_interp._interactive_src_count = count;
    PyObject *A = PTR(a), *B = PTR(b), *X = PTR(x); g = PTR(g); l = PTR(l);
    cs[0] = A; cs[1] = B; cp[0] = A && PyUnicode_Check(A) ? PyUnicode_AsUTF8(A) : NULL; cp[1] = B && PyUnicode_Check(B) ? PyUnicode_AsUTF8(B) : NULL;
    PyErr_Clear();
    the_exc = PTR(e);
    const char *s = cp[0], *t = cp[1]; FILE *fp = (FILE *)A; PyCompilerFlags *f = has ? &cf : NULL;
    PyObject *volatile r = NULL, *volatile more = NULL; volatile Py_ssize_t i = 0; volatile int isnum = 0; const char *volatile how = "returns";
    Py_ssize_t was = 0;
    if (setjmp(out_of_it)) how = "ends";
    else switch (which) {
    case 0: isnum = 1; i = check_start(n); break;
    case 1: r = run_eval_code_obj(&fake, (PyCodeObject *)A, g, l); break;
    case 2: r = get_interactive_filename(A, count); break;
    case 3: r = run_mod((mod_ty)A, B, g, l, f, (PyArena *)nul, X, n); break;
    case 4: r = tested_runstring(s, B, n, g, l, f, m); break;
    case 5: r = tested_runfile(fp, B, n, g, l, m, f); break;
    case 6: r = tested_fileex(fp, t, n, g, l, m, f); break;
    case 7: flush_io_stream(&fake, B); break;
    case 8: flush_io(); break;
    case 9: r = run_pyc_file(fp, g, l, f); break;
    case 10: r = tested_compile(s, B, n, f, m, X); break;
    case 11: r = tested_compileobject(s, B, n, f, m); break;
    case 12: r = tested_compileex(s, t, n, f, m); break;
    case 13: isnum = 1; i = tested_supported(A); break;
    case 14: { PyObject *copy = nul; const char *p = tested_source(A, "func", "what", &cf, &copy); more = copy; if (p) r = PyBytes_FromString(p); break; }
    case 15: isnum = 1; i = maybe_pyc_file(fp, B, m); break;
    case 16: isnum = 1; i = set_main_loader(g, B, PyUnicode_AsUTF8(X)); break;
    case 17: r = tested_simplefile(fp, B, m, f); break;
    case 18: isnum = 1; i = tested_simplefileex(fp, t, m, f); break;
    case 19: r = tested_simplestring(s, B, f); break;
    case 20: isnum = 1; i = tested_simplestringflags(s, f); break;
    case 21: r = tested_stringflags(s, n, g, l, f); break;
    case 22: r = tested_file(fp, t, n, g, l); break;
    case 23: r = tested_fileclose(fp, t, n, g, l, m); break;
    case 24: r = tested_fileflags(fp, t, n, g, l, f); break;
    case 25: isnum = 1; i = tested_simplefile0(fp, t); break;
    case 26: isnum = 1; i = tested_simplefileclose(fp, t, m); break;
    case 27: r = tested_string(s, n, g, l); break;
    case 28: isnum = 1; i = tested_simplestring0(s); break;
    case 29: r = tested_compilestring(s, t, n); break;
    case 30: r = tested_compileflags(s, t, n, f); break;
    }
    (void)was;
    return Py_BuildValue("(NOOins)", isnum && !strcmp(how, "returns") ? PyLong_FromSsize_t(i) : Py_NewRef(OBJ(r)), which == 14 ? OBJ(more) : Py_None, OBJ(the_exc), cf.cf_flags, the_interp._interactive_src_count, how);
}
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_rsc_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_rsc_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    the_interp.builtins = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    fake.interp = &the_interp;
    _Py_DECLARE_STR(anon_string, "<string>");
    PyModule_AddObjectRef(m, "NULL", nul);
    PyModule_AddObjectRef(m, "BUILTINS", the_interp.builtins);
    PyModule_AddObjectRef(m, "ANON", (PyObject *)&_Py_STR(anon_string));
    PyModule_AddIntConstant(m, "MAGIC", PyImport_GetMagicNumber());
    return m;
}
