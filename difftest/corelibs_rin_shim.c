/* The C side of difftest/corelibs_rin.py. It is corelibs_rsc_shim.c with more: rin_a.h to rin_d.h and rin_short.h have the text of Python/pythonrun.c:64-402 and 1692-1791 of CPython 3.15.2, cut out by the test as it is, for the interactive loop and the functions that take a terminal or a file. run_mod(), flush_io() and _PyRun_SimpleFile() are the text of corelibs_rsc_shim.c. */
#define PyInit_corelibs_rsc_shim PyInit_not_used
#include "corelibs_rsc_shim.c"
#include "errcode.h"

static PyObject *the_stdin;
static PyConfig config;
static PyObject *here_newtext(const char *t) { return ASK("lit", "(s)", t); }
static int here_isinteractive(FILE *f, PyObject *n) { return NUM("isinteractive", "(OO)", (PyObject *)f, n); }
static int here_setsys(PyObject *k, PyObject *v) { return NUM("setsys", "(OO)", k, OBJ(v)); }
static int here_encoding(PyObject *o, PyObject *k, PyObject **p) { if (PyUnicode_CompareWithASCIIString(k, "encoding")) abort(); return here_got(ASK("encoding", "(O)", o), p); }
static PyObject *here_strof(PyObject *o) { return ASK("str", "(O)", o); }
static const char *here_chars(PyObject *o) { Py_ssize_t n; return here_utf8(o, &n); }
static PyObject *bytes_or(const char *t) { return t ? PyBytes_FromString(t) : Py_NewRef(nul); }
static mod_ty here_parsei(FILE *f, PyObject *name, const char *enc, int start, const char *p1, const char *p2, PyCompilerFlags *g, int *err, PyObject **src, PyArena *a)
{
    if (start != Py_single_input || *err) abort();
    PyObject *m = ASK("parsei", "(OONNNiO)", (PyObject *)f, name, bytes_or(enc), bytes_or(p1), bytes_or(p2), fl(g), (PyObject *)a);
    if (m) *src = PyObject_GetAttrString(m, "src"); else *err = (int)number;
    return (mod_ty)m;
}
static PyObject *here_splitlines(PyObject *o, int keep) { if (!keep) abort(); return ASK("splitlines", "(O)", o); }
static PyObject *here_lineno(PyObject *o, PyObject *k) { if (PyUnicode_CompareWithASCIIString(k, "lineno")) abort(); return ASK("lineno", "(O)", o); }
static int here_asint(PyObject *o) { return NUM("asint", "(O)", o); }
static int here_settext(PyObject *o, PyObject *k, PyObject *v) { if (PyUnicode_CompareWithASCIIString(k, "text")) abort(); return NUM("settext", "(OO)", o, v); }
/* what is done with the exception reads its type */
static PyObject *here_raisedthere(PyThreadState *t) { PyObject *e = here_raised(t); if (!e) longjmp(out_of_it, 2); return e; }
static int here_matches(PyObject *c) { return the_exc && PyErr_GivenExceptionMatches(the_exc, c); }
static PyObject *here_back(PyObject *o) { now = &cf; return o; }

#undef stdin
#define stdin ((FILE *)the_stdin)
#define PyErr_Print here_print
#undef PyUnicode_FromString
#define PyUnicode_FromString here_newtext
#define _Py_FdIsInteractive here_isinteractive
#define _PySys_SetAttr here_setsys
#define PyObject_GetOptionalAttr here_encoding
#define PyObject_Str here_strof
#define PyUnicode_AsUTF8 here_chars
#define _PyParser_InteractiveASTFromFile here_parsei
#define PyUnicode_Splitlines here_splitlines
#define PyObject_GetAttr here_lineno
#define PyLong_AsInt here_asint
#define PyObject_SetAttr here_settext
#define PyErr_ExceptionMatches here_matches
#undef _Py_GetConfig
#define _Py_GetConfig() (&config)
#define _PyRun_AnyFile tested_any
#undef PyRun_AnyFileExFlags
#define PyRun_AnyFileExFlags tested_anyex
#undef PyRun_InteractiveLoopFlags
#define PyRun_InteractiveLoopFlags tested_loopflags
#define PyRun_InteractiveOneObject tested_oneobject
#define PyRun_InteractiveOneFlags tested_oneflags
int tested_oneobject(FILE *, PyObject *, PyCompilerFlags *);
int tested_oneflags(FILE *, const char *, PyCompilerFlags *);
static PyObject *_PyRun_InteractiveLoop(FILE *fp, PyObject *filename, PyCompilerFlags *flags);
static int _PyRun_InteractiveOne(FILE *fp, PyObject *filename, PyCompilerFlags *flags);
/* The flags that the loop has of its own are in use from its first statement to its end. */
#define _PyRun_InteractiveLoop(a, b, c) here_back(_PyRun_InteractiveLoop(a, b, c))
#include "rin_a.h"
#undef _PyRun_InteractiveLoop
#define _PyRun_InteractiveOne(a, b, c) (now = (c), _PyRun_InteractiveOne(a, b, c))
#include "rin_b.h"
#undef _PyRun_InteractiveOne
#define _PyRun_InteractiveLoop(a, b, c) here_back(_PyRun_InteractiveLoop(a, b, c))
#include "rin_c.h"
#undef _PyRun_InteractiveLoop
#undef _PyErr_GetRaisedException
#define _PyErr_GetRaisedException here_raisedthere
#include "rin_d.h"
#undef PyRun_AnyFile
#undef PyRun_AnyFileEx
#undef PyRun_AnyFileFlags
#undef PyRun_InteractiveOne
#undef PyRun_InteractiveLoop
#define PyRun_AnyFile tested_anyfile
#define PyRun_AnyFileEx tested_anyclose
#define PyRun_AnyFileFlags tested_anyflags
#define PyRun_InteractiveOne tested_oneshort
#define PyRun_InteractiveLoop tested_loopshort
#include "rin_short.h"
#undef PyUnicode_FromString
#undef PyUnicode_AsUTF8

/* run(function, fp, name, arena, closeit, fp is stdin, inspect, are there flags, flags, count, exception, told) */
static PyObject *run2(PyObject *self, PyObject *args)
{
    int which, closeit, isstdin, inspect, has; PyObject *p, *n, *a, *e; Py_ssize_t count;
    if (!PyArg_ParseTuple(args, "iOOOiiiiinOO", &which, &p, &n, &a, &closeit, &isstdin, &inspect, &has, &cf.cf_flags, &count, &e, &told)) return NULL;
    now = &cf; the_interp._interactive_src_count = count; the_stdin = isstdin ? p : NULL; config.inspect = inspect;
    PyObject *N = PTR(n);
    cs[0] = cs[1] = N; cp[0] = cp[1] = N && PyUnicode_Check(N) ? PyUnicode_AsUTF8(N) : NULL;
    PyErr_Clear();
    the_exc = PTR(e); Py_XINCREF(the_exc);
    const char *t = cp[0]; FILE *fp = (FILE *)p; PyCompilerFlags *f = has ? &cf : NULL;
    PyObject *volatile r = NULL; volatile Py_ssize_t i = 0; volatile int isnum = 1; const char *volatile how = "returns";
    int end = setjmp(out_of_it);
    if (end) { how = end == 2 ? "crashes" : "ends"; isnum = 0; }
    else switch (which) {
    case 0: { mod_ty m = NULL; PyObject *src = NULL; i = pyrun_one_parse_ast(fp, N, f, (PyArena *)a, &m, &src); if (!i) { isnum = 0; r = Py_BuildValue("(OO)", (PyObject *)m, src); } break; }
    case 1: i = _PyRun_InteractiveOne(fp, N, f); break;
    case 2: i = tested_oneobject(fp, N, f); break;
    case 3: i = tested_oneflags(fp, t, f); break;
    case 4: isnum = 0; r = _PyRun_InteractiveLoop(fp, N, f); break;
    case 5: i = tested_loopflags(fp, t, f); break;
    case 6: isnum = 0; r = tested_any(fp, N, closeit, f); break;
    case 7: i = tested_anyex(fp, t, closeit, f); break;
    case 8: i = tested_anyfile(fp, t); break;
    case 9: i = tested_anyclose(fp, t, closeit); break;
    case 10: i = tested_anyflags(fp, t, f); break;
    case 11: i = tested_oneshort(fp, t); break;
    case 12: i = tested_loopshort(fp, t); break;
    }
    now = &cf;
    return Py_BuildValue("(NsOin)", isnum ? PyLong_FromSsize_t(i) : Py_NewRef(OBJ(r)), how, OBJ(the_exc), cf.cf_flags, the_interp._interactive_src_count);
}
/* setup(NULL, builtins): the objects that stand for these in corelibs_rsc.py */
static PyObject *setup(PyObject *self, PyObject *args) { if (!PyArg_ParseTuple(args, "OO", &nul, &the_interp.builtins)) return NULL; Py_INCREF(nul); Py_INCREF(the_interp.builtins); Py_RETURN_NONE; }
static PyMethodDef rin_methods[] = {{"run", run2, METH_VARARGS}, {"setup", setup, METH_VARARGS}, {NULL}};
static struct PyModuleDef rin_def = {PyModuleDef_HEAD_INIT, "corelibs_rin_shim", NULL, -1, rin_methods};
PyMODINIT_FUNC PyInit_corelibs_rin_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    fake.interp = &the_interp;
    return PyModule_Create(&rin_def);
}
