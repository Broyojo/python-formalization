/* The C side of difftest/corelibs_pcf.py: Python/pathconfig.c of CPython 3.15.2 as a whole, as it is, with a _Py_path_config of its own. The calls out of the file are stand-ins that are told to the test, which says what they answer. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_initconfig.h"
#include "pycore_fileutils.h"
#include "pycore_pathconfig.h"
#include "pycore_pymem.h"
#include <wchar.h>
#include <setjmp.h>
#include "marshal.h"
#include "osdefs.h"

static PyObject *told;
static jmp_buf out;
/* tell a call; the answer is (number, text or None) */
static PyObject *ask(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t) { PyErr_Print(); Py_FatalError("told"); }
    PyErr_SetRaisedException(e);
    return t;
}
static long num(PyObject *t) { long n = PyLong_AsLong(PyTuple_GET_ITEM(t, 0)); Py_DECREF(t); return n; }
/* the text of the answer into a buffer */
static long fill(PyObject *t, wchar_t *buf, size_t n)
{
    PyObject *s = PyTuple_GET_ITEM(t, 1);
    for (size_t i = 0; i < n; i++) buf[i] = L'?';
    if (s != Py_None && PyUnicode_AsWideChar(s, buf, n) >= (Py_ssize_t)n) Py_FatalError("too long");
    return num(t);
}
#define W(p) PyUnicode_FromWideChar(p, -1)
static void here_free(void *p) { num(ask(Py_BuildValue("(sn)", "free", (Py_ssize_t)p))); }
static wchar_t *copy(const wchar_t *p) { size_t n = wcslen(p) + 1; wchar_t *q = PyMem_RawMalloc(n * sizeof(wchar_t)); return wmemcpy(q, p, n); }
static wchar_t *here_dup(const wchar_t *p)
{
    if (!num(ask(Py_BuildValue("(sN)", "dup", W(p))))) return NULL;
    wchar_t *q = copy(p);
    num(ask(Py_BuildValue("(sn)", "address", (Py_ssize_t)q)));
    return q;
}
static void *here_malloc(size_t n)
{
    if (!num(ask(Py_BuildValue("(sn)", "malloc", (Py_ssize_t)n)))) return NULL;
    wchar_t *q = PyMem_RawMalloc(n);
    num(ask(Py_BuildValue("(sn)", "address", (Py_ssize_t)q)));
    return q;
}
static PyStatus here_setstring(PyConfig *c, wchar_t **field, const wchar_t *t)
{
    if ((char *)field < (char *)c || (char *)field >= (char *)(c + 1)) abort();
    if (!num(ask(Py_BuildValue("(sN)", "setstring", W(t))))) return PyStatus_Error("told to fail");
    *field = copy(t);
    return PyStatus_Ok();
}
static wchar_t *here_getcwd(wchar_t *buf, size_t n) { return fill(ask(Py_BuildValue("(sn)", "getcwd", (Py_ssize_t)n)), buf, n) ? buf : NULL; }
static int here_readlink(const wchar_t *p, wchar_t *buf, size_t n) { return (int)fill(ask(Py_BuildValue("(sNn)", "readlink", W(p), (Py_ssize_t)n)), buf, n); }
static wchar_t *here_realpath(const wchar_t *p, wchar_t *buf, size_t n)
{
    PyObject *t = ask(Py_BuildValue("(sNn)", "realpath", W(p), (Py_ssize_t)n));
    if (PyTuple_GET_ITEM(t, 1) == Py_None) { num(t); return NULL; }
    fill(t, buf, n);
    return buf;
}
static PyObject *here_fromwide(const wchar_t *p, Py_ssize_t n)
{
    PyObject *s = PyUnicode_FromWideChar(p, n);
    if (num(ask(Py_BuildValue("(sO)", "fromwide", s)))) return s;
    PyErr_SetString(PyExc_MemoryError, "told to fail");
    return NULL;
}
static void _Py_NO_RETURN here_fatal(const char *f, const char *m) { num(ask(Py_BuildValue("(sss)", "fatal", f, m))); longjmp(out, 1); }

#define _PyMem_DefaultRawFree here_free
#define _PyMem_DefaultRawWcsdup here_dup
#define _PyMem_DefaultRawMalloc here_malloc
#define PyConfig_SetString here_setstring
#define _Py_wgetcwd here_getcwd
#define _Py_wreadlink here_readlink
#define _Py_wrealpath here_realpath
#define PyUnicode_FromWideChar here_fromwide
#undef _Py_FatalErrorFunc
#define _Py_FatalErrorFunc here_fatal
#define _Py_path_config x_path_config
#define _PyPathConfig_GetGlobalModuleSearchPath x_search
#define _PyPathConfig_ClearGlobal x_clear
#define _PyPathConfig_ReadGlobal x_read
#define _PyPathConfig_UpdateGlobal x_update
#define Py_SetPath x_setpath
#define Py_SetPythonHome x_sethome
#define Py_SetProgramName x_setname
#define Py_GetPath x_getpath
#define _Py_GetStdlibDir x_stdlib
#define Py_GetPrefix x_prefix
#define Py_GetExecPrefix x_exec
#define Py_GetProgramFullPath x_full
#define Py_GetPythonHome x_home
#define Py_GetProgramName x_name
#define _PyPathConfig_ComputeSysPath0 x_sys
#include "Python/pathconfig.c"
#undef PyUnicode_FromWideChar
#undef _PyMem_DefaultRawFree

static wchar_t *wide(PyObject *o) { return o == Py_None ? NULL : PyUnicode_AsWideCharString(o, NULL); }
static PyObject *text(const wchar_t *p) { return p ? W(p) : Py_NewRef(Py_None); }
static PyObject *both(const wchar_t *p) { return Py_BuildValue("(nN)", (Py_ssize_t)p, text(p)); }
/* run(told, name, argument): (number or status, what it wrote or None) */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; PyObject *x;
    if (!PyArg_ParseTuple(args, "OsO", &told, &f, &x)) return NULL;
#define IS(s) (!strcmp(f, s))
    if (setjmp(out)) return Py_BuildValue("(sO)", "fatal", Py_None);
    if (IS("clear")) x_clear();
    else if (IS("setpath")) x_setpath(wide(x));
    else if (IS("sethome")) x_sethome(wide(x));
    else if (IS("setname")) x_setname(wide(x));
    else if (IS("read") || IS("update")) {
        static PyConfig c;
        PyObject *a[6], *l;
        memset(&c, 0, sizeof c);
        if (!PyArg_ParseTuple(x, "OOOOOOiO", &a[0], &a[1], &a[2], &a[3], &a[4], &a[5], &c._is_python_build, &l)) return NULL;
        wchar_t **w[6] = {&c.prefix, &c.exec_prefix, &c.stdlib_dir, &c.program_name, &c.home, &c.executable};
        for (int i = 0; i < 6; i++) *w[i] = wide(a[i]);
        Py_ssize_t n = PyList_GET_SIZE(l);
        wchar_t *items[16];
        for (Py_ssize_t i = 0; i < n; i++) items[i] = wide(PyList_GET_ITEM(l, i));
        c.module_search_paths.length = n; c.module_search_paths.items = items;
        PyStatus s = IS("read") ? x_read(&c) : x_update(&c);
        const char *e = !PyStatus_Exception(s) ? "ok" : s.err_msg, *g = PyStatus_Exception(s) && s.func ? s.func : "";
        return Py_BuildValue("(N(NNNNNNi))", PyUnicode_FromFormat("%s %s", g, e), text(c.prefix), text(c.exec_prefix), text(c.stdlib_dir), text(c.program_name), text(c.home), text(c.executable), c._is_python_build);
    }
    else if (IS("sys")) {
        PyWideStringList l; wchar_t *items[16]; PyObject *r = NULL;
        l.length = PyList_GET_SIZE(x); l.items = items;
        for (Py_ssize_t i = 0; i < l.length; i++) items[i] = wide(PyList_GET_ITEM(x, i));
        int k = x_sys(&l, &r);
        PyErr_Clear();
        return Py_BuildValue("(iN)", k, r ? r : Py_NewRef(Py_None));
    }
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    return Py_BuildValue("(sO)", "done", Py_None);
}
/* the fields, and then the functions that give one */
static PyObject *fields(PyObject *m, PyObject *args)
{
    _PyPathConfig *g = &x_path_config;
    return Py_BuildValue("(NNNNNNNNi(nnnnnnnnn))", both(g->program_full_path), both(g->prefix), both(g->exec_prefix), both(g->stdlib_dir), both(g->module_search_path), both(g->calculated_module_search_path), both(g->program_name), both(g->home), g->_is_python_build,
        (Py_ssize_t)x_search(), (Py_ssize_t)x_getpath(), (Py_ssize_t)x_stdlib(), (Py_ssize_t)x_prefix(), (Py_ssize_t)x_exec(), (Py_ssize_t)x_full(), (Py_ssize_t)x_home(), (Py_ssize_t)x_name(), (Py_ssize_t)0);
}
static PyObject *reset(PyObject *m, PyObject *args) { memset(&x_path_config, 0, sizeof x_path_config); Py_RETURN_NONE; }
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"fields", fields, METH_NOARGS}, {"reset", reset, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_pcf_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_pcf_shim(void) { return PyModule_Create(&def); }
