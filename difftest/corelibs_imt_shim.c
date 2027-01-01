/* The C side of difftest/corelibs_imt.py. imt_source.h has the text of the functions for the table of built-in modules, cut out of Python/import.c of CPython 3.15.2 by the test. PyImport_Inittab and inittab_copy are variables of this file, INITTAB is the field of the runtime, which is put back after each case. Memory comes from malloc() and realloc(), as it does there, or is refused as the case says. An initfunc is a number that is never called. The names stand in buffers of this file; a name is told by the number of its buffer, or -1 when it is in none of them. */
#define Py_BUILD_CORE 1
#define PY_SSIZE_T_CLEAN 1
#define PyImport_Inittab here_Inittab
#define PyImport_ExtendInittab tested_extend
#define PyImport_AppendInittab tested_append
#define _PyImport_GetBuiltinModuleNames tested_names
#include "Python.h"
#include "pycore_import.h"
#include "pycore_importdl.h"
#include "pycore_interp.h"
#include "pycore_pymem.h"
#include "pycore_runtime.h"
#include "pycore_unicodeobject.h"
#include <setjmp.h>
#include <stdbool.h>

struct _inittab *here_Inittab;
static struct _inittab *inittab_copy;
static PyObject *calls;
static int memoryfails, newfails, strfails, appendfails;
static jmp_buf fatal;
static char fataltext[200];
static void here_fatal(const char *f, const char *t) { snprintf(fataltext, sizeof(fataltext), "%s: %s", strcmp(f, "tested_extend") ? "PyImport_AppendInittab" : "PyImport_ExtendInittab", t); longjmp(fatal, 1); }
static void call(const char *n, void *p, size_t size)
{
    PyObject *x = PyUnicode_FromFormat("%s(%s, %zu)", n, !p ? "NULL" : p == inittab_copy ? "copy" : p == _PyRuntime.imports.inittab ? "internal" : "?", size);
    PyList_Append(calls, x); Py_DECREF(x);
}
static void *here_realloc(void *p, size_t n) { call("realloc", p, n); return memoryfails ? NULL : realloc(p, n); }
static void *here_malloc(size_t n) { call("malloc", NULL, n); return memoryfails ? NULL : malloc(n); }
static void here_free(void *p) { PyObject *x = PyUnicode_FromString(p == NULL ? "free(NULL)" : "free(internal)"); PyList_Append(calls, x); Py_DECREF(x); free(p); }
static PyObject *fail(const char *n) { PyErr_SetString(PyExc_MemoryError, n); return NULL; }
static PyObject *here_new(Py_ssize_t n) { return newfails ? fail("new") : PyList_New(n); }
static PyObject *here_str(const char *t) { return strfails-- == 0 ? fail("str") : PyUnicode_FromString(t); }
static int here_append(PyObject *l, PyObject *o) { return appendfails-- == 0 ? (fail("append"), -1) : PyList_Append(l, o); }
#define _PyMem_DefaultRawRealloc here_realloc
#define _PyMem_DefaultRawMalloc here_malloc
#define _PyMem_DefaultRawFree here_free
#define PyList_New here_new
#define PyUnicode_FromString here_str
#define PyList_Append here_append
#undef Py_FatalError
#define Py_FatalError(t) here_fatal(__func__, t)
#include "imt_source.h"
#undef _PyMem_DefaultRawMalloc
#undef _PyMem_DefaultRawFree
#undef PyList_New
#undef PyUnicode_FromString
#undef PyList_Append

static char bufs[16][80];
static int fill(PyObject *l)
{
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(l); i++) { char *p; Py_ssize_t n; if (i >= 16 || PyBytes_AsStringAndSize(PyList_GET_ITEM(l, i), &p, &n) < 0 || n >= 80) { PyErr_SetString(PyExc_ValueError, "buffers"); return -1; } memcpy(bufs[i], p, n + 1); }
    return 0;
}
static long number(const char *p) { for (int i = 0; i < 16; i++) if (p == bufs[i]) return i; return -1; }
/* A table made from a list of (number of a buffer, number) */
static struct _inittab *table(PyObject *l)
{
    Py_ssize_t n = PyList_GET_SIZE(l);
    struct _inittab *t = malloc((n + 1) * sizeof(*t));
    memset(t, 0, (n + 1) * sizeof(*t));
    for (Py_ssize_t i = 0; i < n; i++) { PyObject *x = PyList_GET_ITEM(l, i); t[i].name = bufs[PyLong_AsLong(PyTuple_GET_ITEM(x, 0))]; t[i].initfunc = (PyObject *(*)(void))PyLong_AsVoidPtr(PyTuple_GET_ITEM(x, 1)); }
    return t;
}
static PyObject *list(struct _inittab *t)
{
    if (!t) Py_RETURN_NONE;
    PyObject *l = PyList_New(0);
    for (; t->name; t++) { PyObject *x = Py_BuildValue("(lN)", number(t->name), PyLong_FromVoidPtr((void *)t->initfunc)); PyList_Append(l, x); Py_DECREF(x); }
    if (t->initfunc) Py_FatalError("the end of a table");
    return l;
}
/* run(which, base, more or None, internal or None, new, number of the buffer of the name or -1 for NULL, name to look for, initfunc, (memory, new list, str, append), buffers, buffers later): (result, exception or None, PyImport_Inittab, whether inittab_copy is this, INITTAB, calls). When more is not None, the table is extended by it first, by PyImport_ExtendInittab() itself. Then the buffers are written anew. */
static PyObject *run(PyObject *self, PyObject *args)
{
    PyObject *base, *more, *internal, *new, *b1, *b2; const char *name, *look; Py_ssize_t size; int which, at; long init; int m, a, b, c;
    PyObject *volatile out = NULL;
    if (!PyArg_ParseTuple(args, "iOOOOiy#l(iiii)OO", &which, &base, &more, &internal, &new, &at, &look, &size, &init, &m, &a, &b, &c, &b1, &b2) || fill(b1) < 0) return NULL;
    name = at < 0 ? NULL : bufs[at];
    struct _inittab *volatile was = _PyRuntime.imports.inittab, *volatile first = table(base), *volatile t = table(new);
    calls = PyList_New(0);
    memoryfails = 0;
    here_Inittab = first; inittab_copy = NULL;
    _PyRuntime.imports.inittab = NULL;
    if (more != Py_None) { struct _inittab *x = table(more); if (tested_extend(x)) abort(); free(x); PyList_SetSlice(calls, 0, 1, NULL); }
    if (fill(b2) < 0) return NULL;
    _PyRuntime.imports.inittab = internal == Py_None ? NULL : table(internal);
    memoryfails = m; newfails = a; strfails = b; appendfails = c;
    if (setjmp(fatal)) out = PyUnicode_FromString(fataltext);
    else switch (which) {
    case 0: { struct _Py_ext_module_loader_info info = {0}; info.name = PyUnicode_DecodeUTF8(look, size, "surrogatepass"); struct _inittab *p = lookup_inittab_entry(&info); out = p ? PyLong_FromSsize_t(p - _PyRuntime.imports.inittab) : NULL; Py_DECREF(info.name); break; }
    case 1: out = PyLong_FromLong(tested_extend(t)); break;
    case 2: out = PyLong_FromLong(tested_append(name, (PyObject *(*)(void))init)); break;
    case 3: out = PyLong_FromLong(init_builtin_modules_table()); break;
    case 4: fini_builtin_modules_table(); break;
    case 5: out = tested_names(); break;
    }
    PyObject *e = PyErr_GetRaisedException();
    PyObject *r = Py_BuildValue("NNNiNN", out ? out : Py_NewRef(Py_None), e ? e : Py_NewRef(Py_None), list(here_Inittab), inittab_copy == NULL ? 0 : inittab_copy == here_Inittab ? 1 : 2, list(_PyRuntime.imports.inittab), calls);
    if (_PyRuntime.imports.inittab) free(_PyRuntime.imports.inittab);
    if (inittab_copy) free(inittab_copy);
    free(first); free(t);
    _PyRuntime.imports.inittab = was;
    return r;
}
_Py_thread_local PyThreadState *_Py_tss_tstate;
_Py_thread_local PyInterpreterState *_Py_tss_interp;
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef moduledef = {PyModuleDef_HEAD_INIT, "corelibs_imt_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_imt_shim(void)
{
    _Py_tss_tstate = PyThreadState_Get();
    _Py_tss_interp = PyInterpreterState_Get();
    return PyModule_Create(&moduledef);
}
