/* The C side of difftest/corelibs_sug.py: Python/suggestions.c of CPython 3.15.2 as a whole, as it is. PyUnicode_AsUTF8AndSize(), PyMem_New(), PyErr_NoMemory() and PyMem_Free() are told to the test, which can make the first two fail, and are else the real ones. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_code.h"
#include "pycore_frame.h"
#include "pycore_pyerrors.h"
#include "pycore_runtime.h"
#include "pycore_unicodeobject.h"

static PyObject *told;
static int tell(const char *what, PyObject *o, Py_ssize_t n)
{
    PyObject *r = PyObject_CallFunction(told, "sOn", what, o ? o : Py_None, n);
    if (!r) { PyErr_Print(); Py_FatalError("told"); }
    int k = PyObject_IsTrue(r);
    Py_DECREF(r);
    return k;
}
static const char *here_utf8(PyObject *o, Py_ssize_t *n)
{
    if (!tell("utf8", o, 0)) { PyErr_SetString(PyExc_ValueError, "told to fail"); return NULL; }
    return PyUnicode_AsUTF8AndSize(o, n);
}
static void *here_new(size_t n) { return tell("malloc", NULL, (Py_ssize_t)n) ? PyMem_Malloc(n * sizeof(size_t)) : NULL; }
static void here_free(void *p) { PyObject *e = PyErr_GetRaisedException(); PyMem_Free(p); tell("free", NULL, 0); PyErr_SetRaisedException(e); }
#define PyUnicode_AsUTF8AndSize here_utf8
#undef PyMem_New
#define PyMem_New(t, n) ((t *)here_new(n))
#define PyMem_Free here_free
#define _Py_CalculateSuggestions here_calculate
#define _Py_UTF8_Edit_Cost here_edit_cost
#include "Python/suggestions.c"

static PyObject *sub(PyObject *m, PyObject *args)
{
    int a, b;
    return PyArg_ParseTuple(args, "ii", &a, &b) ? PyLong_FromLong(substitution_cost((char)a, (char)b)) : NULL;
}
static PyObject *dist(PyObject *m, PyObject *args)
{
    const char *a, *b; Py_ssize_t n, k; int same; unsigned long long max; size_t buffer[MAX_STRING_SIZE];
    if (!PyArg_ParseTuple(args, "iy#y#K", &same, &a, &n, &b, &k, &max)) return NULL;
    return PyLong_FromSsize_t(levenshtein_distance(a, n, same ? a : b, k, (size_t)max, buffer));
}
static PyObject *calc(PyObject *m, PyObject *args)
{
    PyObject *dir, *name;
    if (!PyArg_ParseTuple(args, "OOO", &told, &dir, &name)) return NULL;
    PyObject *r = here_calculate(dir, name);
    if (!r && !PyErr_Occurred()) Py_RETURN_NONE;
    return r;
}
static PyObject *cost(PyObject *m, PyObject *args)
{
    PyObject *a, *b; Py_ssize_t max;
    if (!PyArg_ParseTuple(args, "OOOn", &told, &a, &b, &max)) return NULL;
    Py_ssize_t r = here_edit_cost(a, b, max);
    return PyErr_Occurred() ? NULL : PyLong_FromSsize_t(r);
}
static PyMethodDef methods[] = {{"sub", sub, METH_VARARGS}, {"dist", dist, METH_VARARGS}, {"calc", calc, METH_VARARGS}, {"cost", cost, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_sug_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_sug_shim(void) { return PyModule_Create(&def); }
