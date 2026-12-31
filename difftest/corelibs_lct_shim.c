/* The C side of difftest/corelibs_lct.py: the functions of Objects/codeobject.c on the location table that Python code cannot call. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "internal/pycore_code.h"
#include "internal/pycore_interp.h"

static int (*init)(PyCodeObject *, PyCodeAddressRange *), (*check)(int, PyCodeAddressRange *), (*previous)(PyCodeAddressRange *), (*next)(PyCodeAddressRange *), (*safeline)(PyCodeObject *, int);
/* The addresses in the program of a function that is exported and of the five that are not */
static PyObject *setup(PyObject *self, PyObject *args)
{
    unsigned long long a, b, c, d, e, f;
    if (!PyArg_ParseTuple(args, "KKKKKK", &a, &b, &c, &d, &e, &f)) return NULL;
    char *base = (char *)PyCode_Addr2Line - a;
    init = (void *)(base + b); check = (void *)(base + c); previous = (void *)(base + d); next = (void *)(base + e); safeline = (void *)(base + f);
    Py_RETURN_NONE;
}
static PyObject *addr2line(PyObject *self, PyObject *args)
{
    PyObject *co; int a;
    if (!PyArg_ParseTuple(args, "Oi", &co, &a)) return NULL;
    return PyLong_FromLong(PyCode_Addr2Line((PyCodeObject *)co, a));
}
static PyObject *safe(PyObject *self, PyObject *args)
{
    PyObject *co; int a;
    if (!PyArg_ParseTuple(args, "Oi", &co, &a)) return NULL;
    return PyLong_FromLong(safeline((PyCodeObject *)co, a));
}
static PyObject *location(PyObject *self, PyObject *args)
{
    PyObject *co; int a, b[4] = {77, 77, 77, 77};
    if (!PyArg_ParseTuple(args, "Oi", &co, &a)) return NULL;
    int r = PyCode_Addr2Location((PyCodeObject *)co, a, b, b + 1, b + 2, b + 3);
    if (r != 1) return PyLong_FromLong(r);
    return Py_BuildValue("[iiii]", b[0], b[1], b[2], b[3]);
}
/* -1000 is one step on, -2000 one back, another number a search from where the range is. */
static PyObject *walk(PyObject *self, PyObject *args)
{
    PyObject *co, *l;
    if (!PyArg_ParseTuple(args, "OO", &co, &l)) return NULL;
    PyCodeAddressRange r;
    PyObject *out = PyList_New(0);
    PyList_Append(out, PyLong_FromLong(init((PyCodeObject *)co, &r)));
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(l); i++) {
        int k = (int)PyLong_AsLong(PyList_GET_ITEM(l, i));
        PyObject *x;
        if (k == -1000 || k == -2000) {
            int b = k == -1000 ? next(&r) : previous(&r);
            x = Py_BuildValue("[Oiii]", b ? Py_True : Py_False, r.ar_start, r.ar_end, r.ar_line);
        }
        else {
            int line = check(k, &r);
            x = Py_BuildValue("[i[Oiii]]", line, Py_True, r.ar_start, r.ar_end, r.ar_line);
        }
        PyList_Append(out, x);
        Py_DECREF(x);
    }
    return out;
}
static PyObject *ranges(PyObject *self, PyObject *o)
{
    ((PyConfig *)&PyInterpreterState_Get()->config)->code_debug_ranges = PyObject_IsTrue(o);
    Py_RETURN_NONE;
}
/* code.replace() refuses a negative first line, the C API does not. */
static PyObject *first(PyObject *self, PyObject *args)
{
    PyObject *co; int a;
    if (!PyArg_ParseTuple(args, "Oi", &co, &a)) return NULL;
    ((PyCodeObject *)co)->co_firstlineno = a;
    Py_RETURN_NONE;
}
static PyMethodDef methods[] = {{"setup", setup, METH_VARARGS}, {"addr2line", addr2line, METH_VARARGS}, {"safe", safe, METH_VARARGS}, {"location", location, METH_VARARGS}, {"walk", walk, METH_VARARGS}, {"first", first, METH_VARARGS}, {"ranges", ranges, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_lct_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_lct_shim(void) { return PyModule_Create(&def); }
