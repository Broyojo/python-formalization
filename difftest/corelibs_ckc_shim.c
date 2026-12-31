/* The C side of difftest/corelibs_ckc.py: _PyCode_ConstantKey(), which is not exported, and repr() of a code object without a str as its co_filename. */
#include <Python.h>
static char *base;
static PyObject *setup(PyObject *self, PyObject *o) { base = (char *)PyCode_Addr2Line - PyLong_AsUnsignedLongLong(o); Py_RETURN_NONE; }
static PyObject *key(PyObject *self, PyObject *args)
{
    PyObject *o; unsigned long long a;
    if (!PyArg_ParseTuple(args, "OK", &o, &a)) return NULL;
    return ((PyObject *(*)(PyObject *))(base + a))(o);
}
static PyObject *nofile(PyObject *self, PyObject *args)
{
    PyCodeObject *co; int null;
    if (!PyArg_ParseTuple(args, "Oi", &co, &null)) return NULL;
    PyObject *keep = co->co_filename;
    co->co_filename = null ? NULL : Py_None;
    PyObject *r = PyObject_Repr((PyObject *)co);
    co->co_filename = keep;
    return r;
}
static PyMethodDef methods[] = {{"setup", setup, METH_O}, {"key", key, METH_VARARGS}, {"nofile", nofile, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_ckc_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_ckc_shim(void) { return PyModule_Create(&def); }
