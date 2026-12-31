/* The C side of difftest/corelibs_bvl.py: a caller of Py_VaBuildValue(), and the converters of 'O&'. The test calls bvl_va() through ctypes, with arguments of the types that the format asks for. */
#include <Python.h>
#include <stdarg.h>
#include <stdint.h>

PyAPI_FUNC(PyObject *) _Py_VaBuildValue_SizeT(const char *, va_list);

static PyObject *nul, *lg;

/* The answer, a new reference or NULL, and the exception that is set behind the call, which is taken away; cur is set before it. */
PyObject *bvl_va(int size_t_name, PyObject *cur, const char *format, ...)
{
    va_list va;
    if (cur != nul) PyErr_SetRaisedException(Py_NewRef(cur));
    va_start(va, format);
    PyObject *r = size_t_name ? _Py_VaBuildValue_SizeT(format, va) : Py_VaBuildValue(format, va);
    va_end(va);
    PyObject *e = PyErr_GetRaisedException(), *t = PyTuple_New(2);
    PyTuple_SET_ITEM(t, 0, r ? r : Py_NewRef(nul));
    PyTuple_SET_ITEM(t, 1, e ? e : Py_NewRef(nul));
    return t;
}
static void note(int f, void *arg)
{
    PyObject *e = PyErr_GetRaisedException(), *s = PyUnicode_FromFormat("conv %d %zd %s", f, (Py_ssize_t)(intptr_t)arg, e ? "true" : "false");
    PyList_Append(lg, s);
    Py_DECREF(s);
    PyErr_SetRaisedException(e);
}
PyObject *bvl_conv0(void *arg) { note(0, arg); return PyLong_FromSsize_t((Py_ssize_t)(intptr_t)arg); }
PyObject *bvl_conv1(void *arg) { note(1, arg); PyErr_SetString(PyExc_ValueError, "conv"); return NULL; }
PyObject *bvl_conv2(void *arg) { note(2, arg); return NULL; }

/* The object at an address, whose reference is taken over */
static PyObject *take(PyObject *self, PyObject *p) { return (PyObject *)PyLong_AsVoidPtr(p); }
static PyObject *give(PyObject *self, PyObject *o) { return Py_NewRef(Py_NewRef(o)); }
static PyMethodDef methods[] = {{"take", take, METH_O}, {"give", give, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_bvl_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_bvl_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    lg = PyList_New(0);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "log", lg);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
