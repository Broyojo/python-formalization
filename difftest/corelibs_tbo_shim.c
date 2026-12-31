/* The C side of difftest/corelibs_tbo.py: calls of the functions of Python/traceback.c that python3 exports. */
#include <Python.h>
#include <frameobject.h>

PyObject *_PyTraceBack_FromFrame(PyObject *, PyFrameObject *);
void _PyTraceback_Add(const char *, const char *, int);

/* run(op, exception or None, a, b, line) -> (answer, exception that is set or None) */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *op;
    PyObject *e, *a, *b, *r = NULL;
    int n;
    if (!PyArg_ParseTuple(args, "sOOOi", &op, &e, &a, &b, &n))
        return NULL;
    if (e != Py_None)
        PyErr_SetRaisedException(Py_NewRef(e));
    if (strcmp(op, "from") == 0) r = _PyTraceBack_FromFrame(a == Py_None ? NULL : a, (PyFrameObject *)b);
    else if (strcmp(op, "here") == 0) { n = PyTraceBack_Here((PyFrameObject *)a); e = PyErr_GetRaisedException(); return Py_BuildValue("(iN)", n, e ? e : Py_NewRef(Py_None)); }
    else _PyTraceback_Add(PyBytes_AS_STRING(a), PyBytes_AS_STRING(b), n);
    e = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", r ? r : Py_NewRef(Py_None), e ? e : Py_NewRef(Py_None));
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_tbo_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_tbo_shim(void) { return PyModule_Create(&D); }
