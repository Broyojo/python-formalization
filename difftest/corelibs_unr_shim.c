/* The C side of difftest/corelibs_unr.py: calls of the functions of Python/errors.c that report an exception which nobody can handle. */
#include <Python.h>

static PyObject *nul;
#define P(x) ((x) == nul ? NULL : (x))
#define OUT(x) ((x) ? (x) : Py_NewRef(nul))

static PyObject *run(PyObject *self, PyObject *args)
{
    const char *op;
    PyObject *cur, *a, *b, *c, *r = NULL;
    if (!PyArg_ParseTuple(args, "sOOOO", &op, &cur, &a, &b, &c))
        return NULL;
    long num = PyLong_Check(c) ? PyLong_AsLong(c) : 0;
    const char *as = PyBytes_Check(a) ? PyBytes_AS_STRING(a) : "", *bs = PyBytes_Check(b) ? PyBytes_AS_STRING(b) : "";
#define IS(x) (strcmp(op, x) == 0)
#define KIND(x) (strcmp(as, x) == 0)
    if (P(cur))
        PyErr_SetRaisedException(Py_NewRef(cur));
    if (IS("write")) PyErr_WriteUnraisable(P(a));
    else if (IS("default")) r = PyObject_CallOneArg(a, b);
    else if (IS("format")) {
        if (KIND("R")) PyErr_FormatUnraisable("a %R b", b);
        else if (KIND("S")) PyErr_FormatUnraisable("%S", b);
        else if (KIND("two")) PyErr_FormatUnraisable("%Rx%R", b, c);
        else if (KIND("sd")) PyErr_FormatUnraisable("[%s] %ld%%", bs, num);
        else PyErr_FormatUnraisable("plain");
    }
    else abort();
    cur = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", OUT(r), OUT(cur));
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_unr_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_unr_shim(void)
{
    PyObject *m = PyModule_Create(&D);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    if (m && PyModule_AddObjectRef(m, "NULL", nul) < 0)
        return NULL;
    return m;
}
