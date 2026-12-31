/* The C side of difftest/corelibs_tbp.py: calls of the two functions of Python/traceback.c that print a traceback or a source line and that python3 exports. */
#include <Python.h>

int _Py_DisplaySourceLine(PyObject *, PyObject *, int, int, int *, PyObject **);

/* print(traceback or NULL for "NULL", file) -> (answer, exception that is set or None) */
static PyObject *print(PyObject *self, PyObject *args)
{
    PyObject *v, *f, *e;
    int null;
    if (!PyArg_ParseTuple(args, "OpO", &v, &null, &f))
        return NULL;
    int r = PyTraceBack_Print(null ? NULL : v, f);
    e = PyErr_GetRaisedException();
    return Py_BuildValue("(iN)", r, e ? e : Py_NewRef(Py_None));
}
/* display(file, name, NULL for the name, line, indent, truncation or None, whether the line is wanted) -> (answer, truncation or None, line or None, exception) */
static PyObject *display(PyObject *self, PyObject *args)
{
    PyObject *f, *n, *t, *line = NULL, *e;
    int null, l, i, want, trunc = 0;
    if (!PyArg_ParseTuple(args, "OOpiiOp", &f, &n, &null, &l, &i, &t, &want))
        return NULL;
    if (t != Py_None)
        trunc = PyLong_AsLong(t);
    int r = _Py_DisplaySourceLine(f, null ? NULL : n, l, i, t == Py_None ? NULL : &trunc, want ? &line : NULL);
    e = PyErr_GetRaisedException();
    return Py_BuildValue("(iNNN)", r, t == Py_None ? Py_NewRef(Py_None) : PyLong_FromLong(trunc), line ? line : Py_NewRef(Py_None), e ? e : Py_NewRef(Py_None));
}
static PyMethodDef F[] = {{"print", print, METH_VARARGS}, {"display", display, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_tbp_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_tbp_shim(void) { return PyModule_Create(&D); }
