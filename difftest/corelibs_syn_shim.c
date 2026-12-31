/* The C side of difftest/corelibs_syn.py: calls of the functions of Python/errors.c for the place of a SyntaxError and the line of the source. */
#include <Python.h>

PyObject *_PyErr_ProgramDecodedTextObject(PyObject *, int, const char *);
int _PyErr_EmitSyntaxWarning(PyObject *, PyObject *, int, int, int, int, PyObject *);

static PyObject *nul;
#define P(x) ((x) == nul ? NULL : (x))
#define OUT(x) ((x) ? (x) : Py_NewRef(nul))
#define B(x) ((x) == nul ? NULL : PyBytes_AsString(x))

static PyObject *run(PyObject *self, PyObject *args)
{
    const char *op;
    PyObject *cur, *a, *b, *r = NULL;
    int n, c, el, ec;
    if (!PyArg_ParseTuple(args, "sOOOiiii", &op, &cur, &a, &b, &n, &c, &el, &ec))
        return NULL;
#define IS(x) (strcmp(op, x) == 0)
    if (P(cur))
        PyErr_SetRaisedException(Py_NewRef(cur));
    if (IS("ranged")) PyErr_RangedSyntaxLocationObject(P(a), n, c, el, ec);
    else if (IS("obj")) PyErr_SyntaxLocationObject(P(a), n, c);
    else if (IS("ex")) PyErr_SyntaxLocationEx(B(a), n, c);
    else if (IS("line")) PyErr_SyntaxLocation(B(a), n);
    else if (IS("decoded")) r = _PyErr_ProgramDecodedTextObject(P(a), n, B(b));
    else if (IS("progobj")) r = PyErr_ProgramTextObject(P(a), n);
    else if (IS("prog")) r = PyErr_ProgramText(B(a), n);
    else if (IS("emit")) {
        PyObject *m = PyUnicode_FromString("mod");
        n = _PyErr_EmitSyntaxWarning(a, b, n, c, el, ec, m);
        cur = PyErr_GetRaisedException();
        return Py_BuildValue("(iN)", n, OUT(cur));
    }
    else abort();
    cur = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", OUT(r), OUT(cur));
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_syn_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_syn_shim(void)
{
    PyObject *m = PyModule_Create(&D);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    if (m && PyModule_AddObjectRef(m, "NULL", nul) < 0)
        return NULL;
    return m;
}
