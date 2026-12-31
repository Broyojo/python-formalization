/* The C side of difftest/corelibs_function.py: watchers that ask a Python function, the fields of a function with NUL for NULL, and calls that take NULL. */
#include <Python.h>

static PyObject *hook, *nul;
static vectorcallfunc standard;

#define N(x) ((x) ? (x) : nul)
#define P(x) ((x) == nul ? NULL : (x))
#define W(k) static int w##k(PyFunction_WatchEvent e, PyFunctionObject *f, PyObject *v) { return seen(k, e, f, v); }

static int seen(int k, PyFunction_WatchEvent e, PyFunctionObject *f, PyObject *v)
{
    if (e == PyFunction_EVENT_DESTROY)
        return 0;
    PyObject *r = PyObject_CallFunction(hook, "iiOO", k, (int)e, f, N(v));
    Py_XDECREF(r);
    return r ? 0 : -1;
}
W(0) W(1) W(2) W(3) W(4) W(5) W(6) W(7) W(8)
static PyFunction_WatchCallback all[] = {w0, w1, w2, w3, w4, w5, w6, w7, w8};

static PyObject *other(PyObject *f, PyObject *const *a, size_t n, PyObject *names) { return PyUnicode_FromString("the vectorcall of the shim"); }

static PyObject *setup(PyObject *m, PyObject *args)
{
    PyObject *f;
    if (!PyArg_ParseTuple(args, "OOO", &hook, &nul, &f))
        return NULL;
    Py_INCREF(hook);
    Py_INCREF(nul);
    standard = ((PyFunctionObject *)f)->vectorcall;
    Py_RETURN_NONE;
}
static PyObject *add(PyObject *m, PyObject *k)
{
    int i = PyFunction_AddWatcher(all[PyLong_AsLong(k)]);
    return i < 0 ? NULL : PyLong_FromLong(i);
}
static PyObject *clear(PyObject *m, PyObject *k)
{
    if (PyFunction_ClearWatcher((int)PyLong_AsLong(k)) < 0)
        return NULL;
    Py_RETURN_NONE;
}
#define FIELDS(X) X(0, func_globals) X(1, func_builtins) X(2, func_code) X(3, func_name) X(4, func_qualname) X(6, func_defaults) X(7, func_kwdefaults) X(8, func_closure) X(9, func_doc) X(10, func_module) X(11, func_annotations) X(12, func_annotate) X(13, func_typeparams)
static PyObject *fields(PyObject *m, PyObject *o)
{
    PyFunctionObject *f = (PyFunctionObject *)o;
    PyObject *t = PyTuple_New(14);
#define GET(i, x) PyTuple_SET_ITEM(t, i, Py_NewRef(N(f->x)));
    FIELDS(GET)
    PyTuple_SET_ITEM(t, 5, PyUnicode_FromString(f->vectorcall == standard ? "standard" : f->vectorcall == other ? "other" : "?"));
    return t;
}
/* The fields as they are given; the caller keeps the invariants. */
static PyObject *store(PyObject *m, PyObject *args)
{
    PyFunctionObject *f;
    PyObject *t;
    if (!PyArg_ParseTuple(args, "OO", &f, &t))
        return NULL;
#define SET(i, x) Py_XSETREF(f->x, Py_XNewRef(P(PyTuple_GET_ITEM(t, i))));
    FIELDS(SET)
    Py_RETURN_NONE;
}
static PyObject *setvec(PyObject *m, PyObject *args)
{
    PyFunctionObject *f;
    int s;
    if (!PyArg_ParseTuple(args, "Oi", &f, &s))
        return NULL;
    PyFunction_SetVectorcall(f, s ? standard : other);
    Py_RETURN_NONE;
}
/* PyEval_EvalCodeEx(), which makes a function; what the code gives is dropped. */
static PyObject *eval(PyObject *m, PyObject *args)
{
    PyObject *co, *g, *d, *kw, *c;
    if (!PyArg_ParseTuple(args, "OOOOO", &co, &g, &d, &kw, &c))
        return NULL;
    Py_ssize_t n = d == nul ? 0 : PyTuple_GET_SIZE(d);
    PyObject *r = PyEval_EvalCodeEx(co, g, NULL, NULL, 0, NULL, 0, n ? &PyTuple_GET_ITEM(d, 0) : NULL, (int)n, P(kw), P(c));
    if (r == NULL)
        PyErr_Clear();
    Py_XDECREF(r);
    Py_RETURN_NONE;
}
static PyMethodDef methods[] = {{"setup", setup, METH_VARARGS}, {"add", add, METH_O}, {"clear", clear, METH_O}, {"fields", fields, METH_O}, {"store", store, METH_VARARGS}, {"setvec", setvec, METH_VARARGS}, {"eval", eval, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_function_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_function_shim(void) { return PyModule_Create(&def); }
