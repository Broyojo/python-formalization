/* The C side of difftest/corelibs_exm.py: calls of the functions of Python/errors.c that make an OSError, an ImportError or a class. */
#include <Python.h>
#include <errno.h>
#include <signal.h>

PyObject *PyErr_SetImportErrorSubclass(PyObject *, PyObject *, PyObject *, PyObject *);

static PyObject *nul;
#define P(x) ((x) == nul ? NULL : (x))
#define OUT(x) ((x) ? (x) : Py_NewRef(nul))
#define B(x) ((x) == nul ? NULL : PyBytes_AsString(x))

static PyObject *run(PyObject *self, PyObject *args)
{
    const char *op;
    PyObject *a, *b, *c, *d, *r = NULL;
    int no, sig;
    if (!PyArg_ParseTuple(args, "sOOOOii", &op, &a, &b, &c, &d, &no, &sig))
        return NULL;
#define IS(x) (strcmp(op, x) == 0)
    if (sig)
        raise(SIGUSR1);
    errno = no;
    if (IS("errnoobjs")) r = PyErr_SetFromErrnoWithFilenameObjects(a, P(b), P(c));
    else if (IS("errnoobj")) r = PyErr_SetFromErrnoWithFilenameObject(a, P(b));
    else if (IS("errno")) r = PyErr_SetFromErrno(a);
    else if (IS("errnoname")) r = PyErr_SetFromErrnoWithFilename(a, B(b));
    else if (IS("importsub")) r = PyErr_SetImportErrorSubclass(a, P(b), P(c), P(d));
    else if (IS("import")) r = PyErr_SetImportError(P(a), P(b), P(c));
    else if (IS("new")) r = PyErr_NewException(PyBytes_AsString(a), P(b), P(c));
    else if (IS("newdoc")) r = PyErr_NewExceptionWithDoc(PyBytes_AsString(a), B(d), P(b), P(c));
    else abort();
    PyObject *cur = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", OUT(r), OUT(cur));
}
static PyMethodDef F[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef D = {PyModuleDef_HEAD_INIT, "corelibs_exm_shim", NULL, -1, F};
PyMODINIT_FUNC PyInit_corelibs_exm_shim(void)
{
    PyObject *m = PyModule_Create(&D);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    if (m && PyModule_AddObjectRef(m, "NULL", nul) < 0)
        return NULL;
    return m;
}
