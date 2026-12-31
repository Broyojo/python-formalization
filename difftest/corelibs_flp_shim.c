/* The C side of difftest/corelibs_flp.py: frames whose fast locals have the wanted names, kinds and values, and the slots of FrameLocalsProxy. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "frameobject.h"
#include "internal/pycore_code.h"
#include "internal/pycore_frame.h"
#include "internal/pycore_interpframe.h"
#include "internal/pycore_object.h"

static PyObject *nul;
#define A(i) PyTuple_GET_ITEM(args, i)
#define NEW(o) ((o) ? Py_NewRef(o) : Py_NewRef(nul))

/* code (a copy that nobody else has), kinds, globals */
static PyObject *make(PyObject *self, PyObject *args)
{
    PyCodeObject *co = (PyCodeObject *)A(0);
    Py_SETREF(co->co_localspluskinds, PyBytes_FromStringAndSize(PyBytes_AS_STRING(A(1)), PyBytes_GET_SIZE(A(1))));
    return (PyObject *)PyFrame_New(PyThreadState_Get(), co, A(2), NULL);
}
/* frame, place, object or NULL */
static PyObject *poke(PyObject *self, PyObject *args)
{
    _PyStackRef *p = _PyFrame_GetLocalsArray(((PyFrameObject *)A(0))->f_frame) + PyLong_AsLong(A(1)), old = *p;
    *p = A(2) == nul ? PyStackRef_NULL : PyStackRef_FromPyObjectNew(A(2));
    PyStackRef_XCLOSE(old);
    Py_RETURN_NONE;
}
/* the fast locals, the extra names, what f_overwritten_fast_locals keeps */
static PyObject *dump(PyObject *self, PyObject *o)
{
    PyFrameObject *f = (PyFrameObject *)o;
    int n = _PyFrame_GetCode(f->f_frame)->co_nlocalsplus;
    PyObject *l = PyList_New(n);
    for (int i = 0; i < n; i++) {
        _PyStackRef r = _PyFrame_GetLocalsArray(f->f_frame)[i];
        PyList_SET_ITEM(l, i, PyStackRef_IsNull(r) ? Py_NewRef(nul) : Py_NewRef(PyStackRef_AsPyObjectBorrow(r)));
    }
    return Py_BuildValue("(NNN)", l, f->f_extra_locals ? PyDict_Copy(f->f_extra_locals) : Py_NewRef(nul), NEW(f->f_overwritten_fast_locals));
}
static PyObject *immortal(PyObject *self, PyObject *o) { return PyBool_FromLong(_Py_IsImmortal(o)); }
/* name of the slot, two objects, a number: the answer and the exception that is set then */
static PyObject *slot(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    PyObject *a = A(1), *b = A(2), *r = NULL;
    PyTypeObject *t = &PyFrameLocalsProxy_Type;
    if (!strcmp(op, "or")) r = t->tp_as_number->nb_or(a, b);
    else if (!strcmp(op, "ior")) r = t->tp_as_number->nb_inplace_or(a, b);
    else if (!strcmp(op, "cmp")) r = t->tp_richcompare(a, b, (int)PyLong_AsLong(A(3)));
    else if (!strcmp(op, "in")) { int i = t->tp_as_sequence->sq_contains(a, b); if (i >= 0) r = PyLong_FromLong(i); }
    PyObject *e = PyErr_GetRaisedException();
    PyObject *x = Py_BuildValue("(OO)", r ? r : nul, e ? e : nul);
    Py_XDECREF(r); Py_XDECREF(e);
    return x;
}
static PyMethodDef methods[] = {{"make", make, METH_VARARGS}, {"poke", poke, METH_VARARGS}, {"dump", dump, METH_O}, {"immortal", immortal, METH_O}, {"slot", slot, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_flp_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_flp_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
