/* The C side of difftest/corelibs_msp.py: calls of functions of Python/modsupport.c. */
#include <Python.h>
#include <string.h>

int _Py_convert_optional_to_ssize_t(PyObject *, void *);
int _Py_convert_optional_to_non_negative_ssize_t(PyObject *, void *);
#undef Py_PACK_VERSION
#undef Py_PACK_FULL_VERSION
PyAPI_FUNC(uint32_t) Py_PACK_FULL_VERSION(int, int, int, int, int);
PyAPI_FUNC(uint32_t) Py_PACK_VERSION(int, int);

static PyObject *nul, *lg;
#define A(i) PyTuple_GET_ITEM(args, i)
#define I(i) (int)PyLong_AsLong(A(i))
#define IS(x) (!strcmp(op, x))
#define UNTOUCHED ((Py_ssize_t)0x5a5b5c5d5e5f6061)

static PyObject *result(int r, PyObject *x)
{
    PyObject *e = PyErr_GetRaisedException(), *log = PyList_GetSlice(lg, 0, PyList_GET_SIZE(lg));
    return Py_BuildValue("(iNNN)", r, x, e ? e : Py_NewRef(nul), log);
}
/* op, object, exception that is set */
static PyObject *convert(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    Py_ssize_t n = UNTOUCHED;
    if (A(2) != nul) PyErr_SetRaisedException(Py_NewRef(A(2)));
    int r = IS("convert") ? _Py_convert_optional_to_ssize_t(A(1), &n) : _Py_convert_optional_to_non_negative_ssize_t(A(1), &n);
    PyObject *e = PyErr_GetRaisedException(), *x = n == UNTOUCHED ? Py_NewRef(nul) : PyLong_FromSsize_t(n);
    PyErr_SetRaisedException(e);
    return result(r, x);
}
/* op, module, name, value (an object, NULL, an int or bytes), exception that is set; the third part of the answer is the change of the references to the value */
static PyObject *add(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0)), *name = PyBytes_AS_STRING(A(2));
    PyObject *m = A(1), *v = A(3) == nul ? NULL : A(3);
    int r;
    long n = PyLong_CheckExact(A(3)) ? PyLong_AsLong(A(3)) : 0;
    Py_ssize_t before = v ? Py_REFCNT(v) : 0;
    if (A(4) != nul) PyErr_SetRaisedException(Py_NewRef(A(4)));
    if (IS("ref")) r = PyModule_AddObjectRef(m, name, v);
    else if (IS("add")) r = PyModule_Add(m, name, v);
    else if (IS("object")) r = PyModule_AddObject(m, name, v);
    else if (IS("int")) r = PyModule_AddIntConstant(m, name, n);
    else r = PyModule_AddStringConstant(m, name, PyBytes_AS_STRING(v));
    Py_ssize_t change = v ? Py_REFCNT(v) - before : 0;
    for (Py_ssize_t i = change; v && i < 1; i++) Py_INCREF(v);
    PyObject *e = PyErr_GetRaisedException(), *x = PyLong_FromSsize_t(change);
    PyErr_SetRaisedException(e);
    return result(r, x);
}
/* module, tp_name or None, whether the class is made ready before, exception that is set; the third part of the answer is the class */
static PyObject *addtype(PyObject *self, PyObject *args)
{
    PyTypeObject *t = calloc(1, sizeof *t);
    Py_SET_REFCNT((PyObject *)t, 1000);
    t->tp_name = A(1) == Py_None ? NULL : strdup(PyBytes_AS_STRING(A(1)));
    t->tp_basicsize = sizeof(PyObject);
    t->tp_flags = Py_TPFLAGS_DEFAULT;
    if (A(2) == Py_True && PyType_Ready(t) < 0) return NULL;
    if (A(3) != nul) PyErr_SetRaisedException(Py_NewRef(A(3)));
    int r = PyModule_AddType(A(0), t);
    PyObject *e = PyErr_GetRaisedException();
    if (Py_TYPE(t) == NULL) Py_SET_TYPE((PyObject *)t, &PyType_Type);
    PyErr_SetRaisedException(e);
    return result(r, A(1) == Py_None ? Py_NewRef(nul) : (PyObject *)t);
}
/* fields or None, name or None, exception that is set */
static PyObject *check(PyObject *self, PyObject *args)
{
    PyABIInfo info;
    PyObject *t = A(0);
    if (t != Py_None) {
#define F(i) PyLong_AsUnsignedLong(PyList_GET_ITEM(t, i))
        info.abiinfo_major_version = F(0); info.abiinfo_minor_version = F(1); info.flags = F(2); info.build_version = F(3); info.abi_version = F(4);
    }
    if (A(2) != nul) PyErr_SetRaisedException(Py_NewRef(A(2)));
    return result(PyABIInfo_Check(t == Py_None ? NULL : &info, A(1) == Py_None ? NULL : PyBytes_AS_STRING(A(1))), Py_NewRef(nul));
}
static PyObject *packfull(PyObject *self, PyObject *args) { return PyLong_FromUnsignedLong(Py_PACK_FULL_VERSION(I(0), I(1), I(2), I(3), I(4))); }
static PyObject *pack(PyObject *self, PyObject *args) { return PyLong_FromUnsignedLong(Py_PACK_VERSION(I(0), I(1))); }
static PyMethodDef methods[] = {{"convert", convert, METH_VARARGS}, {"add", add, METH_VARARGS}, {"addtype", addtype, METH_VARARGS}, {"check", check, METH_VARARGS}, {"packfull", packfull, METH_VARARGS}, {"pack", pack, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_msp_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_msp_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    lg = PyList_New(0);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "log", lg);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
