/* The C side of difftest/corelibs_smb.py: calls of the functions of Python/structmember.c and Python/pystrcmp.c.
   The object is a block of bytes with the head of a variable object; its type has the wanted name and tp_itemsize. */
#include <Python.h>
#include <string.h>

static PyObject *nul, *lg;
static union { PyVarObject head; char raw[1024]; long double align; } block;

#define A(i) PyTuple_GET_ITEM(args, i)
#define N(i) PyLong_AsSsize_t(A(i))
/* op, name of the class, tp_itemsize, size, bytes behind the head, pointers in them as (place, object or bytes), name of the member, type, offset, flags, value, exception that is set */
static PyObject *member(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    PyType_Slot slots[] = {{0, NULL}};
    PyType_Spec spec = {PyUnicode_AsUTF8(A(1)), sizeof(PyVarObject), (int)N(2), Py_TPFLAGS_DEFAULT, slots};
    PyObject *type = PyType_FromSpec(&spec);
    if (type == NULL) return NULL;
    memset(&block, 0xAA, sizeof block);
    memset(&block, 0, sizeof(PyVarObject));
    Py_SET_REFCNT((PyObject *)&block, 1000);
    Py_SET_TYPE((PyObject *)&block, (PyTypeObject *)type);
    Py_SET_SIZE(&block.head, N(3));
    Py_ssize_t n = PyBytes_GET_SIZE(A(4));
    memcpy(block.raw + sizeof(PyVarObject), PyBytes_AS_STRING(A(4)), n);
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(A(5)); i++) {
        PyObject *t = PyList_GET_ITEM(A(5), i), *o = PyTuple_GET_ITEM(t, 2);
        void *p = PyTuple_GET_ITEM(t, 1) == Py_True ? (void *)PyBytes_AS_STRING(o) : (void *)Py_NewRef(o);
        memcpy(block.raw + PyLong_AsSsize_t(PyTuple_GET_ITEM(t, 0)), &p, sizeof p);
    }
    PyMemberDef m = {PyUnicode_AsUTF8(A(6)), (int)N(7), N(8), (int)N(9), NULL};
    PyObject *v = A(10) == nul ? NULL : A(10), *r;
    if (A(11) != nul) PyErr_SetRaisedException(Py_NewRef(A(11)));
    if (!strcmp(op, "get")) r = PyMember_GetOne((char *)&block, &m);
    else { int i = PyMember_SetOne((char *)&block, &m, v); PyObject *e = PyErr_GetRaisedException(); r = PyLong_FromLong(i); PyErr_SetRaisedException(e); }
    PyObject *e = PyErr_GetRaisedException(), *log = PyList_GetSlice(lg, 0, PyList_GET_SIZE(lg));
    Py_DECREF(type);
    return Py_BuildValue("(NNNN)", r ? r : Py_NewRef(nul), PyBytes_FromStringAndSize(block.raw + sizeof(PyVarObject), n), e ? e : Py_NewRef(nul), log);
}
static PyObject *ncmp(PyObject *self, PyObject *args) { return PyLong_FromLong(PyOS_mystrnicmp(PyBytes_AS_STRING(A(0)), PyBytes_AS_STRING(A(1)), N(2))); }
static PyObject *icmp(PyObject *self, PyObject *args) { return PyLong_FromLong(PyOS_mystricmp(PyBytes_AS_STRING(A(0)), PyBytes_AS_STRING(A(1)))); }
static PyMethodDef methods[] = {{"member", member, METH_VARARGS}, {"ncmp", ncmp, METH_VARARGS}, {"icmp", icmp, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_smb_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_smb_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    lg = PyList_New(0);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "log", lg);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
