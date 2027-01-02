/* The C side of difftest/corelibs_ucn.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole with its tables. PyMem_NEW() fails when the test says so. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#include "Python.h"
#include "pycore_object.h"
static int no_memory;
#undef PyMem_NEW
#define PyMem_NEW(type, n) ((type *)(no_memory ? NULL : PyMem_Malloc((n) * sizeof(type))))
#define PyInit_unicodedata my_init_unicodedata
#include "Modules/unicodedata.c"

static PreviousDBVersion old_self;
static PyObject *record(PyObject *self, PyObject *a) { const _PyUnicode_DatabaseRecord *r = _getrecord_ex(PyLong_AsUnsignedLong(a)); return Py_BuildValue("ii", r->combining, r->normalization_quick_check); }
static PyObject *who(PyObject *self, int older)
{
    old_self.getrecord = get_change_3_2_0; old_self.normalization = normalization_3_2_0; ((PyObject *)&old_self)->ob_type = &PyBaseObject_Type;
    return older == 1 ? (PyObject *)&old_self : older == 2 ? NULL : self;
}
static PyObject *set_no_memory(PyObject *self, PyObject *a) { no_memory = PyObject_IsTrue(a); Py_RETURN_NONE; }
/* sort(text, start, end): on a copy with the kind of the text, or with four bytes */
static PyObject *sort(PyObject *self, PyObject *args)
{
    PyObject *s; Py_ssize_t a, b; int wide;
    if (!PyArg_ParseTuple(args, "Unni", &s, &a, &b, &wide)) return NULL;
    Py_ssize_t n = PyUnicode_GET_LENGTH(s);
    int kind = wide ? PyUnicode_4BYTE_KIND : PyUnicode_KIND(s);
    void *d = PyMem_Calloc(n + 1, 4);
    for (Py_ssize_t i = 0; i < n; i++) PyUnicode_WRITE(kind, d, i, PyUnicode_READ_CHAR(s, i));
    canonical_ordering_sort_insertion(kind, d, a, b);
    PyObject *l = PyList_New(0);
    for (Py_ssize_t i = 0; i < n; i++) PyList_Append(l, PyLong_FromUnsignedLong(PyUnicode_READ(kind, d, i)));
    PyMem_Free(d); return l;
}
/* find(table or 0 for the first, 1 for the last, code) */
static PyObject *find(PyObject *self, PyObject *args)
{
    PyObject *t; unsigned int code; struct reindex l[16] = {{0}};
    if (!PyArg_ParseTuple(args, "OI", &t, &code)) return NULL;
    if (PyLong_Check(t)) return PyLong_FromLong(find_nfc_index(PyLong_AsLong(t) ? nfc_last : nfc_first, code));
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(t); i++) { int a, b, c; if (!PyArg_ParseTuple(PyList_GET_ITEM(t, i), "iii", &a, &b, &c)) return NULL; l[i].start = a; l[i].count = b; l[i].index = c; }
    return PyLong_FromLong(find_nfc_index(l, code));
}
static PyObject *reindexes(PyObject *self, PyObject *a)
{
    const struct reindex *t = PyObject_IsTrue(a) ? nfc_last : nfc_first; PyObject *l = PyList_New(0);
    do PyList_Append(l, Py_BuildValue("(iii)", t->start, t->count, t->index)); while (t++->start);
    return l;
}
static PyObject *quick(PyObject *self, PyObject *args)
{
    int older, c, k, y; PyObject *s;
    if (!PyArg_ParseTuple(args, "iUiii", &older, &s, &c, &k, &y)) return NULL;
    return PyLong_FromLong(is_normalized_quickcheck(who(self, older), s, c, k, y));
}
/* the outside calls nfd_nfkd() and nfc_nfkc() by themselves */
static PyObject *form(PyObject *self, PyObject *args)
{
    int older, c, k; PyObject *s;
    if (!PyArg_ParseTuple(args, "iUii", &older, &s, &c, &k)) return NULL;
    return (c ? nfc_nfkc : nfd_nfkd)(who(self, older), s, k);
}
static PyObject *both(PyObject *self, PyObject *args)
{
    int older, is; PyObject *s, *f;
    if (!PyArg_ParseTuple(args, "iiUU", &is, &older, &f, &s)) return NULL;
    return (is ? unicodedata_UCD_is_normalized_impl : unicodedata_UCD_normalize_impl)(who(self, older), f, s);
}
static PyMethodDef shim_methods[] = {{"record", record, METH_O}, {"set_no_memory", set_no_memory, METH_O}, {"sort", sort, METH_VARARGS}, {"find", find, METH_VARARGS}, {"reindexes", reindexes, METH_O}, {"quick", quick, METH_VARARGS}, {"form", form, METH_VARARGS}, {"both", both, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_ucn_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_ucn_shim(void) { return PyModule_Create(&shim_def); }
