/* The C side of difftest/corelibs_ucf.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole with its tables. What nfd_nfkd() and nfc_nfkc() ask for and give back is written down, and one request can be refused. A buffer has other numbers in it before, and room behind it that is looked at when it is given back. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#include "Python.h"
#include "pycore_object.h"
static PyObject *told; /* NULL: as it is */
static int refuse, asked, over;
#define PAD 64
static Py_UCS4 *out; static Py_ssize_t out_n;
static void tell(PyObject *o) { PyList_Append(told, o); Py_DECREF(o); }
static int yes(void) { return asked++ != refuse; }
static void soil(Py_UCS4 *p, Py_ssize_t from, Py_ssize_t n) { for (Py_ssize_t i = from; i < n + PAD; i++) p[i] = 0xABABABAB; }
static void look(Py_UCS4 *p, Py_ssize_t n) { for (Py_ssize_t i = n; i < n + PAD; i++) if (p[i] != 0xABABABAB) over = 1; }
static void *my_new(Py_ssize_t n, size_t size)
{
    if (!told) return PyMem_Malloc(n * size);
    int ok = yes(); tell(Py_BuildValue("(sni)", "new", n, ok));
    if (!ok) return NULL;
    out = PyMem_Malloc((n + PAD) * 4); out_n = n; soil(out, 0, n); return out;
}
static void *my_realloc(void *p, size_t bytes)
{
    if (!told) return PyMem_Realloc(p, bytes);
    Py_ssize_t n = bytes / 4; int ok = yes(); tell(Py_BuildValue("(sni)", p == out ? "grow" : "realloc", n, ok));
    if (!ok) return NULL;
    look(p, out_n);
    Py_UCS4 *q = PyMem_Malloc((n + PAD) * 4); soil(q, 0, n); memcpy(q, p, out_n * 4); PyMem_Free(p); out = q; out_n = n; return q;
}
static Py_UCS4 *sorting; static Py_ssize_t sorting_n;
static void *my_resize(void *p, Py_ssize_t n, size_t size)
{
    if (!told) return PyMem_Realloc(p, n * size);
    int ok = yes(); tell(Py_BuildValue("(sni)", p == sorting ? "resize" : "resize another", n, ok));
    if (!ok) return NULL;
    if (sorting) { look(sorting, sorting_n); PyMem_Free(sorting); }
    sorting = PyMem_Malloc((n + PAD) * 4); sorting_n = n; soil(sorting, 0, n); return sorting;
}
static void my_free(void *p)
{
    if (!told) { PyMem_Free(p); return; }
    if (p && p == out) { look(out, out_n); tell(PyUnicode_FromString("freeOut")); out = NULL; PyMem_Free(p); }
    else if (p == sorting) { if (p) look(sorting, sorting_n); tell(PyUnicode_FromString("freeSort")); sorting = NULL; PyMem_Free(p); }
    else tell(PyUnicode_FromString("free of another"));
}
static PyObject *my_str(int kind, const void *d, Py_ssize_t n)
{
    PyObject *s = PyUnicode_FromKindAndData(kind, d, n);
    if (!told) return s;
    int ok = yes(); tell(Py_BuildValue("(sNi)", "str", PyUnicode_FromKindAndData(kind, d, n), ok)); /* a str of its own: the sort changes s later */
    if (ok) return s;
    Py_DECREF(s); PyErr_SetString(PyExc_LookupError, "no str"); return NULL;
}
static void my_decref(PyObject *o) { if (told) tell(PyUnicode_FromString("drop")); Py_DECREF(o); }
#undef PyMem_NEW
#undef PyMem_Realloc
#undef PyMem_Resize
#undef PyMem_Free
#undef Py_DECREF
#define PyMem_NEW(type, n) ((type *)my_new((n), sizeof(type)))
#define PyMem_Realloc my_realloc
#define PyMem_Resize(p, type, n) ((p) = (type *)my_resize((p), (n), sizeof(type)))
#define PyMem_Free my_free
#define PyUnicode_FromKindAndData my_str
#define Py_DECREF(o) my_decref((PyObject *)(o))
#define PyInit_unicodedata my_init_unicodedata
#include "Modules/unicodedata.c"
#undef Py_DECREF
#undef PyMem_Free
#define Py_DECREF(o) Py_DecRef((PyObject *)(o))

static PreviousDBVersion old_self;
static PyObject *who(PyObject *self, int older)
{
    old_self.getrecord = get_change_3_2_0; old_self.normalization = normalization_3_2_0; ((PyObject *)&old_self)->ob_type = &PyBaseObject_Type;
    return older == 1 ? (PyObject *)&old_self : older == 2 ? NULL : self;
}
/* facts(code): the class, the place in decomp_data, and for 3.2.0 category_changed and the correction */
static PyObject *facts(PyObject *self, PyObject *a)
{
    Py_UCS4 c = PyLong_AsUnsignedLong(a);
    return Py_BuildValue("iiik", _getrecord_ex(c)->combining, decomp_index2[(decomp_index1[c >> DECOMP_SHIFT] << DECOMP_SHIFT) + (c & 127)], get_change_3_2_0(c)->category_changed, (unsigned long)normalization_3_2_0(c));
}
static PyObject *array(PyObject *self, PyObject *a)
{
    PyObject *l = PyList_New(0);
#define ALL(t) for (size_t i = 0; i < Py_ARRAY_LENGTH(t); i++) tell(PyLong_FromUnsignedLong(t[i]))
#define ROWS(t) for (size_t i = 0; i < Py_ARRAY_LENGTH(t); i++) tell(Py_BuildValue("(iii)", t[i].start, t[i].count, t[i].index))
    told = l;
    switch (PyLong_AsLong(a)) { case 0: ALL(decomp_data); break; case 1: ALL(comp_index); break; case 2: ALL(comp_data); break; case 3: ROWS(nfc_first); break; case 4: ROWS(nfc_last); break; default: tell(PyLong_FromLong(TOTAL_LAST)); }
    told = NULL; return l;
}
/* form(older, text, c, k, which request is refused): the result or the name of the exception, a write beyond a buffer, and the events */
static PyObject *form(PyObject *self, PyObject *args)
{
    int older, c, k, r; PyObject *s;
    if (!PyArg_ParseTuple(args, "iUiii", &older, &s, &c, &k, &r)) return NULL;
    PyObject *l = PyList_New(0);
    refuse = r; asked = over = 0; out = sorting = NULL; told = l;
    PyObject *v = (c ? nfc_nfkc : nfd_nfkd)(who(self, older), s, k);
    told = NULL;
    if (!v) { PyObject *e = PyErr_GetRaisedException(); v = PyBytes_FromString(Py_TYPE(e)->tp_name); Py_DECREF(e); }
    return Py_BuildValue("NiN", v, over, l);
}
/* sort(text, start, end): the counting sort, on a copy with the kind of the text or with four bytes */
static PyObject *sort(PyObject *self, PyObject *args)
{
    PyObject *s; Py_ssize_t a, b, room; int wide;
    if (!PyArg_ParseTuple(args, "Unnni", &s, &a, &b, &room, &wide)) return NULL;
    Py_ssize_t n = PyUnicode_GET_LENGTH(s);
    int kind = wide ? PyUnicode_4BYTE_KIND : PyUnicode_KIND(s);
    void *d = PyMem_Calloc(n + 1, 4); Py_UCS4 *buf = PyMem_Calloc(room + PAD, 4); soil(buf, 0, room); over = 0;
    for (Py_ssize_t i = 0; i < n; i++) PyUnicode_WRITE(kind, d, i, PyUnicode_READ_CHAR(s, i));
    canonical_ordering_sort_counting(kind, d, a, b, buf);
    look(buf, room);
    PyObject *l = PyList_New(0);
    for (Py_ssize_t i = 0; i < n; i++) PyList_Append(l, PyLong_FromUnsignedLong(PyUnicode_READ(kind, d, i)));
    (PyMem_Free)(d); (PyMem_Free)(buf); return Py_BuildValue("Ni", l, over);
}
static PyMethodDef shim_methods[] = {{"facts", facts, METH_O}, {"array", array, METH_O}, {"form", form, METH_VARARGS}, {"sort", sort, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_ucf_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_ucf_shim(void) { return PyModule_Create(&shim_def); }
