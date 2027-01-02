/* The C side of difftest/corelibs_ucg.py: Modules/unicodedata.c of CPython 3.15.2, compiled as a whole with its tables. PyObject_GC_New() fails when the test says so. */
#ifndef Py_BUILD_CORE_BUILTIN
#  define Py_BUILD_CORE_MODULE 1
#endif
#include "Python.h"
#include "pycore_object.h"
static int no_memory;
#undef PyObject_GC_New
#define PyObject_GC_New(type, t) ((type *)(no_memory ? PyErr_NoMemory() : (PyObject *)_PyObject_GC_New(t)))
#define PyInit_unicodedata my_init_unicodedata
#include "Modules/unicodedata.c"

static PyObject *set_no_memory(PyObject *self, PyObject *a) { no_memory = PyObject_IsTrue(a); Py_RETURN_NONE; }
static PyObject *record(PyObject *self, PyObject *a) { const _PyUnicode_DatabaseRecord *r = _getrecord_ex(PyLong_AsUnsignedLong(a)); return Py_BuildValue("iii", r->grapheme_cluster_break, r->incb, r->ext_pict); }
/* the module that is compiled here, with its types; its exec function makes the capsule too, in this module only */
static PyObject *module(PyObject *self, PyObject *spec)
{
    PyModuleDef *def = (PyModuleDef *)my_init_unicodedata();
    PyObject *m = PyModule_FromDefAndSpec(def, spec);
    if (m && PyModule_ExecDef(m, def) < 0) return NULL;
    return m;
}
static PyObject *rule(PyObject *self, PyObject *args)
{
    const char *f; int a, b, c, d, e;
    if (!PyArg_ParseTuple(args, "siiiii", &f, &a, &b, &c, &d, &e)) return NULL;
    if (!strcmp(f, "pict")) return PyLong_FromLong(update_ext_pict_state(a, b, c));
    if (!strcmp(f, "incb")) return PyLong_FromLong(update_incb_state(a, b));
    if (!strcmp(f, "ri")) return PyLong_FromLong(update_ri_flag(a, b));
    return PyLong_FromLong(grapheme_break(a, b, c, d, e));
}
/* _Py_NextGraphemeBreak() from any state */
static PyObject *next_break(PyObject *self, PyObject *args)
{
    PyObject *s; Py_ssize_t start, pos, end; int gcb, ep, incb, ri;
    if (!PyArg_ParseTuple(args, "Unnniiii", &s, &start, &pos, &end, &gcb, &ep, &incb, &ri)) return NULL;
    _PyGraphemeBreak it; memset(&it, 0x55, sizeof it);
    _Py_InitGraphemeBreak(&it, s, start, end);
    if (pos >= 0) { it.pos = pos; it.gcb = gcb; it.ep_state = ep; it.incb_state = incb; it.ri_flag = ri; }
    Py_ssize_t r = _Py_NextGraphemeBreak(&it);
    return Py_BuildValue("nOnnniiii", r, it.str == s ? Py_True : Py_False, it.start, it.pos, it.end, it.gcb, (int)it.ep_state, (int)it.incb_state, (int)it.ri_flag);
}
static PyMethodDef shim_methods[] = {{"set_no_memory", set_no_memory, METH_O}, {"record", record, METH_O}, {"module", module, METH_O}, {"rule", rule, METH_VARARGS}, {"next_break", next_break, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_ucg_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_ucg_shim(void) { return PyModule_Create(&shim_def); }
