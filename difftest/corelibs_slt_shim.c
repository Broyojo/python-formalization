/* The C side of difftest/corelibs_slt.py: it lays arrays of slots in memory, calls the functions of Python/slots.c, and reads the iterator. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "pycore_slots.h"

#define MAXA 16
#define A(i) PyTuple_GET_ITEM(args, i)
#define INT(o) ((int)PyLong_AsLong(o))
_Static_assert(sizeof(PySlot) == 16 && sizeof(PyType_Slot) == 16 && sizeof(PyModuleDef_Slot) == 16, "16 bytes");
static char *arr[MAXA];
static Py_ssize_t len[MAXA], narr;
static _PySlotIterator it;
static char namebuf[200];

static uint64_t value(PyObject *v) { return PyTuple_Check(v) ? (uint64_t)(uintptr_t)arr[INT(PyTuple_GET_ITEM(v, 0))] : PyLong_AsUnsignedLongLong(v); }
/* tuples (kind, ((id, flags, reserved, value), ...)); a value (k,) is the address of the array k */
static PyObject *setup(PyObject *self, PyObject *args)
{
    for (Py_ssize_t i = 0; i < narr; i++) free(arr[i]);
    narr = PyTuple_GET_SIZE(args);
    for (Py_ssize_t i = 0; i < narr; i++) { len[i] = PyTuple_GET_SIZE(PyTuple_GET_ITEM(A(i), 1)); arr[i] = calloc(len[i] + 1, 16); }
    for (Py_ssize_t i = 0; i < narr; i++) {
        int kind = INT(PyTuple_GET_ITEM(A(i), 0));
        for (Py_ssize_t j = 0; j < len[i]; j++) {
            PyObject *s = PyTuple_GET_ITEM(PyTuple_GET_ITEM(A(i), 1), j);
            long id = PyLong_AsLong(PyTuple_GET_ITEM(s, 0));
            uint64_t v = value(PyTuple_GET_ITEM(s, 3));
            if (kind == 0) { PySlot *p = (PySlot *)arr[i] + j; p->sl_id = (uint16_t)id; p->sl_flags = (uint16_t)INT(PyTuple_GET_ITEM(s, 1)); p->sl_reserved = (uint32_t)PyLong_AsUnsignedLong(PyTuple_GET_ITEM(s, 2)); p->sl_uint64 = v; }
            else if (kind == 1) { PyType_Slot *p = (PyType_Slot *)arr[i] + j; p->slot = (int)id; p->pfunc = (void *)(uintptr_t)v; }
            else { PyModuleDef_Slot *p = (PyModuleDef_Slot *)arr[i] + j; p->slot = (int)id; p->value = (void *)(uintptr_t)v; }
        }
    }
    memset(&it, 0, sizeof(it));
    if (PyErr_Occurred()) return NULL;
    Py_RETURN_NONE;
}
static PyObject *place(uint64_t v)
{
    for (Py_ssize_t i = 0; i < narr; i++) if (v >= (uint64_t)(uintptr_t)arr[i] && v <= (uint64_t)(uintptr_t)arr[i] + 16 * len[i]) return PyUnicode_FromFormat("A%zd+%d", i, (int)(v - (uint64_t)(uintptr_t)arr[i]));
    return PyUnicode_FromFormat("%llu", (unsigned long long)v);
}
static const void *at(PyObject *o) { return o == Py_None ? NULL : arr[INT(o)]; }
/* array or None, for a module, of an old structure, name or None */
static PyObject *init(PyObject *self, PyObject *args)
{
    _PySlot_KIND k = A(1) == Py_True ? _PySlot_KIND_MOD : _PySlot_KIND_TYPE;
    if (A(2) == Py_True) _PySlotIterator_InitLegacy(&it, at(A(0)), k); else _PySlotIterator_Init(&it, at(A(0)), k);
    PyObject *before = PyBool_FromLong(it.name == NULL);
    if (A(3) != Py_None) { strcpy(namebuf, PyUnicode_AsUTF8(A(3))); it.name = namebuf; }
    return before;
}
static PyObject *rewind_(PyObject *self, PyObject *o) { _PySlotIterator_Rewind(&it, at(o)); Py_RETURN_NONE; }
static PyObject *next(PyObject *self, PyObject *no)
{
    bool r = _PySlotIterator_Next(&it);
    PyObject *e = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", PyBool_FromLong(r), e ? e : Py_NewRef(Py_None));
}
static PyObject *saw(PyObject *self, PyObject *o) { return PyBool_FromLong(_PySlotIterator_SawSlot(&it, INT(o))); }
static PyObject *dump(PyObject *self, PyObject *no)
{
    PyObject *l = PyList_New(0);
    for (int i = 0; i < _PySlot_MAX_NESTING; i++) { PyObject *t = Py_BuildValue("(iN)", (int)it.states[i].slot_struct_kind, place((uint64_t)(uintptr_t)it.states[i].any_slot)); PyList_Append(l, t); Py_DECREF(t); }
    PyObject *s = PyList_New(0);
    for (size_t i = 0; i < Py_ARRAY_LENGTH(it.seen); i++) { PyObject *t = PyLong_FromUnsignedLong(it.seen[i]); PyList_Append(s, t); Py_DECREF(t); }
    return Py_BuildValue("(NniNiiizNIIIN)", l, (Py_ssize_t)(it.state ? it.state - it.states : 0), (int)it.recursion_level, s, (int)it.kind, (int)it.is_at_end, (int)it.is_first_run, it.name, Py_NewRef(Py_None),
                         (unsigned)it.current.sl_id, (unsigned)it.current.sl_flags, (unsigned)it.current.sl_reserved, place(it.current.sl_uint64));
}
static PyMethodDef methods[] = {{"setup", setup, METH_VARARGS}, {"init", init, METH_VARARGS}, {"rewind", rewind_, METH_O}, {"next", next, METH_NOARGS}, {"saw", saw, METH_O}, {"dump", dump, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_slt_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_slt_shim(void) { return PyModule_Create(&def); }
