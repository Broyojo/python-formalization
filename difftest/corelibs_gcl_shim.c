/* The C side of difftest/corelibs_gcl.py: it reads the frame of a generator or of a frame object, and calls gen_close() of any generator. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "frameobject.h"
#include "internal/pycore_code.h"
#include "internal/pycore_frame.h"
#include "internal/pycore_genobject.h"
#include "internal/pycore_interpframe.h"
#include "internal/pycore_opcode_utils.h"
#include "opcode_ids.h"

static PyObject *nul;
#define NEW(o) ((o) ? Py_NewRef((PyObject *)(o)) : Py_NewRef(nul))
#define F(o) ((PyFrameObject *)(o))
#define G(o) ((PyGenObject *)(o))

/* owner, code, function, globals, locals, the places below stackpointer, lasti, whether it has a frame object, whether something stands before it */
static PyObject *frame(_PyInterpreterFrame *r)
{
    int n = (int)(r->stackpointer - r->localsplus);
    PyObject *l = PyList_New(n);
    for (int i = 0; i < n; i++) PyList_SET_ITEM(l, i, PyStackRef_IsNull(r->localsplus[i]) ? Py_NewRef(nul) : PyStackRef_AsPyObjectNew(r->localsplus[i]));
    return Py_BuildValue("(iONNNNnii)", r->owner, _PyFrame_GetCode(r), PyStackRef_IsNull(r->f_funcobj) ? Py_NewRef(nul) : PyStackRef_AsPyObjectNew(r->f_funcobj), NEW(r->f_globals), NEW(r->f_locals), l, (Py_ssize_t)(r->instr_ptr - _PyFrame_GetBytecode(r)), r->frame_obj != NULL, r->previous != NULL);
}
static PyObject *genframe(PyObject *self, PyObject *o) { return frame(&G(o)->gi_iframe); }
static PyObject *objframe(PyObject *self, PyObject *o) { return frame(F(o)->f_frame); }
/* whether the frame of a frame object stands in its own memory */
static PyObject *own(PyObject *self, PyObject *o) { return PyBool_FromLong(F(o)->f_frame == (_PyInterpreterFrame *)F(o)->_f_frame_data); }
static PyObject *back(PyObject *self, PyObject *o) { return NEW(F(o)->f_back); }
static PyObject *genstate(PyObject *self, PyObject *o) { return PyLong_FromLong(G(o)->gi_frame_state); }
static PyObject *genexc(PyObject *self, PyObject *o) { return PyBool_FromLong(G(o)->gi_exc_state.exc_value != NULL); }
/* the opcode and oparg at the instruction, _co_firsttraceable */
static PyObject *unit(PyObject *self, PyObject *o)
{
    _PyInterpreterFrame *r = &G(o)->gi_iframe;
    return Py_BuildValue("(iii)", r->instr_ptr->op.code, r->instr_ptr->op.arg, _PyFrame_GetCode(r)->_co_firsttraceable);
}
/* what may be read of the frame of a generator that is cleared: stackpointer, whether there are a function, f_locals, a frame object and a frame before it */
static PyObject *bare(PyObject *self, PyObject *o)
{
    _PyInterpreterFrame *r = &G(o)->gi_iframe;
    return Py_BuildValue("(niiii)", (Py_ssize_t)(r->stackpointer - r->localsplus), !PyStackRef_IsNull(r->f_funcobj), r->f_locals != NULL, r->frame_obj != NULL, r->previous != NULL);
}
/* the first n places of the memory of a generator's frame as they are, as addresses that are only compared */
static PyObject *raw(PyObject *self, PyObject *a)
{
    PyObject *o;
    int n;
    if (!PyArg_ParseTuple(a, "Oi", &o, &n)) return NULL;
    PyObject *l = PyList_New(n);
    for (int i = 0; i < n; i++) PyList_SET_ITEM(l, i, PyLong_FromUnsignedLongLong(G(o)->gi_iframe.localsplus[i].bits));
    return l;
}
static PyObject *close_(PyObject *self, PyObject *o)
{
    /* An exception that is set beside an answer comes back in a tuple with it. */
    for (PyMethodDef *m = PyGen_Type.tp_methods; m->ml_name; m++) if (!strcmp(m->ml_name, "close")) {
        PyObject *r = m->ml_meth(o, NULL);
        return r && PyErr_Occurred() ? Py_BuildValue("(NN)", r, PyErr_GetRaisedException()) : r;
    }
    return PyErr_Format(PyExc_AssertionError, "no close");
}
/* last_profiled_frame: set to the frame of a generator or to NULL; whether it is that of a generator, or NULL, and the counter */
static PyObject *setprof(PyObject *self, PyObject *o) { PyThreadState_Get()->last_profiled_frame = o == Py_None ? NULL : &G(o)->gi_iframe; Py_RETURN_NONE; }
static PyObject *getprof(PyObject *self, PyObject *o)
{
    PyThreadState *t = PyThreadState_Get();
    return Py_BuildValue("(iK)", t->last_profiled_frame == NULL ? 0 : t->last_profiled_frame == &G(o)->gi_iframe ? 1 : 2, (unsigned long long)t->last_profiled_frame_seq);
}
static PyMethodDef methods[] = {{"genframe", genframe, METH_O}, {"objframe", objframe, METH_O}, {"own", own, METH_O}, {"back", back, METH_O}, {"genstate", genstate, METH_O}, {"genexc", genexc, METH_O}, {"unit", unit, METH_O}, {"bare", bare, METH_O}, {"raw", raw, METH_VARARGS}, {"close", close_, METH_O}, {"setprof", setprof, METH_O}, {"getprof", getprof, METH_O}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_gcl_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_gcl_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
