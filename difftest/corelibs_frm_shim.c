/* The C side of difftest/corelibs_frm.py: it puts a frame into the wanted state, calls a function of Objects/frameobject.c, reads the state, and makes the frame fit to be freed again. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "frameobject.h"
#include "internal/pycore_code.h"
#include "internal/pycore_frame.h"
#include "internal/pycore_genobject.h"
#include "internal/pycore_interpframe.h"
#include "internal/pycore_opcode_utils.h"
#include "opcode_ids.h"
#include <stddef.h>

static PyObject *nul;
static char *base;
#define A(i) PyTuple_GET_ITEM(args, i)
#define NEW(o) ((o) ? Py_NewRef((PyObject *)(o)) : Py_NewRef(nul))
#define NN(o) ((o) == nul ? NULL : (o))
#define INT(o) ((int)PyLong_AsLong(o))
#define F(o) ((PyFrameObject *)(o))
#define GEN(fr) ((PyGenObject *)((char *)(fr) - offsetof(PyGenObject, gi_iframe)))

/* the address in the program of the symbol whose value in its table is given: functions that are not exported */
static PyObject *setbase(PyObject *self, PyObject *o) { base = (char *)PyFrame_New - PyLong_AsSize_t(o); Py_RETURN_NONE; }

/* code: _co_firsttraceable, co_stacksize, co_framesize, the number of code units, whether the first one is COPY_FREE_VARS */
static PyObject *info(PyObject *self, PyObject *o)
{
    PyCodeObject *co = (PyCodeObject *)o;
    return Py_BuildValue("(iiini)", co->_co_firsttraceable, co->co_stacksize, co->co_framesize, Py_SIZE(co), _PyCode_CODE(co)->op.code == COPY_FREE_VARS);
}
static PyObject *kinds(PyObject *self, PyObject *args)
{
    Py_SETREF(((PyCodeObject *)A(0))->co_localspluskinds, PyBytes_FromStringAndSize(PyBytes_AS_STRING(A(1)), PyBytes_GET_SIZE(A(1))));
    Py_RETURN_NONE;
}
/* code, globals, locals or NULL */
static PyObject *newframe(PyObject *self, PyObject *args) { return (PyObject *)PyFrame_New(PyThreadState_Get(), (PyCodeObject *)A(0), A(1), NN(A(2))); }
/* _PyFrame_New_NoTrack(): the fields of the object, which afterwards may be freed */
static PyObject *notrack(PyObject *self, PyObject *o)
{
    PyFrameObject *f = _PyFrame_New_NoTrack((PyCodeObject *)o);
    f->f_frame = (_PyInterpreterFrame *)f->_f_frame_data;
    f->f_frame->owner = FRAME_OWNED_BY_THREAD;
    PyObject *r = Py_BuildValue("(OOiiiOOO)", f->f_back ? (PyObject *)f->f_back : nul, f->f_trace ? f->f_trace : nul, f->f_trace_lines, f->f_trace_opcodes, f->f_lineno, f->f_extra_locals ? f->f_extra_locals : nul, f->f_locals_cache ? f->f_locals_cache : nul, f->f_overwritten_fast_locals ? f->f_overwritten_fast_locals : nul);
    Py_DECREF(f);
    return r;
}
/* frame, owner, globals, builtins, locals, fast, sp or None, lasti, function or None or NULL (as it is), frame_obj, gi_frame_state */
static PyObject *inner(PyObject *self, PyObject *args)
{
    _PyInterpreterFrame *r = F(A(0))->f_frame;
    int n = _PyFrame_GetCode(r)->co_nlocalsplus;
    PyObject *keep = Py_BuildValue("(iNNnn)", r->owner, NEW(r->f_globals), NEW(r->f_builtins), (Py_ssize_t)(r->stackpointer - r->localsplus), (Py_ssize_t)(r->instr_ptr - _PyFrame_GetBytecode(r)));
    if (r->owner == FRAME_OWNED_BY_GENERATOR) GEN(r)->gi_frame_state = INT(A(10));
    r->owner = INT(A(1));
    r->f_globals = NN(A(2));
    r->f_builtins = NN(A(3));
    Py_XSETREF(r->f_locals, Py_XNewRef(NN(A(4))));
    for (int i = 0; i < n; i++) r->localsplus[i] = PyTuple_GET_ITEM(A(5), i) == nul ? PyStackRef_NULL : PyStackRef_FromPyObjectNew(PyTuple_GET_ITEM(A(5), i));
    r->stackpointer = A(6) == Py_None ? NULL : r->localsplus + INT(A(6));
    r->instr_ptr = _PyFrame_GetBytecode(r) + INT(A(7));
    if (A(8) != nul) { _PyStackRef old = r->f_funcobj; r->f_funcobj = PyStackRef_FromPyObjectNew(A(8)); PyStackRef_XCLOSE(old); }
    if (r->owner != FRAME_OWNED_BY_GENERATOR) r->frame_obj = F(Py_XNewRef(NN(A(9))));
    return keep;
}
/* frame, f_back, f_trace, f_trace_lines, f_trace_opcodes, f_lineno, f_extra_locals, f_locals_cache, f_overwritten_fast_locals */
static PyObject *outer(PyObject *self, PyObject *args)
{
    PyFrameObject *f = F(A(0));
    Py_XSETREF(f->f_back, F(Py_XNewRef(NN(A(1)))));
    Py_XSETREF(f->f_trace, Py_XNewRef(NN(A(2))));
    f->f_trace_lines = INT(A(3));
    f->f_trace_opcodes = INT(A(4));
    f->f_lineno = INT(A(5));
    Py_XSETREF(f->f_extra_locals, Py_XNewRef(NN(A(6))));
    Py_XSETREF(f->f_locals_cache, Py_XNewRef(NN(A(7))));
    Py_XSETREF(f->f_overwritten_fast_locals, Py_XNewRef(NN(A(8))));
    Py_RETURN_NONE;
}
static PyObject *previous(PyObject *self, PyObject *args) { F(A(0))->f_frame->previous = A(1) == nul ? NULL : F(A(1))->f_frame; Py_RETURN_NONE; }
static PyObject *same(PyObject *self, PyObject *args) { return PyBool_FromLong(F(A(0))->f_frame == F(A(1))->f_frame); }
static PyObject *frameof(PyObject *self, PyObject *o) { return Py_NewRef(((PyFrameLocalsProxyObject *)o)->frame); }
/* back, trace, lines, opcodes, lineno, extra, cache, saved, owner, code, globals, builtins, locals, fast, sp, lasti, frame_obj, whether the opcodes of the code are traced */
static PyObject *dump(PyObject *self, PyObject *o)
{
    PyFrameObject *f = F(o);
    _PyInterpreterFrame *r = f->f_frame;
    PyCodeObject *co = _PyFrame_GetCode(r);
    PyObject *l = PyList_New(co->co_nlocalsplus);
    for (int i = 0; i < co->co_nlocalsplus; i++) PyList_SET_ITEM(l, i, PyStackRef_IsNull(r->localsplus[i]) ? Py_NewRef(nul) : Py_NewRef(PyStackRef_AsPyObjectBorrow(r->localsplus[i])));
    int traced = co->_co_monitoring && co->_co_monitoring->local_monitors.tools[PY_MONITORING_EVENT_INSTRUCTION] & (1 << PY_MONITORING_SYS_TRACE_ID);
    return Py_BuildValue("(NNiiiNNNiONNNNNnNi)", NEW(f->f_back), NEW(f->f_trace), f->f_trace_lines, f->f_trace_opcodes, f->f_lineno, NEW(f->f_extra_locals), NEW(f->f_locals_cache), NEW(f->f_overwritten_fast_locals),
                         r->owner, co, NEW(r->f_globals), NEW(r->f_builtins), NEW(r->f_locals), l, r->stackpointer ? PyLong_FromSsize_t(r->stackpointer - r->localsplus) : Py_NewRef(nul), (Py_ssize_t)(r->instr_ptr - _PyFrame_GetBytecode(r)), NEW(r->frame_obj), traced != 0);
}
/* frame, what inner() gave: a frame object that a call has made leaves the frame, and the frame gets the fields back that its deallocation reads */
static PyObject *restore(PyObject *self, PyObject *args)
{
    PyFrameObject *f = F(A(0));
    _PyInterpreterFrame *r = f->f_frame;
    PyObject *keep = A(1);
    r->previous = NULL;
    if (r->owner != FRAME_OWNED_BY_GENERATOR || r->frame_obj != f) {
        PyFrameObject *n = r->frame_obj;
        r->frame_obj = NULL;
        if (n && n != f && n->f_frame == r) {
            n->f_frame = (_PyInterpreterFrame *)n->_f_frame_data;
            n->f_frame->owner = FRAME_OWNED_BY_THREAD;
        }
        Py_XDECREF(n);
    }
    r->f_globals = NN(PyTuple_GET_ITEM(keep, 1));
    r->f_builtins = NN(PyTuple_GET_ITEM(keep, 2));
    if (r == (_PyInterpreterFrame *)f->_f_frame_data) r->owner = FRAME_OWNED_BY_FRAME_OBJECT;
    else {
        GEN(r)->gi_frame_state = FRAME_CREATED;
        r->instr_ptr = _PyFrame_GetBytecode(r) + PyLong_AsLong(PyTuple_GET_ITEM(keep, 4));
    }
    r->stackpointer = r->localsplus + PyLong_AsLong(PyTuple_GET_ITEM(keep, 3));
    Py_RETURN_NONE;
}
/* name, frame, argument: a function of the C API or of the table of the type */
static PyObject *call(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    PyFrameObject *f = F(A(1));
    PyObject *r = NULL;
    if (!strcmp(op, "GetLocals")) return PyFrame_GetLocals(f);
    if (!strcmp(op, "GetLineNumber")) return PyLong_FromLong(PyFrame_GetLineNumber(f));
    if (!strcmp(op, "GetLasti")) return PyLong_FromLong(PyFrame_GetLasti(f));
    if (!strcmp(op, "GetGlobals")) return PyFrame_GetGlobals(f);
    if (!strcmp(op, "GetBuiltins")) return PyFrame_GetBuiltins(f);
    if (!strcmp(op, "GetCode")) return (PyObject *)PyFrame_GetCode(f);
    if (!strcmp(op, "GetGenerator")) return PyFrame_GetGenerator(f);
    if (!strcmp(op, "GetBack")) { r = (PyObject *)PyFrame_GetBack(f); return r || PyErr_Occurred() ? r : Py_NewRef(nul); }
    if (!strcmp(op, "IsEntry")) return PyLong_FromLong(_PyFrame_IsEntryFrame(f));
    if (!strcmp(op, "tp_clear")) return PyLong_FromLong(PyFrame_Type.tp_clear((PyObject *)f));
    if (!strcmp(op, "GetVar")) return PyFrame_GetVar(f, A(2));
    if (!strcmp(op, "GetVarString")) return PyFrame_GetVarString(f, PyBytes_AS_STRING(A(2)));
    if (!strcmp(op, "FastToLocalsWithError")) return PyLong_FromLong(PyFrame_FastToLocalsWithError(f));
    if (!strcmp(op, "FastToLocals")) { PyFrame_FastToLocals(f); return PyUnicode_FromString(""); }
    if (!strcmp(op, "LocalsToFast")) { PyFrame_LocalsToFast(f, 1); return PyUnicode_FromString(""); }
    if (!strcmp(op, "_GetLocals")) return ((PyObject *(*)(_PyInterpreterFrame *))(base + PyLong_AsSize_t(A(2))))(f->f_frame);
    if (!strcmp(op, "HasHidden")) return PyLong_FromLong(((bool (*)(_PyInterpreterFrame *))(base + PyLong_AsSize_t(A(2))))(f->f_frame));
    return PyErr_Format(PyExc_AssertionError, "op %s", op);
}
static PyMethodDef methods[] = {{"setbase", setbase, METH_O}, {"info", info, METH_O}, {"kinds", kinds, METH_VARARGS}, {"newframe", newframe, METH_VARARGS}, {"notrack", notrack, METH_O}, {"inner", inner, METH_VARARGS}, {"outer", outer, METH_VARARGS},
                                {"previous", previous, METH_VARARGS}, {"same", same, METH_VARARGS}, {"frameof", frameof, METH_O}, {"dump", dump, METH_O}, {"restore", restore, METH_VARARGS}, {"call", call, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_frm_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_frm_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    return m;
}
