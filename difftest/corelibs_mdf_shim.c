/* The C side of difftest/corelibs_mdf.py: it sets the fields of a module, calls the functions of Objects/moduleobject.c, and has the C functions that a definition names. */
#define Py_BUILD_CORE 1
#include <Python.h>
#include "internal/pycore_interp.h"
#include "internal/pycore_initconfig.h"
#include "internal/pycore_moduleobject.h"
#include "internal/pycore_pylifecycle.h"

static PyObject *nul, *behave, *events;
static char *base;
#define A(i) PyTuple_GET_ITEM(args, i)
#define NN(o) ((o) == nul ? NULL : (o))
#define INT(o) ((int)PyLong_AsLong(o))
#define NDEF 3

static PyObject *setup(PyObject *self, PyObject *args) { base = (char *)PyModule_New - PyLong_AsSize_t(A(0)); behave = Py_NewRef(A(1)); events = Py_NewRef(A(2)); Py_RETURN_NONE; }
/* The Python function behave(k, module) says what the C function k returns and which exception it leaves. */
static int run(int k, PyObject *m)
{
    PyObject *r = PyObject_CallFunction(behave, "iO", k, m);
    int ret = INT(PyTuple_GET_ITEM(r, 0));
    if (PyTuple_GET_ITEM(r, 1) != Py_None) PyErr_SetRaisedException(Py_NewRef(PyTuple_GET_ITEM(r, 1)));
    Py_DECREF(r);
    return ret;
}
static int f0(PyObject *m) { return run(0, m); }
static int f1(PyObject *m) { return run(1, m); }
static int f2(PyObject *m) { return run(2, m); }
static int f3(PyObject *m) { return run(3, m); }
static int (*const pool[])(PyObject *) = {f0, f1, f2, f3};
#define FN(o) ((o) == nul ? NULL : pool[INT(o)])

static PyMethodDef none_[] = {{NULL}};
static PyModuleDef defs[NDEF], bare = {PyModuleDef_HEAD_INIT, "bare", NULL, 0};
static PyModuleDef_Slot slots[NDEF][12];
/* number, whether there are methods, the slots as pairs (id, function or number), or NULL: the address of the definition */
static PyObject *define(PyObject *self, PyObject *args)
{
    int k = INT(A(0));
    PyModuleDef d = {PyModuleDef_HEAD_INIT, "d", NULL, 0};
    d.m_methods = A(1) == Py_True ? none_ : NULL;
    if (A(2) != nul) {
        Py_ssize_t n = PyTuple_GET_SIZE(A(2));
        memset(slots[k], 0, sizeof(slots[k]));
        for (Py_ssize_t i = 0; i < n; i++) {
            PyObject *p = PyTuple_GET_ITEM(A(2), i);
            int id = INT(PyTuple_GET_ITEM(p, 0)), v = INT(PyTuple_GET_ITEM(p, 1));
            slots[k][i].slot = id;
            slots[k][i].value = id == Py_mod_exec ? (void *)pool[v] : (void *)(intptr_t)v;
        }
        d.m_slots = slots[k];
    }
    defs[k] = d;
    return PyLong_FromVoidPtr(&defs[k]);
}
/* module, dict, state (bytes) or NULL, size, clear, exec, whether the token is a definition, its number or an object or NULL, name */
static PyObject *fill(PyObject *self, PyObject *args)
{
    PyModuleObject *m = (PyModuleObject *)A(0);
    Py_XSETREF(m->md_dict, Py_NewRef(A(1)));
    PyMem_Free(m->md_state);
    m->md_state = NULL;
    if (A(2) != nul) {
        m->md_state = PyMem_Malloc(PyBytes_GET_SIZE(A(2)));
        memcpy(m->md_state, PyBytes_AS_STRING(A(2)), PyBytes_GET_SIZE(A(2)));
    }
    m->md_state_size = PyLong_AsSsize_t(A(3));
    m->md_state_clear = FN(A(4));
    m->md_exec = FN(A(5));
    m->md_token_is_def = A(6) == Py_True;
    m->md_token = A(7) == nul ? NULL : A(6) == Py_True ? (void *)&defs[INT(A(7))] : (void *)A(7);
    Py_XSETREF(m->md_name, Py_XNewRef(NN(A(8))));
    Py_RETURN_NONE;
}
static PyObject *state(PyModuleObject *m, void *p) { return p ? PyBytes_FromStringAndSize(p, m->md_state_size > 0 ? m->md_state_size : 0) : Py_NewRef(nul); }
static PyObject *dump(PyObject *self, PyObject *o)
{
    PyModuleObject *m = (PyModuleObject *)o;
    return Py_BuildValue("(ON)", m->md_dict ? m->md_dict : nul, state(m, m->md_state));
}
/* An answer and the exception that is set with it */
static PyObject *both(PyObject *r)
{
    PyObject *e = PyErr_GetRaisedException();
    return Py_BuildValue("(NN)", r, e ? e : Py_NewRef(Py_None));
}
static int watcher(PyDict_WatchEvent event, PyObject *dict, PyObject *key, PyObject *value) { return PyList_Append(events, event == PyDict_EVENT_MODIFIED && value == Py_None ? key : nul); }
#define PyInterpreterState_GetConfig_() (&PyInterpreterState_Get()->config)
static int id = -1;
/* name, object, number, address of a function that is not exported */
static PyObject *call(PyObject *self, PyObject *args)
{
    const char *op = PyUnicode_AsUTF8(A(0));
    PyObject *m = A(1);
    char *at = base + PyLong_AsSize_t(A(3));
    void *p;
    if (!strcmp(op, "extension")) return both(PyLong_FromLong(((int (*)(PyObject *))at)(m)));
    if (!strcmp(op, "size")) { Py_ssize_t n = 77; int r = PyModule_GetStateSize(m, &n); return r == (n == -1 && PyErr_Occurred() ? -1 : 0) ? both(PyLong_FromSsize_t(n)) : NULL; }
    if (!strcmp(op, "tokengc")) { p = &op; int r = PyModule_GetToken_DuringGC(m, &p); return both(Py_BuildValue("(Ni)", PyLong_FromVoidPtr(p), r)); }
    if (!strcmp(op, "token")) { p = &op; int r = PyModule_GetToken(m, &p); return both(Py_BuildValue("(Ni)", PyLong_FromVoidPtr(p), r)); }
    if (!strcmp(op, "def")) { p = PyModule_GetDef(m); return both(PyLong_FromVoidPtr(p)); }
    if (!strcmp(op, "stategc")) { p = PyModule_GetState_DuringGC(m); return both(state((PyModuleObject *)m, p)); }
    if (!strcmp(op, "state")) { p = PyModule_GetState(m); PyObject *e = PyErr_GetRaisedException(), *r = state((PyModuleObject *)m, p); return Py_BuildValue("(NN)", r, e ? e : Py_NewRef(Py_None)); }
    if (!strcmp(op, "exec")) return both(PyLong_FromLong(PyModule_Exec(m)));
    if (!strcmp(op, "execdef")) return both(PyLong_FromLong(PyModule_ExecDef(m, &defs[INT(A(2))])));
    if (!strcmp(op, "tpclear")) return both(PyLong_FromLong(PyModule_Type.tp_clear(m)));
    if (!strcmp(op, "api")) { PyObject *r = PyModule_FromDefAndSpec2(&bare, m, INT(A(2))); Py_XDECREF(r); return both(PyLong_FromLong(r ? 0 : -1)); }
    if (!strcmp(op, "filename")) {
        char b[80];
        memset(b, 'x', sizeof(b));
        Py_ssize_t n = ((Py_ssize_t (*)(PyObject *, char *, Py_ssize_t))at)(m, b, INT(A(2)));
        PyObject *e = PyErr_GetRaisedException();
        return Py_BuildValue("((nN)N)", n, n < 0 ? Py_NewRef(Py_None) : PyBytes_FromStringAndSize(b, strlen(b) + 1), e ? e : Py_NewRef(Py_None));
    }
    if (!strcmp(op, "clear")) {
        PyObject *d = ((PyModuleObject *)m)->md_dict;
        PyConfig *c = (PyConfig *)PyInterpreterState_GetConfig_();
        if (id < 0) id = PyDict_AddWatcher(watcher);
        if (d) PyDict_Watch(id, d);
        c->verbose = INT(A(2));
        ((void (*)(PyObject *))at)(m);
        c->verbose = 0;
        if (d) PyDict_Unwatch(id, d);
        return both(Py_NewRef(Py_None));
    }
    return PyErr_Format(PyExc_AssertionError, "op %s", op);
}
static PyObject *nothing(PyObject *self, PyObject *args) { Py_RETURN_NONE; }
/* module, names (bytes), flags: PyModule_AddFunctions() with a table that stays */
static PyObject *functions(PyObject *self, PyObject *args)
{
    Py_ssize_t n = PyTuple_GET_SIZE(A(1));
    PyMethodDef *t = calloc(n + 1, sizeof(PyMethodDef));
    for (Py_ssize_t i = 0; i < n; i++) {
        t[i].ml_name = PyBytes_AS_STRING(PyTuple_GET_ITEM(A(1), i));
        t[i].ml_meth = nothing;
        t[i].ml_flags = INT(PyTuple_GET_ITEM(A(2), i));
    }
    return both(PyLong_FromLong(PyModule_AddFunctions(A(0), t)));
}
static PyMethodDef methods[] = {{"setup", setup, METH_VARARGS}, {"define", define, METH_VARARGS}, {"fill", fill, METH_VARARGS}, {"dump", dump, METH_O}, {"call", call, METH_VARARGS}, {"functions", functions, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_mdf_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_mdf_shim(void)
{
    PyObject *m = PyModule_Create(&def);
    nul = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    PyModule_AddObjectRef(m, "NULL", nul);
    PyModule_AddIntConstant(m, "EXEC", Py_mod_exec);
    PyModule_AddIntConstant(m, "OTHER", Py_mod_multiple_interpreters);
    return m;
}
