/* The C side of difftest/corelibs_cwx.py: watchers of code objects that do what the test says, extra data, and an allocator that can refuse one realloc. */
#include <Python.h>
#define Py_BUILD_CORE
#include "internal/pycore_interp.h"
#include "internal/pycore_code.h"
static PyObject *log_, *acts;
static void say(PyObject *s) { PyList_Append(log_, s); Py_DECREF(s); }
static int told(int k, PyCodeEvent e, PyCodeObject *co);
#define CB(k) static int cb##k(PyCodeEvent e, PyCodeObject *co) { return told(k, e, co); }
CB(0) CB(1) CB(2) CB(3) CB(4) CB(5)
static PyCode_WatchCallback cbs[] = {cb0, cb1, cb2, cb3, cb4, cb5};
static int told(int k, PyCodeEvent e, PyCodeObject *co)
{
    if (!acts) return 0;
    say(PyUnicode_FromFormat("call %d", k));
    const char *what; int a, b, fails;
    if (!PyArg_ParseTuple(PyList_GET_ITEM(acts, k), "siii", &what, &a, &b, &fails)) Py_FatalError("acts");
    if (!strcmp(what, "clear")) { if (PyCode_ClearWatcher(a) < 0) PyErr_Clear(); }
    if (!strcmp(what, "swap")) {
        if (PyCode_ClearWatcher(a) < 0) PyErr_Clear();
        for (int i = 0; i < 8; i++) { int r = PyCode_AddWatcher(cbs[b]); if (r < 0) PyErr_Clear(); if (r == a) break; }
    }
    if (fails) { PyErr_SetString(PyExc_KeyError, "boom"); return -1; }
    return 0;
}
static PyObject *table(PyObject *self, PyObject *o)
{
    PyInterpreterState *interp = PyInterpreterState_Get();
    PyObject *l = PyList_New(0);
    for (int i = 0; i < 8; i++) {
        int k = -1;
        for (int j = 0; j < 6; j++) if (interp->code_watchers[i] == cbs[j]) k = j;
        PyObject *s = interp->code_watchers[i] ? PyUnicode_FromFormat("%d", k) : PyUnicode_FromString("-");
        PyList_Append(l, s); Py_DECREF(s);
    }
    return Py_BuildValue("Ni", l, (int)interp->active_code_watchers);
}
static PyObject *add(PyObject *self, PyObject *o) { int r = PyCode_AddWatcher(cbs[PyLong_AsLong(o)]); return r < 0 ? NULL : PyLong_FromLong(r); }
static PyObject *clear(PyObject *self, PyObject *o) { int r = PyCode_ClearWatcher((int)PyLong_AsLong(o)); return r < 0 ? NULL : PyLong_FromLong(r); }
static PyObject *event(PyObject *self, PyObject *args)
{
    PyObject *co, *a, *replace;
    if (!PyArg_ParseTuple(args, "OOO", &replace, &a, &log_)) return NULL;
    acts = a;
    co = PyObject_CallNoArgs(replace);
    say(PyUnicode_FromString("."));
    Py_XDECREF(co);
    say(PyUnicode_FromString("."));
    acts = NULL;
    Py_RETURN_NONE;
}
static PyMemAllocatorEx old; static int watch, refuse; static Py_ssize_t asked;
static PyObject *target; static Py_ssize_t index_; static int again = 99, quiet = 1;
static void freed(int f, void *v)
{
    watch = 0;
    if (quiet) return;
    say(PyUnicode_FromFormat("free %d %zd", f, (Py_ssize_t)v));
    if (again != 99) { int w = again; again = 99; if (PyUnstable_Code_SetExtra(target, index_, (void *)(Py_ssize_t)w) < 0) Py_FatalError("again"); }
}
static void f1(void *v) { freed(1, v); }
static void f2(void *v) { freed(2, v); }
static PyObject *request(PyObject *self, PyObject *o) { long k = PyLong_AsLong(o); return PyLong_FromSsize_t(PyUnstable_Eval_RequestCodeExtraIndex(k == 1 ? f1 : k == 2 ? f2 : NULL)); }
static PyObject *users(PyObject *self, PyObject *o) { PyInterpreterState_Get()->co_extra_user_count = PyLong_AsSsize_t(o); Py_RETURN_NONE; }
static PyObject *get(PyObject *self, PyObject *args)
{
    PyObject *co; Py_ssize_t i; void *p = (void *)77;
    if (!PyArg_ParseTuple(args, "On", &co, &i)) return NULL;
    int r = PyUnstable_Code_GetExtra(co, i, &p);
    PyObject *e = r < 0 ? PyErr_GetRaisedException() : PyLong_FromLong(r);
    return Py_BuildValue("Nn", e, (Py_ssize_t)p);
}
static void *my_realloc(void *ctx, void *p, size_t n) { if (watch) { asked = n; watch = 0; if (refuse) return NULL; } return old.realloc(old.ctx, p, n); }
static void *my_malloc(void *ctx, size_t n) { return old.malloc(old.ctx, n); }
static void *my_calloc(void *ctx, size_t a, size_t b) { return old.calloc(old.ctx, a, b); }
static void my_free(void *ctx, void *p) { old.free(old.ctx, p); }
static PyObject *set(PyObject *self, PyObject *args)
{
    PyObject *co; Py_ssize_t i, v; int ag, no;
    if (!PyArg_ParseTuple(args, "OnniiO", &co, &i, &v, &ag, &no, &log_)) return NULL;
    PyMemAllocatorEx mine = {NULL, my_malloc, my_calloc, my_realloc, my_free};
    PyMem_GetAllocator(PYMEM_DOMAIN_MEM, &old);
    target = co; index_ = i; again = ag; quiet = 0; watch = 1; refuse = no; asked = -1;
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &mine);
    int r = PyUnstable_Code_SetExtra(co, i, (void *)v);
    PyMem_SetAllocator(PYMEM_DOMAIN_MEM, &old);
    quiet = 1; watch = 0;
    PyObject *e = r < 0 ? PyErr_GetRaisedException() : PyLong_FromLong(r);
    return Py_BuildValue("Nn", e, asked);
}
static PyMethodDef methods[] = {{"table", table, METH_NOARGS}, {"add", add, METH_O}, {"clear", clear, METH_O}, {"event", event, METH_VARARGS}, {"request", request, METH_O}, {"users", users, METH_O}, {"get", get, METH_VARARGS}, {"set", set, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_cwx_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_cwx_shim(void) { return PyModule_Create(&def); }
