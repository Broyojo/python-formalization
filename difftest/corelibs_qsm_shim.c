/* The C side of difftest/corelibs_qsm.py: Modules/_queuemodule.c of CPython 3.15.2 as a whole, as it is, on one queue that is a static struct. What the file calls is a stand-in that tells the call to the test, which says what it answers and can call the functions here again before it does. PyErr_NoMemory(), PyErr_SetString(), PyErr_SetNone() and _PyTime_FromSecondsObject() are the real ones, the last one on real objects. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_moduleobject.h"
#include "pycore_parking_lot.h"
#include "pycore_time.h"
#include "pycore_weakref.h"
#include <stdbool.h>
#include <stddef.h>

static PyObject *told, *nul, *mods[2], *classes[2];
static long long number;
/* tell a call: the answer is (object, number, exception or None to keep it) */
static PyObject *ask(const char *name, PyObject *args)
{
    PyObject *old = PyErr_GetRaisedException(), *o, *e;
    PyObject *t = args ? PyObject_CallFunction(told, "sNO", name, args, old ? old : nul) : NULL;
    if (!t || !PyArg_ParseTuple(t, "OLO", &o, &number, &e)) { PyErr_Print(); Py_FatalError("told"); }
    if (e != Py_None) { Py_XDECREF(old); old = Py_NewRef(e); }
    PyErr_SetRaisedException(old);
    o = o == nul ? NULL : Py_NewRef(o);
    Py_DECREF(t);
    return o;
}
static long long num(PyObject *o) { Py_XDECREF(o); return number; }
#define ASK(name, ...) ask(name, Py_BuildValue(__VA_ARGS__))
#define NUM(...) num(ASK(__VA_ARGS__))
#define OBJ(o) ((PyObject *)(o) ? (PyObject *)(o) : nul)

static void *here_self(void);
static PyTypeObject a_type;
static PyObject *name_of(void *o) { return o == here_self() ? PyUnicode_FromString("self") : o == &a_type ? PyUnicode_FromString("T") : Py_NewRef(OBJ(o)); }
static void *here_calloc(size_t n, size_t k)
{
    if (!NUM("calloc", "(nn)", (Py_ssize_t)n, (Py_ssize_t)k)) return NULL;
    void *p = PyMem_Calloc(n, k);
    num(ASK("address", "(n)", (Py_ssize_t)p));
    return p;
}
static void here_free(void *p) { NUM("free", "(n)", (Py_ssize_t)p); PyMem_Free(p); }
static void here_eff(const char *what, void *o) { NUM(what, "(N)", name_of(o)); }
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n);
static void here_tpfree(void *o);
static void *here_state(PyObject *m);
static PyObject *here_getmodule(PyTypeObject *c) { for (int i = 0; i < 2; i++) if ((PyObject *)c == classes[i]) return mods[i]; abort(); }
static int here_seconds(PyTime_t *t, PyObject *o, _PyTime_round_t r) { NUM("fromseconds", "(Oi)", o, (int)r); return _PyTime_FromSecondsObject(t, o, r); }
static PyTime_t here_dinit(PyTime_t t) { return NUM("deadlineinit", "(L)", (long long)t); }
static PyTime_t here_dget(PyTime_t t) { return NUM("deadlineget", "(L)", (long long)t); }
static bool *here_flag(void);
static int here_park(const void *a, const void *e, size_t size, PyTime_t ns, void *arg, int detach)
{
    if (a != here_flag() || size != sizeof(bool) || *(PyObject **)arg) abort();
    PyObject *o = ASK("park", "(iLi)", (int)*(const bool *)e, (long long)ns, detach);
    *(PyObject **)arg = o;
    return (int)number;
}
static void here_unpark(const void *a, _Py_unpark_fn_t *fn, void *arg)
{
    if (a != here_flag()) abort();
    PyObject *cell = NULL, *p = ASK("unpark", "()");
    fn(arg, p ? &cell : NULL, (int)number);
    if (p) { NUM("store", "(NO)", p, OBJ(cell)); Py_XDECREF(cell); }
    else if (cell) abort();
}
static int here_pending(void) { return (int)NUM("pending", "()"); }
static PyObject *here_newexc(const char *n, const char *d, PyObject *b, PyObject *k) { return ASK("newexc", "(ssOO)", n, d, OBJ(b), OBJ(k)); }
static int here_addobject(PyObject *m, const char *n, PyObject *o) { return (int)NUM("addobject", "(OsO)", m, n, o); }
static PyObject *here_fromspec(PyObject *m, PyType_Spec *s, PyObject *b);
static int here_addtype(PyObject *m, PyTypeObject *t) { return (int)NUM("addtype", "(OO)", m, (PyObject *)t); }
static PyObject *here_definit(PyModuleDef *d);

#define PyMem_Calloc(n, k) here_calloc(n, k)
#define PyMem_Free(p) here_free(p)
#undef Py_DECREF
#define Py_DECREF(o) here_eff("decref", (void *)(o))
#undef Py_TYPE
#define Py_TYPE(o) (&a_type)
#define PyObject_GC_UnTrack(o) here_eff("untrack", (void *)(o))
#define PyObject_ClearWeakRefs(o) here_eff("clearweak", (void *)(o))
#define _PyModule_GetState here_state
#define PyType_GetModule here_getmodule
#define _PyTime_FromSecondsObject here_seconds
#define _PyDeadline_Init here_dinit
#define _PyDeadline_Get here_dget
#define _PyParkingLot_Park here_park
#define _PyParkingLot_Unpark here_unpark
#define Py_MakePendingCalls here_pending
#define PyErr_NewExceptionWithDoc here_newexc
#define PyModule_AddObjectRef here_addobject
#define PyType_FromModuleAndSpec here_fromspec
#define PyModule_AddType here_addtype
#define PyModuleDef_Init here_definit
#define PyInit__queue here_pyinit
#include "Modules/_queuemodule.c"
#undef PyMem_Calloc
#undef PyMem_Free
#undef Py_TYPE
#undef PyModuleDef_Init
#undef PyModule_AddObjectRef

static simplequeueobject self;
static simplequeue_state states[2];
static void *here_self(void) { return &self; }
static bool *here_flag(void) { return &self.has_threads_waiting; }
static void *here_state(PyObject *m) { for (int i = 0; i < 2; i++) if (m == mods[i]) return &states[i]; abort(); }
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n)
{
    if (t != &a_type) abort();
    if (!NUM("alloc", "(n)", n)) return NULL;
    memset((char *)&self + sizeof(PyObject), 0, sizeof self - sizeof(PyObject));
    self.weakreflist = Py_None;
    return (PyObject *)&self;
}
static void here_tpfree(void *o) { here_eff("tpfree", o); }
static PyObject *here_fromspec(PyObject *m, PyType_Spec *s, PyObject *b) { if (s != &simplequeue_spec) abort(); return ASK("fromspec", "(OO)", m, OBJ(b)); }
static PyObject *here_definit(PyModuleDef *d) { if (d != &queuemodule) abort(); return ASK("definit", "()"); }

/* the fields: has_threads_waiting, put_idx, get_idx, items_cap, num_items, weakreflist */
static PyObject *fields(PyObject *m, PyObject *args) { return Py_BuildValue("(innnnO)", self.has_threads_waiting, self.buf.put_idx, self.buf.get_idx, self.buf.items_cap, self.buf.num_items, OBJ(self.weakreflist)); }
/* the whole array */
static PyObject *items(PyObject *m, PyObject *args)
{
    PyObject *l = PyList_New(0);
    for (Py_ssize_t i = 0; i < self.buf.items_cap; i++) PyList_Append(l, OBJ(self.buf.items[i]));
    return l;
}
static PyObject *set(PyObject *m, PyObject *args)
{
    int w; PyObject *k;
    if (!PyArg_ParseTuple(args, "iO", &w, &k)) return NULL;
    self.has_threads_waiting = w; self.weakreflist = k == nul ? NULL : k;
    Py_RETURN_NONE;
}
static PyObject *reset(PyObject *m, PyObject *args)
{
    PyObject *a, *b;
    if (!PyArg_ParseTuple(args, "OOOOOOO", &told, &nul, &mods[0], &mods[1], &classes[0], &classes[1], &a)) return NULL;
    if (!PyArg_ParseTuple(a, "OO", &a, &b)) return NULL;
    PyMem_Free(self.buf.items);
    memset(&self, 0, sizeof self);
    Py_SET_REFCNT((PyObject *)&self, 1);
    states[0].EmptyError = Py_NewRef(a); states[1].EmptyError = Py_NewRef(b);
    states[0].SimpleQueueType = states[1].SimpleQueueType = NULL;
    a_type.tp_alloc = here_alloc; a_type.tp_free = here_tpfree;
    Py_RETURN_NONE;
}
static PyObject *states_(PyObject *m, PyObject *args) { return Py_BuildValue("(OOOO)", OBJ(states[0].EmptyError), OBJ(states[0].SimpleQueueType), OBJ(states[1].EmptyError), OBJ(states[1].SimpleQueueType)); }

/* run(name, number, object, object): the answer, or the exception as it is left */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; Py_ssize_t n; PyObject *x, *y, *r = NULL; int obj = 0; long long v = 0;
    if (!PyArg_ParseTuple(args, "snOO", &f, &n, &x, &y)) return NULL;
#define IS(s) (!strcmp(f, s))
#define GIVES(e) do { r = (e); obj = 1; } while (0)
    if (IS("state")) v = simplequeue_get_state(x) == &states[x == mods[1]];
    else if (IS("init")) v = RingBuf_Init(&self.buf);
    else if (IS("at")) GIVES(RingBuf_At(&self.buf, n));
    else if (IS("fini")) RingBuf_Fini(&self.buf);
    else if (IS("resize")) v = resize_ringbuf(&self.buf, n);
    else if (IS("bufget")) GIVES(RingBuf_Get(&self.buf));
    else if (IS("bufput")) v = RingBuf_Put(&self.buf, x);
    else if (IS("len")) v = RingBuf_Len(&self.buf);
    else if (IS("isempty")) v = RingBuf_IsEmpty(&self.buf);
    else if (IS("clear")) v = simplequeue_clear((PyObject *)&self);
    else if (IS("dealloc")) simplequeue_dealloc((PyObject *)&self);
    else if (IS("new")) GIVES(simplequeue_new_impl(&a_type));
    else if (IS("handoff")) {
        PyObject *cell = NULL;
        HandoffData d = {.handed_off = 0, .queue = &self, .item = x};
        maybe_handoff_item(&d, y == nul ? NULL : &cell, (int)n);
        if (cell) NUM("store", "(OO)", y, cell);
        v = d.handed_off;
    }
    else if (IS("put")) GIVES(_queue_SimpleQueue_put_impl(&self, x, (int)n, y));
    else if (IS("putnowait")) GIVES(_queue_SimpleQueue_put_nowait_impl(&self, x));
    else if (IS("emptyerror")) GIVES(empty_error((PyTypeObject *)x));
    else if (IS("get")) GIVES(_queue_SimpleQueue_get_impl(&self, (PyTypeObject *)x, (int)n, y));
    else if (IS("getnowait")) GIVES(_queue_SimpleQueue_get_nowait_impl(&self, (PyTypeObject *)x));
    else if (IS("empty")) v = _queue_SimpleQueue_empty_impl(&self);
    else if (IS("qsize")) v = _queue_SimpleQueue_qsize_impl(&self);
    else if (IS("sizeof")) v = _queue_SimpleQueue___sizeof___impl(&self);
    else if (IS("exec")) v = queuemodule_exec(x);
    else if (IS("pyinit")) GIVES(here_pyinit());
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    PyObject *e = PyErr_GetRaisedException();
    PyObject *out = obj ? name_of(r) : PyLong_FromLongLong(v);
    return Py_BuildValue("(NN)", out, e ? e : Py_NewRef(nul));
}

static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {"fields", fields, METH_NOARGS}, {"items", items, METH_NOARGS}, {"set", set, METH_VARARGS}, {"reset", reset, METH_VARARGS}, {"states", states_, METH_NOARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_qsm_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_qsm_shim(void) { return PyModule_Create(&def); }
