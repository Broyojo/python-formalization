/* The C side of difftest/corelibs_thn.py: the thread handles of Modules/_threadmodule.c of CPython 3.15.2. The file is compiled as a whole, as it is; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers and which field another thread has changed in the meantime. The lists, the counts and the flags are the real ones, in structs of this file. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
/* the fast path of _PyOnceFlag_CallOnce() is the real one */
#define _PyOnceFlag_CallOnceSlow here_once_slow
#include "pycore_fileutils.h"
#include "pycore_interp.h"
#include "pycore_lock.h"
#include "pycore_modsupport.h"
#include "pycore_moduleobject.h"
#include "pycore_object_deferred.h"
#include "pycore_pylifecycle.h"
#include "pycore_pystate.h"
#include "pycore_runtime_structs.h"
#include "pycore_time.h"
#include "pycore_weakref.h"
#include "pycore_pythread.h"
#include "pycore_structseq.h"
#include "pycore_gc.h"
#include "pycore_tuple.h"
#include "pycore_dict.h"
#include <stdarg.h>
#include <stddef.h>
#include <signal.h>



static PyObject *told;
static int me;
static void fatal(int bad) { if (bad) Py_FatalError("another pointer"); }
static void change_field(int i, long long v);
static long long two;
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(), *change; long long n, v; int i;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLO", &n, &two, &change)) { PyErr_Print(); Py_FatalError("told"); }
    if (change != Py_None) {
        if (!PyArg_ParseTuple(change, "iL", &i, &v)) Py_FatalError("change");
        change_field(i, v);
    }
    PyErr_SetRaisedException(e);
    return n;
}
#define T(...) tell(Py_BuildValue(__VA_ARGS__))

static _PyRuntimeState here_runtime;
static PyMutex *mutex_of_me(void);
static PyEvent *event_of_me(void);
static int forking;
static int here_mutex(PyMutex *m, const char *f) { fatal(m != mutex_of_me()); T("(s)", f); return 0; }
static int here_head(void *r, const char *f) { fatal(r != (void *)&here_runtime); T("(s)", f); return 0; }
static void here_notify(PyEvent *e) { fatal(!forking && e != event_of_me()); T("(s)", "notify"); e->v = 1; }
static int here_wait(PyEvent *e, long long ns, int d) { fatal(e != event_of_me()); return (int)T("sLi", "waittimed", ns, d); }
int here_once_slow(_PyOnceFlag *flag, _Py_once_fn_t *fn, void *arg)
{
    if (T("(s)", "once")) { flag->v = _Py_ONCE_INITIALIZED; return 0; }
    if (fn(arg) < 0) return -1;
    flag->v = _Py_ONCE_INITIALIZED;
    return 0;
}
static PyTypeObject here_type;
static long long here_object;
static PyObject *the_object(void);
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n) { fatal(t != &here_type || n); here_object = T("(s)", "alloc"); return here_object ? the_object() : NULL; }
static void here_tpfree(void *o) { fatal(o != the_object()); T("(s)", "tpfree"); }
static void *here_calloc(size_t n, size_t size);
static void here_free(void *p);
static PyObject *here_format(const char *f, ...)
{
    va_list v; va_start(v, f);
    fatal(va_arg(v, const char *) != here_type.tp_name);
    unsigned long long n = va_arg(v, unsigned long long);
    va_end(v);
    return (PyObject *)(intptr_t)T("ssK", "format", f, n);
}
static int here_seconds(PyTime_t *t, PyObject *o, int round) { fatal(round != _PyTime_ROUND_TIMEOUT); int r = (int)T("sO", "seconds", o); *t = two; return r; }
static int here_parse(PyObject *args, const char *f, ...)
{
    va_list v; va_start(v, f);
    int r = PyArg_VaParse(args, f, v);
    va_end(v);
    if (!r) {
        PyObject *e = PyErr_GetRaisedException(), *s = PyObject_Str(e);
        T("ssN", "raise", Py_TYPE(e)->tp_name, s);
        Py_DECREF(e);
    }
    return r;
}
static void here_decref(const char *what, void *o) { if (!strcmp(what, "tp")) { fatal(o != &here_type); T("(s)", "decreftype"); } }

#define _PyRuntime here_runtime
#undef PyMutex_Lock
#undef PyMutex_Unlock
#define PyMutex_Lock(m) here_mutex(m, "lock")
#define PyMutex_Unlock(m) here_mutex(m, "unlock")
#undef HEAD_LOCK
#undef HEAD_UNLOCK
#define HEAD_LOCK(r) here_head(r, "headlock")
#define HEAD_UNLOCK(r) here_head(r, "headunlock")
#define PyMem_RawCalloc here_calloc
#define PyMem_RawFree here_free
#define PyErr_NoMemory() ((PyObject *)(intptr_t)(T("(s)", "nomemory") * 0))
#define PyErr_SetString(c, t) T("sss", "raise", ((PyTypeObject *)c)->tp_name, t)
#undef fprintf
#define fprintf(f, s) (fatal(f != stderr), T("ss", "print", s))
#define PyThread_detach_thread(h) ((int)T("sK", "detachthread", (unsigned long long)(h)))
#define PyThread_join_thread(h) ((int)T("sK", "jointhread", (unsigned long long)(h)))
#define PyThread_get_thread_ident_ex() ((unsigned long long)T("(s)", "myident"))
#define Py_IsFinalizing() ((int)T("(s)", "finalizing"))
#define _PyEvent_Notify here_notify
#define _PyEvent_IsSet(e) ((e)->v == 1)
#define PyEvent_WaitTimed here_wait
#define _PyDeadline_Init(t) T("sL", "deadlineinit", (long long)(t))
#define _PyDeadline_Get(t) T("sL", "deadlineget", (long long)(t))
#define Py_MakePendingCalls() ((int)T("(s)", "pendingcalls"))
#define PyEval_SaveThread() ((PyThreadState *)(intptr_t)(T("(s)", "detach") * 0))
#define PyEval_RestoreThread(t) T("(s)", "attach")
#define PyObject_GC_UnTrack(o) (fatal((PyObject *)(o) != the_object()), T("(s)", "untrack"))
#define PyUnicode_FromFormat here_format
#define PyLong_FromUnsignedLongLong(n) ((PyObject *)(intptr_t)T("sK", "ofnat", (unsigned long long)(n)))
#define _PyTime_FromSecondsObject here_seconds
#define PyArg_ParseTuple here_parse
#undef Py_DECREF
#define Py_DECREF(x) here_decref(#x, x)
#include "Modules/_threadmodule.c"
#undef PyErr_SetString
#undef PyErr_NoMemory
#undef PyArg_ParseTuple
#undef Py_DECREF

#define N 7
static ThreadHandle pool[N];
static PyThreadHandleObject the;
static thread_module_state state;
static PyObject *the_object(void) { return (PyObject *)&the; }
static PyMutex *mutex_of_me(void) { return &pool[me].mutex; }
static PyEvent *event_of_me(void) { return &pool[me].thread_is_exiting; }
static void change_field(int i, long long v)
{
    ThreadHandle *h = &pool[me];
    if (i == 0) h->ident = v; else if (i == 1) h->os_handle = v; else if (i == 2) h->has_os_handle = v; else if (i == 3) h->state = v;
    else if (i == 4) h->thread_is_exiting.v = v; else h->once.v = v ? _Py_ONCE_INITIALIZED : 0;
}
static void *here_calloc(size_t n, size_t size)
{
    fatal(n * size != sizeof(ThreadHandle));
    if (!T("(s)", "calloc")) return NULL;
    fatal(pool[me].node.next != NULL || pool[me].shutdown_node.next != NULL);
    return memset(&pool[me], 0, sizeof(ThreadHandle));
}
static void here_free(void *p) { fatal(p != &pool[me]); T("(s)", "rawfree"); }

static PyObject *show(ThreadHandle *h)
{
    return Py_BuildValue("[KKiiiiiL]", h->ident, (unsigned long long)h->os_handle, h->has_os_handle, h->state, (int)h->mutex._bits, (int)h->thread_is_exiting.v, h->once.v == _Py_ONCE_INITIALIZED, (long long)h->refcount);
}
static PyObject *ids(struct llist_node *head, int shut)
{
    PyObject *l = PyList_New(0);
    for (struct llist_node *n = head->next, *p = head; ; p = n, n = n->next) {
        fatal(n->prev != p);
        if (n == head) return l;
        ThreadHandle *h = shut ? llist_data(n, ThreadHandle, shutdown_node) : llist_data(n, ThreadHandle, node);
        PyList_Append(l, PyLong_FromLong(h - pool));
    }
}
static int read_handle(PyObject *t, ThreadHandle *h)
{
    unsigned long long id, os; long long refs; int mutex, exiting, once;
    if (!PyArg_ParseTuple(t, "KKiiiiiL", &id, &os, &h->has_os_handle, &h->state, &mutex, &exiting, &once, &refs)) return 0;
    h->ident = id; h->os_handle = os; h->mutex._bits = mutex; h->thread_is_exiting.v = exiting; h->once.v = once ? _Py_ONCE_INITIALIZED : 0; h->refcount = refs;
    return 1;
}
/* run(told, name, me, handle, the handles of the runtime, those for the shutdown, a number, the arguments of a method, the handles of a fork): the answer, the handle or handles and the two lists */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; PyObject *h, *l1, *l2, *margs, *forked, *r = NULL; long long a; int k;
    if (!PyArg_ParseTuple(args, "OsiOOOLOO", &told, &f, &me, &h, &l1, &l2, &a, &margs, &forked)) return NULL;
    memset(pool, 0, sizeof pool); memset(&the, 0, sizeof the);
    here_type.tp_name = "t"; here_type.tp_alloc = here_alloc; here_type.tp_free = here_tpfree;
    llist_init(&here_runtime.threads.handles); llist_init(&state.shutdown_handles);
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l1); i++) llist_insert_tail(&here_runtime.threads.handles, &pool[PyLong_AsLong(PyTuple_GET_ITEM(l1, i))].node);
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l2); i++) llist_insert_tail(&state.shutdown_handles, &pool[PyLong_AsLong(PyTuple_GET_ITEM(l2, i))].shutdown_node);
    if (!read_handle(h, &pool[me])) return NULL;
    Py_SET_TYPE(&the, &here_type); the.handle = &pool[me];
    ThreadHandle *s = &pool[me]; PyObject *o = the_object();
    forking = 0;
#define IS(x) (!strcmp(f, x))
#define VOID(x) (x, Py_BuildValue("s", "void"))
#define NUM(x) (k = (x), Py_BuildValue("i", k))
#define OBJ(x) (o = (x), o == Py_None ? Py_BuildValue("s", "None") : o == Py_True ? Py_BuildValue("s", "True") : o == Py_False ? Py_BuildValue("s", "False") : o == NULL ? Py_BuildValue("s", "NULL") : Py_BuildValue("s", "object"))
#define REF(x) PyLong_FromLongLong((long long)(intptr_t)(x))
    if (IS("getstate")) r = NUM(get_thread_handle_state(s));
    else if (IS("setstate")) r = VOID(set_thread_handle_state(s, (int)a));
    else if (IS("getident")) r = PyLong_FromLongLong(ThreadHandle_ident(s));
    else if (IS("getos")) { PyThread_handle_t x = 77; k = ThreadHandle_get_os_handle(s, &x); fatal(!k && x != 77); r = k ? PyLong_FromLongLong(x) : Py_BuildValue("s", "no"); }
    else if (IS("add")) r = VOID(add_to_shutdown_handles(&state, s));
    else if (IS("clear")) r = VOID(clear_shutdown_handles(&state));
    else if (IS("remove")) r = VOID(remove_from_shutdown_handles(s));
    else if (IS("new")) { ThreadHandle *x = ThreadHandle_new(); fatal(x && x != s); r = PyBool_FromLong(x != NULL); }
    else if (IS("incref")) r = VOID(ThreadHandle_incref(s));
    else if (IS("detach")) r = NUM(detach_thread(s));
    else if (IS("decref")) r = VOID(ThreadHandle_decref(s));
    else if (IS("fork")) {
        for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l1); i++) if (!read_handle(PyTuple_GET_ITEM(forked, i), &pool[PyLong_AsLong(PyTuple_GET_ITEM(l1, i))])) return NULL;
        forking = 1;
        _PyThread_AfterFork(&here_runtime.threads);
        r = PyList_New(0);
        for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l1); i++) PyList_Append(r, show(&pool[PyLong_AsLong(PyTuple_GET_ITEM(l1, i))]));
        return Py_BuildValue("(NNN)", r, ids(&here_runtime.threads.handles, 0), ids(&state.shutdown_handles, 1));
    }
    else if (IS("jointhread")) r = NUM(join_thread(s));
    else if (IS("started")) r = NUM(check_started(s));
    else if (IS("join")) r = NUM(ThreadHandle_join(s, a));
    else if (IS("setdoneonce")) r = NUM(set_done(s));
    else if (IS("setdone")) r = NUM(ThreadHandle_set_done(s));
    else if (IS("objnew")) { the.handle = NULL; PyObject *x = PyThreadHandleObject_tp_new(&here_type, NULL, NULL); fatal(x && (x != o || the.handle != s)); r = PyLong_FromLongLong(x ? here_object : 0); }
    else if (IS("objdealloc")) r = VOID(PyThreadHandleObject_dealloc(o));
    else if (IS("objrepr")) r = REF(PyThreadHandleObject_repr(o));
    else if (IS("objident")) r = REF(PyThreadHandleObject_get_ident(o, NULL));
    else if (IS("objjoin")) r = OBJ(PyThreadHandleObject_join(o, margs));
    else if (IS("objisdone")) r = OBJ(PyThreadHandleObject_is_done(o, NULL));
    else if (IS("objsetdone")) r = OBJ(PyThreadHandleObject_set_done(o, NULL));
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    return Py_BuildValue("(NNNN)", r, show(s), ids(&here_runtime.threads.handles, 0), ids(&state.shutdown_handles, 1));
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_thn_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_thn_shim(void) { return PyModule_Create(&shim_def); }
