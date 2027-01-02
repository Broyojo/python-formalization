/* The C side of difftest/corelibs_thr.py: Python/thread.c of CPython 3.15.2 as a whole, as it is, with the Python/thread_pthread.h that it includes. The calls out of the two files are stand-ins that are told to the test, which says what they answer; _PyTime_FromSecondsObject() and _PyTime_AsMicroseconds() are those of the interpreter, but the first gives the nanoseconds of the case for a tuple. _PyTime_FromMicrosecondsClamp(), which is not exported, _PyDeadline_Init() and _PyDeadline_Get() are their text of Python/pytime.c, the last two with the clock of the test. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_ceval.h"
#include "pycore_pystate.h"
#include "pycore_pythread.h"
#include "pycore_runtime.h"
#include "pycore_structseq.h"
#include "pycore_interp.h"
#include "pycore_lock.h"
#include "pycore_time.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <semaphore.h>
#include <errno.h>
#include <limits.h>

static PyObject *told;
static PyObject *ask(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t) { PyErr_Print(); Py_FatalError("told"); }
    PyErr_SetRaisedException(e);
    return t;
}
static long long num(PyObject *t) { long long n = PyLong_AsLongLong(PyTuple_GET_ITEM(t, 0)); Py_DECREF(t); return n; }
#define TELL(...) num(ask(Py_BuildValue(__VA_ARGS__)))

static struct { struct _pythread_runtime_state threads; } here_rt;
static PyInterpreterState here_interp;
static PyThreadState here_tstate;
static PyMutex here_lock;
static PyTypeObject *the_type;
static void *expected;
static void same(const void *a, const void *b) { if (a != b) Py_FatalError("another pointer"); }

static void *here_malloc(size_t n)
{
    if (!TELL("(sn)", "malloc", (Py_ssize_t)n)) return NULL;
    void *p = malloc(n);
    memset(p, 0xAB, n);
    return expected = p;
}
static void here_free(void *p) { if (p) same(p, expected); TELL("(si)", "free", p != NULL); free(p); }
static PyLockStatus here_locktimed(PyMutex *m, PyTime_t t, _PyLockFlags f) { same(m, &here_lock); return (PyLockStatus)TELL("(sLi)", "lock", (long long)t, (int)f); }
static void here_unlock(PyMutex *m) { same(m, &here_lock); TELL("(s)", "unlock"); }
static long long here_now(void) { return TELL("(s)", "clock"); }
static PyThreadState *here_save(void) { TELL("(s)", "detach"); return &here_tstate; }
static void here_restore(PyThreadState *t) { same(t, &here_tstate); TELL("(s)", "attach"); }
static int here_pending(PyThreadState *t)
{
    same(t, &here_tstate);
    int r = (int)TELL("(s)", "pending");
    if (r < 0) PyErr_SetString(PyExc_KeyboardInterrupt, "told");
    return r;
}
static int here_attr(const char *what, void *a) { static void *at; if (strcmp(what, "attrinit")) same(a, at); at = a; return (int)TELL("(s)", what); }
static int here_attrsize(void *a, size_t n) { return (int)TELL("(sn)", "attrsetstacksize", (Py_ssize_t)n); }
static int here_condinit(void *a) { same(a, &here_rt.threads._condattr_monotonic.val); return (int)TELL("(s)", "condattrinit"); }
static int here_condclock(void *a, int c) { same(a, &here_rt.threads._condattr_monotonic.val); return (int)TELL("(si)", "condattrsetclock", c); }
static int here_keydelete(pthread_key_t k) { return (int)TELL("(sI)", "keydelete", (unsigned)k); }
static int failed(long long n, const char *what) { if (!n) PyErr_SetString(PyExc_MemoryError, what); return !n; }
static int here_init(PyInterpreterState *i, PyTypeObject *t, PyStructSequence_Desc *d)
{
    same(i, &here_interp); the_type = t;
    int r = (int)TELL("(ss)", "inittype", d->name);
    if (r < 0) PyErr_SetString(PyExc_MemoryError, "inittype");
    return r;
}
static void here_fini(PyInterpreterState *i, PyTypeObject *t) { same(i, &here_interp); if (the_type) same(t, the_type); TELL("(ss)", "finitype", "sys.thread_info"); }
static PyObject *here_new(PyTypeObject *t) { same(t, the_type); return failed(TELL("(s)", "new"), "new") ? NULL : PyTuple_New(3); }
static PyObject *here_str(const char *t) { return failed(TELL("(ss)", "str", t), "str") ? NULL : PyUnicode_FromString(t); }
static PyObject *here_decode(const char *t, Py_ssize_t n) { return failed(TELL("(sy#)", "decode", t, n), "decode") ? NULL : PyUnicode_DecodeLatin1(t, n, NULL); }
static void here_clear(void) { TELL("(s)", "clear"); PyErr_Clear(); }
static size_t here_confstr(int name, char *buf, size_t n)
{
    if (name != _CS_GNU_LIBPTHREAD_VERSION) abort();
    PyObject *t = ask(Py_BuildValue("(sn)", "confstr", (Py_ssize_t)n));
    PyObject *b = PyTuple_GET_ITEM(t, 1);
    if (PyBytes_GET_SIZE(b) > (Py_ssize_t)n) abort();
    memcpy(buf, PyBytes_AS_STRING(b), PyBytes_GET_SIZE(b));
    return (size_t)num(t);
}
static void here_decref(PyObject *o) { TELL("(s)", "decref"); Py_DECREF(o); }
/* A tuple is a time in nanoseconds that no number of seconds gives. */
static int here_from(PyTime_t *t, PyObject *o, _PyTime_round_t r)
{
    if (!PyTuple_Check(o)) return _PyTime_FromSecondsObject(t, o, r);
    if (r != 3) abort();
    *t = PyLong_AsLongLong(PyTuple_GET_ITEM(o, 0));
    return 0;
}
static long the_min;
/* pytime.c:112-176, for the two calls below */
static PyTime_t here_mul(PyTime_t t, PyTime_t k)
{
    if (t < PyTime_MIN / k || PyTime_MAX / k < t) return (t >= 0) ? PyTime_MAX : PyTime_MIN;
    return t * k;
}
static PyTime_t here_add(PyTime_t t1, PyTime_t t2)
{
    if (t2 > 0 && t1 > PyTime_MAX - t2) return PyTime_MAX;
    else if (t2 < 0 && t1 < PyTime_MIN - t2) return PyTime_MIN;
    return t1 + t2;
}

#undef _PyRuntime
#define _PyRuntime here_rt
#define _PyInterpreterState_GET() (&here_interp)
#define _PyThreadState_GET() (&here_tstate)
#undef PyMem_RawMalloc
#undef PyMem_RawFree
#define PyMem_RawMalloc here_malloc
#define PyMem_RawFree here_free
#undef PyMutex_Unlock
#define PyMutex_Unlock here_unlock
#define _PyMutex_LockTimed here_locktimed
#define _PyMutex_at_fork_reinit(m) (same(m, &here_lock), TELL("(s)", "zero"), (_PyMutex_at_fork_reinit)(m))
#define _PyEval_MakePendingCalls here_pending
#define PyEval_SaveThread here_save
#define PyEval_RestoreThread here_restore
#define _PyTime_FromMicrosecondsClamp(us) here_mul(us, 1000)
#define _PyTime_FromSecondsObject here_from
#define _PyDeadline_Init(t) here_add(here_now(), t)
#define _PyDeadline_Get(d) ((d) - here_now())
#define pthread_attr_init(a) here_attr("attrinit", a)
#define pthread_attr_destroy(a) here_attr("attrdestroy", a)
#define pthread_attr_setstacksize here_attrsize
#define pthread_condattr_init here_condinit
#define pthread_condattr_setclock here_condclock
#define pthread_key_delete here_keydelete
#undef PTHREAD_STACK_MIN
#define PTHREAD_STACK_MIN the_min
#define _PyStructSequence_InitBuiltin here_init
#define _PyStructSequence_FiniBuiltin here_fini
#define PyStructSequence_New here_new
#undef PyStructSequence_SET_ITEM
#define PyStructSequence_SET_ITEM PyTuple_SET_ITEM
#define PyUnicode_FromString here_str
#define PyUnicode_DecodeFSDefaultAndSize here_decode
#define PyErr_Clear here_clear
#define confstr here_confstr
#undef Py_DECREF
#define Py_DECREF(o) here_decref(o)

#define PY_TIMEOUT_MAX x_TIMEOUT_MAX
#define PyThread_init_thread x_init
#define PyThread_allocate_lock x_alloc
#define PyThread_free_lock x_free
#define PyThread_acquire_lock_timed x_timed
#define PyThread_release_lock x_release
#define _PyThread_at_fork_reinit x_reinit
#define PyThread_acquire_lock x_acquire
#define PyThread_get_stacksize x_getstack
#define PyThread_set_stacksize x_setstack
#define PyThread_ParseTimeoutArg x_parse
#define PyThread_acquire_lock_timed_with_retries x_retries
#define PyThread_tss_alloc x_tssalloc
#define PyThread_tss_free x_tssfree
#define PyThread_tss_is_created x_tsscreated
#define PyThread_tss_delete x_tssdelete
#define PyThread_GetInfo x_info
#define _PyThread_FiniType x_fini
#include "Python/thread.c"
#ifndef CONDATTR_MONOTONIC
#error "CONDATTR_MONOTONIC"
#endif
#undef Py_DECREF
#undef PyErr_Clear
#undef initialized

/* run(told, name, (initialized, monotonic, stacksize), a, b, object, stack minimum): a number, a second one or None, and an object or None; then the fields */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f; int in, mono; Py_ssize_t st; long long a, b; PyObject *o, *r = NULL; long long x = 0, y = 0; int two = 0;
    if (!PyArg_ParseTuple(args, "Os(iin)LLOl", &told, &f, &in, &mono, &st, &a, &b, &o, &the_min)) return NULL;
    here_rt.threads.initialized = in;
    here_rt.threads._condattr_monotonic.ptr = mono ? &here_rt.threads._condattr_monotonic.val : NULL;
    here_interp.threads.stacksize = st;
    here_lock._bits = 77;
#define IS(s) (!strcmp(f, s))
    if (IS("init")) x_init();
    else if (IS("alloc")) { unsigned char *l = x_alloc(); if (l) { same(l, expected); x = 1; y = l[0]; two = 1; free(l); } }
    else if (IS("free")) { expected = a ? malloc(1) : NULL; x_free(expected); }
    else if (IS("timed")) x = x_timed(&here_lock, a, (int)b);
    else if (IS("release")) x_release(&here_lock);
    else if (IS("reinit")) { x = x_reinit((PyThread_type_lock *)&here_lock); y = here_lock._bits; two = 1; }
    else if (IS("acquire")) x = x_acquire(&here_lock, (int)a);
    else if (IS("getstack")) x = (long long)x_getstack();
    else if (IS("setstack")) x = x_setstack((size_t)a);
    else if (IS("parse")) { PY_TIMEOUT_T t = 1234567; x = x_parse(a == 0 ? NULL : a == 1 ? Py_None : o, (int)b, &t); two = t != 1234567; y = t; }
    else if (IS("retries")) x = x_retries(&here_lock, a);
    else if (IS("tssalloc")) { Py_tss_t *k = x_tssalloc(); if (k) { same(k, expected); if (sizeof(Py_tss_t) != 8 || (unsigned)k->_key != 0xABABABABu) abort(); x = 1; y = k->_is_initialized; two = 1; free(k); } }
    else if (IS("tssfree")) { Py_tss_t *k = NULL; if (b >= 0) { k = malloc(sizeof(Py_tss_t)); k->_is_initialized = (int)a; k->_key = (pthread_key_t)b; } expected = k; x_tssfree(k); }
    else if (IS("tsscreated")) { Py_tss_t k = {(int)a, 0}; x = x_tsscreated(&k); }
    else if (IS("info")) r = x_info();
    else if (IS("fini")) x_fini(&here_interp);
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    PyObject *e = PyErr_GetRaisedException();
    return Py_BuildValue("(LNNNiin)", x, two ? PyLong_FromLongLong(y) : Py_NewRef(Py_None), r ? r : Py_NewRef(Py_None), e ? e : Py_NewRef(Py_None),
        here_rt.threads.initialized, here_rt.threads._condattr_monotonic.ptr != NULL, (Py_ssize_t)here_interp.threads.stacksize);
}
static PyMethodDef methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef def = {PyModuleDef_HEAD_INIT, "corelibs_thr_shim", NULL, -1, methods};
PyMODINIT_FUNC PyInit_corelibs_thr_shim(void) { return PyModule_Create(&def); }
