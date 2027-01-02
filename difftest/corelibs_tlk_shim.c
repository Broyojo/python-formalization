/* The C side of difftest/corelibs_tlk.py: Modules/_threadmodule.c of CPython 3.15.2 as a whole, as it is, and five functions of Python/lock.c as their text. The functions are called for an object of a type of this file. The calls out of the two files are stand-ins that are told to the test, which says what they answer; _PyTime_FromSecondsObject(), _PyTime_AsMicroseconds(), PyArg_Parse(), PyUnicode_FromFormat(), Py_BuildValue() and the functions for an int are the real ones, which can be told to fail after it. */
#define Py_BUILD_CORE 1
#define Py_BUILD_CORE_MODULE 1
#include "Python.h"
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
#include <stddef.h>
#include <signal.h>

static PyObject *told, *thing;
static unsigned long long the_ident;
typedef struct { PyObject_HEAD _PyRecursiveMutex lock; } any;
#define IT ((any *)thing)
/* tell a call, with the fields of the object; the answer (number, exception or not, fields or None) */
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException();
    PyObject *f = thing ? Py_BuildValue("(iKK)", IT->lock.mutex._bits, IT->lock.thread, (unsigned long long)IT->lock.level) : Py_NewRef(Py_None);
    PyObject *t = args ? PyObject_CallFunctionObjArgs(told, f, args, NULL) : NULL;
    long long n; int fails, bits; unsigned long long thread, level; PyObject *set;
    if (!t || !PyArg_ParseTuple(t, "LiO", &n, &fails, &set)) { PyErr_Print(); Py_FatalError("told"); }
    if (set != Py_None) {
        if (!PyArg_ParseTuple(set, "iKK", &bits, &thread, &level)) Py_FatalError("fields");
        IT->lock.mutex._bits = bits; IT->lock.thread = thread; IT->lock.level = level;
    }
    PyErr_SetRaisedException(e);
    if (fails) PyErr_SetString(PyExc_MemoryError, "told");
    return n;
}
#define TELL(...) tell(Py_BuildValue(__VA_ARGS__))
static void same(const void *a, const void *b) { if (a != b) Py_FatalError("another pointer"); }
static PyLockStatus here_locktimed(PyMutex *m, PyTime_t t, _PyLockFlags f) { same(m, &IT->lock.mutex); return (PyLockStatus)TELL("(sLi)", "locktimed", (long long)t, (int)f); }
static void here_lock(PyMutex *m) { same(m, &IT->lock.mutex); TELL("(s)", "lock"); }
static void here_unlock(PyMutex *m) { same(m, &IT->lock.mutex); TELL("(s)", "unlock"); }
static int here_tryunlock(PyMutex *m) { same(m, &IT->lock.mutex); return (int)TELL("(s)", "tryunlock"); }
/* an object that is made, or not */
static PyObject *made(const char *what, PyObject *o)
{
    if (!o) return NULL;
    if (TELL("(ss)", "make", what)) return o;
    Py_DECREF(o);
    PyErr_SetString(PyExc_MemoryError, "told");
    return NULL;
}
static int here_fromseconds(PyTime_t *t, PyObject *o, _PyTime_round_t r)
{
    TELL("(si)", "fromseconds", (int)r);
    if (!PyTuple_Check(o)) return _PyTime_FromSecondsObject(t, o, r);
    *t = PyLong_AsLongLong(PyTuple_GET_ITEM(o, 0));
    return 0;
}
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n);
static void here_free(void *o) { same(o, thing); thing = NULL; TELL("(s)", "free"); }
static PyTypeObject here_type = {PyVarObject_HEAD_INIT(NULL, 0) .tp_basicsize = sizeof(any), .tp_alloc = here_alloc, .tp_free = here_free};
static PyObject *here_alloc(PyTypeObject *t, Py_ssize_t n)
{
    same(t, &here_type);
    if (!TELL("(sn)", "alloc", n)) { PyErr_SetString(PyExc_MemoryError, "told"); return NULL; }
    any *o = malloc(sizeof(any));
    memset(o, 0xAB, sizeof(any));
    Py_SET_TYPE(o, t); Py_SET_REFCNT(o, 1);
    return (PyObject *)o;
}
static void here_untrack(void *o) { same(o, thing); TELL("(s)", "untrack"); }
static void here_weakrefs(PyObject *o) { same(o, thing); TELL("(s)", "clearweakrefs"); }
static void here_decref(void *o) { same(o, &here_type); TELL("(s)", "decref type"); }

#undef PyMutex_Lock
#undef PyMutex_Unlock
#define PyMutex_Lock here_lock
#define PyMutex_Unlock here_unlock
#define _PyMutex_LockTimed here_locktimed
#define _PyMutex_TryUnlock here_tryunlock
#define PyThread_get_thread_ident_ex() ((PyThread_ident_t)the_ident)
#define _PyRecursiveMutex_IsLockedByCurrentThread x_isowned
#define _PyRecursiveMutex_Lock x_lock
#define _PyRecursiveMutex_LockTimed x_locktimed
#define _PyRecursiveMutex_Unlock x_unlock
#define _PyRecursiveMutex_TryUnlock x_tryunlock
int _PyRecursiveMutex_TryUnlock(_PyRecursiveMutex *m);
/* Python/lock.c:389-454 */
static int
recursive_mutex_is_owned_by(_PyRecursiveMutex *m, PyThread_ident_t tid)
{
    return _Py_atomic_load_ullong_relaxed(&m->thread) == tid;
}

int
_PyRecursiveMutex_IsLockedByCurrentThread(_PyRecursiveMutex *m)
{
    return recursive_mutex_is_owned_by(m, PyThread_get_thread_ident_ex());
}

void
_PyRecursiveMutex_Lock(_PyRecursiveMutex *m)
{
    PyThread_ident_t thread = PyThread_get_thread_ident_ex();
    if (recursive_mutex_is_owned_by(m, thread)) {
        m->level++;
        return;
    }
    PyMutex_Lock(&m->mutex);
    _Py_atomic_store_ullong_relaxed(&m->thread, thread);
    assert(m->level == 0);
}

PyLockStatus
_PyRecursiveMutex_LockTimed(_PyRecursiveMutex *m, PyTime_t timeout, _PyLockFlags flags)
{
    PyThread_ident_t thread = PyThread_get_thread_ident_ex();
    if (recursive_mutex_is_owned_by(m, thread)) {
        m->level++;
        return PY_LOCK_ACQUIRED;
    }
    PyLockStatus s = _PyMutex_LockTimed(&m->mutex, timeout, flags);
    if (s == PY_LOCK_ACQUIRED) {
        _Py_atomic_store_ullong_relaxed(&m->thread, thread);
        assert(m->level == 0);
    }
    return s;
}

void
_PyRecursiveMutex_Unlock(_PyRecursiveMutex *m)
{
    if (_PyRecursiveMutex_TryUnlock(m) < 0) {
        Py_FatalError("unlocking a recursive mutex that is not "
                      "owned by the current thread");
    }
}

int
_PyRecursiveMutex_TryUnlock(_PyRecursiveMutex *m)
{
    PyThread_ident_t thread = PyThread_get_thread_ident_ex();
    if (!recursive_mutex_is_owned_by(m, thread)) {
        return -1;
    }
    if (m->level > 0) {
        m->level--;
        return 0;
    }
    assert(m->level == 0);
    _Py_atomic_store_ullong_relaxed(&m->thread, 0);
    PyMutex_Unlock(&m->mutex);
    return 0;
}
#define _PyTime_FromSecondsObject here_fromseconds
#define PyObject_GC_UnTrack here_untrack
#define PyObject_ClearWeakRefs here_weakrefs
#define PyUnicode_FromFormat(...) made("str", PyUnicode_FromFormat(__VA_ARGS__))
#define PyLong_FromSize_t(n) made("int", PyLong_FromSize_t(n))
#define PyLong_FromLong(n) made("int", PyLong_FromLong(n))
static PyObject *(*build)(const char *, ...) = Py_BuildValue;
#undef Py_BuildValue
#define Py_BuildValue(...) made("pair", build(__VA_ARGS__))
#define Py_DECREF(o) here_decref(o)
#include "Modules/_threadmodule.c"
#undef Py_BuildValue
#undef Py_DECREF

/* run(told, name, (bits, thread, level), ident, tp_name, blocking, timeout or None, object): the result, the exception, the fields */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f, *name; int bits, blocking; unsigned long long thread, level; PyObject *timeout, *o, *r = NULL;
    static any it;
    if (!PyArg_ParseTuple(args, "Os(iKK)KsiOO", &told, &f, &bits, &thread, &level, &the_ident, &name, &blocking, &timeout, &o)) return NULL;
    memset(&it, 0, sizeof it);
    Py_SET_TYPE(&it, &here_type); Py_SET_REFCNT(&it, 1);
    it.lock.mutex._bits = bits; it.lock.thread = thread; it.lock.level = level;
    here_type.tp_name = name;
    thing = (PyObject *)&it;
    lockobject *l = (lockobject *)&it; rlockobject *k = (rlockobject *)&it;
    if (timeout == Py_None) timeout = NULL;
#define IS(s) (!strcmp(f, s))
#define INT(n) build("i", n)
    if (IS("time")) { PyTime_t t = 1; r = lock_acquire_parse_timeout(timeout, blocking, &t) < 0 ? NULL : build("L", (long long)t); }
    else if (IS("acquire")) r = _thread_lock_acquire_impl(l, blocking, timeout);
    else if (IS("acquire_lock")) r = _thread_lock_acquire_lock_impl(l, blocking, timeout);
    else if (IS("release")) r = _thread_lock_release_impl(l);
    else if (IS("release_lock")) r = _thread_lock_release_lock_impl(l);
    else if (IS("enter")) r = _thread_lock___enter___impl(l);
    else if (IS("exit")) r = _thread_lock___exit___impl(l, o, o, o);
    else if (IS("locked")) r = _thread_lock_locked_impl(l);
    else if (IS("locked_lock")) r = _thread_lock_locked_lock_impl(l);
    else if (IS("repr")) r = lock_repr(thing);
    else if (IS("atfork")) r = _thread_lock__at_fork_reinit_impl(l);
    else if (IS("dealloc")) { lock_dealloc(thing); r = Py_NewRef(Py_None); }
    else if (IS("new") || IS("rnew")) {
        thing = NULL;
        any *n = (any *)(IS("new") ? lock_new_impl(&here_type) : rlock_new_impl(&here_type));
        if (n) { r = IS("new") ? build("(i)", n->lock.mutex._bits) : build("(iKK)", n->lock.mutex._bits, n->lock.thread, (unsigned long long)n->lock.level); free(n); }
    }
    else if (IS("rlocked'")) r = PyBool_FromLong(rlock_locked_impl(k));
    else if (IS("rdealloc")) { rlock_dealloc(thing); r = Py_NewRef(Py_None); }
    else if (IS("racquire")) r = _thread_RLock_acquire_impl(k, blocking, timeout);
    else if (IS("renter")) r = _thread_RLock___enter___impl(k);
    else if (IS("rrelease")) r = _thread_RLock_release_impl(k);
    else if (IS("rexit")) r = _thread_RLock___exit___impl(k, o, o, o);
    else if (IS("rlocked")) r = _thread_RLock_locked_impl(k);
    else if (IS("restore")) r = _thread_RLock__acquire_restore_impl(k, o);
    else if (IS("save")) r = _thread_RLock__release_save_impl(k);
    else if (IS("count")) r = _thread_RLock__recursion_count_impl(k);
    else if (IS("owned")) r = _thread_RLock__is_owned_impl(k);
    else if (IS("rrepr")) r = rlock_repr(thing);
    else if (IS("ratfork")) r = _thread_RLock__at_fork_reinit_impl(k);
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    PyObject *e = PyErr_GetRaisedException();
    return build("(NN(iKK)n)", r ? r : Py_NewRef(Py_Ellipsis), e ? e : Py_NewRef(Py_None), it.lock.mutex._bits, it.lock.thread, (unsigned long long)it.lock.level, (Py_ssize_t)&it);
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tlk_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tlk_shim(void) { return PyModule_Create(&shim_def); }
