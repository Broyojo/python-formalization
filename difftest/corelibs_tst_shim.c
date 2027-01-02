/* The C side of difftest/corelibs_tst.py: the start and the end of threads, their names and the module _thread, of Modules/_threadmodule.c of CPython 3.15.2. The file is compiled as a whole, as it is, and thread_shutdown() is its text once more, with stand-ins for the functions of a handle that it calls; each call out of its functions is a stand-in that is told to the test with its arguments, which says what it answers and which field another thread has changed in the meantime. The lists, the counts and the flags are the real ones, in structs of this file. */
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
static unsigned long long two;
static long long tell(PyObject *args)
{
    PyObject *e = PyErr_GetRaisedException(), *change; long long n, v; int i;
    PyObject *t = args ? PyObject_Call(told, args, NULL) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LKO", &n, &two, &change)) { PyErr_Print(); Py_FatalError("told"); }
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
static void *ready_event(void);
static void here_notify(PyEvent *e) { if (e == ready_event()) { T("(s)", "ready"); return; } fatal(e != event_of_me()); T("(s)", "notify"); e->v = 1; }
static void here_wait_ready(PyEvent *e) { fatal(e != ready_event()); T("(s)", "waitready"); }
static int here_wait(PyEvent *e, long long ns, int d) { fatal(e != event_of_me()); return (int)T("sLi", "waittimed", ns, d); }
int here_once_slow(_PyOnceFlag *flag, _Py_once_fn_t *fn, void *arg)
{
    if (T("(s)", "once")) { flag->v = _Py_ONCE_INITIALIZED; return 0; }
    if (fn(arg) < 0) return -1;
    flag->v = _Py_ONCE_INITIALIZED;
    return 0;
}
static PyTypeObject here_type;
static long long here_object = 900;
/* a number for each object: the handle object, the two bytes objects, None, RuntimeError, or the pointer itself */
static PyInterpreterState here_interp;
static PyThreadState here_ts;
static PyObject *encoded, *cut;
static long long cut_number;
static void *types_of_state(int i);
static PyObject *the_object(void);
static long long no(void *o) { return o == (void *)the_object() ? here_object : o == (void *)encoded && o ? 700 : o == (void *)cut && o ? cut_number : o == (void *)Py_None ? 1 : o == (void *)PyExc_RuntimeError ? 3 : o == (void *)&here_ts ? 800 : (long long)(intptr_t)o; }
#define N(o) no((void *)(o))
static PyObject *ob(unsigned long long n) { return n == 1 ? Py_None : n == 900 ? the_object() : (PyObject *)(uintptr_t)n; }
#define O(...) ((PyObject *)(intptr_t)T(__VA_ARGS__))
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
static int clearing;
static void here_decref(void *o)
{
    if (o == &here_type) { T("(s)", "decreftype"); return; }
    for (int i = 0; clearing && i < 6; i++) fatal(types_of_state(i) == o);
    T("sL", "decref", N(o));
}
static PyObject *here_newref(void *o) { T("sL", "incref", N(o)); return o; }
static Py_ssize_t here_addn(Py_ssize_t *p, Py_ssize_t n) { Py_ssize_t old = *p; if (p == &here_interp.threads.count) T("sn", "count", n); *p += n; return old; }
static void *here_malloc(size_t n);
static PyObject *here_unraisable(const char *f, ...) { va_list v; va_start(v, f); PyObject *o = va_arg(v, PyObject *); va_end(v); T("ssL", "unraisable", f, N(o)); return NULL; }
static int here_audit(const char *e, const char *f, ...)
{
    PyObject *l = PyList_New(0); va_list v; va_start(v, f);
    for (const char *p = f; *p; p++) { long long n = *p == 'i' ? va_arg(v, int) : N(va_arg(v, PyObject *)); PyObject *o = PyLong_FromLongLong(n); PyList_Append(l, o); Py_DecRef(o); }
    va_end(v);
    return (int)T("sssN", "audit", e, f, l);
}
/* The parsers are the real ones, on ints that stand for the objects */
static void raise_told(void) { PyObject *e = PyErr_GetRaisedException(), *s = PyObject_Str(e); T("ssN", "raise", Py_TYPE(e)->tp_name, s); Py_DecRef(e); }
static void real_number(PyObject **o) { if (*o) *o = ob(PyLong_AsUnsignedLongLong(*o)); }
static int here_unpack(PyObject *args, const char *name, int lo, int hi, PyObject **a, PyObject **b, PyObject **c)
{
    if (!PyArg_UnpackTuple(args, name, lo, hi, a, b, c)) { raise_told(); return 0; }
    real_number(a); real_number(b); real_number(c);
    return 1;
}
static int here_parsekw(PyObject *args, PyObject *kw, const char *f, char **k, PyObject **a, PyObject **b, int *d)
{
    int r = PyArg_ParseTupleAndKeywords(args, kw, f, k, a, b, d);
    PyErr_Clear();
    T("(s)", "parse");
    if (r) { real_number(a); real_number(b); }
    return r;
}
static const char *here_name; static Py_ssize_t here_namelen;
static int here_getname(pthread_t t, char *buf, size_t n) { fatal(!pthread_equal(t, pthread_self()) || n != 100); int r = (int)T("(s)", "getname"); memset(buf, 'x', n); memcpy(buf, here_name, here_namelen); buf[here_namelen] = 0; return r; }
static int here_setname(pthread_t t, const char *name) { fatal(!pthread_equal(t, pthread_self())); return (int)T("sy", "setname", name); }
static PyObject *here_encode(PyObject *o, const char *enc, const char *err) { return T("sLss", "encode", N(o), enc, err) ? encoded : NULL; }
static PyObject *here_newbytes(const char *p, Py_ssize_t n) { PyObject *b = PyBytes_FromStringAndSize(p, n); cut_number = T("sO", "newbytes", b); if (!cut_number) return NULL; return cut = b; }
static PyObject *here_spec(PyType_Spec *s) { return O("ss", "typefromspec", s->name); }
static PyObject *here_modspec(PyObject *m, PyType_Spec *s, PyObject *b) { fatal(b != NULL); return O("sLs", "typefrommodule", N(m), s->name); }
static PyObject *here_float(double d) { long long b; memcpy(&b, &d, 8); return O("sL", "float", b); }
static int here_start(void (*f)(void *), void *arg, PyThread_ident_t *ident, PyThread_handle_t *os);
static int is_handle(const void *o, const void *t) { fatal(t != &here_type); T("sL", "ishandle", N(o)); return o == (void *)the_object(); }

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
#define Py_DECREF(x) here_decref(x)
#undef Py_XDECREF
#define Py_XDECREF(x) do { void *o_ = (x); if (o_) here_decref(o_); } while (0)
#undef Py_INCREF
#define Py_INCREF(x) here_newref(x)
#undef Py_NewRef
#define Py_NewRef(x) here_newref(x)
#undef Py_XNewRef
#define Py_XNewRef(x) ((x) ? here_newref(x) : NULL)
#undef _PyInterpreterState_GET
#define _PyInterpreterState_GET() (&here_interp)
#define _Py_atomic_add_ssize here_addn
#define PyMem_RawMalloc here_malloc
#define PyEvent_Wait here_wait_ready
#define _PyThreadState_MustExit(t) ((int)T("sL", "mustexit", N(t)))
#define _PyThreadState_Bind(t) T("sL", "bind", N(t))
#define PyEval_AcquireThread(t) T("sL", "acquire", N(t))
#define PyThreadState_Clear(t) T("sL", "clearthread", N(t))
#define PyThreadState_Delete(t) T("sL", "deletethread", N(t))
#define _PyThreadState_DeleteCurrent(t) T("sL", "deletecurrent", N(t))
#define PyObject_Call(f, a, k) O("sLLL", "call", N(f), N(a), N(k))
#define PyErr_ExceptionMatches(c) ((int)T("ss", "matches", ((PyTypeObject *)(c))->tp_name))
#define PyErr_Clear() T("(s)", "clear")
#define PyErr_FormatUnraisable here_unraisable
#define PyErr_Occurred() T("(s)", "occurred")
#define _PyThreadState_New(i, w) (fatal((i) != &here_interp), T("si", "newthread", (int)(w)) ? &here_ts : NULL)
#define PyThread_start_joinable_thread here_start
#define _PyInterpreterState_HasFeature(i, f) (fatal((i) != &here_interp), ((i)->feature_flags & (f)) != 0)
#define _PyInterpreterState_GetFinalizing(i) (fatal((i) != &here_interp), (void *)O("(s)", "interpfinalizing"))
static void *here_getstate(PyObject *m);
#define _PyModule_GetState here_getstate
#undef PyTuple_Check
#undef PyDict_Check
#undef PyLong_Check
#undef Py_IS_TYPE
#define PyCallable_Check(o) ((int)T("sL", "callable", N(o)))
#define PyTuple_Check(o) ((int)T("sL", "istuple", N(o)))
#define PyDict_Check(o) ((int)T("sL", "isdict", N(o)))
#define PyLong_Check(o) ((int)T("sL", "isint", N(o)))
#define Py_IS_TYPE is_handle
#define PySys_Audit here_audit
#define PyArg_UnpackTuple here_unpack
#define PyArg_ParseTupleAndKeywords here_parsekw
#define PyTuple_New(n) (fatal(n != 0), O("(s)", "emptytuple"))
#define PyLong_AsUnsignedLongLong(o) (T("sL", "asull", N(o)), two)
#define PyErr_SetFromErrno(c) (fatal((c) != PyExc_OSError), O("si", "fromerrno", errno))
#define PyUnicode_DecodeFSDefault(s) O("sy", "decodefs", s)
#define PyUnicode_AsEncodedString here_encode
#undef PyBytes_FromStringAndSize
#define PyBytes_FromStringAndSize here_newbytes
#define pthread_getname_np here_getname
#define pthread_setname_np here_setname
#define PyModule_GetDict(m) O("sL", "getdict", N(m))
#define PyThread_init_thread() T("(s)", "initthread")
#define PyType_FromSpec here_spec
#define PyType_FromModuleAndSpec here_modspec
#define PyDict_SetItemString(d, n, o) ((int)T("sLsL", "dictset", N(d), n, N(o)))
#define PyModule_AddType(m, o) ((int)T("sLL", "addtype", N(m), N(o)))
#define PyStructSequence_NewType(d) ((PyTypeObject *)O("ss", "newstruct", (d)->name))
#define PyFloat_FromDouble here_float
#define PyModule_Add(m, n, o) ((int)T("sLsL", "add", N(m), n, N(o)))
#define PyModule_AddIntConstant(m, n, v) ((int)T("sLsL", "addint", N(m), n, (long long)(v)))
#define PyModuleDef_Init(d) O("ss", "moduledef", (d)->m_name)
/* the python that loads this file has a PyInit__thread() of its own */
#define PyInit__thread here_init
#include "Modules/_threadmodule.c"
/* The text of thread_shutdown(), Modules/_threadmodule.c:2408-2445, as shutdown_text() */
#define ThreadHandle_ident(h) ((PyThread_ident_t)T("sL", "identof", (long long)((h) - pool_)))
#define ThreadHandle_incref(h) T("sL", "increfof", (long long)((h) - pool_))
#define ThreadHandle_join(h, ns) ((int)T("sLL", "joinof", (long long)((h) - pool_), (long long)(ns)))
#define ThreadHandle_decref(h) T("sL", "decrefof", (long long)((h) - pool_))
static ThreadHandle *pool_;
#define thread_shutdown shutdown_text
#include "shutdown_text.h"
#undef thread_shutdown
#undef ThreadHandle_ident
#undef ThreadHandle_incref
#undef ThreadHandle_join
#undef ThreadHandle_decref
#undef PyErr_SetString
#undef PyErr_NoMemory
#undef PyErr_Occurred
#undef PyArg_ParseTuple
#undef PyArg_UnpackTuple
#undef PyLong_AsUnsignedLongLong
#undef Py_DECREF
#undef PyTuple_New

#define NH 7
static ThreadHandle pool[NH];
static PyThreadHandleObject the;
static thread_module_state state;
static struct bootstate boot;
static void *here_getstate(PyObject *m) { T("sL", "modulestate", N(m)); return &state; }
static void *types_of_state(int i) { return i == 0 ? state.excepthook_type : i == 1 ? state.lock_type : i == 2 ? state.rlock_type : i == 3 ? state.local_type : i == 4 ? state.local_dummy_type : state.thread_handle_type; }
static void *ready_event(void) { return &boot.handle_ready; }
static void *here_malloc(size_t n) { fatal(n != sizeof boot); if (!T("(s)", "mallocboot")) return NULL; return memset(&boot, 0xa5, n); }
static int here_start(void (*f)(void *), void *arg, PyThread_ident_t *ident, PyThread_handle_t *os)
{
    fatal(f != thread_run || arg != &boot || boot.handle != &pool[me] || boot.handle_ready.v != 0);
    int r = (int)T("sLLLL", "startthread", N(boot.tstate), N(boot.func), N(boot.args), N(boot.kwargs));
    *ident = two; *os = two + 1000;
    return r;
}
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
static void here_free(void *p) { if (p == &boot) { T("(s)", "freeboot"); return; } fatal(p != &pool[me]); T("(s)", "rawfree"); }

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
        PyObject *o = PyLong_FromLong(h - pool); PyList_Append(l, o); Py_DecRef(o);
    }
}
static int read_handle(PyObject *t, ThreadHandle *h)
{
    unsigned long long id, os; long long refs; int mutex, exiting, once;
    if (!PyArg_ParseTuple(t, "KKiiiiiL", &id, &os, &h->has_os_handle, &h->state, &mutex, &exiting, &once, &refs)) return 0;
    h->ident = id; h->os_handle = os; h->mutex._bits = mutex; h->thread_is_exiting.v = exiting; h->once.v = once ? _Py_ONCE_INITIALIZED : 0; h->refcount = refs;
    return 1;
}
/* run(told, name, me, handle, the handles of the runtime, those for the shutdown, (ts, func, args, kwargs), a number, (flags, encoding, bytes), arguments, keywords, the six types): the answer, the handle, the two lists and the types */
static PyObject *run(PyObject *m, PyObject *args)
{
    const char *f, *enc; PyObject *h, *l1, *l2, *fargs, *fkw, *r = NULL; long long a, b[4], t[6]; long flags; int k; PyObject *bytes;
    if (!PyArg_ParseTuple(args, "OsiOOO(LLLL)L(lsS)OO(LLLLLL)", &told, &f, &me, &h, &l1, &l2, &b[0], &b[1], &b[2], &b[3], &a, &flags, &enc, &bytes, &fargs, &fkw, &t[0], &t[1], &t[2], &t[3], &t[4], &t[5])) return NULL;
    memset(pool, 0, sizeof pool); memset(&the, 0, sizeof the); memset(&boot, 0, sizeof boot);
    pool_ = pool;
    here_type.tp_name = "t"; here_type.tp_alloc = here_alloc; here_type.tp_free = here_tpfree;
    here_object = 900; here_interp.feature_flags = flags; here_interp.unicode.fs_codec.encoding = (char *)enc; here_ts.interp = &here_interp;
    encoded = bytes; cut = NULL; here_name = PyBytes_AS_STRING(bytes); here_namelen = PyBytes_GET_SIZE(bytes);
    llist_init(&here_runtime.threads.handles); llist_init(&state.shutdown_handles);
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l1); i++) llist_insert_tail(&here_runtime.threads.handles, &pool[PyLong_AsLong(PyTuple_GET_ITEM(l1, i))].node);
    for (Py_ssize_t i = 0; i < PyTuple_GET_SIZE(l2); i++) llist_insert_tail(&state.shutdown_handles, &pool[PyLong_AsLong(PyTuple_GET_ITEM(l2, i))].shutdown_node);
    if (!read_handle(h, &pool[me])) return NULL;
    Py_SET_TYPE(&the, &here_type); the.handle = &pool[me];
    ThreadHandle *s = &pool[me]; PyObject *o = the_object(), *mod = ob(9);
    forking = 0; clearing = 0;
#define IS(x) (!strcmp(f, x))
#define VOID(x) (x, Py_BuildValue("s", "void"))
#define NUM(x) (k = (x), Py_BuildValue("i", k))
#define REF(x) (o = (x), PyLong_FromLongLong(N(o)))
    int types = IS("exec") || IS("clear") || IS("free");
    if (types) { state.excepthook_type = (void *)(intptr_t)t[0]; state.lock_type = (void *)(intptr_t)t[1]; state.rlock_type = (void *)(intptr_t)t[2]; state.local_type = (void *)(intptr_t)t[3]; state.local_dummy_type = (void *)(intptr_t)t[4]; state.thread_handle_type = (void *)(intptr_t)t[5]; }
    else state.thread_handle_type = &here_type;
    if (IS("bootfree") || IS("run")) { boot.tstate = &here_ts; boot.func = ob(b[1]); boot.args = ob(b[2]); boot.kwargs = ob(b[3]); boot.handle = s; }
    if (IS("bootfree")) r = VOID(thread_bootstate_free(&boot, (int)a));
    else if (IS("run")) r = VOID(thread_run(&boot));
    else if (IS("force")) r = NUM(force_done(s));
    else if (IS("start")) r = NUM(ThreadHandle_start(s, ob(b[1]), ob(b[2]), ob(b[3]), (int)a));
    else if (IS("dostart")) r = NUM(do_start_new_thread(&state, ob(b[1]), ob(b[2]), ob(b[3]), s, (int)a));
    else if (IS("startnew")) r = REF(thread_PyThread_start_new_thread(mod, fargs));
    else if (IS("joinable")) r = REF(thread_PyThread_start_joinable_thread(mod, fargs, fkw));
    else if (IS("make")) r = REF(thread__make_thread_handle(mod, ob(b[1])));
    else if (IS("getname")) r = REF(_thread__get_name_impl(mod));
    else if (IS("setname")) { r = REF(_thread_set_name_impl(mod, ob(b[1]))); }
    else if (IS("shutdown")) r = REF(shutdown_text(mod, NULL));
    else if (IS("exec")) { state.shutdown_handles.next = NULL; k = thread_module_exec(mod); r = Py_BuildValue("i", k); if (!state.shutdown_handles.next) llist_init(&state.shutdown_handles); }
    else if (IS("clear")) { clearing = 1; r = NUM(thread_module_clear(mod)); clearing = 0; }
    else if (IS("free")) { clearing = 1; r = VOID(thread_module_free(mod)); clearing = 0; }
    else if (IS("init")) r = REF(here_init());
    else { PyErr_SetString(PyExc_LookupError, f); return NULL; }
    return Py_BuildValue("(NNNNN)", r, show(s), ids(&here_runtime.threads.handles, 0), ids(&state.shutdown_handles, 1),
        types ? Py_BuildValue("[LLLLLL]", N(types_of_state(0)), N(types_of_state(1)), N(types_of_state(2)), N(types_of_state(3)), N(types_of_state(4)), N(types_of_state(5))) : PyList_New(0));
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_tst_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_tst_shim(void) { return PyModule_Create(&shim_def); }
