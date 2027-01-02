/* The C side of difftest/corelibs_lkc.py: Python/lock.c of CPython 3.15.2, compiled as a whole, as it is, but that the functions which the interpreter exports have another name here. Each atomic operation and each call out of the file is a stand-in that is told to the test, which says what is answered and what another thread changes before it; the atomic operations are then done on the real words. */
#define Py_BUILD_CORE 1
#include "Python.h"
#include "pycore_lock.h"
#include "pycore_parking_lot.h"
#include "pycore_semaphore.h"
#include "pycore_time.h"
#include "pycore_stats.h"
#include <sched.h>
#include <setjmp.h>

#define _PyTime_Add my_TimeAdd
#include "time_text.h"

static PyObject *told;
static jmp_buf dead;
static PyMutex mutex;
static uint8_t byte;
static _PyRWMutex rw;
static _PyRawMutex raw;
static _PyRecursiveMutex rec;
static _PySeqLock seq;
static PyMutex *bits_of = &mutex;
static long long A[4];
static struct raw_mutex_entry *entries;
static uintptr_t raw_from(unsigned long long v);
static void tell(const char *f, ...)
{
    va_list v; va_start(v, f); PyObject *s = PyUnicode_FromFormatV(f, v); va_end(v);
    int kind; unsigned long long x;
    PyObject *t = s ? PyObject_CallOneArg(told, s) : NULL;
    if (!t || !PyArg_ParseTuple(t, "LLLLiK", A, A + 1, A + 2, A + 3, &kind, &x)) { PyErr_Print(); abort(); }
    switch (kind) {
    case 1: bits_of->_bits = (uint8_t)x; break; case 2: byte = (uint8_t)x; break; case 3: rw.bits = (uintptr_t)x; break; case 4: raw.v = raw_from(x); break;
    case 5: rec.thread = x; break; case 6: rec.level = (size_t)x; break; case 7: seq.sequence = (uint32_t)x; break;
    }
}
static unsigned long long word(const void *p, unsigned long long v);
static void tell_cas(const void *p, unsigned long long e, unsigned long long n);
#define CAS(p, e, n) ({ __auto_type p_ = (p); __auto_type e_ = (e); __typeof__(*p_) n_ = (n); tell_cas(p_, word(p_, *e_), word(p_, n_)); int r_ = *p_ == *e_; if (r_) *p_ = n_; else *e_ = *p_; r_; })
#define LOAD(p) (tell("load"), *(p))
#define STORE(p, n) do { __auto_type n_ = (n); tell("store %llu", word(p, n_)); *(p) = n_; } while (0)
#define SWAP(p, n) ({ __auto_type n_ = (n); tell("exchange %llu", word(p, n_)); __typeof__(*(p)) o_ = *(p); *(p) = n_; o_; })
#define _Py_atomic_load_uint8_relaxed(p) LOAD(p)
#define _Py_atomic_load_uint8(p) LOAD(p)
#define _Py_atomic_load_uintptr(p) LOAD(p)
#define _Py_atomic_load_uintptr_relaxed(p) LOAD(p)
#define _Py_atomic_load_uint32_relaxed(p) LOAD(p)
#define _Py_atomic_load_uint32_acquire(p) LOAD(p)
#define _Py_atomic_compare_exchange_uint8(p, e, n) CAS(p, e, n)
#define _Py_atomic_compare_exchange_uintptr(p, e, n) CAS(p, e, n)
#define _Py_atomic_compare_exchange_uint32(p, e, n) CAS(p, e, n)
#define _Py_atomic_store_uint8(p, n) STORE(p, n)
#define _Py_atomic_store_uint32(p, n) STORE(p, n)
#define _Py_atomic_exchange_uint8(p, n) SWAP(p, n)
#define _Py_atomic_exchange_uintptr(p, n) SWAP(p, n)
#define _Py_atomic_add_uintptr(p, n) ({ uintptr_t n_ = (n); tell("add %zd", (Py_ssize_t)n_); uintptr_t o_ = *(p); *(p) += n_; o_; })
#define _Py_atomic_load_ullong_relaxed(p) (tell("loadthread"), *(p))
#define _Py_atomic_store_ullong_relaxed(p, n) do { unsigned long long n_ = (n); tell("storethread %llu", n_); *(p) = n_; } while (0)
#define _Py_atomic_fence_release() tell("fencerelease")
#define _Py_atomic_fence_acquire() tell("fenceacquire")
#define sched_yield() tell("yield")
#define PyTime_MonotonicRaw(p) (tell("clock"), *(p) = A[1], 0)
#define _PyDeadline_Get(t) (tell("deadlineget %lld", (long long)(t)), (PyTime_t)A[1])
#define Py_IsFinalizing() (tell("finalizing"), (int)A[0])
#undef PyErr_SetString
#define PyErr_SetString(c, s) tell("raise %s %s", ((PyTypeObject *)(c))->tp_name, s)
#undef Py_FatalError
#define Py_FatalError(s) do { tell("fatal %s", s); longjmp(dead, 1); } while (0)
#define Py_MakePendingCalls() (tell("pendingcalls"), (int)A[0])
#define _PyParkingLot_Park(p, e, n, t, x, d) here_park(p, e, n, t, x, d)
#define _PyParkingLot_Unpark(p, f, x) here_unpark(p, f, x)
#define _PyParkingLot_UnparkAll(p) tell("unparkall")
#define _PySemaphore_Init(s) here_init(s)
#define _PySemaphore_Destroy(s) tell("semadestroy")
#define _PySemaphore_Wait(s, t) here_wait(s, t)
#define _PySemaphore_Wakeup(s) tell("semawakeup %d", entry_of(s))
#define PyThread_get_thread_ident_ex() (tell("ident"), (PyThread_ident_t)A[1])
static int here_park(const void *p, const void *e, size_t n, PyTime_t t, void *x, int d);
static void here_unpark(const void *p, _Py_unpark_fn_t *f, void *x);
static int here_wait(_PySemaphore *s, PyTime_t t);
static void here_init(_PySemaphore *s);
static int entry_of(_PySemaphore *s);
/* The names that the interpreter exports */
#undef PyMutex_Lock
#undef PyMutex_Unlock
#undef PyMutex_IsLocked
#define _Py_yield my_yield
#define _PyMutex_LockTimed my_LockTimed
#define _PyMutex_TryUnlock my_TryUnlock
#define _PyRawMutex_LockSlow my_RawLockSlow
#define _PyRawMutex_UnlockSlow my_RawUnlockSlow
#define _PyEvent_IsSet my_IsSet
#define _PyEvent_Notify my_Notify
#define PyEvent_Wait my_Wait
#define PyEvent_WaitTimed my_WaitTimed
#define _PyOnceFlag_CallOnceSlow my_CallOnceSlow
#define _PyRecursiveMutex_IsLockedByCurrentThread my_RecIsLocked
#define _PyRecursiveMutex_Lock my_RecLock
#define _PyRecursiveMutex_LockTimed my_RecLockTimed
#define _PyRecursiveMutex_Unlock my_RecUnlock
#define _PyRecursiveMutex_TryUnlock my_RecTryUnlock
#define _PyRecursiveMutex_at_fork_reinit my_RecAtFork
#define _PyRWMutex_RLock my_RLock
#define _PyRWMutex_RUnlock my_RUnlock
#define _PyRWMutex_Lock my_WLock
#define _PyRWMutex_Unlock my_WUnlock
#define _PySeqLock_LockWrite my_LockWrite
#define _PySeqLock_AbandonWrite my_AbandonWrite
#define _PySeqLock_UnlockWrite my_UnlockWrite
#define _PySeqLock_BeginRead my_BeginRead
#define _PySeqLock_EndRead my_EndRead
#define _PySeqLock_AfterFork my_AfterFork
int my_TryUnlock(PyMutex *); int my_WaitTimed(PyEvent *, PyTime_t, int); int my_RecTryUnlock(_PyRecursiveMutex *);
/* in the recursive mutex these are the ones of pylock.h, which are outside of the file */
#define PyMutex_Lock(m) tell("mutexlock")
#define PyMutex_Unlock(m) tell("mutexunlock")
#include "lock_text.h"
/* and these are the last functions of the file */
#undef PyMutex_Lock
#undef PyMutex_Unlock
#define PyMutex_Lock my_Lock
#define PyMutex_Unlock my_Unlock
#define PyMutex_IsLocked my_IsLocked
#include "lock_end.h"

static struct raw_mutex_entry table[9];
static int number_of(uintptr_t p) { if (!p) return 0; for (int i = 1; i < 9; i++) if (p == (uintptr_t)&table[i]) return i; return 9; }
static uintptr_t raw_from(unsigned long long v) { return (v & 1) | (v >> 1 ? (uintptr_t)&table[v >> 1] : 0); }
static unsigned long long word(const void *p, unsigned long long v) { return p == &raw.v ? (v & 1) + 2 * number_of(v & ~1ull) : v; }
static int entry_of(_PySemaphore *s) { return number_of((uintptr_t)s - offsetof(struct raw_mutex_entry, sema)); }
/* The waiter of the thread that is tested is known by its semaphore from _PySemaphore_Init() on; its field next is told at the exchange that puts it into the list. */
static _PySemaphore *mine;
static void tell_cas(const void *p, unsigned long long e, unsigned long long n)
{
    if (p == &raw.v && n / 2 == 9) {
        struct raw_mutex_entry *w = (struct raw_mutex_entry *)((char *)mine - offsetof(struct raw_mutex_entry, sema));
        tell("cas %llu %llu next %d", e, n, number_of((uintptr_t)w->next));
    }
    else tell("cas %llu %llu", e, n);
}
static int here_wait(_PySemaphore *s, PyTime_t t)
{
    if (s != mine) abort();
    tell("semawait %lld", (long long)t); return (int)A[0];
}
static int here_park(const void *p, const void *e, size_t n, PyTime_t t, void *x, int d)
{
    unsigned long long v = n == 1 ? *(uint8_t *)e : n == 8 ? *(uint64_t *)e : (abort(), 0);
    struct mutex_entry *m = x;
    if (m) { if (m->handed_off) abort(); tell("park %llu %lld %lld %d", v, (long long)t, (long long)m->time_to_be_fair, d); if (A[0] == 0) m->handed_off = (int)A[2]; }
    else tell("park %llu %lld no %d", v, (long long)t, d);
    return (int)A[0];
}
static void here_unpark(const void *p, _Py_unpark_fn_t *f, void *x)
{
    if (x != bits_of || f != mutex_unpark) abort();
    tell("unpark");
    struct mutex_entry e = {A[2], 7};
    if (A[0]) { f(x, &e, (int)A[3]); tell("handed %d", e.handed_off); } else { f(x, NULL, 0); tell("handed no"); }
}
static void here_init(_PySemaphore *s) { mine = s; tell("semainit"); }
static int here_once(void *arg) { tell("once %lld", (long long)(intptr_t)arg); return (int)A[0]; }

/* run(told, name, n, timeout, flags, (bits, byte, rw, raw, thread, level, seq), nexts) */
static PyObject *run(PyObject *self, PyObject *args)
{
    const char *f; long long n, t; int flags; unsigned long long s[7]; PyObject *nexts; volatile int dying = 0; long long volatile r = 0; volatile int kind = 0;
    if (!PyArg_ParseTuple(args, "OsLLi(KKKKKKK)O", &told, &f, &n, &t, &flags, s, s + 1, s + 2, s + 3, s + 4, s + 5, s + 6, &nexts)) return NULL;
    bits_of = !strncmp(f, "rec", 3) ? &rec.mutex : &mutex;
    memset(&rec, 0, sizeof rec);
    bits_of->_bits = (uint8_t)s[0]; byte = (uint8_t)s[1]; rw.bits = s[2]; raw.v = raw_from(s[3]); rec.thread = s[4]; rec.level = s[5]; seq.sequence = (uint32_t)s[6];
    for (int i = 1; i < 9; i++) { long k = PyLong_AsLong(PyList_GetItem(nexts, i)); table[i].next = k ? &table[k] : NULL; }
#define IS(y) (!strcmp(f, y))
#define INT(y) { r = (long long)(y); kind = 1; }
#define VOID(y) { y; }
    if (setjmp(dead)) { kind = 2; }
    else if (IS("yield")) VOID(my_yield())
    else if (IS("locktimed")) INT(my_LockTimed(&mutex, t, flags))
    else if (IS("tryunlock")) INT(my_TryUnlock(&mutex))
    else if (IS("lock")) VOID(my_Lock(&mutex))
    else if (IS("unlock")) VOID(my_Unlock(&mutex))
    else if (IS("islocked")) INT(my_IsLocked(&mutex))
    else if (IS("unpark")) { struct mutex_entry e = {t, 7}; mutex_unpark(&mutex, flags & 1 ? &e : NULL, (int)n); if (flags & 1) INT(e.handed_off) else kind = 3; }
    else if (IS("rawlock")) VOID(my_RawLockSlow(&raw))
    else if (IS("rawunlock")) VOID(my_RawUnlockSlow(&raw))
    else if (IS("isset")) INT(my_IsSet((PyEvent *)&byte))
    else if (IS("notify")) VOID(my_Notify((PyEvent *)&byte))
    else if (IS("wait")) VOID(my_Wait((PyEvent *)&byte))
    else if (IS("waittimed")) INT(my_WaitTimed((PyEvent *)&byte, t, flags & 1))
    else if (IS("unlockonce")) INT(unlock_once((_PyOnceFlag *)&byte, (int)n))
    else if (IS("once")) INT(my_CallOnceSlow((_PyOnceFlag *)&byte, here_once, (void *)(intptr_t)n))
    else if (IS("ownedby")) INT(recursive_mutex_is_owned_by(&rec, (PyThread_ident_t)n))
    else if (IS("recislocked")) INT(my_RecIsLocked(&rec))
    else if (IS("reclock")) VOID(my_RecLock(&rec))
    else if (IS("reclocktimed")) INT(my_RecLockTimed(&rec, t, flags))
    else if (IS("rectryunlock")) INT(my_RecTryUnlock(&rec))
    else if (IS("recunlock")) VOID(my_RecUnlock(&rec))
    else if (IS("recatfork")) VOID(my_RecAtFork(&rec, (int)n))
    else if (IS("setparked")) INT(rwmutex_set_parked_and_wait(&rw, (uintptr_t)n))
    else if (IS("readercount")) INT(rwmutex_reader_count((uintptr_t)n))
    else if (IS("rlock")) VOID(my_RLock(&rw))
    else if (IS("runlock")) VOID(my_RUnlock(&rw))
    else if (IS("wlock")) VOID(my_WLock(&rw))
    else if (IS("wunlock")) VOID(my_WUnlock(&rw))
    else if (IS("seqlock")) VOID(my_LockWrite(&seq))
    else if (IS("seqabandon")) VOID(my_AbandonWrite(&seq))
    else if (IS("sequnlock")) VOID(my_UnlockWrite(&seq))
    else if (IS("seqbegin")) INT(my_BeginRead(&seq))
    else if (IS("seqend")) INT(my_EndRead(&seq, (uint32_t)n))
    else if (IS("seqafterfork")) INT(my_AfterFork(&seq))
    else { PyErr_Format(PyExc_LookupError, "%s", f); return NULL; }
    PyObject *a = kind == 1 ? PyUnicode_FromFormat("%lld", r) : PyUnicode_FromString(kind == 2 ? "fatal" : kind == 3 ? "no" : "void");
    return Py_BuildValue("N(iiKKKKI)", a, (int)bits_of->_bits, (int)byte, (unsigned long long)rw.bits, word(&raw.v, raw.v), (unsigned long long)rec.thread, (unsigned long long)rec.level, (unsigned)seq.sequence);
}
static PyMethodDef shim_methods[] = {{"run", run, METH_VARARGS}, {NULL}};
static struct PyModuleDef shim_def = {PyModuleDef_HEAD_INIT, "corelibs_lkc_shim", NULL, -1, shim_methods};
PyMODINIT_FUNC PyInit_corelibs_lkc_shim(void) { return PyModule_Create(&shim_def); }
