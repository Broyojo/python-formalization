"""What the entries of lean/PyLean/CoreLibs/Lkc.lean say, on python3 itself: the exported functions of Python/lock.c through ctypes, which calls them without the GIL, and the locks of Python that are made of them."""

import _thread
import ctypes
import signal
import subprocess
import sys
import threading
import time

api = ctypes.CDLL(None)


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, t, f, *a):
    try:
        r = f(*a)
    except BaseException as x:
        assert type(x) is e and str(x) == t, x
        return
    raise AssertionError(r)


def threads(n, f):
    l = [threading.Thread(target=f, args=(i,)) for i in range(n)]
    for t in l:
        t.start()
    for t in l:
        t.join()


def dies(call):
    r = subprocess.run([sys.executable, "-c", "import ctypes\napi = ctypes.CDLL(None)\nb = ctypes.create_string_buffer(64)\n" + call], capture_output=True, text=True)
    assert r.returncode < 0, r
    return r.stderr.split("\n")[0]


# lock-mutex
b = ctypes.create_string_buffer(64)
P = ctypes.byref(b)
for v, locked in ((0, 0), (1, 1), (2, 0), (3, 1)):
    b[0] = v
    same(api.PyMutex_IsLocked(P), locked)
for v in (0, 2):
    b[0] = v
    api.PyMutex_Lock(P)
    same(b[0], bytes([v + 1]))
# the bit for threads that wait without one: the byte becomes 0
api.PyMutex_Unlock(P)
same(b[0], b"\0")
T = "unlocking mutex that is not locked"
same(dies("api.PyMutex_Unlock(b)"), "Fatal Python error: PyMutex_Unlock: " + T)
same(dies("b[0] = 2; api.PyMutex_Unlock(b)"), "Fatal Python error: PyMutex_Unlock: " + T)
# never two owners, no lost wake up: the threads come to their end
inside, most, total = [0], [0], [0]


def work(i):
    for k in range(300):
        api.PyMutex_Lock(P)
        inside[0] += 1
        most[0] = max(most[0], inside[0])
        n = total[0]
        if k % 40 == 0:
            time.sleep(.0002)
        total[0] = n + 1
        inside[0] -= 1
        api.PyMutex_Unlock(P)


threads(8, work)
same((most, total, b[0]), ([1], [2400], b"\0"))
# after more than 1 ms the lock is handed over: the one that unlocks and locks at once does not get it
got = []
api.PyMutex_Lock(P)
t = threading.Thread(target=lambda: (api.PyMutex_Lock(P), got.append("other"), api.PyMutex_Unlock(P)))
t.start()
time.sleep(.05)
same(b[0], b"\3")
api.PyMutex_Unlock(P)
api.PyMutex_Lock(P)
got.append("this")
api.PyMutex_Unlock(P)
t.join()
same(got, ["other", "this"])
# the same functions behind threading.Lock: 0, a time, without an end, a handler that raises
l = _thread.allocate_lock()
same(l.acquire(False), True)
same(l.acquire(False), False)
a = time.monotonic()
same(l.acquire(True, .05), False)
assert .05 <= time.monotonic() - a < 1
ran = []
signal.signal(signal.SIGALRM, lambda *a: ran.append(1))
signal.setitimer(signal.ITIMER_REAL, .03, .03)
a = time.monotonic()
same(l.acquire(True, .2), False)
assert .2 <= time.monotonic() - a < 1 and len(ran) >= 3


def stop(*a):
    raise LookupError("stop")


signal.signal(signal.SIGALRM, stop)
raises(LookupError, "stop", l.acquire)
signal.setitimer(signal.ITIMER_REAL, 0)
same(l.locked(), True)
l.release()
raises(RuntimeError, "release unlocked lock", l.release)
# a second lock by the thread that has it waits, and another thread can unlock it
same(l.acquire(), True)
threading.Timer(.05, l.release).start()
a = time.monotonic()
same(l.acquire(), True)
assert .04 <= time.monotonic() - a < 1
l.release()

# lock-event-once
W = api.PyEvent_WaitTimed
W.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.c_int]
ev = ctypes.create_string_buffer(8)
same(api._PyEvent_IsSet(ev), 0)
same((W(ev, 10**7, 1), ev[0]), (0, b"\2"))
same((W(ev, 0, 1), ev[0]), (0, b"\2"))
woken = []
l8 = [threading.Thread(target=lambda: (api.PyEvent_Wait(ev), woken.append(W(ev, 0, 1)))) for _ in range(4)]
for t in l8:
    t.start()
time.sleep(.03)
same(woken, [])
api._PyEvent_Notify(ev)
for t in l8:
    t.join()
same((woken, ev[0], api._PyEvent_IsSet(ev)), ([1] * 4, b"\1", 1))
api._PyEvent_Notify(ev)
same((W(ev, -1, 1), ev[0]), (1, b"\1"))
FN = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_void_p)
runs, answers, res, given = [], [], [-1], set()


def once(arg):
    runs.append(arg)
    given.add(arg)
    time.sleep(.02)
    return res[0]


fn = FN(once)
for v in (-1, 0, 0):
    res[0] = v
    same(api._PyOnceFlag_CallOnceSlow(ev_ := ctypes.create_string_buffer(1), fn, None), v)
    same(ev_[0], bytes([0 if v else 4]))
flag = ctypes.create_string_buffer(8)
res[0] = -1
runs.clear()
same((api._PyOnceFlag_CallOnceSlow(flag, fn, None), api._PyOnceFlag_CallOnceSlow(flag, fn, None), len(runs)), (-1, -1, 2))
res[0] = 0
runs.clear()
threads(6, lambda i: answers.append(api._PyOnceFlag_CallOnceSlow(flag, fn, None)))
same((answers, len(runs), flag[0]), ([0] * 6, 1, b"\4"))
same(given, {None})
# arg is handed to fn as it is
flag[0] = 0
same((api._PyOnceFlag_CallOnceSlow(flag, fn, ctypes.c_void_p(0x1234)), given), (0, {None, 0x1234}))
same(dies("f = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_void_p)(lambda a: 1); api._PyOnceFlag_CallOnceSlow(b, f, None)"), "Fatal Python error: unlock_once: invalid result from _PyOnceFlag_CallOnce")

# lock-recursive-mutex
rec = ctypes.create_string_buffer(64)
word = lambda i: int.from_bytes(rec.raw[8 * i:8 * i + 8], "little")
own = api._PyRecursiveMutex_IsLockedByCurrentThread
same(own(rec), 0)
for i in range(3):
    api._PyRecursiveMutex_Lock(rec)
    same((own(rec), word(2), word(1) == threading.get_ident()), (1, i, True))
answers.clear()
threads(1, lambda i: answers.append(own(rec)))
same(answers, [0])
for i in (1, 0):
    api._PyRecursiveMutex_Unlock(rec)
    same((own(rec), word(2)), (1, i))
api._PyRecursiveMutex_Unlock(rec)
same((own(rec), rec.raw[:24]), (0, bytes(24)))
T = "Fatal Python error: _PyRecursiveMutex_Unlock: unlocking a recursive mutex that is not owned by the current thread"
same(dies("api._PyRecursiveMutex_Unlock(b)"), T)
same(dies("import threading; api._PyRecursiveMutex_Lock(b); threading.Thread(target=api._PyRecursiveMutex_Unlock, args=(b,)).start()"), T)
r = _thread.RLock()
same((r.acquire(), r.acquire(False), r._recursion_count()), (True, True, 2))
answers.clear()
threads(1, lambda i: answers.extend([r.acquire(False), r.acquire(True, .01)]))
same(answers, [False, False])

# lock-rw-mutex
rw = ctypes.create_string_buffer(8)
bits = lambda: int.from_bytes(rw.raw[:8], "little")
api._PyRWMutex_RLock(rw)
api._PyRWMutex_RLock(rw)
same(bits(), 8)
got.clear()
t = threading.Thread(target=lambda: (api._PyRWMutex_Lock(rw), got.append("writer"), api._PyRWMutex_Unlock(rw)))
t.start()
time.sleep(.03)
same(bits(), 10)
u = threading.Thread(target=lambda: (api._PyRWMutex_RLock(rw), got.append("reader"), api._PyRWMutex_RUnlock(rw)))
u.start()
time.sleep(.03)
same((bits(), got), (10, []))
api._PyRWMutex_RUnlock(rw)
time.sleep(.01)
same((bits(), got), (6, []))
api._PyRWMutex_RUnlock(rw)
t.join()
u.join()
same((sorted(got), bits() & ~2), (["reader", "writer"], 0))
api._PyRWMutex_Lock(rw)
same(bits() & 1, 1)
api._PyRWMutex_Unlock(rw)
same(bits(), 0)

# lock-seqlock
s = (ctypes.c_uint32 * 2)(4)
api._PySeqLock_BeginRead.restype = ctypes.c_uint32
for f, before, after in (("LockWrite", 4, 5), ("UnlockWrite", 5, 6), ("AbandonWrite", 5, 4), ("UnlockWrite", 2**32 - 1, 0), ("LockWrite", 2**32 - 2, 2**32 - 1)):
    s[0] = before
    getattr(api, "_PySeqLock_" + f)(s)
    same(s[0], after)
s[0] = 6
same((api._PySeqLock_BeginRead(s), api._PySeqLock_EndRead(s, 6), api._PySeqLock_EndRead(s, 4)), (6, 1, 0))
same((api._PySeqLock_AfterFork(s), s[0]), (0, 6))
s[0] = 7
same((api._PySeqLock_EndRead(s, 7), api._PySeqLock_AfterFork(s), s[0]), (1, 1, 0))
s[0] = 7
got.clear()
t = threading.Thread(target=lambda: got.append(api._PySeqLock_BeginRead(s)))
t.start()
time.sleep(.02)
same(got, [])
api._PySeqLock_UnlockWrite(s)
t.join()
same(got, [8])
print("ok")
