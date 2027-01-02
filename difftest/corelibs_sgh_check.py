"""What the entries of lean/PyLean/CoreLibs/Sgh.lean say, on python3 itself."""

import _signal
import _thread
import ctypes
import errno
import os
import signal
import subprocess
import sys
import threading
import time
import warnings


def same(a, b):
    assert a == b and type(a) is type(b), (a, b)


def raises(e, t, f, *a, **k):
    try:
        r = f(*a, **k)
    except BaseException as x:
        assert type(x) is e and (t is None or str(x) == t), (type(x), str(x), e, t)
        return x
    raise AssertionError(("no exception", r))


def in_worker(f, *a):
    got = []

    def body():
        try:
            got.append(f(*a))
        except BaseException as e:
            got.append(e)

    t = threading.Thread(target=body)
    t.start()
    t.join()
    return got[0]


api = ctypes.pythonapi
U1, U2 = int(signal.SIGUSR1), int(signal.SIGUSR2)
seen = []


def note(n, frame):
    seen.append((n, type(frame).__name__))


# signal-handler-table
MAIN = "signal only works in main thread of the main interpreter"
KIND = "signal handler must be signal.SIG_IGN, signal.SIG_DFL, or a callable object"
same(_signal.signal(U1, note), 0)
assert _signal.getsignal(U1) is note and _signal.signal(U1, 1) is note
same(_signal.getsignal(U1), 1)
same(_signal.signal(U1, _signal.SIG_DFL), 1)
for bad in (None, True, False, 2, -1, 0.0, "1", 2**70):
    raises(TypeError, KIND, _signal.signal, U1, bad)
same(_signal.getsignal(U1), 0)
for n in (0, -1, 65, 2**31 - 1):
    raises(ValueError, "signal number out of range", _signal.signal, n, note)
    raises(ValueError, "signal number out of range", _signal.getsignal, n)
    raises(ValueError, "signal number out of range", _signal.signal, n, None)
same(raises(OSError, None, _signal.signal, 9, note).errno, errno.EINVAL)
same(raises(OSError, None, _signal.signal, 32, 0).errno, errno.EINVAL)
same(_signal.getsignal(9), 0)
same(_signal.getsignal(32), None)
for a in ((U1, note), (0, note), (U1, None)):
    x = in_worker(_signal.signal, *a)
    assert type(x) is ValueError and str(x) == MAIN
same(in_worker(_signal.getsignal, U1), 0)
# an int of a subclass is no action, and a callable object is a handler also when it equals one
raises(TypeError, KIND, _signal.signal, U1, signal.SIG_IGN)


class Equal(int):
    def __call__(self, *a):
        seen.append("equal")


e = Equal(1)
_signal.signal(U1, e)
os.kill(os.getpid(), U1)
same(seen.pop(), "equal")


def both():
    signal.pthread_sigmask(signal.SIG_BLOCK, [1, U1, U2, 64])


def go():
    signal.pthread_sigmask(signal.SIG_UNBLOCK, [1, U1, U2, 64])


# signal-check-pending: in the order of the numbers, with the number and the frame
for n in (64, U2, 1, U1):
    signal.signal(n, note)
both()
for n in (64, U2, U1, 1, 1):
    os.kill(os.getpid(), n)
same(seen, [])
go()
same(seen, [(1, "frame"), (U1, "frame"), (U2, "frame"), (64, "frame")])
seen.clear()


def stop(n, frame):
    seen.append(n)
    raise LookupError(n)


# after a handler that raises the others come later, and none is lost
signal.signal(U1, stop)
both()
for n in (64, U2, U1, 1):
    os.kill(os.getpid(), n)
raises(LookupError, None, go)
same(seen, [(1, "frame"), U1])
# the start of the first handler took the bit for the loop of the interpreter away: this loop does not run the handlers of the others
a = time.monotonic()
while time.monotonic() - a < .05:
    pass
late = list(seen)
same(api.PyErr_CheckSignals(), 0)
same(late, [(1, "frame"), U1])
same(seen, [(1, "frame"), U1, (U2, "frame"), (64, "frame")])
seen.clear()
# a handler of Python that is gone when its turn comes
said = []
sys.unraisablehook = lambda u: said.append((type(u.exc_value), str(u.exc_value), u.err_msg))


def gone(n, frame):
    signal.signal(U1, signal.SIG_DFL)
    signal.signal(U2, signal.SIG_IGN)


signal.signal(1, gone)
signal.signal(U1, note)
both()
for n in (1, U1, U2):
    os.kill(os.getpid(), n)
go()
T = "Exception ignored while calling signal handler"
same(said, [(OSError, "Signal %d ignored due to race condition" % n, T) for n in (U1, U2)])
same(seen, [])
said.clear()
# in a worker no handler runs
signal.signal(U1, note)
same(in_worker(signal.raise_signal, U1), None)
time.sleep(.01)
same(seen, [(U1, "frame")])
seen.clear()
same(api.PyOS_InterruptOccurred(), 0)
same(in_worker(api.PyOS_InterruptOccurred), 0)

# signal-arrival
r, w = os.pipe()
raises(ValueError, "the fd %d must be in non-blocking mode" % w, signal.set_wakeup_fd, w)
os.set_blocking(w, False)
same(signal.set_wakeup_fd(w), -1)
raises(TypeError, None, signal.set_wakeup_fd, "x")
raises(OverflowError, None, signal.set_wakeup_fd, 2**31)
same(raises(OSError, None, signal.set_wakeup_fd, 1000).errno, errno.EBADF)
same(raises(OSError, None, signal.set_wakeup_fd, -2).errno, errno.EBADF)
x = in_worker(signal.set_wakeup_fd, w)
assert type(x) is ValueError and str(x) == "set_wakeup_fd only works in main thread of the main interpreter"
assert type(in_worker(signal.set_wakeup_fd, "x")) is TypeError
signal.signal(64, note)
for n in (U1, 64, U1):
    os.kill(os.getpid(), n)
same(os.read(r, 100), bytes([U1, 64, U1]))
same([n for n, _ in seen], [U1, 64, U1])
# no byte for a signal that Python does not handle
signal.signal(U2, signal.SIG_IGN)
os.kill(os.getpid(), U2)
os.kill(os.getpid(), U1)
same(os.read(r, 100), bytes([U1]))
try:
    while True:
        os.write(w, b"x" * 4096)
except BlockingIOError:
    pass
try:
    while True:
        os.write(w, b"x")
except BlockingIOError:
    pass
W = "Exception ignored while trying to write to the signal wakeup fd"
os.kill(os.getpid(), U1)
same([(a, m) for a, _, m in said], [(BlockingIOError, W)])
said.clear()
same(signal.set_wakeup_fd(w, warn_on_full_buffer=False), w)
os.kill(os.getpid(), U1)
same(said, [])
os.close(w)
os.kill(os.getpid(), U1)
same(said, [(OSError, "[Errno 9] Bad file descriptor", W)])
said.clear()
same(signal.set_wakeup_fd(-1), w)
same(signal.set_wakeup_fd(-1), -1)
same(api.PySignal_SetWakeupFd(-7), -1)
same(api.PySignal_SetWakeupFd(-1), -1)
seen.clear()
# interrupt_main() is PyErr_SetInterruptEx()
signal.signal(U1, note)
_thread.interrupt_main(U1)
same(seen, [(U1, "frame")])
for a in (signal.SIG_IGN, signal.SIG_DFL):
    signal.signal(U2, a)
    _thread.interrupt_main(U2)
same([api.PyErr_SetInterruptEx(n) for n in (0, 65, -1, U2)], [-1, -1, -1, 0])
# a signal without a handler that Python knows is marked too: there is none to call
same(_signal.getsignal(33), None)
same(api.PyErr_SetInterruptEx(33), 0)
same(said, [(OSError, "Signal 33 ignored due to race condition", T)])
said.clear()
raises(KeyboardInterrupt, "", _thread.interrupt_main)


# signal-runtime-state
def other(code, *more, **k):
    return subprocess.run([sys.executable, "-c", code, *more], capture_output=True, text=True, **k).stdout


SHOW = "import _signal as s; print([str(s.getsignal(n)) if not callable(s.getsignal(n)) else s.getsignal(n).__name__ for n in (1, 2, 13, 25, 15, 32, 33, 34)])"
same(other(SHOW), "['0', 'default_int_handler', '1', '1', '0', 'None', 'None', '0']\n")
same(other("import os, signal, sys; signal.signal(2, signal.SIG_IGN); signal.signal(15, signal.SIG_IGN); os.execv(sys.executable, [sys.executable, '-c', sys.argv[1]])", SHOW), "['0', '1', '1', '1', '1', 'None', 'None', '0']\n")
# subprocess: SIGPIPE and SIGXFSZ have their default again
same(subprocess.run(["grep", "SigIgn", "/proc/self/status"], capture_output=True, text=True).stdout.split(), ["SigIgn:", "0000000000000000"])
same(int(subprocess.run(["grep", "SigIgn", "/proc/self/status"], capture_output=True, text=True, restore_signals=False).stdout.split()[1], 16) & (1 << 12 | 1 << 24), 1 << 12 | 1 << 24)
# another interpreter has the same handlers and may not set one
CODE = """
import signal
signal.signal(10, signal.SIG_IGN)
import _interpreters
i = _interpreters.create()
_interpreters.exec(i, '''
import _signal
print(_signal.getsignal(10), _signal.getsignal(13), _signal.SIG_IGN)
try:
    _signal.signal(10, 0)
except ValueError as e:
    print(e)
''')
"""
same(other(CODE), "1 1 1\n" + MAIN + "\n")

# signal-module-itself
NAMES = "NSIG SIG_BLOCK SIG_UNBLOCK SIG_SETMASK SIGHUP SIGINT SIGQUIT SIGILL SIGTRAP SIGIOT SIGABRT SIGFPE SIGKILL SIGBUS SIGSEGV SIGSYS SIGPIPE SIGALRM SIGTERM SIGUSR1 SIGUSR2 SIGCLD SIGCHLD SIGPWR SIGIO SIGURG SIGWINCH SIGPOLL SIGSTOP SIGTSTP SIGCONT SIGTTIN SIGTTOU SIGVTALRM SIGPROF SIGXCPU SIGXFSZ SIGRTMIN SIGRTMAX SIGSTKFLT ITIMER_REAL ITIMER_VIRTUAL ITIMER_PROF SIG_DFL SIG_IGN ItimerError struct_siginfo".split()
at = list(vars(_signal))
same(at[at.index("NSIG"):], NAMES)
same(len(NAMES), 47)
same((_signal.SIG_DFL, _signal.SIG_IGN, _signal.NSIG, _signal.SIGRTMIN, _signal.SIGRTMAX), (0, 1, 65, 34, 64))
same(_signal.__name__, "_signal")
same((_signal.ItimerError.__name__, _signal.ItimerError.__module__, _signal.ItimerError.__bases__), ("ItimerError", "signal", (OSError,)))

# signal-wait-info
signal.pthread_sigmask(signal.SIG_BLOCK, [U1, U2])
os.kill(os.getpid(), U1)
i = signal.sigwaitinfo([U1, U2])
same(type(i), signal.struct_siginfo)
same((i.si_signo, i.si_code, i.si_errno, i.si_pid, i.si_uid), (U1, 0, 0, os.getpid(), os.getuid()))
same(tuple(i), (i.si_signo, i.si_code, i.si_errno, i.si_pid, i.si_uid, i.si_status, i.si_band))
same(i.si_band, os.getpid() + (os.getuid() << 32))
same(len(i), 7)
child = os.fork()
if child == 0:
    os._exit(7)
signal.signal(signal.SIGCHLD, note)
time.sleep(.1)
os.waitpid(child, 0)
signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGCHLD])
child = os.fork()
if child == 0:
    os._exit(7)
i = signal.sigwaitinfo([signal.SIGCHLD])
same((i.si_signo, i.si_code, i.si_pid, i.si_uid, i.si_status), (17, 1, child, os.getuid(), 7))
os.waitpid(child, 0)
same(signal.sigtimedwait([U1, U2], 0), None)
a = time.monotonic()
same(signal.sigtimedwait([U1, U2], .05), None)
assert .05 <= time.monotonic() - a < 1
os.kill(os.getpid(), U2)
same(signal.sigtimedwait([U1, U2], 10).si_signo, U2)
raises(ValueError, "timeout must be non-negative", signal.sigtimedwait, [U1], -1)
raises(ValueError, "timeout must be non-negative", signal.sigtimedwait, [U1], -1e-12 - 1e-9)
same(signal.sigtimedwait([U1], -1e-12), None)
raises(TypeError, None, signal.sigtimedwait, [U1], None)
raises(OverflowError, None, signal.sigtimedwait, [U1], 1e300)
# a signal with a handler in between: the wait goes on to the same end; an exception ends it
seen.clear()
signal.signal(signal.SIGALRM, note)
signal.setitimer(signal.ITIMER_REAL, .05, .05)
a = time.monotonic()
same(signal.sigtimedwait([U1], .3), None)
b = time.monotonic() - a
signal.setitimer(signal.ITIMER_REAL, 0)
assert .3 <= b < .6 and len(seen) >= 3, (b, seen)
signal.signal(signal.SIGALRM, stop)
for f in (lambda: signal.sigtimedwait([U1], 5), lambda: signal.sigwaitinfo([U1])):
    signal.setitimer(signal.ITIMER_REAL, .05)
    raises(LookupError, "14", f)
# a handler that runs past the end of the time: no None, though no signal of the set came
signal.signal(signal.SIGALRM, lambda *a: time.sleep(.3))
signal.setitimer(signal.ITIMER_REAL, .05)
same(type(signal.sigtimedwait([U1], .15)), signal.struct_siginfo)
# a fork inside a handler, while another signal waits for its handler: that one runs in the child too
signal.signal(U2, lambda *a: seen.append("later"))
pid = []
signal.signal(signal.SIGHUP, lambda *a: pid.append(os.fork()))
old = signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGHUP, U2])
seen.clear()
os.kill(os.getpid(), signal.SIGHUP)
os.kill(os.getpid(), U2)
signal.pthread_sigmask(signal.SIG_SETMASK, old - {signal.SIGHUP, U2})
if pid == [0]:
    os._exit(7 if seen == ["later"] else 8)
same((os.waitstatus_to_exitcode(os.waitpid(pid[0], 0)[1]), seen), (7, ["later"]))
signal.pthread_sigmask(signal.SIG_SETMASK, old)
# another thread runs while this one waits
signal.signal(signal.SIGALRM, note)
threading.Timer(.1, os.kill, (os.getpid(), U1)).start()
same(signal.sigwaitinfo({U1}).si_signo, U1)

# signal-sigset-converter
pend = lambda s: signal.pthread_sigmask(signal.SIG_BLOCK, s)
for n in (0, 65, -1, -2):
    raises(ValueError, "signal number %d out of range [1; 64]" % n, pend, [n])
for n in (2**63, -2**63 - 1, 2**100):
    raises(ValueError, "signal number -1 out of range [1; 64]", pend, [n])
raises(TypeError, None, pend, [1.0])
raises(TypeError, None, pend, ["1"])
raises(TypeError, None, pend, 5)
raises(TypeError, None, pend, None)


def broken():
    yield U1
    raise LookupError("items")


signal.pthread_sigmask(signal.SIG_SETMASK, [])
raises(LookupError, "items", pend, broken())
same(pend([]), set())
with warnings.catch_warnings(record=True) as l:
    warnings.simplefilter("always")
    same(signal.pthread_sigmask(signal.SIG_SETMASK, range(1, signal.NSIG)), set())
same([(x.category, str(x.message)) for x in l], [(RuntimeWarning, "invalid signal number %d, please use valid_signals()" % n) for n in (32, 33)])
assert signal.pthread_sigmask(signal.SIG_SETMASK, []) >= {1, U1, 64}
with warnings.catch_warnings():
    warnings.simplefilter("error")
    raises(RuntimeWarning, "invalid signal number 33, please use valid_signals()", pend, [1, 33])
same(pend([True, signal.SIGUSR1, U1]), set())
same(pend([]), {1, U1})
same(pend({U2: None}), {1, U1})
print("ok")
