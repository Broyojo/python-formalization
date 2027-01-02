"""What the entries thread-start, thread-names and thread-module-itself say, on python3 itself."""

import _interpreters
import _thread
import subprocess
import sys
import threading
import time


def same(a, b):
    assert a == b, (a, b)


def raises(e, t, f, *a, **k):
    try:
        r = f(*a, **k)
    except BaseException as x:
        assert type(x) is e and (t is None or str(x) == t), (type(x), str(x), e, t)
        return x
    raise AssertionError(("no exception", r))


def script(code, **k):
    return subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, timeout=60, **k)


start, join = _thread.start_new_thread, _thread.start_joinable_thread
events = []
refuse = [None]


def hook(event, args):
    if event.startswith("_thread."):
        events.append((event, args))
        if refuse[0]:
            raise refuse[0]


sys.addaudithook(hook)


def nothing(*a, **k):
    pass


def settle(n=0):
    for _ in range(2000):
        if _thread._count() == n:
            return
        time.sleep(.001)
    raise AssertionError(_thread._count())


# start_new_thread(): the arguments, in this order
for n, a in ((0, ()), (1, (nothing,))):
    raises(TypeError, "start_new_thread expected at least 2 arguments, got %d" % n, start, *a)
raises(TypeError, "start_new_thread expected at most 3 arguments, got 4", start, nothing, (), {}, 1)
raises(TypeError, "first arg must be callable", start, 1, [], 1)
raises(TypeError, "2nd arg must be a tuple", start, nothing, [], 1)
for x in (None, [], 1, ()):
    raises(TypeError, "optional 3rd arg must be a dictionary", start, nothing, (), x)
raises(TypeError, None, start, nothing, args=())
same(events, [])
refuse[0] = KeyError("no")
raises(KeyError, "'no'", start, nothing, ())
raises(KeyError, "'no'", join, nothing)
refuse[0] = None
same(events, [("_thread.start_new_thread", (nothing, (), None)), ("_thread.start_joinable_thread", (nothing, 1, None))])
events.clear()


class T(tuple):
    pass


class D(dict):
    pass


got, gate = [], _thread.allocate_lock()
gate.acquire()
before = _thread._count()
ident = start(lambda *a, **k: (got.append((a, k, _thread.get_ident(), _thread._count())), gate.release()), T((1, 2)), D(x=3))
gate.acquire()
settle(before)
same(got, [((1, 2), {"x": 3}, ident, before + 1)])
same(events[0][1][1:], ((1, 2), {"x": 3}))
# its result is dropped; an exception is reported, but for SystemExit and its subclasses
seen = []
sys.unraisablehook = lambda u: seen.append((u.exc_type, str(u.exc_value), u.err_msg, u.object))


class Exit(SystemExit):
    pass


def boom(e):
    raise e


for e in (SystemExit(3), Exit(), ValueError("v"), KeyboardInterrupt(), GeneratorExit()):
    start(boom, (e,))
    time.sleep(.01)
    settle(before)
time.sleep(.05)
same([x[0] for x in seen], [ValueError, KeyboardInterrupt, GeneratorExit])
same(seen[0], (ValueError, "v", "Exception ignored in thread started by %r" % boom, None))
sys.unraisablehook = sys.__unraisablehook__
# start_joinable_thread()
raises(TypeError, None, join)
raises(TypeError, None, join, nothing, None, True, 1)
raises(TypeError, None, join, nothing, x=1)
raises(TypeError, "thread function must be callable", join, 1, 1)
for h in (1, (), _thread.allocate_lock()):
    raises(TypeError, "'handle' must be a _ThreadHandle", join, nothing, h)
events.clear()
h = join(nothing)
same(events, [("_thread.start_joinable_thread", (nothing, 1, None))])
same(type(h), _thread._ThreadHandle)
same(h.join(), None)
same(h.is_done(), True)
h = _thread._ThreadHandle()
same(join(function=nothing, handle=h, daemon=[1]) is h, True)
same(events[-1][1], (nothing, 1, h))
h.join()
raises(RuntimeError, "thread already started", join, nothing, h)
same(h.is_done(), True)
same(events[-1][1], (nothing, 1, h))
h = join(nothing, None, False)
same(events[-1][1], (nothing, 0, None))
h.join()


class B:
    def __bool__(self):
        raise LookupError("b")


raises(LookupError, "b", join, nothing, daemon=B())
settle(before)
# a start that the system refuses: a stack larger than the address space
old = _thread.stack_size(2**46)
h = _thread._ThreadHandle()
n = before
raises(RuntimeError, "can't start new thread", start, nothing, ())
raises(RuntimeError, "can't start new thread", join, nothing, h, False)
raises(RuntimeError, "can't start new thread", join, nothing)
same((h.is_done(), h.join(), h.ident), (True, None, 0))
_thread.stack_size(old)
raises(RuntimeError, "thread already started", join, nothing, h)
same(_thread._count(), n)
same(_thread._shutdown(), None)
# an interpreter without threads; one where only daemon threads are not allowed still has start_new_thread()
i = _interpreters.create("isolated")
c = _interpreters.new_config("isolated", allow_threads=False)
for config, t in ((c, "RuntimeError: thread is not supported for isolated subinterpreters"), ("isolated", "fine")):
    i = _interpreters.create(config)
    e = _interpreters.exec(i, "import _thread\ntry: _thread.start_new_thread(int, ())\nexcept Exception as e: r = type(e).__name__ + ': ' + str(e)\nelse: r = 'fine'\nassert r == %r, r\nimport time; time.sleep(.1)" % t)
    same(e, None)
    _interpreters.destroy(i)
# at the end of the interpreter
r = script("import _thread\nclass A:\n  def __del__(s, t=_thread):\n    for f in (lambda: t.start_new_thread(int, ()), lambda: t.start_joinable_thread(int)):\n      try: f()\n      except BaseException as e: print(type(e).__name__, e)\na = A()")
same(r.stdout, "PythonFinalizationError can't create new thread at interpreter shutdown\n" * 2)
# the shutdown waits for the threads that are no daemons, also for those that are started meanwhile
r = script("import _thread, time\ndef f(n):\n  def g():\n    time.sleep(.05); print(n, flush=True)\n    if n: _thread.start_joinable_thread(f(n - 1), daemon=False)\n  return g\n_thread.start_joinable_thread(f(2), daemon=False)\n_thread.start_joinable_thread(lambda: (time.sleep(30), print('no')), daemon=True)\n_thread._shutdown(); print('end')")
same(r.stdout, "2\n1\n0\nend\n")
r = script("import _thread, signal, time\nsignal.signal(signal.SIGALRM, lambda *a: 1 / 0)\n_thread.start_joinable_thread(lambda: time.sleep(.5), daemon=False)\nsignal.setitimer(signal.ITIMER_REAL, .1)\ntry: _thread._shutdown()\nexcept ZeroDivisionError as e: print(e)\nprint(_thread._shutdown())")
same(r.stdout, "division by zero\nNone\n")
# a thread that is no daemon does not wait for itself
r = script("import _thread\n_thread.start_joinable_thread(lambda: print(_thread._shutdown(), flush=True), daemon=False)\n_thread._shutdown()")
same(r.stdout, "None\n")
raises(TypeError, None, _thread._shutdown, 1)
# _make_thread_handle()
make = _thread._make_thread_handle
for x in (1.0, None, "1"):
    raises(TypeError, "ident must be an integer", make, x)
raises(OverflowError, "can't convert negative int to unsigned", make, -1)
raises(OverflowError, "int too big to convert", make, 2**64)
for x in (0, 1, True, 2**64 - 1):
    h = make(x)
    same((h.ident, h.is_done(), type(h)), (int(x), False, _thread._ThreadHandle))
    h._set_done()


# the names, in a thread of their own
def names():
    for x, y in (("", ""), ("abc", "abc"), ("a" * 15, "a" * 15), ("a" * 16, "a" * 15), ("a" * 14 + "\xe9", "a" * 14 + "\udcc3"), ("a" * 13 + "\xe9", "a" * 13 + "\xe9"), ("a\0b", "a"), ("\0", ""), ("\ud800x", "?x"), ("\u20ac" * 6, "\u20ac" * 5)):
        same(_thread.set_name(x), None)
        same(_thread._get_name(), y)
    same(_thread.set_name(name="k"), None)
    for x in (b"a", None, 1):
        raises(TypeError, None, _thread.set_name, x)
    same(_thread._get_name(), "k")
    done.append(1)


done = []
same(sys.getfilesystemencoding(), "utf-8")
_thread.start_joinable_thread(names).join()
same(done, [1])
r = script("import _thread\n_thread.set_name('a\\xe9'); print(ascii(_thread._get_name()))", env={"LC_ALL": "C", "PYTHONUTF8": "0", "PYTHONCOERCECLOCALE": "0"})
same(r.stdout in ("'a?'\n", "'a\\xe9'\n"), True)
# the module
same((_thread.TIMEOUT_MAX, type(_thread.TIMEOUT_MAX), _thread._NAME_MAXLEN), (9223372036.0, float, 15))
same(_thread.error is RuntimeError and _thread.LockType is _thread.lock, True)
for n in ("_ThreadHandle", "lock", "RLock", "_local", "_ExceptHookArgs"):
    same((getattr(_thread, n).__name__, getattr(_thread, n).__module__), (n, "_thread"))
same(hasattr(_thread, "_localdummy"), False)
same(threading.TIMEOUT_MAX, _thread.TIMEOUT_MAX)
print("ok")
