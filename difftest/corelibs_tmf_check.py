"""What the entries thread-module-* and thread-excepthook say, on python3 itself."""

import _thread
import io
import signal
import sys
import threading
import types


def same(a, b):
    assert a == b, (a, b)


def raises(e, t, f, *a):
    try:
        f(*a)
    except e as x:
        same((type(x), str(x)), (e, t))
    else:
        raise AssertionError(t)


same((_thread.daemon_threads_allowed(), _thread._is_main_interpreter()), (True, True))
same(_thread._get_main_thread_ident(), threading.main_thread().ident)
same((_thread.get_ident(), _thread.get_native_id()), (threading.main_thread().ident, threading.main_thread().native_id))
for f in _thread.exit, _thread.exit_thread:
    try:
        f()
    except SystemExit as e:
        same((e.args, e.code), ((), None))
    else:
        raise AssertionError
a, b = _thread.allocate_lock(), _thread.allocate()
same((type(a), a.locked(), a is b), (_thread.lock, False, False))

# _count() without the main thread
go = threading.Event()
n = _thread._count()
ts = [threading.Thread(target=go.wait) for _ in range(3)]
for t in ts:
    t.start()
same(_thread._count(), n + 3)
go.set()
for t in ts:
    t.join()
same(_thread._count(), n)

# interrupt_main()
got = []
old = [signal.signal(s, lambda s, f: got.append(s)) for s in (signal.SIGINT, signal.SIGTERM)]
_thread.interrupt_main()
_thread.interrupt_main(15)
_thread.interrupt_main(signal.SIGINT)
for _ in range(10):
    pass
same(set(got), {2, 15})
for s, h in zip((signal.SIGINT, signal.SIGTERM), old):
    signal.signal(s, h)
for s in 0, -1, 65, 2**31 - 1:
    raises(ValueError, "signal number out of range", _thread.interrupt_main, s)
raises(OverflowError, "signed integer is greater than maximum", _thread.interrupt_main, 2**31)
raises(TypeError, "'NoneType' object cannot be interpreted as an integer", _thread.interrupt_main, None)

# stack_size()
same(_thread.stack_size(), 0)
for n in 1, 53247, -1, -2**63:
    raises(ValueError, "size must be at least 53248 bytes", _thread.stack_size, n)
same([_thread.stack_size(n) for n in (53248, 1 << 20, 0, 0)], [0, 53248, 1 << 20, 0])
same([_thread.stack_size(1 << 20), _thread.stack_size(), _thread.stack_size()], [0, 1 << 20, 0])


# excepthook()
class T:
    def __str__(self):
        return "<T>"


def hook(t, e, thread, err, file=None):
    sys.stderr, keep = err, sys.stderr
    try:
        return _thread._excepthook(_thread._ExceptHookArgs((t, e, None, thread)))
    finally:
        sys.stderr = keep


def text(*a, **k):
    f = io.StringIO()
    same(hook(*a, f, **k), None)
    return f.getvalue()


e = KeyError("k")
me = _thread.get_ident()
named = types.SimpleNamespace(name=T())
same(text(KeyError, e, named), "Exception in thread <T>:\nKeyError: 'k'\n")
for thread in None, types.SimpleNamespace():
    same(text(KeyError, e, thread), "Exception in thread %d:\nKeyError: 'k'\n" % me)
same(text(KeyError, e, types.SimpleNamespace(name=None)), "Exception in thread None:\nKeyError: 'k'\n")
same(text(SystemExit, SystemExit(1), named), "")
raises(TypeError, "_thread.excepthook argument type must be ExceptHookArgs", _thread._excepthook, (KeyError, e, None, None))
f = io.StringIO()
same(hook(KeyError, e, types.SimpleNamespace(name="n", _stderr=f), None), None)
# the display itself goes to sys.__stderr__ here: _PyErr_Display() does not pass its file to the traceback module
same(f.getvalue(), "Exception in thread n:\n")
same((hook(KeyError, e, None, None), hook(KeyError, e, types.SimpleNamespace(_stderr=None), None)), (None, None))
raises(AttributeError, "'types.SimpleNamespace' object has no attribute '_stderr'", hook, KeyError, e, named, None)


class Bad:
    @property
    def name(self):
        raise OSError("name")


class File(io.StringIO):
    fails = ""

    def write(self, s):
        if self.fails == s:
            raise OSError(s)
        return super().write(s)

    def flush(self):
        if self.fails == "flush":
            raise OSError("flush")


raises(OSError, "name", hook, KeyError, e, Bad(), io.StringIO())


class Without:
    @property
    def name(self):
        raise AttributeError("lost")


same(text(KeyError, e, Without()), "Exception in thread %d:\nKeyError: 'k'\n" % me)
for s in "Exception in thread ", "n", ":\n", "flush":
    f = File()
    f.fails = s
    raises(OSError, s, hook, KeyError, e, types.SimpleNamespace(name="n"), f)
del sys.stderr
same(_thread._excepthook(_thread._ExceptHookArgs((KeyError, e, None, None))), None)
sys.stderr = sys.__stderr__
print("the module is checked")
