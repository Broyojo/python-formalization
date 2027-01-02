"""What the entries thread-local-* say, on python3 itself, with threads and subclasses."""

import _thread
import gc
import threading
import weakref

Local = _thread._local


def same(a, b):
    assert a == b, (a, b)


def raises(e, t, f, *a, **k):
    try:
        f(*a, **k)
    except e as x:
        same((type(x), str(x)), (e, t))
    else:
        raise AssertionError(t)


def elsewhere(f, *a):
    out = []

    def go():
        try:
            out.append(f(*a))
        except BaseException as e:
            out.append((type(e).__name__, str(e)))

    t = threading.Thread(target=go)
    t.start()
    t.join()
    return out[0]


assert threading.local is Local
# arguments need an __init__()
no = "Initialization arguments are not supported"
raises(TypeError, no, Local, 1)
raises(TypeError, no, Local, a=1)
raises(TypeError, no, type("Plain", (Local,), {}), 1)
Local(*(), **{})

# each thread has a dict of its own
l = Local()
l.x = 1
same((l.x, l.__dict__, l.__dict__ is l.__dict__), (1, {"x": 1}, True))
same(elsewhere(lambda: dict(l.__dict__)), {})
same(elsewhere(lambda: l.x), ("AttributeError", "'_thread._local' object has no attribute 'x'"))
same(elsewhere(lambda: (setattr(l, "x", 2), l.x)[1]), 2)
same(l.x, 1)
l.__dict__["y"] = 3
same((l.y, type(l) is l.__class__), (3, True))
del l.x
raises(AttributeError, "'_thread._local' object has no attribute 'x'", getattr, l, "x")
raises(AttributeError, "'_thread._local' object has no attribute 'x'", delattr, l, "x")
for v in {}, 5:
    raises(AttributeError, "'_thread._local' object attribute '__dict__' is read-only", setattr, l, "__dict__", v)
raises(AttributeError, "'_thread._local' object attribute '__dict__' is read-only", delattr, l, "__dict__")


class Str(str):
    def __eq__(self, o):
        raise KeyError(o)

    __hash__ = str.__hash__

    def __repr__(self):
        raise ValueError("r")


raises(KeyError, "'__dict__'", getattr, l, Str("q"))
raises(KeyError, "'__dict__'", setattr, l, Str("q"), 1)
Str.__eq__ = lambda a, b: True
raises(ValueError, "r", setattr, l, Str("q"), 1)
same(getattr(l, Str("q")), {"y": 3})
# the type itself looks into the dict first, a subclass does the generic search
l.__dict__["__class__"] = 7
same(l.__class__, 7)


class Sub(Local):
    calls = []
    fails = False

    def __init__(self, *a, **k):
        self.calls.append((a, k))
        self.a = a
        if self.fails:
            raise OSError("init")


s = Sub(1, 2, k=3)
same((s.calls, s.a), ([((1, 2), {"k": 3})], (1, 2)))
s.a = 5
s.__dict__["__class__"] = 7
assert s.__class__ is Sub
# __init__() runs once in each thread, with the same arguments, at the first use
same(elsewhere(lambda: (s.a, s.a, len(s.calls))), ((1, 2), (1, 2), 2))
same(s.calls[1], ((1, 2), {"k": 3}))
# after a failure it runs again
Sub.fails = True


def twice():
    for _ in range(2):
        raises(OSError, "init", getattr, s, "a")
        raises(OSError, "init", setattr, s, "b", 1)
    Sub.fails = False
    return s.a, len(s.calls)


same(elsewhere(twice), ((1, 2), 7))
same(s.a, 5)


# the dict goes away with its thread, and with the object
class Value:
    pass


dead = []
go, on = threading.Event(), threading.Event()


def keep():
    v = Value()
    l.v = v
    dead.append(weakref.ref(v))
    del v
    on.set()
    go.wait()


t = threading.Thread(target=keep)
t.start()
on.wait()
same(dead[0]() is None, False)
go.set()
t.join()
same(dead[0](), None)
m = Local()
m.v = Value()
seen = []
refs = [weakref.ref(m, seen.append), weakref.ref(m.v)]
del m
same(([r() for r in refs], len(seen)), ([None, None], 1))
m = Local()
m.me, r = m, weakref.ref(m)
del m
gc.collect()
same(r(), None)
print("the locals are checked")
