"""concurrent.futures.wait and as_completed, KqueueSelector.select, subprocess._args_from_interpreter_flags on actual values.

The futures are real ones. The event of the waiter is a fake: when it is waited for, the futures complete in
the order of the case, until the event is set. The clock and the kqueue are fakes too; the class
KqueueSelector is run from its source, because the system of the tests has no kqueue.
"""
import ast
import builtins
import inspect
import random
import selectors
import subprocess
import threading
import types
from concurrent.futures import _base

from corelibs_values_url import patched

RESULT, EXCEPTION, CANCELLED = range(3)


class Waits(Exception):
    pass


def finish(f, kind):
    if kind == CANCELLED:
        f.cancel()
        f.set_running_or_notify_cancel()
    elif kind == EXCEPTION:
        f.set_exception(ValueError())
    else:
        f.set_result(None)


def future(rng, done, kind):
    """A complete future, or one that is pending, running, or cancelled without the notification"""
    f = _base.Future()
    if done:
        finish(f, kind)
    return f


def outside(wait, clock=None):
    class Event(threading.Event):
        def wait(self, timeout=None):
            return wait(self, timeout)
    return patched(_base, threading=types.SimpleNamespace(**{**vars(threading), "Event": Event}), time=types.SimpleNamespace(monotonic=clock))


def split(rng):
    n = rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5])
    p = rng.choice([0, .2, .5, 1])
    done = [i for i in range(n) if rng.random() < p]
    given = [i for i in range(n) for _ in range(rng.choice([1, 1, 1, 2]))]
    rng.shuffle(given)
    later = [i for i in range(n) if i not in done]
    rng.shuffle(later)
    return done, given, later


def wait_gen(rng):
    done, given, later = split(rng)
    failed = [i for i in done if rng.random() < .3]
    later = later[:rng.randrange(len(later) + 1)] if rng.random() < .4 else later
    mode = rng.choice([_base.FIRST_COMPLETED, _base.FIRST_EXCEPTION, _base.FIRST_EXCEPTION, _base.ALL_COMPLETED]) if rng.random() < .9 else rng.choice(["", "first", "_AS", "é", *["_AS_COMPLETED"] * 6])
    if rng.random() < .1:
        reprs = [rng.choice(["x", "", "é%r", ["ValueError", "S"], ["KeyError", ""]]) for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))]
        mode = reprs if rng.random() < .6 or not reprs else tuple(reprs[:1])
    return [done, failed, given, mode, [(i, rng.choice([RESULT, RESULT, EXCEPTION, CANCELLED])) for i in later], rng.choice([0, 0, 1, 2]), repr(mode)]


class Shown:
    """An object whose repr is a text or raises"""
    def __init__(self, r):
        self.r = r

    def __repr__(self):
        if type(self.r) is str:
            return self.r
        raise getattr(builtins, self.r[0])(self.r[1])


def wait_call(done, failed, given, mode, later, race, _):
    rng = random.Random(repr((done, failed, given, mode, later, race)))
    fs = {i: future(rng, i in done, EXCEPTION if i in failed else rng.choice([RESULT, CANCELLED])) for i in given}
    for i, k in later:  # an open future may be running, or cancelled without the notification
        if k == CANCELLED and rng.random() < .5:
            fs[i].cancel()
        elif k != CANCELLED and rng.random() < .5:
            fs[i].set_running_or_notify_cancel()
    todo = list(later)

    def wait(event, timeout):
        while todo and not event.is_set():
            i, k = todo.pop(0)
            finish(fs[i], k)
        for i, k in todo[:race]:
            finish(fs[i], k)
        return event.is_set()
    if type(mode) is list:  # a tuple of objects with these reprs
        mode = tuple(map(Shown, mode))
    elif type(mode) is tuple:  # one such object
        mode, = map(Shown, mode)
    with outside(wait):
        r = _base.wait([fs[i] for i in given], rng.choice([None, 5]), mode)
    assert type(r) is _base.DoneAndNotDoneFutures and all(not f._waiters for f in fs.values())
    names = {id(f): i for i, f in fs.items()}
    return tuple(sorted(names[id(f)] for f in s) for s in r)


def turns_gen(rng):
    done, given, later = split(rng)
    later = later[:rng.randrange(len(later) + 1)] if rng.random() < .3 else later
    ts = []
    while later or rng.random() < .3:
        k = rng.choice([0, 1, 1, 2, 3])
        ts.append((rng.choice([5, 1, 0, 0, -1]) if rng.random() < .3 else rng.randrange(9), later[:k]))
        later = later[k:]
    return [done, given, rng.random() < .6, ts]


def turns_call(done, given, timed, ts):
    rng = random.Random(repr((done, given, timed, ts)))
    kind = lambda: rng.choice([RESULT, EXCEPTION, CANCELLED])
    fs = {i: future(rng, i in done, kind()) for i in given}
    k, first = 0, True

    def clock():
        nonlocal first
        if first:
            first = False
            return 0
        if k == len(ts):
            raise Waits
        return 100 - ts[k][0]

    def wait(event, timeout):
        nonlocal k
        if k == len(ts):
            raise Waits
        assert timeout == (ts[k][0] if timed else None)
        for i in ts[k][1]:
            finish(fs[i], kind())
        k += 1
    names, out, end = {id(f): i for i, f in fs.items()}, [], None
    with outside(wait, clock):
        try:
            for f in _base.as_completed([fs[i] for i in given], 100 if timed else None):
                out.append(names[id(f)])
        except TimeoutError as e:
            end, = e.args
        except Waits:
            end = "waits"
    n = sum(i in done for i in out)
    return sorted(out[:n]) + out[n:], end


# KqueueSelector: the class from the source

FAKE = types.SimpleNamespace(KQ_FILTER_READ=-1, KQ_FILTER_WRITE=-2, KQ_EV_ADD=1, KQ_EV_DELETE=2, kevent=lambda *a: a, kqueue=None)
node, = (n for n in ast.walk(ast.parse(inspect.getsource(selectors))) if isinstance(n, ast.ClassDef) and n.name == "KqueueSelector")
space = {**vars(selectors), "select": FAKE}
exec(compile(ast.Module([node], []), "selectors", "exec"), space)


def kq_gen(rng):
    fds = rng.sample(range(8), rng.choice([0, 1, 2, 3, 4]))
    keys = [(f, rng.randrange(1, 4)) for f in fds]
    n = sum(m.bit_count() for _, m in keys) if rng.random() < .8 else rng.randrange(4)
    return [keys, n, rng.choice([None, 0, 5, -1, -7]), None if rng.random() < .1 else [(rng.choice(fds) if fds and rng.random() < .8 else rng.randrange(9), rng.choice([-1, -1, -2, -2, -3])) for _ in range(rng.randrange(5))]]


def kq_call(keys, n, timeout, events):
    asked = []

    def control(changes, max_ev, t=None):
        if changes is not None:
            return []
        asked.append((max_ev, t))
        if events is None:
            raise InterruptedError
        return [types.SimpleNamespace(ident=f, filter=k) for f, k in events]
    FAKE.kqueue = lambda: types.SimpleNamespace(control=control, close=lambda: None)
    s = space["KqueueSelector"]()
    for f, m in keys:
        s.register(f, m, data=f)
    s._max_events = n
    r = s.select(timeout) if timeout is not None or len(keys) % 2 else s.select()
    assert all(k is s._fd_to_key[k.fd] for k, _ in r)
    (max_ev, t), = asked
    return max_ev, t, [(k.fd, m) for k, m in r]


# _args_from_interpreter_flags

FLAGS = "optimize debug dont_write_bytecode no_site verbose bytes_warning quiet isolated ignore_environment no_user_site safe_path dev_mode".split()


def flags_gen(rng):
    p = rng.choice([.2, .5])
    f = [rng.choice([1, 1, 2, 3]) if rng.random() < p else 0 for _ in range(7)] + [rng.random() < p for _ in range(5)]
    w = [rng.choice(["default", "error", "ignore::é", "", "error::BytesWarning", "default::BytesWarning"]) for _ in range(rng.randrange(4))]
    if rng.random() < .85:
        w += ["default"] * f[11] + [["error" if f[5] > 1 else "default"][0] + "::BytesWarning"] * (f[5] > 0)
    rng.shuffle(w)
    names = rng.sample(["dev", "utf8", "importtime", "a", "é", "", "a=b", "A", "tracemalloc"], rng.randrange(5))
    return [f, w, [(k, rng.choice([True, True, "1", "", "x=y", "é"])) for k in names]]


def flags_call(f, w, x):
    before = list(w)
    with patched(subprocess, sys=types.SimpleNamespace(flags=types.SimpleNamespace(**dict(zip(FLAGS, f))), warnoptions=w, _xoptions=dict(x))):
        try:
            return subprocess._args_from_interpreter_flags()
        finally:
            assert w == before


FNS = {
    "futures.wait": (wait_gen, wait_call),
    "futures.as_completed": (turns_gen, turns_call),
    "KqueueSelector.select": (kq_gen, kq_call),
    "_args_from_interpreter_flags": (flags_gen, flags_call),
}
