"""_asyncio.all_tasks: exact C tasks, tasks of a subclass, and plain objects that were registered as tasks.

    python3 difftest/asyncio_all_diff.py --cases 20000 --seed 1

Tasks are made in this thread, in another one that lives, and in one that has ended; the loop that is asked for runs here or not. done(),
get_loop() (or _loop) and __hash__ of the tasks that are not exactly _asyncio.Task are noted in their order; they answer, or raise, and may
finish an exact task before. The hash of a plain object is its number, so the order of the two sets is that of a set of these numbers.
"""

import asyncio
import collections.abc
import threading

import _asyncio

from asyncio_creg_diff import EAGER, WEAK, Helper
from common import main

W = None  # the current case


class Loop:
    def get_debug(self):
        return False

    def call_soon(self, f, *a, context=None):
        self.last = lambda: f(*a)

    def call_exception_handler(self, c):
        pass


class Co(collections.abc.Coroutine):
    def send(self, x):
        raise StopIteration

    def throw(self, *a):
        raise StopIteration

    def close(self):
        pass

    def __await__(self):
        return self


LOOPS = {10: Loop(), 11: Loop()}
ANS = {"yes": [True], "truthy": [1, "x", [0], 2.5], "falsy": [False, 0, None, "", []]}


class World:
    def __init__(self, c):
        self.c, self.log, self.on, self.finish = c, [], False, {}

    def step(self, name, i):
        if not self.on:
            return i
        self.log.append(name + str(i))
        s = self.c["objs"][i][name]
        if s["fin"] is not None:
            self.finish.pop(s["fin"], lambda: None)()
        if s["r"] is None:
            raise ValueError({"d": 100, "l": 200, "h": 300}[name] + i)
        return s["r"]


class Calls:
    def done(self):
        a = ANS[W.step("d", self.i)]
        return a[self.i % len(a)]

    def __hash__(self):
        W.step("h", self.i)
        return self.i


class Sub(Calls, _asyncio.Task):
    def get_loop(self):
        return LOOPS[W.step("l", self.i)]


class Plain(Calls):
    def __init__(self, i):
        self.i = i

    def get_loop(self):
        return LOOPS[W.step("l", self.i)]


class Old(Calls):
    def __init__(self, i):
        self.i = i

    @property
    def _loop(self):
        return LOOPS[W.step("l", self.i)]


def gen(rng):
    objs, sets = [], {"own": [], "other": [], "dead": []}
    eager, weak = [], []
    n, bad = rng.choice([0, 1, 2, 3, 4, 5, 6, 8]), rng.choice([0, 0, .04, .15])
    kinds = rng.choice([["exact"], ["exact", "sub", "plain", "old"], ["exact", "exact", "exact", "plain"]])
    for i in range(n):
        k, loop = rng.choice(kinds), rng.choice([10, 10, 11])
        o = {"k": k, "loop": loop}
        for name, r in ("d", rng.choice(["yes", "truthy", "falsy", "falsy", "falsy"])), ("l", loop), ("h", 0):
            o[name] = {"r": None if rng.random() < bad else r, "fin": rng.randrange(n) if rng.random() < .3 else None}
        if k in ("exact", "sub"):
            sets[rng.choice(["own", "own", "own", "other", "other", "dead"])].append(i)
        else:
            for s in rng.choice([[eager], [weak], [eager, weak]]):
                s.append(i)
        objs.append(o)
    for o in objs:
        for name in "dlh":
            f = o[name]["fin"]
            if f is not None and objs[f]["k"] != "exact":
                o[name]["fin"] = None
    data = set()  # as the WeakSet and the set are filled
    for i in weak:
        data.add(i)
    eag = set()
    for i in eager:
        eag.add(i)
    return {"mod": "asynciofut", "fn": "call", "objs": objs, **sets, "eager": list(eag), "weak": list(data), "running": rng.choice([None, 10, 10, 11]), "arg": rng.choice([None, 10, 10, 11])}


HELPER = []


def run_python(c):
    global W
    if not HELPER:
        HELPER.append(Helper())
    W = w = World(c)
    made = {}

    def make(ids):
        for i in ids:
            o = c["objs"][i]
            loop = LOOPS[o["loop"]]
            t = (Sub if o["k"] == "sub" else _asyncio.Task)(Co(), loop=loop)
            t._log_destroy_pending = False
            if o["k"] == "sub":
                t.i = i
            made[i] = t

            def finish(step=loop.last, loop=loop):
                old = _asyncio._get_running_loop()
                _asyncio._set_running_loop(loop)
                step()
                _asyncio._set_running_loop(old)
            w.finish[i] = finish
            loop.last = None
    make(c["own"])
    HELPER[0].run(lambda: make(c["other"]))
    if c["dead"]:
        t = threading.Thread(target=make, args=(c["dead"],))
        t.start()
        t.join()
    for i in sorted(set(c["eager"]) | set(c["weak"])):
        p = made[i] = (Old if c["objs"][i]["k"] == "old" else Plain)(i)
        if i in c["eager"]:
            _asyncio._register_eager_task(p)
        if i in c["weak"]:
            _asyncio._register_task(p)
    assert [x.i for x in EAGER] == c["eager"] and [x.i for x in WEAK] == c["weak"]
    _asyncio._set_running_loop(LOOPS.get(c["running"]))
    names = {id(t): i for i, t in made.items()}
    w.on = True
    try:
        arg = LOOPS.get(c["arg"])
        r = asyncio.all_tasks(arg) if arg or len(made) % 2 else asyncio.all_tasks()
        assert type(r) is set
        w.on = False
        r = ["ok", sorted(names[id(t)] for t in r)]
    except ValueError as e:
        r = ["exc", *e.args]
    except RuntimeError as e:
        assert e.args == ("no running event loop",)
        r = ["noloop"]
    finally:
        w.on = False
        _asyncio._set_running_loop(None)
        EAGER.clear()
        WEAK.clear()
    return {"ok": [r, w.log]}


if __name__ == "__main__":
    assert asyncio.all_tasks is _asyncio.all_tasks
    from asyncio_creg_diff import OBJS
    for i in (1, 2, 3):
        _asyncio._unregister_task(OBJS[i])
    main(gen, run_python)
