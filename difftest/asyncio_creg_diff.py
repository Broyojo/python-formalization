"""The running loop, the current task and the register of tasks of Modules/_asynciomodule.c, and the twins of tasks.py for the current task.

    python3 difftest/asyncio_creg_diff.py --cases 20000 --seed 1

Objects by number: 0 is None, 1-3 are tasks (of a subclass of _asyncio.Task), 4-6 plain objects, 7 has a __hash__ that raises, 8 is a list; each
serves as a loop and as a task. A repr and the policy's get_event_loop() take the next script: they make the calls in it and then return or
raise. Two more threads live all the time and have loops and tasks of their own; a thread that has ended registered some of the tasks. After each
call everything is compared: result or exception with its text, the running loop and task of this thread, which tasks are registered, the
WeakSet, the plain set, and the dict of the Python twins.
"""

import asyncio
import gc
import queue
import threading
import weakref
from asyncio import events, tasks

import _asyncio

from common import main

W = None  # the current world


def text(i):
    return "None" if i == 0 else "[]" if i == 8 else W.callout(["repr", i], f"<{i}>", lambda j: j["t"])


class T(_asyncio.Task):
    def __repr__(self):
        return text(self.i)


class Plain:
    def __init__(self, i):
        self.i = i

    def __repr__(self):
        return text(self.i)


class NoHash(Plain):
    def __hash__(self):
        raise ValueError(77)


class TaskLoop:
    def get_debug(self):
        return False

    def call_soon(self, *a, **k):
        pass

    def call_exception_handler(self, c):
        pass


async def nothing():
    pass


LOOP = TaskLoop()
CORO = [nothing() for _ in range(3)]
OBJS = [None] + [T(c, loop=LOOP) for c in CORO] + [Plain(i) for i in (4, 5, 6)] + [NoHash(7), []]
for i in (1, 2, 3):
    OBJS[i].i = i



def private_sets():
    """The WeakSet and the set of the C module: only the garbage collector shows them."""
    probe = Plain(9)
    _asyncio._register_task(probe)
    _asyncio._register_eager_task(probe)
    both = [next(x for x in gc.get_referents(_asyncio) if type(x) is t and probe in x) for t in (weakref.WeakSet, set)]
    _asyncio._unregister_task(probe)
    _asyncio._unregister_eager_task(probe)
    return both


WEAK, EAGER = private_sets()


def index(o):
    return next(i for i, x in enumerate(OBJS) if x is o)


class Helper:
    """A thread that does what it is told."""

    def __init__(self):
        self.todo, self.done = queue.Queue(), queue.Queue()
        threading.Thread(target=self.main, daemon=True).start()

    def main(self):
        while True:
            self.todo.get()()
            self.done.put(None)

    def run(self, f):
        self.todo.put(f)
        self.done.get()


HELPERS = []


def set_thread(loop, task):
    clear_thread()
    if loop is not None:
        _asyncio._set_running_loop(OBJS[loop])
        if task is not None:
            _asyncio._enter_task(OBJS[loop], OBJS[task])


def clear_thread():
    _asyncio._set_running_loop(LOOP)
    _asyncio._swap_current_task(LOOP, None)
    _asyncio._set_running_loop(None)


def act(rng):
    loop, task = rng.choice([4, 4, 4, 5, 5, 6, 0, 1, 8]), rng.choice([1, 1, 2, 2, 3, 0, 5, 8])
    r = rng.random()
    if r < 0.45:
        return [rng.choice(["enter", "enter", "leave", "leave", "swap"]), loop, task]
    if r < 0.55:
        return ["set_loop", loop]
    if r < 0.67:
        return rng.choice([["get_loop"], ["running"], ["event_loop"]])
    if r < 0.76:
        return ["current", loop]
    if r < 0.9:
        return [rng.choice(["reg", "ereg", "unreg", "eunreg"]), rng.randrange(9)]
    return [rng.choice(["py_enter", "py_leave", "py_swap"]), rng.choice([4, 4, 5, 0]), rng.choice([1, 2, 0, 5, 8])]


def script(rng):
    j = {"acts": [act(rng) for _ in range(rng.choice([0, 0, 1, 2]))], "l": rng.choice([4, 5, 0]), "t": rng.choice(["<F>", "", "é x"])}
    if rng.random() < 0.2:
        j["raise"] = rng.randrange(3)
    return j


def gen(rng):
    return {"mod": "asynciofut", "fn": "creg", "scripts": [script(rng) for _ in range(rng.choice([0, 0, 1, 3, 6]))],
            "others": [[l, None if l is None else rng.choice([None, 1, 2, 3, 6])] for l in (rng.choice([None, 4, 5, 6]) for _ in range(2))],
            "elsewhere": rng.sample([1, 2, 3], rng.choice([0, 0, 1, 2])),
            "calls": [["set_loop", rng.choice([4, 4, 5])]] * (rng.random() < 0.85) + [act(rng) for _ in range(rng.randint(1, 10))]}


class World:
    def __init__(self, c):
        self.scripts, self.log = list(c["scripts"]), []

    def callout(self, what, dflt, val):
        self.log.append(what)
        if not self.scripts:
            return dflt
        j = self.scripts.pop(0)
        for a in j["acts"]:
            self.call(a)
        if j.get("raise") is not None:
            raise ValueError(j["raise"])
        return val(j)

    def call(self, a):
        name, *args = a
        f = {"enter": _asyncio._enter_task, "leave": _asyncio._leave_task, "swap": _asyncio._swap_current_task,
             "set_loop": _asyncio._set_running_loop, "get_loop": _asyncio._get_running_loop, "running": _asyncio.get_running_loop,
             "event_loop": _asyncio.get_event_loop, "current": _asyncio.current_task, "reg": _asyncio._register_task,
             "ereg": _asyncio._register_eager_task, "unreg": _asyncio._unregister_task, "eunreg": _asyncio._unregister_eager_task,
             "py_enter": tasks._py_enter_task, "py_leave": tasks._py_leave_task, "py_swap": tasks._py_swap_current_task}[name]
        twin = name.startswith("py_")
        if twin:
            scripts, self.scripts, log, self.log = self.scripts, [], self.log, []  # the texts of the twins are not compared
        try:
            r = f(*[OBJS[i] for i in args])
        except Exception as e:
            r = ["exc", type(e).__name__] if twin else ["exc", *e.args] if type(e) is ValueError else ["exc", type(e).__name__, *e.args]
        else:
            gives = name in ("swap", "get_loop", "running", "event_loop", "current", "py_swap")
            assert gives or r is None
            r = ["ret", index(r) if gives else None]
        if twin:
            self.scripts, self.log = scripts, log
        self.log.append(r)

    def dump(self):
        loop = _asyncio._get_running_loop()
        # the current task is read with _swap_current_task, which needs the running loop
        _asyncio._set_running_loop(LOOP)
        task = _asyncio.current_task(LOOP)
        if task is None:
            try:
                _asyncio._enter_task(LOOP, None)  # refused if None is entered
                _asyncio._leave_task(LOOP, None)
                task = None
            except RuntimeError:
                task = 0
        else:
            task = index(task)
        weak, eager = list(WEAK), list(EAGER)
        WEAK.clear()  # all_tasks() would ask the plain objects for done()
        EAGER.clear()
        _asyncio._set_running_loop(None)  # with LOOP running all_tasks() looks at the list of this thread only
        linked = sorted(index(t) for t in _asyncio.all_tasks(LOOP))
        for t in weak:
            WEAK.add(t)
        EAGER.update(eager)
        _asyncio._set_running_loop(loop)
        log, self.log = self.log, []
        return [None if loop is None else index(loop), task, linked, sorted(index(t) for t in WEAK),
                sorted(index(t) for t in EAGER), sorted([index(l), index(t)] for l, t in tasks._current_tasks.items()), log]


def run_python(c):
    global W
    if not HELPERS:
        HELPERS.extend([Helper(), Helper()])
    W = w = World(c)
    for h, (loop, task) in zip(HELPERS, reversed(c["others"])):
        h.run(lambda: set_thread(loop, task))
    for i in (1, 2, 3):
        _asyncio._unregister_task(OBJS[i])
    if c["elsewhere"]:
        t = threading.Thread(target=lambda: [_asyncio._register_task(OBJS[i]) for i in c["elsewhere"]])
        t.start()
        t.join()
    old = events._event_loop_policy

    class Policy:
        def get_event_loop(self):
            return w.callout(["policy"], OBJS[4], lambda j: OBJS[j["l"]])
    events._event_loop_policy = Policy()
    WEAK.clear()
    EAGER.clear()
    tasks._current_tasks.clear()
    try:
        out = []
        for a in c["calls"]:
            w.call(a)
            out.append(w.dump())
        return {"ok": out}
    finally:
        w.scripts = []
        events._event_loop_policy = old
        clear_thread()


if __name__ == "__main__":
    main(gen, run_python)
