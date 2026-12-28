"""The end of a C future or task, and of a module _asyncio: which effects come in which order.

    python3 difftest/asyncio_end_diff.py --cases 20000 --seed 1

The last reference to an exact _asyncio.Future or _asyncio.Task goes. The handler of the loop, that the finalizer calls if there is something to
report, may keep the object and may make one more weak reference; then the reference that it kept goes too. The callbacks of the weak
references note whether the task is in all_tasks() and whether any weak reference is alive. For the module a second instance of _asyncio is
made and freed while this thread and another one have a running loop and a current task.
"""

import gc
import importlib.util
import weakref

import _asyncio

from asyncio_all_diff import Co, Helper
from common import main

gc.disable()  # an object must go when its last reference goes


class Loop:
    def __init__(self):
        self.log, self.weak, self.kept = [], [], []
        self.keep = self.more = False

    def get_debug(self):
        return False

    def call_soon(self, f, *a, context=None):
        self.step = f

    def registered(self):
        return bool(_asyncio.all_tasks(self))

    def ref(self, o, i):
        def gone(r):
            assert r() is None
            self.log.append(f"weak {i} {str(self.registered()).lower()} {str(any(r() is not None for r in self.weak)).lower()}")
        self.weak.append(weakref.ref(o) if i is None else weakref.ref(o, gone))

    def call_exception_handler(self, c):
        o = c.get("task") or c["future"]
        self.log.append(f"handler {str(self.registered()).lower()}")
        if self.more:
            self.ref(o, 99)
        if self.keep:
            self.kept.append(o)


class Field(Co):
    def __init__(self, log, ends=None):
        self.log, self.ends = log, ends

    def send(self, x):
        raise self.__dict__.pop("ends")  # no name of the frame holds it

    def __del__(self):
        self.log.append("fields")


def gen(rng):
    if rng.random() < .1:
        g = lambda: rng.choice([None, 1, 2, 3])
        loops = [g(), g()]
        return {"mod": "asynciofut", "fn": "clear", "loop": loops[0], "loop1": loops[1], "task": loops[0] and g(), "task1": loops[1] and g()}
    task = rng.random() < .6
    n = rng.choice([0, 0, 1, 2, 3, 4])
    how = rng.choice(["pending", "result", "error"])
    # the list of an object has the reference without a callback first, then the newest one first
    weak = list(range(n))[::-1]
    if rng.random() < .4:
        weak.insert(0, None)
    quiet = rng.random() < .3
    return {"mod": "asynciofut", "fn": "end", "task": task, "how": how, "quiet": quiet, "registered": task and how == "pending", "report": not quiet and (how == "error" or task and how == "pending"),
            "weak": weak, "keep": rng.random() < .5, "more": rng.random() < .4}


def run_end(c):
    loop = Loop()
    loop.keep, loop.more = c["keep"], c["more"]
    if c["task"]:
        o = _asyncio.Task(Field(loop.log, StopIteration(1) if c["how"] == "result" else ValueError("x")), loop=loop)
        if c["how"] != "pending":
            _asyncio._set_running_loop(loop)
            loop.step()
            _asyncio._set_running_loop(None)
        elif c["quiet"]:
            o._log_destroy_pending = False
        loop.step = None
    else:
        o = _asyncio.Future(loop=loop)
        field = Field(loop.log)
        if c["how"] == "result":
            o.set_result(field)
        elif c["how"] == "error":
            o.set_exception(ValueError(field))
        else:
            o._asyncio_future_blocking = False
            o.add_done_callback(lambda f, field=field: None)
        del field
    if c["quiet"] and c["how"] == "error":
        o._log_traceback = False
    for i in c["weak"][::-1]:
        if i is not None:
            loop.ref(o, i)
    if None in c["weak"]:
        loop.ref(o, None)
    out = []

    def show(alive):
        n = sum(r() is not None for r in loop.weak)
        out.append([list(loop.log), loop.registered(), n, not alive])
    del o
    show(bool(loop.kept))
    if loop.kept:
        loop.kept.clear()
        show(False)
    loop.weak.clear()
    return out


OBJS = [None, Loop(), Loop(), Loop()]
HELPER = []


def enter(loop, task):
    _asyncio._set_running_loop(OBJS[loop or 0])
    if task:
        _asyncio._enter_task(OBJS[loop], OBJS[task])


def look():
    """The running loop and the current task of this thread, which are taken away"""
    loop = _asyncio._get_running_loop()
    _asyncio._set_running_loop(OBJS[1])
    task = _asyncio._swap_current_task(OBJS[1], None)
    _asyncio._set_running_loop(None)
    return [next((i for i, o in enumerate(OBJS) if o is x and i), None) for x in (loop, task)]


def second():
    """Another module object with a state of its own"""
    s = importlib.util.find_spec("_asyncio")
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    assert m is not _asyncio and m.Task is not _asyncio.Task
    return m


def run_clear(c):
    if not HELPER:
        HELPER.append(Helper())
    m = second()
    r = weakref.ref(m)
    out = []
    HELPER[0].run(lambda: enter(c["loop1"], c["task1"]))
    enter(c["loop"], c["task"])
    del m
    gc.collect()
    assert r() is None
    out += look()
    HELPER[0].run(lambda: out.extend(look()))
    return out


def run_python(c):
    return {"ok": run_clear(c) if c["fn"] == "clear" else run_end(c)}


if __name__ == "__main__":
    from asyncio_creg_diff import OBJS as OTHER
    for i in (1, 2, 3):
        _asyncio._unregister_task(OTHER[i])
    main(gen, run_python)
