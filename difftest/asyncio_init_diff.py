"""The start of a module _asyncio: what is imported and read in which order, and what the module holds after it, or after an exception.

    python3 difftest/asyncio_init_diff.py --cases 20000 --seed 1

A second instance of _asyncio is made while sys.modules has fakes for the modules that it imports; the fakes and __import__ note what is
asked, and raise for the names of the case. The members of the state are read with gc.get_referents.
"""

import builtins
import gc
import importlib.util
import sys
import types

import _asyncio

from common import main

NAMES = {"asyncio": [], "asyncio.events": ["_get_event_loop_policy"], "asyncio.base_futures": ["_future_repr"], "asyncio.exceptions": ["InvalidStateError", "CancelledError"],
         "asyncio.base_tasks": ["_task_repr", "_task_get_stack", "_task_print_stack"], "asyncio.coroutines": ["iscoroutine"], "traceback": ["extract_stack"], "weakref": ["WeakSet"]}
ALL = [*NAMES, *(f"{m}.{a}" for m, l in NAMES.items() for a in l), "weakref.WeakSet()"]
SPEC = importlib.util.find_spec("_asyncio")
LOG, BAD = [], []


def note(what, text=None):
    LOG.append(text or what)
    if what in BAD:
        raise ValueError(what)


class Given:
    def __init__(self, tag):
        self.tag = tag

    def __call__(self):
        note(self.tag + "()")
        return Given(self.tag + "()")


class Fake:
    def __init__(self, name):
        self.__dict__["tag"] = name

    def __getattr__(self, a):
        note(f"{self.tag}.{a}")
        return Given(f"{self.tag}.{a}")


def tag(x):
    if isinstance(x, type):
        assert x.__module__ == "_asyncio"
        return "type " + x.__name__
    if type(x) is set:
        assert not x
        return "set"
    if type(x) is tuple:
        assert x == ("context",)
        return "context"
    return x.tag


def gen(rng):
    return {"mod": "asynciofut", "fn": "init", "bad": rng.sample(ALL, rng.choice([0, 1, 1, 1, 2, 3]))}


COUNT = [0]


def run_python(c):
    COUNT[0] += 1
    if COUNT[0] % 100 == 0:
        gc.collect()
    LOG.clear()
    BAD[:] = c["bad"]
    m = importlib.util.module_from_spec(SPEC)
    old, real = {n: sys.modules.get(n) for n in NAMES}, builtins.__import__

    def fake(name, *a):
        note(name, "import " + name)
    try:
        for n in NAMES:
            sys.modules[n] = Fake(n)
        builtins.__import__ = fake
        try:
            r = SPEC.loader.exec_module(m)
        except ValueError as e:
            (r,) = e.args
    finally:
        builtins.__import__ = real
        for n, x in old.items():
            if x is None:
                del sys.modules[n]
            else:
                sys.modules[n] = x
    log = list(LOG)
    assert m.__dict__ is gc.get_referents(m)[-1]
    held = sorted(tag(x) for x in gc.get_referents(m)[:-1])
    return {"ok": [m.__name__, [k for k, v in vars(m).items() if type(v) is types.BuiltinFunctionType], [k for k, v in vars(m).items() if isinstance(v, type) and not k.startswith("__")], log, held, r]}


if __name__ == "__main__":
    import asyncio, traceback, weakref  # noqa: the real ones are there before the fakes
    gc.collect()
    gc.freeze()
    main(gen, run_python)
