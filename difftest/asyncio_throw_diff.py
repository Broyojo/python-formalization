"""throw() of the iterator of an exact _asyncio.Future.

    python3 difftest/asyncio_throw_diff.py --cases 20000 --seed 1

The exception classes K0 to K2 have a metaclass; their __subclasscheck__ and __new__ take the next answer of a script: they may raise, say
yes or no, or give an exception of another class or an int. The log has these calls, the warning, and the end of the future, which only the
iterator holds. The result is the exception with its number, class, arguments and traceback.
"""

import warnings
import weakref

import _asyncio

from common import main

LOG, SUB, NEW, COUNT = [], [], [], [0]


def number(x):
    n = getattr(x, "n", None)
    return "e-" if n is None else f"e{n}"


def text(args):
    return ", ".join(number(a) if isinstance(a, BaseException) else repr(a) for a in args)


def bare(k):
    x = CLS[k]() if k > 2 else Exception.__new__(CLS[k])
    x.n = COUNT[0]
    COUNT[0] += 1
    return x




RAISING = []  # not empty while a raise statement of this file runs: it asks __subclasscheck__ too, which is no part of throw()


class Meta(type):
    def __subclasscheck__(c, d):
        if RAISING:
            return d is c
        LOG.append(f"sub {CLS.index(d)} {CLS.index(c)}")
        s = SUB.pop(0) if SUB else None
        if s and s.startswith("raise"):
            x = bare(int(s[6:]))
            n = x.n
            RAISING.append(1)
            try:
                raise x
            finally:
                RAISING.clear()
        return d is c if s is None else s == "true"


def new(c, *args):
    LOG.append(f"new {CLS.index(c)} ({text(args)})")
    s = NEW.pop(0) if NEW else None
    if s is None:
        x = Exception.__new__(c, *args)
        x.n = COUNT[0]
        COUNT[0] += 1
        return x
    if s == "int":
        return 5
    x = bare(int(s.split()[1]))
    n = x.n
    if s.startswith("raise"):
        RAISING.append(1)
        try:
            raise x
        finally:
            RAISING.clear()
    return x


CLS = [Meta(f"K{i}", (Exception,), {"__new__": new, "__module__": "__main__"}) for i in range(3)]
CLS += [ValueError, TypeError, RecursionError, DeprecationWarning]


def with_tb(x, n):
    """x with a traceback whose first frame has the name code and the number n"""
    RAISING.append(1)
    try:
        raise x
    except BaseException:
        return x.__traceback__
    finally:
        RAISING.clear()


def given():
    n = None
    try:
        raise KeyError
    except KeyError as e:
        return e.__traceback__


GIVEN = given()
LOOP = type("Loop", (), {"get_debug": lambda s: False})()
VALUES = {"7": 7, "1, 2": (1, 2), "": (), "'a'": "a", "[1]": [1], "False": False, "<class 'int'>": int}


def gen(rng):
    inst = lambda: {"k": "inst", "cls": rng.randrange(4), "tb": rng.random() < .5}
    k = lambda: rng.randrange(4)
    r = rng.random()
    typ = {"k": "cls", "cls": rng.choice([0, 0, 1, 2, 3])} if r < .7 else inst() if r < .92 else {"k": "other", "i": rng.randrange(4)}
    value = rng.choice([{"k": "none"}, inst(), inst(), {"k": "obj", "args": rng.choice(list(VALUES))}])
    sub = [rng.choice(["true", "false", f"raise {k()}"]) for _ in range(rng.choice([0, 0, 1, 2, 5]))]
    new = [rng.choice(["int", f"give {k()}", f"raise {k()}"]) for _ in range(rng.choice([0, 0, 1, 2, 5]))]
    if rng.random() < .08:  # around the limit of 32
        sub = [f"raise {rng.randrange(3)}" for _ in range(rng.choice([29, 30, 31, 32, 33, 40]))]
    return {"mod": "asynciofut", "fn": "iterthrow", "n": rng.choice([0, 1, 1, 1, 2, 2, 3, 3, 3, 4, 5]), "typ": typ, "value": value, "tb": rng.choice(["none", "given", "given", "other"]),
            "filter": rng.random() < .1, "sub": sub, "new": new}


def make(j, n):
    if j["k"] == "cls":
        return CLS[j["cls"]]
    if j["k"] == "inst":
        x = bare(j["cls"])
        x.n = n
        if j["tb"]:
            with_tb(x, n)
        return x
    if j["k"] == "none":
        return None
    return VALUES[j["args"]] if "args" in j else [None, 5, int, "ValueError"][j["i"]]


def show(tb):
    return None if tb is None else "given" if tb is GIVEN else f"code {tb.tb_frame.f_locals['n']}"


def run_python(c):
    typ, value = make(c["typ"], 0), make(c["value"], 1)
    args = [typ, value, {"none": None, "given": GIVEN, "other": 5}[c["tb"]], 1, 2][:c["n"]]
    f = _asyncio.Future(loop=LOOP)
    it = iter(f)
    r = weakref.ref(f, lambda r: LOG.append("clear"))
    del f
    COUNT[0], SUB[:], NEW[:] = 10, c["sub"], c["new"]
    LOG.clear()
    with warnings.catch_warnings():
        warnings.simplefilter("error" if c["filter"] else "always")
        warnings.showwarning = lambda m, k, *a: LOG.append("warn")
        try:
            it.throw(*args)
        except BaseException as e:
            x = e
    log = list(LOG)
    assert (r() is None) == ("clear" in log)
    if r() is None:
        try:
            next(it)
        except StopIteration as e:
            assert e.value is None
    else:
        assert next(it) is r()
    return {"ok": [log, number(x), CLS.index(type(x)), text(x.args), show(x.__traceback__.tb_next)]}


if __name__ == "__main__":
    main(gen, run_python)
