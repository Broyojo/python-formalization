"""Differential test of Lib/os.py.

    python3 difftest/textlibs_os.py --cases 20000 --seed 1

As in textlibs_pydoc.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of os.py, so that what is replaced in it does not reach this test."""

import collections
import importlib.util
import os
import types

import common
import textlibs_pdbout as P
from textlibs_pdbout import Patch, given

SPEC = importlib.util.spec_from_file_location("os_again", os.__file__)
O = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(O)
SEEN = collections.Counter()
base_val = P.val


class Bytes:
    """The class bytes in os.py, as a call"""
    w = None

    def __call__(self, *a):
        return self.w.call("bytes", a, {}, Late)


BYTES = Bytes()


def val(x):
    if x is BYTES:
        return {"m": "bytes"}
    if isinstance(x, (list, tuple)):
        return [val(v) for v in x]
    return base_val(x)


P.val = val


class Q(P.Obj):
    """An object that is asked for its truth and compared by calls"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __bool__(self):
        return self.w.call("bool", (self,), {}, lambda w: w.rng.random() < .7)

    def __eq__(self, other):
        return self.w.call("==", (self, other), {}, truth)

    __hash__ = None


class Late(P.Obj):
    """One that stands on the right side of a comparison"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    __bool__ = Q.__bool__
    __hash__ = None

    def __eq__(self, other):
        return self.w.call("==", (other, self), {}, truth)


def truth(w):
    r = w.rng
    return r.choice([True, False]) if r.random() < .8 else r.choice([None, 0, 1, "", "x", [], [0], Q(w), Q(w)])


NAMES = ["a", "b", "a/b", "a/b/", "/", "/a", "", ".", "a/.", "é/x", "a//b", "..", "\ud800/b"]
ERR = [OSError, FileNotFoundError, FileExistsError, FileExistsError, PermissionError, NotADirectoryError]


class Exists(FileExistsError):
    pass


def thing(w):
    r = w.rng
    return r.choice(NAMES) if r.random() < .6 else r.choice([None, True, False, 0, 1, -7, 10 ** 30, "", [], ["a"], Q(w), Q(w), Q(w)])


def splits(w, limit):
    """What path.split gives: a pair, whose first part is empty in the end"""
    n = [0]

    def split(w):
        n[0] += 1
        r = w.rng
        if n[0] > limit:
            return r.choice([("", "a"), ("", ""), ("a", "")])
        if r.random() < .8:
            return r.choice([("a", "b"), ("a/b", "c"), ("a/b", ""), ("/", "a"), ("a", "."), ("é", "x"), (Q(w), Q(w))])
        return thing(w), thing(w)
    return split


def outside(w):
    r = w.rng
    path = types.SimpleNamespace(split=w.fn("path.split", splits(w, r.choice([1, 3, 8, 20]))), exists=w.fn("path.exists", lambda w: r.random() < .3 if r.random() < .9 else truth(w)), isdir=w.fn("path.isdir", truth))
    BYTES.w = w
    is_ = lambda x, c: w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .5) if isinstance(x, (Q, Late)) else False if c is BYTES else isinstance(x, c)
    return Patch((O, "path", path), (O, "isinstance", is_), (O, "bytes", BYTES), *((O, n, w.fn(n, thing, [*ERR, Exists])) for n in ("mkdir", "rmdir", "rename")))


def curdir(w):
    r = w.rng
    return r.choice([".", ".", ".", ".", ".", "", ":", None, 1, Late(w)])


def dirs(w, f, *args):
    r = w.rng
    w.bad = r.choice([0, .03, .1, .3])
    c = curdir(w)
    gone = r.random() < .03

    def run():
        with outside(w), Patch((O, "curdir", c)):
            if gone:
                del O.curdir
                try:
                    return f()
                finally:
                    O.curdir = c
            return f()
    return args, run, [] if gone else [["os.curdir", val(c)]]


def op_makedirs(w):
    r = w.rng
    a = thing(w)
    left = [None if r.random() < .45 else [g()] for g in (lambda: r.choice([0o700, 0o777, 0, None, 10 ** 30, Q(w)]), lambda: truth(w), lambda: r.choice([None, 0o700, 0, "", Q(w)]))]
    k = {n: v[0] for n, v in zip(("mode", "exist_ok", "parent_mode"), left) if v}
    place = [k.pop("mode")] if "mode" in k and r.random() < .5 else []
    if place and "exist_ok" in k and r.random() < .5:
        place.append(k.pop("exist_ok"))
    args, run, attrs = dirs(w, lambda: O.makedirs(a, *place, **k), a)
    return args, run, attrs, left


def op_removedirs(w):
    a = thing(w)
    return dirs(w, lambda: O.removedirs(a), a)


def op_renames(w):
    a, b = thing(w), thing(w)
    return dirs(w, lambda: O.renames(a, b), a, b)


OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")}
WEIGHTS = {"makedirs": 3, "renames": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, run, attrs, *left = OPS[name](w)
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left[0]] if left else []
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except BaseException as e:
        r = ["exc", type(e).__name__, val(str(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    return {"mod": "textlibs", "fn": "os.run", "op": name, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": [], "_py": [r, w.log, []]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
