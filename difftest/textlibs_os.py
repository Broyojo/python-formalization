"""Differential test of Lib/os.py.

    python3 difftest/textlibs_os.py --cases 20000 --seed 1

As in textlibs_pydoc.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of os.py, so that what is replaced in it does not reach this test."""

import collections
import importlib.util
import os
import types
import warnings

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
    if type(x) is Named:
        return {"m": x.name}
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


class Named:
    """A function of os.py that is replaced and also passed on"""

    def __init__(self, w, name, give=None, exc=None):
        self.name, self.f = name, w.fn(name, give, exc)

    def __call__(self, *a, **k):
        return self.f(*a, **k)


class Fn(Q):
    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, thing, ERR)


class Text(str):
    """A text whose method split is a call"""
    w = None

    def split(self, *a):
        return self.w.call("split", (self, *a), {}, lambda w: w.rng.choice([["/a"], ["/a", "/b"], [""], thing(w)]))


class Split(Q):
    split = Text.split


class Env(Q):
    def get(self, *a):
        return self.w.call("get", (self, *a), {}, paths, [TypeError, TypeError, KeyError])

    def __getitem__(self, k):
        return self.w.call("getitem", (self, k), {}, paths, [TypeError, KeyError])


class Leave(P.Obj):
    """A context whose exit hides no exception"""

    def __init__(self, w):
        super().__init__(w.obj().n)
        self.w = w

    def __enter__(self):
        return self.w.call("__enter__", (self,))

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, None if c is None else c.__name__), {}, lambda w: w.rng.choice([None, False, 0]))


def words(w, t):
    t = Text(t)
    t.w = w
    return t


def paths(w):
    r = w.rng
    return None if r.random() < .5 else Split(w) if r.random() < .6 else words(w, r.choice(["/a:/b", "", "/a"]))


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


# ---- exec*, spawn*
def some_args(w):
    r = w.rng
    return [r.choice(["f", "f", "", None, Q(w), 5]) if r.random() < .5 else "f", *(thing(w) for _ in range(r.randrange(3)))] if r.random() < .9 else []


def argv(w):
    r = w.rng
    return thing(w) if r.random() < .15 else some_args(w) if r.random() < .5 else tuple(some_args(w))


def running(w, f, args, attrs):
    """f, where all that would run something is a call"""
    r = w.rng
    names = {"environ": Env(w), "name": r.choice(["posix", "posix", "posix", "nt", "java"]), "supports_bytes_environ": r.random() < .8 if r.random() < .9 else truth(w), "defpath": words(w, "/bin:/usr/bin"), "pathsep": r.choice([":", ":", ";"]), "P_NOWAIT": r.choice([1, 1, 1, 0, 2, None])}
    gone = r.choice(list(names)) if r.random() < .05 else None
    path = types.SimpleNamespace(dirname=w.fn("path.dirname", lambda w: "" if r.random() < .6 else thing(w)), join=w.fn("path.join", thing))
    is_ = lambda x, c: w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .5) if isinstance(x, (Q, Late)) and c is BYTES else False if c is BYTES else isinstance(x, c)
    BYTES.w = w
    fns = {n: Named(w, n, None, [FileNotFoundError, FileNotFoundError, NotADirectoryError, *ERR]) for n in ("execv", "execve", "execvp", "execvpe", "_execvpe", "_spawnvef", "spawnv", "spawnve", "spawnvp", "spawnvpe") if n != f}
    if f != "get_exec_path":
        fns["get_exec_path"] = w.fn("get_exec_path", lambda w: [r.choice(["/a", "/b", "", None, Q(w)]) for _ in range(r.randrange(5))])
    fns |= {"fsencode": w.fn("fsencode", thing), "fsdecode": w.fn("fsdecode", lambda w: words(w, "/c")), "fork": w.fn("fork", lambda w: r.choice([0, 0, 40, 40, 40, thing(w)])), "_exit": w.fn("_exit"), "waitpid": w.fn("waitpid", lambda w: (thing(w), thing(w))),
            "WIFSTOPPED": w.fn("WIFSTOPPED", lambda w: r.random() < .4 if r.random() < .9 else truth(w)), "waitstatus_to_exitcode": w.fn("waitstatus_to_exitcode")}
    attrs += [["os." + n, val(v)] for n, v in names.items() if n != gone]

    def run():
        with Patch((O, "path", path), (O, "isinstance", is_), (O, "bytes", BYTES), *((O, n, v) for n, v in [*fns.items(), *names.items()]), (warnings, "catch_warnings", w.fn("warnings.catch_warnings", Leave)), (warnings, "simplefilter", w.fn("warnings.simplefilter"))):
            if gone:
                del vars(O)[gone]
            try:
                return args(getattr(O, f))
            finally:
                if gone:
                    vars(O)[gone] = names[gone]
    return run


def passer(f, sig):
    def op(w):
        w.bad = w.rng.choice([0, .1, .4])
        make = {"m": thing, "f": thing, "a": argv, "e": thing}
        first = [make[c](w) for c in sig if c != "l"] + ([thing(w) for _ in range(w.rng.randrange(4))] if sig[-1] == "l" else [])
        attrs = []
        return first, running(w, f, lambda g: g(*first), attrs), attrs
    return op


def op__execvpe(w):
    w.bad = w.rng.choice([.05, .2, .5])
    f, a, attrs = thing(w), argv(w), []
    left, go = given(w, "env", some=lambda w, n: None if w.rng.random() < .3 else thing(w))
    return [f, a], running(w, "_execvpe", lambda g: go(g, f, a), attrs), attrs, [None if x is P.LEFT else [x] for x in left]


def op_get_exec_path(w):
    w.bad = w.rng.choice([0, .05, .2, .4])
    attrs = []
    left, go = given(w, "env", some=lambda w, n: None if w.rng.random() < .3 else Env(w))
    return [], running(w, "get_exec_path", go, attrs), attrs, [None if x is P.LEFT else [x] for x in left]


def op__spawnvef(w):
    r = w.rng
    w.bad = r.choice([0, .05, .2])
    a, attrs = [r.choice([1, 0, 1, 0, True, thing(w)]), thing(w), argv(w), None if r.random() < .5 else thing(w), Fn(w)], []
    return a, running(w, "_spawnvef", lambda g: g(*a), attrs), attrs


PASS = {"execl": "fl", "execle": "fl", "execlp": "fl", "execlpe": "fl", "execvp": "fa", "execvpe": "fae", "spawnv": "mfa", "spawnve": "mfae", "spawnvp": "mfa", "spawnvpe": "mfae", "spawnl": "mfl", "spawnle": "mfl", "spawnlp": "mfl", "spawnlpe": "mfl"}
OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")} | {f: passer(f, sig) for f, sig in PASS.items()}
WEIGHTS = {"makedirs": 6, "renames": 4, "removedirs": 2, "_execvpe": 6, "get_exec_path": 6, "_spawnvef": 6}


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
