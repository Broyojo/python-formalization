"""Differential test of Lib/os.py.

    python3 difftest/textlibs_os.py --cases 20000 --seed 1

As in textlibs_pydoc.py: the real function runs with each call of the outside replaced by one that writes down its name and arguments, gives or raises something made at random, and now and then changes an attribute. The functions are those of a second copy of os.py, so that what is replaced in it does not reach this test."""

import collections
import io
import importlib.util
import os
import subprocess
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


class Stop2(StopIteration):
    pass


P.EXC = [*P.EXC, StopIteration, StopIteration, Stop2]
CLASSES = {}  # classes that are known by a number


class Tup(tuple):
    """A tuple where the difference to a list is seen"""

    def __getitem__(self, i):
        x = super().__getitem__(i)
        return Tup(x) if type(i) is slice else x


Tup.__name__ = "tuple"



class Bytes:
    """The class bytes in os.py, as a call"""
    w = None

    def __call__(self, *a):
        return self.w.call("bytes", a, {}, Late)


BYTES = Bytes()
SELVES = (O._Environ, O._wrap_close)


def val(x):
    if isinstance(x, P.Obj) and isinstance(x, tuple):
        return {"o": x.n}
    if type(x) is Named:
        return {"m": x.name}
    if isinstance(x, SELVES):
        return {"m": "self"}
    if x is O._walk_symlinks_as_files:
        return {"m": "os._walk_symlinks_as_files"}
    if x is NotImplemented:
        return {"m": "NotImplemented"}
    if x is BYTES:
        return {"m": "bytes"}
    if x is str or type(x) is Str:
        return {"m": "str"}
    if isinstance(x, type) and x in CLASSES:
        return {"o": CLASSES[x]}
    if type(x) is Tup:
        return [{"m": "tuple"}, *(val(v) for v in x)]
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
    return r.choice([True, False]) if r.random() < .8 else r.choice([None, 0, 1, "", "x", [], [0], Tup(()), Tup((0,)), b"", Q(w), Q(w)])


NAMES = ["a", "b", "a/b", "a/b/", "/", "/a", "", ".", "a/.", "é/x", "a//b", "..", "\ud800/b"]
ERR = [OSError, FileNotFoundError, FileExistsError, FileExistsError, PermissionError, NotADirectoryError, StopIteration]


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


# ---- walk, fwalk
class Way2(Q):
    """A path that is no text: bytes, or whatever fspath and join give"""

    def __getitem__(self, i):
        assert i == slice(None, 0)
        return self.w.call("[:0]", (self,), {}, spot)

    def __add__(self, other):
        return self.w.call("+", (self, other), {}, placed, ERR)

    def __radd__(self, other):
        return self.w.call("+", (other, self), {}, placed, ERR)


class Row(Way2, tuple):
    """A path of a subclass of tuple, such as a namedtuple"""

    def __new__(cls, w, *a):
        return tuple.__new__(cls, a)

    def __init__(self, w, *a):
        super().__init__(w)


def placed(w):
    """What + or .path gives, which need not be a path"""
    r = w.rng
    return spot(w) if r.random() < .94 else Row(w, "a", 1) if r.random() < .5 else r.choice([Tup(["a"]), Tup(), Tup(["a", [], []])])


def spot(w):
    r = w.rng
    return r.choice(["a", "a/", "/", "", "é/x", "a/b", "\ud800"]) if r.random() < .8 else Way2(w)


def entry_name(w):
    r = w.rng
    return r.choice(["a", "b", "c", "é", "d.py", "__pycache__"]) if r.random() < .93 else r.choice([None, 1, True, "", [], ["a"], Tup(["a"]), {}, Way2(w), Way2(w)])


class Entry(Q):
    """What scandir has for a name; it may answer in another spot the next time"""

    def is_dir(self, **k):
        return self.w.call("is_dir", (self,), k, lambda w: w.rng.random() < .55 if w.rng.random() < .9 else truth(w), ERR)

    def is_junction(self):
        return self.w.call("is_junction", (self,), {}, truth, ERR)

    def is_symlink(self):
        return self.w.call("is_symlink", (self,), {}, lambda w: w.rng.random() < .3 if w.rng.random() < .9 else truth(w), ERR)

    def stat(self, **k):
        return self.w.call("entry.stat", (self,), k, Stat, ERR)

    name = property(lambda self: self.w.call(".name", (self,), {}, entry_name))
    path = property(lambda self: self.w.call(".path", (self,), {}, placed))


class Stat(Q):
    st_mode = property(lambda self: self.w.call(".st_mode", (self,), {}, lambda w: w.rng.choice([0o40755, 0o100644, None])))


class Entries(Q):
    """What scandir gives: a context and an iterable, whose iterator is another object"""
    fd = None

    def __enter__(self):
        return self.w.call("__enter__", (self,), {}, self.again)

    def __exit__(self, c, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0]))

    def again(self, w):
        x = type(self)(w)
        x.fd, x.left = self.fd, self.left
        return x

    def __iter__(self):
        return self.w.call("iter", (self,), {}, self.again)

    def __next__(self):
        w = self.w
        try:
            if self.left:
                self.left -= 1
                return w.call("next", (self,), {}, Entry, ERR)
            w.log.append(["next", [val(self)], []])
            w.script.append(["exc", [[k.__name__ for k in StopIteration.__mro__], ""], []])
            raise StopIteration
        except StopIteration:
            if self.fd is not None:
                w.fresh[id(self.fd)] = self.fd, w.number(), w.number()
            raise


class Call(Q):
    def __init__(self, w, give):
        super().__init__(w)
        self.give = give

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, self.give, ERR)


class Places:
    """os.path: its functions are asked for by calls, and are called by calls"""

    def __init__(self, w):
        self.w = w

    islink = property(lambda s: s.w.call("path.islink", (), {}, lambda w: Call(w, lambda w: w.rng.random() < .3 if w.rng.random() < .9 else truth(w))))
    join = property(lambda s: s.w.call("path.join", (), {}, lambda w: Call(w, spot)))
    samestat = property(lambda s: s.w.call("path.samestat", (), {}, lambda w: Call(w, lambda w: w.rng.random() < .9 if w.rng.random() < .9 else truth(w))))


class Known:
    """The lists that are known by a number"""

    def __init__(self, w):
        object.__setattr__(self, "all", {})
        object.__setattr__(self, "w", w)

    def __setattr__(self, n, v):
        self.all[n][:] = v


def tree(w):
    """The outside of walk and fwalk; w.known are the lists that the caller has got"""
    r = w.rng
    w.bad = r.choice([0, 0, 0, .01, .03, .1])
    w.known, w.fresh, w.scans, w.fds = Known(w), {}, 0, 50
    w.limit = r.choice([2, 5, 12, 25])

    def number():
        w.bad, old = 0, w.bad
        w.sets, sets = (), w.sets
        try:
            return w.call("new list", (), {}, lambda w: w.obj()).n
        finally:
            w.bad, w.sets = old, sets
    w.number = number

    def scan(top):
        def give(w):
            x = Entries(w)
            w.scans += 1
            x.left = r.randrange(5) if w.scans < w.limit else 0
            x.fd = top if w.descriptors else None
            return x
        return w.call("scandir", (top,), {}, give, ERR)

    def opened(w):
        w.fds += 1
        return w.fds if r.random() < .9 else w.obj()

    def fspath(top):
        v = w.call("fspath", (top,), {}, spot)
        if w.descriptors:
            w.number()
        return v
    BYTES.w = w
    def is_(x, c):
        """Always a bool. An object of a subclass of tuple is a tuple; another one says so now and then, as by its __class__."""
        if isinstance(x, P.Obj) and c in (BYTES, tuple):
            return w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .5 if c is BYTES else type(x) is Row or w.rng.random() < .05)
        return c is not BYTES and isinstance(x, c)
    a, b = r.choice([(0, 2048), (0, 2048), (4, 1), (3, 6), (2 ** 70, 1)])
    return [["os.O_RDONLY", val(a)], ["os.O_NONBLOCK", val(b)]], Patch(
        (O, "path", Places(w)), (O, "fspath", fspath), (O, "scandir", scan), (O, "sys", types.SimpleNamespace(audit=w.fn("sys.audit"))), (O, "isinstance", is_), (O, "bytes", BYTES),
        (O, "stat", w.fn("stat", Stat, ERR)), (O, "open", w.fn("open", opened, ERR)), (O, "close", w.fn("close", None, ERR)), (O, "fsencode", w.fn("fsencode", Way2)), (O, "O_RDONLY", a), (O, "O_NONBLOCK", b),
        (O, "st", types.SimpleNamespace(S_ISDIR=w.fn("st.S_ISDIR", lambda w: w.rng.random() < .9 if w.rng.random() < .9 else truth(w)))))


def given_out(w, t):
    """A tuple of walk or fwalk, with the numbers of its lists"""
    n = w.fresh[id(t[3])][1:] if len(t) == 4 else (w.number(), w.number())
    w.known.all.update(zip(map(str, n), t[1:3]))
    return Tup([t[0], *map(P.Obj, n), *t[3:]])


def use(w, g):
    """The caller: it changes the lists, goes on, or throws something into the generator"""
    r = w.rng
    names = lambda: [entry_name(w) for _ in range(r.randrange(4))]
    more = r.random() < .3
    ask = lambda: next(g)
    while True:
        try:
            t = ask()
        except StopIteration:
            return None
        own = type(t) is tuple  # else it is something that was put on the stack as a path
        t = given_out(w, t) if own else t
        w.sets = [(w.known, "list ", [lambda w: (r.choice(list(w.known.all)), names())])] if more and w.scans < w.limit and w.known.all else ()
        try:
            w.call("yield", (t,))
        except BaseException as e:
            error = e
            ask = lambda: g.throw(error)
            continue
        ask = lambda: next(g)
        if own and r.random() < .3 and w.scans < w.limit:
            n = str(t[1].n)
            l = w.known.all[n]
            how = r.randrange(5)
            if how == 0:
                del l[r.randrange(len(l) + 1):]
            elif how == 1:
                l.reverse()
            elif how == 2:
                l[:] = names()
            elif how == 3:
                l.append(entry_name(w))
            else:
                l.clear()
            w.script[-1][2].append(["list " + n, val(list(l))])


def handler(w):
    return None if w.rng.random() < .4 else Fn(w)


def going(w):
    r = w.rng
    return r.random() < .5 if r.random() < .9 else truth(w)


def op_walk(w):
    r = w.rng
    w.descriptors = False
    attrs, patch = tree(w)
    top = thing(w)
    left = [None if r.random() < .4 else [g(w)] for g in (going, handler, lambda w: O._walk_symlinks_as_files if r.random() < .2 else going(w))]
    k = {n: v[0] for n, v in zip(("topdown", "onerror", "followlinks"), left) if v}
    place = []
    for n in ("topdown", "onerror", "followlinks"):
        if n not in k or r.random() < .3:
            break
        place.append(k.pop(n))

    def run():
        with patch:
            return use(w, O.walk(top, *place, **k))
    return [top], run, attrs, left


def op_fwalk(w):
    r = w.rng
    w.descriptors = True
    attrs, patch = tree(w)
    left = [None if r.random() < .4 else [g(w)] for g in (thing, going, handler, going, lambda w: r.choice([None, 3, w.obj()]))]
    k = {n: v[0] for n, v in zip(("top", "topdown", "onerror", "follow_symlinks", "dir_fd"), left) if v}
    place = []
    for n in ("top", "topdown", "onerror"):
        if n not in k or r.random() < .3:
            break
        place.append(k.pop(n))

    def run():
        with patch:
            return use(w, O.fwalk(*place, **k))
    return [], run, attrs, left


def op_fwalkStep(w):
    r = w.rng
    w.descriptors = True
    attrs, patch = tree(w)
    fd = r.choice([None, 3])

    def member():
        k = r.random()
        if k < .7:
            p = spot(w)
            return 0, (r.random() < .3, fd, p, r.choice([p, entry_name(w)]), None if r.random() < .5 else Entry(w))
        if k < .85:
            d, f = [entry_name(w)], [entry_name(w)]
            t = (spot(w), d, f, w.obj())
            w.fresh[id(t[3])] = t[3], w.obj().n, w.obj().n
            return 1, t
        return 2, r.choice([7, 8, w.obj()])
    stack = [member() for _ in range(r.choice([0, 1, 1, 2, 3]))]
    n = w.obj().n

    def shown():
        return [Tup([a, given_out(w, v) if a == 1 else Tup(v) if a == 0 else v]) for a, v in stack]
    attrs.append(["list %d" % n, val(shown())])
    w.known.all.clear()
    b, t, o, f = r.random() < .3, going(w), handler(w), going(w)

    def run():
        with patch:
            return use(w, O._fwalk(stack, b, t, o, f))
    return [P.Obj(n), b, t, o, f], run, attrs, [], (n, shown)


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
    fns |= {"fsencode": w.fn("fsencode", thing, [OSError, TypeError, StopIteration, StopIteration, Stop2]), "fsdecode": w.fn("fsdecode", lambda w: words(w, "/c")), "fork": w.fn("fork", lambda w: r.choice([0, 0, 40, 40, 40, thing(w)])), "_exit": w.fn("_exit"), "waitpid": w.fn("waitpid", lambda w: (thing(w), thing(w))),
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


# ---- _Environ
FIELDS = ["_data", "encodekey", "decodekey", "encodevalue", "decodevalue"]


class Shows(Q):
    def __repr__(self):
        return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))


class Table(Q):
    """The table of an _Environ: what is done with it is a call"""

    def __getitem__(self, k):
        return self.w.call("getitem", (self, k), {}, None, [KeyError])

    def __setitem__(self, k, v):
        self.w.call("setitem", (self, k, v))

    def __delitem__(self, k):
        self.w.call("delitem", (self, k), {}, None, [KeyError])

    def items(self):
        return self.w.call("items", (self,), {}, lambda w: [(thing(w), thing(w)) for _ in range(w.rng.randrange(4))])

    def clear(self):
        self.w.call("clear", (self,))

    def update(self, other):
        self.w.call("update", (self, other))

    get = lambda self, *a: self.w.call("get", (self, *a))


def shows(w):
    r = w.rng
    return Shows(w) if r.random() < .3 else r.choice(["a", "", "a'b", "é\n", "\ud800", None, True, 5, -7, 10 ** 30])


def environ(w, *over):
    """An object of the class without its __init__; over are the methods that are calls"""
    calls = {"__contains__": lambda self, k: w.call("in", (k, self), {}, lambda w: w.rng.random() < .5), "__getitem__": lambda self, *a: w.call("self.__getitem__", a), "__setitem__": lambda self, *a: w.call("self.__setitem__", a), "update": lambda self, *a: w.call("self.update", a)}
    e = O._Environ.__new__(type("_Environ", (O._Environ,), {n: calls[n] for n in over}))
    makers = {n: Table if n == "_data" else (lambda w: Fn2(w)) for n in FIELDS}
    for n, m in makers.items():
        if w.rng.random() < .985:
            setattr(e, n, m(w))
    w.sets = [(e, "self.", [lambda w, n=n, m=m: (n, m(w)) for n, m in makers.items()])]
    return e


class Fn2(Q):
    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, shows, [KeyError, TypeError, StopIteration, Stop2])


def env_op(f, n=0, over=(), run=None):
    def op(w):
        w.bad = w.rng.choice([0, .05, .2])
        e = environ(w, *over)
        a = [shows(w) for _ in range(n)]
        attrs = [["self." + k, val(v)] for k, v in vars(e).items()]
        named = {n: w.fn(n) for n in ("putenv", "unsetenv", "_clearenv", "len")}
        named |= {"list": w.fn("list", lambda w: [thing(w) for _ in range(w.rng.randrange(4))]), "dict": w.fn("dict", Table), "isinstance": w.fn("isinstance", lambda w: w.rng.random() < .7)}

        def go():
            with Patch(*((O, n, v) for n, v in named.items())):
                return (run or (lambda w, e, *a: getattr(O._Environ, f)(e, *a)))(w, e, *a)
        return a, go, attrs, [], e
    return op


def walk_through(w, e):
    """The generator is asked up to its end; between, anything may be done or thrown into it"""
    g = iter(e)
    try:
        v = next(g)
        while True:
            try:
                w.call("yield", (v,))
            except BaseException as x:
                g.throw(x)
                raise AssertionError
            v = next(g)
    except StopIteration:
        return None


def op_envInit(w):
    a = [thing(w) for _ in range(5)]
    e = O._Environ.__new__(O._Environ)
    return a, lambda: O._Environ.__init__(e, *a), [], [], e


def asker(f, name):
    def op(w):
        k, e = shows(w), Table(w)
        left, go = given(w, "default", some=lambda w, n: thing(w))
        gone = w.rng.random() < .05

        def run():
            with Patch((O, name, e)):
                if gone:
                    delattr(O, name)
                try:
                    return go(getattr(O, f), k)
                finally:
                    setattr(O, name, e)
        return [k], run, [] if gone else [["os." + name, val(e)]], [None if x is P.LEFT else [x] for x in left]
    return op


op_getenv, op_getenvb = asker("getenv", "environ"), asker("getenvb", "environb")
op_envGet, op_envSet, op_envDel = env_op("__getitem__", 1), env_op("__setitem__", 2), env_op("__delitem__", 1)
op_envIter, op_envLen, op_envRepr, op_envCopy = env_op("", 0, (), walk_through), env_op("__len__"), env_op("__repr__"), env_op("copy")
op_envSetdefault, op_envIor = env_op("setdefault", 2, ("__contains__", "__getitem__", "__setitem__")), env_op("__ior__", 1, ("update",))
op_envOr, op_envRor, op_envClear = env_op("__or__", 1), env_op("__ror__", 1), env_op("clear")


# ---- popen, fdopen, PathLike
class Class(Q):
    """The type of an object"""

    def __str__(self):
        return self.w.call("str", (self,), {}, lambda w: P.word(w.rng))


def types_of(w):
    return lambda v: w.call("type", (v,), {}, Class) if isinstance(v, P.Obj) else PLAIN.get(type(v), type(v))


def is_of(w):
    """isinstance, which is a call for an object: that of a subclass is one that gets the answer True"""
    return lambda v, c: w.call("isinstance", (v, c), {}, lambda w: w.rng.random() < .6) if isinstance(v, P.Obj) else isinstance(v, c)


def showing(c):
    """A list, a dict or bytes, whose repr is a call"""
    class Shown(c):
        w = None

        def __repr__(self):
            return self.w.call("repr", (self,), {}, lambda w: P.word(w.rng))
    return Shown


Lis, Dic, Byt = map(showing, (list, dict, bytes))
PLAIN = {Tup: tuple, Lis: list, Dic: dict, Byt: bytes}


def odd(w):
    """A tuple, a list, a dict or bytes, with or without a b"""
    r = w.rng
    part = lambda: r.choice(["b", "r", "", None, True, 5, 10 ** 30, Mode(w), Mode(w)])
    x = r.choice([lambda: Tup(part() for _ in range(r.randrange(4))), lambda: Tup(part() for _ in range(r.randrange(4))), lambda: Lis(part() for _ in range(r.randrange(4))),
                  lambda: Dic((r.choice(["b", "r", None, 5]), 1) for _ in range(r.randrange(3))), lambda: Byt(r.choice([b"", b"r", b"rb"]))])()
    if type(x) is not Tup:
        x.w = w
    return x


class Proc(Q):
    stdout = property(lambda self: self.w.call("getattr", (self, "stdout")))
    stdin = property(lambda self: self.w.call("getattr", (self, "stdin")))

    def close(self):
        return self.w.call("close", (self,))

    def wait(self):
        return self.w.call("wait", (self,), {}, lambda w: w.rng.choice([0, 0, 0, False, 1, True, -9, 3, 10 ** 30, None, "x", "", Code(w), Code(w), Tup(), Tup([1]), [2], b"x", {}]))


class Code(Q):
    def __lshift__(self, n):
        return self.w.call("<<", (self, n))


class Mode(Shows):
    def __contains__(self, c):
        return self.w.call("in", (c, self), {}, lambda w: w.rng.random() < .5)


class RowMode(Mode, tuple):
    """A mode of a subclass of tuple"""

    def __new__(cls, w, *a):
        return tuple.__new__(cls, a)

    def __init__(self, w, *a):
        super().__init__(w)


def mode(w):
    r = w.rng
    if r.random() < .1:
        return RowMode(w, *odd(w))
    return odd(w) if r.random() < .15 else r.choice(["r", "r", "w", "w", "rb", "", "a", "é'b", None, True, 5, Mode(w), Mode(w)])


def op_popen(w):
    r = w.rng
    w.bad = r.choice([0, .05, .2])
    c = "ls" if r.random() < .75 else odd(w) if r.random() < .3 else thing(w)
    left, go = given(w, "mode", "buffering", some=lambda w, n: mode(w) if n == "mode" else r.choice([-1, 1, 4096, 0, None, False, True, "x", Q(w), Q(w)]))
    pipe = r.choice([-1, -1, Q(w)])

    def run():
        with Patch((O, "type", types_of(w)), (O, "isinstance", is_of(w)), (O, "_wrap_close", w.fn("_wrap_close")), (subprocess, "Popen", w.fn("subprocess.Popen", Proc)), (subprocess, "PIPE", pipe)):
            return go(O.popen, c)
    return [c], run, [["subprocess.PIPE", val(pipe)], *(["members of %d" % x.n, val(list(x))] for x in left if type(x) is RowMode)], [None if x is P.LEFT else [x] for x in left]


def wrap_op(run, *more):
    def op(w):
        w.bad = w.rng.choice([0, .05, .2])
        e = O._wrap_close.__new__(O._wrap_close)
        for n in ("_stream", "_proc"):
            if w.rng.random() < .95:
                setattr(e, n, Proc(w))
        name = w.rng.choice(["posix", "posix", "posix", "nt"])
        attrs = [["self." + k, val(v)] for k, v in vars(e).items()] + [["os.name", name]]
        w.sets = [(e, "self.", [lambda w: ("_stream", Proc(w)), lambda w: ("_proc", Proc(w))])]
        a = [m(w) for m in more]

        def go():
            with Patch((O, "getattr", w.fn("getattr", Proc)), (O, "iter", w.fn("iter")), (O, "name", name)):
                return run(w, e, *a)
        return a, go, attrs, [], e
    return op


def leave(w, e):
    with Patch((O._wrap_close, "close", lambda self: w.call("self.close"))):
        return e.__exit__(*[thing(w) for _ in range(w.rng.randrange(4))])


op_wrapInit = wrap_op(lambda w, e, a, b: e.__init__(a, b), thing, thing)
op_wrapClose, op_wrapEnter, op_wrapExit, op_wrapIter = wrap_op(lambda w, e: e.close()), wrap_op(lambda w, e: e.__enter__()), wrap_op(leave), wrap_op(lambda w, e: O._wrap_close.__iter__(e))
op_wrapGetattr = wrap_op(lambda w, e, n: e.__getattr__(n), lambda w: w.rng.choice(["read", "é", "", "_stream", "close"]))


def op_fdopen(w):
    r = w.rng
    w.bad = r.choice([0, .05, .2])
    fd = r.choice([0, 3, -1, True, 10 ** 30]) if r.random() < .7 else odd(w) if r.random() < .3 else thing(w)
    makers = {"mode": mode, "buffering": thing, "encoding": lambda w: r.choice([None, "utf-8", "locale", Q(w)])}
    left, go = given(w, *makers, some=lambda w, n: makers[n](w))
    more = [thing(w) for _ in range(r.randrange(3))] if all(x is not P.LEFT for x in left) and r.random() < .5 else []
    k = {n: thing(w) for n in ("errors", "newline", "closefd", "é") if r.random() < .2} if not more else {}

    def run():
        with Patch((O, "type", types_of(w)), (O, "isinstance", is_of(w)), (io, "open", w.fn("io.open")), (io, "text_encoding", w.fn("io.text_encoding"))):
            return O.fdopen(fd, *left, *more) if more else go(lambda *a, **kw: O.fdopen(*a, **kw, **k), fd)
    return [fd, more, k], run, [], [None if x is P.LEFT else [x] for x in left]


def op_pathLikeFspath(w):
    return [], lambda: O.PathLike.__fspath__(thing(w)), []


CLASSES.update({O.PathLike: 1, type("PathLike", (O.PathLike,), {}): 2, type("Sub", (O.PathLike,), {}): 3, type("PathLike", (), {}): 4, type("int", (), {}): 5})


def op_subclassHook(w):
    """The method of the class for any class, where the module has one of them under the name PathLike, or none"""
    r = w.rng
    cls, sub = r.choice(list(CLASSES)), r.choice([*CLASSES, thing(w)])
    has = r.choice([O.PathLike, O.PathLike, O.PathLike, cls, sub, None])
    real, gone = O.PathLike, r.random() < .03
    f = real.__dict__["__subclasshook__"].__func__

    def run():
        with Patch((O, "_check_methods", w.fn("_check_methods")), (O, "PathLike", has)):
            if gone:
                del O.PathLike
            try:
                return f(cls, sub)
            finally:
                O.PathLike = real
    return [cls, sub], run, [] if gone else [["os.PathLike", val(has)]]


def op_processCpuCount(w):
    def run():
        with Patch((O, "sched_getaffinity", w.fn("sched_getaffinity")), (O, "len", w.fn("len"))):
            return O.process_cpu_count()
    return [], run, []


# ---- fspath, fsencode, making of os.environ
CODE = {c.co_name: c for c in SPEC.loader.get_code("os_again").co_consts if isinstance(c, types.CodeType)}


class Kind(Q):
    """The type of an object, whose attributes are calls"""

    def __getattr__(self, n):
        if n not in ("__fspath__", "__name__"):
            raise AttributeError(n)
        return self.w.call("getattr", (self, n), {}, (lambda w: P.word(w.rng)) if n == "__name__" else lambda w: None if w.rng.random() < .2 else Fn3(w), [AttributeError])


class Fn3(Q):
    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, pathish, [AttributeError, AttributeError, TypeError])


class Way(str):
    """A text whose methods are calls"""
    w = None
    encode = lambda self, *a: self.w.call("encode", (self, *a))
    upper = lambda self: self.w.call("upper", (self,), {}, lambda w: w.rng.choice(["A", "B", "PATH", ""]))


class Bytes2(Q):
    decode = lambda self, *a: self.w.call("decode", (self, *a))


def way(w, t):
    t = Way(t)
    t.w = w
    return t


def pathish(w):
    r = w.rng
    return way(w, r.choice(NAMES)) if r.random() < .4 else r.choice([None, 5, True, -1, way(w, ""), Bytes2(w), Bytes2(w), Bytes2(w), Bytes2(w)])


def with_types(w, f, *more):
    """type and isinstance are calls for objects"""
    is_ = lambda x, c: isinstance(x, str if c is not BYTES else ()) if not isinstance(x, P.Obj) else c is not str and type(c) is not Str and w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .5)
    BYTES.w = w

    def run():
        with Patch((O, "type", lambda v: w.call("type", (v,), {}, Kind) if isinstance(v, P.Obj) else str if type(v) is Way else type(v)), (O, "isinstance", is_), (O, "bytes", BYTES), (O, "hasattr", lambda c, n: w.call("hasattr", (c, n), {}, lambda w: w.rng.random() < .5) if isinstance(c, P.Obj) else hasattr(c, n)), *more):
            return f()
    return run


def op_fspath(w):
    w.bad = w.rng.choice([0, .1, .3])
    x = pathish(w)
    return [x], with_types(w, lambda: O._fspath(x)), []


def op_checkBytes(w):
    x = pathish(w)
    return [x], with_types(w, lambda: O.environb.encodekey(x)), []


def op_fscodec(w):
    w.bad = w.rng.choice([0, .05, .2])
    x, first = pathish(w), w.rng.random() < .5
    f = types.FunctionType(CODE["_fscodec"], vars(O))
    s = types.SimpleNamespace(getfilesystemencoding=w.fn("sys.getfilesystemencoding"), getfilesystemencodeerrors=w.fn("sys.getfilesystemencodeerrors"))
    return [first, x], with_types(w, lambda: f()[not first](x), (O, "sys", s), (O, "fspath", w.fn("fspath", pathish))), []


def surroundings(w):
    """os.name and os.environ, one of them now and then missing"""
    r = w.rng
    what = {"name": r.choice(["nt", "nt", "posix"]), "environ": Surrounding(w)}
    gone = r.choice(["name", "environ"]) if r.random() < .05 else None
    return what, gone, [["os." + n, val(v)] for n, v in what.items() if n != gone]


def name_like(w):
    x = thing(w)
    return way(w, x) if type(x) is str else x


class Surrounding(Q):
    items = lambda self: self.w.call("items", (self,), {}, lambda w: [(way(w, w.rng.choice(["a", "b", "Path", "PATH", ""])) if w.rng.random() < .9 else name_like(w), thing(w)) for _ in range(w.rng.randrange(5))])
    encodekey = property(lambda self: self.w.call("getattr", (self, "encodekey"), {}, lambda w: Upper(w)))
    _data = property(lambda self: self.w.call("getattr", (self, "_data"), {}, Table))


class Upper(Q):
    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, lambda w: w.rng.choice(["A", "B", "PATH", ""]))


def lacking(f, gone, what):
    def run():
        if gone:
            delattr(O, gone)
        try:
            return f()
        finally:
            if gone:
                setattr(O, gone, what[gone])
    return run


def op_createMapping(w):
    w.bad = w.rng.choice([0, .05, .2])
    x, i = pathish(w), w.rng.randrange(5)
    what, gone, attrs = surroundings(w)
    f = types.FunctionType(CODE["_create_environ_mapping"], vars(O))

    def use():
        m = f()
        if i == 0:
            return m._data
        return [None, m.encodekey, m.decodekey, m.encodevalue, m.decodevalue][i](args[1])
    args = [i, Bytes2(w) if i in (2, 4) else x]
    s = types.SimpleNamespace(getfilesystemencoding=w.fn("sys.getfilesystemencoding"))
    return args, with_types(w, lacking(use, gone, what), (O, "sys", s), (O, "str", Str(w)), *((O, n, v) for n, v in what.items())), attrs


class Str:
    """The class str in os.py, as a call"""

    def __init__(self, w):
        self.w = w

    def __call__(self, *a):
        return self.w.call("str", a)


def op_reloadEnviron(w):
    w.bad = w.rng.choice([0, .03, .15])
    what, gone, attrs = surroundings(w)
    return [], with_types(w, lacking(lambda: O.reload_environ(), gone, what), (O, "_create_environ", w.fn("_create_environ", Surrounding)), *((O, n, v) for n, v in what.items())), attrs


# ---- the helpers for the making of the module
class Holds(Q):
    def __contains__(self, x):
        return self.w.call("in", (x, self), {}, lambda w: w.rng.random() < .6)

    def __getitem__(self, k):
        return self.w.call("getitem", (self, k), {}, None, [KeyError])

    def add(self, x):
        self.w.call("add", (self, x))


class Module(Q):
    __all__ = property(lambda self: self.w.call("getattr", (self, "__all__"), {}, None, [AttributeError]))


def helper(name, **more):
    """A function that the module deletes or uses while it is made, with other global names"""
    return types.FunctionType(CODE[name], {"__builtins__": __builtins__, **more})


def op_exists(w):
    n = thing(w)
    return [n], lambda: helper("_exists", globals=w.fn("globals", Holds))(n), []


def op_exportsList(w):
    w.bad = w.rng.choice([0, .3, .6])
    m = Module(w)
    names = lambda w: [w.rng.choice(["a", "_a", "__x__", "é", "b", "_", "path"] + [""] * (w.rng.random() < .1)) for _ in range(w.rng.randrange(6))]
    return [m], lambda: helper("_get_exports_list", list=w.fn("list", names), dir=w.fn("dir", names))(m), []


def op_add(w):
    a, f = thing(w), thing(w)
    what = {n: Holds(w) for n in ("_globals", "_have_functions", "_set") if w.rng.random() < .97}
    return [a, f], lambda: helper("_add", **what)(a, f), [["os." + n, val(v)] for n, v in what.items()]


def error_text(e):
    """str(e); the KeyError that os.py makes has the key, of which an object is told by its number"""
    if type(e) is KeyError and not hasattr(e, "known") and isinstance(e.args[0], P.Obj):
        return "<obj %d>" % e.args[0].n
    return str(e)


PASS = {"execl": "fl", "execle": "fl", "execlp": "fl", "execlpe": "fl", "execvp": "fa", "execvpe": "fae", "spawnv": "mfa", "spawnve": "mfae", "spawnvp": "mfa", "spawnvpe": "mfae", "spawnl": "mfl", "spawnle": "mfl", "spawnlp": "mfl", "spawnlpe": "mfl"}
OPS = {n[3:]: f for n, f in list(globals().items()) if n.startswith("op_")} | {f: passer(f, sig) for f, sig in PASS.items()}
WEIGHTS = {"walk": 14, "fwalk": 14, "fwalkStep": 8, "makedirs": 6, "renames": 4, "removedirs": 2, "_execvpe": 6, "get_exec_path": 6, "_spawnvef": 6, "envRepr": 2, "envIter": 2, "envGet": 2, "popen": 4, "fdopen": 3, "wrapClose": 3, "fspath": 5, "fscodec": 2, "createMapping": 5, "reloadEnviron": 3, "exportsList": 2}


def gen_case(rng):
    name = rng.choices(list(OPS), [WEIGHTS.get(n, 1) for n in OPS])[0]
    w = P.World(rng)
    args, run, attrs, *left = OPS[name](w)
    holder = left[1] if left[1:] else None
    args = [val(a) for a in args]
    left = [v and [val(v[0])] for v in left[0]] if left else []
    try:
        r = ["ok", val(run())]
        SEEN[name + " ok"] += 1
    except BaseException as e:
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(error_text(e))]
        SEEN["%s %s" % (name, type(e).__name__)] += 1
    if isinstance(holder, tuple):  # the stack of _fwalk
        now = [[val(holder[1]())]]
        return {"mod": "textlibs", "fn": "os.run", "op": name, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": ["list %d" % holder[0]], "_py": [r, w.log, now]}
    names = [] if holder is None else FIELDS if isinstance(holder, O._Environ) else ["_stream", "_proc"]
    now = [[val(vars(holder)[n])] if n in vars(holder) else None for n in names]
    return {"mod": "textlibs", "fn": "os.run", "op": name, "args": args, "left": left, "attrs": attrs, "script": w.script, "names": ["self." + n for n in names], "_py": [r, w.log, now]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, run_python)
