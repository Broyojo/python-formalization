"""Differential test of Lib/dbm/dumb.py, Lib/dbm/sqlite3.py and Lib/dbm/__init__.py.

    python3 difftest/textlibs_dbm.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioproactor.py. self, the files, the modules os and io, the connection to SQLite and its rows are stand-ins that write down what is asked of them. No file is opened and no database is made.
"""

import dbm as W
import dbm.dumb as M
import dbm.sqlite3 as L
import inspect
import itertools
import sqlite3
import sys
import types

import common
import textlibs_tls as P
from textlibs_aioproactor import A, C, F, N, NS, Patch, T, U, V, X, Y, boolish, flt, known, maybe, meth, no, nothing, opt, r_, rows, some, yes
from textlibs_mpprocess import Mod
from textlibs_wsgimod import GIVEN

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"os.remove": .3, "io.open": .25, "os.umask": .1, "_commit": .2, "_execute": .1, "execute": .2, "sqlite3.connect": .3, "__import__": .3, "os.stat": .2, "read": .15, "close": .15, "unlink": .3, "rename": .3, "iter": .2, "len": .15, "in": .15}
D, B = M._Database, L._Database
FILE = [OSError, FileNotFoundError, PermissionError, ValueError, KeyboardInterrupt]
SQL = [sqlite3.OperationalError, sqlite3.IntegrityError, sqlite3.ProgrammingError, sqlite3.Error, ValueError, KeyboardInterrupt]


class Place:
    """The function that reorganize() gives to sorted()"""


T.VALUES[Place] = lambda x: {"m": "reorganize.<lambda>"}
before = T.VALUES[types.FunctionType]
T.VALUES[types.FunctionType] = lambda f: U.val((Place(), f.__closure__[0].cell_contents)) if f.__qualname__ == "_Database.reorganize.<locals>.<lambda>" else before(f)


class File(P.With):
    """A file, which a with statement gives as it is; the lines of a text file are fetched one after the other"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, lambda w: self if w.rng.random() < .95 else None, [ValueError])

    def __iter__(self):
        def it(w):
            i = C.It(w)
            i.__dict__["members"] = [line] * w.rng.randrange(4)
            return i
        return self.w.call("iter", (self,), {}, it, [ValueError])


class Index(C.Dict):
    """self._index"""

    def __iter__(self):
        def it(w):
            i = C.It(w)
            i.__dict__["members"] = [key] * w.rng.randrange(4)
            return i
        return self.w.call("iter", (self,), {}, it, [TypeError, RuntimeError])


class Said:
    """A key whose repr() is known: the text of a KeyError is taken once"""

    def __init__(self, t):
        self.t = t
    __repr__ = lambda self: self.t


def found_rows(w):
    i = C.It(w)
    i.__dict__["members"] = [row] * w.rng.randrange(4)
    return i


class Cursor(P.With):
    """What _execute() gives"""
    __iter__ = lambda self: self.w.call("iter", (self,), {}, found_rows, [*SQL, StopIteration])


class Closing(P.With):
    """What closing() gives; the text of a KeyError is taken before it is told of it."""

    def __exit__(self, t, v, tb):
        if t is KeyError and len(v.args) == 1 and isinstance(v.args[0], X):
            try:
                v.args = (Said(str(v)),)
            except BaseException as e:      # the repr() of the key raises: then that is what comes out
                super().__exit__(type(e), e, tb)
                raise
        return super().__exit__(t, v, tb)


class Plain(Index):
    """An index that gives no length as a hint to list()"""
    __len__ = None


for c in (File, Index, Plain, Cursor, Closing):
    c.__name__ = c.__qualname__ = "AnObject"


def meth(ret=None, exc=None, odd=meth):
    """A method; in a calm case it is always one."""
    give = odd(ret, exc)

    def f(w):
        x = give(w)
        while w.calm and isinstance(x, (int, str, type(None))):
            x = give(w)
        return x
    return f


def steady(n, f):
    """An attribute that mostly answers as it did before in this case"""
    def give(w):
        held = w.__dict__.setdefault("steady", {})
        if n not in held or w.rng.random() < .05:
            held[n] = f(w)
        return held[n]
    return give


most = lambda good, odd: lambda w: good(w) if w.rng.random() < .8 else odd(w)       # the ordinary kinds first
line = r_("'a', (0, 1)\n", "'é', (512, 3)  ", "\x1c\n", "", "b\xa0", *[lambda w: X(w, {"rstrip": meth(X, [RuntimeError])})])
key = most(r_(b"a", b"", b"\xe9\x00", b"it's", b'"'), r_(b"a", b"a", b"", b"\xe9\x00", b"it's", b'"', "k", "é", None, 5, X))
number = r_(0, 1, 5, 511, 512, 513, 1024, 1025, 10 ** 30)
size = lambda w: number(w) if w.rng.random() < .9 else w.rng.choice([True, False, -1, -513, flt(w, 2.5), flt(w, 1e300), None, "a", C.Num(w), (1,)])
pair = lambda w: (number(w), size(w)) if w.rng.random() < .95 else w.rng.choice([(1,), (1, 2, 3), None, 5, "ab", known([512, 3]), ()])
index = lambda w: (Plain if w.op == "dbmKeys" else Index)(w, {"items": meth(lambda w: known([(key(w), pair(w)) if w.rng.random() < .97 else w.rng.choice([(1,), None, (1, 2, 3)]) for _ in range(w.rng.randrange(4))]), [RuntimeError]), "keys": meth(keys, [RuntimeError])}, pair)
keys = lambda w: known([key(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .8 else C.Each(w, key)
path = r_(b"/x.dat", b"/x.dir", b"/x.bak", None, X)
HEADS = [b"SQLite format 3\0", b"SQLite format 3 ", b"SQLi", b"\xce\x9a\x57\x13", b"\xcd\x9a\x57\x13abcdefghijkl", b"\xcf\x9a\x57\x13\0", b"\xcf\x9a\x57", b"\x13\x57\x9a\xce", b"\xce\x9a\x57\x14", b"\xcc\x9a\x57\x13", b"\xce\x9b\x57\x13", b"\xce\x9a\x56\x13", b"", b"a", b"abc", b"abcd", b"\0" * 16, b"\0" * 12 + b"\x61\x15\x06\0", bytearray(b"\xce\x9a\x57\x13")]


def file(w):
    """A file; its content is that of a database when it is asked for the first byte, for the first sixteen or for a value"""
    def read(w):
        """The first sixteen bytes are never an object, a limit that the entry names."""
        first = any(a == {"i": 16} for a in w.log[-1][1]) if w.log else False
        r = w.rng.choice(HEADS if w.op == "dbwWhich" and w.rng.random() < .7 else [b"'", b'"', b"'", b"a", b"", b"ab", X(w)] if w.op == "dbwWhich" else [b"v", b"", b"ab" * 300, X(w)])
        return b"SQ" if first and isinstance(r, X) else r
    return File(w, {"read": meth(read, FILE), "seek": meth(number, FILE), "tell": meth(r_(0, 1, 511, 512, 513, 1023, 1024, 1025, 5000), FILE), "write": meth(number, FILE), "truncate": meth(number, FILE), "close": nothing(OSError, OSError, ValueError)})


def either_file(w):
    return file(w) if w.rng.random() < .98 else w.rng.choice([None, 5])


OS = lambda w: X(w, {"fsencode": meth(r_(b"/x", b"", b"/\xe9"), [TypeError, UnicodeEncodeError]), "unlink": nothing(*FILE), "rename": nothing(*FILE), "chmod": nothing(*FILE)})
IO = lambda w: X(w, {"open": meth(either_file, FILE)})
DUMB = {"_os": OS, "_io": IO, "_index": lambda w: index(w) if w.rng.random() < .93 else None, "_datfile": path, "_bakfile": path, "_dirfile": path, "_mode": r_(438, 384, None), "_modified": r_(True, True, True, False, X), "_readonly": r_(*[False] * 12, True, None, X),
        "_chmod": nothing(*FILE), "_create": nothing(*FILE), "_update": nothing(*FILE), "_verify_open": nothing(M.error), "_commit": nothing(*FILE), "_addval": meth(lambda w: (512, 1), FILE), "_setval": meth(lambda w: (512, 1), FILE), "_addkey": nothing(*FILE), "close": nothing(*FILE)}


def cursor(w):
    if w.rng.random() > .97:
        return None
    c = Closing(w)
    c.__dict__["inside"] = body
    return c



row = r_(*[(5,)] * 3, (b"a",), (b"",), lambda w: (X(w),), (), None, 5, "ab", lambda w: known([1]), lambda w: X(w))
body = lambda w: Cursor(w, {"fetchone": meth(lambda w: None if w.rng.random() < .15 else row(w), SQL), "rowcount": r_(1, 1, 1, 0, -1, None, X)})
base_link = lambda w: X(w, {"execute": meth(X, SQL), "close": nothing(*SQL)})
LITE = {"_cx": lambda w: base_link(w) if w.rng.random() < .93 else None, "_execute": meth(cursor, [L.error, L.error, sqlite3.OperationalError, KeyboardInterrupt]), "close": nothing(*SQL)}
words = r_("file:///x", "file:///a//b", "file:////", "//", "/", "", "///", "a//", "file:/x%20y", "////é////")
whole = lambda w: X(w, {"absolute": meth(lambda w: X(w, {"as_uri": meth(words, [ValueError])}), [OSError]), "touch": nothing(*FILE), "unlink": nothing(*FILE)})
found = r_(None, None, "", "dbm.dumb", "dbm.dumb", "dbm.gnu", "dbm.sqlite3", 5, X)
module = lambda w: X(w, {"open": meth(X, [*FILE, M.error])})


class Kept(C.Dict):
    """dbm._modules"""


Kept.__name__ = Kept.__qualname__ = "AnObject"
GLOBALS = {"_defaultmod": lambda w: None if w.rng.random() < .5 else module(w), "_modules": lambda w: Kept(w, {}, module), "ndbm": lambda w: None if w.rng.random() < .25 else X(w, {"open": meth(lambda w: X(w, {"close": nothing(OSError)}), [OSError, OSError, ValueError])})}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=FILE: w.fn(n, give, list(exc))
    opened = fn("io.open", either_file)
    ordered = lambda w: known([key(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .97 else C.Each(w, key)
    return V.Both(P.out(w), Patch(
        (M, "_io", NS(open=opened)), (M, "_os", NS(remove=fn("os.remove", None), umask=fn("os.umask", r_(0, 18, 63, 511, -1), [AttributeError, AttributeError, OSError]))), (M, "_ast", NS(literal_eval=fn("ast.literal_eval", told, [ValueError, SyntaxError]))),
        (M, "sorted", fn("sorted", ordered, [TypeError, KeyError])), (M, "iter", lambda v: iter(v) if not isinstance(v, X) else w.call("iter", (v,), {}, X, [TypeError, TypeError, RuntimeError])),
        *([(M, "_Database", fn("_Database", X))] if w.op == "dbmOpen" else []), *([(L, "_Database", fn("_Database", X))] if w.op == "dbsOpen" else []),
        (L, "hasattr", fn("hasattr", r_(*[False] * 12, True), [RuntimeError])), (L, "os", NS(fsdecode=fn("os.fsdecode", r_("/x", "é", ""), [TypeError]))), (L, "Path", fn("Path", whole, [TypeError])),
        *([(L, "_normalize_uri", fn("_normalize_uri", r_("file:/x", "file:/é", ""), [ValueError]))] if w.op != "dbsUri" else []), (L, "closing", fn("closing", X, [])), (L, "sqlite3", NS(connect=fn("sqlite3.connect", base_link, SQL), Error=sqlite3.Error, OperationalError=sqlite3.OperationalError)),
        (W, "io", NS(open=opened)), (W, "os", NS(fsencode=fn("os.fsencode", r_(b"/x", b"", b"/\xe9"), [TypeError]), stat=fn("os.stat", lambda w: X(w, {"st_size": r_(0, 0, 1, 5, 500, False, None, lambda w: flt(w, 0.0))})))),
        *([(W, "whichdb", fn("whichdb", found, [TypeError, OSError]))] if w.op == "dbwOpen" else []), (W, "__import__", fn("__import__", lambda w: module(w) if w.rng.random() < .97 else Falsy(w), [ImportError, ImportError, ModuleNotFoundError, ValueError]))))


class Falsy(X):
    """A module that is not true: its truth is asked for as that of any object"""


Falsy.__name__ = Falsy.__qualname__ = "AnObject"
told = lambda w: (w.rng.choice(["a", "é", "", "Ā", X(w, {"encode": meth(r_(b"a", X), [UnicodeEncodeError])})]), pair(w)) if w.rng.random() < .95 else w.rng.choice([(1,), None, 5, (1, 2, 3)])


def placed(f, *more):
    """f with the arguments that it takes by name only, or those of more, given by place too"""
    ps = inspect.signature(f).parameters.values()
    n, names = sum(p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD) for p in ps), [*(p.name for p in ps if p.kind is p.KEYWORD_ONLY), *more]
    return lambda *a, **k: f(*a[:n], **dict(zip(names, a[n:])), **k)


def once(f):
    """The text of a KeyError of f is taken once."""
    def run(*a, **k):
        try:
            return f(*a, **k)
        except KeyError as e:
            if len(e.args) == 1 and isinstance(e.args[0], X):
                e.args = (Said(str(e)),)
            raise
    return run


def from_none(f):
    """`raise E from None` in f is seen as the setting of __suppress_context__."""
    def run(*a, **k):
        try:
            return f(*a, **k)
        except BaseException as e:
            if e.__suppress_context__:
                C.LAST[0].call("setattr", (e, "__suppress_context__", True), {}, None, [])
            raise
    return run


def members(w, r):
    """An object that is iterated gives an iterator, and not a list."""
    if type(r) is not list:
        return r
    i = C.It(w)
    i.__dict__["members"] = [lambda w, x=x: x for x in r]
    return i


class World(U.World):
    """A list or dict that is made for an argument given by name is known by its moment and its place among these."""
    made = ("fromlist", "env", "choices")
    calm = None     # in half of the cases nothing raises what it might

    def gone(self, name, args, kw):
        was, self.bad = self.bad, 2
        try:
            return super().call(name, args, kw, None, [FileNotFoundError])
        finally:
            self.bad = was

    def call(self, name, args=(), kw={}, give=None, exc=None):
        if self.calm is None:
            self.calm = self.rng.choice([0, 0, 0, 1, 2, 2, 2])      # 1: only what self.aims names is raised
        if self.calm:
            self.bad = 0
        if self.calm == 2:
            self.aimed = 0
        if self.op == "dbwWhich" and name in ("io.open", "os.stat"):        # which of the files are there
            there = self.__dict__.setdefault("there", self.rng.choice([(), (), (b".dat", b".dir"), (b".pag", b".dir"), (b".db",), (b".pag",), (b".dat",), None]))
            if there is not None and isinstance(args[0], bytes) and args[0][-4:].startswith(b".") and args[0][-4:] not in there:
                return self.gone(name, args, kw)
        n = len(self.log)
        for x in args:
            if type(x) in (dict, set) and not (name == "setattr" and args[1] == "_index"):
                GIVEN[id(x)] = x        # only _update() makes a dict that is no argument by name
        if self.op == "dbmPack" and name == "//":       # a limit of the entry
            give = (lambda f: lambda w: next(r for r in (f(w) for _ in itertools.count()) if isinstance(r, (int, float)) or issubclass(type(r), U.Ob)))(give)
        if name == "iter" and give:
            give = (lambda f: lambda w: members(w, f(w)))(give)
        if name == "dict":
            self.__dict__["early"] = n      # the list of the program is made just before
        if name == "subprocess.Popen" and type(args[0]) is list and "early" in self.__dict__:
            U.NEW.setdefault(id(args[0]), (self.early, 0, args[0]))
        for k in self.made:
            if type(kw.get(k)) in (list, dict):
                U.NEW.setdefault(id(kw[k]), (n - (k == "choices"), int(k == "env"), kw[k]))      # that of add_argument() is made before its name is read
        return super().call(name, args, kw, give, exc)


U.World = World


def add(n, f, *fixed, state=None, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **(P.self_of(object, state) if state else P.free), **k})
    if f.__module__ == W.__name__ or n.startswith("dbw"):
        made = F.OPS[n]

        def with_globals(w):
            old, new = {n: getattr(W, n) for n in GLOBALS}, {n: g(w) for n, g in GLOBALS.items()}
            args, holder, names, run, *_ = made(w)

            def start():
                for n in GLOBALS:
                    setattr(W, n, new[n])
                return run()
            w.after = [*w.after, lambda: [setattr(W, n, old[n]) for n in GLOBALS]]
            return args, holder, names, start, [["dbm." + n, U.val(new[n])] for n in GLOBALS], [("dbm.", W, n) for n in GLOBALS]
        F.OPS[n] = with_globals


def dumb(n, f, *fixed, **k):
    add(n, f, *fixed, state=DUMB, **k)


def lite(n, f, *fixed, **k):
    add(n, f, *fixed, state=LITE, **k)


flag = most(r_("c", "n", "r", "w"), r_("c", "c", "n", "r", "w", "", "cn", None, 5, X))
entry = most(r_("a", "é", "", b"a", b"", b"\xe9", bytearray(b"k")), r_("a", "\ud800", None, 5, X))
value = most(r_("a", "é" * 300, "", b"a", b"", b"v" * 511, b"v" * 512, b"v" * 513, b"v" * 1025, bytearray(b"k")), r_("a", "\udfff", None, 5, X))
raw = most(r_(b"", b"a", b"ab" * 300, bytearray(b"k")), r_("a", None, 5))
dumb("dbmMake", D.__init__, r_("/x", b"/x", X), r_(438, None), **opt(flag=flag), weight=2)
dumb("dbmCreate", D._create, flag, weight=4)
dumb("dbmUpdate", D._update, flag, weight=5)
dumb("dbmCommit", D._commit, weight=6)
dumb("dbmVerify", D._verify_open)
dumb("dbmGet", D.__getitem__, entry, weight=3)
dumb("dbmAppend", D._addval, raw, weight=3)
dumb("dbmPut", D._setval, number, raw, weight=2)
dumb("dbmAddKey", D._addkey, key, pair, weight=3)
dumb("dbmSet", D.__setitem__, entry, value, weight=8)
dumb("dbmDel", D.__delitem__, entry, weight=3)
dumb("dbmKeys", from_none(D.keys), weight=2)
dumb("dbmItems", D.items, weight=2)
dumb("dbmHas", from_none(D.__contains__), entry, weight=3)
dumb("dbmIter", from_none(D.iterkeys))
dumb("dbmLen", from_none(D.__len__))
dumb("dbmClose", D.close, weight=2)
dumb("dbmChmod", D._chmod, path)
dumb("dbmEnter", D.__enter__, weight=.3)
dumb("dbmExit", D.__exit__, r_(None, X), r_(None, X), r_(None, X))
code = next(c for c in D.reorganize.__code__.co_consts if isinstance(c, types.CodeType))
dumb("dbmPlace", lambda o, k: types.FunctionType(code, M.__dict__, "f", None, (types.CellType(o),))(k), key)
dumb("dbmPack", D.reorganize, weight=6)
add("dbmOpen", M.open, r_("/x", b"/x", X), **opt(flag=most(r_("c", "n", "r", "w"), r_("c", "", "cn", "cr", None, 5, X)), mode=r_(438, 511, 0, -1, True, None, "a", lambda w: flt(w, 1.0))), weight=3)
add("dbsUri", L._normalize_uri, r_("/x", X), weight=2)
make = lambda o, p, f, m: B.__init__(o, p, flag=f, mode=m)
lite("dbsMake", make, r_("/x", b"/x", X), most(r_("r", "w", "c", "n"), r_("r", "", "rw", None, 5, X)), r_(438, None), weight=7)
lite("dbsExec", lambda o, q, p, *a, **k: B._execute(o, q, p, **dict(zip("a", a)), **k), r_("SELECT", X), r_((1,), X), **opt(a=X), weight=3)
lite("dbsLen", B.__len__)
lite("dbsGet", once(B.__getitem__), entry, weight=3)
lite("dbsSet", B.__setitem__, entry, value)
lite("dbsDel", B.__delitem__, entry, weight=3)


def through(o):
    """All of the generator; what a yield raises is thrown into it, and nothing happens before the first member is asked for"""
    w, g = C.LAST[0], B.__iter__(o)
    n = len(w.log)
    assert isinstance(g, types.GeneratorType) and not n
    step = lambda: next(g)
    while True:
        try:
            v = step()
        except StopIteration:
            return None
        try:
            w.call("yield", (v,), {}, None, [*SQL, StopIteration, GeneratorExit])
            step = lambda: next(g)
        except BaseException as e:
            step = lambda e=e: g.throw(e)


lite("dbsIter", through, weight=5)
lite("dbsClose", B.close, weight=2)


class View(C.Each):
    """A KeysView: list() asks it for its length behind its iterator"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 5), [TypeError, TypeError, ValueError, L.error, StopIteration])


View.__name__ = View.__qualname__ = "AnObject"


class Under:
    """The class that keys() asks with super()"""
    keys = lambda self: self.w.call("MutableMapping.keys", (self,), {}, r_(*[lambda w: View(w, key)] * 12, lambda w: r if type(r := keys(w)) is not C.Each else View(w, key), None, 5), [RuntimeError])


UNDER = type("Under", (type("Base", (), {"keys": Under.keys}),), {})
F.op("dbsKeys", types.FunctionType(B.keys.__code__, L.__dict__, "keys", None, (types.CellType(UNDER),)), **{"outside": lambda w: (setattr(w, "op", "dbsKeys"), setattr(w, "pool", None), out(w))[2], "bad": (0, 0, .05), "weight": 1, **P.self_of(UNDER, LITE)})
lite("dbsEnter", B.__enter__, weight=.3)
lite("dbsExit", B.__exit__, r_(None, X), r_(None, X), r_(None, X), weight=.5)
lite("dbsPack", B.reorganize, weight=.5)
add("dbsOpen", L.open, r_("/x", b"/x", X), **opt(flag=flag, mode=r_(438, 511, None)))
add("dbwOpen", W.open, r_("/x", b"/x", X), **opt(flag=most(r_("c", "n", "r", "w"), r_("c", "", "cn", "ncw", None, 5, X)), mode=r_(438, 511, None)), weight=8)
add("dbwWhich", W.whichdb, r_("/x", b"/x", X), weight=12)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
