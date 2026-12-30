"""Differential test of Lib/multiprocessing/util.py.

    python3 difftest/textlibs_mputil.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_site.py. logging, atexit, sys, os, tempfile, shutil, threading, weakref, process, _posixsubprocess and the registries are objects that write down what is asked of them, so no lock is taken, no
process is made, no descriptor is opened or closed and nothing is registered. What a function sets of the globals of the module is read behind it and put back.
"""

import builtins
import collections
import enum
import multiprocessing.process
import multiprocessing.util as M
import os
import sys
import types

import common
import textlibs_site as S1
from textlibs_site import F, K, NS, Q, U, Deaf, Loose, Mod, Named, Patch, X, boolish, known, meth, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
r_ = lambda *l: lambda w: (lambda v: v(w) if callable(v) else v)(w.rng.choice(l))
GLOBALS = ("_logger", "_log_to_stderr", "_exiting", "_finalizer_registry", "_finalizer_counter", "_afterfork_registry", "_afterfork_counter")
FI, LOCK, LOCAL = M.Finalize, M.ForkAwareThreadLock, M.ForkAwareLocal


class Text(str):
    """A plain subclass, as the text that it holds"""


class Level(enum.IntEnum):
    LOW, HIGH = -1, 3


class Pair(collections.namedtuple("Pair", "a b")):
    """A named tuple"""


Text.__name__, Pair.__name__, Level.__name__ = "str", "tuple", "int"        # their names in a message are a limit of the frame
before = U.val
VALUES = {Text: lambda x: before(str.__str__(x)), Level: lambda x: before(int(x)), Pair: lambda x: val(tuple(x))}


def val(x):
    return VALUES[type(x)](x) if type(x) in VALUES else before(x)


U.val = U.P.val = F.B.val = Q.M.val = val


class World(U.World):
    def call(self, name, args=(), kw={}, give=None, exc=None):
        """The list of directories is made before the method is read."""
        if name == "getattr" and args[1] == "_get_default_tempdir":
            self.at = len(self.log)
        if getattr(self, "op", None) == "baseDir" and name in ("()", "warn"):
            for x in args:
                if type(x) is list and id(x) not in Q.GIVEN and id(x) not in U.NEW and id(x) not in self.mine:
                    U.NEW[id(x)] = self.at, 0, x
        return super().call(name, args, kw, give, exc)


U.World = World


class View(X):
    """An object that is gone through; it has no length"""
    __len__ = None

    def __init__(self, w, members, gives={}):
        super().__init__(w, gives)
        self.__dict__["members"] = members

    __iter__ = lambda self: iter(self.w.call("iter", (self,), {}, self.__dict__["members"], [RuntimeError, TypeError]))


class Reg(Named):
    """A registry: a dict of the module, which is asked"""
    __len__ = None

    def __init__(self, w, name, keys, gives={}):
        super().__init__(w, name, gives)
        self.__dict__["keys_"] = keys

    __iter__ = lambda self: iter(self.w.call("iter", (self,), {}, self.__dict__["keys_"], [RuntimeError]))
    __delitem__ = lambda self, k: self.w.call("del []", (self, k), {}, None, [KeyError, KeyError, KeyError, TypeError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError])
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, boolish, [TypeError])


class Set(X):
    __setitem__ = Reg.__setitem__


class Least(X):
    """A least priority that is an object: `p >= m` asks it."""
    __le__ = lambda self, p: self.w.call(">=", (p, self), {}, boolish, [TypeError])


class Me(X):
    """self; `self.__class__` and `self.__dict__` in a body are calls too."""

    def __getattribute__(self, n):
        if n in ("__class__", "__dict__") and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, object.__getattribute__(self, "gives").get(n), [AttributeError])
        return super().__getattribute__(n)


class Lock(X):
    def __enter__(self):
        return self.w.call("with", (self,), {}, some)

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, lambda w: w.rng.choice([None, False]))


for c in (View, Reg, Set, Least, Me, Lock):
    c.__name__ = c.__qualname__ = "AnObject"
prio = r_(0, 1, 2, 5, -1, -100, 10, 0, 1, True, False, Level.LOW, Level.HIGH, 10 ** 4300)
config = lambda w: Set(w, {"get": meth(r_(None, None, "/tmp/pymp-x", "", some))})
process = lambda w: None if w.rng.random() < .15 else X(w, {"_config": config})
logger = r_(None, None, *[lambda w: X(w, {"log": meth(), "setLevel": meth(), "addHandler": meth()})] * 8, some)
finalizer = r_(None, *[lambda w: X(w)] * 6, 5)


def distinct(w, make, n=5):
    """Keys whose numbers differ, as those of a counter do"""
    return [make(k) for k in w.rng.sample([0, 1, 2, 3, 7, 9, 10, 11, 100, 10 ** 30], w.rng.randrange(n))]


fin_keys = lambda w: w.rng.choice([known, tuple])(distinct(w, lambda n: (None if w.rng.random() < .2 else prio(w), n)))
items = lambda w: w.rng.choice([known, tuple])(distinct(w, lambda n: ((n, w.rng.choice([1, 5, X(w)]), w.rng.choice([X(w)] * 9 + [None, 5])), some(w))))
STATE = {"_logger": logger, "_log_to_stderr": lambda w: False, "_exiting": r_(False, False, False, True, None, 0, "", 1, X), "_finalizer_registry": lambda w: None if w.rng.random() < .08 else Reg(w, "_finalizer_registry", fin_keys, {"get": meth(finalizer), "clear": meth()}),
         "_finalizer_counter": lambda w: Named(w, "_finalizer_counter"), "_afterfork_registry": lambda w: Reg(w, "_afterfork_registry", items, {"items": meth(r_(*[lambda w: View(w, items)] * 4, items))}), "_afterfork_counter": lambda w: Named(w, "_afterfork_counter")}


def importing(w):
    real, found = builtins.__import__, {"logging": w.logging, "tempfile": w.tempfile, "shutil": NS(rmtree=Named(w, "shutil.rmtree")), "traceback": NS(print_exc=lambda: w.call("traceback.print_exc", (), {"sys.exception()": sys.exception()})),
                                        "_posixsubprocess": NS(fork_exec=w.fn("_posixsubprocess.fork_exec", r_(5, 0, some), [OSError, TypeError, ValueError])), "test": NS(support=NS(gc_collect=w.fn("support.gc_collect"), reap_children=w.fn("support.reap_children"))),
                                        "multiprocessing": NS(forkserver=Named(w, "forkserver", {"_forkserver": lambda w: X(w, {"_stop": meth()})}), resource_tracker=Named(w, "resource_tracker", {"_resource_tracker": lambda w: X(w, {"_stop": meth()})}))}

    def f(n, g=None, l=None, names=(), level=0):
        if n not in found or not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        w.call("import", (n, tuple(names)) if names else (n,), {}, None, [ImportError])
        return found[n]
    return f


class Lst(list):
    """The list of close_all_fds_except: its sort() is asked when a member is no int."""
    __add__ = lambda self, l: Lst([*self, *l])

    def sort(self):
        if all(isinstance(x, int) for x in self):
            return super().sort()
        self[:] = NOW[0].call("list.sort", (tuple(self),), {}, lambda w: known(w.rng.sample(self, len(self))), [TypeError])


NOW = [None]
dir_ = r_("/tmp", "/tmp", "/a", "/" + "d" * 74, "/" + "d" * 75, "/" + "d" * 76, "/" + "d" * 200, "/é", "/" + "d" * 58, "/" + "d" * 59, "/" + "d" * 71, "/" + "d" * 72, Text("/tmp"), b"/tmp", None, X, 5, "")


def out(w):
    w.read, NOW[0], S1.NOW[0] = Deaf(), w, w
    w.logging = Mod(w, "logging", {"_lock": Lock})
    w.logging.__dict__["held"] = dict(getLogger=w.fn("logging.getLogger", logger), Formatter=w.fn("logging.Formatter"), StreamHandler=w.fn("logging.StreamHandler", lambda w: X(w, {"setFormatter": meth()})))
    w.tempfile = Named(w, "tempfile")
    w.tempfile = Mod(w, "tempfile")
    w.tempfile.__dict__["held"] = dict(mkdtemp=w.fn("tempfile.mkdtemp", r_("/tmp/pymp-abc", some), [OSError, FileExistsError]), NamedTemporaryFile=w.fn("tempfile.NamedTemporaryFile", Lock, [OSError, PermissionError, FileNotFoundError, ValueError]))
    stream = r_(None, *[lambda w: X(w, {"close": meth(None, [OSError, ValueError, BrokenPipeError]), "flush": meth(None, [ValueError, AttributeError, OSError])})] * 9, 5)
    os_ = Mod(w, "os", {"name": r_("posix", "posix", "posix", "posix", "nt", "java", X, None), "devnull": r_("/dev/null", "/dev/null", X), "O_RDONLY": r_(0, 0, X)})
    os_.__dict__["held"] = dict(open=w.fn("os.open", r_(3, 0, some), [OSError, FileNotFoundError, ValueError]), close=w.fn("os.close", None, [OSError, TypeError]), pipe=w.fn("os.pipe", lambda w: w.rng.choice([(3, 4)] * 12 + [(0, 1), (3,), None, (1, 2, 3)]), [OSError]),
                                closerange=w.fn("os.closerange", None, [TypeError, OverflowError]), getpid=w.fn("os.getpid", r_(5, 5, 6)))
    made = {"next": w.fn("next", lambda w: w.rng.randrange(9)), "id": w.fn("id", lambda w: w.rng.randrange(9)), "type": lambda v: w.call("type", (v,)) if isinstance(v, X) else type(v), "open": w.fn("open", some, [OSError, ValueError, LookupError, KeyboardInterrupt])}
    if w.op == "spawnv":
        made["int"] = lambda v: int(v) if isinstance(v, int) else w.call("int", (v,), {}, lambda w: w.rng.randrange(-2, 9), [TypeError, ValueError, OverflowError])
    if w.op == "closeAll":
        made["list"] = Lst
        made["MAXFD"] = w.maxfd
    if w.op == "baseDir":
        made["_SUN_PATH_LEN_RESERVED"], made["_SUN_PATH_MAX"] = w.sun
    if w.op in ("logToStderr",):
        made["get_logger"] = w.fn("get_logger", logger)
    for n, ops in (("info", ("getTempDir", "runAfter")), ("warn", ("baseDir",)), ("sub_debug", ("runFinalizers",)), ("register_after_fork", ("lockInit", "localInit")), ("Finalize", ("getTempDir",)), ("_run_finalizers", ("cleanTests",))):
        if w.op in ops:
            made[n] = w.fn(n)
    if w.op in ("getTempDir", "hasTemp"):
        made["_get_base_temp_dir"] = w.fn("_get_base_temp_dir", r_(None, "/tmp", "/tmp", some), [OSError, FileNotFoundError, TypeError])
    if w.op in ("getLogger",):
        made["_exit_function"] = Named(w, "_exit_function")
    if w.op == "getTempDir":
        made["_remove_temp_dir"] = Named(w, "_remove_temp_dir")
    platform = r_("linux", "android", "darwin", "win32", "linux2", "", None, 5, Text("linux"), ("linux",), b"linux")
    return Patch(*[(M, n, v) for n, v in made.items()], (M, "sys", Mod(w, "sys", {"platform": platform, "stdin": stream, "stdout": stream, "stderr": stream})), (M, "os", os_), (M, "atexit", Mod(w, "atexit", {"unregister": meth(), "register": meth(), "_exithandlers": lambda w: X(w, {"remove": meth(None, [ValueError]), "append": meth()})})),
                 (M, "process", NS(current_process=w.fn("process.current_process", process), _cleanup=w.fn("process._cleanup"))), (M, "threading", NS(Lock=w.fn("threading.Lock"))), (M, "weakref", NS(ref=w.fn("weakref.ref", None, [TypeError]))), (builtins, "__import__", importing(w)))


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op whose globals are set before and read behind"""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": None, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        old, new = {n: getattr(M, n) for n in GLOBALS}, {n: STATE[n](w) for n in GLOBALS}
        args, holder, names, run, *_ = made(w)
        if w.rng.random() < .3:
            w.sets = [(M, "util.", [lambda w, n=n: (n, STATE[n](w)) for n in GLOBALS[:4]])]

        def start():
            for n in GLOBALS:
                setattr(M, n, new[n])
            return run()
        w.after = [*w.after, lambda: [setattr(M, n, old[n]) for n in GLOBALS]]
        return args, holder, names, start, [["util." + n, val(new[n])] for n in GLOBALS], [("util.", M, n) for n in GLOBALS]
    F.OPS[name] = run_op


def with_defaults(f, *stand_ins):
    """f whose default arguments, where they are functions or dicts of the module, are objects of the test. Each of these is found by what the default IS, not by its place: another default stays what it is and shows.
    stand_ins are the true object, the name of its stand-in and what a call of this gives."""
    @F.of_world
    def g(w):
        def own(v):
            for x, n, ret in stand_ins:
                if v is x:
                    return Reg(w, n, fin_keys) if x is M._finalizer_registry else Named(w, n, {}, ret)
            return v
        return types.FunctionType(f.__code__, f.__globals__, f.__name__, tuple(own(v) for v in f.__defaults__), f.__closure__)
    return g


LOGS = {5: M.sub_debug, 10: M.debug, 20: M.info, 30: M.warn, 25: M.sub_warning}
for n in range(3):
    fun("logMp%d" % n, lambda lv, *a: LOGS[lv](*a), r_(*LOGS), some, *[some] * n)
fun("getLogger", M.get_logger, weight=5)
fun("logToStderr", M.log_to_stderr, left=("level",), some={"level": r_(None, 0, 10, 20, "INFO", "", some)}, weight=3)
fun("supportsAbstract", M._platform_supports_abstract_sockets)
fun("isAbstract", M.is_abstract_socket_namespace, r_("\0a", "\0", "a", "/a\0", "", b"\0a", b"\0", b"a", b"", None, 0, 5, bytearray(b"\0a"), bytearray(), ("h", 80), (), Text("\0x"), Text("x"), lambda w: flt(w, 2.5), lambda w: flt(w, 0.0), 10 ** 4300, lambda w: known(["\0"]), lambda w: known([]), lambda w: known({}), lambda w: known({"a": 1}), X, X), weight=4)
fun("removeTemp", M._remove_temp_dir, r_(*[X] * 9, None), some, weight=2)
fun("baseDir", lambda t, r, m: (lambda w: M._get_base_temp_dir(t))(NOW[0]), lambda w: X(w, {"gettempdir": meth(dir_, [FileNotFoundError]), "_get_default_tempdir": meth(dir_, [FileNotFoundError, FileNotFoundError, FileNotFoundError, OSError, PermissionError])}), lambda w: w.sun[0], lambda w: w.sun[1], weight=9, bad=(0, 0, .05, .2))
fun("getTempDir", M.get_temp_dir, weight=4)
fun("hasTemp", M._has_writeable_tempdir, weight=4, bad=(0, .05, .3))
fun("runAfter", M._run_after_forkers, weight=6, bad=(0, .05, .2))
fun("registerAfter", M.register_after_fork, some, some, weight=2)
flt = lambda w, x: U.with_w(F.Flt(x), w)
half = lambda w: flt(w, w.rng.choice([2.5, 0.0]))
call_args = r_((), (), (1,), lambda w: ("a", X(w)), lambda w: (X(w), 1), lambda w: known([1, 2]), None, 5, "ab", b"ab", lambda w: known({"x": 1}), X, lambda w: View(w, r_((1, 2), ())), half)
d_ = lambda *l: lambda w: known(dict((k, v(w) if callable(v) else v) for k, v in l))
call_kw = r_(d_(), d_(), d_(), d_(("a", 1)), d_(("a", None), ("é", 2)), d_(("b", X)), None, 5, "ab", (1,), lambda w: known([]), d_((1, 2)), d_(("a", 1), (None, 2)), half, (None, 1), b"a")
key = r_(*[lambda w: (None if w.rng.random() < .3 else prio(w), w.rng.randrange(9))] * 8, None, 5, (), X, "ab")
state = {"_key": key, "_pid": r_(5, 5, 5, 6, X, None), "_callback": r_(*[X] * 9, None, 5), "_args": call_args, "_kwargs": call_kw, "_weakref": r_(*[meth(r_(*[X] * 4, None))] * 8, None), "__class__": lambda w: X(w, {"__name__": r_("Finalize", "Finalize", "Sub", X)})}
self_ = lambda w, gives={}: Me(w, state)
fun("finInit", FI.__init__, r_(None, None, X, X, some), some, self_=self_, left=("args", "kwargs", "exitpriority"), some={"args": r_(call_args, call_args, call_args, Pair(1, 2)), "kwargs": call_kw, "exitpriority": r_(*[prio] * 9, None, half, "a", (1,), (), X, X, b"x", lambda w: known([1]), lambda w: known({}))}, weight=9)
fun("finCall", with_defaults(FI.__call__, (M._finalizer_registry, "_finalizer_registry", None), (M.sub_debug, "sub_debug", None), (os.getpid, "os.getpid", r_(5, 5, 6))), self_=self_, left=("wr", "_finalizer_registry", "sub_debug", "getpid"),
    some={"wr": some, "_finalizer_registry": lambda w: w.rng.choice([Reg(w, "a registry", fin_keys)] * 9 + [None, 5]), "sub_debug": r_(*[X] * 9, None), "getpid": r_(*[lambda w: X(w, {}, r_(5, 5, 6))] * 9, None)}, weight=16)
fun("cancelM", FI.cancel, self_=self_, weight=3, bad=(0, .05, .3))
fun("stillActive", FI.still_active, self_=self_, weight=2)
fun("finRepr", FI.__repr__, self_=self_, weight=9, bad=(0, .02, .1))
fun("runFinalizers", M._run_finalizers, left=("minpriority",), some={"minpriority": r_(None, None, *[0] * 6, 1, 5, -1, -100, True, False, lambda w: flt(w, w.rng.choice([0.0, 1.5, -0.5, float("nan"), float("inf"), 1e30])), Level.HIGH, "a", (), lambda w: known([]), b"", lambda w: known({}), Least)}, weight=16, bad=(0, 0, .02, .1))
fun("isExiting", M.is_exiting, weight=2)
child = lambda w: X(w, {"daemon": boolish, "name": r_("P-1", some), "_popen": lambda w: X(w, {"terminate": meth()}), "join": meth()})
children = r_(*[lambda w: known([child(w) for _ in range(w.rng.randrange(4))])] * 12, None, 5, (), lambda w: View(w, lambda w: known([child(w)])))
fun("exitFunction", with_defaults(M._exit_function, (M.info, "info", None), (M.debug, "debug", None), (M._run_finalizers, "_run_finalizers", None), (multiprocessing.process.active_children, "active_children", children), (multiprocessing.process.current_process, "current_process", process)), left=("info", "debug", "_run_finalizers", "active_children", "current_process"),
    some={"info": X, "debug": r_(*[X] * 9, None), "_run_finalizers": X, "active_children": lambda w: X(w, {}, children), "current_process": lambda w: X(w, {}, process)}, weight=9)
lock = lambda w, gives={}: Me(w, {"_lock": r_(*[lambda w: X(w, {"acquire": some, "release": some, "_at_fork_reinit": meth(), "__enter__": meth(boolish), "__exit__": meth(boolish)})] * 9, None)})
fun("lockInit", LOCK.__init__, self_=lock, weight=2)
fun("lockReinit", LOCK._at_fork_reinit, self_=lock)
fun("lockEnter", LOCK.__enter__, self_=lock)
for n in (0, 1, 3):
    fun("lockExit%d" % n, lambda o, *a: LOCK.__exit__(o, *a), *[some] * n, self_=lock, weight=.5)
fun("localInit", LOCAL.__init__, self_=lock)


def inner():
    """The function that ForkAwareLocal.__init__() registers"""
    l = []
    with Patch((M, "register_after_fork", lambda o, f: l.append(f))):
        LOCAL()
    return l[0]


fun("localClear", inner(), self_=lambda w, gives={}: Me(w, {"__dict__": r_(*[lambda w: X(w, {"clear": meth()})] * 9, None)}))
fun("localReduce", LOCAL.__reduce__, self_=lock)
fd = r_(0, 1, 2, 3, 5, 5, 9, 10, 254, 255, True, False, Level.HIGH)
fds = r_(*[lambda w: w.rng.choice([known, tuple])([fd(w) for _ in range(w.rng.randrange(5))])] * 14, lambda w: known([fd(w), w.rng.choice([256, 300, 1024, -5, 10 ** 30])]), lambda w: known([fd(w), w.rng.choice([flt(w, 2.5), None, "a", X(w), flt(w, 3.0), flt(w, 256.0), (1,), b"a"])]), None, 5, "", "ab", b"\x03\x05", lambda w: View(w, r_((3, 7), (300,))), lambda w: known({}), lambda w: known({3: 4}), half)
fun("closeAll", lambda f, m: M.close_all_fds_except(f), fds, lambda w: w.maxfd, weight=9)
fun("closeStdin", M._close_stdin, weight=6, bad=(0, .05, .1, .3))
fun("flushStd", M._flush_std_streams, weight=5, bad=(0, .1, .4))
fun("spawnv", M.spawnv_passfds, some, some, fds, weight=9)
for n in range(4):
    fun("closeFds%d" % n, M.close_fds, *[r_(fd, some)] * n, weight=.6)
fun("cleanTests", M._cleanup_tests, weight=2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
NAMES = ("logMp", "lockExit", "closeFds")
real_init = World.__init__


def init(self, rng, *a, **k):
    real_init(self, rng, *a, **k)
    self.maxfd, self.sun = rng.choice([256, 256, 1024, 255]), rng.choice([(32, 108), (32, 108), (32, 104), (32, 92)])


World.__init__ = init


def gen_case(r):
    while True:
        try:
            c = Q.gen_case(r)
            break
        except U.P.Shape:
            pass
    c["op"] = next((n for n in NAMES if c["op"].startswith(n)), c["op"])        # one name for each number of arguments
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
