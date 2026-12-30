"""Differential test of Lib/multiprocessing/spawn.py.

    python3 difftest/textlibs_mpspawn.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpserver.py. os, sys, runpy, types, util, process, the pickler and the module's list of old main modules are objects that write down what is asked of them: no process is started, no module is run,
and neither sys nor the folder of the test process is changed. A function calls the other functions of the module as they are, but for spawn_main() in freeze_support().
"""

import multiprocessing.resource_tracker as Q
import multiprocessing.spawn as M
import sys
import types

import common
import textlibs_mpreduction as R
from textlibs_mpreduction import D_BAD
from textlibs_mpserver import C, F, NS, Named, Patch, T, U, X, flt, known, meth, r_, real, some
from textlibs_mptracker import Lock
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
assert M.spawn_main.__defaults__ == (None, None)
FLAG = "--multiprocessing-fork"
bad = [OSError, ValueError, KeyboardInterrupt]


class Odd(X):
    """An object with a comparison, a length and members of its own"""
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, r_(True, False, X, 1), [TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 2, 5), [TypeError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, r_(FLAG, FLAG, "x", None, some), [IndexError, TypeError])
    __hash__ = object.__hash__


Odd.__name__ = Odd.__qualname__ = "AnObject"
Dic = type("AnObject", (X,), {"__contains__": lambda self, k: self.w.call("in", (k, self), {}, self.gives["has"], [TypeError]), "__getitem__": lambda self, k: self.w.call("[]", (self, k), {}, self.gives["item"], [KeyError]),
                              "__setitem__": lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [TypeError, MemoryError])})


class Opened(Lock):
    """An open file: __enter__() gives itself, and __exit__() None."""

    def __enter__(self):
        return self.w.call("with", (self,), {}, lambda w: self, [OSError])

    def __exit__(self, t, e, tb):
        self.w.call("with end", (self, e), {}, lambda w: None, [OSError])


Opened.__name__ = Opened.__qualname__ = "AnObject"


class Seen(dict):
    """The globals of the module, whose _python_exe is asked"""

    def __getitem__(self, n):
        return self.w.call("getattr", (Named(self.w, "spawn"), n), {}, r_(b"/bin/python", None, some), sure=True) if n == "_python_exe" else super().__getitem__(n)


word = r_("pipe_handle=5", "pipe_handle=7", "tracker_fd=4", "tracker_fd=None", "parent_pid=None", "a=1", "a=None", "=", "=3", "x= 12 ", "é=0x1", "b=1_0", *["pipe_handle", "", "a=b=c", "====", "n=none"][:5])
good = r_("pipe_handle=5", "pipe_handle=7", "tracker_fd=4", "tracker_fd=None", "parent_pid=None", "a=1", "a=None", "=3")
words = lambda w: [(good if w.rng.random() < .8 else word)(w) for _ in range(w.rng.randrange(5))]
argv = r_(*[lambda w: known(["prog", FLAG, *words(w)])] * 24, lambda w: known(["prog"]), lambda w: known([]), lambda w: known(["prog", "-x", "a=1"]), lambda w: ("prog", FLAG, "a=1"), lambda w: known(["prog", Odd(w)]))
argv_ = r_(*[argv] * 12, None, "ab", "a", 5, lambda w: Odd(w), lambda w: known(["prog", 5]), lambda w: known(["prog", None, FLAG]))
number = r_(5, 9, None, X)
path = r_(*[lambda w: known(w.rng.choice([["", "/lib"], ["/a", "", ""], ["/a", "/b"], [], ["/a", None, ""], [b"", ""]]))] * 8, lambda w: known(["/a", Odd(w), "", Odd(w)]), lambda w: known([X(w), "/b"][1:]))
folder = r_("/first", "/first", "/first", None, some)
name = r_(*["pkg.mod", "mod", "x"] * 4, "pkg.__main__", "__main__", ".__main__", "__main__x", None, Odd)
file = r_(*["/a/prog.py", "prog.py", "dir/x"] * 4, "/usr/bin/ipython", "ipython.py", None, Odd)
Word_ = lambda w: Odd(w, {"endswith": meth(r_(False, False, True, X), [TypeError])})
spec = r_(*[lambda w: X(w, {"name": r_("mod", "pkg.mod", None, None, Odd)})] * 6, None, None)
main = lambda w: X(w, {"__spec__": spec, "__file__": r_(*[file] * 12, None, None)})
modules = lambda w: Dic(w, {"item": main, "has": True})
has = lambda w: w.rng.random() < .8
what = r_(some, some, *["mod", "/a/prog.py", "pkg.mod"] * 3, None, True)
data = r_(*[lambda w: Dic(w, {"has": has, "item": what})] * 30, None, 5)


class Module(X):
    """A module; its __dict__ is asked for in the body only."""

    def __getattribute__(self, n):
        if n == "__dict__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return self.w.call("getattr", (self, n), {}, object.__getattribute__(self, "__dict__")["gives"][n], [AttributeError])
        return super().__getattribute__(n)


Module.__name__ = Module.__qualname__ = "AnObject"
module = lambda w: Module(w, {"__dict__": lambda w: X(w, {"update": meth(None, [TypeError])})})
really = lambda f: lambda w: f


def text(w, n, f):
    """A function of os.path that is asked: for a text it gives what it gives, in most cases."""
    def g(*a):
        return w.call(n, a, {}, (lambda w: f(*a)) if all(type(x) is str for x in a) and w.rng.random() < .95 else some, [TypeError])
    return g


def number_of(w):
    def f(t):
        try:
            v = int(t)
        except ValueError as e:
            return T.fails(w, "int", (t,), e) if hasattr(T, "fails") else R.S.fails(w, "int", (t,), e)
        return w.call("int", (t,), {}, lambda w: v)
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    fn = lambda n, give=some, exc=(OSError,): w.fn(n, give, list(exc))

    def mod(n, gives, **held):
        m = Mod(w, n, gives)
        m.__dict__["held"] = held
        return m
    current = lambda w: X(w, {"authkey": r_(b"key", some), "_inheriting": r_(False, False, False, False, False, True, None, Odd)})
    os_ = NS(fsencode=fn("os.fsencode", r_(b"/bin/python", some), [TypeError]), dup=fn("os.dup", number, bad), fdopen=fn("os.fdopen", lambda w: w.rng.choice([Opened(w)] * 30 + [None]), bad), getcwd=fn("os.getcwd", r_("/here", some), [FileNotFoundError]), chdir=fn("os.chdir", None, [FileNotFoundError, TypeError]),
             path=NS(isabs=text(w, "os.path.isabs", M.os.path.isabs), **{n: text(w, "os.path." + n, getattr(M.os.path, n)) for n in ("join", "normpath", "basename", "splitext")}))
    sys_ = mod("sys", {"argv": r_(*[argv] * 12, None, 5) if w.args_ else argv, "frozen": r_(False, False, False, True, None, X), "executable": r_("/bin/python", None, some), "path": path, "modules": modules}, platform="linux", exit=fn("sys.exit", None, [SystemExit] if w.rng.random() < .3 else []))
    util = mod("util", {"_log_to_stderr": r_(False, True, some), "_logger": r_(None, lambda w: X(w, {"getEffectiveLevel": meth(r_(10, some), bad)}), lambda w: X(w, {"getEffectiveLevel": meth(r_(10, some), bad)}))}, log_to_stderr=fn("util.log_to_stderr", some, bad), get_logger=fn("util.get_logger", lambda w: X(w, {"setLevel": meth(None, bad)}), bad),
               _args_from_interpreter_flags=fn("util._args_from_interpreter_flags", r_(*[lambda w: known(w.rng.choice([[], ["-I"], ["-E", "-X", "dev"]]))] * 9, (), None, 5, "ab"), bad))
    process = mod("process", {"ORIGINAL_DIR": folder}, current_process=fn("process.current_process", current, [RuntimeError]))
    globals_ = Seen(vars(M))
    globals_.w = w
    globals_["os"], globals_["sys"] = os_, sys_
    w.globals = globals_
    load = fn("reduction.pickle.load", lambda w: next(w.loads)(w), [EOFError, TypeError, KeyboardInterrupt])
    w.loads = iter([data, lambda w: w.rng.choice([X(w, {"_bootstrap": meth(r_(0, 1, some), bad)})] * 30 + [None]), some])
    return Patch((M, "os", os_), (M, "sys", sys_), (M, "util", util), (M, "process", process), (M, "runpy", NS(run_module=fn("runpy.run_module", some, [ImportError, KeyboardInterrupt]), run_path=fn("runpy.run_path", some, [OSError, KeyboardInterrupt]))),
                 (M, "types", NS(ModuleType=fn("types.ModuleType", module, [TypeError]))), (M, "old_main_modules", Named(w, "old_main_modules", {"append": meth(None, [MemoryError])})), (M, "reduction", NS(pickle=NS(load=load))), (M, "set_start_method", fn("set_start_method", None, bad)),
                 (M, "get_start_method", fn("get_start_method", r_("spawn", None), bad)), (M, "get_executable", types.FunctionType(EXE.__code__, globals_)), (M, "int", number_of(w)), (sys.modules["multiprocessing"], "resource_tracker", NS(_resource_tracker=Named(w, "_resource_tracker"))),
                 *([(M, "spawn_main", fn("spawn_main", some, [TypeError, SystemExit]))] if w.freeze else []))


EXE, SET = M.get_executable, M.set_executable
nothing = type("Nothing", (), {})()


def set_executable(e):
    """The global that is set is written down as an attribute of the module."""
    w = C.LAST[0]
    dict.__setitem__(w.globals, "_python_exe", nothing)
    r = types.FunctionType(SET.__code__, w.globals)(e)
    v = dict.__getitem__(w.globals, "_python_exe")
    if v is not nothing:
        Named(w, "spawn")._python_exe = v
    return r


def fun(name, f, *fixed, freeze=False, args=False, **k):
    def outside(w):
        w.freeze, w.args_ = freeze, args
        return out(w)
    F.op(name, lambda *a, **kw: f(*a, **kw), *fixed, **{"self_": None, "outside": outside, "bad": D_BAD, "weight": 2, **k})


def command(k):
    return M.get_command_line(**k)


def data_of(n):
    """The dict and the list that it makes get their names."""
    d, w = M.get_preparation_data(n), C.LAST[0]
    for i, x in enumerate((d, d["sys_path"])):
        assert type(x) in (dict, list) and id(x) not in U.NEW and id(x) not in w.mine
        U.NEW[id(x)] = len(w.log), i, x
    return d


keys = lambda w: {k: some(w) if w.rng.random() < .5 else w.rng.choice([5, 7, None, "a'b", (1, "x"), b"k"]) for k in w.rng.sample(["pipe_handle", "tracker_fd", "parent_pid", "é", "a"], w.rng.randrange(4))}
fun("snSetExecutable", set_executable, r_("/bin/python", b"/bin/python", None, some), weight=1)
fun("snGetExecutable", lambda: M.get_executable(), weight=.5)
fun("snIsForking", M.is_forking, argv_)
fun("snFreeze", M.freeze_support, freeze=True, args=True, weight=6)
fun("snCommandLine", command, keys, weight=4)
fun("snCheck", M._check_not_importing_main, weight=1)
fun("snData", data_of, r_("Process-1", some), weight=8)
fun("snPrepare", M.prepare, data, weight=12, bad=(0, 0, 0, 0, 0, 0, .01, .03))
fun("snFixName", M._fixup_main_from_name, r_(*[name] * 6, Word_), weight=5)
fun("snFixPath", M._fixup_main_from_path, file, weight=5)
fun("snImport", M.import_main_path, file, weight=1)
fun("snMain", M._main, number, number, weight=8, bad=(0, 0, 0, 0, 0, 0, .01, .03))
fun("snSpawnMain", M.spawn_main, number, left=("parent_pid", "tracker_fd"), some={"parent_pid": number, "tracker_fd": number}, weight=8, bad=(0, 0, 0, 0, 0, 0, .01, .03))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)


def gen_case(r):
    return T.gen_case(r)


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
