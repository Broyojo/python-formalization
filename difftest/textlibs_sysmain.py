"""Differential test of Lib/sysconfig/__main__.py.

    python3 difftest/textlibs_sysmain.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. open() and the files, print(), sys, types, json, os.path.join(), os.makedirs(), the functions of sysconfig and the module's own functions where another one calls them are stand-ins that write down what is asked of them and give or raise something made at random. os.environ is a dict of the test. _parse_makefile() reads lines made at random from the pieces of a makefile. No file is touched.
"""

import sys
import sysconfig.__main__ as M

import common
import textlibs_lzbfiles as L
import textlibs_socket
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"_parse_makefile": .4, "open": .3, "parse_config_h": .4, "print": .1}
BAD = [OSError, ValueError, KeyboardInterrupt]
U.ERR.append(OSError)      # _generate_posix_vars() raises it by itself
OWN = {n: getattr(M, n) for n in ("_parse_makefile", "_print_config_dict", "_get_pybuilddir", "_get_json_data_name", "_generate_posix_vars", "_print_dict", "_main")}
GONE = object()


class File(X):
    """An open file"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, lambda w: self if w.rng.random() < .7 else X(w, {"write": meth(None, BAD), "readlines": meth(lines, BAD)}), [RuntimeError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, lambda w: None, [RuntimeError])


class Vars(X):
    """A dict that is asked"""
    __getitem__ = lambda self, i: self.w.call("[]", (self, i), {}, some, [KeyError])
    __setitem__ = lambda self, i, v: self.w.call("[]=", (self, i, v), {}, lambda w: None, [TypeError])


class Why:
    """The strerror of an OSError, which is asked when it is shown"""

    def __init__(self, w, e):
        self.w, self.e = w, e

    def __format__(self, spec):
        return format(self.w.call("strerror", (self.e,), {"sys.exception()": sys.exception()}, r_("no such file", None, "é", "", 5, X), []), spec)


for c in (File, Vars):
    c.__name__ = c.__qualname__ = "AnObject"


def told(w, f):
    def g(*a, **k):
        try:
            return f(*a, **k)
        except OSError as e:
            if not isinstance(getattr(type(e), "strerror", None), property):      # those of textlibs_socket.py ask by themselves
                e.strerror = Why(w, e)
            raise
    return g


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    textlibs_socket.now[:] = [w]
    call = w.call
    if w.op == "SM.all" and w.rng.random() < .7:        # a long row of calls
        w.aims = {"_parse_makefile": .03, "parse_config_h": .03, "open": .02}
    w.call = lambda n, a, k={}, *l, **m: Why(w, a[0]) if n == "strerror" and not k else call(n, a, k, *l, **m)
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))

    def filled(n):
        """A function that puts something into the dict that it gets last; its answer stands for what is in it then"""
        f = told(w, fn(n, lambda w: known(w.rng.choice([{"LDSHARED": "cc -shared", "A": 1}, {"A": 5, "LDSHARED": 3, "BLDSHARED": "x"}, {"LDSHARED": ""}, {"LDSHARED": "a", "B": 2}, {"A": "b"}]))))

        def g(x, d):
            r = dict(f(x, d))
            d.clear()
            d.update(r)
        return g
    sys_ = Mod(w, "sys", {"argv": r_(lambda w: known(["x"]), lambda w: known(["x", "--generate-posix-vars"]), lambda w: known(["x", "--generate-posix-vars", "b"]), lambda w: known([]), lambda w: known(["--generate-posix-var", None])), "modules": Vars})
    sys_.__dict__.setdefault("held", {})["getfilesystemencoding"] = fn("sys.getfilesystemencoding", r_("utf-8", X))
    new = {"open": told(w, fn("open", lambda w: File(w, {"readlines": meth(lines, BAD), "write": meth(None, BAD)}))), "print": fn("print", None), "sys": sys_, "types": NS(ModuleType=fn("types.ModuleType")), "json": NS(dump=fn("json.dump", None)),
           "os": NS(path=NS(join=fn("os.path.join", r_("build/x", X))), makedirs=fn("os.makedirs", None), environ={})}
    given = {"get_platform": r_("linux-x86_64", X, "é"), "get_python_version": r_("3.15", X), "get_config_var": r_("1", 1, 0, None, "0", X),
             "_get_sysconfigdata_name": r_("_sysconfigdata__linux_", "_sysconfigdata", "_sysconfigdata_t_sysconfigdata_", "_sysconfigdat", "x_sysconfigdata", ""),
             "get_makefile_filename": r_("/lib/Makefile", X), "get_config_h_filename": r_("/inc/pyconfig.h", X), "get_default_scheme": r_("posix_prefix", X), "get_paths": X, "get_config_vars": Vars,
             "_get_pybuilddir": r_("build/lib", X), "_get_json_data_name": r_("v.json", X), "_generate_posix_vars": None, "_print_dict": None, "_print_config_dict": None}
    new.update({n: fn(n, give) for n, give in given.items()})
    new.update(_parse_makefile=filled("_parse_makefile"), parse_config_h=filled("parse_config_h"))
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


def make(env, f, vars=GONE, keep=GONE):
    M.os.environ = env
    return OWN["_parse_makefile"](f, **{n: v for n, v in (("vars", vars), ("keep_unresolved", keep)) if v is not GONE})


def built(b):
    M._PYTHON_BUILD = b
    return OWN["_generate_posix_vars"]()


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


NAMES = ["CFLAGS", "LDFLAGS", "CPPFLAGS", "PY_CFLAGS", "PY_LDFLAGS", "PY_CPPFLAGS", "AB", "CD", "x1", "PY_AB", "prefix", "IPHONEOS_DEPLOYMENT_TARGET", "MACOSX_DEPLOYMENT_TARGET", "PY_PY_CFLAGS"]
ODD = ["A", "_AB", "A-B", "1A", "Aé", "", "A B"]
word = lambda w: w.rng.choice(NAMES) if w.rng.random() < .9 else w.rng.choice(ODD)
NUMBERS = ["1", "0", "-5", "007", " 12 ", "1_000", "1__0", "+3", "\u0663", "1" * 4300, "1" * 4301, "10.15", "3 4", "0x1", ""]
REFS = ["$(%s)", "$(%s)", "${%s}", "$%s", "$(%s}", "${%s)", "$((%s))", "$( %s)", "$$(%s)"]
PIECES = [" ", "-O2", "$$", "$", "$/x", "a", "\t", "é", "#", "="]


def value(w):
    r = w.rng
    if r.random() < .25:
        return r.choice(NUMBERS)
    return "".join(r.choice(REFS) % word(w) if r.random() < .3 else r.choice(PIECES) for _ in range(r.randrange(5)))


def line(w):
    r = w.rng
    if r.random() < .12:
        return r.choice(["# AB= 1\n", "\n", " \t\n", "all: $(AB)\n", "\tcc $(AB)\n", " AB=1\n", "AB\n", "AB:=1\n", "AB = 1\x0b2\n", "#", "", "AB=\r\n", "AB\u3000=\u2003x\n"])
    return word(w) + r.choice(["=", "=", " = ", "\t= ", "  ="]) + value(w) + r.choice(["\n", "\n", " \n", ""])


lines = lambda w: known([line(w) for _ in range(w.rng.randrange(7))])
env = lambda w: known({w.rng.choice(["HOME", "AB", "CD", "CFLAGS", "PY_CFLAGS", "x1"]): w.rng.choice(["/h", "", " 7 ", "$(AB)"]) for _ in range(w.rng.randrange(3))})
config = most(lambda w: known({k: some(w) for k in w.rng.sample(["B", "A", "a", "é", "A1", "", "LIBDIR"], w.rng.randrange(6))}), r_(None, 5, "a", (), lambda w: known([])))
add("SM.make", make, env, X, **opt(vars=r_(None, lambda w: known({}), lambda w: known({"AB": 3, "z": "k"}), X, 5), keep=r_(True, False, False, X, None, 0)), weight=12)
add("SM.show", OWN["_print_config_dict"], config, X, weight=2)
add("SM.dir", OWN["_get_pybuilddir"])
add("SM.json", OWN["_get_json_data_name"])
add("SM.all", built, r_(True, False), weight=5)
add("SM.dump", OWN["_print_dict"], r_("Paths", X), config, weight=2)
add("SM.main", OWN["_main"])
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
