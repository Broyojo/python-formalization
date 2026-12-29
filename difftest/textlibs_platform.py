"""Lib/platform.py, in the way of textlibs_sax.py.

os, sys, open, the imports and the modules that they give are the outside: each use is a call. No file is read and no program is started.
"""

import builtins
import collections
import inspect
import platform as W
import sys
import types

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_poplib as L
import textlibs_sax as A
import textlibs_shelve as S
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

thing, method = I.thing, S.method
SEEN = collections.Counter()
REFS = []
old_val = A.val


class Const:
    def __init__(self, n):
        self.n = n


DEVNULL = Const("subprocess.DEVNULL")


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]}


def val(x):
    if any(x is y for y in REFS):
        return [{"m": "the object"}, {"i": next(i for i, y in enumerate(REFS) if x is y)}]
    return {"m": x.n} if type(x) is Const else old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = A.val = val


class CalledProcessError(Exception):
    pass


WORDS = ["1", "2", "0", "10", "007", "a", "b", "rc", "RC", "dev", "alpha", "beta", "c", "p", "pl", "x", "post", " ", " 3 ", "\n", "~", "_r", "9" * 4300, "1" * 4301, "\xe9", "\u4e2d1", "/"]


def number(w):
    r = w.rng
    return ".".join(str(r.randrange(r.choice([3, 30]))) for _ in range(r.randrange(1, 5)))


def version(w):
    """A version, or parts of one and separators in any order"""
    r = w.rng
    k = r.random()
    return number(w) + r.choice(["", "", "a1", "rc2", "_r", "-dev", "."]) if k < .4 else "".join(r.choice([r.choice(WORDS), r.choice("._+-")]) for _ in range(r.randrange(7)))


def compare(self, sign, o):
    """The sides as they stand in the source: a text on the left of an object asks the object too."""
    turned = self.w.op == "system_alias" and o in ("win32", "win16") if type(o) is str else False
    turned = turned or (self.w.op == "win32_is_iot" and o in EDITIONS[:4] if type(o) is str else False)
    turned = turned or (self.w.op == "architecture" and o is not self and self is self.w.now.executable)
    return self.w.call(sign, (o, self) if turned else (self, o), {}, X.truth)


I.It.compare = compare
M.Thing.__int__ = I.It.__int__ = method("int", lambda w: w.rng.choice([0, 5, -3, 10 ** 4300]))


class Splits(I.It):
    split = method("split", lambda w: [part(w) for _ in range(w.rng.randrange(5))])


def part(w):
    """No digits of another script and no other letters beyond ASCII, which the entry leaves out for int()"""
    r = w.rng
    return r.choice(["1", "2", "0", "10", "007", " 7 ", "-3", "+4", "1_0", "1__0", "", "a", "x1", "9" * 4300, "-" + "9" * 4300, "1" * 4301, "5", "6", "unknown"]) if r.random() < .6 else str(r.randrange(30))


def dotted(w):
    """For split('.'); bytes are a limit of the entry"""
    r = w.rng
    k = r.random()
    if k < .85:
        return ".".join(part(w) for _ in range(r.randrange(1, 6)))
    if k < .92:
        return Splits(w)
    return r.choice([None, 5, True, [], ["a"], {}, "", (), ("5",)])


NAMES = ["SunOS", "SunOS", "SunOS", "win32", "win16", "Windows", "Linux", "", "sunos", "Darwin"]
OLD = ["glibc", "musl", "libc", "x", "", "", "", None, 0, 5, b"", b"a", (), ("a",), ["a"], [], {}, False]
FOUND = ["__libc_init", "GLIBC_", "GLIBC_2.", "libc.so", "libc.so.6", "libc_r.so", "libc_r.so.", "libc_p1.so.2.3", "libc_.so", "musl-", "libc.musl-", "ld-musl-", "ld-musl", "libc.musl", ".so", "xso", "\nso", "so.", ".1", "2.4", "_r", "-", "_", ".", "x86_64",
         "x86so.so.1", "x", "1", "22", "0", "\x00", "\xff", "\xe9", "libc", "GLIBC", "ld-", "\n", "GLIBC_2.10", "GLIBC_2.9", "GLIBC_2.9.1", "GLIBC_..", "musl-1.2.5", "musl-1.10", "ld-musl-x86_64.so.1", "libc.musl-aarch64.so.1", "libc.so.6.1", "libc_nonshared.so"]


def chunk(w):
    r = w.rng
    k = r.random()
    if k < .3:
        return b""
    b = "".join(r.choice(FOUND) for _ in range(r.randrange(1, 9))).encode("latin-1")
    if k < .36:
        b = b"\x00" * r.choice([980, 990, 995, 999, 1000, 1001, 1010]) + b[:r.randrange(20)]
    elif k < .4:
        b += b"." * r.choice([980, 990, 1000, 1001])
    return b if r.random() < .9 else bytearray(b)


class File(I.It):
    read = method("read", chunk)
    __enter__ = method("__enter__", lambda w: File(w))

    def __exit__(self, t, e, tb):
        # a file hides no exception, which is a limit of the entry
        self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0]))


def path(w):
    r = w.rng
    return r.choice(["/usr/bin/python3", "python", "a", "/bin/sh"]) if r.random() < .75 else thing(w)


def own(w):
    """sys.executable: no container, because == of two containers is a limit of the entry"""
    while type(x := path(w)) in (list, dict, tuple, bytes, bytearray):
        pass
    return x


def confstr(w):
    r = w.rng
    return r.choice(["glibc 2.28", " glibc\t 2.28 x ", "glibc", "", " ", "glibc ", "\u3000a\u2003b", "a  b", " a b\x1c", "musl 1"]) if r.random() < .7 else r.choice([None, None, 5, []])


OUT = ["ELF 64-bit LSB executable, x86-64", "ELF 32-bit LSB shared object", "Mach-O 64-bit executable arm64", "PE32+ executable (console) x86-64, for MS Windows", "PE32 executable", "COFF executable", "MS-DOS executable", "a.out executable",
       "ELF", "Mach-O", "PE", "Windows", "COFF", "MS-DOS", "executable", "shared object", "32-bit", "64-bit", "shared", "object", " ", "ascii text", "\xe9"]


def output(w):
    r = w.rng
    return "" if r.random() < .3 else r.choice(OUT[:8]) if r.random() < .4 else " ".join(r.choice(OUT) for _ in range(r.randrange(1, 7)))


class Output(I.It):
    decode = method("decode", output)


def raw(w):
    r = w.rng
    return output(w).encode("latin-1") if r.random() < .7 else Output(w) if r.random() < .5 else r.choice([None, "", "a", 0, 5, b"", bytearray(b"ELF"), bytearray(b""), []])


PLATFORMS = ["linux", "linux", "linux", "darwin", "win32", "win16", "dos", "ios", "tvos", "watchos", "emscripten", "win", ""]
OPS = {"_comparable_version": 6, "libc_ver": 30, "_norm_version": 8, "system_alias": 8, "_node": 3, "_follow_symlinks": 4, "_syscmd_file": 8, "architecture": 12, "_unknown_as_blank": 2, "invalidate_caches": 1,
       "win32_is_iot": 3, "win32_edition": 5, "python_version_tuple": 4, "python_build": 3, "__getattr__": 4}
FIELDS = ["system", "node", "release", "version", "machine", "processor"]
PARTS = ["python_implementation", "python_version", "python_branch", "python_revision", "python_compiler"]
OPS |= dict.fromkeys(FIELDS + PARTS, 1)
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
EDITIONS = ["IoTUAP", "NanoServer", "WindowsCoreHeadless", "IoTEdgeOS", "Professional", "IoT", ""]


class Uname(I.It):
    """What uname() gives: reading a field is a call."""


for n_ in FIELDS:
    setattr(Uname, n_, property(lambda self, n=n_: self.w.call("getattr", (self, n), {}, thing)))


class Parts(I.It):
    """An object as the answer of _sys_version(), and an item or a slice of it"""

    def __getitem__(self, i):
        return self.w.call("[4:6]", (self,), {}, thing) if type(i) is slice else self.w.call("[]", (self, i), {}, dotted)


def parts(w):
    r = w.rng
    k = r.random()
    l = [dotted(w) if i == 1 else r.choice(["CPython", "", "main", "Dec  1 2026", "GCC"]) if r.random() < .7 else thing(w) for i in range(7 if r.random() < .8 else r.randrange(7))]
    return tuple(l) if k < .75 else l if k < .85 else Parts(w) if k < .95 else r.choice([None, 5, True])


def edition(w):
    return w.rng.choice(EDITIONS) if w.rng.random() < .6 else thing(w)


def value(w):
    """What QueryValueEx gives; no text, no bytes and no dict, which are a limit of the entry"""
    r = w.rng
    k = r.random()
    return (edition(w), 1) if k < .6 else r.choice([(), [], [edition(w)], None, 5]) if k < .8 else Parts(w)


class Key(I.It):
    __enter__ = method("__enter__", thing)

    def __exit__(self, t, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0, True, 1, "a"]))


GIVE = {("__getattr__", "name"): lambda w: w.rng.choice(["__version__", "__version__", "version", "__version", "a'", "\xe9\n"]) if w.rng.random() < .8 else thing(w) if w.rng.random() < .6 else A.group(w) if w.rng.random() < .5 else A.deep(w), ("_norm_version", "version"): dotted, ("system_alias", "system"): lambda w: w.rng.choice(NAMES) if w.rng.random() < .8 else thing(w), ("system_alias", "release"): dotted, ("libc_ver", "lib"): lambda w: w.rng.choice(OLD) if w.rng.random() < .85 else I.Word(w, w.rng.choice(["glibc", "glibc", "musl", "libc", ""])),
        ("libc_ver", "executable"): lambda w: None if w.rng.random() < .3 else path(w), ("architecture", "executable"): path, ("_unknown_as_blank", "val"): lambda w: w.rng.choice(["unknown", "unknown", "x", "", "Unknown"]) if w.rng.random() < .6 else thing(w),
        ("_norm_version", "build"): lambda w: part(w) if w.rng.random() < .7 else thing(w)}


def argument(w, op, n):
    if op == "_comparable_version":
        k = w.rng.random()
        return version(w) if k < .85 else I.Word(w, version(w)) if k < .9 else thing(w)
    if n == "bits" or n == "linkage":
        return w.rng.choice(["", "", "x", "64bit"]) if w.rng.random() < .7 else thing(w)
    return GIVE.get((op, n), thing)(w)


def gen_case(rng):
    op = rng.choice(CHOICES)
    f = vars(W)[op]
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    env = dict(rng.sample([("LC_ALL", "de"), ("A", "1"), ("B", ""), ("LANG", "C")], rng.randrange(5)))
    default = own(w)
    now = types.SimpleNamespace(platform=rng.choice(PLATFORMS), executable=default if rng.random() < .5 else own(w) if rng.random() < .8 else "", _emscripten_info=types.SimpleNamespace(emscripten_version=tuple(rng.randrange(200) for _ in range(rng.randrange(5)))))
    w.now = now
    caches = [{"a": thing(w)} if rng.random() < .8 else {} for _ in range(2)]
    top = {"_uname_cache": thing(w), "_os_release_cache": thing(w)}
    attrs = [["sys.platform", now.platform], ["sys.executable", val(now.executable)], ["sys._emscripten_info.emscripten_version", val(now._emscripten_info.emscripten_version)], ["os.environ", val(env)], ["the default executable", val(default)],
             *([n, val(v)] for n, v in top.items()), *(["object %d" % i, holds(x)] for i, x in enumerate(caches))]
    if rng.random() < .3:
        w.sets = [(now, "sys.", [lambda w: ("executable", own(w)), lambda w: ("platform", rng.choice(PLATFORMS))])]
    a, kw, left, given = [], {}, [], []
    place = rng.random() < .7
    for p in inspect.signature(f).parameters.values():
        if p.default is not p.empty and rng.random() < .4:
            left.append(None)
            place = False
            continue
        v = argument(w, op, p.name)
        (left if p.default is not p.empty else given).append([v] if p.default is not p.empty else v)
        if place:
            a.append(v)
        else:
            kw[p.name] = v
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in given], [x and [val(x[0])] for x in left]
    REFS.extend(caches)
    attrs += [["_sys_version_cache", val(caches[0])], ["_platform_cache", val(caches[1])]] + w.more
    w.more = []
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = 0
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    os_ = types.SimpleNamespace(environ=env, confstr=call("os.confstr", confstr, [ValueError, OSError, AttributeError]), readlink=call("os.readlink", path, [OSError]),
                                path=types.SimpleNamespace(**{n: call("os.path." + n, path) for n in ("abspath", "dirname", "join", "normpath", "realpath")}, islink=call("os.path.islink", X.truth)))
    modules = {"socket": types.SimpleNamespace(gethostname=call("socket.gethostname", None, [OSError, TimeoutError])), "struct": types.SimpleNamespace(calcsize=call("struct.calcsize", lambda w: rng.choice([4, 8, 8, True, 10 ** 4300, 0]))),
               "subprocess": types.SimpleNamespace(DEVNULL=DEVNULL, CalledProcessError=CalledProcessError, check_output=call("subprocess.check_output", raw, [OSError, FileNotFoundError, CalledProcessError]))}
    modules["warnings"] = types.SimpleNamespace(_deprecated=call("_deprecated"))
    modules["winreg"] = types.SimpleNamespace(HKEY_LOCAL_MACHINE=Const("winreg.HKEY_LOCAL_MACHINE"), OpenKeyEx=call("winreg.OpenKeyEx", lambda w: Key(w) if rng.random() < .95 else None, [OSError, FileNotFoundError]), QueryValueEx=call("winreg.QueryValueEx", value, [OSError, FileNotFoundError]))
    importer = builtins.__import__

    def bring(n, g=None, *z, **k):
        if g is not vars(W):
            return importer(n, g, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError, ModuleNotFoundError])
        return modules[n]
    names = [(W, "os", os_), (W, "sys", now), (W, "open", call("open", lambda w: File(w) if rng.random() < .97 else None, [OSError, FileNotFoundError])), (W, "_sys_version_cache", caches[0]), (W, "_platform_cache", caches[1]),
             *((W, n, v) for n, v in top.items()), (builtins, "__import__", bring)]
    names += [(W, "_follow_symlinks", call("_follow_symlinks", path))] if op == "_syscmd_file" else []
    names += [(W, "_syscmd_file", call("_syscmd_file", output))] if op == "architecture" else []
    names += [(W, "win32_edition", call("win32_edition", edition))] if op == "win32_is_iot" else []
    names += [(W, "uname", call("uname", Uname))] if op in FIELDS else []
    names += [(W, "_sys_version", call("_sys_version", parts))] if op.startswith("python_") else []
    sys.set_int_max_str_digits(4300)
    W.architecture.__defaults__ = default, "", ""
    try:
        with Patch(*names):
            try:
                x = f(*a, **kw)
            finally:
                builtins.__import__ = importer
                end = [vars(W)[n] for n in ("_uname_cache", "_os_release_cache", "_sys_version_cache", "_platform_cache")]
        r = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        r = ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    after = [[val(x)] for x in end] + [[holds(x)] for x in caches]
    return {"mod": "textlibs", "fn": "pm.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["_uname_cache", "_os_release_cache", "_sys_version_cache", "_platform_cache", "object 0", "object 1"], "_py": [r, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
