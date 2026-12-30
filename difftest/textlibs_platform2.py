"""The rest of Lib/platform.py: the processor, uname_result, the versions of each system, uname, _sys_version, platform, the os-release files and the
command line, in the way of textlibs_platform.py. The functions run unchanged; os, sys, open, the imports, the modules that they give and the other
functions of the module are calls that are answered at random. No file is read, no program is started and no library is loaded.
"""

import builtins
import collections
import itertools
import linecache
import platform as W
import sys
import types

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_platform as B
import textlibs_poplib as L
import textlibs_sax as A
import textlibs_shelve as S
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X
from textlibs_pdbout import Patch

thing, method, Const = I.thing, S.method, B.Const
SEEN = collections.Counter()
REFS = []
old_val = A.val
U = W.uname_result
NAMED = {W.IOSVersionInfo: "IOSVersionInfo", W.AndroidVer: "AndroidVer"}


def whole(x):
    """A uname_result by what it holds; its processor is not asked for"""
    return [{"m": "uname_result"}, [val(v) for v in tuple.__iter__(x)], [val(x.__dict__["processor"])] if "processor" in x.__dict__ else []]


def holds(x):
    return whole(x) if type(x) is U else {"d": [[val(k), val(v)] for k, v in x.items()]}


def val(x):
    if any(x is y for y in REFS):
        return [{"m": "the object"}, {"i": next(i for i, y in enumerate(REFS) if x is y)}]
    if type(x) is Const:
        return {"m": x.n}
    if type(x) is U:
        return whole(x)
    if x is U:
        return {"m": "uname_result"}
    if type(x) in NAMED:
        return [{"m": NAMED[type(x)]}, [val(v) for v in tuple(x)]]
    if type(x) is itertools.chain:
        return [{"m": "iterator"}, [val(v) for v in x]]
    if type(x) is types.GeneratorType:
        f = x.gi_frame.f_locals
        return [{"m": "generator"}, {"d": [[k, v] for k, v in f["dict_data"].items()]}, [val(k) for k in (f[".0"] if type(f[".0"]) is tuple else f[".0"].__reduce__()[1][0])]]
    if type(x) is slice:
        return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)]
    if type(x) is float:
        return {"d": [{"m": "float"}, {"i": int.from_bytes(__import__("struct").pack(">d", x))}]}
    return old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = A.val = B.val = val


def compare(self, sign, o):
    """The sides as they stand in the source, by the line that asks"""
    f = sys._getframe(1)
    while f and f.f_code.co_filename != W.__file__:
        f = f.f_back
    line = linecache.getline(W.__file__, f.f_lineno) if f else ""
    turned = " in (" in line or "'6.0' ==" in line or "machine == processor" in line and self is not f.f_locals["machine"]
    return self.w.call(sign, (o, self) if turned else (self, o), {}, X.truth)


I.It.compare = compare
I.It.__format__ = lambda self, spec: self.w.call("format", (self,), {}, lambda w: w.rng.choice(I.WORDS))
I.It.copy = method("copy")
I.It.release = property(lambda self: self.w.call(".release", (self,), {}, thing))
I.It.machine = property(lambda self: self.w.call(".machine", (self,), {}, machine))
STOP = [StopIteration, OSError, ValueError]


class Row(I.It):
    """An object that gives its members one by one, or by an index"""
    __iter__ = method("iter", lambda w: X.Steps(w))

    def __getitem__(self, i):
        return super().__getitem__(i) if type(i) is slice else self.w.call("[]", (self, i), {}, lambda w: w.member(w))


class Bare(M.Thing):
    """One without a length, which a list that is made of it would ask for as a hint: a limit of the entry"""
    __iter__ = method("iter", lambda w: X.Steps(w))


def row(*members):
    """An answer that is taken apart into so many names"""
    def f(w):
        r = w.rng
        l = [g(w) for g in members]
        k = r.random()
        if k < .04:
            l = l[:r.randrange(len(l) + 1)] if r.random() < .5 else l + [thing(w)]
        return tuple(l) if k < .85 else l if k < .9 else Row(w) if k < .96 else r.choice([None, 5, "ab", "abc", "abcde", b"abcd", {}])
    return f


def machine(w):
    return w.rng.choice(["ppc", "Power Macintosh", "x86_64", "arm64", "", "unknown", None]) if w.rng.random() < .75 else thing(w)


SYSTEMS = ["Linux", "Linux", "Darwin", "Darwin", "Windows", "Windows", "win32", "win32", "win16", "Microsoft", "Microsoft", "Microsoft Windows", "OpenVMS", "OpenVMS", "SunOS", "", "unknown"]
TEXT = ["", "", "0", "Windows", "Windows", "6.0", "6.0.6002", "10.0.22000", "5.1", "unknown", "7.3", "a b", "--"]


def system(w):
    return w.rng.choice(SYSTEMS) if w.rng.random() < .93 else thing(w)


def text(w):
    return w.rng.choice(TEXT) if w.rng.random() < .8 else thing(w)


def plain(w):
    """A text, a number or None, also a part of a version"""
    r = w.rng
    return r.choice([0, 5, 6, 10, 22000, True, None, "6", "0", ""])


NUMBERS = ["10", "0", "22000", "6", "4", "3", "5", "2", "3790", "1", "26100", "20348", "17763", "21999", "22001", "11", "7"]


def version(w):
    r = w.rng
    k = r.random()
    if k < .6:
        return ".".join(r.choice(NUMBERS) for _ in range(r.choice([3, 3, 3, 3, 1, 2, 4])))
    if k < .7:
        return ".".join(str(n) for n in r.choice([(10, 1, 0), (10, 0, 22000), (6, 4, 0), (6, 3, 0), (6, 2, 0), (6, 1, 0), (6, 0, 0), (5, 2, 3790), (5, 2, 0), (5, 1, 0), (5, 0, 0), (10, 0, 26100), (10, 0, 20348), (10, 0, 17763)]))
    return B.dotted(w)


class Win(I.It):
    """What getwindowsversion() gives"""
    product_type = property(method(".product_type", lambda w: w.rng.choice([1, 1, 1, 2, 3, True, None]) if w.rng.random() < .9 else thing(w), [AttributeError]))
    service_pack_major = property(method(".service_pack_major", lambda w: plain(w) if w.rng.random() < .8 else thing(w), [AttributeError]))
    platform_version = property(method(".platform_version", lambda w: None if w.rng.random() < .3 else row(plain, plain, plain)(w)))

    def __getitem__(self, i):
        n = {2: "[:2]", 3: "[:3]"}[i.stop]
        return self.w.call(n, (self,), {}, lambda w: tuple(plain(w) if w.rng.random() < .3 else w.rng.choice([10, 6, 5, 0, 1, 2]) for _ in range(i.stop if w.rng.random() < .97 else 1)))


def packs(w):
    return w.rng.choice(["", "Service Pack 2", "Service Pack ", "Service pack 1", "SP1", "Service Pack", b"Service Pack 1", ["a"], ("a",), None, 5]) if w.rng.random() < .8 else I.It(w)


VER = ["Microsoft Windows", " ", "[", "]", "Version 5.00.2195", "XP", "[Version 5.1.2600]", "[Version 6.0.6002]", ".", "\n", "\xe9", "2000", "\u0663", "10.0.19045.3693", " [Version 10.0.19045.3693]", "..", "_"]


def ver(w):
    r = w.rng
    k = r.random()
    if k < .5:
        return r.choice(["", "\r\n"]) + r.choice(["Microsoft Windows XP", "Microsoft Windows 2000", "Microsoft Windows", "Windows ME.", "a b c", "\xe9 \u4e2d 7.", "A B "]) + " " + r.choice(["[Version ", "[", "x [Ver ", "[V [ ", "[Versi\xf3n 1 "]) + r.choice(["5.1.2600", "6.0.", "10.0.19045", "\u0663.1", ".", "a"]) + r.choice(["]", "]\n", "", "] ]"])
    if k < .85:
        return "".join(r.choice(VER) for _ in range(r.randrange(8)))
    return I.Word(w, "Microsoft Windows XP [Version 5.1.2600]") if r.random() < .3 else r.choice([None, 5, b"a b [V 1]", "", bytearray(b"a")]) if r.random() < .5 else Strip(w)


class Strip(I.It):
    strip = method("strip", lambda w: ver(w) if w.rng.random() < .8 else thing(w))


def info(w):
    """What the program uname -p gives"""
    r = w.rng
    return r.choice(["x86_64\n", "", " a b \n", "unknown", "\x1f\u2003i386\x85"]) if r.random() < .7 else Strip(w) if r.random() < .5 else r.choice([None, 5, b" a\n", bytearray(b"\x1ca "), ["a"]])


class Service(I.It):
    exec_query = method("exec_query", lambda w: answer(w), [OSError])


def answer(w):
    r = w.rng
    k = r.random()
    if k < .85:
        return "\0".join(r.choice(KEYS + ["x", ""]) + r.choice(["=", "=", "=", "==", ""]) + r.choice(["1", "0", "a=b", "", "10.0.22000"]) for _ in range(r.randrange(1, 8)))
    return r.choice([None, 5, b"a", bytearray(b"a"), ""])


KEYS = ["Version", "ProductType", "Architecture", "Caption"]


def wmi_args(w):
    r = w.rng
    t = r.choice(["OS", "CPU", "CPU", "os", ""]) if r.random() < .8 else r.choice([None, 5, 5.0, ["OS"], {}, ("OS",), ("OS", ["a"]), I.Word(w, "OS"), I.It(w), bytearray(b"OS")])
    return [t, *(r.choice(KEYS) if r.random() < .93 else I.Word(w, r.choice(KEYS)) if r.random() < .5 else thing(w) for _ in range(r.randrange(5)))]


def wmi(w):
    return Service(w) if w.rng.random() < .9 else w.rng.choice([None, 0, 5, "a", [], ["a"]])


def digits(w):
    r = w.rng
    return r.choice(["1", "1", "2", "3", 1, 2, " 1 ", "0", "a", "", None, "1" * 4301, True]) if r.random() < .85 else I.It(w)


def pack(w):
    return w.rng.choice(["0", "1", "", None, 0, 2, "0 "]) if w.rng.random() < .8 else thing(w)


def architectures(w):
    r = w.rng
    one = lambda w: w.rng.choice(["0", "1", "3", "4", "5", "9", "12", "13", "-1", "-13", "-14", "a", "", None, 9, 12, True, " 9 "]) if w.rng.random() < .9 else I.It(w)
    w.member = one
    return row(one)(w) if r.random() < .7 else r.choice([(), [], None, 5, "9", "", b"\x09"]) if r.random() < .6 else Row(w)


class Lib(I.It):
    """libc.so with its function"""


class Found(I.It):
    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v)) if n == "argtypes" else super().__setattr__(n, v)

    __call__ = method("call", lambda w: w.rng.choice([0, 1, 5, 92, False]) if w.rng.random() < .9 else thing(w))


setattr(Lib, "__system_property_get", property(method(".__system_property_get", Found, [AttributeError])))


class Coded(I.It):
    decode = method("decode", thing)


def held_bytes(w):
    """What a property is; int() of digits or letters beyond ASCII is a limit of the entry"""
    r = w.rng
    last = next((c for c in reversed(w.log) if c[0] == "call"), None)
    sdk = last is not None and val(b"ro.build.version.sdk") in last[1]
    return r.choice([b"", b"14", b"34", b"1", bytearray(b"1"), b"x"] + ([] if sdk else [b"\xe9", b"\xe4\xb8\xad", b"\xf0\x9f", b"a\xff\xfe", b"\xed\xa0\x80"])) if r.random() < .85 else Coded(w)


class Buffer(I.It):
    value = property(method(".value", held_bytes))


class Args(I.It):
    """What parse_args gives"""
    terse, aliased = property(method(".terse", X.truth)), property(method(".aliased", X.truth))
    args = property(method(".args", lambda w: w.rng.sample(["terse", "nonaliased"], w.rng.randrange(3)) if w.rng.random() < .8 else w.rng.choice([(), ("terse",), "nonaliased", "", None, 5, {"terse": 1}, {"nonaliased": None, 1: 2}, {}, b"terse", bytearray(b"nonaliased"), 0.0, 1.5, [I.It(w), "terse"], I.It(w)])))


class Parser(I.It):
    add_argument, parse_args = method("add_argument"), method("parse_args")


def key(w):
    """A key for uname_result; an object is asked for its __index__"""
    r = w.rng
    part = lambda: r.choice([None, None, 0, 1, 2, 5, 6, 7, -1, -6, -7, 10 ** 30, -10 ** 30, True, "a", I.It(w)] if r.random() < .5 else [None, 1, 2, 3, -1, -2, 5])
    return slice(part(), part(), part() if r.random() < .6 else r.choice([None, 1, -1, 2, -2, 0])) if r.random() < .5 else r.choice([*range(-8, 8), True, None, "a", (1,), ["a"], 10 ** 30, b"a"]) if r.random() < .8 else I.It(w)


OSLINES = ["NAME", "ID", "a", "A_1", "=", "=", "\"", "'", "\\", "\\\"", "\\$", "\\`", "\\\\", "x y", "\n", "", " ", "$", "\xe9", "`", "#", "PRETTY_NAME", "="]


def line(w):
    r = w.rng
    k = r.random()
    if k < .5:
        q = r.choice(["", "\"", "'"])
        return r.choice(["NAME", "ID", "VERSION_ID", "ID", "x"]) + "=" + q + "".join(r.choice(OSLINES[7:]) for _ in range(r.randrange(5))) + (q if r.random() < .9 else "") + r.choice(["\n", "\n", "", "\n\n"])
    if k < .9:
        return "".join(r.choice(OSLINES) for _ in range(r.randrange(8)))
    return I.Word(w, r.choice(["ID='b'\n", "x"])) if r.random() < .5 else r.choice([None, 5, b"a=b", bytearray(b"a=b"), ["a"]])


class File(I.It):
    __enter__ = method("__enter__", lambda w: File(w) if w.rng.random() < .8 else thing(w))
    __iter__ = method("iter", lambda w: X.Steps(w))

    def __exit__(self, t, e, tb):
        # what with looks at, a truth value, for each of the errors
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0, None, True, 1, "a"]))


class Tree(I.It):
    __getitem__ = method("[]", text, [KeyError])


SYSV = ["3.15", ".2", "3.15.2", " ", "(", ")", "#", "main", ", ", ",", "Dec  6 2026", "15:11:52", "[", "]", "GCC 15.2.0", "free-threading build ", "PyPy", "[PyPy 7.3", "+", "\n", "\xe9", "a.b.c", "_"]


def sysv(w):
    r = w.rng
    k = r.random()
    if k < .75:
        return r.choice(["3.15.2", "3.15", "2.7.18+", "3", "3.15.0rc1", "\xe93.1", "3.1.4.1"]) + r.choice([" ", "", "  \n", "\u2003"]) + r.choice(["", "", "", "free-threading build ", "free-threading build", "free-threading build \n "]) + "(" + r.choice(["", "#", "##"]) + r.choice(["main", "tags/v3.15.2:5e58eaa", "a)", "", "1"]) \
            + r.choice(["", ", Dec  6 2026", ", Dec  6 2026, 15:11:52", ",Dec 1,1:2", ", ", ", , 15:11", ", Dec 1, ", ", \xe9 1, 2:3", ", a, b, c"]) + ")" + r.choice([" ", "\n", ""]) + r.choice(["[GCC 15.2.0]", "[PyPy 7.3.1]", "[PyPy 7.3 with GCC]", "[C", "[]", "[PyPy ]", "[a]]", "GCC"])
    if k < .87:
        return "".join(r.choice(SYSV) for _ in range(r.randrange(9)))
    return r.choice([5, 5.0, b"3.15 (a) [b]", bytearray(b"a"), ["a"], {}, (), ("a", "PyPy"), "", True, ("a", ["b"])]) if r.random() < .6 else I.Word(w, "3.15 (main) [GCC]") if r.random() < .6 else A.deep(w) if r.random() < .5 else I.It(w)


def flag(w):
    return w.rng.choice([True, False, 0, 1, 1.0, "", "a", None]) if w.rng.random() < .8 else w.rng.choice([["a"], {}, ("a",), ("a", ["b"]), I.It(w), I.Word(w, "a"), bytearray(b"")])


def one(w):
    """An argument of _platform"""
    r = w.rng
    return r.choice(["Linux", " a b ", "", "unknown", "x/y\\z:;\"()", "-", "--a--", "unknown-", "\u2003", "a-", "unk", "nown", "unununknownknown", "\xe9"]) if r.random() < .85 else r.choice([None, 5, b"a ", b"", ["a"], [], (), {}, {"a": 1}, I.Word(w, " a "), I.It(w), Strip(w), Strip(w)])


def numbered(w):
    """A new dict as an answer: it has a number, so that a copy is told from it"""
    d = {"ID": "b"} if w.rng.random() < .8 else {}
    w.more += [["object %d" % len(REFS), holds(d)], ["the next object", {"i": len(REFS) + 1}]]
    REFS.append(d)
    return d


PLATFORMS = {"uname": ["linux", "linux", "win32", "win32", "darwin", "android", "ios", "OpenVMS", "win16"], "_syscmd_ver": ["win32", "win32", "win16", "dos", "linux"], "ios_ver": ["ios", "ios", "ios", "linux"], "android_ver": ["android"] * 4 + ["linux"], "_sys_version": ["linux", "linux", "linux", "java1.8", "java"],
             "platform": ["linux", "ios", "darwin"], "_Processor.get": ["win32", "OpenVMS", "ios", "linux", "", "subprocess", "from_subprocess"]}
OPS = {"_syscmd_ver": 10, "_wmi_query": 8, "list(_wmi_query)": 8, "_win32_ver": 20, "win32_ver": 8, "_mac_ver_xml": 6, "mac_ver": 2, "ios_ver": 6, "android_ver": 10, "_platform": 8, "_get_machine_win32": 8, "_Processor.get": 3, "_Processor.get_win32": 5, "_Processor.get_OpenVMS": 4, "_Processor.get_ios": 3,
       "_Processor.from_subprocess": 4, "uname_result.processor": 2, "uname_result.__iter__": 2, "uname_result.__len__": 1, "uname_result.__reduce__": 1, "uname_result.__getitem__": 10, "uname_result._make": 5, "uname": 30, "_sys_version": 20, "platform": 25, "_parse_os_release": 12, "freedesktop_os_release": 10, "_parse_args": 3, "_main": 6}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
LEFT = {"_syscmd_ver": ("system", "release", "version", "supported_platforms"), "win32_ver": ("release", "version", "csd", "ptype"), "mac_ver": ("release", "versioninfo", "machine"), "ios_ver": ("system", "release", "model", "is_simulator"),
        "android_ver": ("release", "api_level", "manufacturer", "model", "device", "is_emulator"), "_sys_version": ("sys_version",), "platform": ("aliased", "terse"), "_main": ("args",)}
GIVE = {("_syscmd_ver", "supported_platforms"): lambda w: w.rng.choice([("linux",), ["win32"], (), "win32 dos", None, 5, {"linux": 1, "win32": 0}, {5: "linux"}, {}, b"linux win32", bytearray(b"dos"), 0.0, 1.5]) if w.rng.random() < .8 else I.It(w), ("android_ver", "api_level"): lambda w: digits(w) if w.rng.random() < .6 else thing(w), ("_sys_version", "sys_version"): lambda w: sysv(w) if w.rng.random() < .9 else None,
        ("platform", "aliased"): flag, ("platform", "terse"): flag}


class Sys(types.SimpleNamespace):
    pass


def gen_case(rng):
    op = rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    r = rng
    env = {k: r.choice(["", "", "AMD64", "x"]) for k in ("PROCESSOR_ARCHITEW6432", "PROCESSOR_ARCHITECTURE", "PROCESSOR_IDENTIFIER", "x") if r.random() < .5}
    now = Sys(platform=r.choice(PLATFORMS.get(op, ["linux", "win32", "ios"])), executable=r.choice(["", "/usr/bin/python3", None]), version=sysv(w) if r.random() < .3 else "3.15.2 (main, Dec  6 2026, 15:11:52) [GCC 15.2.0]",
              implementation=types.SimpleNamespace(_multiarch=r.choice(["arm64-iphoneos", "arm64-iphonesimulator", "simulator", "", "simulatorx"])))
    attrs = [["sys.platform", now.platform], ["sys.executable", val(now.executable)], ["sys.version", val(now.version)], ["os.environ", val(env)], ["sys.implementation._multiarch", now.implementation._multiarch]]
    for n in "_git", "_mercurial":
        if r.random() < .35:
            setattr(now, n, row(text, text, text)(w))
            attrs.append(["sys." + n, val(getattr(now, n))])
    if r.random() < .3:
        w.sets = [(now, "sys.", [lambda w: ("platform", r.choice(PLATFORMS.get(op, ["linux", "win32", "ios"])))])]
    left, kw, a = [], {}, []
    for n in LEFT.get(op, ()):
        if r.random() < .4:
            left.append(None)
        else:
            kw[n] = GIVE.get((op, n), text if op != "_main" else thing)(w)
            left.append([kw[n]])
    lost = lambda n: kw.get(n, False)
    if op in ("_wmi_query", "list(_wmi_query)"):
        a = wmi_args(w)
    elif op == "_win32_ver":
        a = [text(w), packs(w), text(w)]
    elif op == "_platform":
        a = [one(w) for _ in range(r.randrange(6))]
    elif op == "_parse_os_release":
        w.member = line
        a = [r.choice([[line(w) for _ in range(r.randrange(6))], tuple(line(w) for _ in range(3)), Row(w), Row(w), Row(w), None, 5, "a=b", b"ab"])]
    elif op == "_parse_args":
        a = [r.choice([None, [], ["terse"], thing(w)])]
    elif op == "uname_result.__getitem__":
        a = [key(w)]
    elif op == "uname_result._make":
        w.member = text
        x = row(system, text, text, text, machine)(w)
        a = [Bare(w) if type(x) is Row else x]
    caches = [{}, {}]
    old = lambda: thing(w) if r.random() < .8 else None
    if op == "_sys_version" and r.random() < .3:
        k = kw.get("sys_version")
        k = now.version if k is None else k
        caches[0].update({k if type(k) is str and r.random() < .7 else r.choice(["a", 5, ()]): old()})
    if op == "platform" and r.random() < .4:
        t = lambda x: x if type(x) in (bool, int, float, str, type(None)) and r.random() < .7 else r.choice([True, 0, "a"])
        caches[1].update({(t(lost("aliased")), t(lost("terse"))): old() for _ in range(r.randrange(1, 3))})
    release = thing(w) if op != "freedesktop_os_release" else None if r.random() < .7 else r.choice([{"ID": "a"}, I.It(w)])
    kept = thing(w) if op != "uname" or r.random() < .1 else None
    service = wmi(w)
    self_ = [system(w), text(w), text(w), text(w), machine(w)]
    u = U(*self_)
    if r.random() < .4:
        u.__dict__["processor"] = thing(w)
        attrs.append(["self.processor", val(u.__dict__["processor"])])
    attrs += [["self", [val(v) for v in self_]]]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    start = [*caches, release] if type(release) is dict else [*caches]
    attrs += [["object %d" % i, holds(x)] for i, x in enumerate(start)]
    REFS.extend(start)
    attrs += [["_sys_version_cache", val(caches[0])], ["_platform_cache", val(caches[1])], ["_os_release_cache", val(release)], ["_uname_cache", val(kept)], ["_wmi", val(service)], ["the next object", {"i": len(REFS)}], *w.more]
    w.more = []
    w.bad, w.hashes, w.unm = bad, True, op != "platform"  # the message for a tuple names the tuple
    w.ends = r.choice([.1, .3])
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    sub = types.SimpleNamespace(DEVNULL=B.DEVNULL, CalledProcessError=B.CalledProcessError, check_output=call("subprocess.check_output", ver if op == "_syscmd_ver" else info, [OSError, FileNotFoundError, B.CalledProcessError]))

    def failing(n, give):
        """An OSError has an errno, which the state has too"""
        def f(*z, **k):
            try:
                return w.call(n, z, k, give, [OSError, FileNotFoundError])
            except OSError as e:
                e.errno = w.rng.choice([None, 2, 13, 1, 5, 104, 32, 110, 11, "x", True, -3])
                if e.errno is not None:
                    w.script[-1][2].append(["error.errno", val(e.errno)])
                else:
                    w.script[-1][2].append(["error.errno", None])
                raise
        return f

    if op == "freedesktop_os_release":
        File.__exit__ = lambda self, t, e, tb: failing("__exit__", lambda w: w.rng.choice([None, False, 0, None, True, 1, "a"]))(self, e)
        File.__enter__ = lambda self: failing("__enter__", lambda w: File(w) if w.rng.random() < .8 else thing(w))(self)
    else:
        File.__enter__ = method("__enter__", lambda w: File(w) if w.rng.random() < .8 else thing(w))
        File.__exit__ = lambda self, t, e, tb: self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, False, 0, None, True, 1, "a"]))
    os_ = types.SimpleNamespace(environ=env, path=types.SimpleNamespace(exists=call("os.path.exists", X.truth)), uname=call("os.uname", row(system, text, text, text, machine) if r.random() < .5 else lambda w: r.choice([("", "", "", "", "")] * 6 + [Row(w)]) if r.random() < .8 else thing(w), [AttributeError]))
    w.member = w.member if op in ("_parse_os_release", "uname_result._make") else version if op == "_win32_ver" else text
    modules = {"subprocess": sub, "plistlib": types.SimpleNamespace(load=call("plistlib.load", lambda w: Tree(w) if r.random() < .6 else {k: text(w) for k in r.sample(["ProductVersion", "ProductVersion", "a"], 2)} if r.random() < .8 else {})),
               "winreg": types.SimpleNamespace(HKEY_LOCAL_MACHINE=Const("winreg.HKEY_LOCAL_MACHINE"), OpenKeyEx=call("winreg.OpenKeyEx", lambda w: B.Key(w) if r.random() < .95 else None, [OSError, FileNotFoundError]), QueryValueEx=call("winreg.QueryValueEx", B.value, [OSError, FileNotFoundError])),
               "_ios_support": types.SimpleNamespace(get_platform_ios=call("_ios_support.get_platform_ios", lambda w: None if r.random() < .3 else row(text, text, text, thing)(w))), "vms_lib": types.SimpleNamespace(getsyi=call("vms_lib.getsyi", row(thing, lambda w: r.choice([127, 128, 129, 5, True, "a", None]) if r.random() < .8 else thing(w)))),
               "ctypes": types.SimpleNamespace(CDLL=call("CDLL", lambda w: Lib(w) if r.random() < .96 else I.known(w)), c_char_p=Const("c_char_p"), create_string_buffer=call("create_string_buffer", lambda w: Buffer(w) if r.random() < .97 else I.known(w))),
               "sys": types.SimpleNamespace(getwindowsversion=call("getwindowsversion", Win)), "argparse": types.SimpleNamespace(ArgumentParser=call("argparse.ArgumentParser", Parser))}
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(W) or n == "re":  # C code asks for re with the names of its caller
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", ("sys.getwindowsversion" if n == "sys" else n,), {}, thing, [ImportError, ModuleNotFoundError])
        return modules[n]
    three = row(system, text, version)
    six = row(system, text, text, version, machine, machine)

    def uname6(w):
        x = six(w)
        if type(x) in (tuple, list) and len(x) == 6 and A.held(x[4]) and A.held(x[5]):
            x = type(x)([*x[:5], "x86_64"])  # == of two containers is a limit of the entry
        return x

    def query(w):
        if op == "_get_machine_win32":
            return architectures(w)
        return row(text, text)(w) if op == "_Processor.get_win32" else row(version, digits, text, pack, pack)(w)
    calls = {"_syscmd_ver": {"_norm_version": text}, "_win32_ver": {"_wmi_query": query, "_syscmd_ver": row(text, text, version)}, "win32_ver": {"_win32_ver": row(version, text, text, X.truth)}, "mac_ver": {"_mac_ver_xml": lambda w: None if r.random() < .5 else thing(w)},
             "_get_machine_win32": {"_wmi_query": query}, "_Processor.get_win32": {"_wmi_query": query, "_get_machine_win32": thing},
             "uname": {"_node": text, "win32_ver": row(text, text, text, text), "_get_machine_win32": thing, "_syscmd_ver": three, "android_ver": thing, "ios_ver": row(system, text, text, thing), "_unknown_as_blank": text},
             "platform": {"uname": uname6, "system_alias": row(system, text, version), "ios_ver": row(system, text, text, thing), "mac_ver": lambda w: row(text, text, text)(w) if r.random() < .8 else Row(w), "win32_ver": row(text, text, text, text), "libc_ver": row(text, text), "architecture": row(text, text), "_platform": thing},
             "freedesktop_os_release": {"_parse_os_release": lambda w: numbered(w) if r.random() < .7 else r.choice([None, 5, "a", b"a", (), I.It(w)])}, "_main": {"_parse_args": lambda w: Args(w) if r.random() < .96 else I.known(w), "platform": thing, "print": thing}}.get(op, {})
    names = [(W, "os", os_), (W, "sys", now), (W, "_sys_version_cache", caches[0]), (W, "_platform_cache", caches[1]), (W, "_os_release_cache", release), (W, "_uname_cache", kept), (W, "_wmi", service), (builtins, "__import__", bring),
             (W, "open", failing("open", lambda w: File(w) if r.random() < .96 else None)), *((W, n, failing(n, g) if n == "_parse_os_release" else call(n, g, {"_unknown_as_blank": STOP, "_wmi_query": [OSError], "_syscmd_ver": [ValueError]}.get(n))) for n, g in calls.items())]
    proc = W._Processor
    if op.startswith("uname_result"):
        names.append((W, "_Processor", types.SimpleNamespace(get=call("_Processor.get", lambda w: r.choice(["unknown", "x", ""]) if r.random() < .7 else thing(w)))))
    if op == "_Processor.get":
        proc = type("_Processor", (proc,), {n: staticmethod(call("_Processor." + n)) for n in ("get_win32", "get_OpenVMS", "get_ios", "from_subprocess")})
    f = {"_Processor": lambda: getattr(proc, op.split(".")[1]), "uname_result": lambda: (lambda: u.processor) if op.endswith("processor") else getattr(u if op != "uname_result._make" else U, op.split(".")[1])}.get(op.split(".")[0], lambda: vars(W)["_wmi_query" if "_wmi" in op else op])()
    if op == "list(_wmi_query)":
        f = lambda *z: list(W._wmi_query(*z))
    sys.set_int_max_str_digits(4300)
    missing = None
    end = []
    try:
        with Patch(*names):
            try:
                x = f(*a, **kw)
            finally:
                builtins.__import__ = importer
                end = [vars(W)[n] for n in ("_uname_cache", "_os_release_cache", "_sys_version_cache", "_platform_cache", "_wmi")]
        sys.set_int_max_str_digits(0)
        if op in ("uname", "_parse_os_release", "freedesktop_os_release") and type(x) in (U, dict) and x is not kept and not any(x is y for y in REFS) and not any(c[0] == "copy" for c in w.log):
            REFS.append(x)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        if type(e) is KeyError and "_wmi" in op and e.args:
            missing = [val(e.args[0])]
        res = ["exc", [k.__name__ for k in type(e).__mro__], "" if missing else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if any(c[0] == "split" and r[0] == "ok" and (type(r[1]) is dict and "o" in r[1] or type(r[1]) is list and not all(type(x) is str or type(x) is dict and ("u" in x or x == {"m": "tuple"}) for x in r[1])) for c, r in zip(w.log, w.script)):
        return None  # the split of an object gives texts, a limit of the entries
    after = [[val(x)] for x in end] + [[holds(REFS[i])] if i < len(REFS) else None for i in range(4)] + [[val(u.__dict__["processor"])] if "processor" in u.__dict__ else None, missing]
    return {"mod": "textlibs", "fn": "pm.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script,
            "names": ["_uname_cache", "_os_release_cache", "_sys_version_cache", "_platform_cache", "_wmi", "object 0", "object 1", "object 2", "object 3", "self.processor", "the missing key"], "_py": [res, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
