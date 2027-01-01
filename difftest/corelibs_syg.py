"""Settings of the interpreter and questions about an object, Python/sysmodule.c: lean/PyLean/CoreLibs/Syg against the functions of sys.

Each setting is read, set, read again and put back in one case. Other threads stand still with a few calls open while the recursion limit is changed."""

import struct
import sys
import threading

import common
from corelibs_cln import build

shim = build("corelibs_sya_shim")
COUNT = {}
RESULT = {}


class Sub(str):
    pass


SUBS = [Sub, type("N" * 500, (str,), {}), type("é" * 300, (str,), {}), type("a" + "é" * 300, (str,), {}), type("日本" * 80, (str,), {"__module__": "m"})]
READY, STOP = threading.Semaphore(0), threading.Event()


def stand(n):
    if n:
        return stand(n - 1)
    READY.release()
    STOP.wait()


for n_ in (0, 5, 40):
    threading.Thread(target=stand, args=(n_,), daemon=True).start()
    READY.acquire()


def told(e):
    return "%s: %s" % (type(e).__name__, e)


def tell(e):
    return [type(e).__name__, str(e)]


def outcome(f):
    try:
        return str(f())
    except Exception as e:
        return told(e)


def error(rng):
    return rng.choice([TypeError("t"), SubTypeError("s"), ValueError("v"), KeyError("k"), AttributeError("a"), OverflowError("")])


class SubTypeError(TypeError):
    pass


serial = [0]


def strings(rng, fn, c):
    if fn == "default":
        return [sys.getdefaultencoding()]
    if fn in ("encoding", "errors"):
        t = c["text"] = rng.choice(["utf-8", "utf-8", "UTF-8", "utf8", "cp1252", "latin-1", "", "é", "strict", "surrogateescape", "utf-8 "])
        r = shim.fs(fn == "errors", t)
        if t == "utf-8" and fn == "encoding":
            return [r if r is sys.getdefaultencoding() else "another object"]
        return ["interned " + r if sys._is_interned(r) and sys.intern("".join(list(t))) is r else r]
    serial[0] += 1
    t = "interned%d" % serial[0]
    c["first"] = rng.random() < 0.5
    first = None if c["first"] else sys.intern("".join(list(t)))
    c["exact"] = rng.random() < 0.7
    s = "".join(list(t)) if c["exact"] else rng.choice(SUBS)(t)
    c["type"] = type(s).__name__
    try:
        r = sys.intern(s)
        return ["same" if r is s else "first" if r is first else "?"]
    except TypeError as e:
        return [told(e)]


def questions(rng, fn, c):
    if fn == "interned":
        serial[0] += 1
        s = "asked%d" % serial[0]
        c["n"] = int(rng.random() < 0.5)
        if c["n"]:
            s = sys.intern(s)
        elif rng.random() < 0.3:
            s = rng.choice(SUBS)(s)
        return [str(sys._is_interned(s))]
    if fn == "immortal":
        o, c["n"] = rng.choice([(None, 1), (True, 1), (5, 1), ((), 1), (int, 1), ("a", 1), (b"", 1), ([], 0), (10 ** 40, 0), (object(), 0), (Sub("x"), 0), ({1}, 0), (Sub, 0)])
        return [str(sys._is_immortal(o))]
    o = object()
    start = sys.getrefcount(o)
    k = rng.randrange(50)
    more = [o] * k
    c["n"] = start + k
    return [str(sys.getrefcount(o))]


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def settings(rng, fn, c):
    if fn == "switch":
        old = sys.getswitchinterval()
        c["old"] = 5000
        sys.setswitchinterval(0.005)
        # A value that does not fit into an unsigned long has no answer in C.
        x = rng.choice([0.005, 0.01, 1, 2, 1e-6, 1e-7, 9.9e-7, 0.0, -0.0, 0, -1, -1e-300, 5e-324, 1e-320, float("-inf"), True, 1e12, 1.8e13, rng.random(), rng.random() * 10 ** rng.randrange(-8, 13), -rng.random(), rng.randrange(1, 10 ** 6) * 1e-6])
        c["bits"] = bits(float(x))
        try:
            return [outcome(lambda: sys.setswitchinterval(x)), str(bits(sys.getswitchinterval()))]
        finally:
            sys.setswitchinterval(old)
    if fn == "limit":
        def deep(n):
            if n:
                return deep(n - 1)
            t = shim.threads()
            c["limit"], c["thread"], c["others"] = t[0], t[1], t[2:]
            d = t[1][0] - t[1][1]
            c["n"] = rng.choice([1000, 2000, 10 ** 5, 2 ** 31 - 1, 500, d, d, d - 1, d + 1, d + 2, 1, 0, -1, -2 ** 31, rng.randrange(1, 400), 100, 200])
            return shim.limit(sys.setrecursionlimit, c["n"])
        r, t = deep(rng.choice([0, 1, 10, 100, 150]))
        return [told(r) if isinstance(r, Exception) else str(r), str(t[0])] + ["%d %d" % p for p in t[1:]]
    if fn == "origin":
        old = c["old"] = rng.choice([0, 0, 3])
        sys.set_coroutine_origin_tracking_depth(old)
        c["n"] = rng.choice([0, 1, 5, -1, -2 ** 31, 2 ** 31 - 1, rng.randrange(-3, 50)])
        try:
            return [outcome(lambda: sys.set_coroutine_origin_tracking_depth(c["n"])), str(sys.get_coroutine_origin_tracking_depth())]
        finally:
            sys.set_coroutine_origin_tracking_depth(0)
    if fn == "dlopen":
        old = sys.getdlopenflags()
        c["n"] = rng.choice([0, 1, 2, 257, -1, 2 ** 31 - 1, -2 ** 31, rng.randrange(1000)])
        try:
            return [outcome(lambda: sys.setdlopenflags(c["n"])), str(sys.getdlopenflags())]
        finally:
            sys.setdlopenflags(old)
    flags, old = sys.flags, sys.get_int_max_str_digits()
    c["old"], c["flags"] = old, list(map(str, shim.items(flags)))
    c["lost"] = rng.random() < 0.08
    c["pos"] = rng.choice([0, 1, 17, 18, 21, rng.randrange(22)])
    c["n"] = n = rng.choice([0, 640, 639, 641, 1, -1, 4300, 5000, 10 ** 6, 2 ** 31 - 1, -2 ** 31, rng.randrange(600, 700)])
    values = shim.items(flags)
    try:
        if c["lost"] and fn != "flag":
            del sys.flags
        else:
            c["lost"] = False
        if fn == "digits":
            r = outcome(lambda: sys.set_int_max_str_digits(n))
        else:
            r = outcome(lambda: shim.flag(["flagobj", "flagint", "flag"].index(fn), c["pos"], n))
        new = getattr(sys, "flags", flags)
        out = [r, str(sys.get_int_max_str_digits()), str(shim.configdigits())] + list(map(str, shim.items(new)))
        if fn != "flag" and (new is flags) != (":" in r) or fn != "flag" and shim.items(flags) != values:
            out.append("the old object")
        return out
    finally:
        sys.flags = flags
        if fn == "flag":
            shim.flag(2, c["pos"], values[c["pos"]])
        if sys.get_int_max_str_digits() != old:
            sys.set_int_max_str_digits(old)
            sys.flags = flags


class Index:
    def __index__(self):
        return 7


class Big(int):
    pass


class Meta(type):
    pass


BUILTIN = [1, 10 ** 50, "a", "é" * 9, [], [1, 2], (), {}, {1: 2}, set(), int, type, object, Sub, Meta("M", (), {}), None, 2.5, len, sys, b"xy", lambda: 1]


def size(rng, c):
    c["lookup"], c["call"] = ["ok", "m"], ["ok", "r"]
    if rng.random() < 0.4:
        o = rng.choice(BUILTIN)
        c["ssize"] = ["ok", str(type(o).__sizeof__(o))]
    else:
        r = rng.choice([0, 1, 40, True, Big(9), 2 ** 62, 2 ** 63 - 1, 2 ** 63, -2 ** 63 - 1, -1, -5, -2 ** 63, "a", None, 2.5, Index(), 10 ** 5000, error(rng), error(rng), error(rng)])

        class Plain:
            def __sizeof__(self):
                if isinstance(r, Exception):
                    raise r
                return r

        class Slots(Plain):
            __slots__ = ()

        class Empty:
            __slots__ = ()
            __sizeof__ = Plain.__sizeof__

        class List(list):
            __slots__ = ()
            __sizeof__ = Plain.__sizeof__

        class Getter:
            def __get__(self, o, t=None):
                if fails is not None:
                    raise fails
                return lambda: Plain.__sizeof__(None)

        class Looked:
            __sizeof__ = Getter()

        class MetaSize(type):
            def __sizeof__(self):
                return Plain.__sizeof__(None)

        fails = error(rng) if rng.random() < 0.5 else None
        o = rng.choice([Plain, Plain, Slots, Empty, List, Looked, lambda: MetaSize("X", (), {})])()
        if type(o) is Looked and fails is not None:
            c["lookup"] = tell(fails)
        if isinstance(r, Exception):
            c["call"], c["ssize"] = tell(r), ["ok", "0"]
        elif not isinstance(r, int):
            c["ssize"] = ["TypeError", "an integer is required"]
        elif not -2 ** 63 <= r < 2 ** 63:
            c["ssize"] = ["OverflowError", "Python int too large to convert to C ssize_t"]
        else:
            c["ssize"] = ["ok", str(int(r))]
    c["static"] = type(o) is type and not o.__flags__ >> 9 & 1
    c["pre"] = shim.pre(type(o))
    # Most calls are as documented; the others have too many arguments, none, an unknown name or one that is given twice.
    d = rng.choice(["the default", "None"])
    if rng.random() < 0.8:
        c["args"], c["kwds"] = rng.choice([(["o"], []), (["o"], []), (["o", d], []), (["o"], [["default", d]]), ([], [["object", "o"]]), ([], [["default", d], ["object", "o"]])])
    else:
        c["args"] = ["o", d, "x", "y"][:rng.choice([0, 0, 1, 1, 2, 3, 4])]
        names = rng.sample(["object", "default", "dflt", "defaul", "x", "obj", "é", "n" * 300], rng.choice([0, 1, 1, 2, 3]))
        c["kwds"] = [[n, "o" if n == "object" else "%d" % i] for i, n in enumerate(names)]
    value = {"o": o, "None": None}
    args, kwds = [value.get(a, a) for a in c["args"]], {k: value.get(a, a) for k, a in c["kwds"]}
    return [outcome(lambda: sys.getsizeof(*args, **kwds))]


def gen_case(rng):
    fn = rng.choice(["default", "encoding", "errors", "intern", "intern", "interned", "immortal", "refcount", "switch", "switch", "limit", "limit", "limit", "origin", "dlopen", "digits", "digits", "flagobj", "flagint", "flag", "sizeof", "sizeof", "sizeof", "sizeof"])
    c = {"mod": "corelibs", "fn": "syg." + fn}
    if fn in ("default", "encoding", "errors", "intern"):
        r = strings(rng, fn, c)
    elif fn in ("interned", "immortal", "refcount"):
        r = questions(rng, fn, c)
    elif fn == "sizeof":
        r = size(rng, c)
    else:
        r = settings(rng, fn, c)
    n = COUNT.setdefault(fn, [0, 0])
    n[0] += 1
    n[1] += "Error: " not in r[0]
    RESULT[id(c)] = {"ok": r}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        STOP.set()
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
