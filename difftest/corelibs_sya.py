"""The attributes of the module sys for C code, its hooks and the handled exception, Python/sysmodule.c:79-922: lean/PyLean/CoreLibs/Sya and Syh against the C functions.

The functions for C code work on a dict of the test in the place of the dict of sys, for the time of one call. breakpointhook(), displayhook(), excepthook(), exception(), exc_info(), unraisablehook() and exit() are called as sys has them, with streams,
modules and objects that note what is done to them and raise when the case says so; the case tells the model what these things answer. All settings are put back after each call."""

import builtins
import ctypes
import os
import subprocess
import sys
import traceback
import types
import warnings

import common
from corelibs_cln import build

shim = build("corelibs_sya_shim")
NULL = shim.NULL
COUNT = {}
RESULT = {}
LOG = []
# What -E and -I set at the start; Py_GETENV() reads it.
IGNORE = ctypes.c_int.in_dll(ctypes.pythonapi, "Py_IgnoreEnvironmentFlag")
ATTRS = ["getAttr", "getAttrString", "getOptional", "getOptionalString", "getObject", "setObject", "setAttr", "setObjectStr", "setString", "clear"]


class Sub(str):
    pass


class SubEncode(UnicodeEncodeError):
    pass


Long = type("N" * 600, (), {"__module__": "some.module"})


def tell(e):
    return [type(e).__name__, str(e)]


def told(e):
    return "%s: %s" % (type(e).__name__, e)


def error(rng):
    return rng.choice([ValueError("v"), KeyError("k"), TypeError("t"), RuntimeError(""), AttributeError("a"), ImportError("i"), OSError(2, "o"), SystemExit(3), KeyboardInterrupt(), UnicodeDecodeError("utf-8", b"x", 0, 1, "r")])


class Bad:
    """A key that has the hash of a name and raises when it is compared"""
    def __init__(self, name, exc):
        self.name, self.exc = name, exc

    def __hash__(self):
        return hash(self.name)

    def __eq__(self, other):
        raise self.exc


WORDS = ["stdout", "ps1", "path", "a_b", "name with blank", "日本", "é!", "x" * 300, "last_exc"]


def fresh(t):
    """A str that is not interned"""
    return "".join([t[:1], t[1:]])


def attrs(rng):
    fn = rng.choice(ATTRS)
    c = {"mod": "corelibs", "fn": "sya." + fn}
    text = rng.choice(WORDS)
    name = text.encode()
    c["nameerr"] = None
    if rng.random() < 0.06:
        name = rng.choice([b"\xff", b"ab\xc3", b"\xed\xa0\x80"])
        try:
            name.decode()
        except UnicodeDecodeError as e:
            c["nameerr"] = tell(e)
        text = name.decode("utf-8", "replace")
    key = fresh(text)
    if rng.random() < 0.3:
        key = sys.intern(key)
    elif rng.random() < 0.15:
        key = Sub(key)
    if fn in ("getAttr", "getOptional") and rng.random() < 0.15:
        key = rng.choice([1, None, b"ab", ("a",), Long(), 2.5, int, Sub])
    t = type(key)
    c["str"] = isinstance(key, str)
    c["type"] = t.__qualname__ if t.__module__ == "builtins" else t.__module__ + "." + t.__qualname__
    c["text"], c["name"] = text, list(name)
    c["key"] = not (fn in ("setObject", "setAttr") and rng.random() < 0.1)
    c["keyin"] = type(key) is str and sys._is_interned(key)
    values = {"one": 1, "two": [2], "None": None, "str": "s"}
    d = {}
    c["bad"], done = [], set()
    for w in rng.sample(WORDS, rng.randrange(len(WORDS))) + ([text] if rng.random() < 0.5 else []):
        if w in done:
            continue
        done.add(w)
        if w == text and rng.random() < 0.15:
            e = error(rng)
            d[Bad(w, e)] = 0
            c["bad"] = [[w, tell(e)]]
        else:
            d[sys.intern(w) if rng.random() < 0.5 else fresh(w)] = values[rng.choice(list(values))]

    def label(v):
        return "NULL" if v is NULL else next(k for k, x in values.items() if x is v)

    def items():
        return [[k, sys._is_interned(k), label(v)] for k, v in d.items() if type(k) is not Bad and k not in ("stderr", "unraisablehook")]

    c["dict"] = items()
    value = NULL if rng.random() < 0.3 else values[rng.choice(list(values))]
    c["value"] = None if value is NULL else label(value)
    c["verbose"] = rng.random() < 0.5
    null = rng.random() < 0.08 and fn != "clear"
    if null:
        c["dict"] = None
    pending = error(rng) if fn == "getObject" and rng.random() < 0.5 else None
    c["pending"] = None if pending is None else tell(pending)
    LOG.clear()
    d["stderr"] = types.SimpleNamespace(write=lambda s: LOG.append("stderr " + s.rstrip("\n")), flush=lambda: None)
    d["unraisablehook"] = lambda u: LOG.append("unraisable %s %s" % (u.err_msg, told(u.exc_value)))
    n, v, e = shim.attr(ATTRS.index(fn), NULL if null else d, pending, name, key if c["key"] else NULL, value, c["verbose"])
    if pending is not None and e is not pending:
        LOG.append("another exception")
    out = ([str(n)] if n != -9 else []) + ([label(v)] if fn.startswith("get") else []) + ["-" if e is None else told(e)] + LOG
    if not null:
        out += ["%s%s=%s" % ("!" if i else "", k, x) for k, i, x in items()]
    return c, out, e is None


class Module:
    """In the place of the module builtins"""
    def __init__(self, sets):
        self.__dict__["sets"] = list(sets)

    def __setattr__(self, name, v):
        LOG.append("set %s" % (LABEL.get(id(v), "?")) if name == "_" else "?")
        e = self.sets.pop(0) if self.sets else None
        if e is not None:
            raise e


LABEL = {id(None): "None"}


class Shown:
    def __init__(self, r):
        self.r = r

    def __repr__(self):
        LOG.append("repr")
        if isinstance(self.r, BaseException):
            raise self.r
        return self.r


class Out:
    def __init__(self, writes, encoding, buffer):
        self.writes, self.enc, self.buf = list(writes), encoding, buffer

    def write(self, s):
        LOG.append("write " + s)
        e = self.writes.pop(0) if self.writes else None
        if e is not None:
            raise e

    def __getattr__(self, name):
        v = self.enc if name == "encoding" else self.buf
        if isinstance(v, BaseException):
            raise v
        return v


def outcome(f):
    LOG.clear()
    try:
        r = f()
        return [str(r)] + LOG, True
    except BaseException as e:
        return [told(e)] + LOG, False


def display(rng, fn):
    c = {"mod": "corelibs", "fn": "syh." + fn}
    some = rng.choice([0.0, 0.0, 0.15])

    def maybe():
        return error(rng) if rng.random() < some else None

    r = rng.choice(["1", "'é'", "日本 \U0001f600", "x\n", "", "<obj>"]) if rng.random() > some else error(rng)
    encode = rng.choice([UnicodeEncodeError, UnicodeEncodeError, SubEncode])("ascii", "é", 0, 1, "r")
    writes = [encode if rng.random() < 0.5 else maybe(), maybe(), maybe()]
    if fn == "unencodable":
        writes = [maybe()]
    sets = [maybe(), maybe()]
    enc = rng.choice(["ascii", "latin-1", "utf-8", "utf-16-le", "cp1252"])
    if rng.random() < some:
        enc = rng.choice([5, None, "nope", "\ud800", AttributeError("encoding"), ValueError("e")])
    bwrite = maybe()

    class Buffer:
        def write(self, b):
            LOG.append("buffer " + b.hex())
            if bwrite is not None:
                raise bwrite

    buffer = rng.choice([Buffer(), Buffer(), AttributeError("buffer"), AttributeError("buffer"), error(rng) if some else Buffer()])
    o = None if rng.random() < 0.05 else Shown(r)
    if o is None:
        r = "None"
    LABEL.clear()
    LABEL.update({id(None): "None", id(o): "None" if o is None else "obj"})
    c["object"] = LABEL[id(o)]
    c["repr"] = tell(r) if isinstance(r, BaseException) else ["ok", r]
    c["encoding"] = tell(enc) if isinstance(enc, BaseException) else ["ok", "enc"]
    c["utf8"], c["encoded"], c["decoded"] = ["ok", "enc"], ["ok", "?"], ["ok", "?"]
    if type(enc) is not str:
        c["utf8"] = ["TypeError", "bad argument type for built-in operation"]
    elif enc == "\ud800":
        c["utf8"] = ["UnicodeEncodeError", "'utf-8' codec can't encode character '\\ud800' in position 0: surrogates not allowed"]
    elif type(r) is str:
        try:
            b = r.encode(enc, "backslashreplace")
            c["encoded"] = ["ok", b.hex()]
            c["decoded"] = ["ok", b.decode(enc)]
        except LookupError as e:
            c["encoded"] = tell(e)
    c["buffer"] = ["ok", "buffer"] if isinstance(buffer, Buffer) else ["ok", ""] if isinstance(buffer, AttributeError) else tell(buffer)
    c["bwrite"] = bwrite and tell(bwrite)
    c["writes"] = [e and tell(e) for e in writes]
    c["sets"] = [e and tell(e) for e in sets]
    out = Out(writes, enc, buffer)
    c["module"] = rng.random() > 0.03
    which = rng.choice([0] * 20 + [1, 2])
    c["stdout"] = [["ok", "stdout"], ["ok", "None"], ["RuntimeError", "lost sys.stdout"]][which]
    if fn == "unencodable":
        return (c, *outcome(lambda: shim.unencodable(out, o)))
    hook, old, module = sys.displayhook if sys.displayhook is sys.__displayhook__ else sys.__displayhook__, sys.stdout, sys.modules["builtins"]
    fake = Module(sets)
    try:
        sys.stdout = None if which == 1 else out
        if which == 2:
            del sys.stdout
        if c["module"]:
            sys.modules["builtins"] = fake
        else:
            del sys.modules["builtins"]
        r = outcome(lambda: hook(o))
    finally:
        sys.modules["builtins"] = module
        sys.stdout = old
    return (c, *r)


class Keep:
    def __init__(self):
        self.text = ""

    def write(self, s):
        self.text += s

    def flush(self):
        pass


def raised(e):
    try:
        raise e
    except BaseException as x:
        return x.__traceback__


def excepthook(rng):
    c = {"mod": "corelibs", "fn": "syh.excepthook"}
    v, tb = error(rng), raised(error(rng))
    if type(v) is SystemExit:
        v = ValueError("v")
    if rng.random() < 0.3:
        v.__cause__ = KeyError("cause")
    typ = rng.choice([type(v), int, None, KeyError])
    if rng.random() < 0.3:
        tb = None
    none = rng.random() < 0.1
    keep, old = Keep(), sys.stderr
    sys.stderr = None if none else keep
    try:
        r = sys.__excepthook__(typ, v, tb)
    finally:
        sys.stderr = old
    c["shown"] = "" if none else "".join(traceback.format_exception(type(v), v, tb))
    return c, [str(r), "value tb " + keep.text], True


def handled(rng, fn):
    """Generators in each other, and some of them have caught an exception"""
    c = {"mod": "corelibs", "fn": "syh." + fn}
    n = rng.choice([1, 1, 2, 3, 5])
    excs = [None if rng.random() < 0.5 else error(rng) for _ in range(n)]
    got = []

    def ask():
        r = sys.exception() if fn == "exception" else sys.exc_info()
        name = {id(e): "e%d" % i for i, e in enumerate(excs) if e is not None}
        if fn == "exception":
            got.append("None" if r is None else name[id(r)])
        elif r == (None, None, None):
            got.append("(None, None, None)")
        else:
            x = name[id(r[1])]
            got.append("(type of %s, %s, traceback of %s)" % (x, x, x) if type(r) is tuple and len(r) == 3 and r[0] is type(r[1]) and r[2] is r[1].__traceback__ and r[2] is not None else "?")

    def level(i):
        def go():
            if i == 0:
                ask()
            else:
                for _ in gen(i - 1):
                    pass
        if excs[i] is None:
            go()
        else:
            try:
                raise excs[i]
            except BaseException:
                if i == 0 and len(excs) % 2:
                    # An exception that was handled and is over counts no more.
                    try:
                        raise LookupError
                    except LookupError:
                        pass
                go()

    def gen(i):
        level(i)
        yield

    level(n - 1)
    c["stack"] = [None if e is None else "e%d" % i for i, e in enumerate(excs)]
    return c, got, True


CAUGHT = []


class Del:
    def __init__(self, e):
        self.e = e

    def __repr__(self):
        return "<Del>"


def unraisable(rng):
    c = {"mod": "corelibs", "fn": "syh.unraisablehook", "error": None, "shown": ""}
    if rng.random() < 0.3:
        u = rng.choice([None, 1, "s", (1, 2, 3, 4, 5), types.SimpleNamespace(exc_type=None), ValueError("x")])
        c["error"] = ["TypeError", "sys.unraisablehook argument type must be UnraisableHookArgs"]
    else:
        e = error(rng)
        msg, o = rng.choice([None, "Some text"]), rng.choice([None, Del(0), 5])
        u = ARGS((type(e), e, None, msg, o))
        c["shown"] = ((msg or "Exception ignored in") + (": %r\n" % (o,)) if o is not None else msg + ":\n" if msg else "") + "".join(traceback.format_exception_only(e))
    keep, old = Keep(), sys.stderr
    sys.stderr = keep
    try:
        r, good = outcome(lambda: sys.__unraisablehook__(u))
    finally:
        sys.stderr = old
    return c, r + ([keep.text] if good else []), good


def find_args():
    old, got = sys.unraisablehook, []
    sys.unraisablehook = lambda u: got.append(type(u))

    class D:
        def __del__(self):
            raise ValueError
    try:
        D()
    finally:
        sys.unraisablehook = old
    return got[0]


ARGS = find_args()


class SubExit(SystemExit):
    pass


def leave(rng):
    c = {"mod": "corelibs", "fn": "syh.exit"}
    v = rng.choice(["short", None, 0, 3, -1, 10 ** 5000, "text", "", 2.5, True, (), (1,), (1, 2), [1, 2], SystemExit(4), SubExit(5), ValueError("v"), SystemExit, b"x"])
    same = isinstance(v, SystemExit)
    c["status"] = None if v == "short" and type(v) is str else "None" if v is None else "self" if same else "(" + ",".join(map(repr, v)) + ")" if type(v) is tuple else "big" if v == 10 ** 5000 else repr(v)
    try:
        r = sys.exit() if c["status"] is None else sys.exit(v)
        out = repr(r)
    except BaseException as e:
        args = ",".join("big" if x == 10 ** 5000 else repr(x) for x in e.args)
        out = "SystemExit: " + ("same" if same and e is v else "new (%s)" % args if type(e) is SystemExit else "?")
    return c, [out], True


class Finder:
    """Modules that raise when they are imported"""
    def find_spec(self, name, path=None, target=None):
        if name in MODERR:
            raise MODERR[name]


MODERR = {}
sys.meta_path.insert(0, Finder())
NAMES = ["pdb", "bpmod", "bpmod.sub", "bp_raises", "bp_missing", "builtins", ""]


def breakpointhook(rng):
    c = {"mod": "corelibs", "fn": "syh.breakpoint"}
    hookname = rng.choice(["set_trace", "hook", "missing", "fails", "len"])
    r = rng.random()
    if r < 0.15:
        env = None
    elif r < 0.25:
        env = b""
    elif r < 0.33:
        env = b"0"
    elif r < 0.4:
        env = rng.choice([b".", b".x", b"0.0", b"00", b"..", b"x.", b"bpmod.", b" 0", b"\xff.hook", b"bpmod.\xff", "é.hook".encode(), b"bpmod..hook", b"nohook"])
    else:
        env = (rng.choice(["pdb", "bpmod", "bpmod", "bpmod.sub", "bp_raises", "bp_missing", "builtins"]) + "." + hookname).encode()
    if rng.random() < 0.05:
        env = b"print"
    c["env"] = None if env is None else list(env)
    c["ignore"] = ignore = rng.random() < 0.12
    if ignore and env is not None and rng.random() < 0.3:
        env = b"0"
        c["env"] = list(env)
    args = tuple(rng.choice([[], [1], ["a", None]]))
    kwargs = {k: "v" + k for k in rng.choice([[], ["k"], ["header", "x"]])}
    result = error(rng) if rng.random() < 0.15 else rng.choice(["got", "None"])
    fails = error(rng)
    MODERR["bp_raises"] = moderr = error(rng)

    def make(name):
        class M(types.ModuleType):
            def __getattr__(self, a):
                if a == "fails":
                    raise fails
                raise AttributeError(a)
        m = M(name)
        m.__path__ = []

        def hook(which):
            def f(*args, **kwargs):
                LOG.append("call %s.%s [%s] [%s]" % (name, which, ", ".join(map(str, args)), ", ".join("(%s, %s)" % p for p in kwargs.items())))
                if isinstance(result, BaseException):
                    raise result
                return result
            return f
        m.set_trace, m.hook = hook("set_trace"), hook("hook")
        return m

    mods = {n: make(n) for n in ("pdb", "bpmod", "bpmod.sub")}
    mods["bpmod"].sub = mods["bpmod.sub"]
    old = {n: sys.modules.get(n) for n in mods}
    c["modules"] = [[n, None] for n in ("pdb", "bpmod", "bpmod.sub", "builtins")] + [["bp_raises", tell(moderr)]]
    c["hooks"] = [[n, h, None] for n in mods for h in ("set_trace", "hook")] + [[n, "fails", tell(fails)] for n in mods] + [["bpmod", "sub", None]]
    c["strerr"] = None
    asked = env
    if ignore:
        env = b"pdb.set_trace"
    shown = b"" if env is None else env
    c["shown"] = shown.decode("utf-8", "replace")
    if env == b"\xff.hook":
        c["strerr"] = ["UnicodeDecodeError", "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte"]
    if env == b"bpmod.\xff":
        c["hooks"].append(["bpmod", "\xff", ["UnicodeDecodeError", "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte"]])
    if env == b"bpmod..hook":
        # The module path 'bpmod.' is imported as the module itself has an empty part.
        c["modules"].append(["bpmod.", ["ModuleNotFoundError", ""]])
    c["args"] = [str(a) for a in args]
    c["kwargs"] = list(kwargs)
    c["called"] = tell(result) if isinstance(result, BaseException) else ["ok", result]
    failing = rng.random() < 0.15
    c["warn"] = None
    if failing:
        c["warn"] = ["RuntimeWarning", 'Ignoring unimportable $PYTHONBREAKPOINT: "%s"' % c["shown"]]
    if env in (b"print", b"builtins.len"):
        c["hooks"] += [["builtins", "print", None], ["builtins", "len", None]]
    if env == b"print":
        args, kwargs, c["args"], c["kwargs"], c["called"] = (), {}, [], [], ["ok", "None"]
    if env == b"builtins.len":
        c["called"] = None
    saved = os.environb.get(b"PYTHONBREAKPOINT")
    real = builtins.__import__

    def watch(name, *a, **k):
        # The machinery of warnings imports its own module.
        if name != "warnings":
            LOG.append("import " + name)
        return real(name, *a, **k)

    keep, oldout = Keep(), sys.stdout
    try:
        sys.modules.update(mods)
        if asked is None:
            os.environb.pop(b"PYTHONBREAKPOINT", None)
        else:
            os.environb[b"PYTHONBREAKPOINT"] = asked
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter("error" if failing else "always")
            builtins.__import__ = watch
            sys.stdout = keep
            before, IGNORE.value = IGNORE.value, ignore
            try:
                r, good = outcome(lambda: sys.__breakpointhook__(*args, **kwargs))
            finally:
                IGNORE.value = before
                builtins.__import__ = real
                sys.stdout = oldout
        r += [str(x.message) for x in w]
    finally:
        for n, m in old.items():
            if m is None:
                sys.modules.pop(n, None)
            else:
                sys.modules[n] = m
        if saved is None:
            os.environb.pop(b"PYTHONBREAKPOINT", None)
        else:
            os.environb[b"PYTHONBREAKPOINT"] = saved
    if env == b"print":
        r.append("call builtins.print [] []")
        c["printed"] = keep.text == "\n"
    if env == b"builtins.len":
        # len() is the hook: its answer depends on the arguments.
        c["called"] = ["ok", r[0]] if good else ["TypeError", r[0][11:]]
        r.append("call builtins.len [%s] [%s]" % (", ".join(c["args"]), ", ".join("(%s, %s)" % p for p in kwargs.items())))
    if failing and r[0].startswith("RuntimeWarning"):
        r.append(c["warn"][1])
    return c, r, good


def switches():
    """The same with a python3 that is started with -E or -I, and without: '0' switches the hook off only without them."""
    for flag, want in ((None, "None"), ("-E", "hook"), ("-I", "hook")):
        code = "import pdb, sys; pdb.set_trace = lambda *a, **k: 'hook'; print(sys.breakpointhook())"
        r = subprocess.run([sys.executable] + ([flag] if flag else []) + ["-c", code], env=dict(os.environ, PYTHONBREAKPOINT="0"), capture_output=True, text=True, timeout=60)
        assert r.returncode == 0 and r.stdout == want + "\n", (flag, r)


def gen_case(rng):
    k = rng.choice(["attrs"] * 10 + ["displayhook"] * 5 + ["unencodable"] * 2 + ["excepthook", "exception", "exception", "excInfo", "excInfo", "unraisablehook", "exit"] + ["breakpoint"] * 4)
    if k == "attrs":
        c, r, good = attrs(rng)
    elif k in ("displayhook", "unencodable"):
        c, r, good = display(rng, k)
    elif k in ("exception", "excInfo"):
        c, r, good = handled(rng, k)
    else:
        c, r, good = {"excepthook": excepthook, "unraisablehook": unraisable, "exit": leave, "breakpoint": breakpointhook}[k](rng)
    n = COUNT.setdefault(c["fn"], [0, 0])
    n[0] += 1
    n[1] += good
    RESULT[id(c)] = {"ok": r}
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    switches()
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
