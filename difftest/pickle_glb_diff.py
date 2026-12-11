"""Differential test: `_Pickler.__init__`, `_save_toplevel_by_name`, `save_global`, `save_type`,
`_dump`, `_dumps` and `_main` of `pickle.py` over scripted objects vs. the Lean model
(`lean/PyLean/Pickle/PGlobal.lean`, handler `PGlobDiff.lean`).

Usage: python3 difftest/pickle_glb_diff.py [--cases N] [--seed S]

* `init`: `pickle._Pickler(file, protocol, fix_imports=..., buffer_callback=...)` with protocol
  None, ints -3..7, bools, floats (2.5, -0.5, 5.5, 4.999, nan, inf, 0.0, 1.0) and a scripted
  object whose comparisons with 0, 1, 3, 5 log and answer or raise and whose `__int__` logs and
  answers or raises; `fix_imports` True, False, a scripted object whose `__bool__` logs and
  answers or raises; a file `BytesIO`, one without `write`, one whose `write` lookup raises
  `RuntimeError` or an `AttributeError` subclass. Compared: the exception or `proto`, `bin`,
  `fix_imports` (True, False or the object), `_buffer_callback`, the memo, and the call log.
* `top`: `_save_toplevel_by_name(module, name)` on a pickler whose `proto` and `fix_imports`
  are set directly, over real `_compat_pickle` pairs and ones with `'é'` and lone surrogates,
  into a file whose `write` logs and may raise `OSError` or a `UnicodeEncodeError` subclass.
* `glob`: `save_global(obj, name)` with a scripted `__qualname__`/`__name__` (str, None,
  AttributeError, RuntimeError), `pickle.whichmodule` replaced by a logging stub (answers
  `'m'`/`'__main__'` or raises), `self.save` a logging stub (may raise), entries of
  `copyreg._extension_registry` (codes 1, 255, 256, 65535, 65536, 2**31-1, 0, -1, 2**31) and
  protocols 0-5.
* `type`: `save_type` on `NoneType`, `NotImplementedType`, `ellipsis`, `int`, a class, with
  `save_reduce`/`save_global` logging.
* `dumps` / `dump`: `pickle._dumps(None, ...)` and `pickle._dump(None, file, ...)` with the
  protocol objects of `init` and `buffer_callback` None or not; `dump` files as in `init` (the
  `BytesIO` replaced by a logging file).
* `main`: `pickle._main(args)` (or `_main()` with `sys.argv` set) with `pickle.open`,
  `pickle.load`, `pickle.sys` and `pprint.pprint` replaced by stubs that log every argument
  (`open`'s positional and keyword arguments by value, `load`/`pprint` by identity, `sys.<attr>`
  and `sys.stdin.<attr>` reads by name); `open` answers a context manager whose `__enter__`
  logs and answers a distinct handle (`e` raises) and whose `__exit__` logs its exception class
  (`b` and `s` fail to load, `s` suppresses, `c` fails to close when asked, `x` fails to open);
  argparse is the real one (args lists without options), its `ArgumentParser.__init__`,
  `add_argument` and `parse_args` wrapped to log their arguments by value.
"""

import argparse
import builtins
import copyreg
import io
import math
import pickle
import pprint
import struct
import sys
import _compat_pickle

import common


def S(x):
    return [ord(c) for c in x]


class MyAttr(AttributeError):
    pass


class MyUEE(UnicodeEncodeError):
    pass


OPS = {("lt", 0): 0, ("ge", 0): 1, ("le", 5): 2, ("lt", 5): 3, ("ge", 1): 4, ("lt", 3): 5}


class PObj:
    """A scripted protocol object (object 20)."""

    def __init__(self, sp, log):
        self.sp, self.log = sp, log

    def _c(self, op, k):
        i = OPS[(op, k)]
        self.log.append(["cmp", [i]])
        if self.sp["raise"] == i:
            raise TypeError("cmp %d" % i)
        return bool(self.sp["ans"][i])

    def __lt__(self, k):
        return self._c("lt", k)

    def __le__(self, k):
        return self._c("le", k)

    def __ge__(self, k):
        return self._c("ge", k)

    def __gt__(self, k):
        raise AssertionError("gt")

    def __int__(self):
        self.log.append(["int", []])
        if self.sp["int"] < 0:
            raise ValueError("no int")
        return self.sp["int"]


class FObj:
    """A scripted `fix_imports` object (object 24)."""

    def __init__(self, sp, log):
        self.sp, self.log = sp, log

    def __bool__(self):
        self.log.append(["bool", []])
        if self.sp == "raise":
            raise RuntimeError("nb")
        return self.sp == "true"


class LogFile:
    def __init__(self, log, raise_at=None, exc=None):
        self.log, self.raise_at, self.exc, self.n = log, raise_at, exc, 0

    def write(self, b):
        self.log.append(["w", list(bytes(b))])
        k = self.n
        self.n += 1
        if self.raise_at == k:
            if self.exc == "uee":
                raise MyUEE("ascii", "x", 0, 1, "u")
            raise OSError("io")


class NoWrite:
    pass


class RaiseWrite:
    def __init__(self, kind, log):
        self.kind, self.log = kind, log

    def __getattribute__(self, name):
        if name == "write":
            log = object.__getattribute__(self, "log")
            log.append(["write?", []])
            if object.__getattribute__(self, "kind") == "raise":
                raise RuntimeError("rw")
            raise MyAttr("w")
        return object.__getattribute__(self, name)


FLOATS = [2.5, -0.5, 5.5, 4.999, math.nan, math.inf, 0.0, 1.0]


def dec_proto(sp, log):
    k = sp["k"]
    if k == "none":
        return None
    if k == "int":
        return sp["v"]
    if k == "bool":
        return bool(sp["v"])
    if k == "float":
        return struct.unpack("<d", sp["bits"].to_bytes(8, "little"))[0]
    return PObj(sp, log)


def dec_fix(sp, log):
    if sp == "T":
        return True
    if sp == "F":
        return False
    return FObj(sp, log)


def enc_exc(e):
    return {"exc": type(e).__name__, "msg": str(e)}


def init_file(kind, log, rec):
    if kind == "ok":
        return rec
    if kind == "nowrite":
        return NoWrite()
    return RaiseWrite(kind, log)


def run_init(c, log):
    fix = dec_fix(c["fix"], log)
    p = dec_proto(c["proto"], log)
    f = init_file(c["file"], log, io.BytesIO())
    pk = pickle._Pickler(f, p, fix_imports=fix, buffer_callback=(None if c["cb"] is None else c["cb"]))
    fx = pk.fix_imports
    fd = "T" if fx is True else "F" if fx is False else "obj" if fx is fix else "?"
    assert type(pk.proto) is int and type(pk.bin) is bool
    return [pk.proto, pk.bin, fd, pk._buffer_callback, len(pk.memo), pk.fast]


def run_top(c, log):
    f = LogFile(log, c["raise_at"], c["exc"])
    pk = pickle._Pickler(f, 2)
    pk.proto = c["p"]
    pk.fix_imports = dec_fix(c["fix"], log)
    pk._save_toplevel_by_name("".join(map(chr, c["m"])), "".join(map(chr, c["n"])))
    return None


class QObj:
    """The object `save_global` pickles (object 5): scripted `__qualname__` and `__name__`."""

    def __init__(self, sp, log):
        object.__setattr__(self, "sp", sp)
        object.__setattr__(self, "log", log)

    def __getattribute__(self, name):
        if name in ("__qualname__", "__name__"):
            sp = object.__getattribute__(self, "sp")[name]
            object.__getattribute__(self, "log").append(["ga", S(name)])
            if sp is None:
                return None
            if sp == "attr":
                raise MyAttr(name)
            if sp == "rt":
                raise RuntimeError("q")
            return "".join(map(chr, sp))
        return object.__getattribute__(self, name)


def run_glob(c, log):
    f = LogFile(log, c["raise_at"], "os")
    obj = QObj(c["q"], log)
    sv_n = [0]

    class P(pickle._Pickler):
        def save(self, x, save_persistent_id=True):
            log.append(["sv", [50] if x is getattr else S(x)])
            k = sv_n[0]
            sv_n[0] += 1
            if c["sv_raise"] == k:
                raise KeyError("k")

    def wm(o, name):
        log.append(["wm", S(name)])
        if c["wm"] == "raise":
            raise pickle.PicklingError("nf")
        return c["wm"]

    pk = P(f, 2)
    pk.proto = c["p"]
    pk.bin = c["p"] >= 1
    saved_wm, saved_reg = pickle.whichmodule, dict(copyreg._extension_registry)
    pickle.whichmodule = wm
    try:
        for (m, n), code in c["ext"]:
            copyreg._extension_registry[(m, "".join(map(chr, n)))] = code
        nm = None if c["name"] is None else "".join(map(chr, c["name"]))
        try:
            pk.save_global(obj, nm)
        finally:
            memo = [v[0] for v in pk.memo.values()]
            log.append(["memo", memo])
    finally:
        pickle.whichmodule = saved_wm
        copyreg._extension_registry.clear()
        copyreg._extension_registry.update(saved_reg)
    return None


class K:
    pass


TYPES = [type(None), type(NotImplemented), type(...), int, K]
TIDS = {id(type(None)): 70, id(type(NotImplemented)): 71, id(type(...)): 72, id(type): 73, id(...): 74,
        id(None): 0, id(NotImplemented): 1, id(int): 75, id(K): 76}


def run_type(c, log):
    class P(pickle._Pickler):
        def save_reduce(self, func, args, *a, obj=None, **kw):
            log.append(["sr", [TIDS[id(func)]] + [TIDS[id(x)] for x in args] + [TIDS[id(obj)]]])

        def save_global(self, obj, name=None):
            log.append(["sg", [TIDS[id(obj)]]])

    P(io.BytesIO(), 2).save_type(TYPES[c["t"]])
    return None


def run_dumps(c, log):
    p = dec_proto(c["proto"], log)
    fix = dec_fix(c["fix"], log)
    return list(pickle._dumps(None, p, fix_imports=fix, buffer_callback=c["cb"]))


def run_dump(c, log):
    p = dec_proto(c["proto"], log)
    fix = dec_fix(c["fix"], log)
    f = init_file(c["file"], log, LogFile(log))
    pickle._dump(None, f, p, fix_imports=fix, buffer_callback=c["cb"])
    return None


VALS = {"a": 191, "c": 193}


class Handle:
    def __init__(self, fn):
        self.fn = fn


class MFile:
    def __init__(self, fn, log, cerr):
        self.fn, self.log, self.cerr = fn, log, cerr

    def __enter__(self):
        self.log.append(["enter", S(self.fn)])
        if self.fn == "e":
            raise PermissionError("e")
        return Handle(self.fn)

    def __exit__(self, t, v, tb):
        if t is None:
            ok = v is None and tb is None
            self.log.append(["exit", S(self.fn if ok else "?")])
        else:
            ok = t is type(v) and tb is v.__traceback__
            self.log.append(["exit", S(self.fn + " " + (t.__name__ if ok else "?"))])
        if self.cerr and self.fn == "c":
            raise OSError("c")
        return self.fn == "s"


def fmt(a, kw):
    return " ".join([str(x) for x in a] + ["%s=%s" % (k, v) for k, v in kw.items()])


def fmt_args(a):
    return "None" if a is None else "[" + ", ".join(a) + "]"


def run_main(c, log):
    stdin_buf = object()

    class Stdin:
        def __getattr__(self, n):
            log.append(["getattr", S(n)])
            if n == "buffer":
                return stdin_buf
            raise AttributeError(n)

    stdin = Stdin()

    class FakeSys:
        def __getattr__(self, n):
            log.append(["sys", S(n)])
            if n == "stdin":
                return stdin
            raise AttributeError(n)

    def mopen(*a, **kw):
        log.append(["open", S(fmt(a, kw))])
        fn = a[0] if a else ""
        if fn not in ("a", "b", "c", "s", "e"):
            raise FileNotFoundError(fn)
        return MFile(fn, log, c["cerr"])

    def mload(*a, **kw):
        f = a[0] if len(a) == 1 and not kw else None
        name = "-" if f is stdin_buf else f.fn if isinstance(f, Handle) else "?"
        log.append(["load", S(name)])
        if name in ("b", "s"):
            raise pickle.UnpicklingError("bad")
        return 190 if name == "-" else VALS.get(name, 0)

    def mpprint(*a, **kw):
        log.append(["pprint", list(a) + ([999] if kw else [])])

    # The real ArgumentParser's __init__, add_argument and parse_args wrapped to log their
    # arguments by value (the class itself stays, since argparse's own super(ArgumentParser,
    # self) needs it); the constructor's own add_argument('-h', ...) is not logged.
    in_init = [False]

    def linit(self, *a, **kw):
        log.append(["ArgumentParser", S(fmt(a, kw))])
        in_init[0] = True
        try:
            _real_init(self, *a, **kw)
        finally:
            in_init[0] = False

    def ladd(self, *a, **kw):
        if not in_init[0]:
            log.append(["add_argument", S(fmt(a, kw))])
        return _real_add(self, *a, **kw)

    def lparse(self, *a, **kw):
        log.append(["parse_args", S(" ".join([fmt_args(x) for x in a] + ["%s=%s" % kv for kv in kw.items()]))])
        return _real_parse(self, *a, **kw)

    saved = (sys.stdin, sys.stderr, sys.argv, pprint.pprint)
    pickle.open, pickle.load, pickle.sys = mopen, mload, FakeSys()
    sys.stderr, pprint.pprint = io.StringIO(), mpprint
    sys.argv = ["pickle"] + list(c["argv"])
    argparse.ArgumentParser.__init__, argparse.ArgumentParser.add_argument = linit, ladd
    argparse.ArgumentParser.parse_args = lparse
    try:
        if c["args"] is None:
            pickle._main()
        else:
            pickle._main(list(c["args"]))
    except SystemExit as e:
        raise RuntimeError("SystemExit %s" % e.code)
    finally:
        argparse.ArgumentParser.__init__ = _real_init
        argparse.ArgumentParser.parse_args = _real_parse
        del argparse.ArgumentParser.add_argument  # inherited from _ActionsContainer
        sys.stdin, sys.stderr, sys.argv, pprint.pprint = saved
        del pickle.open
        pickle.load, pickle.sys = _real_load, sys
    return None


_real_load = pickle.load
_real_init = argparse.ArgumentParser.__init__
_real_add = argparse.ArgumentParser.add_argument
_real_parse = argparse.ArgumentParser.parse_args
assert "add_argument" not in vars(argparse.ArgumentParser)
RUN = {"init": run_init, "top": run_top, "glob": run_glob, "type": run_type, "dumps": run_dumps,
       "dump": run_dump, "main": run_main}


def run_python(c):
    log = []
    try:
        r = {"ok": RUN[c["op"]](c, log)}
    except Exception as e:
        r = enc_exc(e)
    return {"ok": {"r": r, "log": log}}


def gen_proto(r):
    k = r.choice(["none", "int", "int", "int", "bool", "float", "obj", "obj"])
    if k == "none":
        return {"k": "none"}
    if k == "int":
        return {"k": "int", "v": r.choice([-3, -1, 0, 1, 2, 3, 4, 5, 5, 6, 7, 2**64])}
    if k == "bool":
        return {"k": "bool", "v": r.choice([0, 1])}
    if k == "float":
        x = r.choice(FLOATS)
        return {"k": "float", "bits": int.from_bytes(struct.pack("<d", x), "little")}
    return {"k": "obj", "ans": [r.random() < 0.5 for _ in range(6)],
            "raise": r.choice([-1, -1, -1] + list(range(6))), "int": r.choice([-1, 0, 1, 2, 3, 4, 5, 300])}


def gen_fix(r):
    return r.choice(["T", "T", "F", "true", "false", "raise"])


NAME_KEYS = list(_compat_pickle.REVERSE_NAME_MAPPING)
IMP_KEYS = list(_compat_pickle.REVERSE_IMPORT_MAPPING)


def gen_pair(r):
    k = r.random()
    if k < 0.3:
        return r.choice(NAME_KEYS)
    if k < 0.5:
        return (r.choice(IMP_KEYS), r.choice(["f", "range", "x"]))
    return r.choice([("m", "f"), ("m\xe9", "a"), ("m", "a\xe9"), ("m\ud800", "a"), ("m", "a\udfff"),
                     ("builtins", "range"), ("copyreg", "x"), ("", ""), ("m", "\U0001f600")])


def gen_case(r):
    op = r.choice(["init", "init", "top", "top", "glob", "glob", "glob", "type", "dumps", "dump", "main"])
    c = {"mod": "pickle", "fn": "glb", "op": op}
    if op in ("init", "dumps", "dump"):
        c.update(proto=gen_proto(r), fix=gen_fix(r), cb=r.choice([None, None, 9]),
                 file=r.choice(["ok", "ok", "ok", "nowrite", "raise", "myattr"]))
    elif op == "top":
        m, n = gen_pair(r)
        c.update(m=S(m), n=S(n), p=r.choice([0, 1, 2, 2, 3, 4]), fix=gen_fix(r),
                 raise_at=r.choice([None, None, None, 0, 1]), exc=r.choice(["uee", "os"]))
        mp = _compat_pickle.REVERSE_NAME_MAPPING.get((m, n))
        c["rname"] = None if mp is None else [S(mp[0]), S(mp[1])]
        mi = _compat_pickle.REVERSE_IMPORT_MAPPING.get(m)
        c["rimp"] = None if mi is None else S(mi)
    elif op == "glob":
        nm = r.choice(["f", "a.b", "A.__B.C", "__a.__b", "a.__x__.__y", "_.__x", "a.b.c", "e1", "e255",
                       "e256", "e65535", "e65536", "emax", "e0", "eneg", "ebig", "x\xe9", "a..b", ".a"])
        q = {"__qualname__": r.choice([S(nm), S(nm), None, "attr", "rt"]),
             "__name__": r.choice([S(nm), S("g"), None, "attr"])}
        codes = {"e1": 1, "e255": 255, "e256": 256, "e65535": 65535, "e65536": 65536, "emax": 2**31 - 1,
                 "e0": 0, "eneg": -1, "ebig": 2**31}
        mod = r.choice(["m", "m", "__main__", "raise"])
        ext = [[["m", S(k)], v] for k, v in codes.items() if r.random() < 0.7]
        c.update(q=q, name=r.choice([None, None, S(nm)]), wm=mod, ext=ext, p=r.choice(range(6)),
                 sv_raise=r.choice([None, None, None, 0, 1, 2]), raise_at=r.choice([None, None, None, 0, 1, 2]))
    elif op == "type":
        c.update(t=r.randrange(len(TYPES)))
    else:
        names = ["a", "b", "c", "s", "e", "x", "-"]
        args = [r.choice(names) for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4]))]
        argv = [r.choice(names) for _ in range(r.choice([0, 1, 1, 2, 3]))]
        c.update(args=r.choice([args, args, args, None]), argv=argv, cerr=r.random() < 0.5)
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
