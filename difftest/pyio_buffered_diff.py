"""Differential test: BufferedReader/Writer/Random (C and _pyio) over a scripted,
re-entrant raw stream.

Usage: python3 difftest/pyio_buffered_diff.py [--cases N] [--seed S]

The raw stream is a RawIOBase subclass holding bytes and a position. Scripts
force short reads and writes, None (would block), int answers that move no byte
(out of range, or in range: a lie), a str answer, and exceptions; the `closed`
property has its own script (honest, a lie, an exception, any other object, an object whose
`__bool__` raises). Hooks re-enter the
buffered object from inside a raw callback. Each operation's result, the raw call
log (with the outcomes of re-entered calls), and the raw's final contents and
position are compared with the Lean models (`buf_c`, `buf_py`).

A C case with hooks runs in a forked child, so a crash is an outcome ("crash").
A case the model calls undefined behaviour ("ub") is not compared or counted in
"agree"; only the operations that finished before the UB are (see `main`).
_pyio's locks are swapped for ones that raise instead of blocking forever when
taken twice by the same thread, so a deadlock is an outcome too ("hang").
"""

import builtins
import errno
import json
import os
import select
import signal
import sys
import time
import warnings

import _pyio
import io

import common
import pyio_diff

warnings.simplefilter("ignore")
sys.unraisablehook = lambda u: None
M = sys.maxsize
MODS = {"c": io, "py": _pyio}
# (class, message, errno): `_PyIO_trap_eintr` retries an OSError whose errno is EINTR,
# whatever its class; InterruptedError("x") has no errno and is not retried
class MyOSError(OSError):
    """A user subclass: `_PyIO_trap_eintr` follows the MRO, not a list of names."""


class MyBlockingError(BlockingIOError):
    """`_buffered_check_blocking_error` matches subclasses too."""


class MyBlockingClosed(BlockingIOError):
    """A user subclass the raw's `closed` raises: write's `except BlockingIOError as e`
    (:1279) is isinstance, so it is caught inside the flush. It prints as norm prints a
    BlockingIOError (`errno|strerror|characters_written`), the model's rendering."""

    def __str__(self):
        return (f"{errno.errorcode.get(self.errno, self.errno)}|{self.strerror}|"
                f"{getattr(self, 'characters_written', 'unset')}")


class BadBool:
    """A `closed` answer whose `__bool__` raises: the getter returns it as it is (rendered
    "<BadBool>"), a truth test raises its exception."""

    def __init__(self, s):
        self.s = s

    def __bool__(self):
        raised(self.s)


class SelfRepr:
    """A `name` whose `__repr__` is `repr(buffered)`: C's `buffered_repr` meets itself in
    `Py_ReprEnter`, _pyio's `__repr__` recurses. Returned as a value it renders "<SelfRepr>"."""

    def __repr__(self):
        return repr(CUR_RAW[0].buf)


class MyAttributeError(AttributeError):
    """`PyObject_GetOptionalAttr` and `except AttributeError` match subclasses."""


class MyValueError(ValueError):
    """`buffered_repr` clears any instance of ValueError."""


CLASSES = {c.__name__: c for c in (ValueError, OSError, InterruptedError, PermissionError,
                                   FileExistsError, ConnectionResetError, io.UnsupportedOperation, MyOSError,
                                   MyBlockingError, MyBlockingClosed, MyAttributeError, MyValueError,
                                   AttributeError, LookupError)}
EXC = [("ValueError", "boom", None), ("OSError", "bad", None), ("InterruptedError", "x", errno.EINTR),
       ("InterruptedError", "x", None), ("PermissionError", "x", errno.EINTR), ("PermissionError", "x", None),
       ("FileExistsError", "x", errno.EINTR), ("ConnectionResetError", "x", errno.EINTR),
       ("UnsupportedOperation", "x", errno.EINTR), ("MyOSError", "x", errno.EINTR), ("MyOSError", "x", None),
       ("MyBlockingError", "x", None)]
CUR_RAW = [None]
CUR_KEY = [None]
# sizes PyBytesWriter_Create refuses, on both sides of the "byte string is too large" bound
HUGE = [M, M - 1, M - 32, M - 33, 2**62, 2**48]


class Deadlock(BaseException):
    """A `with lock:` on a lock this thread holds: the real program blocks forever."""


CTX = {"hung": False}


class DLock:
    def __init__(self):
        self.held, self.ctx = False, CTX

    def __enter__(self):
        if self.held:
            self.ctx["hung"] = True
            raise Deadlock()
        self.held = True

    def __exit__(self, *a):
        self.held = False


_pyio.Lock = DLock


def raised(r):
    cls = CLASSES.get(r["raise"]) or getattr(builtins, r["raise"])
    if r.get("errno") is not None:
        raise cls(r["errno"], r["msg"])
    raise cls(r["msg"])


def enc_obj(v):
    return pyio_diff.enc("<SelfRepr>" if isinstance(v, SelfRepr) else v)


def astep(s):
    """The answer of a scripted attribute or method: an object, an exception, a SelfRepr."""
    if "selfrepr" in s:
        return SelfRepr()
    if "raise" in s:
        raised(s)
    return pyio_diff_dec(s["obj"])


def outcome(thunk):
    try:
        return {"ok": enc_obj(thunk())}
    except StopIteration:
        return {"exc": "StopIteration", "msg": ""}
    except Exception as e:
        return norm(e)


def make_raw_class(mod):
    class Raw(mod.RawIOBase):
        def setup(self, c):
            self.d, self.p = bytearray(c["data"]), 0
            self.rs, self.ws, self.ss = list(c["rs"]), list(c["ws"]), list(c["ss"])
            self.cs, self.hooks = list(c["cs"]), {n: op for n, op in c["hooks"]}
            self.qs, self.fr, self.tr = list(c["qs"]), c["flushRet"], c.get("truncRet")
            self.fl, self.cf, self.calls = c["flags"], c["closeFail"], []
            self.n, self.buf, self.shut, self.mask = 0, None, False, c["mask"]
            self.cr = pyio_diff_dec(c.get("closeRet"))
            self.nm, self.md = list(c.get("nameS") or []), list(c.get("modeS") or [])
            self.fn, self.it = list(c.get("filenoS") or []), list(c.get("isattyS") or [])
            self.dw = None if c.get("dwarn") is None else list(c["dwarn"])
            self.rl = list(c.get("rlS") or [])
            ra = c.get("ra")
            self.ra = None if ra is None else {k: dict(v) if isinstance(v, dict) else list(v) for k, v in ra.items()}

        def __getattribute__(self, a):
            # `readall`: inherited (no "ra"), the case's own (`custom`), none (`absent`), or
            # a getter that raises (`raises`, a logged callback; an AttributeError there then
            # falls through to __getattr__, which reports no such attribute)
            if a == "readall":
                ra = object.__getattribute__(self, "__dict__").get("ra")
                if ra is not None:
                    if "absent" in ra:
                        raise AttributeError("'Raw' object has no attribute 'readall'")
                    if "raises" in ra:
                        self.enter(["readall_get"])
                        raised(ra["raises"])

                    def readall():
                        self.enter(["readall"])
                        sc = ra["custom"]
                        return astep(sc.pop(0)) if sc else b""
                    return readall
            return object.__getattribute__(self, a)

        def read(self, size=-1):
            # with no readall, read() answers the case's script; read(n) is RawIOBase.read
            ra = self.__dict__.get("ra")
            if ra is not None and ("absent" in ra or "raises" in ra) and (size is None or size < 0):
                self.enter(["read"])
                sc = ra.get("absent") or []
                return astep(sc.pop(0)) if sc else b""
            return super().read(size)

        def __getattr__(self, a):
            # `name`, `mode` while their scripts last (a logged callback each), and
            # `_dealloc_warn` when the raw has one; otherwise no such attribute
            d = self.__dict__
            if a in ("name", "mode") and d.get("nm" if a == "name" else "md"):
                self.enter([a])
                sc = d["nm" if a == "name" else "md"]
                if sc:
                    return astep(sc.pop(0))
            if a == "_dealloc_warn" and d.get("dw") is not None:
                def dealloc_warn(source):
                    self.enter(["dealloc_warn", "self" if source is self.buf else enc_obj(source)])
                    if self.dw:
                        astep(self.dw.pop(0))
                return dealloc_warn
            raise AttributeError(f"'Raw' object has no attribute '{a}'")

        def fileno(self):
            if self.fn:
                self.enter(["fileno"])
                if self.fn:
                    return astep(self.fn.pop(0))
            return super().fileno()

        def enter(self, entry):
            self.calls.append(entry)
            self.n += 1
            op = self.hooks.pop(self.n, None) if self.buf is not None else None
            if op is not None and self.buf is not None:
                r = outcome(lambda: apply(self.buf, op))
                self.calls.append(["re", mask(r) if self.mask else r])

        def _inq(self, name, flag):
            self.enter([name])
            if self.qs:
                s = self.qs.pop(0)
                if s is not None:
                    if "raise" in s:
                        raised(s)
                    return s["int"]
            return bool(flag)

        def readable(self):
            return self._inq("readable", self.fl[0])

        def writable(self):
            return self._inq("writable", self.fl[1])

        def seekable(self):
            return self._inq("seekable", self.fl[2])

        @property
        def closed(self):
            self.enter(["closed"])
            if self.cs:
                s = self.cs.pop(0)
                if s is not None:
                    if "badbool" in s:
                        return BadBool({"raise": s["badbool"], "msg": s["msg"]})
                    if "raise" in s:
                        raised(s)
                    if "obj" in s:
                        return pyio_diff_dec(s["obj"])
                    return s["lie"]
            return self.shut

        def readinto(self, b):
            self.enter(["readinto", len(b)])
            if self.shut:
                raise ValueError("raw closed")
            k = len(b)
            if self.rs:
                s = self.rs.pop(0)
                if s is None:
                    return None
                if "raise" in s:
                    raised(s)
                if "bad" in s:
                    return s["bad"]
                if "wrong" in s:
                    return "x"
                k = min(k, s["short"])
            d = bytes(self.d[self.p:self.p + k])
            b[:len(d)] = d
            self.p += len(d)
            return len(d)

        def write(self, b):
            b = bytes(b)
            self.enter(["write", list(b)])
            if self.shut:
                raise ValueError("raw closed")
            k = len(b)
            if self.ws:
                s = self.ws.pop(0)
                if s is None:
                    return None
                if "raise" in s:
                    raised(s)
                if "bad" in s:
                    return s["bad"]
                if "wrong" in s:
                    return "x"
                k = min(k, s["short"])
            d = b[:k]
            if d:
                if self.p > len(self.d):
                    self.d.extend(bytes(self.p - len(self.d)))
                self.d[self.p:self.p + len(d)] = d
            self.p += len(d)
            return len(d)

        def _sstep(self):
            if self.ss:
                s = self.ss.pop(0)
                if s is not None:
                    if "raise" in s:
                        raised(s)
                    return "x" if "wrong" in s else s["bad"]
            return None

        def seek(self, p, w=0):
            self.enter(["seek", p, w])
            if self.shut:
                raise ValueError("raw closed")
            r = self._sstep()
            if r is not None:
                return r
            if not self.fl[2]:
                raise OSError("unseekable")
            n = p if w == 0 else self.p + p if w == 1 else len(self.d) + p if w == 2 else -1
            if n < 0:
                raise ValueError("bad seek")
            self.p = n
            return n

        def tell(self):
            self.enter(["tell"])
            if self.shut:
                raise ValueError("raw closed")
            r = self._sstep()
            if r is not None:
                return r
            if not self.fl[2]:
                raise OSError("unseekable")
            return self.p

        def truncate(self, p=None):
            self.enter(["truncate", None if isinstance(p, str) else p])
            if self.shut:
                raise ValueError("raw closed")
            n = self.p if p is None else p
            if n < 0:
                raise ValueError("bad truncate")
            if n > 2**24:
                raise OverflowError("too big")
            del self.d[n:]
            self.d.extend(bytes(n - len(self.d)))
            return n if self.tr is None else self.tr

        def flush(self):
            self.enter(["flush"])
            if self.shut:
                raise ValueError("I/O operation on closed file.")
            return self.fr

        def close(self):
            self.enter(["close"])
            if self.cf:
                c, self.cf = self.cf, None
                raise getattr(builtins, c[0])(c[1])
            self.shut = True
            return self.cr

        def isatty(self):
            self.enter(["isatty"])
            if self.it:
                return astep(self.it.pop(0))
            if self.shut:
                raise ValueError("I/O operation on closed file.")
            return False

        def disarm(self):
            self.hooks, self.cs, self.rs, self.ws, self.ss, self.cf, self.qs = {}, [], [], [], [], None, []
            self.nm, self.md, self.fn, self.it, self.dw = [], [], [], [], None
            self.buf = None
    return Raw


RAWS = {k: make_raw_class(m) for k, m in MODS.items()}
WSUB = [None]


class WSubReader(_pyio.BufferedReader):
    """A reader whose class overrides `writable()`: `_BufferedIOMixin.truncate` then
    flushes, takes `tell()` and calls `raw.truncate` (:798-804)."""

    def writable(self):
        s = WSUB[0][0]
        if s is None:
            return True
        if "raise" in s:
            raised(s)
        return s["int"]


# named as its base, since messages such as "cannot pickle 'BufferedReader' object"
# embed the class name
WSubReader.__name__ = WSubReader.__qualname__ = "BufferedReader"
WSubReader.__module__ = "_pyio"


class _RlSub:
    """A subclass that overrides readline(): answers from the case's script (rlS) while it
    lasts, each a logged callback on the raw, then the inherited readline."""
    def readline(self, size=-1):
        raw = CUR_RAW[0]
        if raw.rl:
            raw.enter(["readline_self"])
            if raw.rl:
                return astep(raw.rl.pop(0))
        return super().readline(size)


class CSubReader(_RlSub, io.BufferedReader):
    pass


class CSubRandom(_RlSub, io.BufferedRandom):
    pass


CLS = {("c", 0): io.BufferedReader, ("c", 1): io.BufferedWriter, ("c", 2): io.BufferedRandom,
       ("py", 0): _pyio.BufferedReader, ("py", 1): _pyio.BufferedWriter, ("py", 2): _pyio.BufferedRandom}


def rstep(rng, key, write):
    r = rng.random()
    if r < 0.5:
        return {"short": rng.choice([0, 1, 1, 2, 3, 5, 8])}
    if r < 0.68:
        return None
    if r < 0.86:
        bads = [10**6, 2**64, 0, 1, 2, 3]
        if key == "c" or write:
            bads.append(-1)
        return {"bad": rng.choice(bads)}
    if r < 0.9:
        return {"wrong": 1}
    c, m, e = rng.choice(EXC)
    return {"raise": c, "msg": m, "errno": e, "mro": [k.__name__ for k in CLASSES[c].__mro__]}


def sstep(rng):
    r = rng.random()
    if r < 0.55:
        return None
    if r < 0.8:
        return {"bad": rng.choice([-1, -5, 2**64, 0, 3])}
    if r < 0.85:
        return {"wrong": 1}
    # a BlockingIOError subclass from seek counts as blocking in the write path
    c, m = rng.choice([("ValueError", "boom"), ("OSError", "bad"), ("MyBlockingError", "x")])
    return {"raise": c, "msg": m, "mro": [k.__name__ for k in CLASSES[c].__mro__]}


def qstep(rng):
    r = rng.random()
    if r < 0.5:
        return None
    if r < 0.85:
        return {"int": rng.choice([0, 1, 2, -1])}
    c, m, _ = rng.choice(EXC[:2])
    return {"raise": c, "msg": m}


def pyio_diff_dec(v):
    if isinstance(v, dict) and "b" in v:
        return bytes(v["b"])
    if isinstance(v, dict) and "s" in v:
        return "".join(map(chr, v["s"]))
    return v


def cstep(rng, key):
    r = rng.random()
    if r < 0.6:
        return None
    if r < 0.82:
        return {"lie": rng.random() < 0.5}
    if r < 0.88:
        # any object: buffered_closed tests its truth, the getter returns it as it is
        return {"obj": rng.choice([0, 1, 7, -1, None, {"b": []}, {"b": [1]}, {"s": []}, {"s": [120]}])}
    if r < 0.9:
        # an object whose __bool__ raises
        c, m, _ = rng.choice(EXC[:2])
        return {"badbool": c, "msg": m, "mro": [k.__name__ for k in CLASSES[c].__mro__]}
    if key == "py" and rng.random() < 0.4:
        # a BlockingIOError, or a user subclass of it, from `closed`, with or without an
        # errno: write's `except BlockingIOError as e` (:1279) catches both and re-raises
        # BlockingIOError(e.errno, e.strerror, written). The model sees it as
        # `errno|strerror|characters_written`, as norm prints it, with its class's MRO
        eno, m = rng.choice([(None, "m"), (errno.EIO, "x"), (errno.EAGAIN, "q|z"), (7, "")])
        lmsg = f"{errno.errorcode.get(eno, eno)}|{m if eno is not None else None}|unset"
        c = rng.choice(["BlockingIOError", "MyBlockingClosed"])
        mro = [k.__name__ for k in (CLASSES.get(c) or BlockingIOError).__mro__]
        return {"raise": c, "msg": m, "errno": eno, "lmsg": lmsg, "mro": mro}
    c, m, _ = rng.choice(EXC[:2])
    return {"raise": c, "msg": m}


ATOMS = [{"s": [120]}, {"s": []}, {"s": [39]}, {"s": [97, 39, 34]}, {"s": [233, 10]}, 3, -1, 0, None,
         True, False, {"b": [97]}, {"b": [39, 0, 200]}, {"b": []}]
ARAISE = ["AttributeError", "MyAttributeError", "ValueError", "MyValueError", "LookupError", "OSError",
          "UnsupportedOperation"]


RA_STEPS = [{"obj": {"b": [97, 98]}}, {"obj": {"b": [10]}}, {"obj": {"b": []}}, {"obj": None},
            {"obj": {"s": [120]}}, {"obj": {"s": []}}, {"obj": 3}, {"obj": 0}, {"obj": True},
            {"raise": "ValueError", "msg": "ra", "mro": ["ValueError", "Exception", "BaseException", "object"]},
            {"selfrepr": 1}]


def astep_gen(rng, selfrepr=False):
    r = rng.random()
    if selfrepr and r < 0.15:
        return {"selfrepr": 1}
    if r < 0.7:
        return {"obj": rng.choice(ATOMS)}
    c = rng.choice(ARAISE)
    cls = CLASSES.get(c) or getattr(builtins, c)
    return {"raise": c, "msg": rng.choice(["m", "x y"]), "mro": [k.__name__ for k in cls.__mro__]}


def gen_op(rng, k, size, key, data):
    op = {"op": k}
    if k == "dealloc_warn" and rng.random() < 0.4:
        op["src"] = rng.choice(ATOMS)
    if k == "set_finalizing":
        op["b"] = rng.random() < 0.8
    if k == "readinto_obj":
        # a read-only bytes longer than buffer_size reaches the raw's readinto in _pyio,
        # which the model does not follow: io only
        objs = [None, 3, True, {"s": [120]}, {"b": []}, {"b": [97]}]
        if key == "c" or size >= 2:
            objs.append({"b": [97, 98]})
        if key == "c":
            objs.append({"b": [97] * (size + 1)} if 0 < size < 64 else {"b": [97] * 3})
        op["obj"] = rng.choice(objs)
        op["one"] = rng.random() < 0.5
    if k == "reinit":
        # a refused size is stored before it is refused; 2**48 frees the buffer and
        # then fails to allocate
        op["size"] = rng.choice([size, 4, 8, 0, -1, -5, 2**48])
    if k in ("read", "readline"):
        op["n"] = rng.choice([None, -1, -2, 0, 1, 2, 3, size, size + 1, 2 * size, 3 * size + 1, 30])
        if key == "c" and rng.random() < 0.05:
            op["n"] = rng.choice([M + 1, -M - 2])
        if key == "c" and k == "read" and rng.random() < 0.04:
            op["n"] = rng.choice(HUGE)
    if k == "read1":
        op["n"] = rng.choice([-1, 0, 1, 2, size, 2 * size])
        if key == "c" and rng.random() < 0.08:
            op["n"] = rng.choice(HUGE)
    if k == "peek":
        op["n"] = rng.choice([0, 1, 2, size])
    if k in ("readinto", "readinto1"):
        op["n"] = max(0, rng.choice([0, 1, 2, size, size + 1, 2 * size + 1, 20]))
    if k == "write":
        op["b"] = [rng.choice([97, 98, 10]) for _ in range(rng.choice(
            [0, 1, 2, 3, size - 1 if size > 1 else 1, size, size + 1, 2 * size, 3 * size + 2]))]
    if k == "seek":
        op["pos"] = rng.choice([0, 0, 1, 2, -1, -2, 5, 20, len(data), len(data) + 3]
                               + ([M + 1, 2**64, -M - 2] if key == "c" else []))
        op["whence"] = rng.choice([0, 0, 0, 1, 1, 2, 2, 3, 4, 5, -1])
    if k == "truncate":
        op["n"] = rng.choice([None, 0, 1, 5, 20, -1])
    return op


HOOK_OPS = ["read", "read1", "peek", "readinto", "readline", "write", "flush", "tell", "seek",
            "truncate", "close", "close", "detach", "detach", "closed", "isatty", "reinit", "reinit",
            "repr", "name", "fileno", "dealloc_warn"]


def gen_stale_mro(rng):
    """A seek that raises a BlockingIOError subclass, caught, then the raw's own
    ValueError from a later seek: each exception carries its own class, so the second
    is not taken for blocking (`BufferedRandom(raw, 4)` over b'abcdefgh' whose readinto
    answers 4 without storing)."""
    fn = rng.choice(["buf_c", "buf_py"])
    c = {"mod": "pyio", "fn": fn, "kind": 2, "size": rng.choice([2, 4, 8]),
         "data": list(b"abcdefgh"), "flags": [1, 1, 1],
         "rs": [{"bad": rng.choice([1, 2, 4])}], "ws": [],
         "ss": [None] * rng.choice([0, 0, 1]) + [sstep(rng) if rng.random() < 0.3 else
                {"raise": "MyBlockingError", "msg": "x",
                 "mro": [k.__name__ for k in CLASSES["MyBlockingError"].__mro__]}],
         "cs": [], "hooks": [], "qs": [], "flushRet": None, "closeFail": None}
    c["mask"] = fn == "buf_c"
    ops = [{"op": "seek", "pos": rng.choice([0, 1]), "whence": 0}, {"op": "read", "n": 1},
           {"op": "write", "b": list(b"zz")}, {"op": "write", "b": list(b"yyyy")}]
    if rng.random() < 0.5:
        ops.insert(rng.randrange(1, len(ops)), {"op": rng.choice(["tell", "flush", "seek"]), "pos": -1, "whence": 1})
    c["ops"] = ops + [{"op": "closed"}]
    return c


def gen_tell_wrap(rng):
    """tell() with a raw position near 2**63 - 1: a writer (or random) holding k buffered bytes
    subtracts RAW_OFFSET = -k in Py_off_t, which wraps; a reader's RAW_OFFSET is positive.
    C's __init__ asks raw.tell() first (answered honestly), _pyio's does not."""
    fn = rng.choice(["buf_c", "buf_py"])
    kind = rng.choice([0, 1, 2, 2])
    size = rng.choice([4, 16])
    p = rng.choice([M, M - 1, M - 2, M - 3, M - 5, M - 9, M - 10, M - 11, M - 15, M - 16, 2**62, 0])
    c = {"mod": "pyio", "fn": fn, "kind": kind, "size": size, "data": list(b"abcdefghijklmnop"),
         "flags": [1, 1, 1], "rs": [], "ws": [],
         "ss": ([None] if fn == "buf_c" else []) + [{"bad": p}, {"bad": p}],
         "cs": [], "hooks": [], "qs": [], "flushRet": None, "closeFail": None, "mask": False}
    ops = []
    if kind != 0:
        ops.append({"op": "write", "b": [120] * rng.choice([1, 2, size - 1])})
    if kind != 1 and rng.random() < 0.5:
        ops.insert(0, {"op": "read", "n": rng.choice([1, 2])})
    c["ops"] = ops + [{"op": "tell"}, {"op": "tell"}, {"op": "closed"}]
    return c


def gen_seek_edge(rng):
    """seek(p, w) after read(k), with p at the edges of the in-buffer path (-pos, 0, READAHEAD,
    READAHEAD + 1, for whence 0 and 1) and at the Py_off_t bounds (-2**63, where C's
    target - RAW_OFFSET wraps for whence 1), then tell() and read(1)."""
    fn = rng.choice(["buf_c", "buf_py"])
    kind = rng.choice([0, 2])
    size = rng.choice([1, 2, 4, 8])
    data = list(b"0123456789abcdef")[:rng.choice([3, 10, 16])]
    c = {"mod": "pyio", "fn": fn, "kind": kind, "size": size, "data": data,
         "flags": [1, 1, 1], "rs": [], "ws": [], "ss": [], "cs": [], "hooks": [], "qs": [],
         "flushRet": None, "closeFail": None, "mask": False}
    k = rng.choice([0, 1, 2, 3])
    w = rng.choice([0, 1])
    p = rng.choice([-1, 0, 1, 2, 3, -2, size, size + 1, k, k + 1, k - 1, 2 * size])
    if fn == "buf_c" and rng.random() < 0.3:
        # nothing is written after this seek: a raw position near 2**63 would make the
        # harness raw pad its contents up to it
        p = rng.choice([-M - 1, -M, -M + 1, M, M - 1])
    ops = [{"op": "read", "n": k}, {"op": "seek", "pos": p, "whence": w}, {"op": "tell"},
           {"op": "read", "n": 1}]
    if kind == 2 and rng.random() < 0.4:
        ops.insert(1, {"op": "write", "b": [120] * rng.choice([1, 2])})
    c["ops"] = ops + [{"op": "closed"}]
    return c


def gen_huge_size(rng):
    """A case whose buffer size the C `Py_ssize_t` converter refuses (OverflowError
    before any raw call), or one of its bounds."""
    c = gen_case(rng)
    c["size"] = rng.choice([2**63, -2**63 - 1, 2**64, -2**64, 2**63 - 1, -2**63, 2**47, 2**48])
    return c


def gen_sub_iter(rng):
    """next() on a C subclass of BufferedReader/BufferedRandom whose readline() is overridden
    (bufferedio.c:1516-1526: by method lookup, a non-bytes line raises OSError). No hooks and
    no name: the subclass's tp_name would show in repr."""
    kind = rng.choice([0, 2])
    c = {"mod": "pyio", "fn": "buf_c", "kind": kind, "size": rng.choice([1, 4, 8]),
         "data": [rng.choice([97, 10]) for _ in range(rng.choice([0, 3, 10]))], "flags": [1, 1, 1],
         "rs": [], "ws": [], "ss": [], "cs": [], "hooks": [], "qs": [], "flushRet": None,
         "closeFail": None, "mask": False,
         "rlS": [rng.choice([{"obj": {"b": [97, 10]}}, {"obj": {"b": []}}, astep_gen(rng)])
                 for _ in range(rng.choice([1, 2, 3]))]}
    ops = [{"op": "next"} for _ in range(rng.randint(1, 5))]
    if rng.random() < 0.3:
        ops.insert(rng.randrange(len(ops)), {"op": rng.choice(["close", "read", "detach"]), "n": 1})
    c["ops"] = ops + [{"op": "closed"}]
    return c


GETRAISE = ["AttributeError", "MyAttributeError", "RuntimeError", "ValueError", "MyValueError",
            "LookupError", "OSError"]


def gen_readall_get(rng):
    """read() of everything on a raw whose `readall` is a property that raises (logged as
    readall_get): an AttributeError (or a subclass) means no readall, so raw.read() is called;
    anything else propagates from read() (bufferedio.c:1713-1715; _pyio's hasattr). Sometimes
    after read(k) left bytes buffered, sometimes with a hook re-entering from the getter."""
    fn = rng.choice(["buf_c", "buf_py"])
    kind = rng.choice([0, 2])
    size = rng.choice([1, 2, 4, 8])
    cls = rng.choice(GETRAISE)
    k = CLASSES.get(cls) or getattr(builtins, cls)
    c = {"mod": "pyio", "fn": fn, "kind": kind, "size": size,
         "data": [rng.choice([97, 98, 10]) for _ in range(rng.choice([0, 3, 10]))], "flags": [1, 1, 1],
         "rs": [], "ws": [], "ss": [], "cs": [], "hooks": [], "qs": [], "flushRet": None,
         "closeFail": None, "mask": False,
         "ra": {"raises": {"raise": cls, "msg": rng.choice(["m", "x y"]), "mro": [x.__name__ for x in k.__mro__]}}}
    ops = [{"op": "read", "n": rng.choice([None, -1])} for _ in range(rng.choice([1, 2]))]
    if rng.random() < 0.5:
        ops.insert(0, {"op": "read", "n": rng.choice([1, 2])})
    if kind == 2 and rng.random() < 0.3:
        ops.insert(0, {"op": "write", "b": [120] * rng.choice([1, 3])})
    if rng.random() < 0.25:
        ticks = rng.sample(range(1, 6), rng.choice([1, 2]))
        c["hooks"] = [[t, gen_op(rng, rng.choice(HOOK_OPS), size, fn.split("_")[1], c["data"])] for t in ticks]
        if fn == "buf_c" and any(h[1]["op"] == "reinit" for h in c["hooks"]):
            c["mask"] = True
            for h in c["hooks"]:
                if h[1]["op"] in ("readline", "next"):
                    h[1]["op"] = "read"
    c["ops"] = ops + [{"op": "closed"}]
    for op in c["ops"] + [h[1] for h in c["hooks"]]:
        if op["op"] == "sizeof":
            op["basic"] = CLS[fn.split("_")[1], kind].__basicsize__
    return c


def gen_readinto_loop(rng):
    """readinto(b)/readinto1(b) with len(b) several times buffer_size over a raw whose readinto
    answers short counts, EOF, None (would block) or an exception, so readinto's loop
    (bufferedio.c:1128-1168) goes round several times: by direct reads into b
    (remaining > buffer_size) and by fills of the buffer copied out, with or without bytes
    already written when None or EOF comes; sometimes after read(k) left bytes buffered."""
    fn = rng.choice(["buf_c", "buf_py"])
    kind = rng.choice([0, 2])
    size = rng.choice([1, 2, 3, 4, 8])
    rs = []
    for _ in range(rng.choice([0, 2, 4, 6, 8])):
        r = rng.random()
        if r < 0.6:
            rs.append({"short": rng.choice([0, 1, 1, 2, 3, 5, 8, 100])})
        elif r < 0.75:
            rs.append(None)
        elif r < 0.88 and fn == "buf_py":
            # an int of either sign with nothing stored: `written` can go below 0, and past len(b)
            rs.append({"bad": rng.choice([-1, -1, -2, -3, -7, 1, 2, 50])})
        else:
            cl, m, e = rng.choice(EXC[:4])
            rs.append({"raise": cl, "msg": m, "errno": e, "mro": [x.__name__ for x in CLASSES[cl].__mro__]})
    c = {"mod": "pyio", "fn": fn, "kind": kind, "size": size,
         "data": [rng.choice([97, 98, 10, 0]) for _ in range(rng.choice([0, 5, 20, 40, 70]))],
         "flags": [1, 1, 1], "rs": rs, "ws": [], "ss": [], "cs": [], "hooks": [], "qs": [],
         "flushRet": None, "closeFail": None, "mask": False}
    ops = []
    for _ in range(rng.choice([1, 2, 3])):
        ops.append({"op": rng.choice(["readinto", "readinto", "readinto1"]),
                    "n": rng.choice([size + 1, 2 * size, 2 * size + 1, 3 * size + 2, 7, 20, 40])})
    if rng.random() < 0.4:
        ops.insert(0, {"op": "read", "n": rng.choice([1, 2])})
    if kind == 2 and rng.random() < 0.2:
        ops.insert(0, {"op": "write", "b": [120] * rng.choice([1, 3])})
    c["ops"] = ops + [{"op": "closed"}]
    return c


def gen_case(rng):
    fn = rng.choice(["buf_c", "buf_py"])
    key = fn.split("_")[1]
    kind = rng.choice([0, 1, 2, 2])
    size = rng.choice([1, 2, 3, 4, 5, 8, 16, 16, 32])
    if rng.random() < 0.03:
        size = rng.choice([0, -1])
    data = [rng.choice([97, 98, 10, 0]) for _ in range(rng.choice([0, 3, 10, 40, 70]))]
    flags = [1, 1, 1]
    if rng.random() < 0.12:
        flags[rng.randrange(3)] = 0
    c = {"mod": "pyio", "fn": fn, "kind": kind, "size": size, "data": data, "flags": flags,
         "rs": [rstep(rng, key, False) for _ in range(rng.choice([0, 0, 2, 5]))],
         "ws": [rstep(rng, key, True) for _ in range(rng.choice([0, 0, 2, 5]))],
         "ss": [sstep(rng) for _ in range(rng.choice([0, 0, 0, 2]))],
         "cs": [cstep(rng, key) for _ in range(rng.choice([0, 0, 0, 2, 4]))],
         "hooks": [],
         "qs": [qstep(rng) for _ in range(rng.choice([0, 0, 0, 0, 1, 2, 4]))],
         "flushRet": rng.choice([None, None, None, 42]),
         "closeFail": ["ValueError", "cl"] if rng.random() < 0.1 else None,
         "truncRet": rng.choice([None, None, None, 7, 0, -3])}
    # a reader whose class overrides writable() (py only: C's reader refuses truncate
    # by its own flag)
    if key == "py" and kind == 0 and rng.random() < 0.3:
        c["wsub"] = [qstep(rng)]
    # a raw with its own readall() or with none (then read() is called until b''/None)
    if kind != 1 and rng.random() < 0.25:
        steps = [rng.choice(RA_STEPS) for _ in range(rng.choice([0, 1, 2, 3, 4]))]
        c["ra"] = {rng.choice(["custom", "absent"]): steps}
    # scripted name, mode, fileno(), isatty(), _dealloc_warn and close()'s answer
    if rng.random() < 0.35:
        c["nameS"] = [astep_gen(rng, True) for _ in range(rng.choice([1, 1, 2, 3]))]
    if rng.random() < 0.2:
        c["modeS"] = [astep_gen(rng) for _ in range(rng.choice([1, 2]))]
    if rng.random() < 0.2:
        c["filenoS"] = [astep_gen(rng) for _ in range(rng.choice([1, 2]))]
    if rng.random() < 0.2:
        c["isattyS"] = [astep_gen(rng) for _ in range(rng.choice([1, 2]))]
    if rng.random() < 0.2:
        c["dwarn"] = [astep_gen(rng) for _ in range(rng.choice([0, 1, 2]))]
    if rng.random() < 0.25:
        c["closeRet"] = rng.choice([1, 0, {"s": [120]}, True, None])
    if rng.random() < 0.4:
        ticks = rng.sample(range(1, 12), rng.choice([1, 1, 2, 3]))
        c["hooks"] = [[t, gen_op(rng, rng.choice(HOOK_OPS), size, key, data)] for t in ticks]
    # an int answer in range that moves no byte: the C buffer then holds bytes
    # nobody wrote, which compare by length only
    c["mask"] = key == "c" and any(s and "bad" in s and 0 < s["bad"] < 2**63 for s in c["rs"])
    names = ["seek", "seek", "tell", "tell", "flush", "closed", "readable", "writable", "seekable",
             "isatty", "fileno", "name", "mode", "getstate", "truncate", "reinit", "repr", "repr",
             "sizeof", "dealloc_warn", "close", "set_finalizing", "readinto_obj"]
    if kind != 1:
        names += ["read"] * 4 + ["read1", "read1", "peek", "peek", "readinto", "readinto", "readinto1",
                                 "readline", "readline", "next"]
    if kind != 0:
        names += ["write"] * 5
    if kind == 1:
        # a writer's next() calls its readline(), IOBase's: self.read(1)
        names += ["next"]
    ops = [gen_op(rng, rng.choice(names), size, key, data) for _ in range(rng.randint(1, 10))]
    if c.get("ra"):
        for _ in range(rng.choice([1, 2])):
            ops.insert(rng.randrange(len(ops) + 1), {"op": "read", "n": rng.choice([None, -1])})
    if rng.random() < 0.3:
        ops.append({"op": "close"})
    if rng.random() < 0.3:
        ops += [{"op": rng.choice(["read", "tell", "flush", "peek", "write", "seek", "closed"]),
                 "n": 1, "b": [97], "pos": 0, "whence": 0}]
    if rng.random() < 0.15:
        # a second close, and what is left to do after one that failed
        ops += [{"op": "close"}, {"op": rng.choice(["close", "read1", "write", "flush", "closed"]),
                                  "n": rng.choice([0, 1]), "b": [97]}]
    if rng.random() < 0.12:
        ops.append({"op": "detach"})
    ops.append({"op": "closed"})
    cls = WSubReader if c.get("wsub") else CLS[key, kind]
    for op in ops + [h[1] for h in c["hooks"]]:
        if op["op"] == "sizeof":
            op["basic"] = cls.__basicsize__
    # a re-entered __init__ can leave a C method reading a buffer nobody filled
    if key == "c" and any(h[1]["op"] == "reinit" for h in c["hooks"]):
        c["mask"] = True
    if c["mask"]:
        # where readline stops depends on the uninitialized bytes it scans for b"\n",
        # which no model can predict: those cases read instead
        for op in ops + [h[1] for h in c["hooks"]]:
            if op["op"] in ("readline", "next"):
                op["op"], op["n"] = "read", op.get("n")
    c["ops"] = ops
    return c


def apply(f, op):
    k = op["op"]
    if k in ("read", "readline"):
        return getattr(f, k)(op["n"])
    if k == "read1":
        return f.read1(op["n"])
    if k == "peek":
        return f.peek(op["n"])
    if k == "readinto_obj":
        return getattr(f, "readinto1" if op["one"] else "readinto")(pyio_diff_dec(op["obj"]))
    if k in ("readinto", "readinto1"):
        b = bytearray(b"\xff" * op["n"])
        r = getattr(f, k)(b)
        return [r, bytes(b)]
    if k == "write":
        return f.write(bytes(op["b"]))
    if k == "seek":
        return f.seek(op["pos"], op["whence"])
    if k == "truncate":
        return f.truncate(op["n"])
    if k == "next":
        return next(f)
    if k == "closed":
        v = f.closed
        return "<BadBool>" if isinstance(v, BadBool) else v
    if k == "detach":
        # the raw object, or None when a re-entrant detach ran inside the flush
        r = f.detach()
        return True if r is CUR_RAW[0] else r
    if k == "name":
        return f.name
    if k == "mode":
        return f.mode
    if k == "reinit":
        f.__init__(CUR_RAW[0], op["size"])
        return None
    if k == "repr":
        return repr(f)
    if k == "sizeof":
        return f.__sizeof__()
    if k == "dealloc_warn":
        return f._dealloc_warn(pyio_diff_dec(op["src"]) if "src" in op else f)
    if k == "set_finalizing":
        f._finalizing = op["b"]
        return None
    if k == "close" and CUR_KEY[0] == "c":
        # the __context__ of what C's close() raised, noted in the raw's log
        try:
            return f.close()
        except Exception as e:
            if e.__context__ is not None:
                n = norm(e.__context__)
                CUR_RAW[0].calls.append(["ctx", n["exc"], n["msg"]])
            raise
    if k == "getstate":
        return f.__getstate__()
    return getattr(f, k)()


def norm(e):
    if type(e) is BlockingIOError:
        # C passes the thread's `errno` (bufferedio.c:760), which the model does not track
        eno = "errno" if CUR_KEY[0] == "c" else errno.errorcode.get(e.errno, e.errno)
        cw = getattr(e, 'characters_written', 'unset')
        msg = f"{eno}|{e.strerror}|{cw}"
        # the whole object of _set_BlockingIOError (bufferedio.c:760-761): args is exactly
        # (errno, strerror, characters_written) and filename None; anything else shows up
        if cw != "unset":
            exp = (e.errno, e.strerror, cw)
        elif e.errno is not None or e.strerror is not None:
            exp = (e.errno, e.strerror)
        else:
            exp = e.args
        if e.args != exp or e.filename is not None or e.filename2 is not None:
            msg += f"|args={e.args!r}|filename={e.filename!r}"
        return {"exc": "BlockingIOError", "msg": msg}
    if type(e) is SystemError and ("without setting an exception" in str(e)
                                   or str(e) == "error return without exception set"):
        # the text depends on whether the call site was specialized; the model's `~` text
        return {"exc": "SystemError", "msg": "~NULL without an exception"}
    return pyio_diff.norm(e)


def mask(r):
    """Bytes compare by length: {"b": [...]} becomes zeros."""
    if isinstance(r, dict):
        if set(r) == {"b"}:
            return {"b": [0] * len(r["b"])}
        return {k: mask(v) for k, v in r.items()}
    if isinstance(r, list):
        return [mask(x) for x in r]
    return r


def run_case(c):
    global CTX
    CTX = {"hung": False}
    key = c["fn"].split("_")[1]
    CUR_KEY[0] = key
    raw = RAWS[key]()
    raw.setup(c)
    CUR_RAW[0] = raw
    cls = CLS[key, c["kind"]]
    if c.get("rlS"):
        cls = CSubReader if c["kind"] == 0 else CSubRandom
    WSUB[0] = c.get("wsub")
    if WSUB[0]:
        cls = WSubReader
    f = cls.__new__(cls)
    # _pyio's constructors build the object as they go, so its hooks are armed (and
    # counted) only once __init__ has returned; C's run during __init__, where `ok` is 0
    raw.buf = f if key == "c" else None
    try:
        try:
            f.__init__(raw, c["size"])
        except Exception as e:
            # with the raw calls the constructor made before it raised
            return dict(norm(e), log=list(raw.calls))
        if key == "py":
            raw.buf, raw.n = f, 0
        out = []
        for op in c["ops"]:
            out.append(outcome(lambda: apply(f, op)))
            if CTX["hung"]:
                return {"ok": None, "hang": True}
    except Deadlock:
        return {"ok": None, "hang": True}
    finally:
        # finalizing `f` after this returns flushes and closes the raw
        raw.disarm()
    if c["mask"]:
        out = mask(out)
    return {"ok": out, "log": list(raw.calls), "data": list(raw.d), "pos": raw.p}


# A child that has not answered by then is blocked for good: its outcome is a hang.
HANG_SECONDS = 5


def run_forked(c):
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(r)
        # an abort prints "Fatal Python error" there
        os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
        try:
            data = json.dumps(run_case(c)).encode()
        except BaseException as e:
            data = json.dumps({"harness": repr(e)}).encode()
        with os.fdopen(w, "wb") as fo:
            fo.write(data)
        os._exit(0)
    os.close(w)
    chunks, deadline = [], time.monotonic() + HANG_SECONDS
    with os.fdopen(r, "rb") as fi:
        while True:
            left = deadline - time.monotonic()
            ready = select.select([fi], [], [], max(left, 0))[0]
            if not ready:
                os.kill(pid, signal.SIGKILL)
                os.waitpid(pid, 0)
                return {"ok": None, "hang": True}
            chunk = os.read(fi.fileno(), 1 << 16)
            if not chunk:
                break
            chunks.append(chunk)
    _, status = os.waitpid(pid, 0)
    if os.WIFSIGNALED(status):
        return {"ok": None, "crash": True} if os.WTERMSIG(status) in (signal.SIGSEGV, signal.SIGBUS, signal.SIGABRT, signal.SIGFPE) else {
            "signal": os.WTERMSIG(status)}
    return json.loads(b"".join(chunks))


def run_python(c):
    # a case that calls back into the object can crash or block the process
    if c["hooks"]:
        return run_forked(c)
    return run_case(c)


# CHUNK_START=k skips the first k cases of the seed, so one seed's cases can be run in
# chunks (`--cases` is then the chunk length)
_SEEN = [0]


def gen_chunk(rng):
    c = gen_case(rng)
    _SEEN[0] += 1
    return c if _SEEN[0] > int(os.environ.get("CHUNK_START", "0")) else None


def main():
    """common.main, except for a case the model calls undefined behaviour ("ub": a
    memcpy of a negative length, a store through a stale or NULL pointer above the
    unmapped page). Its outcome is not compared, and it is not counted in "agree":
    only the results of the operations that finished before the UB are, by running
    those operations alone (forked) and comparing their results with the model's.
    A UB inside `__init__` has no such prefix."""
    import argparse
    import random
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    cases = []
    while len(cases) < args.cases:
        c = gen_chunk(rng)
        if c is not None:
            cases.append(c)
    # 2% more cases from their own generator, so a seed's other cases stay as they were
    extra = random.Random(f"{args.seed}-{os.environ.get('CHUNK_START', '0')}")
    cases += [gen_stale_mro(extra) for _ in range(args.cases // 50)]
    cases += [gen_huge_size(extra) for _ in range(args.cases // 50)]
    cases += [gen_tell_wrap(extra) for _ in range(args.cases // 50)]
    cases += [gen_seek_edge(extra) for _ in range(args.cases // 50)]
    cases += [gen_sub_iter(extra) for _ in range(args.cases // 50)]
    cases += [gen_readall_get(extra) for _ in range(args.cases // 25)]
    cases += [gen_readinto_loop(extra) for _ in range(args.cases // 25)]
    mismatches, bad, by_fn = 0, 0, {}
    ub, ub_init, ub_pre_ok, ub_ops = 0, 0, 0, 0

    def report(c, py, lo):
        nonlocal mismatches
        mismatches += 1
        if mismatches <= 20:
            print(f"MISMATCH {json.dumps(c)}\n  python: {py}\n  lean:   {lo}", file=sys.stderr)

    for c, lo in zip(cases, common.run_lean(cases)):
        tot = by_fn.setdefault(c["fn"], [0, 0, 0])
        if lo.get("ub"):
            ub += 1
            tot[2] += 1
            pre = lo.get("prefix")
            if pre is None:
                ub_init += 1
                continue
            # the operations before the one the model calls UB, in a fresh process
            py = run_forked(dict(c, ops=c["ops"][:len(pre)]))
            if py.get("ok") == pre:
                ub_pre_ok += 1
                ub_ops += len(pre)
            else:
                report(c, py, lo)
            continue
        tot[0] += 1
        py = run_python(c)
        ok = "harness_error" not in lo and common.agree(py, lo)
        if ok and "exc" in lo and "log" in lo:
            ok = py.get("log") == lo["log"]
        tot[1] += ok
        if not ok:
            bad += 1
            report(c, py, lo)
    for fn, (n, good, u) in sorted(by_fn.items()):
        print(f"{fn:20s} {good}/{n} agree ({u} ub, not compared)")
    compared = len(cases) - ub
    print(f"ub cases: {ub} ({ub_init} in __init__); the results before the UB agree in "
          f"{ub_pre_ok}/{ub - ub_init} ({ub_ops} operations)")
    print(f"python {sys.version.split()[0]}: {compared - bad}/{compared} agree ({ub} ub, not compared)")
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
