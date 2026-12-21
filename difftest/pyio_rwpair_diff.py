"""Differential test: _pyio.BufferedRWPair and io.BufferedRWPair against the Lean models
(PyIO/RWPair.lean, PyIO/RWPairC.lean).

Usage: python3 difftest/pyio_rwpair_diff.py [--cases N] [--seed S]

Every object the pair touches is a scripted Fake with an identity (the raw reader
"rawR", the raw writer "rawW", or the k-th object a constructor made) that logs every
call (object, method, arguments; a caller's buffer by its identity) and answers the next
item of its own script, a value or an exception. For __init__ (`rwpair_init`), _pyio.BufferedReader /
BufferedWriter are swapped for a scripted call on the raw object that, unless it
raises, makes a new Fake; `rwpair_pyinit` runs the real _pyio constructors over the raw
Fakes instead; the pair's reader/writer attributes are reported by identity
afterwards. For the other methods the attributes are preset to objects 0 and 1, or left
unset. Exits non-zero on any mismatch. See difftest/common.py.

For io (C) the pair's reader and writer are struct fields made by __init__. For the
methods (`rwpair_c`) the pair is built over two Fakes in setup mode (objects 0 and 1,
answering True/0 silently), then the methods of the io.BufferedReader/Writer it made
(found with gc.get_referents) are replaced on the instances by those Fakes' methods, so
_forward_call's PyObject_GetAttr finds the scripted ones; `closed` is a getter (a data
descriptor), so it goes through io.BufferedWriter.closed to the writer's raw, Fake 1. A
pair with no sides is io.BufferedRWPair.__new__. For __init__ (`rwpair_cinit`) the real
io.BufferedReader/BufferedWriter run over the raw Fakes: they call readable()/writable()
and tell() on them, which the log records. C's close() reports the __context__ of
what it raises.
"""

import gc
import io

import _pyio

import common
import pyio_diff

EXC = ["ValueError", "OSError", "LookupError", "BlockingIOError", "RuntimeError"]
EXCLS = {"ValueError": ValueError, "OSError": OSError, "LookupError": LookupError,
         "BlockingIOError": BlockingIOError, "RuntimeError": RuntimeError}
VALS = [None, True, False, 0, 1, 7, -1, b"", b"ab", "", "x"]


class Fake:
    def __init__(self, ref, case):
        self.ref, self.case = ref, case
        self.script = list(case["scripts"].get(str(ref), []))
        self.setup = False
        case["fakes"].append(self)

    def _call(self, name, *args):
        if self.setup:
            return {"readable": True, "writable": True, "tell": 0, "closed": False}.get(name)
        self.case["log"].append([self.ref, name, list(args)])
        if not self.script:
            return None
        a = self.script.pop(0)
        if isinstance(a, dict) and "raise" in a:
            raise EXCLS[a["raise"]](a["msg"])
        return dec(a)

    def _buf(self, b):
        for k, x in self.case["bufs"].items():
            if x is b:
                return {"buf": k}
        return {"v": "?"}

    def _vals(self, a):
        return [{"v": pyio_diff.enc(x)} for x in a]

    def read(self, *a): return self._call("read", *self._vals(a))
    def readinto(self, b): return self._call("readinto", self._buf(b))
    def readinto1(self, b): return self._call("readinto1", self._buf(b))
    def write(self, b): return self._call("write", {"v": pyio_diff.enc(bytes(b))})
    def peek(self, *a): return self._call("peek", *self._vals(a))
    def read1(self, *a): return self._call("read1", *self._vals(a))
    def readable(self): return self._call("readable")
    def writable(self): return self._call("writable")
    def flush(self): return self._call("flush")
    def close(self): return self._call("close")
    def isatty(self): return self._call("isatty")
    def tell(self): return self._call("tell")

    @property
    def closed(self):
        return self._call("closed")


def dec(a):
    if isinstance(a, dict) and "b" in a:
        return bytes(a["b"])
    if isinstance(a, dict) and "s" in a:
        return "".join(map(chr, a["s"]))
    return a


def ans(rng):
    if rng.random() < 0.25:
        return {"raise": rng.choice(EXC), "msg": rng.choice(["m", "closed", ""])}
    return pyio_diff.enc(rng.choice(VALS))


OPS = ["read", "readinto", "write", "peek", "read1", "readinto1", "readable", "writable",
       "flush", "close", "isatty", "isatty", "closed"]


def scripts(rng, refs):
    return [[r, [ans(rng) for _ in range(rng.randint(0, 6))]] for r in refs if rng.random() < 0.9]


def gen_case(rng):
    c = gen_case_py(rng)
    if rng.random() < 0.5:
        if c["fn"] == "rwpair_init":
            c["fn"] = "rwpair_cinit"
            c["size"] = rng.choice([-1, 0, 1, 8192, 2**63, 2**47, -2**63 - 1])
            if rng.random() < 0.4:
                # reach BufferedWriter(...)'s failure, so the new reader is finalized
                c["size"] = rng.choice([1, 8192])
                tell = pyio_diff.enc(rng.choice([0, 0, 5, -1, "x"]))
                c["ans"] = [["rawR", [True, True, tell] + [ans(rng) for _ in range(rng.randint(0, 4))]],
                            ["rawW", [True, ans(rng) if rng.random() < 0.7 else True,
                                      ans(rng)]]]
        else:
            c["fn"] = "rwpair_c"
            both = rng.random() < 0.9
            c["reader"], c["writer"] = (0, 1) if both else (None, None)
    elif c["fn"] == "rwpair_init" and rng.random() < 0.5:
        # the real _pyio.BufferedReader/BufferedWriter over the raw Fakes
        c["fn"] = "rwpair_pyinit"
        if rng.random() < 0.5:
            # truthy answers that are not True, asked twice each (the pair, the constructor)
            t = lambda: pyio_diff.enc(rng.choice([True, 1, 7, "x", b"ab", 0, None]))
            c["ans"] = [["rawR", [t(), t()]], ["rawW", [t(), t()]]]
    return c


def gen_case_py(rng):
    if rng.random() < 0.3:
        return {"mod": "pyio", "fn": "rwpair_init", "ans": scripts(rng, ["rawR", "rawW"]),
                "reader": None, "writer": None, "made": 0,
                "size": rng.choice([-1, 0, 1, 8192, 2**63])}
    ops = []
    for _ in range(rng.randint(1, 6)):
        k = rng.choice(OPS)
        op = {"op": k}
        if k == "read":
            op["n"] = rng.choice([None, -1, 0, 3, 2**63])
        elif k in ("readinto", "readinto1"):
            op["buf"] = rng.randint(0, 2)
            op["len"] = rng.choice([0, 1, 4])
        elif k == "write":
            op["b"] = rng.choice([[], [97], [0, 255, 10]])
        elif k in ("peek", "read1"):
            op["n"] = rng.choice([-1, 0, 1, 5, -2**63])
        ops.append(op)
    return {"mod": "pyio", "fn": "rwpair_py", "ans": scripts(rng, [0, 1]),
            "reader": 0 if rng.random() < 0.9 else None,
            "writer": 1 if rng.random() < 0.9 else None, "made": 2, "ops": ops}


def call_op(pair, op, case):
    k = op["op"]
    if k == "read":
        return pair.read(op["n"])
    if k in ("readinto", "readinto1"):
        b = case["bufs"].setdefault(op["buf"], bytearray(op["len"]))
        return getattr(pair, k)(b)
    if k == "write":
        return pair.write(bytes(op["b"]))
    if k in ("peek", "read1"):
        return getattr(pair, k)(op["n"])
    if k == "closed":
        return pair.closed
    return getattr(pair, k)()


def res(f):
    try:
        return {"ok": pyio_diff.enc(f())}
    except Exception as e:
        return pyio_diff.norm(e)


def res_ctx(f):
    """res, with the __context__ of the exception (C's close chains the writer's)."""
    try:
        return {"ok": pyio_diff.enc(f())}
    except Exception as e:
        ctx = e.__context__
        return dict(pyio_diff.norm(e), ctx=None if ctx is None else pyio_diff.norm(ctx))


def ref_of(pair, attr):
    x = pair.__dict__.get(attr)
    return None if x is None else x.ref


def c_side(pair, cls):
    xs = [o for o in gc.get_referents(pair) if type(o) is cls]
    return xs[0] if xs else None


READER_METHODS = ["read", "peek", "read1", "readinto", "readinto1", "readable", "isatty", "close"]
WRITER_METHODS = ["write", "flush", "writable", "isatty", "close"]


def run_c(c, case):
    if c["fn"] == "rwpair_cinit":
        pair = io.BufferedRWPair.__new__(io.BufferedRWPair)
        r, w = Fake("rawR", case), Fake("rawW", case)
        out = [res(lambda: io.BufferedRWPair.__init__(pair, r, w, c["size"]))]
        # a constructor that finished made one object: its tell() is its last call
        made = sum(1 for e in case["log"] if e[1] == "tell")
        rd = 0 if c_side(pair, io.BufferedReader) is not None else None
        wr = 1 if c_side(pair, io.BufferedWriter) is not None else None
        return pair, out, rd, wr, made
    if c["reader"] is None:
        pair = io.BufferedRWPair.__new__(io.BufferedRWPair)
    else:
        fr, fw = Fake(0, case), Fake(1, case)
        fr.setup = fw.setup = True
        pair = io.BufferedRWPair(fr, fw)
        fr.setup = fw.setup = False
        reader, writer = c_side(pair, io.BufferedReader), c_side(pair, io.BufferedWriter)
        for m in READER_METHODS:
            setattr(reader, m, getattr(fr, m))
        for m in WRITER_METHODS:
            setattr(writer, m, getattr(fw, m))
    out = [(res_ctx if op["op"] == "close" else res)(lambda: call_op(pair, op, case)) for op in c["ops"]]
    return pair, out, c["reader"], c["writer"], c["made"]


def run_python(c):
    case = {"scripts": {}, "log": [], "bufs": {}, "fakes": [], "made": c["made"]}
    # the first script given for an object counts, as in the model's lookup
    for r, s in c["ans"]:
        case["scripts"].setdefault(str(r), s)
    if c["fn"] in ("rwpair_c", "rwpair_cinit"):
        pair, out, rd, wr, made = run_c(c, case)
        result = {"ok": out, "log": case["log"], "reader": rd, "writer": wr, "made": made}
        done(case)
        return result
    pair = object.__new__(_pyio.BufferedRWPair)
    if c["fn"] == "rwpair_pyinit":
        r, w = Fake("rawR", case), Fake("rawW", case)
        try:
            _pyio.BufferedRWPair.__init__(pair, r, w, c["size"])
            out, log = [{"ok": None}], list(case["log"])
        except Exception as e:
            # the log as the constructor left it: a half-built BufferedReader is finalized
            # (raw.closed, ...) only when this exception is freed, outside the model
            out, log = [pyio_diff.norm(e)], list(case["log"])
        rd = 0 if "reader" in pair.__dict__ else None
        wr = 1 if "writer" in pair.__dict__ else None
        result = {"ok": out, "log": log, "reader": rd, "writer": wr,
                  "made": (rd is not None) + (wr is not None)}
        done(case)
        return result
    if c["fn"] == "rwpair_init":
        r, w = Fake("rawR", case), Fake("rawW", case)

        def ctor(name):
            def make(raw, size):
                raw._call(name, {"v": size})
                k = case["made"]
                case["made"] += 1
                return Fake(k, case)
            return make
        saved = _pyio.BufferedReader, _pyio.BufferedWriter
        _pyio.BufferedReader, _pyio.BufferedWriter = ctor("BufferedReader"), ctor("BufferedWriter")
        try:
            out = [res(lambda: _pyio.BufferedRWPair.__init__(pair, r, w, c["size"]))]
        finally:
            _pyio.BufferedReader, _pyio.BufferedWriter = saved
    else:
        if c["reader"] is not None:
            pair.reader = Fake(c["reader"], case)
        if c["writer"] is not None:
            pair.writer = Fake(c["writer"], case)
        out = [res(lambda: call_op(pair, op, case)) for op in c["ops"]]
    result = {"ok": out, "log": case["log"], "reader": ref_of(pair, "reader"),
              "writer": ref_of(pair, "writer"), "made": case["made"]}
    done(case)
    return result


def done(case):
    """IOBase.__del__ of the pair reads `closed` (and may close) when it is collected:
    those calls go to a fresh log and answer None, outside the case."""
    case["log"] = []
    for f in case["fakes"]:
        f.script = []


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
