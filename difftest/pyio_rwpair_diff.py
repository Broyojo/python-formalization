"""Differential test: _pyio.BufferedRWPair against the Lean model (PyIO/RWPair.lean).

Usage: python3 difftest/pyio_rwpair_diff.py [--cases N] [--seed S]

The pair's reader and writer are scripted objects that log every call (side, method,
arguments; a buffer argument as its length) and answer the next item of their side's
script, a value or an exception. For __init__, the reader and writer are such objects
and _pyio.BufferedReader / BufferedWriter are swapped for scripted calls on the same
sides. Exits non-zero on any mismatch. See difftest/common.py.
"""

import _pyio

import common
import pyio_diff

EXC = ["ValueError", "OSError", "LookupError", "BlockingIOError", "RuntimeError"]
EXCLS = {"ValueError": ValueError, "OSError": OSError, "LookupError": LookupError,
         "BlockingIOError": BlockingIOError, "RuntimeError": RuntimeError}
VALS = [None, True, False, 0, 1, 7, -1, b"", b"ab", "", "x"]


class Fake:
    def __init__(self, side, script, log):
        self.side, self.script, self.log = side, script, log

    def _call(self, name, *args):
        self.log.append([self.side, name, [pyio_diff.enc(a) for a in args]])
        if not self.script:
            return None
        a = self.script.pop(0)
        if isinstance(a, dict) and "raise" in a:
            raise EXCLS[a["raise"]](a["msg"])
        return dec(a)

    def read(self, *a): return self._call("read", *a)
    def readinto(self, b): return self._call("readinto", len(b))
    def readinto1(self, b): return self._call("readinto1", len(b))
    def write(self, b): return self._call("write", bytes(b))
    def peek(self, *a): return self._call("peek", *a)
    def read1(self, *a): return self._call("read1", *a)
    def readable(self): return self._call("readable")
    def writable(self): return self._call("writable")
    def flush(self): return self._call("flush")
    def close(self): return self._call("close")
    def isatty(self): return self._call("isatty")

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


def gen_case(rng):
    sr = [ans(rng) for _ in range(rng.randint(0, 6))]
    sw = [ans(rng) for _ in range(rng.randint(0, 6))]
    if rng.random() < 0.3:
        return {"mod": "pyio", "fn": "rwpair_init", "ansR": sr, "ansW": sw,
                "size": rng.choice([-1, 0, 1, 8192, 2**63])}
    ops = []
    for _ in range(rng.randint(1, 6)):
        k = rng.choice(OPS)
        op = {"op": k}
        if k == "read":
            op["n"] = rng.choice([None, -1, 0, 3, 2**63])
        elif k in ("readinto", "readinto1"):
            op["n"] = rng.choice([0, 1, 4])
        elif k == "write":
            op["b"] = rng.choice([[], [97], [0, 255, 10]])
        elif k in ("peek", "read1"):
            op["n"] = rng.choice([-1, 0, 1, 5, -2**63])
        ops.append(op)
    return {"mod": "pyio", "fn": "rwpair_py", "ansR": sr, "ansW": sw, "ops": ops}


def call_op(pair, op):
    k = op["op"]
    if k == "read":
        return pair.read(op["n"])
    if k in ("readinto", "readinto1"):
        return getattr(pair, k)(bytearray(op["n"]))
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


def run_python(c):
    log = []
    r = Fake("r", list(c["ansR"]), log)
    w = Fake("w", list(c["ansW"]), log)
    if c["fn"] == "rwpair_init":
        pair = object.__new__(_pyio.BufferedRWPair)
        saved = _pyio.BufferedReader, _pyio.BufferedWriter
        _pyio.BufferedReader = lambda raw, size: raw._call("BufferedReader", size)
        _pyio.BufferedWriter = lambda raw, size: raw._call("BufferedWriter", size)
        try:
            out = res(lambda: _pyio.BufferedRWPair.__init__(pair, r, w, c["size"]))
        finally:
            _pyio.BufferedReader, _pyio.BufferedWriter = saved
        done(r, w)
        return {"ok": [out], "log": log}
    pair = object.__new__(_pyio.BufferedRWPair)
    pair.reader, pair.writer = r, w
    out = [res(lambda: call_op(pair, op)) for op in c["ops"]]
    done(r, w)
    return {"ok": out, "log": log}


def done(r, w):
    """IOBase.__del__ of the pair reads `closed` (and may close) when it is collected:
    those calls go to a fresh log and answer None, outside the case."""
    r.script, w.script = [], []
    r.log = w.log = []


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
