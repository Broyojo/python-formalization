"""Differential test: _pyio.BufferedRWPair against the Lean model (PyIO/RWPair.lean).

Usage: python3 difftest/pyio_rwpair_diff.py [--cases N] [--seed S]

Every object the pair touches is a scripted Fake with an identity (the raw reader
"rawR", the raw writer "rawW", or the k-th object a constructor made) that logs every
call (object, method, arguments; a caller's buffer by its identity) and answers the next
item of its own script, a value or an exception. For __init__, _pyio.BufferedReader /
BufferedWriter are swapped for a scripted call on the raw object that, unless it
raises, makes a new Fake; the pair's reader/writer attributes are reported by identity
afterwards. For the other methods the attributes are preset to objects 0 and 1, or left
unset. Exits non-zero on any mismatch. See difftest/common.py.
"""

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
        case["fakes"].append(self)

    def _call(self, name, *args):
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


def ref_of(pair, attr):
    x = pair.__dict__.get(attr)
    return None if x is None else x.ref


def run_python(c):
    case = {"scripts": {}, "log": [], "bufs": {}, "fakes": [], "made": c["made"]}
    # the first script given for an object counts, as in the model's lookup
    for r, s in c["ans"]:
        case["scripts"].setdefault(str(r), s)
    pair = object.__new__(_pyio.BufferedRWPair)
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
