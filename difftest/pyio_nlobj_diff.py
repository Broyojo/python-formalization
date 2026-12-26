"""Differential test of the newline code of Modules/_io/textio.c against PyIO/NlDecObj.lean and PyIO/NlLine.lean.

Usage: python3 difftest/pyio_nlobj_diff.py [--cases N] [--seed S]

* `nlobj`: io.IncrementalNewlineDecoder.decode with a scripted wrapped decoder, which raises, returns any object, and uses the
  IncrementalNewlineDecoder that called it (reset, setstate, __init__, decode). Compared: each result, whether it is the very
  object that the decoder gave, the exceptions, `pendingcr` (getstate), `seennl` (newlines) and the arguments of every call.
* `nlline`: find_control_char and _PyIO_find_line_ending, which are private. Their text is cut out of
  vendor/cpython-3.15/Modules/_io/textio.c and compiled, with its assertions, into a small library.
"""

import ctypes
import io
import subprocess
import sysconfig
import tempfile
from pathlib import Path

import common

SRC = next(p for p in (Path(common.ROOT) / "vendor", Path.home() / "pf/vendor",
                       Path.home() / "code/projects/python-formalization/vendor")
           if (p / "cpython-3.15").exists()) / "cpython-3.15/Modules/_io/textio.c"


def build():
    text = SRC.read_text()
    a = text.index("static const char *\nfind_control_char(")
    b = text.index("static PyObject *\n_textiowrapper_readline(")
    wrap = """
Py_ssize_t t_ctl(int kind, const char *s, Py_ssize_t i, Py_ssize_t len, Py_UCS4 ch) {
    const char *r = find_control_char(kind, s + i*kind, s + len*kind, ch);
    return r == NULL ? -1 : (r - s)/kind;
}
Py_ssize_t t_line(int tr, int un, PyObject *nl, int kind, const char *s, Py_ssize_t len, Py_ssize_t *consumed) {
    return _PyIO_find_line_ending(tr, un, nl, kind, s, s + len*kind, consumed);
}
"""
    with tempfile.TemporaryDirectory() as d:
        c, so = Path(d, "nl.c"), Path(d, "nl.so")
        c.write_text("#include <Python.h>\n#include <assert.h>\n" + text[a:b] + wrap)
        subprocess.run(["gcc", "-UNDEBUG", "-O1", "-fsanitize=undefined", "-fno-sanitize-recover", "-shared", "-fPIC", "-I",
                        sysconfig.get_path("include"), "-o", so, c], check=True)
        return ctypes.PyDLL(str(so))


LIB = build()
LIB.t_ctl.restype = LIB.t_line.restype = ctypes.c_ssize_t
LIB.t_ctl.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_ssize_t, ctypes.c_ssize_t, ctypes.c_uint32]
LIB.t_line.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.py_object, ctypes.c_int, ctypes.c_void_p, ctypes.c_ssize_t,
                       ctypes.POINTER(ctypes.c_ssize_t)]
CT = {1: ctypes.c_uint8, 2: ctypes.c_uint16, 4: ctypes.c_uint32}
CH = {1: [13, 13, 13, 10, 10, 10, 0, 97, 98, 14, 9, 255], 2: [0x10D, 0x10A, 0xD0A, 0xFFFF], 4: [0x1000D, 0x10FFFF, 0x1000A]}


def chars(rng, kind, n):
    al = CH[1] * (1 if kind == 1 else 2) + (CH[2] if kind >= 2 else []) + (CH[4] if kind == 4 else [])
    al = rng.choice([al, al, [10, 97], [13, 97], [13, 10], [97, 0, 300 if kind > 1 else 98], [269 if kind > 1 else 97, 10, 97]])
    return [rng.choice(al) for _ in range(rng.randint(0, n))]


def run_line(c):
    k, s = c["kind"], c["s"]
    buf = (CT[k] * (len(s) + 1))(*s, 0)
    if c["op"] == "ctl":
        r = LIB.t_ctl(k, buf, c["i"], len(s), c["ch"])
        return {"ok": None if r < 0 else r}
    cons = ctypes.c_ssize_t(c["consumed"])
    r = LIB.t_line(c["translated"], c["universal"], "".join(map(chr, c["nl"])), k, buf, len(s), ctypes.byref(cons))
    return {"ok": [r, cons.value]}


class S(str):
    pass


NAMED = {"NoneType": None, "int": 7, "bytes": b"a\r", "bytearray": bytearray(b"\n"), "list": ["\r"]}
LONG = "T" * 250


def make(o):
    if isinstance(o, str):
        return NAMED[o] if o in NAMED else type(o, (), {})()
    return "".join(map(chr, o))


class Dec:
    """The wrapped decoder."""

    def __init__(self, nl, objs, script):
        self.nl, self.objs, self.script, self.log, self.given = nl, objs, list(script), [], None

    def decode(self, input, final):
        assert type(final) is bool
        self.log.append([next(i for i, o in enumerate(self.objs) if o is input), final])
        if not self.script:
            raise ValueError("end")
        t = self.script.pop(0)
        for e in t["effs"]:
            try:
                if e[0] == "reset":
                    self.nl.reset()
                elif e[0] == "setstate":
                    self.nl.setstate((b"", 2 + e[1]))
                elif e[0] == "init":
                    self.nl.__init__(self if e[1] else None, e[2])
                else:
                    self.nl.decode(self.objs[e[1]], e[2] != 0)
            except (ValueError, TypeError):
                pass
        if t["out"] is None:
            raise ValueError("v")
        self.given = self.objs[t["out"]]
        return self.given

    def getstate(self):
        return b"", 0

    def setstate(self, s):
        pass

    def reset(self):
        pass


def run_dec(c):
    objs = [make(o) for o in c["objs"]]
    for i in c["sub"]:
        if type(objs[i]) is str:
            objs[i] = S(objs[i])
    nl = io.IncrementalNewlineDecoder.__new__(io.IncrementalNewlineDecoder)
    d = Dec(nl, objs, c["script"])
    if c["inited"]:
        nl.__init__(d if c["dec"] else None, c["translate"])
    out = []
    for op in c["ops"]:
        d.given = objs[op["input"]]
        try:
            r = nl.decode(d.given, op["final"])
            assert isinstance(r, str)
            r = [list(map(ord, r)), None if len(r) <= 1 else r is d.given]
        except Exception as e:
            r = [type(e).__name__, str(e)]
        try:
            n = nl.newlines
            n = () if n is None else (n,) if isinstance(n, str) else n
            out.append([r, bool(nl.getstate()[1] & 1), [k in n for k in ("\r", "\n", "\r\n")]])
        except ValueError as e:
            assert "not called" in str(e)
            out.append([r, None, None])
    return {"ok": [out, d.log]}


def run_python(c):
    return run_dec(c) if c["fn"] == "nlobj" else run_line(c)


def gen_case(rng):
    if rng.random() < .5:
        k = rng.choice([1, 1, 2, 4])
        s = chars(rng, k, rng.choice([3, 6, 12]))
        c = {"mod": "pyio", "fn": "nlline", "kind": k, "s": s}
        if rng.random() < .3:
            return c | {"op": "ctl", "i": rng.randint(0, len(s)), "ch": rng.choice([0, 9, 10, 13, 13, 97, 255])}
        nl = rng.choice([[13, 10], [13, 10], [13], [10], [97, 98], [97, 97, 98], [10, 97, 10], [255, 13]])
        if rng.random() < .5 and len(nl) > 1:
            i = rng.randint(0, len(s))
            c["s"] = s[:i] + nl[:rng.randint(1, len(nl))] + s[i:] * (rng.random() < .5)
        m = rng.random()
        return c | {"op": "line", "translated": m < .2, "universal": .1 < m < .5, "nl": nl,
                    "consumed": rng.choice([0, -7, 99])}
    objs = [chars(rng, rng.choice([1, 1, 2, 4]), rng.choice([1, 3, 6])) for _ in range(rng.randint(2, 5))]
    if rng.random() < .3:
        objs.append(rng.choice(sorted(NAMED) + ["Obj", LONG]))
    # the empty string and one-character strings are shared objects, and `int` 7 too: keep each object once
    objs = [o for i, o in enumerate(objs) if o not in objs[:i]]
    n = len(objs)

    def effs():
        r = rng.random()
        if r < .7:
            return []
        return [rng.choice([["reset"], ["setstate", rng.random() < .7], ["init", rng.random() < .7, rng.random() < .5],
                            ["decode", rng.randrange(n), rng.choice([0, 1])]]) for _ in range(rng.randint(1, 2))]
    script = [{"effs": effs(), "out": None if rng.random() < .08 else rng.randrange(n)} for _ in range(rng.randint(1, 8))]
    return {"mod": "pyio", "fn": "nlobj", "objs": objs, "script": script, "dec": rng.random() < .75,
            "sub": [i for i in range(n) if rng.random() < .15],
            "inited": rng.random() < .97, "translate": rng.random() < .6,
            "ops": [{"input": rng.randrange(n), "final": rng.choice([0, 0, 0, 1])} for _ in range(rng.randint(1, 5))]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
