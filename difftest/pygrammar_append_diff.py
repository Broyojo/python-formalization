"""Differential test of `append_char` and `append_charp`, Python/ast_unparse.c, against Unparse/CVis/Append.lean.

Usage: python3 difftest/pygrammar_append_diff.py [--cases N] [--seed S]

A small library includes the source of vendor/cpython-3.15 and calls the two functions in turn on one writer.
"""

import ctypes
import os
import subprocess
import sysconfig
import tempfile
from pathlib import Path

import common

SRC = next(p for p in (Path(os.environ.get("CPYTHON_SRC", "/nonexistent")), Path(common.ROOT) / "vendor/cpython-3.15",
                       Path.home() / "pf/vendor/cpython-3.15") if p.exists())
C = r"""
#define Py_BUILD_CORE 1
#include "Python.h"
#include "Python/ast_unparse.c"
__attribute__((visibility("default"))) PyObject *run(PyObject *ops) {
    PyUnicodeWriter *w = PyUnicodeWriter_Create(0);
    PyObject *out = PyList_New(0);
    for (Py_ssize_t i = 0; i < PyList_GET_SIZE(ops); i++) {
        PyObject *o = PyList_GET_ITEM(ops, i);
        int r = PyBytes_Check(o) ? append_charp(w, PyBytes_AS_STRING(o)) : append_char(w, (Py_UCS4)PyLong_AsUnsignedLong(o));
        PyObject *e = PyErr_GetRaisedException();
        PyList_Append(out, Py_BuildValue("(iN)", r, e ? e : Py_NewRef(Py_None)));
    }
    return Py_BuildValue("(NN)", PyUnicodeWriter_Finish(w), out);
}
"""


def build():
    with tempfile.TemporaryDirectory() as d:
        Path(d, "a.c").write_text(C)
        inc = [SRC, SRC / "Include", SRC / "Include/internal", sysconfig.get_path("include")]
        subprocess.run(["gcc", "-O1", "-w", "-DNDEBUG", "-shared", "-fPIC", "-fvisibility=hidden", "-ffunction-sections", "-Wl,--gc-sections",
                        *(f"-I{i}" for i in inc), "-o", f"{d}/a.so", f"{d}/a.c"], check=True)
        return ctypes.PyDLL(f"{d}/a.so")


LIB = build()
LIB.run.restype = ctypes.py_object
LIB.run.argtypes = [ctypes.py_object]
CHARS = [0, 1, 65, 127, 128, 255, 256, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF, 0x110000, 0x110041, 2**32 - 1]
PARTS = [b"", b"a", b"lambda ", b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x90\x8d", b"\xff", b"\xc3", b"\xed\xa0\x80", b"\xf4\x90\x80\x80", b"\0", b"\x7f"]


def gen(rng):
    def op():
        if rng.random() < .5:
            return rng.choice(CHARS) if rng.random() < .8 else rng.randrange(0x120000)
        return list(b"".join(rng.choice(PARTS) for _ in range(rng.randint(0, 4))))
    return {"mod": "pygrammar", "fn": "unpappend", "ops": [op() for _ in range(rng.randint(0, 6))]}


def run(c):
    text, out = LIB.run([bytes(o) if isinstance(o, list) else o for o in c["ops"]])
    return {"ok": [list(map(ord, text)), [[r, e and [type(e).__name__, str(e)]] for r, e in out]]}


if __name__ == "__main__":
    common.main(gen, run)
