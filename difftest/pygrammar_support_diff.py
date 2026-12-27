"""Differential test of lean/PyLean/PyGrammar/Support/ against the private helpers of the tokenizer and the parser.

Usage: python3 difftest/pygrammar_support_diff.py [--cases N] [--seed S] [--only fn,fn]

difftest/pygrammar_support.c includes the sources of vendor/cpython-3.15 and calls one function at a time on a state made here; it is
compiled into a small library, with the generated parser left out. Compared: the result, every field of the state, the exception with
its location, the calls of PyErr_WarnExplicitObject (which a hook may answer with any exception), and the message of Py_FatalError.
"""

import ctypes
import os
import re
import subprocess
import sys
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common
import pygrammar_support_iter as iters
import pygrammar_support_peg as peg

ROOT = Path(common.ROOT)
SRC = next(p for p in (Path(os.environ.get("CPYTHON_SRC", "/nonexistent")), ROOT / "vendor/cpython-3.15",
                       Path.home() / "pf/vendor/cpython-3.15") if p.exists())


def build():
    with tempfile.TemporaryDirectory() as d:
        so = Path(d, "support.so")
        table = re.search(r"static const int n_keyword_lists.*?\n};\n", (SRC / "Parser/parser.c").read_text(), re.S)
        Path(d, "support_keywords.h").write_text(table.group())
        inc = [d, ROOT / "difftest", SRC, SRC / "Include", SRC / "Include/internal", SRC / "Parser", sysconfig.get_path("include")]
        subprocess.run(["gcc", "-O1", "-w", "-DNDEBUG", "-shared", "-fPIC", *(f"-I{i}" for i in inc), "-o", so,
                        ROOT / "difftest/pygrammar_support.c"], check=True)
        return ctypes.PyDLL(str(so))


LIB = build()
LIB.tok_run.restype = ctypes.py_object
LIB.tok_run.argtypes = [ctypes.c_char_p, ctypes.py_object, ctypes.py_object]
iters.poke = LIB.tok_poke
FIELDS = ["buf", "cur", "inp", "null", "start", "done", "lineno", "firstLineno", "startingCol", "col", "level", "lineStart",
          "multiLineStart", "decodingErred", "decState", "encoding", "enc", "contLine", "extra", "implicitNewline", "reportWarnings",
          "modeIndex"]
E_OK, E_EOF, E_ERROR = 10, 11, 17


class SubSyntaxWarning(SyntaxWarning):
    pass


class SubSyntaxError(SyntaxError):
    pass


EXCS = [SyntaxWarning, SyntaxWarning, SubSyntaxWarning, DeprecationWarning, ValueError, KeyError, KeyboardInterrupt, SyntaxError]
CLS = {c.__name__: c for c in EXCS + [SubSyntaxError, LookupError, UnicodeError, OSError]}


def exn(rng, pool=EXCS):
    c = rng.choice(pool)
    return {"mro": [k.__name__ for k in c.__mro__], "msg": "7"}


def raw(x):
    """A list of numbers as the harness wants it: bytes."""
    return bytes(x) if isinstance(x, list) else x


def text(x):
    return None if x is None else "".join(map(chr, x))


def enc_exc(e):
    if e is None:
        return None
    loc = None
    if isinstance(e, SyntaxError) and (len(e.args) > 1 or e.filename is not None):
        loc = [e.filename and list(map(ord, e.filename)), e.lineno, e.offset, None if e.text is None else list(map(ord, e.text)),
               e.end_lineno, e.end_offset]
    msg = e.msg if isinstance(e, SyntaxError) else e.args[0] if type(e) is KeyError else str(e)
    return [type(e).__name__, msg, loc]


class Matcher:
    """The module of a warnings filter: it sees the module that the warning is for."""

    def match(self, module):
        CALLS[-1][4] = module
        return True


CALLS = []


def warn_env(hooks):
    """Answer the k-th warning with hooks[k]."""
    CALLS.clear()

    class First:
        def match(self, s):
            CALLS.append([None, s, None, None, None])
            return True

    def show(msg):
        c = CALLS[-1]
        c[0], c[2], c[3] = msg.category.__name__, list(map(ord, msg.filename)), msg.lineno
        h = hooks[len(CALLS) - 1] if len(CALLS) <= len(hooks) else None
        if h is not None:
            raise CLS[h["mro"][0]](h["msg"])

    warnings.filters[:] = [("always", First(), Warning, Matcher(), 0)]
    warnings._showwarnmsg = show


def run_tok(c):
    st = {k: raw(v) for k, v in c["st"].items() if k not in ("script", "filename", "module", "toks")}
    st["mem"] = raw(c["st"].get("mem", []))
    for k in ("filename", "module"):
        st[k] = text(c["st"].get(k))
    st["script"] = [(rc, bytes(b), done, move) for rc, b, done, move in c["st"].get("script", [])]
    fn = c["fn"][4:]
    if fn in iters.FNS:
        a = iters.to_args(c["args"], CLS)
    elif fn in peg.FNS:
        a = peg.to_args(c["args"], CLS)
        st["toks"] = [tuple(raw(x) if i == 1 else x for i, x in enumerate(t)) for t in c["st"].get("toks", [])]
    else:
        a = {k: raw(v) for k, v in c["args"].items() if k != "warn"}
    if "cat" in a:
        a["cat"] = CLS[a["cat"]]
    if a.get("exc") and fn not in iters.FNS:
        a["exc"] = CLS[a["exc"]["mro"][0]](a["exc"]["msg"])
    warn_env(c["args"].get("warn", []))
    r = LIB.tok_run(fn.encode(), st, a)
    if isinstance(r, str):
        return {"ok": r}
    v, d = r
    v = iters.result(fn, v) if fn in iters.FNS else peg.result(fn, v) if fn in peg.FNS else list(v) if isinstance(v, (bytes, tuple)) else v
    out = [list(d[k]) if isinstance(d[k], bytes) else d[k] for k in FIELDS]
    for w in CALLS:
        w[4] = None if w[4] is None else list(map(ord, w[4]))
    return {"ok": [v, out + [enc_exc(d["err"]), [list(w) for w in CALLS]]]}


NAME = list(map(ord, "<ä>"))
MOD = list(map(ord, "m.é"))
WORDS = [b"and ", b"nd", b"nd ", b"lse", b"lse:", b"or ", b"or", b"orx", b"r ", b"r(", b"f ", b"n", b"s", b"ot ", b"ot", b"o", b"l", b"ls",
         b"\n", b"\r\n", b"\r", b" \n", b"1", b"12_3", b"_", b"__1", b"1_", b"9", b"_9_9", b"abc", b"\xc3\xa9", b"\xe2\x82\xac", b"\xf0\x9f\x90\x8d",
         b"\xff", b"\x80", b"\xe0\x80\x80", b"\xed\xa0\x80", b"\xc3", b"\xe2\x82", b"\xc2\xa0", b"\xe2\x80\x8b", b"_x", b"x1", b"\0", b"\\", b"#"]


def line(rng, n=4):
    return b"".join(rng.choice(WORDS) for _ in range(rng.randint(0, n)))


def state(rng, body=None, before=None):
    before = line(rng, 2) if before is None else before
    first = rng.choice([b"", b"ab\n", b"\xc3\xa9\n"])
    body = line(rng) if body is None else body
    mem = first + before + body + (b"\n" if rng.random() < .6 else b"")
    cur = len(first) + len(before)
    s = {"mem": list(mem), "buf": rng.choice([0, 0, len(first), cur]), "cur": cur, "inp": len(mem), "lineno": rng.choice([0, 1, 5]),
         "firstLineno": rng.choice([1, 2]), "startingCol": rng.choice([-1, 0, 3]), "level": rng.randint(0, 2),
         "col": rng.choice([0, len(before), len(before), len(before), 2**31 - 3, -1]) if rng.random() < .3 else len(before),
         "lineStart": len(first), "multiLineStart": rng.choice([0, len(first)]), "filename": NAME,
         "module": rng.choice([MOD, None]) if rng.random() < .2 else MOD, "start": rng.choice([None, len(first), cur])}
    if s["module"] is None:
        s["module"] = MOD
    if rng.random() < .1:
        s["done"] = rng.choice([E_EOF, E_ERROR, 22])
    if rng.random() < .15:
        s["extra"] = True
    if rng.random() < .1:
        s["reportWarnings"] = False
    if rng.random() < .1:
        s["inp"] = rng.randint(cur, len(mem))
        s["mem"] = s["mem"][:s["inp"]]
    s["script"] = []
    for _ in range(rng.randint(0, 3)):
        if rng.random() < .8:
            s["script"].append([1, list(line(rng) + rng.choice([b"\n", b"\n", b"q"])), 0, int(rng.random() < .3)])
        else:
            s["script"].append([0, [], rng.choice([11, 17, 22]), 0])
    return s


def hooks(rng):
    return [exn(rng) if rng.random() < .5 else None for _ in range(2)]


def prev(st):
    c = st["cur"]
    return st["mem"][c - 1] if 0 < c <= len(st["mem"]) else 97


def ident(rng):
    pool = [b"a", b"_", b"Z", b"9", b"\xc3\xa9", b"\xe4\xb8\xad", b"\xc2\xb7", b"\xcc\x81", b"\xe2\x82\xac", b"\xc2\xa0", b"\xe2\x80\x8b",
            b"\xf0\x9d\x94\xb8", b"\xf0\x9f\x90\x8d", b"\xf3\xa0\x80\x81", b"\xff", b"\xed\xa0\x80", b"\xe4\xb8", b"\xc3"]
    k = rng.choice([5, 13, 18])
    return b"".join(rng.choice(pool[:k]) for _ in range(rng.randint(1, 4)))


COOKIE = [b"#", b"# ", b" ", b"\t", b"\x0c", b"coding", b"coding:", b"coding=", b"coding: ", b"coding:\t", b"-*- ", b"utf-8", b"utf8", b"UTF_8", b"UTF-8-sig",
          b"utf-8x", b"latin-1", b"Latin_1-unix", b"iso-8859-1", b"ISO-8859-15", b"iso-latin-1-dos", b"iso_latin_1_", b"cp1252", b"x", b":", b"=",
          b"\r", b"codin", b"g", b"\xc3\xa9", b"-", b"vim: set fileencoding="]


def cookie(rng):
    if rng.random() < .5:
        return rng.choice([b"#", b" # ", b"\t#", b"x#", b"\x0c# "]) + rng.choice([b"", b"-*- ", b"coding ", b"coding:, "]) + rng.choice([b"coding:", b"coding= ", b"coding: \t"]) \
            + rng.choice(COOKIE[11:23]) + rng.choice([b"", b" -*-", b".", b"_"])
    return b"".join(rng.choice(COOKIE) for _ in range(rng.randint(0, 6)))


SET_ERR = [LookupError, SyntaxError, SubSyntaxError, ValueError, UnicodeError, OSError, KeyboardInterrupt]


def gen(rng):
    fn = rng.choice(ONLY)
    st, a = state(rng), {}
    if fn in iters.FNS:
        return {"mod": "pygrammar", "fn": "sup." + fn, "st": st, "args": iters.gen(rng, fn, st)}
    if fn in peg.FNS:
        a = peg.gen(rng, fn, st, hooks(rng))
        return {"mod": "pygrammar", "fn": "sup." + fn, "st": st, "args": a}
    if fn == "containsNull":
        n = len(st["mem"])
        a = {"p": rng.randint(0, n), "n": rng.randint(0, n + 2)}
    elif fn == "backup":
        a = {"c": prev(st) if rng.random() < .7 else rng.choice([-1, 0, 97, 255, 353, -159])}
    elif fn == "lookahead":
        t = rng.choice([b"nd", b"lse", b"or", b"r", b"ot", b"", b"nd "])
        if rng.random() < .6:
            st = state(rng, rng.choice([t, t, t[:-1]]) + rng.choice([b"", b" ", b"x", b"\xc3\xa9", b"9"]))
        a = {"test": list(t)}
    elif fn == "verifyEnd":
        c = rng.choice(b"aefionaefion_xZ9j .\n")
        tail = {97: b"nd", 101: b"lse", 102: b"or", 105: rng.choice([b"f", b"n", b"s"]), 111: b"r", 110: b"ot"}.get(c, b"")
        st = state(rng, tail + line(rng, 2) if rng.random() < .7 else None, line(rng, 1) + bytes([c]))
        if rng.random() < .02:
            c = 200
        a = {"c": c, "msg": rng.choice(["decimal", "hexadecimal", "imaginary"]), "warn": hooks(rng)}
    elif fn == "verifyIdentifier":
        w = ident(rng)
        st = state(rng, None, b" " * rng.randint(0, 2) + w)
        st["start"] = st["cur"] - len(w)
        st["decodingErred"] = rng.random() < .05
    elif fn == "decimalTail":
        if rng.random() < .8:
            st = state(rng, "".join(rng.choice("0123456789__") for _ in range(rng.randint(0, 6))).encode() + rng.choice([b"", b"e", b".", b" "]))
    elif fn == "continuationLine":
        st = state(rng, rng.choice([b"\n", b"\r\n", b"\r", b"\r\r\n", b" \n", b""]))
        st["inp"] = min(st["inp"], st["cur"] + rng.choice([1, 2, 3, 50]))
        st["mem"] = st["mem"][:st["inp"]]
    elif fn == "syntaxerror":
        a = {"msg": "m é"}
    elif fn == "syntaxerrorKnown":
        a = {"msg": "m", "col": rng.choice([-2, -1, 0, 1, 2, 3, 5]), "ecol": rng.choice([-2, -1, 0, 1, 2, 4, 9])}
    elif fn == "warnInvalidEscape":
        a = {"c": rng.choice([123, 125, 123, 125, 97, 0x7f, 200, 255, 256 + 123]), "warn": hooks(rng)}
    elif fn == "parserWarn":
        a = {"cat": rng.choice(["SyntaxWarning", "DeprecationWarning"]), "msg": "invalid é literal", "warn": hooks(rng)}
    elif fn == "normalName":
        st["mem"] = list(rng.choice(COOKIE[11:23]) + rng.choice(COOKIE[11:23] + [b"", b"-", b"_"])) if rng.random() < .8 else \
            [rng.choice(b"utfUTF8-_latin1so59") for _ in range(rng.randint(0, 15))]
    elif fn in ("codingSpec", "checkCodingSpec"):
        w = cookie(rng)
        st["mem"] = list(b"zz\n" + w + rng.choice([b"\n", b"", b" # coding: ascii\n"]))
        a = {"p": 3, "n": min(len(st["mem"]) - 3, max(0, len(w) + rng.choice([0, 0, 1, -1, -3])))}
        st.update(buf=0, cur=0, inp=0, lineStart=0)
        if fn == "checkCodingSpec":
            st["encoding"] = rng.choice([None, None, list(b"utf-8"), list(b"cp1252")])
            st["contLine"] = rng.random() < .1
            st["decState"] = 1
            a["rc"] = int(rng.random() < .5)
            a["exc"] = exn(rng, SET_ERR) if a["rc"] == 0 else None
            st.pop("done", None)
    elif fn == "tokNew":
        a = {"c": rng.randint(0, 149)}
    elif fn in ("tokenSetup", "typeCommentSetup"):
        a = {"type": rng.choice([1, 2, 3, 4, 60, 61, 62, 63, 64, 65, 66, 5]), "a": rng.choice([None, 1]), "b": rng.choice([None, 2]),
             "init": rng.randint(0, 1), "col": rng.randint(-1, 3), "ecol": rng.randint(-1, 9)}
    c = {"mod": "pygrammar", "fn": "sup." + fn, "st": st, "args": a}
    # An error reported while cur < line_start decodes a negative length: only a script that splits a word over two lines gets there.
    r = run_tok(c)["ok"]
    return None if fn not in iters.FNS and isinstance(r, list) and r[1][-2] and r[1][-2][0] == "MemoryError" else c


ONLY = ["containsNull", "nextc", "backup", "lookahead", "verifyEnd", "verifyIdentifier", "decimalTail", "continuationLine", "syntaxerror",
        "syntaxerrorKnown", "indenterror", "warnInvalidEscape", "parserWarn", "normalName", "codingSpec", "checkCodingSpec", "tokenSetup",
        "typeCommentSetup", "tokNew", *peg.FNS, *iters.FNS]

if __name__ == "__main__":
    if "--only" in sys.argv:
        i = sys.argv.index("--only")
        ONLY = sys.argv[i + 1].split(",")
        del sys.argv[i:i + 2]
    common.main(gen, run_tok)
