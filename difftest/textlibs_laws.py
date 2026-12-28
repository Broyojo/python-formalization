"""Direct tests of laws that TextLibs proves: random inputs of the class of each Lean statement, on the real module, without the model.

Usage: python3 difftest/textlibs_laws.py --cases 20000 --seed 1 [--law NAME]
"""

import configparser
import contextlib
import copy
import datetime
import email
import errno
import filecmp
import gzip
import html
import io
import locale
import logging
import logging.config
import logging.handlers
import ntpath
import optparse
import os
import pathlib
import pickle
import posixpath
import pprint
import queue
import random
import re
import shutil
import mailbox
import stat
import string
import struct
import sys
import tarfile
import tempfile
import threading
import time
import traceback
import types
import unicodedata
import warnings
import wave
import weakref
import zipapp
import zipfile
import zlib
from cmd import Cmd
from html.parser import HTMLParser

import lawtest
import textlibs_pathlib


# --- Pp.PformatLaw: eval(pformat(x)) is x, up to the order of the items of dicts

def text(rng, n=12):
    pool = rng.choice(["ab c", "abc '\"\\\n\t", "a b\n\r\x0b\x85\u2028", "'\"{}[](),:# \\", "\ud800\udfff\U0010ffff\x00\xadé日 "])
    return "".join(rng.choice(pool) if rng.random() < .95 else chr(rng.randrange(0x110000)) for _ in range(rng.randrange(n)))


def value(rng, depth, key=False):
    k = rng.random()
    if depth == 0 or k < .5:
        c = rng.randrange(6)
        if c == 0:
            return None
        if c == 1:
            return rng.random() < .5
        if c == 2:
            return rng.choice([0, 1, -1, rng.randrange(-10**6, 10**6), rng.randrange(-2**70, 2**70)] + ([rng.randrange(10**4299, 10**4300)] if rng.random() < .02 else []))
        return text(rng, rng.choice([3, 12, 60]))
    n = rng.choice([0, 1, 1, 2, 3, 5])
    if key or k < .65:
        return tuple(value(rng, depth - 1, key) for _ in range(n))
    if k < .82:
        return [value(rng, depth - 1) for _ in range(n)]
    return {value(rng, min(depth - 1, 1), True): value(rng, depth - 1) for _ in range(n)}


def shape(v):
    """Types and contents; a dict without the order of its items"""
    if isinstance(v, (list, tuple)):
        return type(v), tuple(map(shape, v))
    if isinstance(v, dict):
        return dict, frozenset((shape(k), shape(x)) for k, x in v.items())
    return type(v), v


def law_pformat(rng):
    v = value(rng, rng.choice([1, 2, 3, 4]))
    if rng.random() < .02:
        for _ in range(rng.randrange(150, 195)):
            v = rng.choice([lambda: [v], lambda: (v,), lambda: {1: v}])()
    mode = rng.randrange(3)
    p = pprint.PrettyPrinter(indent=rng.choice([0, 1, 1, 2, 4, 20]), width=rng.choice([1, 2, 10, 20, 40, 80, 200, -3]), compact=mode == 1, expand=mode == 2, sort_dicts=rng.random() < .5)
    t = p.pformat(v)
    assert shape(eval(t)) == shape(v), (v, t)


# --- Hp.PlainPieces, Hp.Accounted

class Recorder(HTMLParser):
    def __init__(self, **k):
        self.log = []
        super().__init__(**k)


def recording(n):
    def f(self, *a):
        self.log.append((self.getpos(), n, a))
    return f


for _n in ["starttag", "startendtag", "endtag", "data", "charref", "entityref", "comment", "decl", "pi"]:
    setattr(Recorder, "handle_" + _n, recording(_n))
Recorder.unknown_decl = recording("unknown")
PARTS = ["<", ">", "</", "<!", "<!--", "-->", "--!>", "--", "-", "!", "<?", "<![CDATA[", "]]>", "<![if x]", "]>", "</>", "/", "/>", "=", " ", "\n", "\t", "a", "b", "A", "x1", "=v", "script", "<script>", "</script>", "</SCRIPT >", "<title>", "</title", "<textarea>",
         "</textarea>", "<style>", "<!DOCTYPE html>", "<a b=c>", "<br/>", "plain text", "<plaintext>", "<svg>", "</svg>", "\0", "é", "<xmp>", "</xmp>", "<noscript>", "</p attr=1>", "<!-->", "<!--->"]
AMP = ["&", "&amp;", "&lt", "&#65;", "&#x41;", "&#x", "&#", ";", "&nope;", "&notit;", "&copy", "'", '"', "='a>b'", '="q"', "&#1234567", "&a.b"]


def pieces(rng, t):
    cuts = sorted(rng.randrange(len(t) + 1) for _ in range(rng.choice([0, 1, 1, 2, 3, len(t)])))
    return [t[a:b] for a, b in zip([0] + cuts, cuts + [len(t)])]


def heard(kw, ds):
    p = Recorder(**kw)
    try:
        for d in ds:
            p.feed(d)
        p.close()
    except (AssertionError, ValueError) as e:
        return None, (type(e), str(e))
    return p.log, None


def setting(rng):
    return dict(convert_charrefs=rng.random() < .5, scripting=rng.random() < .5)


def law_html_pieces(rng):
    t = "".join(rng.choice(PARTS) for _ in range(rng.randrange(12)))
    assert not set(t) & set("&'\"")
    kw = setting(rng)
    out = []
    for ds in ([t], pieces(rng, t)):
        log, e = heard(kw, ds)
        l = []
        for _, n, a in log or ():
            if n != "data":
                l.append((n, a))
            elif l and l[-1][0] == "data":
                l[-1] = "data", l[-1][1] + a[0]
            else:
                l.append(("data", a[0]))
        out.append(([x for x in l if x != ("data", "")], e))
    if out[0][1] or out[1][1]:
        assert out[0][1] == out[1][1], (t, out)
    else:
        assert out[0] == out[1], (t, kw, out)


def says(kw, t, n, a):
    """Hp.Says: the piece t is what the call says"""
    if n == "data":
        return a[0] == t or kw["convert_charrefs"] and html.unescape(t) == a[0]
    if n in ("starttag", "startendtag", "endtag"):
        o = "</" if n == "endtag" else "<"
        return t.startswith(o) and t.endswith(">") and t[len(o):len(o) + len(a[0])].lower() == a[0] and a[0] != ""
    ends = {"charref": ["&#", ";", ""], "entityref": ["&", ";", ""], "decl": ["<!", ">", ""], "pi": ["<?", ">", ""], "unknown": ["<![", "]]>", ""]}
    if n == "comment":
        return any(t == "<!--" + a[0] + e for e in ["-->", "--!>", ">", "->", "", "-", "--", "--!"]) or any(t == o + a[0] + e for o in ("<!", "</") for e in (">", ""))
    o, *es = ends[n]
    return any(t == o + a[0] + e for e in es)


def law_html_accounted(rng):
    t = "".join(rng.choice(PARTS + AMP) for _ in range(rng.randrange(12)))
    kw = setting(rng)
    log, e = heard(kw, pieces(rng, t))
    if e:
        return
    starts = [0]
    for i, c in enumerate(t):
        if c == "\n":
            starts.append(i + 1)
    at = [starts[p[0] - 1] + p[1] for p, _, _ in log]
    skip = re.compile("(</>)*")
    unfinished = re.compile("(</>)*(</?[a-zA-Z].*)?", re.S)
    assert at == sorted(at), (t, log)
    first = at[0] if at else len(t)
    assert (skip if at else unfinished).fullmatch(t[:first]), (t, log)
    for i, (_, n, a) in enumerate(log):
        end = at[i + 1] if i + 1 < len(at) else len(t)
        rest = skip if i + 1 < len(at) else unfinished
        assert any(rest.fullmatch(t[k:end]) and says(kw, t[at[i]:k], n, a) for k in range(end, at[i], -1)), (t, kw, log, i)


# --- Wv.WriteLaw and Wv.RoundTrip

def wav(f, c, r, k, d):
    """Wv.wavBytes: the file by the RIFF format"""
    fmt = struct.pack("<HHLLHH", f, c, r, c * r * k, c * k, k * 8)
    fact = struct.pack("<4sLL", b"fact", 4, len(d) // (c * k)) if f == 3 else b""
    data = b"data" + struct.pack("<L", len(d)) + d + b"\0" * (len(d) % 2)
    body = b"WAVEfmt " + struct.pack("<L", len(fmt)) + fmt + fact + data
    return b"RIFF" + struct.pack("<L", len(body)) + body


class NoSeek(io.BytesIO):
    def seek(self, *a):
        raise OSError("no seek")
    tell = seek


def law_wave(rng):
    f = rng.choice([1, 1, 3])
    k = rng.choice([1, 2, 3, 4]) if f == 1 else rng.choice([4, 8])
    c = rng.choice([1, 2, 3, 6, (2**16 - 1) // k])
    r = rng.choice([1, 8000, 44100, 2**32 // (c * k) - 1])
    blocks = [(rng.random() < .5, rng.randbytes(rng.choice([0, 1, 2, k, c * k, 3 * c * k, 5 * c * k + 1]) % 5000)) for _ in range(rng.randrange(5))]
    audio = b"".join(b for _, b in blocks)
    n0 = rng.choice([0, 0, 1, 7, len(audio) // (c * k)])
    first = (n0 or (len(blocks[0][1]) if blocks else 0) // (c * k)) * c * k
    can = not (first == len(audio) and (len(blocks) == 1 or not any(p for p, _ in blocks))) or rng.random() < .5
    pre = rng.randbytes(rng.randrange(6))
    if can:
        out = io.BytesIO(pre)
        out.seek(len(pre))
    else:
        out = NoSeek()
        out.write(pre)
    with wave.open(out, "wb") as w:
        w.setparams((c, k, r, n0, "NONE", "not compressed", f) if f == 3 else (c, k, r, n0, "NONE", "x"))
        for patch, b in blocks:
            (w.writeframes if patch else w.writeframesraw)(b)
    data = out.getvalue()
    assert data == pre + wav(f, c, r, k, audio), (f, c, r, k, n0, blocks)
    n = len(audio) // (c * k)
    src = io.BytesIO(data[len(pre):]) if rng.random() < .5 else NoSeek(data[len(pre):])
    with wave.open(src, "rb") as w:
        assert w.getparams() == (c, k, r, n, "NONE", "not compressed") and w.getformat() == f
        got = w.readframes(n)
    want = audio[:n * c * k]
    assert got == want


# --- Lc.UndoLaw

def law_locale(rng):
    ts, dd = rng.sample(", '_x\xa0;.", 2)
    if dd == " ":
        ts, dd = dd, ts
    pool = [x for x in "0123456789" * 3 + "+-e ()E%" if x not in (".", ts, dd)]
    digits = lambda n: "".join(rng.choice("0123456789") for _ in range(n))
    if rng.random() < .8:
        a = rng.choice(["", "", "-", "+"]) + digits(rng.randrange(1, 15))
    else:
        a = "".join(rng.choice(pool) for _ in range(rng.randrange(8))).lstrip(" ") + digits(1)
    b = rng.choice([None, "", digits(rng.randrange(1, 9)), digits(2) + "e+10"])
    if any(c in (ts, dd) for c in a + (b or "")):
        return
    g = [rng.choice([1, 2, 3, 4, 127])] + [rng.choice([0, 1, 2, 3, 127]) for _ in range(rng.randrange(3))] if rng.random() < .9 else []
    x = a if b is None else a + "." + b
    locale._override_localeconv.clear()
    locale._override_localeconv.update(thousands_sep=ts, decimal_point=dd, grouping=g)
    try:
        y = locale.localize(x, grouping=True)
        head, tail = (y, None) if b is None else y.rsplit(dd, 1)
        assert head.replace(ts, "") == a and tail == b, (x, y)
        assert "" not in head.split(ts), (x, y)
        assert locale.delocalize(y) == x, (x, y)
    finally:
        locale._override_localeconv.clear()


# --- Cm.WidthLaw, and that each item is there

class Lines:
    def __init__(self):
        self.l = []

    def write(self, t):
        assert t.endswith("\n")
        self.l.append(t[:-1])


def law_columnize(rng):
    l = [text(rng, rng.choice([1, 4, 12, 30])) for _ in range(rng.randrange(2, 25))]
    width = rng.choice([-5, 0, 1, 2, 10, 20, 40, 80, 200])
    out = Lines()
    Cmd(stdout=out).columnize(l, width)
    assert all(len(x) <= max(0, width) or x in l for x in out.l), (l, width, out.l)
    rows = len(out.l)
    if out.l != l:
        assert rows < len(l)
        cols = [l[i:i + rows] for i in range(0, len(l), rows)]
        ws = [max(map(len, c)) for c in cols]
        assert sum(ws) + 2 * len(ws) - 2 <= width
        for i, line in enumerate(out.l):
            row = [c[i] for c in cols if i < len(c)]
            while row and not row[-1]:
                row.pop()
            assert line == "  ".join(x.ljust(w) for x, w in zip(row, ws))


# --- Za.FirstLine

def law_shebang(rng):
    pool = "ab/ \t\r\x0b\x1c#!"
    i = "".join(rng.choice(pool) for _ in range(rng.randrange(1, 12)))
    s = rng.choice([b"", b"#", b"#!", b"#!x\n", b"#!\n", b"PK", b"#!no end", b"#!a\r\n#!b\n", b"\n#!x\n"]) + rng.randbytes(rng.choice([0, 1, 40]))
    rest = s if s[:2] != b"#!" else s.partition(b"\n")[2]
    out, bare = io.BytesIO(), io.BytesIO()
    zipapp._copy_archive(io.BytesIO(s), out, i)
    zipapp._copy_archive(io.BytesIO(s), bare)
    assert out.getvalue() == b"#!" + i.encode() + b"\n" + rest and bare.getvalue() == rest
    assert zipapp.get_interpreter(io.BytesIO(out.getvalue())) == i.encode().strip().decode()
    if rest[:2] != b"#!":
        assert zipapp.get_interpreter(io.BytesIO(rest)) is None


# --- Tb.LimitLaw, Tb.RepeatLaw, Tb.WidthLaw and Tb.ZipLaw

NAMES = [compile("def %s(): yield" % n, "<laws>", "exec").co_consts[0] for n in "fgh"]


def frames(rng):
    l = []
    while len(l) < 12 and rng.random() < .9:
        l += [(rng.choice(NAMES), rng.randrange(1, 4))] * rng.choice([1, 1, 2, 3, 4, 5, 9])
    return l


class Frame:
    def __init__(self, code):
        self.f_code, self.f_globals, self.f_locals = code, {}, {}


def extract(l, limit):
    return [(f.name, f.lineno) for f in traceback.StackSummary.extract(((Frame(c), n) for c, n in l), limit=limit)]


def law_limit(rng):
    l = frames(rng)
    names = [(c.co_name, n) for c, n in l]
    n = rng.choice([0, 1, 2, 5, len(l), len(l) + 1, 10**6])
    t = rng.choice([None, 0, 1, 3, -1, -5, 1000])
    try:
        if t is not None:
            sys.tracebacklimit = t
        assert extract(l, n) == names[:n]
        if n:
            assert extract(l, -n) == names[-n:]
        assert extract(l, None) == (names if t is None else names[:max(t, 0)])
    finally:
        if t is not None:
            del sys.tracebacklimit


def law_repeat(rng):
    s = traceback.StackSummary.from_list([traceback.FrameSummary("<laws>", n, c.co_name, lookup_line=False, line="") for c, n in frames(rng)])
    want, i = [], 0
    while i < len(s):
        k = i
        while k < len(s) and (s[k].name, s[k].lineno) == (s[i].name, s[i].lineno):
            k += 1
        want += [s.format_frame_summary(f) for f in s[i:min(k, i + 3)]]
        n = k - i - 3
        if n > 0:
            want.append(f"  [Previous line repeated {n} more time{'' if n == 1 else 's'}]\n")
        i = k
    assert s.format() == want


ESC = re.compile("\x1b\\[[ -@]*[A-~]")


def columns(c):
    """Tb.columns, by unicodedata"""
    if c == "\x1a":
        return 2
    if ord(c) < 128:
        return 1
    if unicodedata.combining(c) or unicodedata.category(c) == "Cf" and c != "\u00ad":
        return 0
    return 1 if unicodedata.east_asian_width(c) in ("N", "Na", "H", "A") else 2


def law_carets(rng):
    pool = rng.choice(["ab =+()", "ab日本", "e\u0301a\u200dé\u00ad", "👩\u200d👧🇩🇪x", "a\x1ab", "ａｶ\uff9e x"])
    line = "".join(rng.choice(pool) for _ in range(rng.randrange(12)))
    if rng.random() < .1:
        line += "\x1b[31m" + rng.choice(pool)
    carets = [rng.choice("^~ ") for _ in range(rng.choice([0, len(line), 2 * len(line) + 3]))]
    w = traceback._display_width
    bare = ESC.sub("", line)
    assert w(line) == sum(map(columns, bare)), line
    i = rng.randrange(len(line) + 1)
    assert w(line, i) == sum(map(columns, ESC.sub("", line[:i])))
    z = list(traceback._zip_display_width(line, carets))
    assert "".join(c for c, _ in z) == line
    if line.isascii() and "\x1a" not in line:
        assert z == [(c, carets[i] if i < len(carets) else "") for i, c in enumerate(line)]
    else:
        k = 0
        assert [c for c, _ in z] == list(map(str, unicodedata.iter_graphemes(line)))
        for g, c in z:
            assert c == "".join(carets[k:k + w(g)])
            k += w(g)


# --- Fc.Phase1Law; cmp of files that do not change

def law_common(rng):
    names = ["".join(rng.choice("aAbB") for _ in range(rng.randrange(1, 4))) for _ in range(12)]
    norm = rng.choice([lambda x: x, str.lower])
    pick = lambda: list({norm(x): x for x in rng.sample(names, rng.randrange(10))}.values())
    d = filecmp.dircmp("l", "r")
    d.left_list, d.right_list = l, r = pick(), pick()
    old, filecmp.os.path.normcase = os.path.normcase, norm
    try:
        got = d.common, d.left_only, d.right_only
    finally:
        os.path.normcase = old
    kl, kr = set(map(norm, l)), set(map(norm, r))
    assert got == ([x for x in l if norm(x) in kr], [x for x in l if norm(x) not in kr], [x for x in r if norm(x) not in kl])


def law_cmp(rng):
    with tempfile.TemporaryDirectory() as d:
        a = rng.randbytes(rng.choice([0, 1, 100, 8192, 8193, 20000]))
        b = rng.choice([a, a[:-1], a[:-1] + b"x", a + b"y"])
        p, q = os.path.join(d, "p"), os.path.join(d, "q")
        for n, x in (p, a), (q, b):
            with open(n, "wb") as f:
                f.write(x)
        filecmp.clear_cache()
        assert filecmp.cmp(p, q, shallow=False) == (a == b) == filecmp.cmp(p, q, shallow=False)
        assert filecmp.cmpfiles(d, d, ["p", "q", "none"], shallow=False) == (["p", "q"], [], ["none"])


# --- Ws.Alive: neither iteration nor pop gives a dead item; and a WeakSet has the live items that a set would have. Not in the law, and false: that len counts only live items after &= (gh-162618).

class Thing:
    pass


def law_weakset(rng):
    things = [Thing() for _ in range(6)]
    ws, model = [weakref.WeakSet(), weakref.WeakSet()], [set(), set()]
    for _ in range(rng.randrange(40)):
        i = rng.randrange(2)
        s, m, o, om = ws[i], model[i], ws[1 - i], model[1 - i]
        op = rng.choice([0, 0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12])
        k = rng.randrange(6)
        t = things[k]
        if op < 3:
            s.add(t), m.add(id(t))
        elif op == 3:
            s.discard(t), m.discard(id(t))
        elif op == 4:
            m.discard(id(t)), om.discard(id(t))
            del t
            things[k] = Thing()
        elif op == 5:
            if m:
                x = s.pop()
                assert x is not None
                m.remove(id(x))
                del x
            else:
                try:
                    s.pop()
                    assert False
                except KeyError as e:
                    assert e.args == ("pop from empty WeakSet",)
        elif op == 6:
            s |= o
            m |= om
        elif op == 7:
            s &= o
            m &= om
        elif op == 8:
            s -= o
            m -= om
        elif op == 9:
            s ^= o
            m ^= om
        elif op == 10:
            if rng.random() < .5:
                s ^= s
            else:
                s -= s
            m.clear()
        elif op == 11:
            both = s.intersection(o)
            assert {id(x) for x in both} == m & om and s.isdisjoint(o) == m.isdisjoint(om) and {id(x) for x in s | o} == m | om
            if len(s) == len(m) and len(o) == len(om):
                assert (s <= o, s < o, s == o, s > o, s >= o) == (m <= om, m < om, m == om, m > om, m >= om)
            del both
        else:
            try:
                s.remove(t)
                assert id(t) in m
                m.remove(id(t))
            except KeyError:
                assert id(t) not in m
        t = None
        ids = [id(x) for x in s]
        assert None not in list(s) and len(ids) == len(set(ids)) and set(ids) == m and len(s) >= len(m), (op, ids, m)
        assert all((x in s) == (id(x) in m) for x in things) and 5 not in s


# --- Tf.LawRollover: contents and position are the same before and after, in binary and in text mode; and Tf.CheckIs: a write rolls over if the position is more than max_size

def law_rollover(rng):
    kind = rng.choice(["w+b", "w+"])
    limit = rng.choice([0, 1, 5, 8, 20])
    nl = rng.choice([None, "", "\n", "\r\n"]) if kind == "w+" else None
    wide = rng.random() < .5  # then no text is written over another, which could cut a character
    piece = lambda: bytes(rng.choices(b"ab\n\0", k=rng.randrange(9))) if kind == "w+b" else "".join(rng.choices("ab\n\u00e9\u65e5" if wide else "ab\n", k=rng.randrange(9)))
    with tempfile.TemporaryDirectory() as d, tempfile.SpooledTemporaryFile(limit, kind, dir=d, newline=nl, encoding=None if kind == "w+b" else "utf-8") as f, \
            (io.BytesIO() if kind == "w+b" else io.TextIOWrapper(io.BytesIO(), encoding="utf-8", newline=nl)) as m:
        rolled = False
        for _ in range(rng.randrange(5)):
            x = piece()
            assert f.write(x) == m.write(x)
            rolled = rolled or bool(limit) and m.tell() > limit
            assert f._rolled == rolled, (limit, kind)
            if not wide and rng.random() < .3:
                m.seek(0), f.seek(0)
        if kind == "w+b" and rng.random() < .5:
            p = rng.randrange(30)
            assert f.seek(p) == m.seek(p)
        pos = f.tell()
        assert pos == m.tell()
        old = f._file
        f.rollover()
        assert f._rolled and (f._file is old) == rolled and f.tell() == pos and not os.listdir(d)
        f.seek(0), m.seek(0)
        assert f.read() == m.read()


# --- Tf.LawTries: at most TMP_MAX files are tried

def law_tries(rng):
    count, n, stop = 0, rng.randrange(1, 9), rng.randrange(12)
    error = rng.choice([FileExistsError, FileExistsError, PermissionError])

    def opener(*args):
        nonlocal count
        count += 1
        if count <= stop:
            raise error
        return 7
    old, tempfile.TMP_MAX = tempfile.TMP_MAX, n
    real, tempfile._os.open = os.open, opener
    try:
        got = tempfile._mkstemp_inner("/none", "a", "b", 0, str)[0]
    except OSError as e:
        got = type(e)
    finally:
        tempfile.TMP_MAX, tempfile._os.open = old, real
    if error is PermissionError and stop:
        assert (got, count) == (PermissionError, 1)
    else:
        assert (got, count) == ((7, stop + 1) if stop < n else (FileExistsError, n))


# --- Sh.LawCopy, Sh.LawTree, Sh.LawRemove and Sh.LawMove: the laws of shutil on real files, in a new directory

def sh_tree(rng, top, depth=3):
    """A directory with files, links of all kinds and directories"""
    os.mkdir(top)
    for name in rng.sample(["a", "b", "f", "\u00e9 x", ".h", "l"], rng.randrange(5)):
        p = os.path.join(top, name)
        kind = rng.random()
        if kind < .4 and depth:
            sh_tree(rng, p, depth - 1)
        elif kind < .7:
            with open(p, "wb") as f:
                f.write(rng.randbytes(rng.choice([0, 1, 9, 5000])))
        else:
            os.symlink(rng.choice(["a", "b", "nowhere", ".", "..", "../a", "l", os.path.dirname(top), "a/b"]), p)


def sh_view(top):
    """What is at each path under `top`"""
    r = {}
    for d, dirs, files in os.walk(top):
        for n in dirs + files:
            p = os.path.join(d, n)
            q = os.path.relpath(p, top)
            if os.path.islink(p):
                r[q] = ("link", os.readlink(p))
            elif os.path.isdir(p):
                r[q] = ("dir",)
            else:
                with open(p, "rb") as f:
                    r[q] = ("file", f.read())
    return r


def sh_fds():
    return sorted((n, os.readlink("/proc/self/fd/" + n)) for n in os.listdir("/proc/self/fd") if os.path.exists("/proc/self/fd/" + n))


def sh_under(v, p):
    """The part of the view at and under `p`, by the path from there"""
    return {os.path.relpath(q, p): x for q, x in v.items() if q == p or q.startswith(p + "/")}


def sh_rest(v, *ps):
    return {q: x for q, x in v.items() if not any(q == p or q.startswith(p + "/") for p in ps)}


def sh_world(rng, d):
    """`src`, `other` and `box`, and `to-box`, a link to it"""
    for n in ["src", "other", "box"]:
        sh_tree(rng, os.path.join(d, n))
    os.symlink("box", os.path.join(d, "to-box"))


def sh_text(rng, d, q):
    """A text that leads to `q` in `d`"""
    head, tail = os.path.split(q)
    return rng.choice([q, d + "/" + q, "other/../" + q, "./" + q, "to-box/../" + q, os.path.join(d, "box", "..", head, tail), "to-" + q if q.startswith("box/") else q])


def law_sh_copy(rng):
    with tempfile.TemporaryDirectory() as d:
        a, b = rng.randbytes(rng.choice([0, 1, 7, 300, 70000])), rng.randbytes(rng.choice([0, 3, 400]))
        x, y = os.path.join(d, "x"), os.path.join(d, "y")
        for p, data in [(x, a), (y, b)]:
            with open(p, "wb") as f:
                f.write(data)
        p1, p2 = rng.randrange(len(a) + 3), rng.randrange(len(b) + 5)
        with open(x, "rb", buffering=0) as f, open(y, "r+b", buffering=0) as g:
            f.seek(p1), g.seek(p2)
            send = rng.random() < .5
            if send:
                shutil._fastcopy_sendfile(f, g)
                part = a
            else:
                shutil.copyfileobj(f, g, *rng.choice([[], [0], [-1], [-7], [1 if len(a) < 400 else 999], [5000], [2 ** 40 if rng.random() < .01 else 64]]))
                part = a[p1:]
            assert f.tell() == (p1 if send else p1 + len(part)) and g.tell() == p2 + len(part)
        with open(y, "rb") as g, open(x, "rb") as f:
            assert f.read() == a
            assert g.read() == (b[:p2] + bytes(max(0, p2 - len(b))) + part + b[p2 + len(part):] if part else b)


def in_dir(f):
    """In a new directory that is the working directory"""
    def g(rng):
        old = os.getcwd()
        with tempfile.TemporaryDirectory() as d:
            d = os.path.realpath(d)
            os.chdir(d)
            try:
                sh_world(rng, d)
                f(rng, d)
            finally:
                os.chdir(old)
    return g


@in_dir
def law_sh_tree(rng, d):
    v = sh_view(".")
    dirs = [q for q, x in v.items() if x == ("dir",)]
    a = rng.choice(["src"] * 3 + dirs)
    if rng.random() < .25:  # something is there
        b = rng.choice(list(v))
        try:
            shutil.copytree(sh_text(rng, d, a), sh_text(rng, d, b), symlinks=True)
            assert False
        except FileExistsError:
            assert sh_view(".") == v
        return
    b = os.path.join(rng.choice(["", "box", rng.choice(dirs)]), "new")
    if (b + "/").startswith(a + "/"):
        return
    fds, t = sh_fds(), sh_text(rng, d, b) + rng.choice(["", "/"])
    assert shutil.copytree(sh_text(rng, d, a) + rng.choice(["", "/"]), t, symlinks=True) == t
    w = sh_view(".")
    assert sh_under(w, b) == sh_under(v, a) and sh_rest(w, b) == v and sh_fds() == fds


@in_dir
def law_sh_rmtree(rng, d):
    v = sh_view(".")
    q = rng.choice(["src"] * len(v) + list(v) + ["nothing", "src/nothing"])
    fd, t = None, sh_text(rng, d, q)
    if q in ("other", "box") and "/../" in t:  # the path leads through the tree
        return
    if rng.random() < .4 and not t.startswith("/"):
        fd = os.open(".", os.O_RDONLY)
        os.chdir("other")
    calls = []

    def onexc(func, path, err, **kw):
        calls.append(func)
        raise err
    fds = sh_fds()
    try:
        got = shutil._rmtree_safe_fd(t, fd, onexc)
    except OSError as e:
        got = e
    assert sh_fds() == fds
    os.chdir(d)
    if fd is not None:
        os.close(fd)
    w = sh_view(".")
    if v.get(q) == ("dir",):
        assert got is None and not calls and w == sh_rest(v, q), (got, calls)
    else:
        assert isinstance(got, OSError) and calls and w == v, (got, calls)


@in_dir
def law_sh_move(rng, d):
    v = sh_view(".")
    a = rng.choice(["src"] * 2 + list(v))
    dirs = [q for q, x in v.items() if x == ("dir",)]
    into = rng.random() < .6
    if into:
        b = rng.choice(["box", ".", rng.choice(dirs)])
        real = os.path.normpath(os.path.join(b, os.path.basename(a)))
    else:
        b = real = os.path.normpath(os.path.join(rng.choice(["", "box", rng.choice(dirs)]), "new"))
    s, t = sh_text(rng, d, a), sh_text(rng, d, b)
    if a in ("other", "box") and "/../" in s or a == b:
        return
    if into and rng.random() < .3:
        t += "/"
    rename, other = os.rename, rng.random() < .5
    if other:  # another file system
        def fails(x, y):
            os.lstat(x)
            raise OSError(errno.EXDEV, "simulated", x)
        os.rename = fails
    try:
        got = shutil.move(s, t)
    except shutil.Error as e:
        got = e
    except OSError:
        if v.get(real, ("",))[0] != "link":  # outside of the law
            raise
        return
    finally:
        os.rename = rename
    w = sh_view(".")
    if real in v:
        if v[real][0] != "link":
            assert type(got) is shutil.Error and w == v
    elif (real + "/").startswith(a + "/"):
        if v[a] == ("dir",):
            assert type(got) is shutil.Error and w == v
    else:
        assert got == (os.path.join(t, os.path.basename(a)) if into else t), (got, t)
        assert sh_under(w, real) == sh_under(v, a) and w == {**sh_rest(v, a), **{os.path.normpath(os.path.join(real, q)): x for q, x in sh_under(v, a).items()}}


def mk_text(rng, d, q):
    p = sh_text(rng, d, q)
    return pathlib.Path(p)


@in_dir
def law_mkdir(rng, d):
    """Path.mkdir: exactly the missing directories with `parents`, and nothing on a failure"""
    v = sh_view(".")
    dirs = [q for q, x in v.items() if x == ("dir",)]
    ok, modes = rng.random() < .5, rng.choice([{}, {}, {"mode": 0o700}, {"parent_mode": 0o750}, {"mode": 0o711, "parent_mode": 0o700}])
    if rng.random() < .4:  # something is there, or a file is in the way
        q = rng.choice(list(v))
        p = mk_text(rng, d, q + "/x" if v[q][0] == "file" and rng.random() < .4 else q)
        isdir = p.is_dir()
        try:
            p.mkdir(parents=rng.random() < .5, exist_ok=ok, **modes)
            assert ok and isdir
        except (FileExistsError, NotADirectoryError):
            assert not (ok and isdir)
        assert sh_view(".") == v
        return
    at, names = rng.choice(["."] + dirs), ["new", *rng.choices(["a", "b c", "é", "...", "x.y"], k=rng.randrange(5))]
    p = mk_text(rng, d, os.path.normpath(os.path.join(at, *names)))
    if len(names) > 1:
        try:
            p.mkdir(exist_ok=ok, **modes)
            assert False
        except FileNotFoundError:
            assert sh_view(".") == v
    assert p.mkdir(parents=True, exist_ok=ok, **modes) is None
    assert sh_view(".") == {**v, **{os.path.normpath(os.path.join(at, *names[:i + 1])): ("dir",) for i in range(len(names))}}


PURE = {False: pathlib.PurePosixPath, True: pathlib.PureWindowsPath}


def pl_path(rng, w):
    p = PURE[w](textlibs_pathlib.text(rng, w))
    return p if rng.random() < .6 else rng.choice([p, *p.parents])


def pl_same(p, q):
    """The same drive, root and names, and all that is computed from them"""
    f = lambda p: (p.drive, p.root, p._tail, str(p), p.parts, p.name, hash(p))
    return p == q and f(p) == f(q)


def law_pl_text(rng):
    w = rng.random() < .5
    p = pl_path(rng, w)
    q = PURE[w](str(p))
    assert pl_same(p, q) and str(q) == str(p) and pl_same(pickle.loads(pickle.dumps(p)), p)
    n = rng.choice([textlibs_pathlib.text(rng, w), *textlibs_pathlib.PIECES])
    bad = n in ("", ".") or "/" in n or w and "\\" in n
    try:
        q = p.with_name(n)
        assert not bad and p.name
        assert q.name == n and pl_same(q.parent, p.parent) and pl_same(q, PURE[w](str(q)))
    except ValueError:
        assert bad or not p.name
    assert pl_same(p.parent, PURE[w](str(p.parent)))
    assert p.stem + p.suffix == p.name


def law_pl_posix(rng):
    p, q = pl_path(rng, False), pl_path(rng, False)
    if rng.random() < .5:
        p = q.joinpath(*[rng.choice(["a", "b/c", "..", "x.y"]) for _ in range(rng.randrange(3))])
    P = PURE[False]
    if p.name:
        assert pl_same(p.parent / p.name, p)
    assert pl_same(P(*p.parts), p) and (p.parts == q.parts) == (p == q)
    assert (p == q) == (str(p) == str(q)) and (p != q or hash(p) == hash(q))
    assert [p < q, p == q, q < p].count(True) == 1 and (p <= q) == (p < q or p == q) and (p > q) == (q < p) and (p >= q) == (q <= p)
    try:
        r = p.relative_to(q)
        assert p.root == q.root and p._tail[:len(q._tail)] == q._tail and p.is_relative_to(q)
        assert not r.root and r._tail == p._tail[len(q._tail):] and pl_same(q.joinpath(r), p)
    except ValueError:
        assert p.root != q.root or p._tail[:len(q._tail)] != q._tail
        assert not p.is_relative_to(q)
    if p.stem.strip("."):
        b = "." + rng.choice(["x", "", "é", "a b", "\\"])
        r = p.with_suffix(b)
        assert r.stem == p.stem and r.suffix == b and pl_same(r.parent, p.parent)
        if p.suffix:
            assert pl_same(p.with_suffix(p.suffix), p)


def pl_low(w, t):
    return t.lower() if w else t


def law_pl_order(rng):
    """Both flavours: a total order that agrees with == and the hash"""
    w = rng.random() < .7
    a = textlibs_pathlib.text(rng, w)
    p, q, r = [PURE[w](x) for x in (a, rng.choice([a.swapcase(), a.upper(), a + "/.", textlibs_pathlib.text(rng, w)]), textlibs_pathlib.text(rng, w))]
    assert [p < q, p == q, q < p].count(True) == 1 and (p <= q) == (p < q or p == q) and (p > q) == (q < p) and (p >= q) == (q < p or p == q)
    assert (p == q) == (pl_low(w, str(p)) == pl_low(w, str(q))) and (p != q or hash(p) == hash(q))
    assert not (p < q and q < r) or p < r
    o = PURE[not w](a)
    assert p != o and p.__lt__(o) is NotImplemented


def law_pl_relative(rng):
    """Both flavours: relative_to works just if is_relative_to; the texts of ValueError"""
    w = rng.random() < .6
    p = pl_path(rng, w)
    q = rng.choice([pl_path(rng, w), *p.parents, PURE[w](str(p).swapcase())])
    o = rng.choice([q, str(q)])
    try:
        r = p.relative_to(o)
        assert p.is_relative_to(o) and r._tail == p._tail[len(q._tail):] and not r.drive and not r.root and pl_same(r, PURE[w](str(r)))
    except ValueError as e:
        assert not p.is_relative_to(o) and str(e) == f"{str(p)!r} is not in the subpath of {str(q)!r}"
    try:
        r = p.relative_to(o, walk_up=True)
        assert pl_same(r, PURE[w](str(r)))
    except ValueError as e:
        for x in [q, *q.parents]:
            assert not p.is_relative_to(x)
            if x.name == "..":
                assert str(e) == f"'..' segment in {str(q)!r} cannot be walked"
                break
        else:
            assert str(e) == f"{str(p)!r} and {str(q)!r} have different anchors"


def tidy(l):
    r = []
    for x in l:
        if x == ".." and r and r[-1] != "..":
            r.pop()
        else:
            r.append(x)
    return r


def law_pl_walk(rng):
    """POSIX: q / p.relative_to(q, walk_up=True) is p up to '..'"""
    P = PURE[False]
    f = lambda: "/".join(rng.choice(["a", "b", "c d", "..", "x"]) for _ in range(rng.randrange(5)))
    pre = rng.choice(["", "/", "//"]) + f()
    p, q = [P(pre if rng.random() < .8 else rng.choice(["", "/", "//"]), f()) for _ in range(2)] if rng.random() < .8 else [pl_path(rng, False) for _ in range(2)]
    n = 0
    while n < min(len(p._tail), len(q._tail)) and p._tail[n] == q._tail[n]:
        n += 1
    try:
        r = p.relative_to(q, walk_up=True)
        assert p.root == q.root and ".." not in q._tail[n:]
        assert r._tail == [".."] * (len(q._tail) - n) + p._tail[n:] and not r.root
        z = q / r
        assert z.root == p.root and tidy(z._tail) == tidy(p._tail) and os.path.normpath(z) == os.path.normpath(p)
    except ValueError:
        assert p.root != q.root or ".." in q._tail[n:]


def law_pl_join(rng):
    p, q = pl_path(rng, False), pl_path(rng, False)
    want = (q.root, q._tail) if q.root else (p.root, p._tail + q._tail)
    for m in (p / q, p.joinpath(q), q.__rtruediv__(p), str(p) / q, p / str(q)):
        assert (m.root, m._tail) == want


def law_pl_run(rng):
    """The values that Pl/Text.lean has no case for in textlibs_pathlib.py, in a random order of the calls, so that slots are set or not"""
    w = rng.random() < .5
    a, b = textlibs_pathlib.text(rng, w), textlibs_pathlib.text(rng, w)
    p, x = PURE[w](a), PURE[w](a, b)
    j = (ntpath if w else posixpath).join(a, b)
    s = str(PURE[w](a))
    n, t = PURE[w](a).name, rng.choice(["", "x", ".x", ".", "a/b", "..", "x.y"])
    base = f"{type(p).__name__}({s.replace(chr(92), '/') if w else s!r})"
    bad = lambda n: n in ("", ".") or "/" in n or w and "\\" in n
    name = lambda v: f"Invalid name {v!r}" if bad(v) else f"{base} has an empty name" if not n else None

    def err(f, *v):
        try:
            f(*v)
        except ValueError as e:
            return str(e)

    stem, suffix = PURE[w](a).stem, PURE[w](a).suffix
    checks = [
        lambda: repr(p) == f"{type(p).__name__}({p.as_posix()!r})" == base, lambda: p.as_posix() == (s.replace("\\", "/") if w else s),
        lambda: p._str_normcase == pl_low(w, s), lambda: hash(p) == hash(pl_low(w, s)), lambda: p._parts_normcase == pl_low(w, s).split("\\" if w else "/"),
        lambda: pl_same(p / b, x) and pl_same(p.joinpath(b), x) and pl_same(b / p, PURE[w](b, a)) and pl_same(p.with_segments(a, b), x) and pl_same(p.joinpath(b, a), PURE[w](a, b, a)),
        lambda: x._raw_path == j and PURE[w]()._raw_path == "", lambda: p.anchor == p.drive + p.root, lambda: w or p.is_absolute() == bool(p.root),
        lambda: err(p.with_name, t) == name(t),
        lambda: err(p.with_stem, t) == (name(t) if not suffix else f"{base} has a non-empty suffix" if not t else name(t + suffix)),
        lambda: err(p.with_suffix, t) == (f"{base} has an empty name" if not stem else f"Invalid suffix {t!r}" if t and t[0] != "." else name(stem + t))]
    for c in rng.sample(checks, len(checks)):
        assert c()


def law_pl_uri(rng):
    rel = pathlib.Path(rng.choice(["", "a", "a/b", "."]))
    try:
        rel.as_uri()
        assert False
    except ValueError as e:
        assert str(e) == "relative paths can't be expressed as file URIs"
    p = pathlib.Path("/" + textlibs_pathlib.text(rng, False).lstrip("/"), rng.choice(["", "a%20b", "é?#", "\udc80", "//x"]).lstrip("/"))
    assert pl_same(pathlib.Path.from_uri(p.as_uri()), p)


# --- Lib/optparse.py: the grammar of command lines

class OpWorld:
    """A parser with random options, each of which adds (its number, its string, its value) to a list."""

    def __init__(self, rng):
        letters = "ab-=" if rng.random() < .1 else "abc"
        names = {"--" + rng.choice("abx") + "".join(rng.choice(letters) for _ in range(rng.randrange(5))) for _ in range(rng.randrange(6))}
        shorts = {"-" + c for c in rng.sample("abcxé=1", rng.randrange(5))}
        self.seen, self.opts, self.inter = [], {}, rng.random() < .6
        self.fail = rng.random() < .1
        self.parser = p = optparse.OptionParser(prog="p", usage="u", add_help_option=False)
        if not self.inter:
            p.disable_interspersed_args()
        everything = sorted(names) + sorted(shorts)
        rng.shuffle(everything)
        self.nargs = []
        while everything:
            mine, everything = everything[:(k := rng.randrange(1, 3))], everything[k:]
            i, n = len(self.nargs), rng.choice([None, None, 1, 1, 1, 0, 2, 3])
            self.nargs.append(n)
            kw = {} if n is None else {"type": "string", "nargs": n}
            p.add_option(*mine, action="callback", callback=self.call, callback_args=(i,), **kw)
            self.opts.update(dict.fromkeys(mine, i))

    def call(self, option, opt, value, parser, i):
        if self.fail and value == "bad":
            raise optparse.OptionValueError(f"{opt} is bad")
        self.seen.append((i, opt, value))

    def names(self, t):
        """The long strings that t stands for"""
        keys = [k for k in self.opts if k[:2] == "--"]
        return [t] if t in keys else w if len(w := [k for k in keys if k.startswith(t)]) == 1 else []

    def takes(self, n, args):
        """All ways to take n arguments"""
        if len(args) >= n:
            yield args[0] if n == 1 else tuple(args[:n]), args[n:]

    def shorts(self, y, args):
        if not y:
            yield [], args
            return
        w = "-" + y[0]
        if w not in self.opts:
            return
        i = self.opts[w]
        if self.nargs[i] is None:
            for ev, rest in self.shorts(y[1:], args):
                yield [(i, w, None)] + ev, rest
        else:
            for v, rest in self.takes(self.nargs[i], ([y[1:]] if y[1:] else []) + args):
                yield [(i, w, v)], rest

    def readings(self, args):
        """All readings (options, left-over arguments, rest) that the grammar gives for the arguments, one constructor of it after the other"""
        if not args:
            yield [], [], []
            return
        x, r = args[0], args[1:]
        if x == "--":
            yield [], [], r
        word = not x.startswith("-") or x == "-"
        if word and self.inter:
            for ev, l, rest in self.readings(r):
                yield ev, [x] + l, rest
        if word and not self.inter:
            yield [], [], args
        if x.startswith("--") and x != "--" and "=" not in x:
            for w in self.names(x):
                i = self.opts[w]
                for v, r2 in [(None, r)] if self.nargs[i] is None else self.takes(self.nargs[i], r):
                    for ev, l, rest in self.readings(r2):
                        yield [(i, w, v)] + ev, l, rest
        if x.startswith("--") and "=" in x:
            name, t = x[:x.index("=")], x[x.index("=") + 1:]
            for w in self.names(name):
                i = self.opts[w]
                if self.nargs[i] is not None:
                    for v, r2 in self.takes(self.nargs[i], [t] + r):
                        for ev, l, rest in self.readings(r2):
                            yield [(i, w, v)] + ev, l, rest
        if len(x) > 1 and x[0] == "-" and x[1] != "-":
            for ev, r2 in self.shorts(x[1:], r):
                for ev2, l, rest in self.readings(r2):
                    yield ev + ev2, l, rest

    def run(self, args):
        """What parse_args does: (options, arguments), or the text of the error"""
        self.seen, err = [], io.StringIO()
        given = list(args)
        self.parser.rargs, self.parser.largs = ["junk"], ["junk"]
        values = optparse.Values()
        try:
            with contextlib.redirect_stderr(err):
                got, rest = self.parser.parse_args(args, values)
        except SystemExit as e:
            assert e.code == 2 and err.getvalue().startswith("Usage: u\n\np: error: "), err.getvalue()
            return err.getvalue()[len("Usage: u\n\np: error: "):-1]
        assert got is values and args == given and vars(values) == {}
        return self.seen, rest

    def line(self, rng):
        full = list(self.opts) or ["-a"]

        def one():
            w = rng.choice(full)
            k = rng.random()
            if k < .3:
                return w if rng.random() < .6 else w[:rng.randrange(1, len(w) + 1)]
            if k < .5:
                return w[:rng.randrange(2, len(w) + 1)] + rng.choice(["=", "=v", "=a=b", "=--", "=bad", "v"])
            if k < .65:
                return "-" + "".join(rng.choice([o[1] for o in full if len(o) == 2] or ["a"]) for _ in range(rng.randrange(1, 4))) + rng.choice(["", "", "v", "bad"])
            return rng.choice(["", "-", "--", "a", "v", "bad", "x y", "-z", "--zz", "=", "--=", "--=v", "é"])
        return [one() for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 4, 6]))]


def op_error(w, args):
    """The text of the first error, from the left, or None. Called for lines without a reading."""
    while args:
        x, args = args[0], args[1:]
        if x == "--":
            return None
        if x[:2] == "--":
            name, eq, t = x.partition("=")
            keys = [k for k in w.opts if k[:2] == "--"]
            hits = [name] if name in keys else sorted(k for k in keys if k.startswith(name))
            if len(hits) != 1:
                return f"ambiguous option: {name} ({', '.join(hits)}?)" if hits else f"no such option: {name}"
            todo = [(hits[0], t if eq else None)]
        elif x[:1] == "-" and len(x) > 1:
            todo = [("-" + c, None) for c in x[1:]]
        elif w.inter:
            continue
        else:
            return None
        for j, (o, t) in enumerate(todo):
            if o not in w.opts:
                return f"no such option: {o}"
            n = w.nargs[w.opts[o]]
            if n is None:
                if t is not None:
                    return f"{o} option does not take a value"
                continue
            if t is not None:
                args = [t] + args
            elif o[1] != "-" and x[j + 2:]:
                args = [x[j + 2:]] + args
            if len(args) < n:
                return f"{o} option requires {n} argument" + "s" * (n != 1)
            if n == 1 and args[0] == "bad" and w.fail:
                return f"{o} is bad"
            args = args[n:]
            break
    return None


def law_op_grammar(rng):
    w = OpWorld(rng)
    args = w.line(rng)
    found = list(w.readings(args))
    assert len(found) <= 1, (args, found)
    got = w.run(args)
    if found and not (w.fail and any(v == "bad" for _, _, v in found[0][0])):
        ev, left, rest = found[0]
        assert got == (ev, left + rest), (args, got, found)
    else:
        assert isinstance(got, str) and got == op_error(w, args), (args, got, op_error(w, args))


def law_op_abbrev(rng):
    keys = ["--" + "".join(rng.choice("ab-=é") for _ in range(rng.randrange(5))) for _ in range(rng.randrange(6))]
    d = dict.fromkeys(keys)
    t = rng.choice(keys)[:rng.randrange(8)] if keys and rng.random() < .8 else "--" + rng.choice(["", "a", "ab", "zz"])
    try:
        got = optparse._match_abbrev(t, d)
    except optparse.BadOptionError as e:
        got, hits = None, sorted(k for k in d if k.startswith(t))
        assert t not in d and len(hits) != 1 and isinstance(e, optparse.AmbiguousOptionError) == (len(hits) > 1)
        assert str(e) == (f"ambiguous option: {t} ({', '.join(hits)}?)" if hits else f"no such option: {t}")
    for w in d:
        assert (got == w) == (t == w or t not in d and w.startswith(t) and all(k == w for k in d if k.startswith(t)))
    assert got is None or got in d


def law_op_write(rng):
    w = OpWorld(rng)
    w.fail = False
    val = lambda: rng.choice(["", "-", "--", "-a", "--ab", "a", "=", "a=b", "x y", "bad", "é"])

    def write(events):
        out = []
        for i, o, v in events:
            out += [o] if v is None else [o, *v] if isinstance(v, tuple) else [f"{o}={v}"] if o[:2] == "--" else [o, v]
        return out
    usable = [o for o in w.opts if o[:2] != "--" or "=" not in o and o != "--"]
    events = []
    for o in rng.choices(usable, k=rng.randrange(5)) if usable else []:
        n = w.nargs[w.opts[o]]
        events.append((w.opts[o], o, None if n is None else val() if n == 1 else tuple(val() for _ in range(n))))
    pos = [val() for _ in range(rng.randrange(4))]
    assert w.run(write(events) + ["--"] + pos) == (events, pos)
    if len(usable) == len(w.opts):
        args = w.line(rng)
        got = w.run(args)
        if not isinstance(got, str):
            for b in (True, False):
                w.parser.allow_interspersed_args = b
                assert w.run(write(got[0]) + ["--"] + got[1]) == got


# --- Lg: loggers, their tree, the cache of isEnabledFor, handlers, locks, filters, names of levels and formats

class LgWorld:
    """A manager of its own, which is that of the module for a while"""

    def __init__(self, rng, good=True):
        self.rng = rng
        self.root = logging.RootLogger(rng.choice([0, 10, 30]))
        self.manager = self.root.manager = logging.Manager(self.root)
        parts = rng.choice([["a", "b"], ["a", "ab", "b", "é"], ["r", "x", "root", "ro"], ["", "a", "p"]])
        self.pool = {".".join(rng.choice(parts) for _ in range(rng.randrange(1, 5))) for _ in range(rng.randrange(1, 9))}
        self.pool |= {n.rpartition(".")[0] for n in self.pool} | {n + "." for n in self.pool if rng.random() < .1} | {"." + n for n in self.pool if rng.random() < .1}
        self.pool = sorted(n for n in self.pool if not good or ".." not in n and not "root".startswith(n))
        self.made = {}

    def __enter__(self):
        self.old, logging.root = logging.root, self.root
        return self

    def __exit__(self, *e):
        logging.root = self.old

    def above(self, name):
        """The loggers above, the nearest first, by the names alone"""
        return [self.made[u] for u in sorted((u for u in self.made if u and name.startswith(u + ".")), key=len, reverse=True)] + [self.root]

    def way(self, l):
        return [l] if l is self.root else [l] + self.above(l.name)

    def loggers(self):
        return [self.root, *self.made.values()]

    def answer(self, l, n):
        level = next((x.level for x in self.way(l) if x.level), 0)
        return not l.disabled and self.manager.disable < n and n >= level

    def acts(self, count):
        rng = self.rng
        level = lambda: rng.choice([0, 10, 20, 25, 30, 50, -5, 10**20])
        for _ in range(count):
            k = rng.random()
            l = rng.choice(self.loggers())
            if k < .4 and self.pool:
                n = rng.choice(self.pool)
                got = self.manager.getLogger(n)
                assert self.made.setdefault(n, got) is got and got.name == n
            elif k < .6:
                l.setLevel(level())
            elif k < .67:
                logging.disable(level())
            elif k < .72:
                l.disabled = rng.random() < .5
            else:
                n = level()
                assert l.isEnabledFor(n) is self.answer(l, n)


def law_lg_tree(rng):
    with LgWorld(rng) as w:
        w.acts(rng.randrange(25))
        assert w.root.parent is None
        for n, l in w.made.items():
            assert l.parent is w.above(n)[0]


def law_lg_cache(rng):
    with LgWorld(rng) as w:
        w.acts(rng.randrange(40))
        for l in w.loggers():
            for n in (0, 10, 25, 30, 51):
                assert l.isEnabledFor(n) is w.answer(l, n)


class LgKeep(logging.Handler):
    def __init__(self, level, got):
        super().__init__(level)
        self.got = got

    def emit(self, record):
        self.got.append(self)


def law_lg_reach(rng):
    old = logging.lastResort, logging.raiseExceptions
    with LgWorld(rng) as w:
        try:
            w.acts(rng.randrange(20))
            got = []
            hs = [LgKeep(rng.choice([0, 10, 20, 30]), got) for _ in range(rng.randrange(4))]
            for l in w.loggers():
                l.propagate = rng.choice([True, True, True, False, 1, 0])
                for h in hs:
                    if rng.random() < .3:
                        l.addHandler(h)
            logging.lastResort, logging.raiseExceptions = rng.choice([None, LgKeep(rng.choice([0, 20, 30]), got)]), False
            level = rng.choice([0, 10, 15, 20, 30, 40])
            l = rng.choice(w.loggers())
            want = []
            for x in w.way(l):
                want += x.handlers
                if not x.propagate:
                    break
            if not want and logging.lastResort:
                want = [logging.lastResort]
            l.callHandlers(logging.LogRecord(l.name, level, "p", 1, "m", (), None))
            assert got == [h for h in want if level >= h.level]
        finally:
            logging.lastResort, logging.raiseExceptions = old


class LgBoom(BaseException):
    pass


class LgLock:
    """The count of LockLaw: `with` counts when the lock is taken, acquire() and release() when they are called. It may fail to be taken."""

    def __init__(self, fail):
        self.held, self.fail = 0, fail

    def acquire(self):
        self.held += 1
        self.fail()

    def release(self):
        self.held -= 1

    def __enter__(self):
        self.fail()
        self.held += 1

    def __exit__(self, *e):
        self.release()


def law_lg_locks(rng):
    rate = rng.choice([0, .05, .2])

    def fail():
        if rate and rng.random() < rate:
            raise rng.choice([ValueError, OSError, KeyError, RecursionError, KeyboardInterrupt, LgBoom])

    class Stream:
        name = "s"

        def write(self, t):
            fail()

        def flush(self):
            fail()

        def close(self):
            fail()

    class Hand(logging.StreamHandler):
        def createLock(self):
            self.lock = LgLock(fail)

        def format(self, record):
            fail()
            return "x"

        def filter(self, record):
            fail()
            return super().filter(record)

        def handleError(self, record):
            fail()
    class File(logging.FileHandler):
        createLock, format, filter, handleError = Hand.createLock, Hand.format, Hand.filter, Hand.handleError

        def _open(self):
            fail()
            return Stream()

    class Text(io.StringIO):
        """What findCaller takes with `with`"""

        def __enter__(self):
            stacks.__enter__()
            return self

        def __exit__(self, *e):
            stacks.__exit__(*e)

        def write(self, t):
            fail()
            return super().write(t)
    stacks = LgLock(fail)
    names = ("_lock", "_handlers", "_handlerList", "raiseExceptions", "_levelToName", "_nameToLevel", "io")
    old = {n: getattr(logging, n) for n in names}
    hook, sys.unraisablehook = sys.unraisablehook, lambda *a: None      # the callback of a weak reference may fail too
    lock = LgLock(lambda: None)
    with LgWorld(rng) as w:
        try:
            logging._lock, logging._handlers, logging._handlerList = lock, weakref.WeakValueDictionary(), []
            logging._levelToName, logging._nameToLevel = dict(old["_levelToName"]), dict(old["_nameToLevel"])
            logging.raiseExceptions = rng.random() < .5
            logging.io = types.SimpleNamespace(StringIO=Text, text_encoding=io.text_encoding)
            hs = [Hand(Stream()) for _ in range(3)]
            files = [File("x", delay=True) for _ in range(2)]
            for x in files:
                x.stream = rng.choice([None, Stream()])
            lock.fail = fail
            for _ in range(rng.randrange(1, 25)):
                h, l = rng.choice(hs), rng.choice(w.loggers())
                rec = logging.LogRecord("n", 30, "p", 1, "m", (), None)
                f = rng.choice([
                    lambda: logging.addLevelName(rng.choice([5, []]), rng.choice(["A", []])), lambda: h.set_name(rng.choice(["a", "b", "", None, []])), lambda: h.handle(rec), h.close, h.flush,
                    rng.choice(files).close, lambda: rng.choice(files).handle(rec), lambda: l.findCaller(rng.random() < .8, rng.choice([1, 2, 50])),
                    lambda: h.setStream(Stream()), lambda: l.addHandler(h), lambda: l.removeHandler(h), lambda: l.isEnabledFor(rng.choice([10, 30, "x"])), l.getChildren, w.manager._clear_cache,
                    lambda: w.manager.getLogger(rng.choice(w.pool or ["zz"])), lambda: logging.shutdown([weakref.ref(x) for x in hs]), lambda: logging._addHandlerRef(h),
                    lambda: logging._removeHandlerRef(weakref.ref(h)), lambda: logging._register_at_fork_reinit_lock(h),
                    lambda: logging.basicConfig(**rng.choice([{}, {"force": True}, {"handlers": [h], "force": True}, {"handlers": [h], "stream": 1}, {"stream": Stream(), "style": "?"}, {"stream": Stream(), "zz": 1, "level": rng.choice(["x", 10])}]))])
                try:
                    f()
                except (Exception, KeyboardInterrupt, LgBoom):
                    pass
                assert lock.held == stacks.held == 0 and all(x.lock.held == 0 for x in hs + files)
            try:
                logging._prepareFork()
            except (Exception, KeyboardInterrupt, LgBoom):
                assert lock.held == 0
            else:
                assert lock.held == 1
                logging._afterFork()
                assert lock.held == 0
        finally:
            rate, sys.unraisablehook = 0, hook
            for n, v in old.items():
                setattr(logging, n, v)


def law_lg_subtree(rng):
    t = lambda: "".join(rng.choice("ab.é") for _ in range(rng.randrange(6)))
    f = t()
    r = rng.choice([t(), f, f + t(), f + "." + t(), f[:-1]])
    assert bool(logging.Filter(f).filter(logging.LogRecord(r, 20, "p", 1, "m", (), None))) == (f == "" or r == f or r.startswith(f + "."))


def law_lg_last_record(rng):
    recs = [logging.LogRecord(str(i), 20, "p", 1, "m", (), None) for i in range(4)]
    says = [[rng.choice(recs + [True, 1, "x"] * 2 + [False, None, 0][:rng.randrange(4)]) for _ in recs] for _ in range(rng.randrange(6))]
    asked, f = [], logging.Filterer()

    def make(k):
        def ask(record):
            asked.append(k)
            return says[k][recs.index(record)]
        if rng.random() < .5:
            return ask
        o = logging.Filter()
        o.filter = ask
        return o
    for k in range(len(says)):
        f.addFilter(make(k))
    want, n = recs[0], 0
    for k, s in enumerate(says):
        a, n = s[recs.index(want)], k + 1
        if not a:
            want = False
            break
        want = a if isinstance(a, logging.LogRecord) else want
    assert f.filter(recs[0]) is want and asked == list(range(n))


def law_lg_level_names(rng):
    old = logging._levelToName, logging._nameToLevel
    logging._levelToName, logging._nameToLevel = dict(old[0]), dict(old[1])
    try:
        levels, names = [0, 10, 15, 30, -1, 10**30], ["INFO", "DEBUG", "A", "", "10", "é"]
        for _ in range(rng.randrange(1, 8)):
            before = {x: logging.getLevelName(x) for x in levels + names}
            l, t = rng.choice(levels), rng.choice(names)
            logging.addLevelName(l, t)
            assert {x: logging.getLevelName(x) for x in levels + names} == before | {l: t, t: l}
    finally:
        logging._levelToName, logging._nameToLevel = old


def law_lg_dollar_valid(rng):
    toks = [rng.choice(["$$", "$message", "${message}", "$name", "${zz}"] + ["$ ", "${", "$-"][:rng.randrange(4)]) for _ in range(rng.randrange(5))]
    fmt = "".join(rng.choice(["", " ", "x ", "{"]) + t + rng.choice([" ", "-", "%"]) for t in toks)
    fields = [t.strip("${}") for t in toks if t[1:].strip("{")[:1].isalpha()]
    style = logging.StringTemplateStyle(fmt or " ")
    try:
        style.validate()
        ok = True
    except ValueError:
        ok = False
    assert ok == (bool(fields) and not any(t in ("$ ", "${", "$-") for t in toks))
    if ok:
        r = logging.LogRecord("n", 20, "p", 1, "m", (), None)
        r.message = "m"
        if "zz" in fields and rng.random() < .5:
            try:
                style.format(r)
                assert False
            except (KeyError, ValueError):
                pass
        r.zz = "z"
        assert isinstance(style.format(r), str)


def lg_perc_at(t):
    """percAt of SmallLaws.lean: the name, the letter and the rest of a field at the front"""
    word = string.ascii_letters + string.digits + "_"
    if t[:2] != "%(":
        return None
    r = t[2:].lstrip(word)
    name = t[2:len(t) - len(r)]
    if not name or r[:1] != ")":
        return None
    num = lambda t: t[1:] if t[:1] == "*" else t.lstrip(string.digits) if t[:1] and t[0] in string.digits else None
    r = r[1:].lstrip("#0+ -")
    r = r if num(r) is None else num(r)
    if r[:1] == "." and num(r[1:]) is not None:
        r = num(r[1:])
    return (name, r[0], r[1:]) if r[:1] and r[0] in "diouxefgcrsaDIOUXEFGCRSA%" else None


class LgSelf(dict):
    """Each name has itself as its text"""

    def __missing__(self, k):
        return k


def law_lg_percent_valid(rng):
    t = "".join(rng.choice(["%", "%%", "%(message)s", "%(n_1)", "(", ")", "s", "d", "0", "-", "+", "#", "*", ".", "12", " ", "x", "%(", "%()s", "S"]) for _ in range(rng.randrange(9)))
    style = logging.PercentStyle(t or " ")
    try:
        style.validate()
        ok = True
    except ValueError:
        ok = False
    assert ok == any(lg_perc_at(t[i:]) for i in range(len(t)))
    # percText: where it gives a text, so does the format
    out, r = "", t
    while r:
        if r[:2] == "%%":
            out, r = out + "%", r[2:]
        elif r[0] == "%":
            x = lg_perc_at(r)
            if not x or r != f"%({x[0]})s" + x[2]:
                return
            out, r = out + x[0], x[2]
        else:
            out, r = out + r[0], r[1:]
    assert t % LgSelf() == out


# --- lh: the laws of Lib/logging/handlers.py


class LhText(logging.Handler):
    """A target that keeps what it was given"""

    def __init__(self, bad=()):
        super().__init__()
        self.given, self.bad = [], bad

    def handle(self, r):
        self.given.append(r)
        if r in self.bad:
            raise ValueError


def lh_record(i, level=20):
    return logging.LogRecord("n", level, "p", 1, str(i), (), None)


def law_lh_rotation(rng):
    """RotationLaw and SizeLaw: what is in the files after any records"""
    m, c, delay = rng.choice([0, 1, 5, 12, 30, 80, rng.randrange(1, 100)]), rng.randrange(1, 4), rng.random() < .5
    texts = [f"{i}:" + "x" * rng.choice([0, 1, 3, 10, 40, rng.randrange(90)]) for i in range(rng.randrange(1, 25))]
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "log")
        h = logging.handlers.RotatingFileHandler(p, maxBytes=m, backupCount=c, delay=delay, encoding="utf-8")
        try:
            h.handleError = lambda r: (_ for _ in ()).throw(AssertionError(r))
            for t in texts:
                h.emit(logging.LogRecord("n", 20, "p", 1, t, (), None))
        finally:
            h.close()
        names = [n for n in ["log"] + [f"log.{i}" for i in range(1, c + 9)] if os.path.exists(os.path.join(d, n))]
        assert set(os.listdir(d)) == set(names) and names == (["log"] + [f"log.{i}" for i in range(1, c + 1)])[:len(names)]
        files = []
        for n in names:
            with open(os.path.join(d, n), "rb") as f:
                files.append(f.read())
        lines = b"".join(reversed(files)).decode().splitlines()
        assert lines and lines == texts[-len(lines):] and all(f.endswith(b"\n") for f in files)
        if len(files) <= c:
            assert lines == texts
        if m:
            assert all(len(f) < m or f.count(b"\n") == 1 for f in files)


LH_WEEK = 7 * 86400


def lh_timed(when, day, interval, utc, at):
    h = object.__new__(logging.handlers.TimedRotatingFileHandler)
    h.when, h.dayOfWeek, h.interval, h.utc, h.atTime = when, day, interval, utc, at
    return h


def lh_at(rng):
    return rng.choice([None, datetime.time(0, 0, 0), datetime.time(23, 59, 59), datetime.time(12), datetime.time(rng.randrange(24), rng.randrange(60), rng.randrange(60), rng.randrange(10**6))])


def lh_end(t, at):
    return (t.tm_hour, t.tm_min, t.tm_sec) == ((at.hour, at.minute, at.second) if at else (0, 0, 0))


def law_lh_rollover_utc(rng):
    """IntervalLaw, MidnightLaw and WeekLaw, by a search through the days"""
    at, k = lh_at(rng), rng.randrange(1, 5)
    now = rng.choice([rng.randrange(2**31), rng.randrange(20000) * 86400 + rng.choice([-1, 0, 1]), rng.randrange(-10**9, 10**9), rng.randrange(20000) * 86400 + (at.hour * 3600 + at.minute * 60 + at.second if at else 0) + rng.choice([-1, 0, 1])])
    if rng.random() < .1:
        n = rng.randrange(1, 10**7)
        assert lh_timed(rng.choice("SMHD"), None, n, rng.random() < .5, at).computeRollover(now) == now + n
        return
    secs = at.hour * 3600 + at.minute * 60 + at.second if at else 0
    days = [now // 86400 * 86400 + i * 86400 + secs for i in range(-1, 10)]
    if rng.random() < .4:
        first = next(t for t in days if t > now)
        assert lh_timed("MIDNIGHT", 0, k * 86400, True, at).computeRollover(now) == first + (k - 1) * 86400
    else:
        day = rng.randrange(7)
        first = next(t for t in days if t > now and time.gmtime(t if at else t - 1).tm_wday == day)
        assert lh_timed(f"W{day}", day, k * LH_WEEK, True, at).computeRollover(now) == first + (k - 1) * LH_WEEK
        assert lh_end(time.gmtime(first), at)


def law_lh_rollover_local(rng):
    """LocalLaw: `midnight` by the local time, for zones that go an hour ahead"""
    at = lh_at(rng)
    old = os.environ.get("TZ")
    os.environ["TZ"] = rng.choice(["Europe/London", "America/New_York", "Australia/Sydney", "Asia/Kolkata", "UTC0", "EST5EDT,M3.2.0,M11.1.0", "CET-1CEST,M3.5.0/0,M10.5.0/0", "XXX3YYY,M3.5.0/23,M10.5.0/1"])
    time.tzset()
    try:
        now = rng.randrange(1600000000, 1900000000)
        if rng.random() < .7:   # near a change
            while time.localtime(now).tm_isdst == time.localtime(now + 86400 * 2).tm_isdst:
                now += 86400
                if now > 2 * 10**9:
                    return
        a = time.localtime(now).tm_isdst
        if a and any(not time.localtime(t).tm_isdst and time.localtime(t + 3600).tm_isdst for t in range(now, now + 86401, 600)):
            return
        r = lh_timed("MIDNIGHT", 0, 86400, False, at).computeRollover(now)
        assert now - 3600 < r <= now + 90000
        assert lh_end(time.localtime(r), at) or (lh_end(time.gmtime(r + time.localtime(r).tm_gmtoff - 3600), at) and time.localtime(r).tm_isdst and not time.localtime(r - 3600).tm_isdst)
    finally:
        if old is None:
            del os.environ["TZ"]
        else:
            os.environ["TZ"] = old
        time.tzset()


def law_lh_delete(rng):
    """DeleteLaw, with the names of a directory"""
    with tempfile.TemporaryDirectory() as d:
        when = rng.choice(["S", "M", "H", "D", "MIDNIGHT", "W3"])
        h = logging.handlers.TimedRotatingFileHandler(os.path.join(d, "log"), when=when, backupCount=rng.randrange(6), delay=True)
        dates = [time.gmtime(rng.randrange(10**9, 2 * 10**9)) for _ in range(rng.randrange(8))]
        own = {time.strftime("log." + h.suffix, t): t for t in dates}
        others = rng.sample(["log", "log.1", "log.txt", "log.2026", "logs.2026-01-01", "xlog.2026-01-01", "log-2026-01-01", "log.2026-01-01x", "log.2026-01-01_", "Log.2026-01-01", ".log.2026-01-01"], rng.randrange(6))
        for n in [*own, *others]:
            with open(os.path.join(d, n), "w"):
                pass
        # in the order of the dates
        want = sorted(own, key=lambda n: time.strftime("%Y%m%d%H%M%S", own[n]))
        kept = min(h.backupCount, len(want))
        assert h.getFilesToDelete() == [os.path.join(d, n) for n in want[:len(want) - kept]]


def law_lh_retry(rng):
    """RetryLaw: the times of the attempts of SocketHandler"""
    h = logging.handlers.SocketHandler("127.0.0.1", 9)
    if rng.random() < .5:
        h.retryStart = rng.randrange(0, 9)
        h.retryMax = h.retryStart + rng.randrange(0, 60)
        h.retryFactor = rng.randrange(1, 5)
    now, up, tries = 0, False, []

    def make(timeout=1):
        tries.append(now)
        if not up:
            raise rng.choice([OSError, ConnectionRefusedError, TimeoutError])
        return "sock"
    h.makeSocket = make
    k, nxt, count = 0, 0, 0
    old = logging.handlers.time
    logging.handlers.time = types.SimpleNamespace(time=lambda: now)
    try:
        for _ in range(rng.randrange(20)):
            now += rng.choice([0, 1, 2, 5, 40, -1, max(0, nxt - now), max(0, nxt - now - 1)])
            up = rng.random() < .2
            h.createSocket()
            if not (k and now < nxt):
                count += 1
                k, nxt = (0, 0) if up else (k + 1, now + min(h.retryStart * h.retryFactor ** k, h.retryMax))
            assert len(tries) == count and h.retryTime == (nxt if k else None)
    finally:
        logging.handlers.time = old


def law_lh_memory(rng):
    """MemoryLaw"""
    cap, level = rng.choice([-1, 0, 1, 2, 5, 9]), rng.choice([0, 20, 40, 60])
    t = LhText()
    h = logging.handlers.MemoryHandler(cap, flushLevel=level, target=t)
    rs = [lh_record(i, rng.choice([10, 20, 30, 40, 50])) for i in range(rng.randrange(20))]
    for i, r in enumerate(rs):
        h.emit(r)
        assert t.given + h.buffer == rs[:i + 1] and (not h.buffer or len(h.buffer) < cap) and all(x.levelno < level for x in h.buffer)
    h.close()
    assert t.given == rs and h.buffer == [] and h.target is None and not h.lock._is_owned()


def law_lh_stop(rng):
    """StopLaw, with a real thread"""
    kind = rng.choice([queue.Queue, queue.SimpleQueue])
    q, respect = kind(), rng.random() < .5
    hs = [LhText() for _ in range(rng.randrange(4))]
    for h in hs:
        h.setLevel(rng.choice([0, 20, 30, 50]))
    ls = logging.handlers.QueueListener(q, *hs, respect_handler_level=respect)
    rs = [lh_record(i, rng.choice([10, 20, 30, 50])) for i in range(rng.randrange(12))]
    cut = rng.randrange(len(rs) + 1)
    for r in rs[:cut]:
        q.put(r)
    ls.start()
    t = ls._thread
    for r in rs[cut:]:
        q.put(r)
    ls.stop()
    assert not t.is_alive() and ls._thread is None and q.empty()
    assert all(h.given == [r for r in rs if not respect or r.levelno >= h.level] for h in hs)
    if kind is queue.Queue:
        assert q.unfinished_tasks == 0


LF_WORDS = ["a", "b", "ab", "1", "0", "12", "_x", "\u00e9", "\u0663", "x1"]
LF_TEXTS = [*LF_WORDS, "", " ", "a b", "1 ", "-1", "a.b", "1\n", "\u00b2", "007"]


def lf_tree(rng, d):
    k = rng.randrange(5) if d else 4
    if k < 2:
        return {rng.choice([*LF_TEXTS, 0, 1, 12, 7, 3, -1]): lf_tree(rng, d - 1) for _ in range(rng.randrange(1, 6))}
    if k < 4:
        return rng.choice([list, tuple])(lf_tree(rng, d - 1) for _ in range(rng.randrange(1, 4)))
    return rng.choice([5, None, 2.5, "text", "x", ""])


def law_lf_path(rng):
    """PathLaw"""
    c = {rng.choice(LF_WORDS): lf_tree(rng, 4) for _ in range(rng.randrange(1, 5))}
    sp = lambda: rng.choice(["", "", "", " ", "\t ", "\u2003"])
    w = rng.choice([*c, "zz"] if rng.random() < .1 else [*c])
    path, want = sp() + w + sp(), lambda: c[w]
    def item(d, i, text, br):
        return lambda: d()[int(text) if br and re.fullmatch(r"\d+", text.removesuffix("\n")) else text]
    for i in range(rng.randrange(5)):
        try:
            v = want()
            keys = [str(k) for k in v] if isinstance(v, dict) else [str(k) for k in range(len(v) + 1)]
        except Exception:
            keys = []
        text = rng.choice(keys) if keys and rng.random() < .85 else rng.choice(LF_TEXTS)
        br = not re.fullmatch(r"\w+", text) or rng.random() < .5
        path += f"[{text}]" + sp() if br else "." + sp() + text + sp()
        want = item(want, i, text, br)
    def out(f):
        try:
            return repr(f())
        except (KeyError, IndexError, TypeError) as e:
            return type(e)
    b = logging.config.BaseConfigurator(c)
    x = out(want)
    assert out(lambda: b.cfg_convert(path)) == x, (c, path)
    if "\n" not in path:
        assert out(lambda: b.convert("cfg://" + path)) == x, (c, path)


LF_NAMES = ["a", "b", "a.b", "a-b", "ab", "a.b.c", "b.a", "a.", "a.b-c", "a..b", "c.d.e", "a b", "A", "a.c", ".a", "a.b.c.d"]


@contextlib.contextmanager
def lf_world(rng):
    """Loggers of their own, some made with random states"""
    old = logging.root, logging.Logger.root, logging.Logger.manager
    root = logging.RootLogger(30)
    logging.root = logging.Logger.root = root
    logging.Logger.manager = logging.Manager(root)
    try:
        for n in rng.sample(LF_NAMES, rng.randrange(8)):
            l = logging.getLogger(n)
            l.disabled, l.propagate = rng.random() < .4, rng.random() < .6
            l.setLevel(rng.choice([0, 10, 20, 50]))
            for _ in range(rng.randrange(3)):
                l.addHandler(logging.NullHandler())
            if rng.random() < .3:
                l.addFilter(logging.Filter("a"))
        yield logging.Logger.manager.loggerDict
    finally:
        logging.root, logging.Logger.root, logging.Logger.manager = old


def lf_look(d):
    return {n: ("ph", getattr(l, "disabled", None)) if isinstance(l, logging.PlaceHolder) else [l.level, l.propagate, l.disabled, list(l.handlers), list(l.filters)] for n, l in d.items()}


def law_lf_full(rng):
    """FullLaw and EnabledLaw, with dictConfig and fileConfig; the configuration also has a formatter and a handler"""
    with lf_world(rng) as d:
        was = lf_look(d)
        if any(n[:i] and n[:i] not in d for n in d for i, c in enumerate(n) if c == "."):
            assert any(".." in n for n in d)    # the state is one that the law is not about: getLogger("a..b") makes no placeholder for "a"
            return
        named, flag, ini = rng.sample(LF_NAMES, rng.randrange(5)), rng.random() < .6, rng.random() < .4
        if ini:
            p = configparser.RawConfigParser()
            p.read_dict({"loggers": {"keys": ",".join(["root", *(f"k{i}" for i in range(len(named)))])}, "handlers": {"keys": "h"}, "formatters": {"keys": "f"}, "formatter_f": {}, "handler_h": {"class": "NullHandler", "formatter": "f"},
                         "logger_root": {"handlers": "h"}, **{f"logger_k{i}": {"qualname": n, "handlers": rng.choice(["", "h"]), **({"level": "INFO"} if rng.random() < .5 else {})} for i, n in enumerate(named)}})
            logging.config.fileConfig(p, disable_existing_loggers=flag)
        else:
            c = {"version": 1, "formatters": {"f": {"format": "%(message)s"}}, "handlers": {"h": {"class": "logging.NullHandler", "formatter": "f"}},
                 "loggers": {n: {k: v for k, v in (("level", 20), ("handlers", ["h"]), ("propagate", rng.random() < .5)) if rng.random() < .5} for n in named}}
            if rng.random() < .5:
                c["root"] = {"level": "INFO"}
            if not flag or rng.random() < .5:
                c["disable_existing_loggers"] = flag
            logging.config.dictConfig(c)
        now = lf_look(d)
        real = lambda t: {n for n in t if t[n][0] != "ph"}
        assert real(now) == real(was) | set(named)
        assert all(not d[n].disabled for n in named)
        below = {n for n in d if any(n.startswith(p + ".") for p in named)}
        for n, l in was.items():
            if n in named:
                continue
            if n in below:
                assert now[n] == (l if l[0] == "ph" else [0, True, l[2], [], l[4]]), (n, named)
            elif l[0] == "ph":
                assert now[n] == ("ph", flag), (n, named)
            else:
                assert now[n] == [l[0], l[1], flag, *l[3:]], (n, named)
        if flag and not any(l[2] for l in was.values() if l[0] != "ph"):
            assert {n for n in real(now) if not d[n].disabled} == {n for n in real(now) if n in named or n in below}


def law_lf_incremental(rng):
    """IncrementalLaw"""
    with lf_world(rng) as d:
        hs = {}
        for n in rng.sample(["h1", "h2", "h3"], rng.randrange(4)):
            hs[n] = logging.NullHandler(rng.choice([0, 10, 30]))
            hs[n].name = n
        was, lev = lf_look(d), {n: h.level for n, h in hs.items()}
        entry = lambda *ks: {k: f() for k, f in {"level": lambda: rng.choice([0, 10, 40, "INFO", "NOTSET", None]), "propagate": lambda: rng.random() < .5, "handlers": lambda: ["h1"], "filters": lambda: ["f"], "formatter": lambda: "f"}.items() if k in ks and rng.random() < .6}
        c = {"version": 1, "incremental": True, "formatters": {"f": 5}, "filters": {"f": 5}, "handlers": {n: entry("level", "formatter", "filters") for n in hs if rng.random() < .7},
             "loggers": {n: entry("level", "propagate", "handlers", "filters") for n in rng.sample(LF_NAMES, rng.randrange(5))}}
        logging.config.dictConfig(c)
        num = lambda x, old: old if x is None else logging._checkLevel(x)
        for n, h in hs.items():
            x = c["handlers"].get(n, {}).get("level")
            assert h.level == (lev[n] if x in (None, 0) else num(x, 0)), (n, c)
            assert not h.filters and h.formatter is None
        now = lf_look(d)
        for n, e in c["loggers"].items():
            l = was.get(n, ("ph",))
            l = [0, True, False, [], []] if l[0] == "ph" else l
            assert now[n] == [num(e.get("level"), l[0]), e.get("propagate", l[1]), False, *l[3:]], (n, c)
        assert all(now[n] == l for n, l in was.items() if n not in c["loggers"])
        assert all(n in was or n in c["loggers"] or l[0] == "ph" for n, l in now.items())


# --- Et: xml.etree.ElementTree, the Python classes (without _elementtree) and the C ones

def et_modules():
    import importlib
    name = "xml.etree.ElementTree"
    saved = {m: sys.modules.pop(m) for m in list(sys.modules) if m.startswith("xml.etree") or m == "_elementtree"}
    sys.modules["_elementtree"] = None
    try:
        py = importlib.import_module(name)
    finally:
        for m in list(sys.modules):
            if m.startswith("xml.etree") or m == "_elementtree":
                del sys.modules[m]
    sys.modules.update(saved)
    return py, importlib.import_module(name)


ETP, ETC = et_modules()
assert ETP.Element is not ETC.Element and type(ETP.Element.append) is types.FunctionType and type(ETC.Element.append) is not types.FunctionType
ET_CHARS = "ab <>&\"'\t\n];é\u2028\U0001f600"
et_text = lambda rng, more="": "".join(rng.choice(ET_CHARS + more) for _ in range(rng.choice([0, 0, 1, 2, 5])))
et_none = lambda rng, t: None if t == "" and rng.random() < .5 else t


def et_spec(rng, size=12, more=""):
    """A tree as (tag, text, tail, attributes, children)"""
    left = [rng.randrange(1, size)]

    def go():
        left[0] -= 1
        attrs = {rng.choice(["a", "b", "c1", "d-e", "é"]): et_text(rng, "\r") for _ in range(rng.choice([0, 0, 1, 3]))}
        kids = []
        while left[0] > 0 and rng.random() < .6:
            kids.append(go())
        return rng.choice(["a", "b", "c", "x.y", "é"]), et_text(rng, more), et_text(rng, more), attrs, kids
    return go()


def et_make(E, rng, t):
    e = E.Element(t[0], t[3])
    e.text, e.tail = et_none(rng, t[1]), et_none(rng, t[2])
    for k in t[4]:
        e.append(et_make(E, rng, k))
    return e


et_look = lambda e: (e.tag, e.text or "", e.tail or "", dict(e.attrib), [et_look(k) for k in e])


def et_places(e, p=()):
    yield p, e
    for i, k in enumerate(e):
        yield from et_places(k, (*p, i))


def law_et_iter(rng):
    """IterLaw, ItertextLaw"""
    for E in (ETP, ETC):
        e = et_make(E, rng, et_spec(rng))
        tag = rng.choice([None, "*", "a", "b", "é", "zz", ""])
        want = sorted((p, i) for i, (p, x) in enumerate(et_places(e)) if tag in (None, "*") or x.tag == tag)
        every = [x for _, x in et_places(e)]
        got = list(e.iter(tag))
        assert len(got) == len(want) and all(a is every[i] for a, (_, i) in zip(got, want))
        content = lambda e: (e.text or "") + "".join(content(k) + (k.tail or "") for k in e)
        words = list(e.itertext())
        assert "" not in words and None not in words and "".join(words) == content(e)


def et_unesc(t):
    """References of XML, read here"""
    named = {"amp": "&", "lt": "<", "gt": ">", "quot": '"', "apos": "'"}
    out, i = [], 0
    while i < len(t):
        if t[i] != "&":
            out.append(t[i])
            i += 1
            continue
        j = t.index(";", i)
        n = t[i + 1:j]
        out.append(chr(int(n[2:], 16)) if n.startswith("#x") else chr(int(n[1:])) if n.startswith("#") else named[n])
        i = j + 1
    return "".join(out)


def law_et_escape(rng):
    """EscapeLaw"""
    t = "".join(rng.choice("&<>\"'\r\n\t;#axgl10mpé\x00\ud800") for _ in range(rng.randrange(12)))
    for f, out in (("_escape_cdata", "<>"), ("_escape_attrib", "<>\"\t\n\r"), ("_escape_attrib_html", '>"'), ("_escape_cdata_c14n", "<>\r"), ("_escape_attrib_c14n", '<"\t\n\r')):
        e = getattr(ETP, f)(t)
        assert et_unesc(e) == t and not set(e) & set(out), (f, t)


def et_read(s):
    """The reader of SerLaw.lean: elements, attributes, texts and references"""
    ends = lambda t: t.replace("\r\n", "\n").replace("\r", "\n")
    end = " \t\r\n=/><\"'"

    def up(i, stop):
        j = i
        while j < len(s) and s[j] not in stop:
            j += 1
        return s[i:j], j

    def text(i):
        t, j = up(i, "<")
        return et_unesc(ends(t)), j

    def kids(i):
        out = []
        while i < len(s) and not s.startswith("</", i):
            assert s[i] == "<"
            tag, i = up(i + 1, end)
            assert tag
            attrs = []
            while s[i] == " " and s[i + 1] != "/":
                name, i = up(i + 1, end)
                assert name and s.startswith('="', i)
                v, i = up(i + 2, '"')
                assert "<" not in v
                attrs.append((name, et_unesc(re.sub("[\t\n\r]", " ", ends(v)))))
                i += 1
            if s.startswith(" />", i):
                t, l, i = "", [], i + 3
            else:
                assert s[i] == ">"
                t, i = text(i + 1)
                l, i = kids(i)
                assert s.startswith(f"</{tag}>", i)
                i += len(tag) + 3
            tail, i = text(i)
            out.append((tag, t, tail, dict(attrs), l))
        return out, i
    out, i = kids(0)
    assert i == len(s)
    return out


def law_et_round_trip(rng):
    """SerLaw, RoundTrip: names without `{` and texts without CR; attribute values may have it. The real parser reads the same tree when all characters are those of XML."""
    for E in (ETP, ETC):
        t = et_spec(rng)
        e = et_make(E, rng, t)
        s = E.tostring(e, "unicode", short_empty_elements=rng.random() < .5)
        assert et_read(s) == [t], s
        assert et_look(E.XML(s.removesuffix(E._escape_cdata(t[2])))) == (*t[:2], "", *t[3:])


def law_et_list(rng):
    """ListLaw; slices are tested here only, for the C class without the store to a backward slice (textlibs-etree-slice-backward-dup)"""
    for E in (ETP, ETC):
        new = lambda: E.Element("x")
        l = [new() for _ in range(rng.randrange(5))]
        e = E.Element("r")
        e.extend(iter(l) if rng.random() < .5 else l)
        for _ in range(8):
            i = rng.choice([0, 1, 2, 4, 5, -1, -2, -5, -6, 2**70, -2**70])
            if rng.random() < .4:
                b = lambda: rng.choice([None, 0, 1, 3, -1, -3, 9, -9])
                i = slice(b(), b(), rng.choice([None, 1, 2, -1, -2, 3]))
            x, k = new(), rng.randrange(7)
            if E is ETC and k == 1 and isinstance(i, slice) and i.step in (None, 1):
                a, b, _ = i.indices(len(l))
                if a > b:  # bugs/textlibs-etree-slice-backward-dup.yaml
                    continue
            y = [new() for _ in range(rng.randrange(4))]

            def do(o):
                if k == 0:
                    return o[i]
                if k == 1:
                    o[i] = y if isinstance(i, slice) else x
                elif k == 2:
                    del o[i]
                elif k == 3:
                    o.append(x)
                elif k == 4:
                    o.insert(0 if isinstance(i, slice) else max(min(i, 2**62), -2**62), x)
                elif k == 5:
                    o.remove(z)
                else:
                    o.extend(y)
            z = rng.choice(l) if l and rng.random() < .8 else x
            r = []
            for o in (l, e):
                try:
                    r.append(("ok", do(o)))
                except (IndexError, ValueError) as x_:
                    r.append((type(x_), None))
            assert r[0][0] == r[1][0], (k, i, r)
            assert r[0][1] == r[1][1]
            assert len(e) == len(l) and all(a is b for a, b in zip(e, l)), (E is ETC, k, i, len(y))
        was = list(e)
        for f in (lambda: e.append(5), lambda: e.insert(0, "x"), lambda: e.__setitem__(0, None)):
            if len(e):
                try:
                    f()
                    assert False
                except TypeError:
                    assert list(e) == was
        y = [new(), new()]
        if E is ETP:
            try:
                e.extend([*y, 5, new()])
                assert False
            except TypeError as x_:
                assert str(x_) == "expected an Element, not int" and list(e) == was + y


def et_events(rng, t, root=True):
    def data(x):
        while x:
            n = rng.randrange(1, len(x) + 1)
            yield "data", x[:n]
            x = x[n:]
        if rng.random() < .2:
            yield "data", ""
    yield "start", t[0], dict(t[3])
    yield from data(t[1])
    for k in t[4]:
        yield from et_events(rng, k)
        yield from data(k[2])
    yield "end", t[0]


def law_et_build(rng):
    """BuildLaw"""
    for E in (ETP, ETC):
        t = et_spec(rng, more="\r\x00")
        b, first = E.TreeBuilder(), None
        for m, *a in et_events(rng, t):
            r = getattr(b, m)(*a)
            first = r if first is None else first
        e = b.close()
        assert e is first and et_look(e) == (*t[:2], "", *t[3:]) and e.tail is None
        assert len({id(x) for x in e.iter()}) == len(list(e.iter()))


def law_et_refuse(rng):
    """RefuseLaw: the Python class"""
    b, opened, any_ = ETP.TreeBuilder(), [], False
    for _ in range(rng.randrange(8)):
        k = rng.randrange(4)
        if k == 0:
            opened.append(rng.choice("ab"))
            b.start(opened[-1], {})
            any_ = True
        elif k == 1:
            b.data("x")
        elif k == 2 and opened:
            b.end(opened.pop())
        elif k == 3:
            c = copy.deepcopy(b)
            tag = rng.choice("abc")
            try:
                c.end(tag)
                assert opened and opened[-1] == tag
            except AssertionError as e:
                assert opened and opened[-1] != tag and str(e) == f"end tag mismatch (expected {opened[-1]}, got {tag})"
            except IndexError:
                assert not opened
    try:
        assert b.close() is not None and any_ and not opened
    except AssertionError as e:
        assert str(e) == ("missing end tags" if opened else "missing toplevel element") and (opened or not any_)


def law_et_find(rng):
    """FindLaw"""
    for E in (ETP, ETC):
        e = et_make(E, rng, et_spec(rng))
        p = rng.choice(["a", "b", "c", "é", "zz", "d-e"])
        l = [k for k in list(e) if k.tag == p]
        d = object()
        got = e.findall(p)
        assert len(got) == len(l) and all(a is b for a, b in zip(got, l))
        assert e.find(p) is (l[0] if l else None)
        assert e.findtext(p, d) == ((l[0].text or "") if l else d)


def law_et_indent(rng):
    """IndentLaw; an element may be a child in several places"""
    for E in (ETP, ETC):
        l = [E.Element(rng.choice("abc"), {"k": rng.choice("xy")}) for _ in range(rng.randrange(1, 9))]
        blank = lambda: rng.choice([None, "", " ", "\n\t \r", "x", " x ", "\xa0", "\v", "\n  "])
        for i, e in enumerate(l):
            e.text, e.tail = blank(), blank()
            for k in l[i + 1:]:
                if rng.random() < .4:
                    e.append(k)
        was = [(e.tag, dict(e.attrib), list(e), e.text, e.tail) for e in l]
        a, space, level = [], "  ", 0
        if rng.random() < .7:
            space = rng.choice(["", " ", "\t", "ab"])
            a.append(space)
            if rng.random() < .6:
                level = rng.choice([0, 1, 3, -1])
                a.append(level)
        try:
            E.indent(E.ElementTree(l[0]) if rng.random() < .2 else l[0], *a)
        except ValueError:
            assert level < 0
        for e, (tag, attrs, kids, *texts) in zip(l, was):
            assert (e.tag, e.attrib) == (tag, attrs) and len(e) == len(kids) and all(x is y for x, y in zip(e, kids))
            for x, y in zip(texts, (e.text, e.tail)):
                assert x == y or not set(x or "") - set(" \t\r\n") and y in {"\n" + space * n for n in range(level, level + 12)}, (x, y)


def et_c14n(t, pre=()):
    esc = lambda x, l: "".join(dict(l).get(c, c) for c in x)
    at = [("&", "&amp;"), ("<", "&lt;"), ('"', "&quot;"), ("\t", "&#x9;"), ("\n", "&#xA;"), ("\r", "&#xD;")]
    ct = [("&", "&amp;"), ("<", "&lt;"), (">", "&gt;"), ("\r", "&#xD;")]
    return "<" + t[0] + "".join(f' {k}="{esc(v, at)}"' for k, v in sorted(t[3].items())) + ">" + esc(t[1], ct) + "".join(et_c14n(k) + esc(k[2], ct) for k in t[4]) + f"</{t[0]}>"


def law_et_canon(rng):
    """CanonLaw: names without namespaces against a writer that is defined here; then with namespaces and all options, another order of the attributes"""
    t = et_spec(rng, more="\r")
    out = []
    w = ETP.C14NWriterTarget(out.append)
    for m, *a in et_events(rng, t):
        if m == "start":
            a[1] = dict(rng.sample(sorted(a[1].items()), len(a[1])))
        getattr(w, m)(*a)
    assert "".join(out) == et_c14n(t)
    names = ["a", "b", "{u}a", "{u}b", "{v}a", "{http://www.w3.org/XML/1998/namespace}space"]
    opts = {k: v for k, v in (("exclude_attrs", ["a", "{u}b"]), ("qname_aware_attrs", ["b", "{v}a"]), ("qname_aware_tags", ["{u}a"]), ("strip_text", True), ("rewrite_prefixes", True), ("exclude_tags", ["b"])) if rng.random() < .4}
    evs, depth = [], rng.randrange(1, 4)
    for i in range(depth):
        if i == 0 or rng.random() < .3:
            evs += [("start_ns", p, u) for p, u in rng.sample([("p", "u"), ("q", "v"), ("r", "u")], 3)]
        evs += [("start", rng.choice(names[:5]), {n: rng.choice(["preserve", "p:x", "q:y", " z", "1"]) for n in names if rng.random() < .5}), ("data", rng.choice([" p:n ", "x<", "\n"]))]
    evs += [("end", e[1]) for e in reversed(evs) if e[0] == "start"]
    res = []
    for _ in range(3):
        out = []
        w = ETP.C14NWriterTarget(out.append, **opts)
        for m, *a in evs:
            if m == "start":
                a[1] = dict(rng.sample(sorted(a[1].items()), len(a[1])))
            getattr(w, m)(*a)
        res.append("".join(out))
    assert res[0] == res[1] == res[2]


def law_et_pull(rng):
    """PullLaw, with the real expat: a good document has the same events for every split, also into bytes"""
    for E in (ETP, ETC):
        t = et_spec(rng)
        s = E.tostring(et_make(E, rng, (*t[:2], "", *t[3:])), "unicode")
        if rng.random() < .3:
            s = s.replace("<b", '<p:b xmlns:p="u" p:z="1"').replace("</b>", "</p:b>")
        if rng.random() < .3:
            s = "<?go on?><!-- c -->" + s + "<!--e-->"
        d = s.encode() if rng.random() < .5 else s
        kinds = ["start", "end", "start-ns", "end-ns", "comment", "pi"]
        kinds = rng.sample(kinds, rng.randrange(1, 7))
        look = lambda ev: (ev[0], ev[1] if not hasattr(ev[1], "tag") else (str(ev[1].tag) if isinstance(ev[1].tag, str) else ev[1].tag.__name__, dict(ev[1].attrib)))
        full = lambda evs: [(look(x), et_look(x[1]) if x[0] == "end" else None) for x in evs]

        def run(cuts, reads):
            p, got = E.XMLPullParser(kinds), []
            for a, b in zip([0, *cuts], [*cuts, len(d)]):
                p.feed(d[a:b])
                if reads and rng.random() < .5:
                    got += [(x, look(x)) for x in p.read_events()]
            p.close()
            got += [(x, look(x)) for x in p.read_events()]
            return [l for _, l in got], full([x for x, _ in got])
        one = run([], False)
        many = run(sorted(rng.randrange(len(d) + 1) for _ in range(rng.randrange(8))), True)
        assert [[k, *([x[0], x[1]] if isinstance(x, tuple) else [x])] for k, x in one[0]] == [[k, *([x[0], x[1]] if isinstance(x, tuple) else [x])] for k, x in many[0]], (d, kinds)
        strip = lambda l: [(a, b and b[:2] + b[3:]) for a, b in l]
        assert strip(one[1]) == strip(many[1])


def law_et_twins(rng):
    """No Lean statement: the Python and the C classes do the same for a program of calls. Known differences are left out: the texts of exceptions, `e[i] = <no element>` for a bad i, a one-shot iterator given to a slice, `extend` with an object that is no element, a TreeBuilder that gets events that do not fit (textlibs-etree-builder-unchecked), `find('')`, `itertext` of an element that has children and a tag that is no str (textlibs-etree-itertext-qname)."""
    seed = rng.random()

    def run(E):
        r = random.Random(seed)
        l = [et_make(E, r, et_spec(r)) for _ in range(3)]
        l += [k for e in l for k in e.iter()]
        log = []
        n = lambda x: ("el", next((i for i, e in enumerate(l) if e is x), None), re.sub("0x[0-9a-f]+", "", repr(et_look(x)))) if E.iselement(x) else [n(y) for y in x] if isinstance(x, (list, tuple)) else x if x is None or isinstance(x, (str, int, bytes, float)) else type(x).__name__ + str(getattr(x, 'text', ''))
        plain = lambda e: all(k.tag is None or isinstance(k.tag, str) or not len(k) for k in e.iter())
        some = lambda: r.choice([None, 1, "a", "b", "", "*", "{u}a", b"x", 2.5, E.QName("u", "a"), E.QName("a")])
        for _ in range(12):
            e, x, i, s = r.choice(l), r.choice(l), r.choice([0, 1, -1, 7, -9, None, "0", 1.0, True]), some()
            c = [lambda: e[i], lambda: e.__delitem__(i), lambda: e.append(r.choice([E.Comment(s), E.ProcessingInstruction("t", s), E.Element("n"), 5])), lambda: e.insert(i, E.Element("m")), lambda: e.remove(x), lambda: e.remove(s),
                 lambda: e.get(s, 5), lambda: e.set(s, "v"), lambda: list(e.keys()), lambda: list(e.items()), lambda: list(e.iter(s)), lambda: list(e.itertext()) if plain(e) else 0, lambda: e.find(r.choice(["a", ".//b", "*", "a/b", "[", "/a", "a[1]"])),
                 lambda: e.findall(r.choice(["a", ".//b", "*", "a/b", "[", "/a", "b[@a]", "{*}a", "{u}*"])), lambda: e.findtext(r.choice(["a", "zz", ".//b"]), s), lambda: E.tostring(e), lambda: E.tostring(e, "unicode", method=r.choice(["html", "text", "xml", "zz"])) if plain(e) else 0,
                 lambda: E.indent(e), lambda: e.clear(), lambda: len(e), lambda: setattr(e, "text", s), lambda: setattr(e, "tail", s), lambda: setattr(e, "tag", s), lambda: copy.copy(e), lambda: copy.deepcopy(e), lambda: E.SubElement(e, "s", {"a": "1"}, b="2"),
                 lambda: E.SubElement(e, "s", s), lambda: E.Element(s, c="d"), lambda: E.Element("q", s), lambda: e.makeelement("z", {}), lambda: E.XML(r.choice(["<a>&#13;x</a>", "<a", "<a>&u;</a>", "<a><b/>t</a>", '<a xmlns="u" b="1"/>', ""])),
                 lambda: E.canonicalize(E.tostring(e)), lambda: [e[1:], e[::-1], e[5:2]], lambda: e.__delitem__(slice(0, 9, 2)), lambda: E.fromstringlist(["<a>", "<b/>", "</a>"]), lambda: E.XMLID("<a id='1'><b id='2'/></a>")[1], lambda: hash(e) == hash(x)]
            j = r.randrange(len(c))
            c = c[j]
            try:
                log.append((j, n(c())))
            except Exception as z:
                log.append((j, type(z).__name__, str(z)))
        return log
    a, b = run(ETP), run(ETC)
    for x, y in zip(a, b):
        assert x[:2] == y[:2], (x, y)


def zf_end(rng, comment):
    """An end record for a comment, with the numbers that it has"""
    n = [rng.choice([0, 1, 65535, rng.randrange(65536)]) for _ in range(4)] + [rng.choice([0, 1, 0xffffffff, rng.randrange(1 << 32)]) for _ in range(2)]
    return struct.pack("<4s4H2LH", b"PK\5\6", *n, len(comment)), n


def zf_bytes(rng, k):
    return b"".join(rng.choice([b"P", b"K", b"PK\5", b"PK\6\7", b"PK\5\6", b"PK\6\6", b"\0", b"\6", b"PK\1\2", bytes([rng.randrange(256)])]) for _ in range(rng.randrange(k)))


def law_zf_found(rng):
    comment = zf_bytes(rng, 20) if rng.random() < .97 else b"c" * rng.choice([65535, 65534, 40000])
    rec, n = zf_end(rng, comment)
    front = zf_bytes(rng, 40)
    if (rec + comment).find(b"PK\5\6", 1) >= 0 or len(front) >= 20 and front[-20:-16] == b"PK\6\7":
        return
    f = io.BytesIO(front + rec + comment)
    f.seek(rng.randrange(len(front) + 30))
    assert zipfile._EndRecData(f) == [b"PK\5\6", *n, len(comment), comment, len(front)]


def law_zf_found64(rng):
    comment = zf_bytes(rng, 20)
    rec, _ = zf_end(rng, comment)
    if (rec + comment).find(b"PK\5\6", 1) >= 0:
        return
    body, pre = zf_bytes(rng, 40), rng.choice([b"", zf_bytes(rng, 100)])
    size = rng.randrange(len(body) + 1)
    n = [rng.choice([0, 1, rng.randrange(1 << 32)]) for _ in range(2)] + [rng.choice([0, 65536, 1 << 63, rng.randrange(1 << 64)]) for _ in range(2)] + [size, len(body) - size]
    d = pre + body + struct.pack("<4sQ2H2L4Q", b"PK\6\6", 44, 45, 45, *n) + struct.pack("<4sLQL", b"PK\6\7", 0, len(body), 1) + rec + comment
    if pre and d[len(body):len(body) + 4] == b"PK\6\6":
        return
    assert zipfile._EndRecData(io.BytesIO(d)) == [b"PK\6\6", *n, len(comment), comment, len(pre + body)]


def law_zf_name(rng):
    z = zipfile.ZipInfo("x")
    z.filename = "".join(rng.choice(["a", "/", "\x7f", "\x80", "\xe9", "\u2592", "\u03b1", "\u20ac", "\U0001f600", chr(rng.randrange(0xd800)), chr(rng.randrange(256))]) for _ in range(rng.randrange(6)))
    z.flag_bits = rng.choice([0, 0x800, 8, 0x808, rng.randrange(65536)])
    b, fl = z._encodeFilenameFlags()
    assert b.decode("utf-8" if fl & 0x800 else "cp437") == z.filename


def law_zf_date(rng):
    d = (rng.randrange(1980, 2108), rng.randrange(16), rng.randrange(32), rng.randrange(32), rng.randrange(64), rng.randrange(64))
    z = zipfile.ZipInfo("x", d)
    z.CRC = 0
    t, x = struct.unpack("<HH", z.FileHeader()[10:14])
    assert ((x >> 9) + 1980, (x >> 5) & 15, x & 31, t >> 11, (t >> 5) & 63, (t & 31) * 2) == d[:5] + (d[5] - d[5] % 2,)


def law_zf_crypt(rng):
    def crc(c):
        for _ in range(8):
            c = c >> 1 ^ (0xEDB88320 if c & 1 else 0)
        return c

    def step(k, c):
        a = crc(k[0] ^ c)
        b = ((k[1] + (a & 255)) * 134775813 + 1) % 2**32
        return a, b, crc(k[2] ^ b >> 24)
    pwd, text = rng.randbytes(rng.randrange(6)), rng.randbytes(rng.randrange(30))
    k, out = (0x12345678, 0x23456789, 0x34567890), bytearray()
    for c in pwd:
        k = step(k, c)
    for c in text:
        t = k[2] | 2
        out.append(c ^ t * (t ^ 1) >> 8 & 255)
        k = step(k, c)
    dec = zipfile._ZipDecrypter(pwd)
    cuts = sorted(rng.randrange(len(out) + 1) for _ in range(rng.randrange(4)))
    assert b"".join(dec(bytes(out[a:b])) for a, b in zip([0, *cuts], [*cuts, len(out)])) == text


def law_zf_lzma(rng):
    """With the real coder; the statement in Lean has one that gives back its input."""
    parts = [rng.choice([b"", b"ab" * 40, rng.randbytes(rng.randrange(50))]) for _ in range(rng.randrange(1, 4))]
    if not any(parts):
        return
    c = zipfile.LZMACompressor()
    out = b"".join([c.compress(p) for p in parts] + [c.flush()])
    assert out[:4] == b"\x09\x04\x05\0"
    cuts = sorted(rng.choice([rng.randrange(12), rng.randrange(len(out) + 1)]) for _ in range(rng.randrange(5)))
    d, got = zipfile.LZMADecompressor(), b""
    for a, b in zip([0, *cuts], [*cuts, len(out)]):
        if not d.eof:
            got += d.decompress(out[a:b])
    assert got == b"".join(parts)


def zf_ops(rng, n, line=False):
    num = lambda: rng.choice([1, 1, 2, 3, 7, n, n + 1, rng.randrange(n + 2), 4096, 4097])
    return [rng.choice([("read", rng.choice([None, -1, 0, num()])), ("read1", rng.choice([None, -1, 0, num()])), ("peek", num()), ("seek", rng.choice([-1, 1]) * rng.choice([0, num()]), rng.randrange(3)), ("tell",)] + [("readline", rng.choice([-1, 0, 5]))] * line) for _ in range(rng.randrange(1, 12))]


def zf_check(f, c, calls, short=False):
    """The calls on f give what they give on a BytesIO of c. With `short` read1 may give less, but not nothing before the end."""
    b = io.BytesIO(c)
    for name, *a in calls:
        p = b.tell()
        if name == "peek":
            r = f.peek(*a)
            assert c[p:].startswith(r) and min(a[0], 512, len(c) - p) <= len(r) <= 512, (name, a, p)
        elif name == "seek":
            q = min(max([0, p, len(c)][a[1]] + a[0], 0), len(c))
            assert f.seek(*a) == b.seek(q) == f.tell()
        elif name == "read1" and short:
            r = f.read1(*a)
            assert c[p:].startswith(r) and (r or p == len(c) or a[0] == 0) and (a[0] is None or a[0] < 0 or len(r) <= a[0])
            b.seek(p + len(r))
        else:
            assert getattr(f, name)(*a) == getattr(b, name)(*a), (name, a, p)


def law_zf_stream(rng):
    c = b"".join(rng.choice([b"a", b"\n", rng.randbytes(1)]) for _ in range(rng.choice([0, 1, 5, 40]))) + rng.randbytes(rng.choice([0, 0, 4095, 4096, 9000]))
    pre, post = rng.randbytes(rng.randrange(5)), rng.randbytes(rng.randrange(5))
    f = io.BytesIO(pre + c + post)
    f.seek(len(pre))
    i = zipfile.ZipInfo("a")
    i.compress_size = i.file_size = len(c)
    i.CRC = zlib.crc32(c)
    zf_check(zipfile.ZipExtFile(f, "r", i), c, zf_ops(rng, len(c)))


def law_zf_stream_more(rng):
    """Not in Lean: members of all methods in an archive, also with readline; read1 may give less than BytesIO."""
    c = b"".join(rng.choice([b"a", b"\n", rng.randbytes(1)]) for _ in range(rng.choice([0, 1, 5, 40, 3000]))) * rng.choice([1, 1, 4])
    out, m = io.BytesIO(), rng.choice([0, 0, 8, 8, 14, 93] + [12] * (zipfile.bz2 is not None))
    with zipfile.ZipFile(out, "w", m) as z:
        z.writestr("before", rng.randbytes(9))
        z.writestr("x", c)
    with zipfile.ZipFile(out) as z, z.open("x") as f:
        zf_check(f, c, zf_ops(rng, len(c), True), m != 0)


def law_zf_shared(rng):
    d = rng.randbytes(rng.randrange(20))
    calls = [(rng.randrange(3), rng.choice([("read", rng.randrange(-1, 9)), ("seek", rng.randrange(-5, 25), rng.randrange(3)), ("tell",)])) for _ in range(rng.randrange(1, 15))]
    start = [rng.randrange(len(d) + 3) for _ in range(3)]

    def play(calls):
        f = io.BytesIO(d)
        f.seek(rng.randrange(25))
        lock, out = threading.RLock(), []
        readers = [zipfile._SharedFile(f, p, None, lock, lambda: False) for p in start]
        for i, (name, *a) in calls:
            try:
                out.append((i, getattr(readers[i], name)(*a)))
            except ValueError as e:
                out.append((i, str(e)))
        return out
    both = play(calls)
    for i in range(3):
        assert [x for x in both if x[0] == i] == play([x for x in calls if x[0] == i])


ZM_NAMES = ["a", "b", "a/b", "d/", "\xe9", "\u20ac/\U0001f600", "", "a.txt", "PK\5\6", "PK\6\7", "PK\6\7" + "a" * 16, "x" * 20, "PK\1\2" * 3]


def zm_name(rng):
    return rng.choice(ZM_NAMES) if rng.random() < .8 else "".join(rng.choice("ab/.PK\1\2\5\6\7 \u0416") for _ in range(rng.randrange(1, 30)))


def zm_method(rng):
    """With a low limit deflate could add more than the 5% that the module allows for, so there all is stored."""
    return rng.choice([0, 0, 8]) if zipfile.ZIP64_LIMIT > 1000 else 0


def zm_entry(rng):
    """A name or a ZipInfo with fields that a user may set, and the contents"""
    n, d = zm_name(rng), zf_bytes(rng, 30) * rng.choice([1, 1, 50])
    if rng.random() < .5:
        return n, d
    z = zipfile.ZipInfo(n, (rng.randrange(1980, 2108), rng.randrange(1, 13), rng.randrange(1, 29), rng.randrange(24), rng.randrange(60), rng.randrange(0, 60, 2)))
    z.comment, z.external_attr, z.internal_attr = zf_bytes(rng, 9), rng.randrange(1, 1 << 32), rng.randrange(1 << 16)
    z.create_system, z.compress_type = rng.randrange(256), zm_method(rng)
    z.extra = b"".join(struct.pack("<HH", rng.choice([2, 0x5455, 0xcafe]), len(e)) + e for e in (zf_bytes(rng, 6) for _ in range(rng.randrange(3))))
    return z, d


@contextlib.contextmanager
def zm_limits(rng):
    """Lower limits, so that small archives get 64-bit records"""
    old = zipfile.ZIP64_LIMIT, zipfile.ZIP_FILECOUNT_LIMIT
    if rng.random() < .5:
        zipfile.ZIP64_LIMIT, zipfile.ZIP_FILECOUNT_LIMIT = rng.choice([0, 20, 60, 200, 1000]), rng.choice([0, 1, 3, 65535])
    try:
        yield
    finally:
        zipfile.ZIP64_LIMIT, zipfile.ZIP_FILECOUNT_LIMIT = old


def zm_put(z, rng, k):
    out = []
    for n, d in [zm_entry(rng) for _ in range(rng.randrange(k))]:
        with warnings.catch_warnings(action="ignore"):
            z.writestr(n, d)
        out.append((z.filelist[-1], d))
    return out


def zm_clear(d, front=b""):
    """The hypothesis `Clear`: a locator is there only if the archive has 64-bit records."""
    real = d[-98:-94] == b"PK\6\6" and int.from_bytes(d[-34:-26], "little") == len(d) - 98
    if (front + d)[-42:-38] == b"PK\6\7" and not real:
        return False
    return not (real and front and (front + d)[len(d) - 98:len(d) - 94] == b"PK\6\6")


def zm_same(data, want):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        assert z.namelist() == [i.filename for i, _ in want]
        for i, (j, d) in zip(z.filelist, want):
            assert z.read(i) == d and data[i.header_offset:i.header_offset + 4] == b"PK\3\4"
            for a in ("comment", "external_attr", "internal_attr", "create_system", "compress_type", "file_size", "compress_size", "CRC"):
                assert getattr(i, a) == getattr(j, a), a
            assert i.date_time == (*j.date_time[:5], j.date_time[5] // 2 * 2)
            assert [e for e in zipfile._Extra.split(i.extra) if e.id != 1] == list(zipfile._Extra.split(j.extra))
        for n in set(z.namelist()):
            assert z.getinfo(n) is [i for i in z.filelist if i.filename == n][-1]


def law_zm_round(rng):
    f, front = io.BytesIO(), rng.choice([b"", zf_bytes(rng, 60), b"PK\6\6PK\3\4" * 9])
    with zm_limits(rng):
        with zipfile.ZipFile(f, "w", zm_method(rng)) as z:
            want = zm_put(z, rng, 5)
    if zm_clear(f.getvalue(), front):
        zm_same(front + f.getvalue(), want)


def law_zm_append(rng):
    f = io.BytesIO()
    with zm_limits(rng):
        with zipfile.ZipFile(f, "w") as z:
            want = zm_put(z, rng, 4)
        if not zm_clear(f.getvalue()):
            return
        with zipfile.ZipFile(f, "a", zm_method(rng)) as z:
            old = z.filelist[:]
            assert [i.filename for i in old] == [i.filename for i, _ in want]
            new = zm_put(z, rng, 4)
    if zm_clear(f.getvalue()):
        zm_same(f.getvalue(), want + new)


def law_zm_members(rng):
    """After each writestr: one member more, the last; the others and their names stay."""
    f = io.BytesIO()
    with zipfile.ZipFile(f, "w") as z:
        given = zipfile.ZipInfo(zm_name(rng))
        for _ in range(rng.randrange(1, 6)):
            n, d = zm_entry(rng) if rng.random() < .8 else (given, b"1")
            files, names, find = z.filelist[:], z.namelist(), dict(z.NameToInfo)
            with warnings.catch_warnings(action="ignore"):
                z.writestr(n, d, rng.choice([None, 0, 8]), rng.choice([None, 1, 9]))
            i = z.filelist[-1]
            assert len(z.filelist) == len(files) + 1 and all(a is b for a, b in zip(files, z.filelist))
            assert (i is n) if isinstance(n, zipfile.ZipInfo) else all(i is not x for x in files) and i.filename == zipfile.ZipInfo(n).filename
            assert z.namelist() == names + [i.filename] and z.getinfo(i.filename) is i and z._writing is False and z.fp is f
            for m, j in find.items():
                assert m == i.filename or z.getinfo(m) is j


def law_zm_one_writer(rng):
    f = io.BytesIO()
    z = zipfile.ZipFile(f, "w")
    with warnings.catch_warnings(action="ignore"):
        zm_put(z, rng, 3)
        z.writestr("in", b"1")
        w = z.open(rng.choice(["w", zipfile.ZipInfo("w")]), "w")
        w.write(b"12")
        inner, folder = z.getinfo("in"), zipfile.ZipInfo("f/")
        folder.CRC = 0

        def refused(call, text):
            old, data, attrs = {k: v for k, v in vars(z).items()}, f.getvalue(), [[getattr(i, s, None) for s in i.__slots__] for i in (*z.filelist, inner, folder)]
            files, names, place = z.filelist[:], dict(z.NameToInfo), f.tell()
            try:
                call()
            except ValueError as e:
                assert str(e) == text, e
            else:
                raise AssertionError("not refused")
            assert vars(z) == old and f.getvalue() == data and f.tell() == place and z.filelist == files and z.NameToInfo == names
            assert attrs == [[getattr(i, s, None) for s in i.__slots__] for i in (*z.filelist, inner, folder)]
        two = "Can't write to the ZIP file while there is another write handle open on it. Close the first handle before opening another."
        busy = "Can't write to ZIP archive while an open writing handle exists"
        calls = [(z.close, "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip."),
                 (lambda: z.open(inner), "Can't read from the ZIP file while there is an open writing handle on it. Close the writing handle before trying to read."),
                 (lambda: z.open(inner, "w", force_zip64=rng.random() < .5), two), (lambda: z.open("n", "w"), two),
                 (lambda: z.writestr(inner, b"2"), busy + "."), (lambda: z.writestr("n", b"2"), busy + "."), (lambda: z.mkdir(folder), busy + "."), (lambda: z.write(os.devnull), busy)]
        for c in rng.sample(calls, len(calls)):
            refused(*c)
        fail = rng.random() < .3
        if fail:
            w._file_size = zipfile.ZIP64_LIMIT + 1
            try:
                w.close()
            except RuntimeError:
                pass
        else:
            w.close()
        assert w.closed and z._writing is False and z.fp is f
        n = len(z.filelist)
        w.close()
        assert len(z.filelist) == n
        z.writestr("n", b"2")
        z.mkdir("g")
        assert z.namelist()[n:] == ["n", "g/"] and z.read("n") == b"2"
        z.close()


# --- Gz: members, their ends, what GzipFile writes, and reading in pieces

def gz_data(rng):
    return rng.choice([b"", b"\0", b"a", rng.randbytes(rng.randrange(40)), rng.randbytes(3) * rng.randrange(400), bytes(rng.randrange(300)), b"\x1f\x8b\x08" + rng.randbytes(9)])


def gz_name(rng):
    n = "".join(rng.choice(["a", "b", ".gz", ".", "\xe9", "\xff", "\n", " ", rng.choice(["\u0416", "x"])]) for _ in range(rng.randrange(5)))
    n = rng.choice(["", "", "d/", "/"]) + n
    return n.encode("latin-1", "replace") if rng.random() < .3 else n


def gz_mtime(rng):
    return rng.choice([0, 1, -1, 2**32 - 1, 2**32, rng.randrange(-2**33, 2**33), rng.randrange(2**32)])


def gz_file(rng, d):
    """What a GzipFile writes for the data in pieces"""
    f = io.BytesIO()
    m = gz_mtime(rng)
    g = gzip.GzipFile(filename=rng.choice([None, gz_name(rng)]), mode="wb", compresslevel=rng.randrange(10), fileobj=f, mtime=m)
    i = 0
    while i < len(d):
        k = rng.randrange(1, len(d) - i + 1)
        assert g.write(d[i:i + k]) == k
        i += k
        if rng.random() < .3:
            g._buffer.flush()
    g.close()
    assert g.closed and not f.closed
    return f.getvalue(), m if 0 <= m < 2**32 else 0


def gz_member(rng):
    """The bytes of a member, its data and its time: of compress, of GzipFile, or built by hand"""
    d = gz_data(rng)
    k = rng.random()
    if k < .3:
        m = gz_mtime(rng)
        return gzip.compress(d, rng.randrange(-1, 10), mtime=m), d, m if 0 <= m < 2**32 else 0
    if k < .7:
        return (lambda b, m: (b, d, m))(*gz_file(rng, d))
    n = bytes(rng.randrange(1, 256) for _ in range(rng.randrange(5)))
    m = rng.randrange(2**32)
    c = zlib.compressobj(rng.randrange(10), zlib.DEFLATED, -15)
    return b"\x1f\x8b\x08" + (b"\x08" if n else b"\0") + struct.pack("<L", m) + rng.randbytes(1) + b"\xff" + (n + b"\0" if n else b"") + c.compress(d) + c.flush() + struct.pack("<LL", zlib.crc32(d), len(d)), d, m


def law_gz_round(rng):
    l = [gz_member(rng) for _ in range(rng.randrange(4))]
    b = b"".join(m[0] + bytes(rng.choice([0, 0, 1, 7, 600])) for m in l)
    assert gzip.decompress(b) == b"".join(m[1] for m in l)


def law_gz_one_shot(rng):
    d, m = gz_data(rng), gz_mtime(rng)
    b = gzip.compress(d, rng.randrange(-1, 10), mtime=rng.choice([m, float(m)]))
    assert gzip.decompress(b) == d and struct.unpack("<L", b[4:8])[0] == (m if 0 <= m < 2**32 else 0) and b[9] == 255


def law_gz_refuse(rng):
    b, d, _ = gz_member(rng)
    t = bytearray(b[-8:])
    for _ in range(rng.choice([1, 1, 2, 8])):
        t[rng.randrange(8)] = rng.randrange(256)
    if bytes(t) == b[-8:]:
        return
    crc = bytes(t[:4]) != b[-8:-4]
    bad = b[:-8] + bytes(t) + rng.choice([b"", bytes(3), b"x", gz_member(rng)[0]])
    for read, text in ((gzip.decompress, "CRC check failed" if crc else "Incorrect length of data produced"), (lambda b: gzip.GzipFile(fileobj=io.BytesIO(b)).read(), None)):
        try:
            read(bad)
        except gzip.BadGzipFile as e:
            assert str(e) == text if text else str(e).startswith("CRC check failed" if crc else "Incorrect length"), e
        else:
            raise AssertionError("not refused")


def law_gz_back(rng):
    d = gz_data(rng)
    b, m = gz_file(rng, d)
    assert gzip.decompress(b) == d
    g = gzip.GzipFile(fileobj=io.BytesIO(b))
    assert g.mtime is None and g.read() == d and g.mtime == m


class ShortFile(io.BytesIO):
    """A file that gives less than it is asked for, but two bytes if it has them: see bugs/textlibs-gzip-short-read-of-magic.yaml"""

    def read(self, n=-1):
        return super().read(self.rng.randrange(min(n, 2), n + 1) if n > 0 and self.rng.random() < .5 else min(n, self.most) if n > 0 else n)


def law_gz_pieces(rng):
    l = [gz_member(rng) for _ in range(rng.randrange(4))]
    f = ShortFile(b"".join(m[0] + bytes(rng.choice([0, 0, 1, 7])) for m in l))
    f.rng, f.most, want = rng, rng.choice([2, 3, 20, 10**6]), b"".join(m[1] for m in l)
    raw, got = rng.random() < .5, []
    g = gzip._GzipReader(f) if raw else gzip.GzipFile(fileobj=f)
    for _ in range(rng.randrange(12)):
        n = rng.choice([0, 1, 2, 5, 50, 10**6])
        k = "read" if raw else rng.choice(["read", "read1", "readline", "readinto", "peek"])
        if k == "readinto":
            a = bytearray(n)
            got.append(bytes(a[:g.readinto(a)]))
        elif k == "peek":
            assert want.startswith(g.peek(max(n, 1)), sum(map(len, got)))
        else:
            got.append(getattr(g, k)(n))
            assert len(got[-1]) <= n
        assert b"".join(got) == want[:sum(map(len, got))] and g.tell() == sum(map(len, got))
    assert b"".join(got) + g.read() == want and g.read(5) == b""


def law_gz_inverts(rng):
    """What gz-pieces assumes of the decompressor (`Inverts`), on the real one"""
    d = gz_data(rng) if rng.random() < .5 else bytes([rng.choice(b"ab")]) * rng.randrange(600)
    c = zlib.compressobj(rng.choice([0, 1, 6, 9]), zlib.DEFLATED, -15)
    z = c.compress(d) + c.flush()
    given = z + rng.randbytes(rng.choice([0, 1, 8, 30])) if rng.random() < .7 else z[:rng.randrange(len(z))]
    o = zlib._ZlibDecompressor(wbits=-15)
    assert not o.eof and o.needs_input
    i, out, k, small = 0, b"", 0, rng.choice([1, 2, 5, 10**6])
    while not o.eof and (not o.needs_input or i < len(given)):
        ask, b = o.needs_input, b""
        if ask:
            b = given[i:i + rng.choice([1, 2, 7, 10**6])]
            i += len(b)
        n = rng.randrange(1, small + 1)
        r = o.decompress(b, n)
        k, out = k + 1, out + r
        assert len(r) <= n and (ask or r)
        assert k <= i + len(out) + 1 and d.startswith(out)
        if o.eof:
            assert given[:i] == z + o.unused_data and out == d
        else:
            assert o.unused_data == b"" and (not o.needs_input or i <= len(z))


# --- Zp: a Path and the tree of the names

def zp_tree(rng):
    """Names of clean parts, and the tree that they describe: directories and files as tuples of parts"""
    part = lambda: rng.choice(["a", "b", "c", "a.b", "\xe9", " ", ".", "..", "\n", "\u0416x"]) if rng.random() < .9 else chr(rng.choice([1, 45, 92, 300]))
    names = [(tuple(part() for _ in range(rng.choice([1, 1, 2, 2, 3, 4]))), rng.random() < .25) for _ in range(rng.randrange(6))]
    if names and rng.random() < .3:
        names += [(p[:-1] + (rng.choice([p[-1], part()]),), rng.random() < .3) for p, _ in names]
    dirs = {()} | {p[:i] for p, d in names for i in range(1, len(p) + bool(d))}
    return names, dirs, {p for p, d in names if not d}


def zp_zip(rng, names):
    f = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        z = zipfile.ZipFile(f, "w")
        for p, d in names:
            z.writestr("/".join(p) + "/" * d, "" if d else "x")
        if rng.random() < .7:
            z.close()
            z = zipfile.ZipFile(f)
    return z


zp_text = lambda p, d: "".join(x + "/" for x in p) if d else "/".join(p)


def law_zp_tree(rng):
    names, dirs, files = zp_tree(rng)
    root = zipfile.Path(zp_zip(rng, names))
    for _ in range(6):
        q = rng.choice(sorted(dirs | files)) if rng.random() < .7 else tuple(rng.choice(["a", "b", "zz"]) for _ in range(rng.randrange(4)))
        d = zipfile.Path(root.root, zp_text(q, True))
        assert d.is_dir() and d.exists() == (q in dirs and q != ()) and not d.is_file()
        l = [p.at for p in d.iterdir()]
        want = {zp_text(p, True) for p in dirs if p and p[:-1] == q} | {zp_text(p, False) for p in files if p[:-1] == q}
        assert set(l) == want and (len(set(names)) < len(names) or len(l) == len(want)), (l, want)
        if q:
            f = zipfile.Path(root.root, zp_text(q, False))
            assert not f.is_dir() and f.exists() == f.is_file() == (q in files)
            i = rng.randrange(len(q))
            j = zipfile.Path(root.root, zp_text(q[:i], True)).joinpath(*q[i:])
            isd = q in dirs and q not in files
            assert j.at == zp_text(q, isd) and j.is_dir() == isd and j.parent.at == zp_text(q[:-1], True) and j.exists() == (q in dirs or q in files)


# --- Ta: the helpers and the file objects of tarfile

def law_tar_number(rng):
    """A number in the range of a field is written in as many bytes and read back; one outside is a ValueError"""
    d, fmt = rng.choice([2, 3, 6, 8, 8, 8, 12, 12, 40]), rng.choice([tarfile.USTAR_FORMAT, tarfile.GNU_FORMAT, tarfile.GNU_FORMAT, tarfile.PAX_FORMAT, 7])
    top = rng.choice([8, 256]) ** (d - 1)
    n = rng.choice([0, -1, top, -top, rng.randrange(8 ** (d - 1)), rng.randrange(-2 * 256 ** (d - 1), 2 * 256 ** (d - 1))]) + rng.choice([-1, 0, 0, 1])
    if 0 <= n < 8 ** (d - 1) or fmt == tarfile.GNU_FORMAT and -256 ** (d - 1) <= n < 256 ** (d - 1):
        b = tarfile.itn(n, d, fmt)
        assert len(b) == d and tarfile.nti(b) == n and type(tarfile.nti(b)) is int
    else:
        try:
            tarfile.itn(n, d, fmt)
        except ValueError as e:
            assert str(e) == "overflow in number field"
        else:
            raise AssertionError(n, d, fmt)


def law_tar_field(rng):
    """The eight bytes of the checksum do not matter"""
    b = rng.choice([rng.randbytes(512), bytes(512), b"\xff" * 512])
    r = tarfile.calc_chksums(b[:148] + rng.randbytes(8) + b[156:])
    assert r == tarfile.calc_chksums(b) == (256 + sum(b[:148] + b[156:]), 256 + sum(x - 256 * (x > 127) for x in b[:148] + b[156:]))


def law_tar_copy(rng):
    """copyfileobj and _safe_read on files in memory"""
    src, old, size = rng.randbytes(rng.choice([0, 1, 5, 40, 40000])), rng.randbytes(rng.randrange(4)), rng.choice([None, 0, 1, 2, 7, 512, 10**6])
    if len(src) > 99 and size in (1, 2):
        size = 1000
    n, f, g = rng.choice([None, 0, len(src), len(src) + 1, len(src) + 99, rng.randrange(len(src) + 1)]), io.BytesIO(src), io.BytesIO()
    g.write(old)
    try:
        tarfile.copyfileobj(f, g, n, tarfile.ReadError, size)
    except tarfile.ReadError as e:
        assert n is not None and n > len(src) and str(e) == "unexpected end of data" and f.read() == b"" and (old + src).startswith(g.getvalue()) and g.getvalue().startswith(old)
    else:
        assert n is None or n <= len(src)
        assert g.getvalue() == old + (src if n is None else src[:n]) and f.read() == (b"" if n is None else src[n:])


class Upto(io.BytesIO):
    def read(self, n):
        assert 0 <= n <= 2**20
        return super().read(n)


def law_tar_safe_read(rng):
    m = 2**20
    d = bytes(rng.choice([0, 1, 9, 5000, m - 1, m, m + 1])) + rng.randbytes(3)
    n = rng.choice([0, 1, len(d), len(d) + 1, m, m + 1, 2**40, rng.randrange(len(d) + 1)])
    f = Upto(d)
    assert tarfile._safe_read(f, n) == d[:n] and f.tell() == min(n, len(d))


def law_tar_infile(rng):
    """_FileInFile is a file in memory with the data of the member; `seek` is cut to the file, and `read` of a negative number gives nothing"""
    arch, offset, l, p, size = rng.randbytes(60), rng.randrange(20), [], 0, rng.randrange(25)
    if rng.random() < .75:
        for _ in range(rng.randrange(5)):
            o, n = p + rng.choice([0, 0, 1, 2, 5]), rng.randrange(6)
            l.append((o, n))
            p = o + n
        size = p + rng.choice([0, 0, 1, 7])
        f = tarfile._FileInFile(a := io.BytesIO(arch), offset, size, "m", l)
    else:
        f, l = tarfile._FileInFile(a := io.BytesIO(arch), offset, size, "m"), [(0, size)]
    c, real = bytearray(size), offset
    for o, n in l:
        c[o:o + n] = arch[real:real + n]
        real += n
    assert real <= 60 and len(c) == size
    b, p = io.BytesIO(c), 0
    for _ in range(rng.randrange(1, 14)):
        k = rng.randrange(6)
        if k == 0:
            q, w = rng.randrange(-9, 34), rng.choice([0, 0, 1, 2, 3])
            if w == 3:
                try:
                    f.seek(q, w)
                except ValueError as e:
                    assert str(e) == "Invalid argument"
                else:
                    raise AssertionError
            else:
                to = min(max(q + [0, b.tell(), size][w], 0), size)
                assert f.seek(q, w) == to == b.seek(to)
        elif k == 1:
            assert f.tell() == b.tell()
        elif k == 2:
            x, y = bytearray(b"x" * rng.randrange(9)), None
            y = bytearray(x)
            assert f.readinto(x) == b.readinto(y) and x == y
        elif k == 3:
            a.seek(rng.randrange(80))
        else:
            n = rng.choice([None, None, -1, -4, 0, 1, 2, 5, 9, 30])
            assert f.read(n) == (b"" if n is not None and n < 0 else b.read(n))


class ShortReads:
    """A file whose reads give at least one byte before the end, and at most what is asked for"""

    def __init__(self, data, rng):
        self.f, self.rng = io.BytesIO(data), rng

    def read(self, n):
        assert n > 0
        return self.f.read(self.rng.randrange(1, n + 1) if self.rng.random() < .5 else n)

    def close(self):
        pass


def stream_ops(rng, s, c):
    p = 0
    for _ in range(rng.randrange(1, 12)):
        k = rng.randrange(4)
        if k == 0:
            q = p + rng.randrange(-2, 30)
            if q < p:
                try:
                    s.seek(q)
                except tarfile.StreamError as e:
                    assert str(e) == "seeking backwards is not allowed"
                else:
                    raise AssertionError
            else:
                p = min(q, len(c))
                assert s.seek(q) == p
        elif k == 1:
            assert s.tell() == p
        else:
            n = rng.choice([0, 1, 2, 5, 20, 100])
            assert s.read(n) == c[p:p + n]
            p = min(p + n, len(c))


def law_tar_stream_read(rng):
    c = rng.randbytes(rng.randrange(60))
    s = tarfile._Stream(None, "r", "tar", ShortReads(c, rng), rng.choice([1, 2, 3, 7, 512, 10240]), None, None, None)
    stream_ops(rng, s, c)
    s.close()


class Blocks(list):
    write = list.append


def law_tar_stream_write(rng):
    l, z, f = [rng.randbytes(rng.randrange(12)) for _ in range(rng.randrange(9))], rng.choice([1, 2, 3, 7, 512]), Blocks()
    s = tarfile._Stream(None, "w", "tar", f, z, None, None, None)
    for b in l:
        s.write(b)
    s.close()
    assert b"".join(f) == b"".join(l) and all(len(b) == z for b in f[:-1]) and all(0 < len(b) <= z for b in f[-1:]) and s.tell() == len(b"".join(l))


def tar_inflates(rng, z, c, more):
    """What tar-stream-gz assumes of the inflater (`Inflates`), on the real one"""
    d, i, o, data, k = zlib.decompressobj(-15), 0, 0, z + more, rng.choice([1, 2, 5, 600])
    while i < len(data):
        b = data[i:i + rng.choice([1, 2, 7, 600])]
        n = rng.randrange(1, k + 1)
        x, t = d.decompress(b, n), d.unconsumed_tail
        j = len(b) - len(t)
        assert b.endswith(t) and c[o:o + len(x)] == x and len(x) <= n and (j or x)
        i, o = i + j, o + len(x)
        assert i <= len(z) or o == len(c)


def law_tar_stream_gz(rng):
    """Only a test, no law: the statement of tar-stream-gz"""
    c = rng.choice([rng.randbytes(rng.randrange(60)), b"ab" * rng.randrange(400), bytes(rng.randrange(900))])
    o = zlib.compressobj(rng.choice([0, 1, 6, 9]), zlib.DEFLATED, -15)
    z = o.compress(c) + o.flush()
    more = struct.pack("<LL", zlib.crc32(c), len(c)) if rng.random() < .7 else rng.randbytes(rng.randrange(1, 9))
    tar_inflates(rng, z, c, more)
    s = tarfile._Stream(None, "r", "gz", ShortReads(b"\x1f\x8b\x08\0" + rng.randbytes(6) + z + more, rng), rng.choice([1, 2, 3, 7, 512, 10240]), None, None, None)
    if rng.random() < .3:
        n = rng.choice([1, 3, 50])
        assert b"".join(iter(lambda: s.read(n), b"")) == c and s.tell() == len(c)
    else:
        stream_ops(rng, s, c)
    s.close()


TAR_PARTS = ["a", "b", "..", "..", ".", "", "dest", "c d", "\xe9", "x..", "..."]


def tar_member(rng):
    path = lambda: rng.choice(["", "", "", "/", "//", "../", "../dest/"]) + "/".join(rng.choice(TAR_PARTS) for _ in range(rng.randrange(1, 5))) + rng.choice(["", "", "/"])
    t = tarfile.TarInfo(path())
    t.type = rng.choice([b"0", b"0", b"\0", b"1", b"2", b"2", b"3", b"5", b"6", b"7", b"S", b"L"])
    t.linkname, t.mode, t.uid, t.gid, t.uname, t.gname = path(), rng.choice([None, 0o644, 0o777, 0o4755, rng.randrange(2**12), rng.randrange(-2**14, 2**14)]), rng.choice([None, 0, 5]), rng.choice([None, 0, 5]), rng.choice([None, "", "u"]), rng.choice([None, "", "u"])
    t.size, t.mtime, t.devmajor, t.offset, t.pax_headers, t.sparse = rng.randrange(9), rng.choice([None, 1.5, 3]), rng.randrange(3), rng.randrange(3), rng.choice([{}, {"a": "b"}]), rng.choice([None, [(0, 1)]])
    return t


TAR_ATTRS = ("name", "mode", "uid", "gid", "size", "mtime", "chksum", "type", "linkname", "uname", "gname", "devmajor", "devminor", "offset", "offset_data", "pax_headers", "sparse")
tar_show = lambda t, *leave: [(n, getattr(t, n)) for n in TAR_ATTRS if n not in leave]


def tar_filtered(rng):
    """A member, and what a filter gives for it, for a destination that has no file on the disk"""
    while True:
        t, f, dest = tar_member(rng), rng.choice([tarfile.tar_filter, tarfile.data_filter]), rng.choice(["/no such/dest", "/no such/dest/", "/"])
        try:
            old = tar_show(t)
            r = f(t, dest)
        except tarfile.FilterError as e:
            assert e.tarinfo is t
            continue
        assert old == tar_show(t)
        return t, f, dest, r


def law_tar_filter_keeps(rng):
    t, f, dest, r = tar_filtered(rng)
    if r is not t:
        assert tar_show(r) != tar_show(t)
    b = lambda i: t.mode >> i & 1
    if f is tarfile.tar_filter:
        assert tar_show(r, "name", "mode") == tar_show(t, "name", "mode") and r.mode == (None if t.mode is None else sum(b(i) << i for i in (0, 2, 3, 5, 6, 7, 8)))
        return
    assert tar_show(r, "name", "mode", "linkname", "uid", "gid", "uname", "gname") == tar_show(t, "name", "mode", "linkname", "uid", "gid", "uname", "gname") and r.uid is r.gid is r.uname is r.gname is None
    assert r.linkname == t.linkname or t.type in (b"1", b"2")
    assert t.mode is None or t.type in (b"0", b"\0", b"7", b"S", b"1", b"2", b"5")
    if t.mode is None or t.type in (b"2", b"5"):
        assert r.mode is None
    else:
        assert r.mode == 0o600 | b(6) << 6 | (b(6) & b(3)) << 3 | (b(6) & b(0)) | b(5) << 5 | b(2) << 2


def law_tar_filter_twice(rng):
    """And what the law assumes of normpath"""
    t, f, dest, r = tar_filtered(rng)
    assert f(r, dest) is r
    for p in (t.name, t.linkname, dest):
        q = posixpath.normpath(p)
        assert posixpath.normpath(q) == q and (q[:1] == "/") == (p[:1] == "/")


def tar_name(rng, enc):
    k = rng.choice([1, 5, 98, 99, 100, 101, 102, 155, 156, 157, 200, 255, 256, 257])
    s = [rng.choice("abc" if enc == "ascii" or rng.random() < .97 else "\xe9\xff") for _ in range(k)]
    for i in {rng.randrange(k) for _ in range(rng.randrange(4))} | ({k - 101} if k > 101 and rng.random() < .5 else set()):
        s[i] = "/"
    return "".join(s)


def law_tar_split(rng):
    """The parts join to the name and are short enough, and there is an answer whenever a cut is possible; it is the first one"""
    enc = rng.choice(["ascii", "latin-1", "utf-8"])
    n = tar_name(rng, enc)
    fits = [(n[:i], n[i + 1:]) for i, c in enumerate(n) if c == "/" and len(n[:i].encode(enc)) <= 155 and len(n[i + 1:].encode(enc)) <= 100]
    try:
        r = tarfile.TarInfo()._posix_split_name(n, enc, "strict")
    except ValueError as e:
        assert str(e) == "name is too long" and not fits, n
    else:
        assert r == fits[0] and "/".join(r) == n


def law_tar_header_back(rng):
    """tobuf in the formats ustar and GNU, then frombuf, for a name with room and numbers in range"""
    enc, fmt = rng.choice(["ascii", "latin-1", "utf-8"]), rng.choice([tarfile.USTAR_FORMAT, tarfile.GNU_FORMAT])
    err = rng.choice(["strict", "surrogateescape"])

    def num(d):
        lim = 256 if fmt == tarfile.GNU_FORMAT and rng.random() < .5 else 8
        return rng.choice([0, 1, lim ** (d - 1) - 1, rng.randrange(lim ** (d - 1))] + ([-1, -(256 ** (d - 1))] if lim == 256 else []))
    t = tarfile.TarInfo(tar_name(rng, enc))
    t.type = bytes([rng.choice([0, *b"01234567", 255, rng.randrange(256)])])
    if t.type in (b"S", b"L", b"K") or t.type == b"\0" and t.name.endswith("/"):
        return
    t.mode, t.uid, t.gid, t.size, t.mtime, t.devmajor, t.devminor = rng.choice([0o644, 0o7777, 0o100755, -1, rng.randrange(10**6)]), num(8), num(8), num(12), num(12), num(8), num(8)
    t.linkname = tar_name(rng, enc)[:rng.choice([0, 5, 50])]
    t.uname, t.gname = ("".join(rng.choice("ab" if enc == "ascii" else "a\xe9") for _ in range(rng.choice([0, 1, 16]))) for _ in "ug")
    out = t.name + "/" * (t.isdir() and not t.name.endswith("/"))
    if len(out.encode(enc)) > 100:
        if fmt == tarfile.GNU_FORMAT:
            return
        try:
            if not t._posix_split_name(out, enc, err)[0]:
                return
        except ValueError:
            return
    b = t.tobuf(fmt, enc, err)
    r = tarfile.TarInfo.frombuf(b, enc, err)
    assert len(b) == 512 and (r.name.rstrip("/") == t.name.rstrip("/") if t.isdir() else r.name == t.name)
    dev = t.type in (b"3", b"4")
    want = dict(mode=t.mode & 0o7777, uid=t.uid, gid=t.gid, size=t.size, mtime=t.mtime, type=t.type, linkname=t.linkname, uname=t.uname, gname=t.gname, devmajor=t.devmajor * dev, devminor=t.devminor * dev, offset=0, offset_data=0, pax_headers={}, sparse=None)
    assert all(getattr(r, k) == v and type(getattr(r, k)) is type(v) for k, v in want.items()), (want, vars)


def law_tar_long_back(rng):
    """tobuf in the formats GNU and pax, then fromtarfile, for long names, every type and numbers up to the limit of 4300 digits; the codecs are some that agree with ASCII"""
    enc, fmt = rng.choice(["ascii", "latin-1", "utf-8", "cp1252", "koi8-r", "gbk", "euc-jp"]), rng.choice([tarfile.PAX_FORMAT, tarfile.GNU_FORMAT])
    err, gnu = rng.choice(["strict", "surrogateescape", "replace", "ignore"]), fmt == tarfile.GNU_FORMAT
    code = (enc, err) if gnu else ("utf-8", "strict")

    def ok(s):  # TextOk
        try:
            b = s.encode(*code)
            return "\0" not in s and 0 not in b and (not gnu or b.decode(*code) == s)
        except UnicodeError:
            return False
    more = [c for c in "\xe9\xff\u0416\u3042\u4e00\u20ac\U0001f600\udce9\x01\x7f=" if ok(c)]

    def text(k):
        a = "abc /=\n" + "".join(more) * (rng.random() < .4)
        s = "".join(rng.choice(a) for _ in range(k))
        return s if ok(s) else "a" * k

    def num(d):
        if not gnu:
            return rng.choice([0, 1, 8 ** (d - 1) - 1, 8 ** (d - 1), rng.randrange(8 ** d), 10 ** rng.choice([20, 90, 100, 4299]), 10 ** 4300 - 1, rng.randrange(10 ** rng.randrange(1, 4301))])
        lim = rng.choice([8, 256])
        return rng.choice([0, 1, lim ** (d - 1) - 1, rng.randrange(lim ** (d - 1))] + ([-1, -rng.randrange(256 ** (d - 1)), -(256 ** (d - 1))] if lim == 256 else []))
    t = tarfile.TarInfo(text(rng.choice([0, 1, 5, 98, 99, 100, 101, 102, 155, 256, 511, 512, 513, 2000] + [10 ** 5] * (rng.random() < .01))))
    t.type = bytes([rng.choice([0, *b"01234567", 255, rng.randrange(256)])])
    if t.type in (b"S", b"L", b"K", b"x", b"g", b"X"):
        return
    if t.type != b"5":
        t.name = t.name.rstrip("/")
    full = t.name + "/" * (t.type == b"5" and not t.name.endswith("/"))
    t.mode, t.uid, t.gid, t.size = rng.choice([0o644, 0o7777, 0o100755, -1, rng.randrange(10**6), -(10 ** 5000), 10 ** 5000]), num(8), num(8), abs(num(12)) % (256 ** 11 if gnu else 10 ** 4300)
    t.mtime = num(12) if gnu else rng.choice([0, 8 ** 11 - 1, rng.randrange(8 ** 11)])
    dev = t.type in (b"3", b"4")
    t.devmajor, t.devminor = (num(8) if gnu else rng.randrange(8 ** 7) for _ in "ab")
    t.linkname = text(rng.choice([0, 5, 99, 100, 101, 600]))
    t.uname, t.gname = (text(rng.choice([0, 1, 32, 33, 700])) for _ in "ab")
    if gnu:
        for n in ("uname", "gname"):
            while len(getattr(t, n).encode(*code)) > 32:
                setattr(t, n, getattr(t, n)[:-1][:32])
    if not all(map(ok, (full, t.linkname, t.uname, t.gname))):
        return
    b = t.tobuf(fmt, enc, err)
    tar = tarfile.TarFile.__new__(tarfile.TarFile)
    tar.fileobj, tar.offset, tar.pax_headers, tar.encoding, tar.errors = io.BytesIO(b), 0, {}, enc, err
    try:  # gh-162741: the first 100 bytes of a long name are decoded too
        if gnu:
            for x in (full, t.linkname):
                x.encode(*code)[:100].decode(*code)
    except UnicodeDecodeError:
        try:
            tarfile.TarInfo.fromtarfile(tar)
        except UnicodeDecodeError:
            return
        assert 0
    r = tarfile.TarInfo.fromtarfile(tar)
    data = t.type in (b"0", b"\0", b"7") or t.type not in tarfile.SUPPORTED_TYPES
    assert r.name.rstrip("/") == t.name.rstrip("/") if t.isdir() else r.name == t.name, (r.name, t.name)
    want = dict(mode=t.mode & 0o7777, uid=t.uid, gid=t.gid, size=t.size, mtime=t.mtime, type=t.type, linkname=t.linkname, uname=t.uname, gname=t.gname, devmajor=t.devmajor * dev, devminor=t.devminor * dev, offset=0, offset_data=len(b), sparse=None)
    bad = [k for k, v in want.items() if getattr(r, k) != v or type(getattr(r, k)) is not type(v)]
    assert not bad, (bad, enc, err, fmt, t.type)
    assert not hasattr(r, "_link_target") and not hasattr(r, "_sparse_structs")
    assert (tar.offset, tar.pax_headers) == (len(b) + (t.size + 511) // 512 * 512 * data, {})


def law_tar_records(rng):
    """The records that _create_pax_generic_header writes are read by _proc_pax with the same keys and values: the dictionary of a global header"""
    key = lambda: "".join(rng.choice("ab.\n \0\xe9\u0416") for _ in range(rng.choice([1, 1, 2, 5, 80, 93, 990])))
    d = {key(): "".join(rng.choice("01= \n\0b\xe9\u0416") for _ in range(rng.choice([0, 1, 5, 80, 88, 95, 985, 10000]))) for _ in range(rng.randrange(5))}
    b = tarfile.TarInfo.create_pax_global_header(d)
    tar = tarfile.TarFile.__new__(tarfile.TarFile)
    tar.fileobj, tar.offset, tar.pax_headers, tar.encoding, tar.errors = io.BytesIO(b + tarfile.TarInfo("n").tobuf()), 0, {}, "utf-8", "strict"
    r = tarfile.TarInfo.fromtarfile(tar)
    assert r.name == "n" and list(tar.pax_headers.items()) == list(d.items())


def tarf_archive(rng):
    """An archive in memory, its names, and its bytes: names that repeat, links, long names, pax headers, data; now and then with nothing or something else at its end"""
    f, names, n = io.BytesIO(), [], rng.choice([0, 1, 2, 3, 6])
    # An archive of a global header alone cannot be opened (gh-149578, fixed on main).
    with tarfile.open(fileobj=f, mode="w", format=rng.choice([0, 1, 2]), pax_headers=rng.choice([None, {"a": "b"}]) if n else None) as t:
        for _ in range(n):
            m = tarfile.TarInfo(rng.choice(["a", "b", "a/b", "d", "d/", "d//", "/", "x" * 100, "y" * 90 + "/z", "\xe9"]))
            m.type = rng.choice([b"0", b"0", b"5", b"1", b"2", b"7", b"3"])
            m.linkname = rng.choice(["", "a", "b"])
            data = rng.randbytes(rng.choice([0, 1, 511, 512, 513])) if m.type in b"07" else b""
            m.size = len(data)
            t.addfile(m, io.BytesIO(data))
            names.append(t.members[-1])
    b = f.getvalue()
    end = t.offset - 1024
    return b[:end] + rng.choice([b"", bytes(512), bytes(1024), bytes(9000), b[end:], b"\1" * 512, b"x" * 100]) if names else b


def law_tarf_iter(rng):
    """The steps of __iter__ give each member once, in order, and then the end, with next, _load, getmembers, getnames, getmember and steps of other generators in between"""
    b = tarf_archive(rng)
    open_ = lambda: tarfile.open(fileobj=io.BytesIO(b), mode="r:")
    key = lambda m: (m.offset, m.name, m.type, m.size, m.offset_data)
    whole = [key(m) for m in open_().getmembers()]
    t, others = open_(), []

    def between():
        for _ in range(rng.choice([0, 0, 1, 1, 2, 3])):
            c = rng.randrange(7)
            if c == 0:
                t.next()
            elif c == 1 and rng.random() < .3:
                t._load()
            elif c == 2 and rng.random() < .3:
                t.getmembers()
            elif c == 3 and rng.random() < .3:
                t.getnames()
            elif c == 4 and rng.random() < .3:
                try:
                    t.getmember(rng.choice(["a", "d/", "none"]))
                except KeyError:
                    pass
            elif c == 5:
                others.append(iter(t))
            elif others:
                next(rng.choice(others), None)
    between()
    # As in the law: firstmember is None, or the first member and that is in members
    got, it = [], iter(t)
    for m in it:
        got.append(m)
        between()
    assert [key(m) for m in got] == whole and all(a is b for a, b in zip(got, t.members, strict=True)), (got, whole)
    assert next(it, None) is None


def law_tarf_last(rng):
    """getmember gives the last member with the name, or else with the name without the '/' at its end, or else a KeyError"""
    t = tarfile.open(fileobj=io.BytesIO(tarf_archive(rng)), mode="r:")
    if rng.random() < .3:
        for m in t.members:
            m.name = rng.choice(["d/", "", "q"])
    l, name = list(t.getmembers()), rng.choice(["a", "b", "a/b", "d", "d/", "d//", "/", "", "x" * 100, "none", "none/", "y" * 90 + "/z/"])
    want = [m for m in l if m.name == name] or (name.endswith("/") and [m for m in l if m.name == name.rstrip("/")])
    try:
        got = t.getmember(name)
    except KeyError:
        got = None
    assert got is (want[-1] if want else None) and t.members == l


def tarf_members(rng):
    """Members with their data, of all types and formats that come back by themselves"""
    fmt, l = rng.choice([0, 1, 2]), []
    for _ in range(rng.choice([0, 1, 2, 3, 6])):
        m = tarfile.TarInfo(rng.choice(["a", "b", "a/b", "d", "d/", "/", "x" * 100, "y" * 90 + "/z", "\xe9"] + ["n" * 101, "q" * 600] * (fmt > 0)))
        m.type = rng.choice([b"0", b"0", b"0", b"5", b"1", b"2", b"7", b"3", b"4", b"6", b"Z", b"\0"])
        m.linkname, m.uname, m.gname = rng.choice(["", "a", "b", "l" * 100]), rng.choice(["", "u"]), rng.choice(["", "g" * 32])
        m.uid, m.gid, m.mtime, m.mode = rng.randrange(8 ** 7), rng.randrange(8 ** 7), rng.randrange(8 ** 11), rng.choice([0, 0o644, 0o7777])
        known = m.type in tarfile.SUPPORTED_TYPES and m.type not in tarfile.REGULAR_TYPES
        data = b"" if known else rng.randbytes(rng.choice([0, 1, 511, 512, 513, 1024, 9000]))
        m.size = rng.choice([0, 5]) if known else len(data)
        if m.type != b"\0" or not m.name.endswith("/"):  # that is read as a directory, without its data
            l.append((m, data))
    return fmt, l


def law_tarf_records(rng):
    """Every header stands at a multiple of 512 where the file ended, and a closed archive has the length of whole records, with 1024 to 1024 + 10239 bytes behind the members; also behind other blocks, with any copybufsize and in each mode"""
    fmt, l = tarf_members(rng)
    old = rng.choice([b"", b"", bytes(tarfile.TarInfo("old").tobuf())])
    f = io.BytesIO(old)
    f.seek(0, 2)
    t = tarfile.TarFile(fileobj=f, mode="w", format=fmt, copybufsize=rng.choice([None, 0, 1, 7, 512, 10 ** 6]))
    t.mode = rng.choice("wax")
    for m, d in l:
        n = len(f.getvalue())
        assert t.offset == n and n % 512 == 0
        if m.isreg() and not d and rng.random() < .5:
            t.addfile(m)
        else:
            m.size = len(d) if m.isreg() else rng.choice([m.size, len(d)])
            t.addfile(m, io.BytesIO(d.ljust(m.size, b"y") + b"more"))
    n = len(f.getvalue())
    assert t.offset == n and n % 512 == 0
    t.close()
    b = f.getvalue()
    assert len(b) % 10240 == 0 and n + 1024 <= len(b) < n + 1024 + 10240 and not any(b[n:])


def law_tarf_back(rng):
    """The members that addfile writes are read back in the same order, each as it is read by itself but for its offsets, and with the same data"""
    fmt, l = tarf_members(rng)
    f = io.BytesIO()
    t = tarfile.TarFile(fileobj=f, mode="w", format=fmt)
    want, o = [], 0
    for m, d in l:
        t.addfile(m, io.BytesIO(d) if d else None)
        b = m.tobuf(fmt, t.encoding, t.errors)
        one = tarfile.TarFile.__new__(tarfile.TarFile)
        one.fileobj, one.offset, one.pax_headers, one.encoding, one.errors = io.BytesIO(b), 0, {}, t.encoding, t.errors
        n = tarfile.TarInfo.fromtarfile(one)
        assert one.offset == len(b) + (len(d) + 511) // 512 * 512 and one.pax_headers == {}
        n.offset, n.offset_data = o, o + n.offset_data
        o += one.offset
        want.append((n, d))
    t.close()
    b = f.getvalue()
    r = tarfile.TarFile(fileobj=io.BytesIO(b))
    got = r.getmembers()
    names = ("name", "mode", "uid", "gid", "size", "mtime", "chksum", "type", "linkname", "uname", "gname", "devmajor", "devminor", "offset", "offset_data", "pax_headers", "sparse")
    assert len(got) == len(want)
    for g, (n, d), (m, _) in zip(got, want, l):
        assert all(getattr(g, k) == getattr(n, k) for k in names), (g.get_info(), n.get_info())
        assert b[g.offset_data:g.offset_data + len(d)] == d
        assert (g.name, g.linkname, g.size, g.mtime) == (m.name.rstrip("/") or m.name, m.linkname, m.size, m.mtime) or g.name.rstrip("/") == m.name.rstrip("/")
        if g.isreg() or g.type not in tarfile.SUPPORTED_TYPES:
            assert r.extractfile(g).read() == d


def law_tarf_tree(rng):
    """add of a tree of plain files and directories and then extractall into an empty directory give the same tree: names, data, times and, if the mode lets it, modes; data_filter takes some bits of the mode away"""
    names = ["a", "b.txt", "\xe9", " ", "x" * 60, "-", "n\nl", ".h"]
    with tempfile.TemporaryDirectory() as top:
        src, dst, arc = (os.path.join(top, x) for x in ("src", "dst", "arc"))

        def make(p, deep):
            os.mkdir(p)
            for n in rng.sample(names, rng.choice([0, 1, 2, 3])):
                q = os.path.join(p, n)
                if deep and rng.random() < .5:
                    make(q, deep - 1)
                else:
                    with open(q, "wb") as f:
                        f.write(rng.randbytes(rng.choice([0, 1, 511, 512, 513, 20000])))
                    os.chmod(q, rng.choice([0o644, 0o600, 0o755, 0o400, 0o444]))
                    os.utime(q, (rng.randrange(2 ** 31),) * 2)
            os.chmod(p, rng.choice([0o755, 0o700, 0o555]))
            os.utime(p, (rng.randrange(2 ** 31),) * 2)

        def tree(p, data):
            st = os.lstat(p)
            r = {"": (stat.S_IFMT(st.st_mode), None if data and stat.S_ISDIR(st.st_mode) else st.st_mode, int(st.st_mtime), None if os.path.isdir(p) else open(p, "rb").read())}
            if os.path.isdir(p):
                for n in os.listdir(p):
                    r |= {n + "/" + k: v for k, v in tree(os.path.join(p, n), data).items()}
            return r

        def loose(p):
            os.chmod(p, 0o700)
            for n in os.listdir(p):
                if os.path.isdir(os.path.join(p, n)):
                    loose(os.path.join(p, n))
        make(src, 3)
        try:
            data = rng.random() < .5
            fmt, alone = rng.choice([0, 1, 2]), True
            for k in tree(src, False):  # USTAR has no place for some names; the law is for members that can be written
                try:
                    m = tarfile.TarInfo("t/" + k.rstrip("/"))
                    m.type = b"5" if os.path.isdir(os.path.join(src, k)) else b"0"
                    m.tobuf(fmt)
                except ValueError:
                    alone = False
            t = tarfile.open(arc, "w", format=fmt)
            try:
                t.add(src, "t")
            except ValueError:
                assert not alone
                return
            finally:
                t.close()
            assert alone
            os.mkdir(dst)
            with tarfile.open(arc) as t:
                t.extractall(dst, filter="data" if data else "fully_trusted")
            assert os.listdir(dst) == ["t"]
            want, got = tree(src, data), tree(os.path.join(dst, "t"), data)
            if data:  # data_filter: no write for others, u+rw, and no x for anybody unless the owner has it; None for a directory
                want = {k: v if v[1] is None else (v[0], v[1] & ~0o022 | 0o600 if v[1] & 0o100 else (v[1] & ~0o133 | 0o600), *v[2:]) for k, v in want.items()}
            assert got == want, (got, want)
        finally:
            loose(src)
            if os.path.isdir(os.path.join(dst, "t")):
                loose(os.path.join(dst, "t"))


def law_mb_partial(rng):
    """A _PartialFile of the bytes a to e of a file is like a BytesIO of them, whatever else moves the file in between."""
    d = bytes(rng.choice(b"ab\n\n\r\x00\xff") for _ in range(rng.choice([0, 1, 5, 20])))
    a = rng.randint(0, len(d))
    e = rng.randint(a, len(d))
    f = io.BytesIO(d)
    p, b = mailbox._PartialFile(f, a, e), io.BytesIO(d[a:e])
    for _ in range(rng.randint(1, 8)):
        f.seek(rng.randint(0, len(d) + 2))
        k = rng.choice(["read", "read1", "readline", "tell", "seek", "readlines", "iter"])
        n = rng.choice([None, -1, 0, 1, 2, 5, 30])
        if k in ("read", "read1", "readline"):
            x, y = getattr(p, k)(n), getattr(b, k)(-1 if n is None else n)
        elif k == "tell":
            x, y = p.tell(), b.tell()
        elif k == "seek":
            w = rng.choice([0, 1, 2])
            to = rng.choice([0, 1, 3, e - a, e - a + 2])
            o = to - [0, b.tell(), e - a][w]
            p.seek(o, w)
            b.seek(o, w)
            x, y = p.tell(), b.tell()
        elif k == "readlines":
            h = rng.choice([None, 1, 2, 5, 30])
            x, y = p.readlines(h), b.readlines(h)
        else:
            x, y = list(p), list(b)
        assert x == y, (d, a, e, k, n, x, y)
        assert p.tell() == b.tell(), (d, a, e, k, n)


MB_KINDS = [mailbox.MaildirMessage, mailbox.mboxMessage, mailbox.MMDFMessage, mailbox.MHMessage, mailbox.BabylMessage]


def mb_says(m):
    """What a message says about the flags that its format has"""
    if isinstance(m, mailbox.MaildirMessage):
        f = m.get_flags()
        return {"seen": "S" in f, "old": m.get_subdir() == "cur", "answered": "R" in f, "flagged": "F" in f, "deleted": "T" in f, "passed": "P" in f}
    if isinstance(m, mailbox._mboxMMDFMessage):
        f = m.get_flags()
        return {"seen": "R" in f, "old": "O" in f, "answered": "A" in f, "flagged": "F" in f, "deleted": "D" in f}
    if isinstance(m, mailbox.MHMessage):
        s = m.get_sequences()
        return {"seen": "unseen" not in s, "answered": "replied" in s, "flagged": "flagged" in s}
    s = m.get_labels()
    return {"seen": "unseen" not in s, "answered": "answered" in s, "deleted": "deleted" in s, "passed": "forwarded" in s or "resent" in s}


def law_mb_convert(rng):
    """A message made from a message of another class says the same about each flag that both formats have. A new mbox or MMDF message of one that is none: only if that has no header Status or X-Status."""
    c, k = rng.choice(MB_KINDS), rng.choice(MB_KINDS)
    names = ["Subject", "To"] + ["Status", "x-status", "STATUS", "X-Status"] * (not issubclass(k, mailbox._mboxMMDFMessage) or issubclass(c, mailbox._mboxMMDFMessage))
    text = lambda: "".join(rng.choice("RODFASTPxZ") for _ in range(rng.choice([0, 1, 3, 6])))
    m = c("".join("%s: %s\n" % (rng.choice(names), text()) for _ in range(rng.randrange(4))) + "\nbody\n")
    if c is mailbox.MaildirMessage:
        m.set_subdir(rng.choice(["new", "cur"]))
        m.set_info(rng.choice(["", "2,", "2," + text(), "2," + text(), "1,FS"]))
        m.set_date(rng.choice([0, 1.5, 10 ** 9]))
    elif issubclass(c, mailbox._mboxMMDFMessage):
        if rng.random() < .8:
            m.set_flags(text())
        m.set_from(rng.choice(["me", "", "me Thu Jan  1 00:00:05 1970"]), rng.choice([None, True]))
    else:
        l = [rng.choice(["unseen", "replied", "flagged", "answered", "deleted", "forwarded", "resent", "x"]) for _ in range(rng.randrange(5))]
        m.set_sequences(l) if c is mailbox.MHMessage else m.set_labels(l)
    before = mb_says(m)
    after = mb_says(k(m))
    assert mb_says(m) == before
    assert all(before[f] == after[f] for f in before.keys() & after.keys()), (c, k, m.as_string(), before, after)


def mb_dir():
    import os, tempfile
    base = os.path.expanduser("~/pf/tmp/mbdom")
    os.makedirs(base, exist_ok=True)
    return tempfile.mkdtemp(dir=base)


def mb_text(rng):
    """Bytes with lines that begin with From, ^A lines, empty lines, CR and no line end at the end"""
    return b"".join(rng.choice([b"From x\n", b"From \n", b"From:\n", b">From y\n", b"\n", b"\n\n", b"A: b\n", b"body", b"\r\n", b"\r", b"\xff\n", b"From", b" ", b"\x01\x01\x01\x01", b"\x1f"]) for _ in range(rng.randrange(7)))


def law_mb_keep(rng):
    """After any calls of add, []=, remove, discard and flush, an mbox or MMDF, and a new one for the same file, hold what a dict holds: keys, len, in, get_bytes with and without the From line, get_file, get_message. The From line is the first line of the bytes, or MAILER-DAEMON and the time; every other line that begins with "From " has a > in front. Hypotheses on a message: what follows a first line "From ..." does not begin with "From "; for MMDF no line is ^A^A^A^A."""
    import os, shutil, time
    d = mb_dir()
    old = mailbox.time
    class Clock:
        def __getattr__(self, n): return getattr(old and time, n)
        @staticmethod
        def asctime(*a): return "now"
    mailbox.time = Clock()
    try:
        path = os.path.join(d, "box")
        c = rng.choice([mailbox.mbox, mailbox.MMDF])
        def message():
            while True:
                b = mb_text(rng)
                first, nl, rest = b.partition(b"\n") if b.startswith(b"From ") else (b"From MAILER-DAEMON now", b"\n", b)
                if rest.startswith(b"From "):
                    continue
                rest = b"\n".join(l if i == 0 or not l.startswith(b"From ") else b">" + l for i, l in enumerate(rest.split(b"\n")))
                if c is mailbox.mbox and not rest.endswith(b"\n"):
                    rest += b"\n"
                if c is mailbox.MMDF and b"\x01\x01\x01\x01\n" in [l + b"\n" for l in rest.split(b"\n")]:
                    continue
                give = b
                if rng.random() < .3 and not any(x > 127 for x in b):
                    give = b.decode()
                return give, first + b"\n" + rest
        box, want, nxt = c(path), {}, 0
        def check(box, want):
            assert list(box.keys()) == list(want) and len(box) == len(want)
            for k in range(8):
                assert (k in box) == (k in want)
            for k, x in want.items():
                first, _, rest = x.partition(b"\n")
                assert box.get_bytes(k, from_=True) == x, (box.get_bytes(k, from_=True), x)
                assert box.get_bytes(k) == rest == box.get_file(k).read()
                if not first.isascii():  # not part of the law: mb-mbox says that this line is decoded as ASCII
                    try:
                        box.get_message(k)
                    except UnicodeDecodeError:
                        continue
                    assert False, first
                m = box.get_message(k)
                assert m.get_unixfrom() == first.decode() and m.get_from() == first.decode()[5:] and type(m) is (mailbox.mboxMessage if c is mailbox.mbox else mailbox.MMDFMessage)
                assert m.items() == mailbox.mboxMessage(rest).items() and m.get_payload() == mailbox.mboxMessage(rest).get_payload()
                assert box.get_string(k) == email.message_from_bytes(rest).as_string()
        import email
        for _ in range(rng.randrange(9)):
            o, k = rng.choice(["add", "add", "add", "set", "remove", "discard", "flush", "check"]), rng.randrange(5)
            if o == "add":
                m, x = message()
                assert box.add(m) == nxt
                want[nxt] = x; nxt += 1
            elif o == "discard":
                box.discard(k); want.pop(k, None)
            elif o == "flush":
                box.flush()
            elif o == "check":
                check(box, want)
            else:
                m, x = message()
                try:
                    box.__setitem__(k, m) if o == "set" else box.remove(k)
                except KeyError as e:
                    assert k not in want and e.args == ("No message with key: %d" % k,)
                else:
                    assert k in want
                    if o == "set": want[k] = x
                    else: del want[k]
        check(box, want)
        box.flush()
        new = c(path, create=False)
        check(new, dict(enumerate(want.values())))
        new.close(); box.close()
    finally:
        mailbox.time = old
        shutil.rmtree(d)


def law_mb_atom(rng):
    """If a step of a flush raises, the file under the path is the old one as it was, or the complete new one; if none raises, it is the new one. The step is any call that flush makes of the file or of os."""
    import os, shutil
    d = mb_dir()
    keep = mailbox.os, mailbox._create_temporary, mailbox._sync_flush
    try:
        path = os.path.join(d, "box")
        c = rng.choice([mailbox.mbox, mailbox.MMDF, mailbox.Babyl])
        box = c(path)
        for _ in range(rng.randrange(1, 4)):
            box.add(b"A: b\n\n" + b"x" * rng.choice([0, 1, 5000]) + b"\n")
        box.flush()
        old = open(path, "rb").read()
        box.remove(0)
        after = [box.get_bytes(k) for k in box.keys()]
        left, err = [rng.randrange(60)], rng.choice([OSError(5, "x"), KeyboardInterrupt(), AttributeError("x")])
        def step():
            left[0] -= 1
            if left[0] == -1:
                raise err
        class File:
            def __init__(self, f): self.f = f
            def __getattr__(self, n):
                a = getattr(self.f, n)
                if not callable(a): return a
                def call(*args):
                    step(); return a(*args)
                return call
        class Os:
            def __getattr__(self, n):
                a = getattr(os, n)
                if not callable(a) or n in ("fspath",): return a
                def call(*args):
                    step(); return a(*args)
                return call
        box._file = File(box._file)
        mailbox.os = Os()
        make = keep[1]
        mailbox._create_temporary = lambda p: (step(), File(make(p)))[1]
        raised = False
        try:
            box.flush()
        except type(err):
            raised = True
        finally:
            mailbox.os, mailbox._create_temporary, _ = keep
        now = open(path, "rb").read()
        if now == old:
            assert raised
        else:
            new = c(path)
            assert [new.get_bytes(k) for k in new.keys()] == after
            new.close()
        try: box._file.close()
        except BaseException: pass
    finally:
        mailbox.os, mailbox._create_temporary, _ = keep
        shutil.rmtree(d)


def law_mb_mangle(rng):
    """_dump_message with mangling: the lines are the same, but each one after the first that begins with "From " has a > in front"""
    b = mb_text(rng)
    out = io.BytesIO()
    mailbox.Mailbox("x")._dump_message(b, out, True)
    a, r = out.getvalue().split(b"\n"), b.split(b"\n")
    assert a == r[:1] + [b">" + l if l.startswith(b"From ") else l for l in r[1:]]


def law_mb_babyl_keep(rng):
    """After any calls of add, []=, remove, discard and flush with bytes, and a flush, a new Babyl mailbox shows the bytes that a dict holds, in their order, without labels. Hypotheses: no line ^_ or ^_^L; if there is an empty line behind another, the bytes do not begin with one and no line before it is *** EOOH ***."""
    import os, shutil
    d = mb_dir()
    try:
        path = os.path.join(d, "box")
        box, want, nxt = mailbox.Babyl(path), {}, 0
        def message():
            while True:
                b = b"".join(rng.choice([b"\n", b"\n\n", b"A: b\n", b"*** EOOH ***\n", b"\x1f\n", b"\x1f\x0c\n", b"\x1f", b"\x0c\n", b"x", b"\r\n", b"1,, a,\n", b"\xff"]) for _ in range(rng.randrange(8)))
                ls = b.split(b"\n")
                if b"\x1f" in ls or b"\x1f\x0c" in ls:
                    continue
                k = b.find(b"\n\n")
                if k >= 0 and (b[:1] == b"\n" or b"*** EOOH ***" in b[:k].split(b"\n")):
                    continue
                return b
        for _ in range(rng.randrange(9)):
            o, k = rng.choice(["add", "add", "add", "set", "remove", "discard", "flush"]), rng.randrange(5)
            if o == "add":
                m = message()
                assert box.add(m if m.isascii() is False or rng.random() < .7 else m.decode()) == nxt
                want[nxt] = m; nxt += 1
            elif o == "discard":
                box.discard(k); want.pop(k, None)
            elif o == "flush":
                box.flush()
            else:
                m = message()
                try:
                    box.__setitem__(k, m) if o == "set" else box.remove(k)
                except KeyError as e:
                    assert k not in want and e.args == ("No message with key: %d" % k,)
                else:
                    assert k in want
                    if o == "set": want[k] = m
                    else: del want[k]
            if rng.random() < .3:
                assert [(k, box.get_bytes(k)) for k in box.keys()] == list(want.items())
        box.flush(); box.close()
        new = mailbox.Babyl(path, create=False)
        assert new.keys() == list(range(len(want))) and len(new) == len(want) and not any(new._labels.values())
        for k, b in enumerate(want.values()):
            assert new.get_bytes(k) == new.get_file(k).read() == b, (new.get_bytes(k), b)
            i = b.find(b"\n\n")
            m, h = new.get_message(k), email.message_from_bytes(b)
            assert m.items() == h.items() and m.get_payload() == h.get_payload() and m.get_visible().items() == (email.message_from_bytes(b[:i + 1]).items() if i >= 0 else [])
        new.close()
    finally:
        shutil.rmtree(d)


def law_mb_babyl_label(rng):
    """The labels of a message are, after a new mailbox has read them, the same as bytes, the special ones first. Hypotheses: str, not empty, no comma, no white space at the ends"""
    import os, shutil
    d = mb_dir()
    try:
        path = os.path.join(d, "box")
        box, want = mailbox.Babyl(path), []
        for _ in range(rng.randrange(1, 4)):
            m = mailbox.BabylMessage(b"A: b\n\nx\n")
            l = [rng.choice(["unseen", "deleted", "filed", "answered", "forwarded", "edited", "resent", "a", "a b", "\xe9", "1", ";", "Unseen", "a\tb", "\x1f"]) for _ in range(rng.randrange(6))]
            m.set_labels(l)
            box.add(m)
            sp = ["unseen", "deleted", "filed", "answered", "forwarded", "edited", "resent"]
            want.append([x.encode() for x in l if x in sp] + [x.encode() for x in l if x not in sp])
        box.flush(); box.close()
        new = mailbox.Babyl(path)
        assert [new[k].get_labels() for k in new.keys()] == want
        new.close()
    finally:
        shutil.rmtree(d)


def md_name(rng):
    return "".join(rng.choice("ab.:,2S\n\u00e9 \\") for _ in range(rng.randrange(1, 5)))
def md_fill(rng, d, n=5):
    """Files, hidden files and directories in new and cur, made by hand."""
    for sub in ("new", "cur"):
        for _ in range(rng.randrange(n)):
            p = os.path.join(d, sub, md_name(rng))
            if os.path.lexists(p) or os.path.basename(p) in (".", ".."):
                continue
            if rng.random() < .2:
                os.mkdir(p)
            else:
                with open(p, "wb") as f:
                    f.write(bytes(rng.choice(b"a\r\n:") for _ in range(rng.randrange(6))))
def law_md_keys(rng):
    """The keys of a Maildir are the names in cur and new, without those with a dot in front and directories, up to the first colon; get_bytes gives the bytes of the file, of several the last one listed, new after cur."""
    d = mb_dir()
    try:
        path = os.path.join(d, "box")
        box = mailbox.Maildir(path)
        for turn in range(rng.randrange(1, 4)):
            md_fill(rng, path)
            want = {}
            for sub in ("cur", "new"):
                for e in os.listdir(os.path.join(path, sub)):
                    p = os.path.join(path, sub, e)
                    if e[0] != "." and not os.path.isdir(p):
                        want[e.partition(":")[0]] = open(p, "rb").read().replace(os.linesep.encode(), b"\n")
            if rng.random() < .5:
                box = mailbox.Maildir(path)
            assert len(box) == len(want)
            keys = list(box.iterkeys())
            assert len(keys) == len(want) and set(keys) == set(want), (keys, want)
            for k in list(want) + [md_name(rng)]:
                assert (k in box) == (k in want)
                if k in want:
                    assert box.get_bytes(k) == want[k], k
                else:
                    try:
                        box.get_bytes(k)
                    except KeyError as e:
                        assert e.args == ("No message with key: " + k,)
                    else:
                        assert False
            if want and rng.random() < .5:
                box.remove(rng.choice(list(want)))
    finally:
        shutil.rmtree(d)
def law_md_clean(rng):
    """clean removes the files of tmp that were last read more than 36 hours ago, and nothing else."""
    d = mb_dir()
    try:
        path = os.path.join(d, "box")
        box = mailbox.Maildir(path)
        md_fill(rng, path)
        now = time.time()
        old = set()
        for i in range(rng.randrange(5)):
            sub = rng.choice(["tmp", "tmp", "tmp", "new", "cur"])
            p = os.path.join(path, sub, "." * rng.randrange(2) + "x%d" % i)
            open(p, "wb").close()
            age = rng.choice([0, 3600, 129600 - 60, 129600 + 60, 10**6, -10**6])
            os.utime(p, (now - age, now - rng.choice([0, 10**6])))
            if sub == "tmp" and age > 129600:
                old.add(p)
        def all_():
            return {os.path.join(r, x) for r, ds, fs in os.walk(path) for x in ds + fs}
        before = all_()
        assert box.clean() is None
        assert all_() == before - old
    finally:
        shutil.rmtree(d)
def law_md_info(rng):
    """get_info after set_info, get_flags after set_flags and add_flag"""
    d = mb_dir()
    try:
        path = os.path.join(d, "box")
        box = mailbox.Maildir(path)
        md_fill(rng, path)
        box.add(b"a\n")
        for _ in range(6):
            k = rng.choice(list(box.keys()))
            t = "".join(rng.choice("SFTab2,:.\u00e9") for _ in range(rng.randrange(4)))
            how = rng.randrange(3)
            if how == 0:
                try:
                    box.set_info(k, t)
                except OSError:  # the law is for a call that returns: a file ":x" cannot become ""
                    continue
                assert box.get_info(k) == t.split(":")[-1]
            else:
                t = t.replace(":", "")
                was = box.get_flags(k) if how == 2 else ""
                try:
                    (box.set_flags if how == 1 else box.add_flag)(k, t)
                except OSError:
                    continue
                assert box.get_flags(k) == "".join(sorted(set(was + t)))
            if rng.random() < .3:
                box = mailbox.Maildir(path)
    finally:
        shutil.rmtree(d)
def mh_fill(rng, box):
    """messages under random numbers, and other files; the bytes by key"""
    keys = rng.sample([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 30, 99, 100, 1000, 2**31, 10**20], rng.randrange(8))
    for k in keys:
        with open(os.path.join(box._path, str(k)), "wb") as f:
            f.write(b"n: %d\n\nb\n" % k)
    for n in rng.sample([".x", "a1", "-1", "1.txt", " 2"], rng.randrange(3)):
        with open(os.path.join(box._path, n), "wb") as f:
            f.write(b"other")
    return keys
def mh_seqs(rng, keys):
    """different names in ASCII without a colon and an end of a line; keys with and without a message, in any order, also twice"""
    names = {"".join(rng.choice("ab -_1\t#\x0b\x0c\x1c") for _ in range(rng.randrange(4))) for _ in range(rng.randrange(5))} | set(rng.sample(["unseen", "cur"], rng.randrange(3)))
    names = list(names)
    rng.shuffle(names)
    pool = keys + [0, 1, 2, 3, 4, 5, 13, 10**20 + 1]
    return {n: [rng.choice(pool) for _ in range(rng.randrange(7))] for n in names}
def mh_shown(d, keys):
    r = {n: sorted(set(l) & set(keys)) for n, l in d.items()}
    return [(n, l) for n, l in r.items() if l]
def law_mh_seq(rng):
    """get_sequences gives back what set_sequences was given: sorted, each key once, only keys with a message"""
    d = mb_dir()
    try:
        box = mailbox.MH(os.path.join(d, "box"))
        keys = mh_fill(rng, box)
        if rng.random() < .3:
            os.remove(os.path.join(box._path, ".mh_sequences"))
        for _ in range(3):
            q = mh_seqs(rng, keys)
            box.set_sequences(q)
            assert list(box.get_sequences().items()) == mh_shown(q, keys)
            assert sorted(box.keys()) == sorted(keys)
    finally:
        shutil.rmtree(d)
def law_mh_pack(rng):
    """after pack the i-th message has the key i; the sequences name the same messages; the other files stay"""
    d = mb_dir()
    try:
        box = mailbox.MH(os.path.join(d, "box"))
        keys = mh_fill(rng, box)
        q = mh_seqs(rng, keys)
        if rng.random() < .2:
            os.remove(os.path.join(box._path, ".mh_sequences"))
            q = {}
        else:
            box.set_sequences(q)
        def rest():
            return {n: open(os.path.join(box._path, n), "rb").read() for n in os.listdir(box._path) if not n.isdigit() and n != ".mh_sequences"}
        was = rest()
        old = {k: box.get_bytes(k) for k in keys}
        box.pack()
        rank = {k: sum(j <= k for j in keys) for k in keys}
        assert box.keys() == list(range(1, len(keys) + 1)) and box._next_key == len(keys) + 1
        assert all(box.get_bytes(rank[k]) == old[k] for k in keys)
        assert list(box.get_sequences().items()) == [(n, [rank[k] for k in l]) for n, l in mh_shown(q, keys)]
        assert rest() == was
    finally:
        shutil.rmtree(d)
LAWS = {"mh-seq": (law_mh_seq, .5), "mh-pack": (law_mh_pack, .5), "md-keys": (law_md_keys, .5), "md-clean": (law_md_clean, .5), "md-info": (law_md_info, .5), "mb-mangle": (law_mb_mangle, 1), "mb-babyl-keep": (law_mb_babyl_keep, .5), "mb-babyl-label": (law_mb_babyl_label, .5), "mb-keep": (law_mb_keep, .5), "mb-atom": (law_mb_atom, .3), "mb-partial": (law_mb_partial, 1), "mb-convert": (law_mb_convert, 1), "tarf-records": (law_tarf_records, 1), "tarf-back": (law_tarf_back, 1), "tarf-tree": (law_tarf_tree, .5), "tarf-iter": (law_tarf_iter, 1), "tarf-last": (law_tarf_last, 1), "tar-long-back": (law_tar_long_back, 1), "tar-records": (law_tar_records, 1), "tar-split": (law_tar_split, 1), "tar-header-back": (law_tar_header_back, 1), "tar-filter-keeps": (law_tar_filter_keeps, 1), "tar-filter-twice": (law_tar_filter_twice, 1), "tar-number": (law_tar_number, 1), "tar-field": (law_tar_field, 1), "tar-copy": (law_tar_copy, 1), "tar-safe-read": (law_tar_safe_read, .1), "tar-infile": (law_tar_infile, 1), "tar-stream-read": (law_tar_stream_read, 1), "tar-stream-write": (law_tar_stream_write, 1), "tar-stream-gz": (law_tar_stream_gz, 1),
        "zp-tree": (law_zp_tree, 1), "gz-round": (law_gz_round, 1), "gz-one-shot": (law_gz_one_shot, 1), "gz-refuse": (law_gz_refuse, 1), "gz-back": (law_gz_back, 1), "gz-pieces": (law_gz_pieces, 1), "gz-inverts": (law_gz_inverts, 1), "zm-round": (law_zm_round, 1), "zm-append": (law_zm_append, 1), "zm-members": (law_zm_members, 1), "zm-one-writer": (law_zm_one_writer, 1), "zf-stream": (law_zf_stream, 1), "zf-stream-more": (law_zf_stream_more, .3), "zf-shared": (law_zf_shared, 1), "zf-found": (law_zf_found, 1), "zf-found64": (law_zf_found64, 1), "zf-name": (law_zf_name, 1), "zf-date": (law_zf_date, 1), "zf-crypt": (law_zf_crypt, 1), "zf-lzma": (law_zf_lzma, .2),
        "et-iter": (law_et_iter, 1), "et-escape": (law_et_escape, 1), "et-round-trip": (law_et_round_trip, 1), "et-list": (law_et_list, 1), "et-build": (law_et_build, 1), "et-refuse": (law_et_refuse, 1), "et-find": (law_et_find, 1), "et-indent": (law_et_indent, 1), "et-canon": (law_et_canon, 1), "et-pull": (law_et_pull, 1), "et-twins": (law_et_twins, 1),
        "lf-path": (law_lf_path, 1), "lf-full": (law_lf_full, 1), "lf-incremental": (law_lf_incremental, 1),
        "lh-rotation": (law_lh_rotation, 1), "lh-rollover-utc": (law_lh_rollover_utc, 1), "lh-rollover-local": (law_lh_rollover_local, 1), "lh-delete": (law_lh_delete, 1), "lh-retry": (law_lh_retry, 1), "lh-memory": (law_lh_memory, 1), "lh-stop": (law_lh_stop, 1),
        "lg-tree": (law_lg_tree, 1), "lg-cache": (law_lg_cache, 1), "lg-reach": (law_lg_reach, 1), "lg-locks": (law_lg_locks, 1), "lg-subtree": (law_lg_subtree, 1), "lg-last-record": (law_lg_last_record, 1), "lg-level-names": (law_lg_level_names, 1),
        "lg-dollar-valid": (law_lg_dollar_valid, 1), "lg-percent-valid": (law_lg_percent_valid, 1),
        "op-grammar": (law_op_grammar, 1), "op-abbrev": (law_op_abbrev, 1), "op-write": (law_op_write, 1), "pl-mkdir": (law_mkdir, .5), "pl-text": (law_pl_text, 1), "pl-posix": (law_pl_posix, 1), "pl-uri": (law_pl_uri, 1), "pl-order": (law_pl_order, 1), "pl-relative": (law_pl_relative, 1), "pl-walk": (law_pl_walk, 1), "pl-join": (law_pl_join, 1), "pl-run": (law_pl_run, 1), "sh-copy": (law_sh_copy, .5), "sh-tree": (law_sh_tree, .5), "sh-rmtree": (law_sh_rmtree, .5), "sh-move": (law_sh_move, .5), "pprint-eval": (law_pformat, 1), "hp-pieces-plain": (law_html_pieces, 1), "hp-accounted": (law_html_accounted, 1), "wv-round-trip": (law_wave, 1), "lc-undo": (law_locale, 1),
        "cm-columnize": (law_columnize, 1), "za-first-line": (law_shebang, 1), "tb-limit": (law_limit, 1), "tb-repeated-lines": (law_repeat, 1), "tb-widths": (law_carets, 1), "fc-phase1": (law_common, 1), "fc-files": (law_cmp, .2), "ws": (law_weakset, 1), "tf-rollover": (law_rollover, 1), "tf-tries": (law_tries, 1)}

if __name__ == "__main__":
    lawtest.main(LAWS)
