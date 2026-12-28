"""Differential test: the mailboxes in one file of Lib/mailbox.py (_singlefileMailbox, _mboxMMDF, mbox, MMDF, Babyl), against lean/PyLean/TextLibs/Mb/Single.lean.

The classes run as they are. Every call of a file, os, fcntl, time, socket, the parser and the generator of email, and of an object that is added is a step. When a case is made, the steps act on files in memory, so that what is written is read again; now and then one raises, or reads less.
A mailbox is made on a file with some content, or on none, and up to nine of its methods are called. After each come its outcome and all attributes of the mailbox, and at the end the list of the steps with their arguments.
The class `sc` is `_singlefileMailbox` with hooks, `_generate_toc` and `_install_message` that are steps too. `linesep` of the module is replaced by b"\\n" or b"\\r\\n". The set of get_labels gives its items in sorted order, for which the model has any order.

Usage: python3 difftest/textlibs_mbsf.py --cases 20000 --seed 1
"""

import builtins
import email.message
import errno
import io
import mailbox as M
import random
from types import SimpleNamespace as NS

import common
import textlibs_mbbox as X
import textlibs_mbmsg as Y
from textlibs_mbfile import S, T, U, err, oi, outcome, step
import textlibs_mbfile as F
import textlibs_zipfile as G

FS = NS(files={}, n=0)
ANY = ("OSError", "ValueError", "KeyboardInterrupt")
OSE = F.OSE
IO = ("OSError", "ValueError", "KeyboardInterrupt")


class Natural(Exception):
    """What a file system would raise"""


def enoent(p):
    if p not in FS.files:
        raise Natural("FileNotFoundError", "[ENOENT]")


def new(name, args=(), ints=(), make=lambda: {}, raises=("ValueError",)):
    if len(S.log) > 900:
        raise SystemExit("too many steps")
    S.log.append([name, [T(a) for a in args], list(ints)])
    try:
        o = make() if S.rng.random() >= S.p else {"raise": [S.rng.choice(raises), "[" + S.rng.choice(F.ERR) + "]"]}
    except Natural as e:
        o = {"raise": list(e.args)}
    S.out.append(o)
    if "raise" in o:
        raise getattr(builtins, o["raise"][0])(o["raise"][1])
    return o


class File:
    def __init__(self, k, name):
        self.k, self.name, self.d, self.pos, self.shut = k, name, FS.files.get(name), 0, False

    def do(self, n, args, ints, go):
        def make():
            if self.shut and n != "close":
                raise Natural("ValueError", "I/O operation on closed file")
            return go()
        return err(lambda: step(n, [chr(self.k), *args], ints, make=make, raises=IO))

    def seek(self, *a):
        off, w = a[0], a[1] if len(a) > 1 else None

        def go():
            if off < 0:
                raise Natural("ValueError", "negative seek value")
            self.pos = off + (len(self.d) if w == 2 else 0)
        self.do("seek", [], [*oi(off), *oi(w)], go)
    tell = lambda s: s.do("tell", [], [], lambda: s.pos if S.rng.random() > S.odd else S.rng.randrange(60))

    def take(self, n):
        b = bytes(self.d[self.pos:self.pos + n]) if n >= 0 else bytes(self.d[self.pos:])
        b = b[:S.rng.randrange(9)] if S.rng.random() < S.odd else b
        self.pos += len(b)
        return list(b)

    def line(self):
        i = self.d.find(b"\n", self.pos)
        return self.take((i + 1 if i >= 0 else max(len(self.d), self.pos)) - self.pos)
    read = lambda s, n: bytes(s.do("read", [], [n], lambda: s.take(n)))
    readline = lambda s: bytes(s.do("readline", [], [], s.line))

    def write(self, b):
        def go():
            self.d.extend(bytes(max(0, self.pos - len(self.d))))
            self.d[self.pos:self.pos + len(b)] = b
            self.pos += len(b)
        self.do("write", [b.decode("latin-1")], [], go)

    def truncate(self, n):
        def go():
            del self.d[n:]
        self.do("truncate", [], [n], go)
    flush = lambda s: s.do("flush", [], [], lambda: None)
    fileno = lambda s: s.do("fileno", [], [], lambda: 9)
    close = lambda s: s.do("close", [], [], lambda: setattr(s, "shut", True))


def open_(p, m):
    def go():
        FS.n += 1
        if m == "xb+" and p in FS.files:
            raise Natural("FileExistsError", "[ENOENT]")
        if m in ("rb+", "rb"):
            enoent(p)
        if m in ("xb+", "wb+"):
            FS.files[p] = bytearray()
        assert m in ("rb+", "rb", "xb+", "wb+")
        return FS.n
    return File(err(lambda: step("open", [p, m], make=go, raises=OSE)), p)


def rename(a, b):
    enoent(a)
    if S.rng.random() < .1:
        raise Natural("FileExistsError", "[EACCES]")
    FS.files[b] = FS.files.pop(a)


def remove(a):
    enoent(a)
    del FS.files[a]


def link(a, b):
    enoent(a)
    if b in FS.files:
        raise Natural("FileExistsError", "[EACCES]")
    if S.rng.random() < .1:
        raise Natural("PermissionError", "[EACCES]")
    FS.files[b] = FS.files[a]


class Sorted(set):
    __iter__ = lambda s: iter(sorted(set.__iter__(s), key=lambda x: (0, T(x)) if type(x) is str else (1, itemj(x))))


class Lab:
    """A label that is neither a str nor bytes; `encode` is a step."""

    def __init__(self, n):
        self.n = n
    __eq__ = lambda s, o: type(o) is Lab and s.n == o.n
    __hash__ = lambda s: s.n
    encode = lambda s: bytes(step("encode", ints=[s.n], make=lambda: T("lab"), raises=ANY))


def code(b):
    n = 0
    for c in b:
        n = n * 257 + c + 1
    return n


itemj = lambda x: T(x) if type(x) is str else [T(str(type(x))), code(x) if type(x) is bytes else x.n]
Y.itemj = itemj
parse = M.email.message_from_bytes
KEEP = NS(string=False)


def from_bytes(b):
    if not KEEP.string:
        return parse(b)
    n = step("parse", [b.decode("latin-1")], make=X.small, raises=ANY)
    return NS(as_string=lambda unixfrom: U(step("asstr", ints=[n, int(unixfrom)], make=lambda: X.text(S.rng), raises=ANY)))


M.email = NS(message=email.message, message_from_bytes=from_bytes, generator=NS(BytesGenerator=X.Gen))
M.time = NS(gmtime=M.time.gmtime, asctime=M.time.asctime, time=lambda: err(lambda: step("time", make=lambda: S.rng.choice([5, 1700000000]), raises=ANY)) + .75)
M.socket = NS(gethostname=lambda: U(err(lambda: step("host", make=lambda: T("h.x"), raises=ANY))))
M.open = open_
M.set = Sorted


class In(X.File):
    tell = lambda s: step("tellin", ints=[s.n], make=X.small, raises=ANY)
    seek = lambda s, p: step("seekin", ints=[s.n, p], raises=ANY)


X.File = In


class Obj:
    """A key that is equal to no other; and one whose hash raises."""

    def __init__(self, t, bad=None):
        self.t, self.bad = t, bad
    __str__ = lambda s: s.t

    def __hash__(self):
        if self.bad is not None:
            raise [ValueError, KeyError][self.bad]("k")
        return 1


def key(j):
    return {"n": lambda: j[1], "none": lambda: None, "o": lambda: Obj(U(j[1])), "tup": lambda: (1,) * j[1], "bad": lambda: Obj(U(j[1]), j[2])}[j[0]]()


keyj = lambda k: ["none"] if k is None else ["n", k]
label = lambda j: U(j) if not j or type(j[0]) is int else Lab(j[1]) if U(j[0]) == str(Lab) else BYTES[j[1]]
BYTES = {code(b): b for b in (b"foo", b"unseen")}


def msg(j):
    if j[0] == "file":
        return In(j[1])
    if j[0] != "email":
        return X.msg(j)
    n, unix, from_, labels = j[1:]
    c = r = M.MMDFMessage if from_ is not None and n % 2 else M.mboxMessage if from_ is not None else M.BabylMessage if labels is not None else [email.message.Message, M.MHMessage, M.Message][n % 3]
    m = c.__new__(c)
    m.n, m._unixfrom = n, None if unix is None else U(unix)
    if from_ is not None:
        m._from = U(from_)
    if labels is not None:
        m._labels = [label(x) for x in labels]
        m.get_visible = lambda: NS(n=step("visible", ints=[n], make=X.small, raises=ANY))
    return m


FAC = {M.mboxMessage: "mbox", M.MMDFMessage: "mmdf"}


def state(b, c):
    d = b.__dict__
    assert set(d) == {"_path", "_factory", "_file", "_toc", "_next_key", "_pending", "_pending_sync", "_locked", "_file_length"} | {"mbox": {"_message_factory"}, "mmdf": {"_message_factory"}, "babyl": {"_labels"}, "sc": set()}[c]
    return [T(b._path), b._factory, b._file.k, None if b._toc is None else [[keyj(k), *v] for k, v in b._toc.items()], b._next_key, b._pending, b._pending_sync, b._locked, b._file_length,
            [[keyj(k), [itemj(x) for x in v]] for k, v in d.get("_labels", {}).items()], FAC[b._message_factory] if "_message_factory" in d else None]


class Sc(M._singlefileMailbox):
    def _generate_toc(self):
        t = step("gen", make=lambda: None if S.rng.random() < .15 else [[["n", i], S.rng.randrange(9), S.rng.randrange(9, 30)] for i in range(S.rng.randrange(4))], raises=ANY)
        if t is not None:
            self._toc, self._next_key = {key(k): (a, b) for k, a, b in t}, len(t)
    _install_message = lambda s, m: tuple(step("install", ints=[getattr(m, "n", 0)], make=lambda: [S.rng.randrange(9), S.rng.randrange(9, 30)], raises=ANY))
    _pre_mailbox_hook = lambda s, f: step("pre", [chr(f.k)], raises=ANY)
    _pre_message_hook = lambda s, f: step("premsg", [chr(f.k)], raises=ANY)
    _post_message_hook = lambda s, f: step("postmsg", [chr(f.k)], raises=ANY)


CLS = {"mbox": M.mbox, "mmdf": M.MMDF, "babyl": M.Babyl, "sc": Sc}


def op(b, c, o):
    n, a = o[0], o[1:]
    if n == "add":
        return b.add(msg(a[0]))
    if n == "set":
        b[key(a[0])] = msg(a[1])
        return None
    if n == "keys":
        return [keyj(k) for k in b.iterkeys()]
    if n == "has":
        return key(a[0]) in b
    if n == "len":
        return len(b)
    if n == "hook":
        return [f(b, b._file) for f in (M._singlefileMailbox._pre_mailbox_hook, M._singlefileMailbox._pre_message_hook, M._singlefileMailbox._post_message_hook)][a[0]]
    if n == "message":
        m = b.get_message(key(a[0]))
        return Y.msgj(m) if c == "babyl" else [FAC[type(m)], Y.msgj(m)]
    if n in ("string", "bytes", "file"):
        r = getattr(b, "get_" + n)(key(a[0]), *([a[1]] if c != "babyl" and (a[1] or a[2]) else []))
        return F.state(r) if type(r) is M._PartialFile else T(r.getvalue()) if type(r) is io.BytesIO else T(r)
    if n == "labels":
        return [itemj(x) for x in b.get_labels()]
    return getattr(b, n)(*map(key, a))


def call(c):
    S.log = []
    FS.files, FS.n = {}, 0
    M.linesep = bytes(c["linesep"])
    if c["data"] is not None:
        FS.files["/m/box"] = bytearray(c["data"])
    if c["taken"]:
        FS.files["/m/box.lock"] = bytearray()
    fcntl, fsync = c["plat"]
    s1 = lambda n, make=lambda *a: None: lambda *a: err(lambda: step(n, a, make=lambda: make(*a), raises=OSE))
    M.os = NS(link=s1("link", link), rename=s1("rename", rename), unlink=s1("unlink", remove), remove=s1("remove", remove), getpid=lambda: err(lambda: step("pid", make=lambda: 77, raises=ANY)),
              path=NS(exists=s1("exists", lambda p: p in FS.files), expanduser=lambda p: U(step("expanduser", [p], make=lambda: T(p), raises=ANY)), abspath=lambda p: U(step("abspath", [p], make=lambda: T("/m/" + p), raises=ANY))),
              stat=lambda p: NS(**dict(zip(("st_mode", "st_uid", "st_gid"), err(lambda: step("stat", [p], make=lambda: [0o100600, 5, 6], raises=OSE))))),
              chmod=lambda p, m: err(lambda: step("chmod", [p], [m], raises=OSE)), chown=lambda p, u, g: err(lambda: step("chown", [p], [u, g], raises=OSE)))
    if fsync:
        M.os.fsync = lambda n: step("fsync", ints=[n], raises=ANY)
    M.fcntl = NS(LOCK_EX=2, LOCK_NB=4, LOCK_UN=8, lockf=lambda f, n: err(lambda: step("lockf", [chr(f.k)], [{6: 1, 8: 0}[n]], raises=OSE))) if fcntl else None
    k = c["cls"]

    def go():
        p, f, create = c["new"]
        b = CLS[k](U(p), f, create)
        r = [state(b, k)]
        for o in c["ops"]:
            KEEP.string = o[0] == "string"
            r.append([outcome(lambda: op(b, k, o)), state(b, k)])
        return r
    return [outcome(go), S.log]


def content(r, k):
    pool = {"mbox": [b"From ", b"From a b\n", b"From me Thu\n", b"From \xe9\n", b"\n", b"\n", b"\n", b"a\n", b">From x\n", b"S: b\n", b"x", b"\r\n"],
            "mmdf": [b"\1\1\1\1\n", b"\1\1\1\1\n", b"\1\1\1\1\n", b"\1\1\1\1\nFrom a\n", b"From a\n", b"\n", b"a\n", b"\1\1\1\1", b"S: b\n", b"\1\1\1\1\nx"],
            "babyl": [b"\x1f\x0c\n", b"\x1f\x0c\n1,,\n*** EOOH ***\n\nx\n", b"\x1f\x0c\n1, unseen,, foo,\nA: b\n*** EOOH ***\nA: b\n\nbody\n", b"\x1f\x0c\n1,,foo,\n*** EOOH ***\n", b"\x1f", b"\x1f\n", b"BABYL OPTIONS:\n", b"\n", b"a\n", b"A: b\n\n"]}.get(k, [b"abc\n"])
    return list(b"".join(r.choice(pool) for _ in range(r.choice([0, 0, 1, 3, 6, 9]))))


def text(r):
    return [c for _ in range(r.randrange(6)) for c in r.choice([b"From ", b"From a\n", b"\nFrom ", b"\n", b"\n\n", b"A: b\n", b"\r\n", b"\r", b"a", b"\xe9" if r.random() < .1 else b"b", b"\1\1\1\1\n", b"\x1f", b"*** EOOH ***\n"])]


def message(r):
    lab = lambda: r.choice([T("unseen"), T("deleted"), T("foo"), T("a b"), T("foo"), T(r.choice(["é", "\ud800"])), [T("<class 'bytes'>"), r.choice(list(BYTES))], [T(str(Lab)), r.randrange(3)]]) if r.random() < .4 else T(r.choice(["resent", "x", "unseen"]))
    ascii_ = lambda: T(r.choice(["me x", "", "From z", "a\nb", "é", "a漢é", "\U0001f600"]) if r.random() < .3 else "me x")
    e = r.choice(["plain", "own", "babyl"])
    return r.choice([lambda: ["email", r.randrange(1, 9), r.choice([None, ascii_()]), ascii_() if e == "own" else None, [lab() for _ in range(r.randrange(4))] if e == "babyl" else None]] * 4 + [lambda: ["bytes", text(r)]] * 3 + [lambda: ["str", text(r)], lambda: ["sio", r.randrange(1, 9)], lambda: ["file", r.randrange(1, 9)], lambda: ["file", r.randrange(1, 9)]] + [lambda: ["other", T("<class 'int'>")]])()


def gen_case(r):
    k = r.choice(["mbox", "mmdf", "babyl", "babyl", "sc"])
    ls = r.choice([[10], [10], [13, 10]])
    d = None if r.random() < .15 else content(r, k)
    if ls != [10] and d is not None:
        d = list(bytes(d).replace(b"\n", b"\r\n"))
    c = {"mod": "textlibs", "fn": "mb.sf", "cls": k, "plat": [r.random() < .8, r.random() < .8], "linesep": ls, "data": d, "taken": r.random() < .05, "new": [T("box"), r.choice([None, None, 3]), r.random() < .8]}
    kk = lambda: ["n", r.choice([0, 0, 1, 1, 2, 3, -1])] if r.random() < .93 else r.choice([["none"], ["none"], ["o", T("it's")], ["tup", r.choice([0, 2, 3])], ["bad", T("t"), r.random() < .5]])
    ops = [lambda: ["add", message(r)]] * 4 + [lambda: ["remove", kk()]] * 2 + [lambda: ["set", kk(), message(r)]] * 2 + [lambda: ["keys"], lambda: ["has", kk()], lambda: ["len"], lambda: ["lock"], lambda: ["unlock"]] + [lambda: ["flush"]] * 4 + [lambda: ["hook", r.randrange(3)]]
    if k != "sc":
        ops += [lambda: ["message", kk()]] * 2 + [lambda: [r.choice(["bytes", "file"] + ["string"] * (k != "babyl")), kk(), r.random() < .5, r.random() < .5]] * 3
    if k == "babyl":
        ops += [lambda: ["labels"]] * 2
    c["ops"] = [r.choice(ops)() for _ in range(r.randrange(1, 9))] + ([["close"]] if r.random() < .4 else [])
    S.rng, S.p, S.odd, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .01, .03, .1]), r.choice([0, 0, 0, .02]), None, []
    X.F.G.nxt = new
    try:
        call(c)
    except SystemExit:
        return None
    finally:
        X.F.G.nxt = F.REAL
    c["tape"] = S.out
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
