"""Differential test: `MH` of Lib/mailbox.py against lean/PyLean/TextLibs/Mb/Mh.lean.

The class runs as it is on files in memory. Every call of open, os, os.path (but join, which is the real one), a file, fcntl, time, socket, and a method of the message that get_message makes is a step, which now and then raises. When a case is made the steps answer from the files and are written down; then the same answers are played to the class and to the model.
A mailbox is made and up to nine of its methods are called. After each come its outcome and all attributes, and at the end the list of the steps with their arguments. Nothing is written to a disk.

Usage: python3 difftest/textlibs_mbmh.py --cases 20000 --seed 1
"""

import io
import mailbox as M
import posixpath
import random
from types import SimpleNamespace as NS

import common
import textlibs_mbmd as D
import textlibs_mbsf as Z
import textlibs_mbbox as X
from textlibs_mbsf import ANY, FS, OSE, S, T, U, Natural, enoent, err, outcome, step
import textlibs_mbfile as F

M.set = set
SEQ = ".mh_sequences"


class Msg(M.MHMessage):
    def __init__(self, f):
        self.n = step("build", [chr(f.k)], make=lambda: S.rng.randrange(9), raises=ANY)
    get_sequences = lambda s: list(s.x)
    add_sequence = lambda s, t: step("addseq", [t], [s.n], raises=ANY)


class Text(D.File):
    """A text file with the encoding ASCII"""

    def __iter__(self):
        return self

    def __next__(self):
        def go():
            b = bytes(self.d[self.pos:]).replace(b"\r\n", b"\n").replace(b"\r", b"\n")
            if not b:
                return None
            self.d[self.pos:] = b
            i = b.find(b"\n")
            b = b[:i + 1] if i >= 0 else b
            self.pos += len(b)
            try:
                return T(b.decode("ascii"))
            except UnicodeDecodeError:
                raise Natural("ValueError", "ascii")
        x = self.do("line", [], [], go)
        if x is None:
            raise StopIteration
        return U(x)

    def write(self, t):
        def go():
            try:
                b = t.encode("ascii")
            except UnicodeEncodeError:
                raise Natural("ValueError", "ascii")
            self.d[self.pos:self.pos + len(b)] = b
            self.pos += len(b)
        self.do("writet", [t], [], go)


def open_(p, m, encoding=None):
    text = "b" not in m
    assert encoding == ("ASCII" if text else None) and m in ("r", "r+", "x+", "r+b", "x+b", "rb", "rb+", "xb+")

    def go():
        FS.n += 1
        if m[0] == "x":
            if p in FS.files:
                raise Natural("FileExistsError", "[EEXIST]")
            FS.files[p] = bytearray()
        enoent(p)
        if S.rng.random() < .01 and m[0] == "r":
            raise Natural("FileNotFoundError", "[ENOENT]")
        return FS.n
    f = (Text if text else D.File)(err(lambda: step("opent" if text else "open", [p, m], make=go, raises=OSE)), p)
    f.d = FS.files.get(p)
    return f


def state(b):
    d = dict(b.__dict__)
    assert set(d) <= {"_path", "_factory", "_locked", "_file", "_next_key"}, d
    return [T(b._path), b._factory, b._locked, b._file.k if "_file" in d else None, d.get("_next_key")]


def msg(j):
    if j[1] is None:
        m = X.msg(j[0]) if j[0][0] != "email" else Z.msg(j[0])
        if type(m) is Msg:  # its sequences are given in j[1]
            m.__class__ = M.Message
        return m
    m = Msg.__new__(Msg)
    m.n, m.x = j[0][1], [U(x) for x in j[1]]
    return m


def op(b, o):
    n = o[0]
    if n == "add":
        return b.add(msg(o[1]))
    if n == "set":
        b[o[1]] = msg(o[2])
        return None
    if n == "bytes":
        return list(b.get_bytes(o[1]))
    if n == "message":
        return b.get_message(o[1]).n
    if n == "file":
        return F.state(b.get_file(o[1]))
    if n == "keys":
        return list(b.iterkeys())
    if n == "has":
        return o[1] in b
    if n == "len":
        return len(b)
    if n == "folders":
        return [T(x) for x in b.list_folders()]
    if n in ("folder", "addfolder"):
        return state((b.get_folder if n == "folder" else b.add_folder)(U(o[1])))
    if n == "rmfolder":
        return b.remove_folder(U(o[1]))
    if n == "getseq":
        return [[T(k), v] for k, v in b.get_sequences().items()]
    if n == "setseq":
        return b.set_sequences({U(k): list(v) for k, v in o[1]})
    return getattr(b, n)(*o[1:])


def call(c):
    S.log = []
    FS.files, FS.n = {}, 0
    M.linesep = bytes(c["linesep"])
    D.D.dirs = {U(x) for x in c["dirs"]}
    for k, b in c["files"]:
        FS.files[U(k)] = bytearray(b)
    fcntl, fsync = c["plat"]
    s1 = lambda n, make=lambda *a: None: lambda *a: err(lambda: step(n, a, make=lambda: make(*a), raises=OSE))

    def md(p, m):
        assert m == 0o700
        s1("mkdir", D.mkdir)(p)

    def osopen(p, fl, m=None):
        if m is None:
            assert fl == 2 | 8

            def go():
                enoent(p)
                del FS.files[p][:]
                return 9
            return err(lambda: step("ostrunc", [p], make=go, raises=OSE))
        assert (fl, m) == (1 | 2 | 4, 0o600)

        def go():
            FS.files[p] = bytearray()
            return 8
        return err(lambda: step("osnew", [p], make=go, raises=OSE))
    M.os = NS(link=s1("link", D.link), rename=s1("rename", D.rename), remove=s1("remove", Z.remove), unlink=s1("unlink", Z.remove), getpid=lambda: err(lambda: step("pid", make=lambda: 77, raises=ANY)), mkdir=md, rmdir=s1("rmdir", D.rmdir),
              listdir=lambda p: [U(x) for x in err(lambda: step("listdir", [p], make=lambda: D.listdir(p), raises=OSE))], open=osopen, O_CREAT=1, O_WRONLY=2, O_EXCL=4, O_TRUNC=8,
              close=lambda n: err(lambda: step("osclose", ints=[n], raises=OSE)),
              path=NS(exists=s1("exists", lambda p: p in FS.files or p in D.D.dirs), isdir=s1("isdir", D.isdir), join=posixpath.join,
                      expanduser=lambda p: U(step("expanduser", [p], make=lambda: T(p), raises=ANY)), abspath=lambda p: U(step("abspath", [p], make=lambda: T(p), raises=ANY))))
    if fsync:
        M.os.fsync = lambda n: step("fsync", ints=[n], raises=ANY)
    M.fcntl = NS(LOCK_EX=2, LOCK_NB=4, LOCK_UN=8, lockf=lambda f, n: f.do("lockf", [], [{6: 1, 8: 0}[n]], lambda: None)) if fcntl else None
    keep = M.open, M.MHMessage
    M.open, M.MHMessage = open_, Msg

    def go():
        p, f, create = c["new"]
        b = M.MH(U(p), f, create)
        r = [state(b)]
        for o in c["ops"]:
            r.append([outcome(lambda: op(b, o)), state(b)])
        return r
    try:
        return [outcome(go), S.log]
    finally:
        M.open, M.MHMessage = keep


def seqline(r):
    name = r.choice(["unseen", "unseen", "flagged", "a b", "", " x", "replied", "a:b"])
    part = lambda: r.choice(["1", "2", "3", "5", "7", "1-3", "2-9", "3-1", "0", "10-12", "+1-+3", "1_0-1_2"]) if r.random() < .97 else r.choice(["-1", "1-2-3", "x", "1-", "_1-2", "1__0-11", "--1", "1-x", "-", "+2"])
    return name + r.choice([":", ": ", ":\t", ":", " :"]) + r.choice([" ", " ", "  "]).join(part() for _ in range(r.randrange(5))) + r.choice(["\n", "\n", "\n", " \n", "\r\n", ""])


def gen_case(r):
    P = "/m"
    dirs = {P} if r.random() < .93 else set()
    files = {}
    if dirs:
        for _ in range(r.randrange(7)):
            q = str(r.randrange(1, 8)) if r.random() < .93 else r.choice(["0", "01", "12", "x", "1a", "\u0663", "\xb2", ".5", "1\u0660", "-1"])
            files[f"{P}/{q}"] = list(Z.text(r)) if r.random() < .5 else [97, 13, 10, 98, 10]
        if r.random() < .8:
            files[f"{P}/{SEQ}"] = list("".join(seqline(r) for _ in range(r.randrange(5))).encode()) + (list(b"\xe9: 1\n") if r.random() < .02 else [])
        for f in ("f", "g"):
            if r.random() < .5:
                q = f"{P}/{f}"
                dirs.add(q)
                for x in (SEQ, "1"):
                    if r.random() < (.6 if x == SEQ else .2):
                        files[q + "/" + x] = []
        if r.random() < .05:
            dirs.add(P + "/9")
        if r.random() < .05:
            files[f"{P}/{SEQ}.lock"] = []
    c = {"mod": "textlibs", "fn": "mb.mh", "plat": [r.random() < .8, r.random() < .8], "linesep": r.choice([[10], [10], [13, 10]]), "new": [T(P), r.choice([None, None, None, 3]), r.random() < .8],
         "dirs": [T(d) for d in sorted(dirs)], "files": [[T(k), v] for k, v in files.items()]}
    k = lambda: r.choice([1, 1, 2, 3, 4, 5, 6, 7, 8, 0, -1, 12])
    nm = lambda: T(r.choice(["unseen", "unseen", "flagged", "a b", "", "replied", "new"]) if r.random() < .97 else r.choice(["a:b", "a\nb", "\u00e9"]))
    m = lambda: [Z.message(r), None] if r.random() < .5 else [["email", r.randrange(1, 9), None, None, None], [nm() for _ in range(r.randrange(4))]]
    fo = lambda: T(r.choice(["f", "f", "g", "g", "h", "", "1"]))

    def sq():
        d = {}
        for _ in range(r.randrange(4)):
            a = r.randrange(-1, 9)
            d[U(nm())] = r.choice([[r.randrange(1, 9) for _ in range(r.randrange(7))], list(range(a, a + r.randrange(6))), [a, a, a + 1, a + 3, a + 4, a + 5, a + 10]])
        return [[T(n), v] for n, v in d.items()]
    ops = [lambda: ["add", m()]] * 4 + [lambda: ["remove", k()]] * 2 + [lambda: ["set", k(), m()]] * 3 + [lambda: ["message", k()]] * 3 + [lambda: [r.choice(["bytes", "file", "has"]), k()]] * 3 + \
        [lambda: ["keys"], lambda: ["len"], lambda: ["flush"], lambda: ["folders"], lambda: ["unlock"], lambda: ["close"]] + [lambda: ["lock"]] * 3 + [lambda: ["getseq"]] * 3 + [lambda: ["setseq", sq()]] * 4 + [lambda: ["pack"]] * 4 + \
        [lambda: [r.choice(["folder", "addfolder", "rmfolder", "rmfolder"]), fo()]] * 3
    c["ops"] = [r.choice(ops)() for _ in range(r.randrange(1, 9))]
    S.rng, S.p, S.odd, S.play, S.out = random.Random(r.random()), r.choice([0, 0, .01, .03, .1]), r.choice([0, 0, 0, .02]), None, []
    X.F.G.nxt = Z.new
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
