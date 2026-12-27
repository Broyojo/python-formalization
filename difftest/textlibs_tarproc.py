"""Differential test: how Lib/tarfile.py reads the next member (`fromtarfile`, `_fromtarfile`, `_proc_*`), against lean/PyLean/TextLibs/Ta/Proc.lean.

The functions run as they are (in the copy of the module of textlibs_tar.py), with the real codecs utf-8 and ascii, on an object with the five attributes of a TarFile that they use. `read` and `tell` of its file are steps: the file is a small archive that is made for the case, mostly from the headers that the module itself writes, with
changed bytes, short reads and exceptions now and then. `int` of a text or of bytes and `float` of a text come to the model as a table of the calls that were made. The attributes of the member, the offset and the pax_headers of the archive and the calls of the file are compared; the member whose method is called is compared after the call too, also after an exception.

Usage: python3 difftest/textlibs_tarproc.py --cases 20000 --seed 1
"""

import io
import random

import common
import textlibs_tarhead as H
import textlibs_tarinfo as I
from textlibs_gzip import oftm
from textlibs_tar import ANY, Z, field, outcome
from textlibs_zipfile import S, T, U, step

TAB = {}


def noted(name, f, enc, out):
    def g(v, *a):
        if a or type(v) not in (bytes, str):  # nti and itn
            return f(v, *a)
        t = TAB.setdefault(name if type(v) is not bytes else "intb", [])
        k = list(v) if type(v) is bytes else T(v)
        r = H.tab(lambda: out(f(v)))
        if [k, r] not in t:
            t.append([k, r])
        return f(v)
    return g


INT = noted("int", int, T, lambda v: v)
Z.int = INT
Z.PAX_NUMBER_FIELDS = {k: INT if v is int else noted("float", float, T, oftm) for k, v in Z.PAX_NUMBER_FIELDS.items()}


class File:
    def __init__(self, b):
        self.f = io.BytesIO(b)

    def read(self, n):
        return bytes(step("fread", (), [n], make=lambda: list(self.f.read(n if S.rng.random() < .996 else S.rng.randrange(600))), raises=ANY))

    def tell(self):
        return step("ftell", make=lambda: self.f.tell(), raises=ANY)


def call(c, data=b""):
    S.log = []
    t, a = H.member(c), c["args"]
    if c["structs"] is not None:
        l, x, n = c["structs"]
        t._sparse_structs = [tuple(p) for p in l], x, n
    tar = Z.TarFile.__new__(Z.TarFile)
    tar.fileobj, tar.offset, tar.pax_headers, tar.encoding, tar.errors = File(data), c["offset"], {U(k): U(v) for k, v in c["pax"]}, U(c["enc"]), U(c["err"])
    raw = lambda l: [(n, bytes(k), bytes(v)) for n, k, v in l]

    def on(f):
        assert f(t) is None
        return t
    F = {"from": lambda: Z.TarInfo.fromtarfile(tar), "_from": lambda: Z.TarInfo._fromtarfile(tar, dircheck=a[0]), "member": lambda: t._proc_member(tar), "builtin": lambda: t._proc_builtin(tar), "long": lambda: t._proc_gnulong(tar), "sparse": lambda: t._proc_sparse(tar), "pax": lambda: t._proc_pax(tar),
         "s00": lambda: on(lambda t: t._proc_gnusparse_00(t, raw(a[0]))), "s01": lambda: on(lambda t: t._proc_gnusparse_01(t, {U(k): U(v) for k, v in a[0]})), "s10": lambda: on(lambda t: t._proc_gnusparse_10(t, {}, tar))}
    r = outcome(lambda: H.show(F[c["fn"][5:]]()))
    after = lambda: [tar.offset, [[T(k), T(v)] for k, v in tar.pax_headers.items()]]
    r = [r, after(), list(S.log)]
    return [r, [H.show(t), after()]] if c["fn"][5:] in ("member", "builtin", "long", "sparse", "pax") else r


KEYS = [b"path", b"path", b"linkpath", b"uname", b"gname", b"size", b"size", b"mtime", b"uid", b"gid", b"comment", b"hdrcharset", b"hdrcharset", b"GNU.sparse.map", b"GNU.sparse.size", b"GNU.sparse.realsize", b"GNU.sparse.name", b"GNU.sparse.offset", b"GNU.sparse.numbytes", b"GNU.sparse.major", b"GNU.sparse.minor", b"\xe9", b""]


def record(r):
    k = r.choice(KEYS)
    v = {b"hdrcharset": [b"BINARY", b"BINARY", b"ISO-IR 10646 2000 UTF-8"], b"GNU.sparse.map": [b"0,5,512,7", b"1,2,3", b"", b"1,x"], b"GNU.sparse.major": [b"1", b"1", b"0"], b"GNU.sparse.minor": [b"0", b"0", b"1"]}.get(k) or ([b"p/q/", b"\xe9", "\u0416".encode(), b"", b"a=b"] if k in (b"path", b"linkpath", b"uname", b"gname", b"comment", b"GNU.sparse.name") else [b"5", b"700", b"0", b"-4", b"1.5", b"x", b"\xff"])
    v = r.choice(v)
    n = len(k) + len(v) + 3
    p = 0
    while p != n + len(str(p)):
        p = n + len(str(p))
    if r.random() < .06:
        p = r.choice([p + 1, p - 1, 4, 0, 10 ** 19, 10 ** 20])
    return (b"0" if r.random() < .03 else b"") + str(p).encode() + r.choice([b" "] * 40 + [b"", b"  "]) + k + b"=" * (r.random() < .98) + v + r.choice([b"\n"] * 60 + [b"x"])


def records(r):
    l = [record(r) for _ in range(r.choice([0, 1, 1, 2, 3, 4]))]
    if r.random() < .12:
        l += [b"22 GNU.sparse.major=1\n", b"22 GNU.sparse.minor=0\n"]
    return b"".join(l) + r.choice([b"", b"", b"", b"\0\0\0", b"zz"])


def header(r, type, size, name="n"):
    t = Z.TarInfo(name)
    t.type, t.size, t.linkname, t.uname = type, size, r.choice(["", "l"]), r.choice(["", "u"])
    b = bytearray(t.tobuf(Z.GNU_FORMAT, "utf-8", "surrogateescape"))
    if type == b"S":
        for k in range(4):
            b[386 + 24 * k:410 + 24 * k] = Z.itn(r.randrange(9999), 12, 1) + Z.itn(r.randrange(99), 12, 1)
        b[482], b[483:495] = r.choice([0, 1]), Z.itn(r.randrange(9999), 12, 1)
    if r.random() < .06:
        b[r.choice([100, 124, 136]):][:4] = b""
        b = b[:512].ljust(512, b"\0")
        b[124:136] = bytes(field(r)[:12]).ljust(12, b"\0")
    b[148:156] = b"%06o\0 " % Z.calc_chksums(bytes(b))[0]
    if r.random() < .01:
        b[9] ^= 1
    return bytes(b)


def pad(b):
    return b + bytes(-len(b) % 512)


def ext(r):
    return b"".join(Z.itn(r.choice([0, 1, 512, 5000]), 12, 1) for _ in range(42)) + bytes([r.choice([0, 0, 1])]) + bytes(7) if r.random() < .93 else r.choice([r.randbytes(512), bytes(100), b"", b"9" * 512])


def ten(r):
    l = [r.choice([b"0", b"5", b"512", b"99", b"-1", b"x", b""] if r.random() < .1 else [b"0", b"5", b"512"]) for _ in range(r.choice([0, 2, 4, 4, 300]))]
    return pad(b"\n".join([r.choice([str(len(l) // 2).encode()] * 9 + [b"x", b"-1", b"3"]), *l]) + b"\n" * (r.random() < .9))


def body(r, type):
    """What stands behind a header of the type: its size, and the bytes"""
    if type in (b"L", b"K"):
        b = r.choice([b"long/name\0", b"\xe9", b"d//\0", b"x" * 600 + b"\0", b""])
    elif type in (b"x", b"g", b"X"):
        b = records(r)
    elif type == b"S":
        return r.randrange(1000), b"".join(ext(r) for _ in range(3))
    else:
        return r.choice([0, 0, 5, 512, 1000]), ten(r)
    return len(b), pad(b)


def archive(r, first=None):
    out, size0 = b"", 0
    for k in range(5):
        t = r.choice([b"L", b"K", b"x", b"x", b"g", b"X", b"0", b"5", b"S"]) if k or first is None else first
        size, b = body(r, t)
        out += (header(r, t, size, r.choice(["n", "d/", "d//", "a/b"])) if k or first is None else b"") + b
        size0 = size if k == 0 else size0
        if t in (b"0", b"5", b"S"):
            break
    return size0, out if r.random() < .97 else out[:r.randrange(len(out) + 1)]


def gen_case(r):
    fn = r.choice(["from"] * 5 + ["_from", "member", "member", "builtin", "long", "sparse", "pax", "pax", "pax", "s00", "s01", "s10"])
    enc, err = r.choice([("utf-8", "surrogateescape"), ("utf-8", "strict"), ("ascii", "strict"), ("ascii", "surrogateescape")])
    i = I.info(r)
    i[13], i[14], i[15], i[18] = r.choice([0, 512, 5120]), 0, [], None
    c = {"mod": "textlibs", "fn": "tarp." + fn, "info": i, "structs": None, "offset": r.choice([0, 512, 1024]), "pax": r.choice([[], [], [], [[T("path"), T("g/")]], [[T("size"), T("9")], [T("uname"), T("gu")]], [[T("GNU.sparse.map"), T("0,1")]]]), "enc": T(enc), "err": T(err), "args": [], "dict": {}, "tab": {}}
    first = {"long": [b"L", b"K", b"0"], "sparse": [b"S"], "pax": [b"x", b"x", b"g", b"X", b"0"], "s10": [b"0"], "builtin": [b"0", b"5", b"1", b"D", b"\0", b"7", b"6"], "member": [b"L", b"K", b"S", b"x", b"g", b"X", b"0", b"5", b"D", b""]}.get(fn)
    first = first and r.choice(first)
    size, data = archive(r, first)
    if first is not None:
        i[7], i[4] = list(first), size if r.random() < .97 else r.choice([-1, 0, 3])
    if first == b"S" and r.random() < .97:
        c["structs"] = [[[r.randrange(99), r.randrange(9)] for _ in range(r.randrange(5))], r.random() < .7, r.randrange(999)]
    if fn == "_from":
        c["args"] = [r.random() < .5]
    elif fn == "s00":
        c["args"] = [[[9, list(r.choice([b"GNU.sparse.offset", b"GNU.sparse.numbytes", b"path"])), list(r.choice([b"5", b"7", b"5", b"7", b"x", b"\xff"] if r.random() < .3 else [b"1", b"22"]))] for _ in range(r.randrange(7))]]
    elif fn == "s01":
        c["args"] = [[[T("GNU.sparse.map"), T(r.choice(["1,2,3,4", "", "1,2,3", "1,x,2", "7"]))]] if r.random() < .95 else []]
    S.rng, S.p, S.play, S.out = random.Random(r.random()), r.choice([0, 0, 0, 0, 0, .05]), None, []
    TAB.clear()
    common.py_result(lambda: call(c, data))
    c["tape"], c["tab"] = S.out, {k: [list(x) for x in v] for k, v in TAB.items()}
    return c


def run_python(c):
    S.play = list(c["tape"])
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
