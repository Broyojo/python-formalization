"""Differential test: how Lib/tarfile.py writes and reads a header, against lean/PyLean/TextLibs/Ta/Head.lean.

The functions run as they are (in the copy of the module of textlibs_tar.py), with the real codecs utf-8 and ascii. `str` and `round` of a number and `int` and `float` of a text come to the model as a table that the case has, made with the real functions.
A dictionary `info` that a method gets is compared after the call too, with its order, as are all attributes of the object.

Usage: python3 difftest/textlibs_tarhead.py --cases 20000 --seed 1
"""

import random

import common
import textlibs_tarinfo as I
from textlibs_gzip import oftm, tm, totm
from textlibs_tar import Z, field, outcome
from textlibs_zipfile import T, U, blob

NUM = {"uid", "gid", "size", "mtime"}


def edec(n, v):
    return totm(v) if n in NUM else bytes(v) if n in ("type", "magic") and v is not None else U(v) if isinstance(v, list) else v


def eenc(n, v):
    return oftm(v) if n in NUM else list(v) if n in ("type", "magic") and v is not None else T(v) if isinstance(v, str) else v


ORDER = ["name", "mode", "uid", "gid", "size", "mtime", "chksum", "type", "linkname", "uname", "gname", "devmajor", "devminor", "magic", "prefix"]


def dshow(d):
    assert set(d) <= set(ORDER)
    return [[n, eenc(n, v)] for n, v in d.items()]


def member(c):
    t = Z.TarInfo.__new__(Z.TarInfo)
    for n, v in zip(I.ATTRS, c["info"]):
        if v is not None or n in ("mode", "uid", "gid", "mtime", "uname", "gname", "sparse"):
            setattr(t, n, I.dec(n, v))
    return t


def show(t):
    if not hasattr(t, "_sparse_structs"):
        return [I.show(t), "unset"]
    s = t._sparse_structs
    del t._sparse_structs
    r = [I.show(t), [[list(x) for x in s[0]], s[1], s[2]]]
    t._sparse_structs = s
    return r


def call(c):
    t, a, enc, err = member(c), c["args"], U(c["enc"]), U(c["err"])
    d = {n: edec(n, v) for n, v in c["dict"].items()}
    before = I.show(t)

    def with_info(f):
        r = outcome(lambda: list(f(d)))
        return [r, dshow(d)]
    F = {
        "getinfo": lambda: [list(t.get_info()) == ORDER[:13] or 1 / 0, dshow(t.get_info())][1], "tobuf": lambda: outcome(lambda: list(t.tobuf(a[0], enc, err))), "tobuf0": lambda: [U(a[0]) == Z.ENCODING or 1 / 0, outcome(lambda: list(t.tobuf()))][1], "ustar": lambda: with_info(lambda d: t.create_ustar_header(d, enc, err)), "gnu": lambda: with_info(lambda d: t.create_gnu_header(d, enc, err)),
        "pax": lambda: with_info(lambda d: t.create_pax_header(d, enc)), "split": lambda: outcome(lambda: [T(x) for x in t._posix_split_name(U(a[0]), enc, err)]), "header": lambda: outcome(lambda: list(t._create_header(d, a[0], enc, err))), "payload": lambda: list(t._create_payload(bytes(a[0]))),
        "long": lambda: outcome(lambda: list(t._create_gnu_long_header(U(a[0]), bytes(a[1]), enc, err))), "generic": lambda: outcome(lambda: list(Z.TarInfo._create_pax_generic_header(t.pax_headers, bytes(a[0]), enc))), "global": lambda: outcome(lambda: list(Z.TarInfo.create_pax_global_header(t.pax_headers))),
        "frombuf": lambda: outcome(lambda: show(Z.TarInfo.frombuf(bytes(a[0]), enc, err) if a[1] is None else Z.TarInfo._frombuf(bytes(a[0]), enc, err, dircheck=a[1]))), "decode": lambda: outcome(lambda: T(t._decode_pax_field(bytes(a[0]), enc, U(a[1]), err))),
        "apply": lambda: [outcome(lambda: t._apply_pax_info({U(k): U(v) for k, v in a[0]}, enc, err)), I.show(t)],
    }
    r = F[c["fn"][5:]]()
    assert c["fn"] == "tarh.apply" or I.show(t) == before
    return r


def longname(r):
    k = r.choice([0, 1, 5, 99, 100, 101, 154, 155, 156, 157, 200, 256, 257, 300])
    s = "".join(r.choice("abc") for _ in range(k))
    for _ in range(r.randrange(4)):
        if s:
            i = r.choice([0, len(s) - 1, len(s) - 100, len(s) - 101, r.randrange(len(s))]) % len(s)
            s = s[:i] + r.choice(["/", "/", "/", "\xe9", "\u0416", "\udce9"]) + s[i + 1:]
    return s


def info(r):
    i = I.info(r)
    big = lambda b: r.choice([0, 1, 8 ** (b - 1) - 1, 8 ** (b - 1), 256 ** (b - 1) - 1, 256 ** (b - 1), -1, -(256 ** (b - 1)), 1000, 1000, 1000, 1000])
    if r.random() < .8:
        i[0], i[8] = T(longname(r)), T(longname(r) if r.random() < .4 else "l")
    if r.random() < .9:
        i[1:7] = [r.choice([0o644, 0o7777, 0o100644, -1]), big(8), big(8), big(12), r.choice([big(12), 5, 0, tm(r), oftm(r.choice([1.5, 2.5, 0.5, -0.5, 1e9 + .25, 8.0 ** 11, 8.0 ** 11 - .5])), None if r.random() < .1 else 3]), 0]
        i[9:13] = [T(r.choice(["", "root", "\u0416", "u" * 32, "u" * 33, "\xe9" * 17])), T(r.choice(["", "g", "g" * 40, "\udcff"])), big(8), big(8)]
        if r.random() < .8:
            i[7] = list(r.choice([b"0", b"5", b"5", b"3", b"4", b"2", b"\0", b"S", b"L"]))
    if r.random() < .4:
        i[15] = [[T(k), T(r.choice(["", "x", "1", "\u0416", "\udce9", "9" * r.randrange(90, 110), "a=b\n"]))] for k in r.sample(["path", "linkpath", "uname", "gname", "uid", "size", "mtime", "comment", "\u0416", "k\udc80"][:r.choice([8, 8, 8, 9, 10])], r.randrange(1, 4))]
    return i


def block(r, c):
    """512 bytes: a header that the module writes, now and then with a changed field, and with the sum made right again"""
    t = member({"info": info(r)})
    try:
        b = bytearray(t.tobuf(r.choice([0, 1, 1]), "utf-8", "surrogateescape")[-512:])
    except Exception:
        b = bytearray(r.choice([bytes(512), b"\0" * 510 + b"a\0", b"", r.randbytes(512), r.randbytes(5)]))
    if len(b) == 512:
        for _ in range(r.choice([0, 0, 1, 1, 2])):
            a, n = r.choice([(100, 8), (108, 8), (116, 8), (124, 12), (136, 12), (329, 8), (337, 8), (483, 12)] + [(386 + 12 * i, 12) for i in range(8)])
            f = bytes(field(r))[:n]
            b[a:a + n] = f + bytes(n - len(f))
        if r.random() < .5:
            b[156:157] = r.choice([b"S", b"S", b"\0", b"5", b"L", b"7"])
        if b[156:157] == b"S":
            for k in range(8):
                if r.random() < .8:
                    b[386 + 12 * k:398 + 12 * k] = Z.itn(r.randrange(9999), 12, 1)
            b[482], b[483:495] = r.choice([0, 1]), Z.itn(r.randrange(9999), 12, 1)
        if r.random() < .3:
            b[r.choice([98, 99, 5])] = 47
            b[345:350] = r.choice([b"pre\0\0", b"\0\0\0\0\0", b"\xe9/a\0\0"])
        if r.random() < .93:
            b[148:156] = (b"%06o\0 " % Z.calc_chksums(bytes(b))[r.choice([0, 0, 1])])[-8:]
        if r.random() < .05:
            b = b[:r.choice([0, 100, 511])] if r.random() < .5 else b + b"\0"
    return list(b)


def tab(x):
    try:
        return {"v": x()}
    except Exception as e:
        return {"raise": [type(e).__name__, str(e)]}


def gen_case(r):
    fn = r.choice(["getinfo", "tobuf", "tobuf", "tobuf", "tobuf", "tobuf0", "ustar", "gnu", "pax", "pax", "split", "header", "payload", "long", "generic", "generic", "global", "frombuf", "frombuf", "frombuf", "frombuf", "decode", "apply", "apply"])
    enc, err = r.choice([("utf-8", "surrogateescape"), ("utf-8", "surrogateescape"), ("utf-8", "strict"), ("ascii", "strict"), ("ascii", "surrogateescape")])
    c = {"mod": "textlibs", "fn": "tarh." + fn, "info": info(r), "enc": T(enc), "err": T(err), "args": [], "dict": {}, "tab": {}}
    nums, texts = [], []
    if fn == "tobuf":
        c["args"] = [r.choice([0, 1, 2, 2, 2, 5, -1] if r.random() < .3 else [0, 1, 2])]
    elif fn == "tobuf0":
        c["args"] = [T(Z.ENCODING)]
    elif fn in ("ustar", "gnu", "pax", "header"):
        d = dict(dshow(member(c).get_info()))
        if r.random() < .3:
            for n in ("uid", "gid", "size"):
                d[n] = r.choice([d[n], oftm(r.choice([1.5, 7.0, 1e30, -2.5]))])
        if r.random() < .2:
            d = {n: v for n, v in d.items() if r.random() < .9}
        if r.random() < .3 and fn == "header":
            d.update({n: v for n, v in [("magic", list(b"ustar  \0")), ("prefix", T(r.choice(["p", "q" * 156]))), ("type", r.choice([None, [48, 48], []]))] if r.random() < .6})
        c["dict"], c["args"] = d, [r.choice([0, 1, 1, 2])]
    elif fn == "split":
        c["args"] = [T(longname(r))]
    elif fn == "payload":
        c["args"] = [list(r.randbytes(r.choice([0, 1, 511, 512, 513, 1024, r.randrange(1500)])))]
    elif fn == "long":
        c["args"] = [T(longname(r) * r.choice([1, 1, 4])), r.choice([[75], [76]])]
    elif fn == "generic":
        c["args"] = [r.choice([[120], [103]])]
    elif fn == "frombuf":
        c["args"] = [block(r, c), r.choice([None, None, True, False])]
    elif fn == "decode":
        c["args"] = [list(r.choice([b"a", b"\xe9", "\u0416".encode(), blob(r, 5)])), T(r.choice(["utf-8", "ascii"]))]
    elif fn == "apply":
        val = lambda: r.choice(["", "5", "-3", " 7 ", "1.5", "x", "1_0", "nan", "inf", "a/b//", "/", "\u0665", "\u0416"])
        c["args"] = [[[T(k), T(val())] for k in r.sample(["path", "linkpath", "size", "mtime", "uid", "gid", "uname", "gname", "GNU.sparse.name", "GNU.sparse.size", "GNU.sparse.realsize", "atime", "comment"], r.randrange(5))]]
        texts = [v for _, v in c["args"][0]]
    for v in [*c["info"][2:6], *(c["dict"].get(n) for n in NUM)]:
        if v is not None and v not in nums:
            nums.append(v)
    c["tab"] = {"str": [[v, tab(lambda: T(str(totm(v))))] for v in nums], "round": [[v, tab(lambda: round(totm(v)))] for v in nums if isinstance(v, dict)], "int": [[v, tab(lambda: int(U(v)))] for v in texts], "float": [[v, tab(lambda: oftm(float(U(v))))] for v in texts]}
    return c


def run_python(c):
    return common.py_result(lambda: call(c))


if __name__ == "__main__":
    common.main(gen_case, run_python)
