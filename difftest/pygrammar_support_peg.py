"""The cases of pygrammar_support_diff.py for pegen.c, pegen_errors.c and string_parser.c."""

import keyword

FNS = ["exit", "offsetLine", "offsetRaw", "offsetStr", "flags", "decodeUtf8", "runString", "parserNew", "number", "keyword", "initToken",
       "stringToken", "forced", "identifier", "numberToken", "badSingle", "reset", "endOfSource", "overflow", "errorLine", "warnEscape",
       "bytesEscapes"]
CPS = [0, 10, 65, 97, 127, 128, 233, 0x7ff, 0x800, 0x20ac, 0xd7ff, 0xe000, 0xfffd, 0xffff, 0x10000, 0x1f40d, 0x10ffff]
ERR = ["ValueError", "KeyError", "SyntaxError", "KeyboardInterrupt", "UnicodeError"]


def chars(rng, n=6, extra=()):
    return [rng.choice(CPS + list(extra)) for _ in range(rng.randint(0, n))]


def utf8(cs):
    return "".join(map(chr, cs)).encode("utf-8", "surrogatepass")


def number(rng):
    d = lambda n, s="0123456789": "".join(rng.choice(s) for _ in range(rng.randint(1, n)))
    near = lambda: rng.choice([2**63, 2**64, 2**31, 10**19]) + rng.randint(-2, 2)
    k = rng.randint(0, 9)
    if k == 0:
        s = str(near())
    elif k == 1:
        s = rng.choice(["0x%x", "0X%X", "0o%o"]) % near()
    elif k == 2:
        s = "0b" + bin(near())[2:]
    elif k == 3:
        s = "0" * rng.randint(1, 4)
    elif k == 4:
        s = str(rng.randint(1, 9)) + d(rng.choice([3, 30, 30, 300]))
    elif k == 5:
        s = rng.choice(["0x", "0o", "0b"]) + "0" * rng.randint(0, 3) + d(25, "01")
    elif k == 6:
        s = d(4) + rng.choice([".", "." + d(3), "e5", "E-3", "." + d(2) + "e+2"])
    elif k == 7:
        s = "." + d(3) + rng.choice(["", "e1", "j", "e400"])
    elif k == 8:
        s = d(rng.choice([3, 25])) + rng.choice(["j", "J", ".j", "e3j"])
    else:
        s = str(rng.randint(1, 9)) + "0" * rng.choice([4298, 4299, 4300, 4301]) if rng.random() < .1 else "1" + d(3)
    if rng.random() < .25 and len(s) > 3:
        i = rng.randint(2, len(s) - 1)
        s = s[:i] + "_" + s[i:]
    return list(s.encode())


def exc(rng, pool=ERR):
    c = getattr(__builtins__, rng.choice(pool)) if not isinstance(__builtins__, dict) else __builtins__[rng.choice(pool)]
    return {"mro": [k.__name__ for k in c.__mro__], "msg": "7"}


def token(rng):
    t = rng.choice([1, 2, 2, 3, 3, 4, 60, 61, 63, 64, 59])
    b = {2: number(rng), 3: list(rng.choice([b"'a'", b'"\'"', b"'''a\n'''", b"b'x'", b"''", b'"""']))}.get(t, list(rng.choice([b"", b"'", b'""', b"ab"])))
    if rng.random() < .1:
        b = None
    return [t, b, rng.randint(0, 2), rng.randint(1, 4), rng.choice([0, 1, 9]), rng.randint(1, 4), rng.choice([0, 1, 9]),
            [rng.randint(1000, 1005) for _ in range(rng.randint(0, 2))], rng.choice([None, None, 5])]


def parser(rng, st):
    n = rng.randint(1, 4)
    fill = rng.randint(0, n)
    st.update(toks=[token(rng) if i < fill or rng.random() < .3 else [0, None, 0, 0, 0, 0, 0, [], None] for i in range(n)], fill=fill,
              mark=rng.randint(0, fill), nKeywordLists=9, parsingStarted=rng.randint(0, 1), startingLineno=rng.choice([0, 0, 1, 5]),
              startingColP=rng.choice([0, 0, 4]), errorIndicator=rng.choice([0, 0, 0, 1]), flags=rng.choice([0, 0x40, 2]),
              featureVersion=rng.choice([15, 15, 12, 11, 6, 5]), levelP=rng.randint(0, 3), callInvalid=rng.choice([0, 0, 0, 1]),
              last=rng.randint(0, 3), normalize=rng.random() < .3, typeComments=rng.random() < .3)


def new_token(rng):
    if rng.random() < .6:
        w = rng.choice(keyword.kwlist + ["i", "iff", "classs", "clas", "Tru", "nonlocals", "x", "import_", "case", "if"]).encode()
    else:
        w = utf8([rng.choice([97, 233, 0x20ac]) for _ in range(rng.randint(1, 9))])
    c = rng.randint(0, 5)
    return {"type": rng.choice([1, 1, 1, 2, 3, 66, 66]), "text": list(w), "level": rng.randint(0, 2), "lineno": rng.randint(1, 3), "col": c,
            "endLineno": rng.randint(1, 3), "endCol": c + len(w), "metadata": rng.choice([None, 5]), "done": rng.choice([10, 10, 22, 17])}


BLANK = [b" ", b"\t", b"\n", b"\x0c", b"#", b"# a", b"\n", b"\r", b"x", b"#x\n", b"\xc3\xa9", b"\0"]
ESC = [b"\\d", b"\\8", b"\\400", b"\\777", b"\\{", b"\\}", b"\\n", b"\\\\", b"a", b"\n", b"\\\n", b"'", b"\\x41", b"\\x4", b"\\", b"\\5", b"\\41x"]


def gen(rng, fn, st, hooks):
    a = {}
    if fn == "exit":
        a = {"c": rng.randint(0, 1)}
    elif fn == "offsetLine":
        cs = chars(rng)
        n = len(utf8(cs))
        a = {"line": cs, "col": rng.randint(0, n), "stop": rng.randint(0, n + 1)}
    elif fn == "offsetRaw":
        b = utf8([c for c in chars(rng) if c]) if rng.random() < .7 else bytes(rng.choice(
            [97, 0x80, 0xbf, 0xc3, 0xe0, 0xe2, 0xed, 0xf0, 0xf4, 0x90, 0xa0, 0x9f]) for _ in range(rng.randint(0, 6)))
        a = {"s": list(b), "col": rng.randint(0, len(b) + 3)}
    elif fn == "offsetStr":
        a = {"line": chars(rng, 5, [0xd800, 0xdfff, 0xdc80] if rng.random() < .4 else []), "col": rng.randint(0, 12)}
    elif fn == "flags":
        a = {"cf": None if rng.random() < .05 else sum(rng.choice([0, 1 << k]) for k in range(31))}
    elif fn == "decodeUtf8":
        b = utf8([c for c in chars(rng) if rng.random() < .8 or c > 127]) + rng.choice([b"", b"\xff", b"\xe2\x82", b"a\x80"])
        a = {"s": list(b), "n": rng.randint(0, len(b))}
    elif fn == "runString":
        a = {"s": [120], "rule": rng.choice([256, 257, 258, 345]), "file": st["filename"], "module": rng.choice([None, st["module"]]),
             "cf": rng.choice([None, 0, 0x400, 0x800, 0xc00, 0x400000, 0x1000, 0x5600]), "fv": rng.randint(5, 15)}
        k = rng.random()
        if k < .3:
            a["make"] = exc(rng, [e for e in ERR if e != "KeyError"] + ["LookupError", "OSError"])
        elif k < .4:
            a["makeNull"] = 1
        elif k < .6:
            a["run"] = exc(rng, ["ValueError", "KeyError", "KeyboardInterrupt"])
    elif fn == "parserNew":
        a = {"rule": rng.choice([256, 257, 258]), "flags": rng.choice([0, 0x40, 0x12, 0x172]), "fv": rng.randint(5, 15), "c": rng.randint(0, 1)}
    elif fn == "number":
        a = {"s": number(rng)}
    else:
        parser(rng, st)
    if fn in ("keyword", "initToken", "stringToken", "numberToken"):
        g = a["get"] = new_token(rng)
        if fn == "initToken" and st["fill"] == len(st["toks"]):
            st["fill"] -= 1
            st["mark"] = 0
        if fn == "keyword":
            st["nKeywordLists"] = rng.choice([9, 9, 9, 9, 5])
        if fn in ("stringToken", "numberToken"):
            t = 3 if fn == "stringToken" else 2
            if rng.random() < .4:
                st["mark"] = st["fill"]
            if rng.random() < .7:
                g["type"] = t
            if g["type"] == 2:
                g["text"] = number(rng)
            for x in st["toks"][:st["fill"]]:
                if rng.random() < .5:
                    x[0], x[1] = t, number(rng) if t == 2 else x[1]
                if t == 2 and x[0] == 2 and x[1] is None:
                    x[1] = [49]
    elif fn == "forced":
        a = {"c": rng.choice([None, 1, 2]), "msg": rng.choice(["expression", "é"])}
    elif fn == "identifier":
        w = rng.choice(["None", "True", "False", "none", "x", "Non", "ﬁ", "é", "Nöne", "\0", "\ud800"])
        a = {"s": [c for c in utf8(map(ord, w)) if c] + rng.choice([[], [], [255]]), "imp": exc(rng) if rng.random() < .2 else None}
        k = rng.random()
        a["norm"] = {"err": exc(rng)} if k < .2 else {"other": rng.choice(["int", "bytes", "NoneType"])} if k < .4 else \
            {"str": list(map(ord, rng.choice(["fi", "None", "True", "é", ""])))}
    elif fn == "badSingle":
        b = b"".join(rng.choice(BLANK) for _ in range(rng.randint(0, 6)))
        st["mem"] = list(b"ab\n" + b)
        st.update(cur=3, inp=len(st["mem"]), buf=0, lineStart=0, multiLineStart=0, start=None)
    elif fn == "endOfSource":
        st["done"] = rng.randint(10, 29)
    elif fn == "errorLine":
        cs = utf8([rng.choice([97, 233, 10, 10, 0x20ac]) for _ in range(rng.randint(0, 8))]) + rng.choice([b"", b"\xff\n", b"\n"])
        inter = rng.random() < .5
        k = rng.randint(0, len(cs) + 1) if rng.random() < .8 else -1
        st.update({"fpInteractive": inter, ("src" if inter else "str"): list(cs), ("srcLen" if inter else "strLen"): k})
        if inter and rng.random() < .1:
            st["src"] = None
        a = {"lineno": rng.randint(0, 7)}
    elif fn in ("warnEscape", "bytesEscapes"):
        b = b"".join(rng.choice(ESC) for _ in range(rng.randint(1, 5)))
        a = {"s": list(b), "warn": hooks}
        if fn == "warnEscape":
            i = rng.randint(0, len(b))
            while b[i:i + 1] and b[i] > 127:
                i += 1
            a["i"] = i
        if rng.random() < .6:
            st["toks"][0][3] = 1
        if st["toks"][0][1] is None:
            st["toks"][0][1] = [34, 34, 34]
    return a


NAMES = {}


def to_args(a, classes):
    """The arguments as the harness wants them."""
    out = {}
    for k, v in a.items():
        if k == "warn":
            continue
        if k in ("line", "file", "module"):
            v = None if v is None else "".join(map(chr, v))
        elif k in ("make", "run", "imp"):
            v = v and classes[v["mro"][0]](v["msg"])
        elif k == "get":
            v = dict(v, text=bytes(v["text"]))
        elif k == "norm":
            def v(form, s, v=v):
                NAMES["normalized"] = (form, s)
                if "err" in v:
                    raise classes[v["err"]["mro"][0]](v["err"]["msg"])
                return {"int": 5, "bytes": b"x", "NoneType": None}[v["other"]] if "other" in v else "".join(map(chr, v["str"]))
        elif isinstance(v, list):
            v = bytes(v)
        out[k] = v
    return out


def plain(v):
    if isinstance(v, (bytes, tuple, list)):
        return [plain(x) for x in v]
    if isinstance(v, str):
        return list(map(ord, v))
    return int(v) if isinstance(v, bool) else v


def num(v, seen):
    """A number, and the text that a parser of its own got."""
    if isinstance(v, int):
        return ["int", str(v), "big" in seen]
    whole, s = seen["dbl"]
    if isinstance(v, float):
        assert v == float(s) and "big" not in seen
        return ["float", bool(whole), list(s)]
    assert v.real == 0 and v.imag == float(s[:-1]) and "big" not in seen
    return ["imag", bool(whole), list(s)]


def result(fn, v):
    r, p, seen = v
    if fn == "number":
        r = None if r is None else num(r, seen)
    elif fn == "numberToken":
        n = seen.get("node")
        assert (n is None) == (r == 0)
        r = n and [num(n[0], seen), n[1], *n[2:]]
    elif fn == "runString":
        w, s, e, c = seen["make"]
        assert s == b"x" and c == 0
        r = [r, w, e, plain(seen.get("run"))]
    elif fn == "identifier":
        got = NAMES.pop("normalized", None)
        r = [plain(r), "import" in seen, got and plain(got[1])]
        assert got is None or got[0] == "NFKC"
    else:
        r = plain(r)
    return [r, plain(p)]
