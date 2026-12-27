"""The cases of pygrammar_support_diff.py for readline_tokenizer.c, utf8_tokenizer.c and Python-tokenize.c."""

import atexit
import os
import tempfile

FNS = ["readString", "underflowReadline", "fromReadline", "fromUtf8", "iterNew", "tokenizerError", "currentLine", "colOffsets", "iterNext"]
ERR = ["StopIteration", "StopIteration", "SubStop", "ValueError", "KeyboardInterrupt", "KeyError"]
CHARS = [97, 98, 32, 233, 0x20ac, 0x1f40d, 0, 10, 13]
STRINGS = (3, 60, 63)
PROGRAM = ["first\n", "s\u00e9cond\n", "third"]
poke = None


class SubStop(StopIteration):
    pass


def program():
    """A file for PyErr_ProgramTextObject."""
    fd, name = tempfile.mkstemp(prefix="pygrammar")
    os.write(fd, "".join(PROGRAM).encode())
    os.close(fd)
    atexit.register(os.unlink, name)
    return name


FILE = program()


def exc(name):
    c = {"SubStop": SubStop}.get(name) or getattr(__builtins__, name, None) or __builtins__[name]
    return {"mro": [k.__name__ for k in c.__mro__], "msg": "7"}


def text(rng, n=5, nul=True):
    return [c for c in (rng.choice(CHARS) for _ in range(rng.randint(0, n))) if nul or c]


def utf8(cs):
    return list("".join(map(chr, cs)).encode("utf-8", "surrogatepass"))


def tokens(rng, st, many):
    """A buffer with a token in it, at character boundaries: line_start, multi_line_start, start and end."""
    def words(n):
        return [c for c in text(rng, n, False) if c != 10]
    a, t, b = words(4), words(4), words(3)
    first = rng.choice([[], [233, 10]])
    before = []
    if many:
        before, t = a + t + [10], words(4)
        mem = utf8(first + before + t + b)
        ls = len(utf8(first + before))
        start, stop = len(utf8(first + a)), ls + len(utf8(t))
    else:
        mem = utf8(first + a + t + b)
        ls = len(utf8(first))
        start = ls + len(utf8(a))
        stop = start + len(utf8(t))
    mem += rng.choice([[10], [10], [13, 10]])
    st.update(mem=mem, buf=0, lineStart=ls, multiLineStart=len(utf8(first)), inp=len(mem), cur=stop, start=start)
    return start, stop, a, a + t + b


def gen(rng, fn, st):
    st["encoding"] = rng.choice([None, None, "utf-8", "latin-1", "nope"])
    st["encoding"] = st["encoding"] and list(st["encoding"].encode())
    if rng.random() < .1:
        st["err"] = None
    if fn in ("readString", "underflowReadline"):
        st["modeIndex"] = rng.choice([0, 0, 0, 1])
        st["mem"] = [c for c in st["mem"]][:st["inp"]]
        st["buf"] = 0   # what _PyTokenizer_error_ret frees
        right = st["encoding"] is None
        k = rng.random()
        a = {"ensure": [int(rng.random() < .8), rng.choice([10, 10, 10, 17])], "poke": rng.choice([None, None, None, 77])}
        if k < .15:
            a["ret"] = {"exc": exc(rng.choice(ERR))}
        elif k < .2:
            a["ret"] = {"other": 1}
        elif (k < .25) != right:
            cs = text(rng) + rng.choice([[10], [10], [], [0xd800], [13, 10]])
            a["ret"] = {"str": cs}
        else:
            a["ret"] = {"bytes": utf8(text(rng)) + rng.choice([[10], [10], [], [0xff], [0xe2, 0x82]])}
        return a
    if fn in ("fromReadline", "iterNew"):
        a = {"enc": rng.choice([None, list(b"utf-8"), list(b"nope"), []]), "x": rng.randint(0, 1), "y": rng.randint(0, 1)}
        if fn == "iterNew" and rng.random() < .3:
            a["exc"] = exc("ValueError")
        return a
    if fn == "fromUtf8":
        return {"s": utf8(text(rng, 7, False)) + rng.choice([[], [0xff]]), "x": rng.randint(0, 1), "y": rng.randint(0, 1)}
    many = rng.random() < .3
    start, stop, before, line = tokens(rng, st, many)
    st["done"] = rng.choice([10, 10, 10, 11])
    st["lineno"] = rng.randint(0, 5)
    a = {"done": int(rng.random() < .1), "last": rng.choice([st["lineno"], 1, 2]), "lastEnd": rng.randint(0, 3), "diff": rng.randint(0, 3),
         "line": rng.choice([None, line, line, text(rng)])}
    if fn == "tokenizerError" or (fn == "iterNext" and rng.random() < .15):
        st["done"] = rng.choice([10, 11, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29])
        a["type"] = 67
        if rng.random() < .3:
            st["filename"] = list(map(ord, FILE))
        a["prog"] = [list(map(ord, FILE)), [list(map(ord, l)) for l in PROGRAM]]
        if rng.random() < .1:
            st["done"], st["inp"] = 11, 0
            st["buf"] = rng.randint(0, 1)
        elif rng.random() < .2:   # what _PyTokenizer_error_ret leaves
            st.update(null=True, buf=0, cur=0, inp=0, mem=[], start=None, lineStart=0, multiLineStart=0)
        elif rng.random() < .05:
            st["buf"] = st["inp"]
        if fn == "iterNext" and rng.random() < .3:
            a["exc"] = exc("KeyError" if rng.random() < .5 else "ValueError")
        return a
    if fn == "currentLine":
        a.update(p=st["lineStart"], size=rng.randint(0, st["inp"] - st["lineStart"]), ch=rng.randint(0, 1))
        return a
    if fn == "colOffsets":
        good = rng.random() < .7
        l = st["lineno"]
        p = st["multiLineStart"] if many else st["lineStart"]
        full = bytes(st["mem"][p:st["inp"]]).decode()
        a.update(p=p, l=l - many, el=l, ch=rng.randint(0, 1), start=start, stop=stop, text=list(map(ord, full)), c0=rng.choice([-1, 0, 5]), e0=rng.choice([-1, 7]))
        if good:
            a["diff"] = len(utf8(before)) - len(before)
        else:
            a["start"] = rng.randint(p, start)
            a["stop"] = rng.randint(max(a["start"], st["lineStart"]) if rng.random() < .8 else a["start"], max(stop, a["start"]))
        if rng.random() < .15 and st["lineStart"]:   # a token before line_start
            a["p"] = st["lineStart"]
            a["start"] = rng.randint(0, a["p"] - 1)
            a["stop"] = rng.randint(a["start"], a["p"] - 1 if a["l"] == a["el"] or rng.random() < .5 else st["inp"])
        if rng.random() < .1:
            a["start"] = a["stop"] = None
        return a
    st["extra"] = rng.random() < .6
    st["implicitNewline"] = rng.random() < .3
    a["type"] = rng.choice([0, 0, 1, 2, 4, 4, 5, 6, 6, 7, 20, 54, 55, 59, 61, 65, 66, 66, 67]) if not many else rng.choice(STRINGS)
    a.update(start=start, stop=stop)
    if a["last"] == st["lineno"]:   # the line that was kept is this one
        p = st["multiLineStart"] if many else st["lineStart"]
        a["line"] = list(map(ord, bytes(st["mem"][p:st["inp"]]).decode()))
    if a["type"] == 4 and st["implicitNewline"]:   # the lexer's text is then empty or a carriage return
        a["stop"] = start + (st["mem"][start] == 13)
    if a["type"] == 67:
        a["exc"] = exc("ValueError")
    elif rng.random() < .2 or a["type"] in (0, 6):   # the tokens at the end have no text
        a["start"] = a["stop"] = None
    elif a["type"] != 4 and rng.random() < .05:
        a["stop"] = rng.randint(start, stop)
    return a


def to_args(a, classes):
    out = {}
    for k, v in a.items():
        if k == "exc":
            v = v and classes[v["mro"][0]](v["msg"])
        elif k in ("line", "text"):
            v = None if v is None else "".join(map(chr, v))
        elif k == "ensure":
            v = tuple(v)
        elif k == "ret":
            def readline(v=v):
                if a["poke"] is not None:
                    poke(a["poke"])
                if "exc" in v:
                    raise {**classes, "SubStop": SubStop, "StopIteration": StopIteration}[v["exc"]["mro"][0]](v["exc"]["msg"])
                return bytes(v["bytes"]) if "bytes" in v else "".join(map(chr, v["str"])) if "str" in v else 5
            k, v = "readline", readline
        elif k == "prog":
            continue
        elif isinstance(v, list):
            v = bytes(v)
        out[k] = v
    if "readline" not in out:
        out["readline"] = len
    return out


def plain(v):
    if isinstance(v, (bytes, tuple, list)):
        return [plain(x) for x in v]
    return list(map(ord, v)) if isinstance(v, str) else v


def result(fn, v):
    r, _, seen = v
    r = plain(r)
    return [r, plain(seen["from"])] if fn == "iterNew" else r
