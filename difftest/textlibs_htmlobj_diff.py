"""Differential test of html.escape, html._replace_charref and html.unescape over arbitrary arguments (`TextLibs/HtmlObj.lean`):
str, builtin objects and scripted objects whose `replace`, `__bool__`, `group` and `__contains__` log their call and give any
outcome, with several values of sys.set_int_max_str_digits and tables in the place of html5.
"""

import html
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main, py_result  # noqa: E402
from textlibs_diff import HtmlArea  # noqa: E402


class Err(Exception):
    pass


EXC = {c.__name__: c for c in (ValueError, TypeError, AttributeError, KeyError, IndexError, KeyboardInterrupt, OSError, RuntimeError, Err)}
BUILTIN = {"int": 5, "NoneType": None, "list": [], "dict": {}, "float": 1.5, "tuple": (), "memoryview": memoryview(b"&"), "object": object()}
NAMES = ["PL", "é", "a'b", "x" * 199, "x" * 200, "x" * 250, "é" * 120, "x" + "é" * 120, "€" * 80, "𝒳" * 60]
TABLES = [{"am": "\x01", "amp": "&", "amp;": "&"}, {}, {"a": "1", "ab": "", "abc": "23"}, {"x;": "y", "xx": "z&amp;"}]
LOG = []


def cps(t):
    return [ord(c) for c in t]


def txt(l):
    return "".join(map(chr, l))


def raising(rng):
    return {"raise": [rng.choice(list(EXC)), rng.choice(["x", "", "é"])]}


def text(rng):
    if rng.random() < 0.4:
        return "".join(rng.choice("&&<>\"'a;\ud800é") for _ in range(rng.randint(0, 8)))
    return "".join(HtmlArea.piece(rng) for _ in range(rng.randint(0, 5)))


def gen_escape(rng):
    c = {"mod": "textlibs", "fn": "html.o_escape", "tape": []}
    r = rng.random()
    if r < 0.4:
        c["v"] = {"s": cps(text(rng))}
    elif r < 0.55:
        c["v"] = rng.choice([{"bytes": rng.randint(0, 1)}, {"noreplace": rng.choice(list(BUILTIN))}])
    else:
        c["v"] = {"obj": 1}
        for _ in range(rng.randint(0, 6)):
            r = rng.random()
            c["tape"].append({"obj": 1} if r < 0.6 else {"s": cps(text(rng))} if r < 0.72 else raising(rng) if r < 0.85
                             else {"noreplace": rng.choice(list(BUILTIN))})
    r = rng.random()
    if r > 0.2:
        c["quote"] = {"b": rng.random() < 0.6} if r < 0.85 else raising(rng)
    return c


def ints(g):
    """What int does with text that is not all digits of its base: a parameter of the model."""
    out = []
    for base, d in ((16, g[2:].rstrip(";")), (10, g[1:].rstrip(";"))):
        if not (d and all(c in "0123456789" + "abcdefABCDEF" * (base == 16) for c in d)):
            try:
                r = {"n": int(d, base)}
            except ValueError as e:
                r = {"raise": ["ValueError", str(e)]}
            out.append([base, cps(d), r])
    return out


def group(rng):
    r = rng.random()
    if r < 0.45:
        return HtmlArea.piece(rng)[1:]
    if r < 0.6:
        return "".join(rng.choice("ampbcx;") for _ in range(rng.randint(0, 6)))
    if r < 0.8:
        return "#" + rng.choice(["", "", "x", "X"]) + str(rng.randint(0, 300)) + ";" * rng.randint(0, 3)
    if r < 0.9:
        n = rng.choice([0x10000 * rng.randint(0, 17) + rng.randint(-3, 2), rng.randint(0xd7f0, 0xe010), rng.randint(0xfdc8, 0xfdf8)])
        return f"#x{max(n, 0):x};"
    return "#" + "".join(rng.choice("xX0159aF-+_ ;\u0663\n") for _ in range(rng.randint(0, 6))) + rng.choice(["", "", "-" + "9" * 40, "_0"])


def gen_case(rng):
    if rng.random() < 0.35:
        return gen_escape(rng)
    c = {"mod": "textlibs", "fn": rng.choice(["html.o_charref", "html.o_unescape"]), "ints": [],
         "limit": rng.choice([4300, 4300, 4300, 0, 640, 4299, 5000])}
    if rng.random() < 0.3:
        c["table"] = [[cps(k), cps(v)] for k, v in rng.choice(TABLES).items()]
    if c["fn"] == "html.o_charref":
        if rng.random() < 0.05:
            c["group"] = raising(rng)
        else:
            g = group(rng)
            c["group"], c["ints"] = {"s": cps(g)}, ints(g) if g[:1] == "#" else []
        return c
    if rng.random() < 0.7:
        c["a"] = {"s": cps(text(rng) + rng.choice(["", "", "&#" + rng.choice("01") * rng.choice([640, 641, 4299, 4300, 4301, 5001])]))}
    else:
        r = rng.random()
        view = {"text": cps(text(rng))} if r < 0.5 else {"buffer": 1} if r < 0.7 else {"other": rng.choice(NAMES)}
        c["a"] = {"contains": raising(rng) if rng.random() < 0.2 else {"b": rng.random() < 0.7}, "view": view}
    return c


def outcome(o, give):
    if "raise" in o:
        raise EXC[o["raise"][0]](o["raise"][1])
    return give(o)


class Quote:
    def __init__(self, o):
        self.o = o

    def __bool__(self):
        LOG.append("bool")
        return outcome(self.o, lambda o: o["b"])


class Scripted:
    def __init__(self, tape):
        self.tape = list(tape)

    def replace(self, old, new):
        LOG.append([cps(old), cps(new)])
        return outcome(self.tape.pop(0), lambda o: value(o, self)) if self.tape else self


def value(o, scripted):
    return txt(o["s"]) if "s" in o else BUILTIN[o["noreplace"]] if "noreplace" in o else b"a&" if "bytes" in o else scripted


class Match:
    def __init__(self, o):
        self.o = o

    def group(self, n):
        assert n == 1
        LOG.append("group")
        return outcome(self.o, lambda o: txt(o["s"]))


def container(a):
    def contains(self, x):
        assert x == "&"
        LOG.append("contains")
        return outcome(a["contains"], lambda o: o["b"])

    v = a["view"]
    base, args, name = (str, (txt(v["text"]),), "S") if "text" in v else (bytearray, (b"&amp;",), "B") if "buffer" in v else (object, (), v["other"])
    return type(name, (base,), {"__contains__": contains})(*args)


def caught(thunk):
    try:
        return py_result(thunk)
    except KeyboardInterrupt as e:
        return {"exc": "KeyboardInterrupt", "msg": str(e)}


def message(r):
    """str() of a KeyError is the repr of its argument."""
    if r.get("exc") == "KeyError":
        r["msg"] = {repr(m): m for m in ("x", "", "é")}[r["msg"]]
    return r


def run_python(c):
    LOG.clear()
    if c["fn"] == "html.o_escape":
        x = Scripted(c["tape"])
        v = value(c["v"], x)

        def enc(r):
            return cps(r) if type(r) is str else "obj" if r is x else "builtin"
        r = caught(lambda: enc(html.escape(v, Quote(c["quote"])) if "quote" in c else html.escape(v)))
        return {"ok": {"r": message(r), "log": list(LOG)}}
    saved, limit = html._html5, sys.get_int_max_str_digits()
    if "table" in c:
        html._html5 = {txt(k): txt(v) for k, v in c["table"]}
    sys.set_int_max_str_digits(c["limit"])
    try:
        if c["fn"] == "html.o_charref":
            r = caught(lambda: cps(html._replace_charref(Match(c["group"]))))
        else:
            a = txt(c["a"]["s"]) if "s" in c["a"] else container(c["a"])

            def enc(r):
                return "same" if r is a else cps(r)
            r = caught(lambda: enc(html.unescape(a)))
            # with no match re gives the text back: the model has it as text, for an exact str the same value
            if r == {"ok": "same"} and ("s" in c["a"] and "&" in a):
                r = {"ok": cps(a)}
    finally:
        html._html5 = saved
        sys.set_int_max_str_digits(limit)
    return {"ok": {"r": message(r), "log": list(LOG)}}


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=20000)
