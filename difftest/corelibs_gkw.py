"""Python/getargs.c, arguments with keywords: lean/PyLean/CoreLibs/Gkw against the C functions, called through corelibs_gkw_shim.c.

The objects, the units and the arguments behind a format are those of corelibs_gta.py. A case has a list of names of parameters, of which the first ones can be empty, a format with '|' and '$', a tuple or an
array of arguments, and keywords in a dict or in a tuple of names with their values behind the arguments. Keywords are left out, given twice, misspelt, made of another object with the same text, of a subclass
of str whose __str__() does something, or no str; none has a surrogate in its text. Some formats and lists of names are wrong. A parser is a new one, one with a ready tuple of names, or one that was used before."""

import importlib.util
import re
import subprocess
import sys
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common
import corelibs_gta as gta

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_gkw_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_gkw_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_gkw_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
gta.shim, gta.log = shim, shim.log
log, NULL = shim.log, shim.NULL
COUNT = {}


def parser(p):
    name = lambda t: "NULL" if t is None else t
    b = lambda i: "true" if i else "false"
    return "parser %s %s %s %s %d %d %d %s" % (name(p[0]), name(p[1]), b(p[2]), b(p[3]), p[4], p[5], p[6], "NULL" if p[7] is NULL else "[%s]" % ", ".join(p[7]))


def count(key, good):
    c = COUNT.setdefault(key, [0, 0])
    c[0] += 1
    c[1] += good


def call(o, vals):
    obj = lambda k: NULL if o.get(k) is None else vals[o[k]]
    val = lambda k: NULL if o.get(k) is None else o[k]
    if o["op"] == "unpack":
        r = shim.unpack(obj("args"), o["nargs"], obj("kw"), obj("kwnames"), val("f"), o["kwlist"], val("fname"), obj("kwtuple"), o["null"], o["minpos"], o["maxpos"], o["minkw"], o["varpos"], o["nbuf"])
        cells = ["-" if x is log else gta.oid(x, vals) for x in r[1]]
        count("unpack " + r[0], r[0] != "NULL")
        count("unpack", r[0] != "NULL")
        return "%s [%s] %s [%s] %s" % (r[0], ", ".join(cells), gta.exc(r[2]), ", ".join(r[3]), parser(r[4]))
    r, p = shim.kw(o["op"], obj("args"), obj("kw"), obj("kwnames"), o.get("nargs", 0), val("f"), val("kwlist"), gta.va_specs(o, vals), NULL if o.get("cur") is None else gta.XS[o["cur"]], val("fname"), obj("kwtuple"), o.get("null", False))
    count(o["op"], r[0] == 1)
    if type(r[2]) in (TypeError, SystemError):
        m = re.search("takes at (most|least)|takes (exactly|no)|missing required|by name|Did you mean|unexpected|keywords must|invalid keyword|specified twice|before|Empty|More|more|Unmatched|impossible<|bad argument", str(r[2]))
        count("text " + (m[0] if m else "of a unit"), 0)
    t = "%d [%s] %s [%s]" % (r[0], ", ".join(gta.out(x, vals) for x in r[1]), gta.exc(r[2]), ", ".join(r[3]))
    return t if p is None else t + " " + parser(p)


def run_python(case):
    names, vals = case["names"], []
    used = {int(v[-1]) & 255 for v in case["vals"] if v[0] in ("int", "isub")} | {b for v in case["vals"] if v[0] in ("bytes", "ba") for b in v[-1]} | {0, 1, 90, 255}
    shim.fill(next(b for b in range(165, 0, -1) if b not in used))
    for k, v in enumerate(case["vals"]):
        o = gta.make(k, v, names, vals) if v[0] != "cls" else type(vals[v[2]])
        vals.append(sys.intern(o) if k in case["interned"] else o)

    def __str__(self, acts=dict((k, a) for k, a in case["strs"])):
        k = next(i for i, v in enumerate(vals) if v is self)
        log.append("str %d" % k)
        a = acts[k]
        if a[0] == "exc":
            raise gta.XS[a[1]]
        return vals[a[1]]

    for k, _ in case["strs"]:
        type(vals[k]).__str__ = __str__
    res = []
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["error"] else "always")
        old = warnings._showwarnmsg
        warnings._showwarnmsg = gta.warned
        try:
            for o in case["ops"]:
                log.clear()
                res.append(call(o, vals))
            log.clear()
            return {"ok": res}
        finally:
            warnings._showwarnmsg = old


POOL = ["ab", "abc", "key", "keys", "value", "values", "encoding", "errors", "a", "b", "x", "é", "né", "name", "Name", "source", "mode", "loooooooooooooooooooooooooooooooooooooooooooooong"]


def word(rng):
    w = rng.choice(POOL)
    if rng.random() < 0.6:
        i = rng.randrange(len(w))
        w = rng.choice([w[:i] + w[i + 1 :], w[:i] + "z" + w[i:], w[:i] + w[i].upper() + w[i + 1 :]]) or "q"
    return w


def lone(v):
    """A str with a surrogate: the model has no such character in a text."""
    return v[0] == "str" and any(0xD800 <= c < 0xE000 for c in v[-1])


def key(g, rng, t, strs, interned, plain):
    """A str with this text: the shared one, another object, or one of a subclass"""
    c = [ord(x) for x in t]
    w = rng.random()
    if plain or w < 0.6 or len(t) < 2 and w < 0.85:
        k = next((i for i in interned if g.vals[i] == ["str", None, c]), None)
        if k is None:
            g.vals.append(["str", None, c])
            k = len(g.vals) - 1
            interned.append(k)
        return k
    if len(t) > 1 and w < 0.85:
        g.vals.append(["str", None, c])
        return len(g.vals) - 1
    g.vals.append(["str", g.name(), c])
    k = len(g.vals) - 1
    if rng.random() < 0.5:
        a = g.any() if rng.random() < 0.2 else None
        if a is None or lone(g.vals[a]):
            a = g.add(["str", None, [104, 105]])
        strs.append([k, ["exc", rng.randrange(3)] if rng.random() < 0.4 else ["val", a]])
    return k


def closed(f):
    level = 0
    for c in f:
        level = max(level + {"(": 1, ")": -1}.get(c, 0), 0)
    return level == 0


def gen_case(rng):
    plain = rng.random() < 0.1
    g = gta.Gen(rng, plain)
    ops, strs, interned = [], [], []
    for _ in range(rng.randrange(1, 4)):
        op = rng.choice(["kw", "kw", "kwS", "vakw", "vakwS", "arraykw", "arraykw", "fast", "fast", "fast2", "stackkw", "unpack", "unpack", "unpack"])
        array = op in ("arraykw", "stackkw") or op == "unpack" and rng.random() < 0.5
        good = rng.random() < 0.7
        n = rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5, 9, 10] if rng.random() < 0.2 else [1, 2, 2, 3, 3, 4])
        npos = rng.choice([0, 0, 0, 0, 1, 1, 2, n])
        npos = min(npos, n)
        names = [""] * npos + rng.sample(POOL, n - npos)
        if rng.random() < 0.02 and n:
            names[rng.randrange(n)] = ""
        g.hints = []
        easy = rng.random() < 0.45
        units = [rng.choice(["O", "O", "p", "i", "s", "U", "d", "z", "O!", "s*"]) if easy else g.unit() for _ in range(n)]
        # '|' before the parameter lo, '$' before the parameter hi
        lo = rng.randrange(n + 1) if rng.random() < 0.65 else None
        hi = rng.randrange(max(lo or 0, npos), n + 1) if rng.random() < 0.45 else None
        f = ""
        for i, u in enumerate(units + [None]):
            f += ("|" if i == lo else "") + ("$" if i == hi else "") + ("" if u is None else gta.flat(u))
        w = rng.random()
        if w < 0.05:
            i = rng.randrange(len(f) + 1)
            f = f[:i] + rng.choice(["|", "$", "$|", ",", "-", "x", "?", "(", ")", "e", "w", "i"]) + f[i:]
        elif w < 0.08 and units:
            f = f[: rng.randrange(len(f))]
        body = f
        if op in ("kw", "kwS", "vakw", "vakwS", "arraykw") and not closed(f):
            # The C code reads behind the end of a format when a tuple in it is not closed.
            return None
        w = rng.random()
        if w < 0.6:
            f += ":" + rng.choice(["f", "f", "name", "é", "c" * 199 + "é", "é" * 101, "d" * 230, ""])
        elif w < 0.72:
            f += ";" + rng.choice(["message", "", "(odd", "é", "m" * 600, "a:b"])
        fit = {"i": lambda: g.add(["int", str(rng.randrange(-9, 1000))]), "s": lambda: g.add(["str", None, [97, 98][: rng.randrange(3)]]), "d": g.flt, "O!": lambda: g.good("O!")}
        fit["U"] = fit["z"] = fit["s*"] = fit["s"]
        l = [fit.get(u, g.any)() if easy else g.arg(u) for u in units]
        # which parameters get an argument by position, by name, or none
        least = n if lo is None else lo
        w = rng.random()
        nargs = rng.randrange(npos if good else 0, (n if hi is None else max(hi, npos)) + 1) if good or w < 0.5 else rng.randrange(n + 1)
        kw = [[i, l[i]] for i in range(max(nargs, npos), n) if names[i] and (good and i < least or rng.random() < (0.5 if good else 0.6))]
        pos = l[:nargs]
        if not good and rng.random() < 0.1:
            pos += [g.any()]
        extra = []
        if not good:
            w = rng.random()
            if w < 0.35:
                extra.append(word(rng))
            elif w < 0.55 and nargs > npos:
                extra.append(names[rng.randrange(npos, nargs)])
            elif w < 0.6:
                extra.append("")
            if extra and kw and rng.random() < 0.6:
                kw.pop(rng.randrange(len(kw)))
        rng.shuffle(kw)
        pairs = [(names[i], a) for i, a in kw]
        for t in extra:
            pairs.insert(rng.randrange(len(pairs) + 1), (t, g.any()))
        keys = [[key(g, rng, t, strs, interned, good and rng.random() < 0.7), a] for t, a in pairs]
        texts = [t for t, _ in pairs]
        if array:
            if keys and rng.random() < 0.05:
                # the same name twice
                t = rng.randrange(len(keys))
                keys.append([key(g, rng, texts[t], strs, interned, False), g.any()])
        else:
            keys = [k for i, k in enumerate(keys) if texts[i] not in texts[:i]]
            if rng.random() < 0.03:
                keys.insert(rng.randrange(len(keys) + 1), [g.add(["int", "7"]), 0])
        o = {"op": op, "f": f, "kwlist": names, "cur": None}
        if array:
            o["nargs"] = len(pos)
            o["kwnames"] = g.add(["tup", None, [k for k, _ in keys]]) if keys or rng.random() < 0.3 else None
            o["args"] = g.add(["tup", None, pos + [a for _, a in keys]]) if pos or keys or op == "stackkw" or rng.random() < 0.5 else None
        else:
            o["args"] = g.add(["tup", g.sub(0.05), pos])
            o["kw"] = g.add(["dict", g.sub(0.05), keys]) if keys or rng.random() < 0.5 else None
        if op in ("fast", "fast2", "stackkw", "unpack"):
            o["null"] = rng.random() < 0.01
            o["fname"] = None
            o["kwtuple"] = None
            if rng.random() < 0.3 and names[npos:] and "" not in names[npos:]:
                o["kwtuple"] = g.add(["tup", None, [key(g, rng, t, strs, interned, True) for t in names[npos:]]])
        if op == "unpack":
            if rng.random() < 0.7:
                o["f"], o["fname"] = None, rng.choice(["f", "f", "name", "é" * 101, "d" * 230])
            maxpos = n if hi is None else hi
            minpos = min(least, maxpos)
            minkw = max(0, least - maxpos) if rng.random() < 0.8 else rng.randrange(n - maxpos + 1)
            varpos = rng.random() < 0.15
            if not good and rng.random() < 0.2:
                minpos, maxpos, minkw = sorted([rng.randrange(n + 1), rng.randrange(n + 1)]) + [0]
            if array and o["args"] is None:
                o["nargs"] = 0
            if not array:
                o["nargs"] = len(pos)
                if not pos and rng.random() < 0.3:
                    o["args"] = None
            o.update(minpos=minpos, maxpos=maxpos, minkw=minkw, varpos=int(varpos), nbuf=max(n, len(pos)))
            ops.append(o)
            continue
        va, letters = g.va(body)
        if len(va) > 24 or len(re.findall(r"e[st]|[szyw]\*|O&", body)) > 8:
            return None
        o.update(va=va, letters=letters)
        if plain and op != "fast2" and rng.random() < 0.6:
            o["cur"] = rng.randrange(3)
        w = rng.random()
        if w < 0.005:
            o["f"] = None
        elif w < 0.01:
            o["kwlist"] = None
        elif w < 0.02 and not array:
            o["args"] = None if rng.random() < 0.3 else g.any()
        elif w < 0.03 and not array:
            o["kw"] = g.any()
            if g.vals[o["kw"]][0] == "dict" and any(lone(g.vals[k]) for k, _ in g.vals[o["kw"]][-1]):
                return None
        elif w < 0.02 and array:
            o["kwnames"] = g.add(["list", []])
        elif w < 0.03 and op == "arraykw":
            o["args"], o["nargs"], o["kwnames"] = None, rng.randrange(2), None
        if op in ("fast", "fast2", "stackkw") and (o["f"] is None or o["kwlist"] is None):
            o["f"], o["kwlist"] = "", []
        ops.append(o)
    return {"mod": "corelibs", "fn": "gkw.run", "names": g.names, "vals": g.vals, "interned": interned, "strs": strs, "error": rng.random() < 0.2, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
