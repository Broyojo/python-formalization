"""Difftest for importlib.metadata's text bodies (lean/PyLean/ImportSys/Meta*.lean): the
entry-point pattern and extras, Sectioned.read/section_pairs, Pair.parse, Prepared.normalize and
legacy_normalize, _name_from_stem, FileHash, requires.txt conversion, EntryPoints._from_text,
str.split for top_level.txt, re.split(r'\\s+') of Message.json, Lookup.__init__/search,
_topmost/_get_toplevel_name (PackagePath's parts and str, and all_suffixes(), passed as input).
Strings travel as lists of code points."""

import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common  # noqa: E402

from importlib.metadata import (EntryPoint, EntryPoints, FileHash, PathDistribution,  # noqa: E402
                                Prepared, Distribution, Sectioned, Lookup, PackagePath,
                                _topmost, _get_toplevel_name)
import importlib.machinery  # noqa: E402
from importlib.metadata._collections import Pair  # noqa: E402

ALPHA = list("aZz_.-:[]  \t\n\r#=@/,;!0") + ["\x1c", "\x85", " ", " ", "　",
         "é", "İ", "ẞ", "Σ", "ς", "٠", "²", "ǅ",
         "K", "\U0001d400", "ͅ", "ß", "x", "y", "E", "Q"]
WORDS = ["mod", "pkg.mod", "a", "x_y", "Foo", "été", "1x", "._", "a..b", "Bar.Baz",
         "A--B", "ΣΣ", "x__.-y"]
SUFFIX = [".dist-info", ".egg-info", ".DIST-INFO", ".egg", "-1.0.dist-info", "-x-y.egg-info",
          ".egg-info.x", ""]


def cps(s):
    return [ord(c) for c in s]


def rstr(rng, n=None):
    n = rng.randrange(0, 9) if n is None else n
    return "".join(rng.choice(ALPHA) for _ in range(n))


def ws(rng):
    return rng.choice(["", "", " ", "  ", "\t", "　", "\n", " \n"])


def ep_value(rng):
    k = rng.randrange(6)
    if k == 0:
        return rstr(rng, rng.randrange(0, 14))
    s = rng.choice(WORDS) + (rstr(rng, 1) if rng.random() < 0.2 else "")
    if rng.random() < 0.7:
        s += ws(rng) + ":" + ws(rng) + rng.choice(WORDS + [""]) + ws(rng)
    if rng.random() < 0.6:
        inner = ", ".join(rng.choice(WORDS) for _ in range(rng.randrange(0, 3)))
        s += ("[" + inner + rng.choice(["", "]", "] [y", "\n"]) + "]" + ws(rng)
              + rng.choice(["", "", "x", "]", "\n"]))
    if rng.random() < 0.2:
        s = rstr(rng, 2) + s
    if rng.random() < 0.15:
        # trailing text after whitespace, which `$` must reject ('m x', 'm:a :')
        s += rng.choice([" ", "\t", "  ", "\n"]) + rng.choice(WORDS + [":", "]", "x", "[", ""])
    return s


def text_block(rng):
    lines = []
    for _ in range(rng.randrange(0, 7)):
        k = rng.randrange(7)
        if k == 0:
            lines.append(ws(rng) + "[" + rng.choice(WORDS + ["", "x:m", ":py>3", "e:", "a:b:c", "[x"])
                         + rng.choice(["]", "]]", ""]) + ws(rng))
        elif k == 1:
            lines.append(rng.choice(WORDS) + ws(rng) + "=" + ws(rng) + ep_value(rng))
        elif k == 2:
            lines.append("#" + rstr(rng, 3))
        elif k == 3:
            lines.append(rstr(rng))
        elif k == 4:
            lines.append(rng.choice(WORDS) + rng.choice(["", "@ http://x", ">=1", " ; os_name"]))
        else:
            lines.append(ws(rng))
    return rng.choice(["\n", "\r\n", "\r", "\x85", " "]).join(lines) + rng.choice(["", "\n"])


SEGS = ["foo", "a", ".py", "x.pyc", "b.abi3.so", "c.so", "__init__.py", ".", "..", "",
        "d.cpython-315-x86_64-linux-gnu.so", "e.pth", "f.dist-info", ".abi3t.so", "é.py", "g.abi3-x86_64-linux-gnu.so",
        "h.PY", "so", ".so", "i.py.so", "j.tar.gz"]

FNS = ["md_top", "md_ep", "md_ep", "md_norm", "md_stem", "md_fh", "md_pair", "md_sp", "md_read", "md_reqs",
       "md_eps", "md_split", "md_kw", "md_lookup", "md_qm", "mds", "mds", "mds", "mds", "mds"]

# --- mds: bodies over scripted objects (importsys_res.Obj: every callback logged) -----------

import importsys_res as R  # noqa: E402
import operator  # noqa: E402
from importlib.metadata import MetadataNotFound  # noqa: E402
from importlib.metadata._itertools import bucket  # noqa: E402

R.EXC["MetadataNotFound"] = MetadataNotFound
MDS_EXC = [["ValueError", "v"], ["RuntimeError", "r"], ["StopIteration", ""],
           ["FileNotFoundError", "f"], ["MetadataNotFound", "m"], ["TypeError", "t"]]
MDS_KEYS = [{"s": "a"}, {"s": "b"}, {"s": "c"}, None, True, False]
MDS_OPS = ["bucket", "bucket", "prefer"]


def VAL(v):
    """The validator function of the `bucket` cases: no user code."""
    return v in ("a", True)


def mds_out(rng, vals, p_raise):
    if rng.random() < p_raise:
        return {"r": rng.choice(MDS_EXC)}
    return {"v": rng.choice(vals)}


def gen_mds(rng, c):
    op = rng.choice(MDS_OPS)
    c["op"] = op
    n = rng.randrange(1, 7)
    items = [{"o": 1 + i} for i in range(n)]
    objs = [{"a": {}, "items": [{"v": x} if rng.random() < 0.93 else {"r": rng.choice(MDS_EXC)}
                                for x in items]}]
    if rng.random() < 0.1:
        objs[0]["items"] = []
    for _ in range(n):
        sc = {"a": {}}
        if op == "bucket":
            if rng.random() < 0.95:
                sc["a"]["name"] = mds_out(rng, MDS_KEYS, 0.08)
        else:
            if rng.random() < 0.95:
                sc["a"]["metadata"] = mds_out(rng, [{"s": "md"}], 0.45)
        objs.append(sc)
    # a scripted validator object (call result fixed, its truth logged)
    objs.append({"a": {}, "call": mds_out(rng, [True, False, {"s": "a"}, {"s": ""}, None], 0.1),
                 "bool": {"v": rng.random() < 0.8} if rng.random() < 0.9 else {"r": rng.choice(MDS_EXC)}})
    c["objs"] = objs
    r = rng.random()
    c["valid"] = None if r < 0.4 else "VAL" if r < 0.75 else {"o": len(objs) - 1}
    seq = []
    ngen = 0
    for _ in range(rng.randrange(1, 12)):
        if op == "prefer":
            seq.append(["pnext"])
            continue
        k = rng.random()
        if k < 0.25 or ngen == 0 and k < 0.4:
            seq.append(["get", rng.choice(MDS_KEYS)])
            ngen += 1
        elif k < 0.55 and ngen:
            seq.append(["next", rng.randrange(ngen)])
        elif k < 0.7:
            seq.append(["in", rng.choice(MDS_KEYS)])
        elif k < 0.78:
            seq.append(["iter"])
        else:
            seq.append(["inext"])
    c["seq"] = seq


def mds_exc(e):
    return f"!{type(e).__name__}:{e}"


def run_mds(c):
    R.OBJS.clear()
    for i, sc in enumerate(c["objs"]):
        R.OBJS.append(R.Obj(i, sc))
    R.LOG.clear()
    res = []
    v = c["valid"]
    validator = None if v is None else VAL if v == "VAL" else R.val(v)
    try:
        if c["op"] == "prefer":
            b = Distribution._prefer_valid(R.OBJS[0])
        else:
            b = bucket(R.OBJS[0], key=operator.attrgetter("name"), validator=validator)
    except Exception as e:
        return {"ok": {"log": list(R.LOG), "res": [mds_exc(e)]}}
    gens, itg = [], None
    for op in c["seq"]:
        try:
            if op[0] == "pnext":
                res.append(R.enc(next(b)))
            elif op[0] == "get":
                g = b[R.val(op[1])]
                gens.append(g)
                res.append("gen" if type(g).__name__ == "generator" else "empty")
            elif op[0] == "next":
                res.append(R.enc(next(gens[op[1]])))
            elif op[0] == "in":
                res.append(R.enc(R.val(op[1]) in b))
            elif op[0] == "iter":
                itg = iter(b)
                res.append("it")
            elif op[0] == "inext":
                res.append("skip" if itg is None else R.enc(next(itg)))
        except StopIteration:
            res.append("end")
        except Exception as e:
            res.append(mds_exc(e))
    return {"ok": {"log": list(R.LOG), "res": res}}


def gen_case(rng):
    fn = rng.choice(FNS)
    if os.environ.get("META_ONLY"):
        fn = os.environ["META_ONLY"]
    c = {"mod": "importsys", "fn": fn}
    if fn == "mds":
        gen_mds(rng, c)
        return c
    if fn == "md_ep":
        t = ep_value(rng)
    elif fn == "md_norm":
        t = rng.choice(["", rng.choice(WORDS)]) + rstr(rng, rng.randrange(0, 12))
    elif fn == "md_stem":
        t = (rng.choice(["", ".", "..", "a/", "x/."]) + rng.choice(WORDS + [rstr(rng, 3)])
             + rng.choice(SUFFIX))
    elif fn in ("md_fh", "md_pair", "md_qm"):
        t = rstr(rng, rng.randrange(0, 10))
    elif fn in ("md_sp", "md_read", "md_reqs", "md_eps"):
        t = text_block(rng)
    elif fn == "md_top":
        t = rng.choice(["", "", "", "/", "//", "./"]) + "/".join(rng.choice(SEGS) for _ in range(rng.randrange(0, 4)))
        p = PackagePath(t)
        c["parts"] = [cps(x) for x in p.parts]
        c["s"] = cps(str(p))
        c["sfx"] = [cps(x) for x in importlib.machinery.all_suffixes()]
    elif fn in ("md_split", "md_kw"):
        t = rstr(rng, rng.randrange(0, 12))
    else:
        t = rng.choice(["/a/site", "x.egg", "/p/Foo-1.0.egg", "/p/A.B.EGG", "", "b-c.egg", "/q/.egg"])
        c["children"] = [cps(rng.choice(WORDS + ["EGG-INFO", "egg-info", "x-1"]) + rng.choice(SUFFIX))
                         for _ in range(rng.randrange(0, 6))]
        c["name"] = None if rng.random() < 0.2 else cps(rng.choice(WORDS + ["", "x-1", "X_1"]))
    c["t"] = cps(t)
    return c


def run_python(c):
    if c["fn"] == "mds":
        return run_mds(c)
    t = "".join(map(chr, c["t"]))
    fn = c["fn"]
    try:
        if fn == "md_ep":
            ep = EntryPoint("n", t, "g")
            g = ep._match
            return {"ok": [cps(g.module), None if g.attr is None else cps(g.attr),
                           None if g.extras is None else cps(g.extras), [cps(x) for x in ep.extras]]}
        if fn == "md_norm":
            return {"ok": [cps(Prepared.normalize(t)), cps(Prepared.legacy_normalize(t))]}
        if fn == "md_stem":
            r = PathDistribution._name_from_stem(t)
            return {"ok": None if r is None else cps(r)}
        if fn == "md_fh":
            h = FileHash(t)
            return {"ok": [cps(h.mode), cps(h.value), cps(repr(h))]}
        if fn == "md_pair":
            p = Pair.parse(t)
            return {"ok": [cps(p.name), cps(p.value)]}
        if fn == "md_sp":
            return {"ok": [[cps(s.name), cps(s.value.name), cps(s.value.value)]
                           for s in Sectioned.section_pairs(t)]}
        if fn == "md_read":
            def enc(p):
                return [None if p.name is None else cps(p.name), cps(p.value)]
            return {"ok": [[enc(p) for p in Sectioned.read(t)],
                           [enc(p) for p in Sectioned.read(t, filter_=Sectioned.valid)]]}
        if fn == "md_reqs":
            return {"ok": [cps(r) for r in Distribution._deps_from_requires_text(t)]}
        if fn == "md_eps":
            return {"ok": [[cps(e.name), cps(e.value), cps(e.group)] for e in EntryPoints._from_text(t)]}
        if fn == "md_split":
            return {"ok": [cps(x) for x in t.split()]}
        if fn == "md_kw":
            return {"ok": [cps(x) for x in re.split(r"\s+", t)]}
        if fn == "md_qm":
            return {"ok": cps(list(Distribution._convert_egg_info_reqs_to_simple_reqs(
                [Pair(t, "")]))[0])}
        if fn == "md_top":
            p = PackagePath(t)
            r = _get_toplevel_name(p)
            tm = _topmost(p)
            return {"ok": [cps(r), None if tm is None else cps(tm)]}
        if fn == "md_lookup":
            children = ["".join(map(chr, x)) for x in c["children"]]

            class FP:
                root = t

                def children(self):
                    return children

                def joinpath(self, child):
                    return child

            name = None if c["name"] is None else "".join(map(chr, c["name"]))
            return {"ok": [cps(x) for x in Lookup(FP()).search(Prepared(name))]}
    except ValueError as e:
        if fn in ("md_ep", "md_eps") and len(e.args) == 2 and e.args[0].startswith("Invalid object"):
            return {"exc": "ValueError", "msg": "args-ok"}
        return {"exc": type(e).__name__, "msg": str(e)}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    raise AssertionError(fn)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
