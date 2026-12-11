"""Difftest for importlib.metadata's text bodies (md2_foldx: RawPolicy.fold's f-string order;
md2_foldsub: RawPolicy.fold of a str subclass value, its own splitlines override called or not;
md2_tli: _top_level_inferred, import inspect blocked or not, before .parts is read;
md2_iter: list(Message(orig)), Message.__iter__ over the repaired headers) (lean/PyLean/ImportSys/Meta*.lean): the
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
       "md_eps", "md_split", "md_kw", "md_lookup", "md_qm", "mds", "mds", "mds", "mds", "mds",
       "md2_fold", "md2_fold", "md2_repair", "md2_repair", "md2_split", "md2_split", "md2_split",
       "md2_lower", "md2_pdnorm", "md2_pdnorm", "md2_foldx", "md2_foldx", "md2_iter", "md2_iter",
       "md2_foldsub", "md2_foldsub", "md2_tli", "md2_tli"]

# --- md2: RawPolicy.fold, Message(orig), FoldedCase.split/lower, PathDistribution._normalized_name
MD2_TXT = list("ab \t\n\r") + ["        ", "\n        ", "\n    ", "\x0b", "\x1c", "\x85", "\u2028",
                                    "\u3000", "x", "Y", "é"]
SPLIT_TXT = list("aAbBxXoO .-_ ") + ["\u3000", "٠", "²", "é"]
SPLIT_SP = ["", "x", "X", "o", "ab", ".", "a.b", " ", "Bx", "zz"]
SPLIT_MX = [0, 0, 1, 2, 3, -1, -5, 2**63 - 1, 2**63, -2**63, -2**63 - 1, True, False, None, {"o": 1}]


def md2_text(rng, n):
    return "".join(rng.choice(MD2_TXT) for _ in range(n))


def gen_md2(rng, c, fn):
    if fn == "md2_fold":
        c["ls"] = rng.choice(["\n", "\n", "\r\n", "", "X\n"])
        c["name"] = rng.choice(WORDS)
        c["t"] = md2_text(rng, rng.randrange(0, 8))
    elif fn == "md2_foldx":
        c["ls"] = rng.choice(["\n", "\r\n", "", "X\n"])
        c["bad2"] = rng.random() < 0.5
        c["name"] = rng.choice([rng.choice(WORDS), {"o": 2}, {"o": 3}])
        c["t"] = md2_text(rng, rng.randrange(0, 8))
    elif fn == "md2_foldsub":
        c["ls"] = rng.choice(["\n", "\r\n", "", "X\n"])
        c["name"] = rng.choice(WORDS)
        c["t"] = md2_text(rng, rng.randrange(0, 8))
        c["mode"] = rng.choice(["plain", "super", "ov", "ov", "raise", "bad"])
        c["ov"] = [md2_text(rng, rng.randrange(0, 4)) for _ in range(rng.randrange(0, 4))]
    elif fn == "md2_tli":
        c["block"] = rng.random() < 0.5
        c["sfx"] = importlib.machinery.all_suffixes()
        pps = []
        for _ in range(rng.randrange(0, 5)):
            t = rng.choice(["", "", "/", "./"]) + "/".join(rng.choice(SEGS) for _ in range(rng.randrange(0, 4)))
            p = PackagePath(t)
            pps.append([t, list(p.parts), str(p)])
        c["pps"] = pps
        k = rng.randrange(5)
        if k == 0:
            c["files"] = None
        elif k == 1:
            c["files"] = rng.choice(WORDS + [""])
        else:
            c["files"] = [rng.choice(WORDS) if (rng.random() < 0.15 or not pps) else {"o": rng.randrange(len(pps))}
                          for _ in range(rng.randrange(0, 6))]
        c["t"] = ""
    elif fn in ("md2_repair", "md2_iter"):
        hs = []
        for _ in range(rng.randrange(0, 5)):
            r = rng.random()
            k = rng.choice(WORDS)
            if r < 0.04:
                hs.append([k])
            elif r < 0.08:
                hs.append([k, md2_text(rng, 2), "z"])
            else:
                hs.append([k, md2_text(rng, rng.randrange(0, 8))])
        c["hs"] = hs
        c["pay"] = rng.choice(["", "", md2_text(rng, rng.randrange(0, 6))])
        c["t"] = ""
    elif fn == "md2_split":
        c["t"] = "".join(rng.choice(SPLIT_TXT) for _ in range(rng.randrange(0, 10)))
        r = rng.random()
        c["sp"] = (rng.choice(SPLIT_SP) if r < 0.85 else {"o": 0} if r < 0.92 else 5 if r < 0.96 else None)
        c["mx"] = rng.choice(SPLIT_MX)
    elif fn == "md2_lower":
        c["t"] = rstr(rng, rng.randrange(0, 10))
    elif fn == "md2_pdnorm":
        c["t"] = rng.choice(WORDS + ["", "x-1", "X__y"]) + rstr(rng, rng.randrange(0, 3))
        p = (rng.choice(["", "/a/", "x/", "./", "/"]) + rng.choice(WORDS + ["", "-"])
             + rng.choice(SUFFIX + ["/", "//"]))
        c["p"] = str(Path(p))


def md2_val(j):
    if isinstance(j, dict):
        return b"b" if j["o"] == 0 else 1.5
    return j


def enc2(x):
    if isinstance(x, str):
        return cps(x)
    if isinstance(x, (list, tuple)):
        return [enc2(y) for y in x]
    return x


def run_md2(c):
    r = run_md2_raw(c)
    if "ok" in r:
        r["ok"] = enc2(r["ok"])
    return r


def run_md2_raw(c):
    from importlib.metadata._adapters import RawPolicy, Message
    from importlib.metadata._text import FoldedCase
    import email.message
    fn = c["fn"]
    t = "".join(map(chr, c["t"])) if isinstance(c["t"], list) else c["t"]
    try:
        if fn == "md2_fold":
            return {"ok": RawPolicy().clone(linesep=c["ls"]).fold(c["name"], t)}
        if fn == "md2_foldx":
            reads = []
            ls, bad2 = c["ls"], c["bad2"]

            class P(RawPolicy):
                @property
                def linesep(self):
                    reads.append(1)
                    if len(reads) > 1 and bad2:
                        raise ValueError("ls2")
                    return ls

            class Nm:
                def __init__(self, bad):
                    self.bad = bad

                def __format__(self, spec):
                    if self.bad:
                        raise RuntimeError("nm")
                    return "N3"
            nm = c["name"]
            if isinstance(nm, dict):
                nm = Nm(nm["o"] == 2)
            return {"ok": P().fold(nm, t)}
        if fn == "md2_foldsub":
            mode, ov = c["mode"], c["ov"]
            if mode == "plain":
                class Sub(str):
                    pass
            else:
                class Sub(str):
                    def splitlines(self, keepends=False):
                        if keepends is not True:
                            return ["WRONG"]
                        if mode == "raise":
                            raise ValueError("sl")
                        if mode == "super":
                            return super().splitlines(keepends)
                        if mode == "bad":
                            return list(ov) + [5]
                        return list(ov)
            return {"ok": RawPolicy().clone(linesep=c["ls"]).fold(c["name"], Sub(t))}
        if fn == "md2_tli":
            from importlib.metadata import _top_level_inferred
            f = c["files"]
            if isinstance(f, list):
                f = [PackagePath(c["pps"][x["o"]][0]) if isinstance(x, dict) else x for x in f]

            class Dd:
                pass
            dd = Dd()
            dd.files = f
            missing = object()
            saved = sys.modules.get("inspect", missing)
            if c["block"]:
                sys.modules["inspect"] = None
            try:
                return {"ok": sorted(_top_level_inferred(dd))}
            finally:
                if c["block"]:
                    if saved is missing:
                        del sys.modules["inspect"]
                    else:
                        sys.modules["inspect"] = saved
        if fn == "md2_iter":
            orig = email.message.Message()
            orig._headers = [tuple(h) for h in c["hs"]]
            orig._payload = c["pay"]
            return {"ok": list(Message(orig))}
        if fn == "md2_repair":
            orig = email.message.Message()
            orig._headers = [tuple(h) for h in c["hs"]]
            orig._payload = c["pay"]
            m = Message(orig)
            return {"ok": [[list(h) for h in m._headers], m._payload]}
        if fn == "md2_split":
            return {"ok": FoldedCase(t).split(md2_val(c["sp"]), md2_val(c["mx"]))}
        if fn == "md2_lower":
            f = FoldedCase(t)
            a = f.lower()
            b = f.lower()
            return {"ok": [a, b if b is a else 0]}
        if fn == "md2_pdnorm":
            name = t

            class PD(PathDistribution):
                @property
                def name(self):
                    return name
            return {"ok": PD(Path(c["p"]))._normalized_name}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    raise AssertionError(fn)

# --- mds: bodies over scripted objects (importsys_res.Obj: every callback logged) -----------

import importsys_res as R  # noqa: E402
import importlib.metadata as md  # noqa: E402
import operator  # noqa: E402
from importlib.metadata import MetadataNotFound  # noqa: E402
from importlib.metadata._itertools import bucket  # noqa: E402

R.EXC["MetadataNotFound"] = MetadataNotFound
MDS_EXC = [["ValueError", "v"], ["RuntimeError", "r"], ["StopIteration", ""],
           ["FileNotFoundError", "f"], ["MetadataNotFound", "m"], ["TypeError", "t"]]
MDS_KEYS = [{"s": "a"}, {"s": "b"}, {"s": "c"}, None, True, False]
MDS_OPS = ["bucket", "bucket", "prefer", "fast", "fast", "fast"]


def VAL(v):
    """The validator function of the `bucket` cases: no user code."""
    return v in ("a", True)


def mds_out(rng, vals, p_raise):
    if rng.random() < p_raise:
        return {"r": rng.choice(MDS_EXC)}
    return {"v": rng.choice(vals)}


FAST_ROOTS = ["", "/s", "/p/x.egg", "/z.zip", "a\x00b"]
FAST_NAMES = ["Foo-1.0.dist-info", "bar.egg-info", "EGG-INFO", "egg-info", "x.py", "foo.dist-info",
              "pkg/a.py", "Foo-1.0.dist-info/METADATA"]
FAST_EXC = [["OSError", "o"], ["FileNotFoundError", "f"], ["ValueError", "v"], ["TypeError", "t"]]


def gen_fast(rng, c):
    env = {}
    for r in FAST_ROOTS:
        e = {}
        k = rng.random()
        e["ls"] = {"r": rng.choice(FAST_EXC)} if k < 0.4 else \
            {"v": [rng.choice(FAST_NAMES) for _ in range(rng.randrange(0, 4))]}
        k = rng.random()
        e["st"] = {"r": rng.choice(FAST_EXC)} if k < 0.3 else {"v": {"i": rng.choice([1, 2])}}
        e["zip"] = {"r": rng.choice(FAST_EXC)} if rng.random() < 0.4 else {"v": {"o": 0}}
        env[r] = e
    names = [{"v": {"s": rng.choice(FAST_NAMES)}} if rng.random() < 0.95 else {"r": rng.choice(MDS_EXC)}
             for _ in range(rng.randrange(0, 4))]
    # o0: zipfile.Path(root); o1: its .root; o2: o1.namelist; o3: the names (an iterator); o4: joinpath
    c["objs"] = [{"a": {"root": {"v": {"o": 1}}, "joinpath": {"v": {"o": 4}}}},
                 {"a": {"namelist": {"v": {"o": 2}}}},
                 {"a": {}, "call": {"v": {"o": 3}}},
                 {"a": {}, "items": names},
                 {"a": {}, "call": {"v": {"s": "zj"}}}]
    c["env"] = env
    seq, nfp = [], 0
    for _ in range(rng.randrange(1, 10)):
        k = rng.random()
        if k < 0.3 or nfp == 0:
            seq.append(["new", rng.choice(FAST_ROOTS)])
            nfp += 1
        elif k < 0.42:
            seq.append(["children", rng.randrange(nfp)])
        elif k < 0.54:
            seq.append(["mtime", rng.randrange(nfp)])
        elif k < 0.66:
            seq.append(["lookup", rng.randrange(nfp), rng.choice([1, 2, None])])
        elif k < 0.84:
            seq.append(["search", rng.randrange(nfp), rng.choice([None, "foo", "bar", "Foo"])])
        elif k < 0.88:
            seq.append(["join", rng.randrange(nfp), "c"])
        elif k < 0.95:
            seq.append(["sp", [rng.choice(FAST_ROOTS) for _ in range(rng.randrange(0, 4))],
                        rng.choice([None, "foo", "bar", "Foo"])])
        else:
            seq.append(["inval"])
    c["seq"] = seq
    c["valid"] = None


class _St:
    def __init__(self, m):
        self.st_mtime = m


FAST_IDS = {}


def fast_enc(v):
    if isinstance(v, md.FastPath):
        return FAST_IDS.setdefault(id(v), f"fp{len(FAST_IDS)}")
    if isinstance(v, md.Lookup):
        return FAST_IDS.setdefault(id(v), f"lk{len(FAST_IDS)}")
    if isinstance(v, list):
        return "[" + ",".join(fast_enc(x) for x in v) + "]"
    if isinstance(v, int) and not isinstance(v, bool):
        return f"i:{v}"
    return R.enc(v)


def run_fast(c):
    import types
    import zipfile
    env = c["env"]
    keep = []

    def script(root, k):
        return R.run_out(env[root][k], lambda: None)

    def listdir(p):
        R.LOG.append(f"listdir:{p}")
        out = env[p if p != "." else ""]["ls"]
        if "r" in out:
            raise R.EXC[out["r"][0]](out["r"][1])
        return list(out["v"])

    def stat(p):
        R.LOG.append(f"stat:{p}")
        return _St(script(p, "st"))

    def zpath(root):
        R.LOG.append(f"zip:{root}")
        return script(root, "zip")

    def path2(a, b):
        R.LOG.append(f"path:{a}:{b}")
        return a + "/" + b

    R.EXC.setdefault("OSError", OSError)
    md.MetadataPathFinder.invalidate_caches()
    FAST_IDS.clear()
    old = (md.os, md.pathlib, zipfile.Path)
    md.os = types.SimpleNamespace(listdir=listdir, stat=stat, path=os.path)
    md.pathlib = types.SimpleNamespace(Path=path2)
    zipfile.Path = zpath
    res, fps = [], []
    try:
        for op in c["seq"]:
            try:
                if op[0] == "new":
                    f = md.FastPath(op[1])
                    fps.append(f)
                    keep.append(f)
                    res.append(fast_enc(f))
                elif op[0] == "children":
                    res.append(fast_enc(list(fps[op[1]].children())))
                elif op[0] == "mtime":
                    res.append(fast_enc(fps[op[1]].mtime))
                elif op[0] == "lookup":
                    lk = fps[op[1]].lookup(op[2])
                    keep.append(lk)
                    res.append(fast_enc(lk))
                elif op[0] == "search":
                    res.append(fast_enc(list(fps[op[1]].search(md.Prepared(op[2])))))
                elif op[0] == "join":
                    res.append(fast_enc(fps[op[1]].joinpath(op[2])))
                elif op[0] == "sp":
                    ch = md.MetadataPathFinder._search_paths(op[2], list(op[1]))
                    out = []
                    while True:
                        try:
                            out.append(fast_enc(next(ch)))
                        except StopIteration:
                            out.append("end")
                            break
                        except Exception as e:
                            out.append(mds_exc(e))
                    res.append("<" + ",".join(out) + ">")
                elif op[0] == "inval":
                    md.MetadataPathFinder.invalidate_caches()
                    res.append("N")
            except StopIteration:
                res.append("end")
            except Exception as e:
                res.append(mds_exc(e))
    finally:
        md.os, md.pathlib, zipfile.Path = old
        md.MetadataPathFinder.invalidate_caches()
    return res


def gen_mds(rng, c):
    op = rng.choice(MDS_OPS)
    c["op"] = op
    if op == "fast":
        gen_fast(rng, c)
        return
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
    if c["op"] == "fast":
        res = run_fast(c)
        return {"ok": {"log": list(R.LOG), "res": res}}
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
    if fn.startswith("md2_"):
        gen_md2(rng, c, fn)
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
    if c["fn"].startswith("md2_"):
        return run_md2(c)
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
