"""Differential test: MIMEPart._find_body and MIMEPart.iter_attachments on real trees of EmailMessage, FeedParser._parse_headers on lists of lines, and _policybase._extend_docstrings on classes.

The trees have text, image, message and multipart parts with and without Content-Disposition, Content-ID and start, payloads that
are lists, texts or None. _parse_headers runs in a real FeedParser with the policies compat32, default and strict; its message and
its input note each call. The bodies are in lean/PyLean/TextLibs/Em/Parts.lean, Heads.lean and DocExt.lean.

Usage: python3 difftest/textlibs_email_parts.py --cases 20000 --seed 1
"""

import email.message
import email.policy
from email import _policybase
from email.feedparser import FeedParser

import common

CIDS = ["<a>", "<b>", "<c>", "x"]


def tree(rng, depth, parts):
    n = len(parts)
    m = email.message.EmailMessage()
    parts.append(m)
    r = rng.random()
    if depth and r < 0.6 or depth == 4:
        main, sub = "multipart", rng.choice(["mixed", "alternative", "related", "related", "signed", "mixed"])
    else:
        main, sub = rng.choice([("text", "plain"), ("text", "html"), ("text", "csv"), ("text", "related"), ("image", "png"), ("message", "rfc822"), ("image", "related")])
    start = rng.choice([None, None, "<a>", "<a>", "<b>", "", "zz"]) if main == "multipart" or rng.random() < 0.1 else None
    m["Content-Type"] = main + "/" + sub + ("" if start is None else '; start="%s"' % start)
    att = rng.random() < 0.15
    if att or rng.random() < 0.15:
        m["Content-Disposition"] = "attachment" if att else "inline"
    cid = rng.choice(CIDS) if rng.random() < 0.6 else None
    if cid is not None:
        m["Content-ID"] = cid
    kids = []
    lst = main == "multipart" and rng.random() < 0.93 or main == "message"
    if lst:
        kids = [tree(rng, max(depth - 1, 0), parts) for _ in range(1 if main == "message" else rng.randrange(0, 5))]
        m._payload = [parts[k[0]] for k in kids]
    else:
        m._payload = rng.choice([None, "text"])
    got = m.get_param("start")
    assert got == start and m.get_content_type() == main + "/" + sub
    return [n, main, sub, att, cid, start, lst, kids]


def pts(e):
    """An event with its texts as code points"""
    return e[:1] + [list(map(ord, t)) if e[0] != "defect" or i else t for i, t in enumerate(e[1:])]


class Rec:
    def __init__(self, log):
        self.log = log
        self.defects = self

    def append(self, d):
        self.log.append(pts(["defect", type(d).__name__, d.line if d.line is not None else str(d)]))

    def set_raw(self, n, v):
        self.log.append(pts(["raw", n, v]))

    def set_unixfrom(self, l):
        self.log.append(pts(["unix", l]))

    def unreadline(self, l):
        self.log.append(pts(["unread", l]))


LINES = ["a: 1", "Subject:x", "b:", " c", "\td: 2", " ", "From x", "From : y", "from a:", ": z", ":", "From:", "k: v \t", "k::  v", "FROM x: y", "a\x85b: \x0bq", "é: ü"]


def heads(rng):
    n = rng.randrange(0, 7)
    lines = [rng.choice(LINES if rng.random() < 0.8 else LINES[6:10]) + rng.choice(["\n", "\n", "\r\n", "\r", ""]) for _ in range(n)]
    if rng.random() < 0.05 and lines:
        lines[rng.randrange(n)] = rng.choice(["", "no colon\n", "\n"])
    pol = rng.choice([email.policy.compat32, email.policy.default, email.policy.strict, email.policy.compat32.clone(raise_on_defect=True)])
    log = []
    p = FeedParser(policy=pol)
    p._cur = p._input = Rec(log)
    try:
        p._parse_headers(list(lines))
        end = None
    except email.errors.MessageDefect as e:
        end = [type(e).__name__, list(map(ord, e.line if e.line is not None else str(e)))]
    except (IndexError, AssertionError) as e:
        end = [type(e).__name__]
    return {"mod": "textlibs", "fn": "emp.heads", "lines": lines, "raises": pol.raise_on_defect, "_py": {"ok": [log, end]}}


DOCS = [None, "", "a", "a\nb", "a\nb\n  c", "\n", "x\n", "+q\nr", "+\nz\n    ", "+one", "+", "+a\n+b", " +n\nm"]


def function(rng, p=0.5):
    def f():
        pass
    f.__doc__ = rng.choice(DOCS[7:] if rng.random() < p else DOCS)
    return f


def docs(rng):
    """_extend_docstrings on real classes with one to three bases, which have bases of their own"""
    def make(name, bases, p):
        d = {n: function(rng, p) if rng.random() < 0.85 else 5 for n in ("f", "g", "__init__") if rng.random() < 0.8}
        d["__doc__"] = rng.choice(DOCS if rng.random() < 0.6 else DOCS[:7])
        return type(name, bases, d)
    def name(n):
        k = rng.choice([99, 100, 101, 300])
        return rng.choice([n, n + "a" * (k - 1), n + "\u00e9" * k, "a" * rng.randrange(3) + n + "\u4e2d" * k, n + "a" * (k - 3) + "\U00020000"])
    roots = [make(name(n), (), 0.1) for n in "PQ"]
    mids = [make(name(n), rng.choice([(), (roots[0],), (roots[1],), tuple(roots)]), 0.1) for n in "RST"]
    cls = make("K", tuple(rng.sample(mids, rng.randint(1, 3))), 0.7)
    pt = lambda t: None if t is None else list(map(ord, t))

    def look(c, n):
        return [pt(getattr(c, n).__doc__)] if hasattr(c, n) else None
    attrs = [[pt(n), pt(a.__doc__), [[pt(c.__name__), look(c, n)] for b in cls.__bases__ for c in b.mro()] if (a.__doc__ or "").startswith("+") else []] for n, a in cls.__dict__.items()]
    case = {"mod": "textlibs", "fn": "emp.doc", "doc": pt(cls.__doc__), "base0": pt(cls.__bases__[0].__doc__), "attrs": attrs}
    exc = None
    try:
        assert _policybase._extend_docstrings(cls) is cls
    except (AttributeError, IndexError) as e:
        exc = [type(e).__name__, pt(str(e))]
    case["_py"] = {"ok": [pt(cls.__doc__), [pt(a.__doc__) for a in cls.__dict__.values()], exc]}
    return case


def step(rng):
    if rng.random() < 0.25:
        return docs(rng)
    r = rng.random()
    if r < 0.4:
        return heads(rng)
    parts = []
    t = tree(rng, rng.choice([1, 2, 3, 4]), parts)
    ids = {id(p): i for i, p in enumerate(parts)}
    if r < 0.7:
        prefs = rng.choice([["related", "html", "plain"], ["plain"], ["html", "plain"], ["plain", "html", "plain"], ["related"], [], ["csv", "related"]])
        return {"mod": "textlibs", "fn": "emp.body", "tree": t, "prefs": prefs,
                "_py": common.py_result(lambda: [[i, ids[id(p)]] for i, p in parts[0]._find_body(parts[0], prefs)])}
    return {"mod": "textlibs", "fn": "emp.att", "tree": t, "_py": common.py_result(lambda: [ids[id(p)] for p in parts[0].iter_attachments()])}


if __name__ == "__main__":
    common.main(step, lambda c: c["_py"])
