"""Differential test: whole runs of the mirrored parser, and of set_param and get_param, in the outside of lean/PyLean/CoreLibs/EmailRest/MsgWorld.lean against Lib/email.

Usage: python3 difftest/corelibs_emailrest.py --cases 20000 --seed 1
"""

import email.errors
from email.feedparser import FeedParser
from email.message import Message

import common

TYPES = ["text/plain", "text/plain; x=1", "Multipart/Mixed; boundary=b1", "multipart/mixed; boundary=bb", "multipart/digest; boundary=b1 ", "multipart/mixed", "message/rfc822", "message/delivery-status", "message/x", "a", "multipart/mixed;\n boundary=b1", "multipart/x; boundary="]
LINES = ["", "", "text here", "--b1", "--b1", "--b1--", "--bb", "--bb--", "--b1 \t", "--b1x", "--", "From me", " folded", "\tx", ": v", "a b: c", "A: b", "Subject:  c d ", "x:", "Content-Transfer-Encoding: 7bit", "content-transfer-encoding: base64", "caf\xe9: 1"]


def gen_case(rng):
    if rng.random() < .3:
        name = lambda: rng.choice(["a", "A", "b", "x-y", "Bc", "charset"])
        value = lambda: "".join(rng.choice("ab;\"\\= ,/<>%'") for _ in range(rng.randrange(1, 7))).rstrip("\\") or "v"
        return {"mod": "corelibs", "fn": "emailrest.params", "sets": [f() for _ in range(rng.randrange(5)) for f in (name, value)], "name": name()}
    line = lambda: "Content-Type: " + rng.choice(TYPES) if rng.random() < .25 else rng.choice(LINES)
    ends = rng.choice([["\n"], ["\n"], ["\r\n"], ["\n", "\r\n", "\r"]])
    def block(d):
        """Some headers, a body, and parts with lines of the boundary"""
        e = lambda: rng.choice(ends)
        k = rng.random()
        head = rng.choice(["", "A: b" + e(), "From me" + e()]) if d < 2 else ""
        few = lambda n: "".join(line() + e() for _ in range(rng.randrange(n)))
        if k < .45 and d:
            b = rng.choice(["b1", "b1", "bb"])
            return head + f"Content-Type: multipart/{rng.choice(['mixed', 'mixed', 'digest'])}; boundary={b}" + e() + few(2) + e() + few(2) + "".join("--" + b + rng.choice(["", "", " "]) + e() + block(d - 1) + rng.choice(["", e()]) for _ in range(rng.randrange(1, 4))) + rng.choice(["--" + b + "--" + e(), ""]) + few(2)
        if k < .6 and d:
            return head + "Content-Type: message/" + rng.choice(["rfc822", "delivery-status", "partial"]) + e() + few(2) + e() + block(d - 1)
        return head + few(3) + e() + few(3)
    t = block(rng.randrange(4)) if rng.random() < .8 else "".join(line() + rng.choice(ends) for _ in range(rng.randrange(14))) + rng.choice(["", "", "--b1--", "end", "\r"])
    ds = []
    while t:
        k = rng.choice([1, 2, 7, 30, 500])
        ds.append(t[:k])
        t = t[k:]
    return {"mod": "corelibs", "fn": "emailrest.parsed", "pieces": ds}


def run_python(c):
    if c["fn"] == "emailrest.params":
        m = Message()
        m["Content-Type"] = "text/plain"
        l = c["sets"]
        for a, b in zip(l[::2], l[1::2]):
            m.set_param(a, b)
        return {"ok": m.get_param(c["name"])}
    made = []

    def new():
        made.append(Message())
        return made[-1]
    p = FeedParser(new)
    for d in c["pieces"]:
        p.feed(d)
    p.close()
    val = lambda v: [next(i for i, m in enumerate(made) if m is x) for x in v] if isinstance(v, list) else v
    return {"ok": [[m.get_unixfrom(), [list(h) for h in m._headers], val(m._payload), m.preamble, m.epilogue, [["errors." + type(d).__name__, d.line or ""] for d in m.defects], m.get_default_type()] for m in made]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
