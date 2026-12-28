"""Differential tests of the bodies of CoreLibs in the world of actual values (lean/PyLean/CoreLibs/ValMod): the real functions of CPython on real arguments, no scripted steps.

Each area has its cases in a file of its own (corelibs_values_*.py): a dict from the name of a function to a pair of a generator of arguments and the call of the real function.

Usage: python3 difftest/corelibs_values.py --cases 20000 --seed 1 [--area cookiejar] [--fn NAME]
Every function gets the same number of cases."""

import argparse
import ipaddress
import random
import re
import sys
import unicodedata

import corelibs_values_cookiejar
import corelibs_values_email
import corelibs_values_jar
import corelibs_values_jarload
import corelibs_values_jartuple
import corelibs_values_gen
import corelibs_values_ins
import corelibs_values_url
import corelibs_values_msg
import corelibs_values_num
import corelibs_values_pool
import corelibs_values_prm
import corelibs_values_req
import corelibs_values_robots
import corelibs_values_small
import corelibs_values_web
from common import run_lean
from valueslib import Float, Obj, enc

AREAS = {"cookiejar": corelibs_values_cookiejar.FNS, "email": corelibs_values_email.FNS | corelibs_values_small.MAIL, "jar": corelibs_values_jar.FNS, "inspect": corelibs_values_ins.FNS, "urllib2": corelibs_values_url.FNS, "jarload": corelibs_values_jarload.FNS, "jartuple": corelibs_values_jartuple.FNS, "message": corelibs_values_msg.FNS, "generator": corelibs_values_gen.FNS, "numbers": corelibs_values_num.FNS, "params": corelibs_values_prm.FNS, "pool": corelibs_values_pool.FNS, "requests": corelibs_values_req.FNS, "robots": corelibs_values_robots.FNS, "small": corelibs_values_small.FNS, "web": corelibs_values_web.FNS}


def texts(x):
    """All texts in the encoded arguments"""
    if isinstance(x, dict):
        if "s" in x:
            yield "".join(map(chr, x["s"]))
        else:
            for v in x.values():
                yield from texts(v)
    elif isinstance(x, list):
        for v in x:
            yield from texts(v)


def oracles(a):
    """What unicodedata and ipaddress say of the characters and of the texts between brackets"""
    nf, ip = {}, {}
    for t in texts(a):
        for c in t:
            if ord(c) > 127 and unicodedata.normalize("NFKC", c) != c:
                nf[ord(c)] = [ord(x) for x in unicodedata.normalize("NFKC", c)]
        for i, _ in [(m.end(), 0) for m in re.finditer(r"\[", t)]:
            u = re.sub("[\t\r\n]", "", t[i:])
            for h in {u.partition("]")[0], u}:
                try:
                    ip[h] = ipaddress.ip_address(h).version == 4
                except ValueError:
                    pass
    return {"nf": [[k, v] for k, v in nf.items()], "ip": [[[ord(c) for c in k], v] for k, v in ip.items()]}


def agrees(py, lean):
    """Equal values, or exceptions of one type with equal arguments. The project's model of urllib.parse writes `~` where a message starts with the repr of a host ("'x' does not appear to be an IPv4 or IPv6 address"): there the repr is not compared, and the case is counted as `open text`. So is the message of a refusal by NFKC for a host with surrogates, for which the model has only `~netloc`."""
    if py == lean:
        return "value" if "ok" in py else "exc"
    if "exc" in py and py["exc"] == lean.get("exc") == "ValueError" and len(py["args"]) == len(lean["args"]) == 1:
        a, b = py["args"][0].get("s", []), lean["args"][0].get("s", [])
        if b[:1] == [126] and a[:1] in ([39], [34]) and "".join(map(chr, b[1:])) == "does not appear to be an IPv4 or IPv6 address" and "".join(map(chr, a)).endswith(" does not appear to be an IPv4 or IPv6 address"):
            return "open text"
        if "".join(map(chr, b)) == "~netloc" and "".join(map(chr, a)).startswith("netloc ") and any(0xD800 <= c < 0xE000 for c in a) and "".join(map(chr, a)).endswith(" contains invalid characters under NFKC normalization"):
            return "open text"
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--area", action="append")
    ap.add_argument("--fn", action="append")
    args = ap.parse_args()
    fns = {n: f for a, d in AREAS.items() if not args.area or a in args.area for n, f in d.items() if not args.fn or n in args.fn}
    each, bad, total = -(-args.cases // len(fns)), 0, 0
    for name, (gen, call) in sorted(fns.items()):
        rng = random.Random(f"{args.seed}/{name}")
        cases, reals = [], []
        for _ in range(each):
            a = gen(rng)
            e = [enc(x) for x in a]
            cases.append({"mod": "corelibs", "fn": "valmod." + name, "a": e, **oracles(e)})
            try:
                reals.append({"ok": enc(call(*a))})
            except Exception as x:
                reals.append({"exc": type(x).__name__, "args": [enc(v) for v in x.args]})
        good = 0
        kinds = {}
        for c, py, lean in zip(cases, reals, run_lean(cases)):
            how = agrees(py, lean)
            kind = how if how == "open text" else "exc" if "exc" in py else "None" if py["ok"] is None else "value"
            kinds[kind] = kinds.get(kind, 0) + 1
            if how:
                good += 1
            else:
                bad += 1
                if bad <= 12:
                    print(f"MISMATCH {name} {[''.join(map(chr, t)) for t in [x.encode('utf-32-le', 'surrogatepass') for x in texts(c['a'])]] and [t for t in texts(c['a'])]!r}\n  args: {c["a"] if args.fn else ""}\n  python: {py}\n  lean:   {lean}", file=sys.stderr)
        total += each
        print(f"{name:32s} {good}/{each}  {kinds}")
    print(f"python {sys.version.split()[0]}: {total - bad}/{total} agree")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
