"""The start and the end of threads, their names and the module _thread, of Modules/_threadmodule.c: lean/PyLean/CoreLibs/Tst against the C functions.

A case is one call for a handle with any fields, in two lists of handles, and the answers of the calls that it makes, each of which can also change a field. Compared are the result, the handle, the lists and the types of the module at the end, and the calls with their arguments in order. corelibs_tst_shim.c compiles the file as a whole."""

import os
import re
import tempfile

import common
from corelibs_cln import SRC, build

with tempfile.TemporaryDirectory() as tmp:
    text = (SRC / "Modules/_threadmodule.c").read_text()
    with open(tmp + "/shutdown_text.h", "w") as f:
        f.write(re.search(r"^static PyObject \*\nthread_shutdown\(.*?^}\n", text, re.M | re.S).group())
    os.environ["CPATH"] = tmp
    shim = build("corelibs_tst_shim")
    del os.environ["CPATH"]
COUNT = {}
FNS = "bootfree run force start dostart startnew joinable make getname setname shutdown exec clear free init".split()
WEIGHT = [1, 6, 1, 8, 6, 9, 9, 4, 2, 5, 5, 6, 1, 1, 1]
GOOD = {"calloc": 1, "alloc": 901, "waittimed": 1, "myident": 50, "ofnat": 9, "mallocboot": 1, "newthread": 800, "call": 51, "callable": 1, "istuple": 1, "isdict": 1, "isint": 1, "emptytuple": 60, "decodefs": 61, "newbytes": 62, "getdict": 70, "float": 80, "moduledef": 81, "encode": 1}
EVIL = {"myident": 5, "detachthread": 1, "jointhread": 1, "once": 1, "mustexit": 1, "matches": 1, "occurred": 1, "startthread": 11, "interpfinalizing": 5, "audit": -1, "setname": 22, "joinof": -1, "dictset": -1, "addtype": -1, "add": -1, "addint": -1, "getname": 34}
GIVEN = {"typefromspec", "typefrommodule", "newstruct", "identof"}


def handle(rng, fresh):
    return [rng.choice([0, 5, 6, 50, 2**63 - 1]), rng.choice([0, 7, 2**63 - 1]), rng.randrange(2), 1 if fresh else rng.choice([1, 2, 3, 3, 4]), rng.choice([0, 0, 1, 2]), rng.choice([0, 0, 1]), 0 if rng.random() < .8 else 1, rng.choice([1, 1, 2, 2, 3, 2**62])]


def other(rng):
    k = rng.randrange(6)
    return [k, [rng.choice([5, 50]), rng.choice([3, 8]), rng.randrange(2), rng.randrange(1, 5), rng.randrange(2), rng.randrange(2)][k]]


def gen_case(rng):
    f = rng.choices(FNS, WEIGHT)[0]
    bad = rng.choice([0, 0, 0, .03, .1, .25])
    change = rng.choice([0, 0, 0, 0, .15])
    tape = [[2 if rng.random() < bad else 0, rng.choice([50, 50, 5, 6, 77, 2**63, 2**64 - 1]) if f == "shutdown" or f != "exec" and rng.random() < .1 else rng.randrange(10, 700), other(rng) if rng.random() < change else None] for _ in range(rng.choice([0, 20, 50, 50]))]
    lists = []
    for _ in range(2):
        l = list(range(1, 7))
        rng.shuffle(l)
        lists.append(l[:rng.randrange(7)])
    me = rng.randrange(1, 7)
    if f in ("startnew", "make", "joinable"):
        lists[0] = [i for i in lists[0] if i != me]
    if f in ("start", "dostart", "startnew", "joinable", "make"):
        # a handle is put into the list for the shutdown only when it is not there
        lists[1] = [i for i in lists[1] if i != me]
    if f == "exec":
        lists[1] = []
    kw = rng.choice([0, 30, 31])
    o = rng.randrange(10, 99)
    fargs, parsed = [], None
    if f == "startnew":
        fargs = [rng.randrange(10, 99) for _ in range(rng.choice([2, 2, 2, 3, 3, 3, 3, 0, 1, 4, 5]))]
        if len(fargs) == 3 and rng.random() < .1:
            fargs[2] = 1
    kws = {}
    if f == "joinable":
        h, d = rng.choice([None, 1, 1, 900, 900, 900, 12]), rng.choice([None, 0, 0, 1, 7, "", "x", []])
        parsed = [o, h, None if d is None else int(bool(d))]
        n = rng.randrange(4)
        for k, v in zip(("function", "handle", "daemon"), (o, h, d)):
            if v is None:
                n = min(n, len(fargs))
            elif len(fargs) < n:
                fargs.append(v)
            else:
                kws[k] = v
        x = rng.random()
        if x < .02:
            fargs, kws, parsed = [], {}, None
        elif x < .04:
            kws, parsed = dict(kws, other=1), None
        elif x < .06:
            fargs, parsed = [1, 2, 3, 4], None
    name = rng.choice([b"", b"worker", b"a" * 15, b"a" * 16, b"a" * 14 + "é".encode(), b"a" * 13 + "é".encode(), "日本語の名前".encode(), b"a\0b", b"\0", b"b" * 15 + b"\0", b"c" * 14 + b"\0d", bytes(rng.choices(range(1, 256), k=rng.randrange(60)))])
    if f == "getname":
        name = name.replace(b"\0", b"")
    return dict(mod="corelibs", fn="tst.run", f=f, me=me, h=handle(rng, rng.random() < .85 and f in ("start", "dostart", "joinable")), handles=lists[0], shutdown=lists[1], boot=[800, rng.randrange(10, 99), rng.randrange(10, 99), kw], a=rng.choice([0, 0, 1, 1, 2, -1]), flags=rng.choice([1024, 1024, 1024, 1024, 3072, 0xffff, 0xffff, 0, 2048, 0xfbff, 0x10400]),
                enc=rng.choice(["utf-8", "ascii", "iso8859-15"]), name=name.hex(), fargs=fargs, kws=kws, parsed=parsed, types=[rng.choice([0, 20 + i, 20 + i, 20 + i]) for i in range(6)], tape=tape)


def run_python(c):
    log, tape = [], list(c["tape"])

    def told(what, *a):
        assert len(log) < 10000, (c, log[:60])
        log.append(" ".join(x.hex() if isinstance(x, bytes) else str(x) for x in (what, *a)))
        if what == "joinof" and not tape:
            return -1, 50, None
        bad, v, ch = tape.pop(0) if tape else (0, 50, None)
        n = GOOD.get(what, v if what in GIVEN else 0)
        if bad == 2:
            n = EVIL.get(what, 0)
            if what == "identof":
                n = 50
        return n if n < 2**63 else n - 2**64, v, ch and tuple(ch)

    r = shim.run(told, c["f"], c["me"], tuple(c["h"]), tuple(c["handles"]), tuple(c["shutdown"]), tuple(c["boot"]), c["a"], (c["flags"], c["enc"], bytes.fromhex(c["name"])), tuple(c["fargs"]), c["kws"], tuple(c["types"]))
    k = "%s %s" % (c["f"], "a number" if str(r[0]) not in ("0", "-1", "1", "void") else r[0])
    if r[0] in (0, -1) and log:
        t = [x for x in log if x.startswith("raise")]
        k += " " + t[0] if t else " after " + (["nothing"] + [x for x in log if x.split()[0] not in ("once", "headlock", "headunlock", "lock", "unlock", "notify", "decref", "rawfree", "detachthread")])[-1].split()[0]
    k = re.sub("got [0-9]+", "got N", k)
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": [str(x).replace(" ", "") for x in r] + log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
