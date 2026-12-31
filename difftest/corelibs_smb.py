"""Python/structmember.c and Python/pystrcmp.c: lean/PyLean/CoreLibs/Smb against the C functions, called through corelibs_smb_shim.c.

The objects are those of corelibs_gta.py. The object with the member is a block of bytes whose class has a name and a tp_itemsize; some 8 bytes in it are a pointer to an object or to a C string. For the model the
object n of the table has the address 2**40 + 16 n and the C string n the address 2**41 + 16 n; the test puts these numbers for the real addresses. The test reads all bytes behind the head after a call."""

import importlib.util
import struct
import subprocess
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common
import corelibs_gta as gta

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_smb_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_smb_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_smb_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
gta.shim, gta.log = shim, shim.log
log, NULL = shim.log, shim.NULL
COUNT = {}
HEAD, LONG = 24, 160
OBJ, STR = 2**40, 2**41
WIDTH = {0: 2, 1: 4, 2: 8, 3: 4, 4: 8, 5: 8, 6: 8, 7: 1, 8: 1, 9: 1, 10: 2, 11: 4, 12: 8, 13: 1, 14: 1, 16: 8, 17: 8, 18: 8, 19: 8, 20: 1}
warned = gta.warned


def value(o, r, vals):
    if r is NULL:
        return "NULL"
    if r is None or o["type"] in (6, 16):
        return gta.oid(r, vals)
    if type(r) is bool:
        return "bool %s" % ("true" if r else "false")
    if type(r) is float:
        return "float %d" % gta.bits(r)
    if type(r) is str:
        return "str %s" % [ord(c) for c in r]
    return "int %d" % r


def count(k, good):
    c = COUNT.setdefault(k, [0, 0])
    c[0] += 1
    c[1] += bool(good)


def call(case, o, vals, strs):
    if "a" in o:
        a, b = bytes(o["a"]), bytes(o["b"])
        r = shim.icmp(a, b) if o["op"] == "icmp" else shim.ncmp(a, b, int(o["size"]))
        count(o["op"], r == 0)
        return "%d" % r
    mem = bytes(o["mem"])
    pointers = []
    for p in o["pointers"]:
        w = struct.unpack("<Q", mem[p : p + 8])[0]
        pointers.append((p, w >= STR, strs[(w - STR) // 16] if w >= STR else vals[(w - OBJ) // 16]))
    name = "m." + case["names"][case["vals"][o["self"]][1]]
    r, after, e, called = shim.member(o["op"], name, o["item"], o["size"], mem[HEAD:], pointers, o["name"], o["type"], o["offset"], o["flags"], NULL if o["v"] is None else vals[o["v"]], NULL if o["cur"] is None else gta.XS[o["cur"]])
    count("%s %d" % (o["op"], o["type"]), e is NULL)
    count(o["op"], e is NULL)
    # The real addresses become those of the model.
    after = bytearray(after)
    real = {id(v): OBJ + 16 * i for i, v in reversed(list(enumerate(vals)))}
    for i in range(0, len(after), 8):
        w = struct.unpack_from("<Q", after, i)[0]
        if w in real:
            struct.pack_into("<Q", after, i, real[w])
        else:
            for p, s, b in pointers:
                if s and p == HEAD + i and struct.unpack("<Q", mem[p : p + 8])[0] >= STR and w == id(b) + 32:
                    after[i : i + 8] = mem[p : p + 8]
    res = value(o, r, vals) if o["op"] == "get" else "%d" % r
    return "%s %s %s [%s]" % (res, list(after), gta.exc(e), ", ".join(called))


def run_python(case):
    names, vals = case["names"], []
    for k, v in enumerate(case["vals"]):
        vals.append(gta.make(k, v, names, vals) if v[0] != "cls" else type(vals[v[2]]))
    strs = [bytes(s) for s in case["strs"]]
    res = []
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["error"] else "always")
        old = warnings._showwarnmsg
        warnings._showwarnmsg = warned
        try:
            for o in case["ops"]:
                log.clear()
                res.append(call(case, o, vals, strs))
            log.clear()
            return {"ok": res}
        finally:
            warnings._showwarnmsg = old


TEXTS = [b"", b"a", b"abc", "\u00e9".encode(), "\u20acx".encode(), "\U0001f600".encode(), b"\xff", b"a\xe9b", b"\xe2\x82", b"\xed\xa0\x80", b"z" * 40]
UNIT = {0: "h", 1: "i", 8: "b", 9: "B", 10: "H", 11: "I"}


def compare(rng):
    a = [rng.choice(b"abcxyzABCXYZ@[`{_09\xc0\xe0\xff\x01") for _ in range(rng.choice([0, 1, 2, 3, 5, 8]))]
    b = [c ^ 32 if rng.random() < 0.4 and chr(c).isascii() and chr(c).isalpha() else c for c in a]
    for _ in range(rng.choice([0, 0, 1, 1, 2])):
        w = rng.random()
        i = rng.randrange(len(b) + 1)
        if w < 0.4 and i < len(b):
            b[i] = rng.choice([b[i] ^ 32 or 1, rng.randrange(1, 256)])
        elif w < 0.7:
            b = b[:i]
        else:
            b.insert(i, rng.randrange(1, 256))
    if rng.random() < 0.4:
        return {"op": "icmp", "a": a, "b": b}
    return {"op": "ncmp", "a": a, "b": b, "size": str(rng.choice([0, 1, 2, 3, 4, 5, 6, 8, 9, 20, -1, -7, 2**31, 2**63 - 1, -(2**63) + 1]))}


def member(g, rng, strs):
    t = rng.choice(list(WIDTH)) if rng.random() < 0.96 else rng.choice([15, 21, 100, 2**31 - 1])
    k = WIDTH.get(t, 8)
    size, item = rng.choice([(0, 0), (0, 8), (1, 8), (3, 1), (3, 3), (5, 2), (2, 4), (7, 7), (1, 1)])
    flags = (16 if rng.random() < 0.3 else 0) | (rng.random() < 0.05) | (8 if rng.random() < 0.04 else 0) | rng.choice([0, 0, 0, 2, 4])
    offset = HEAD + rng.randrange(0, 40 // k) * k
    mem = [0] * HEAD + [rng.choice([0, 1, 97, 127, 128, 255, 255, rng.randrange(256)]) for _ in range(LONG - HEAD)]
    if t == 13:
        mem[-1] = 0
    if rng.random() < 0.3:
        # the last member of the object: its bytes are the last ones, also behind the items
        offset = LONG - k - (size * item + 7) // 8 * 8 * (flags >> 4 & 1)
    pointers = []
    op = "get" if rng.random() < 0.4 else "set"
    if t == 13 and rng.random() < 0.7:
        # a text at each place where the member can be
        s = rng.choice(TEXTS[:9])
        offset = HEAD + rng.randrange(40)
        if rng.random() < 0.3:
            # the NUL is the last byte of the object
            offset = LONG - len(s) - 1 - (size * item + 7) // 8 * 8 * (flags >> 4 & 1)
        for p in range(offset, LONG):
            mem[p] = (s + b"\0")[(p - LONG) % (len(s) + 1)]
        mem[-1] = 0
    if t in (5, 6, 16):
        for p in range(HEAD, LONG, 8):
            w = rng.random()
            if w < 0.35:
                a = 0
            elif t == 5:
                a = STR + 16 * rng.randrange(len(strs))
            else:
                a = OBJ + 16 * g.any()
            mem[p : p + 8] = struct.pack("<Q", a)
            if a:
                pointers.append(p)
    w = rng.random()
    cur = None
    if op == "get":
        v = None
    elif w < 0.06 or t in (6, 16) and w < 0.4:
        v = None
    elif rng.random() < 0.08:
        v, cur = rng.choice([lambda: g.add(["int", "-1"]), lambda: g.add(["int", "5"]), lambda: g.add(["float", gta.bits(-1.0)]), lambda: g.add(["float", gta.bits(2.5)]), lambda: g.add(["str", None, [97]]), lambda: g.add(["str", None, [97, 98]]), lambda: 1])(), rng.randrange(3)
    elif w > 0.8:
        v = g.any()
    elif t == 14:
        v = g.add(["bool", rng.random() < 0.5])
    elif t in (3, 4):
        v = rng.choice([g.flt, g.flt, g.num, lambda: g.obj("float"), lambda: g.obj("index")])()
    elif t == 7:
        v = g.text(rng.choice([1, 1, 1, 1, 0, 2]))
    elif t in (6, 16):
        v = g.any()
    else:
        v = g.obj("index") if rng.random() < 0.15 else g.num(UNIT.get(t))
    return {"op": op, "self": g.add(["obj", g.name(), {}]), "size": size, "item": item, "name": rng.choice(["x", "name", "\u00e9t", "n" * 60, ""]), "type": t, "offset": offset, "flags": int(flags), "mem": mem, "pointers": pointers, "v": v, "cur": cur if op == "set" else rng.randrange(3) if t not in (5, 7, 13) and rng.random() < 0.05 else None}


def gen_case(rng):
    g = gta.Gen(rng, rng.random() < 0.4)
    g.add(["bool", True])
    strs = [list(rng.choice(TEXTS)) for _ in range(3)]
    ops = []
    for _ in range(rng.choice([1, 2, 3])):
        w = rng.random()
        ops.append(compare(rng) if w < 0.2 else member(g, rng, strs))
    return {"mod": "corelibs", "fn": "smb.run", "vals": g.vals, "names": g.names, "error": rng.random() < 0.2, "strs": strs, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
