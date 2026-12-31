"""Python/modsupport.c: lean/PyLean/CoreLibs/Msp against the C functions, called through corelibs_msp_shim.c: the converters, the functions that put an object into a module, PyABIInfo_Check() and the version numbers.

The objects are those of corelibs_gta.py; some stand for a module, which is a new one for each call. The test shows what is new in the dict of the module, and how many references to the value a call takes or gives."""

import importlib.util
import subprocess
import sysconfig
import tempfile
import types
import warnings
from pathlib import Path

import common
import corelibs_gta as gta

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_msp_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_msp_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_msp_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
gta.shim, gta.log = shim, shim.log
log, NULL = shim.log, shim.NULL
COUNT = {}


def points(t):
    return str([ord(c) for c in t])


def call(case, o, vals):
    op = o["op"]
    if op == "packfull":
        return "%d" % shim.packfull(*[int(o[k]) for k in ("x", "y", "z", "level", "serial")])
    if op == "pack":
        return "%d" % shim.pack(int(o["x"]), int(o["y"]))
    cur = NULL if o.get("cur") is None else gta.XS[o["cur"]]
    target = "-"
    if op in ("convert", "nonneg"):
        r, x, e, called = shim.convert(op, vals[o["o"]], cur)
        target = "-" if x is NULL else str(x)
        good = r == 1
    elif op == "check":
        r, x, e, called = shim.check(o["info"], None if o["name"] is None else bytes(o["name"]), cur)
        good = r == 0
    else:
        m = types.ModuleType("m") if o["mod"] in case["mods"] else vals[o["mod"]]
        before = dict(vars(m)) if o["mod"] in case["mods"] else {}
        if op == "type":
            name, ready = next(t[1:] for t in case["types"] if t[0] == o["o"])
            r, x, e, called = shim.addtype(m, None if name is None else bytes(name), ready, cur)
        else:
            v = int(o["int"]) if op == "int" else bytes(o["text"]) if op == "string" else NULL if o["value"] is None else vals[o["value"]]
            r, x, e, called = shim.add(op, m, bytes(o["name"]), v, cur)
        good = r == 0
        new = [(k, v) for k, v in (vars(m) if before else {}).items() if k not in before]
        for k, v in new:
            if op == "type":
                assert v is x
                called.append("set %s v%d" % (points(k), o["o"]))
            elif op == "int":
                called.append("set %s int %d" % (points(k), v))
            elif op == "string":
                called.append("set %s str %s" % (points(k), points(v)))
            else:
                called.append("set %s %s" % (points(k), gta.oid(v, vals)))
        if op in ("ref", "add", "object") and o["value"] is not None:
            called += ["decref"] * (len(new) - x)
        elif op in ("int", "string") and (r == 0 or e is not NULL and o["value"] == "made"):
            called.append("decref")
    c = COUNT.setdefault(op, [0, 0])
    c[0] += 1
    c[1] += good
    return "%s %s %s [%s]" % ("true" if good else "false", target, gta.exc(e), ", ".join(called))


def run_python(case):
    names, vals = case["names"], []
    for k, v in enumerate(case["vals"]):
        vals.append(gta.make(k, v, names, vals) if v[0] != "cls" else type(vals[v[2]]))
    res = []
    with warnings.catch_warnings():
        warnings.simplefilter("error" if case["error"] else "always")
        old = warnings._showwarnmsg
        warnings._showwarnmsg = gta.warned
        try:
            for o in case["ops"]:
                log.clear()
                res.append(call(case, o, vals))
            log.clear()
            return {"ok": res}
        finally:
            warnings._showwarnmsg = old


NAMES = [b"x", b"name", b"", "\u00e9t\u00e9".encode(), b"a.b", b"n" * 300, "\U0001f600".encode()]
BAD = [b"\xff", b"a\xe9", b"\xed\xa0\x80", b"\xe2\x82"]
INTS = [0, 1, -1, 3, 14, 15, 16, 127, 128, 255, 256, 257, -128, -256, 2**31 - 1, -(2**31)]


def text(rng, p=0.06):
    return list(rng.choice(BAD if rng.random() < p else NAMES))


def info(rng):
    w = rng.random()
    if w < 0.03:
        return None
    major = 1 if w < 0.92 else rng.choice([0, 2, 255])
    flags = rng.choice([1, 2, 3, 1, 2, 3, 6, 7, 4, 0, 8, 10, 12, 9, 11, 5, 16, 0x8000, rng.randrange(65536)])
    abi = rng.choice([0, 0x030F02F0, 0x030F02F0, 0x030F0000, 0x030FFFFF, 0, 0x030F02F0, 0x030E00F0, 0x03100000, 0x030F02F1, 0x030F02EF, 0x03020000, 0x0301FFFF, 0x03030000, 1, 0x02070000, 0xFFFFFFFF, 0x80000000, 0x04000000, 0x030EFFFF, rng.randrange(2**32), 0x03000000 | rng.randrange(2**24)])
    return [major, rng.choice([0, 1, 255]), flags, rng.choice([0, 0x030F02F0, 2**32 - 1]), abi]


def gen_case(rng):
    g = gta.Gen(rng, rng.random() < 0.4)
    ops, mods, classes = [], [], []
    for _ in range(rng.choice([1, 2, 3])):
        cur = rng.randrange(3) if rng.random() < 0.1 else None
        w = rng.random()
        if w < 0.3:
            v = rng.random()
            if v < 0.1:
                o = 0
            elif cur is not None or v < 0.6:
                o = g.num() if rng.random() < 0.8 else g.add(["int", "-1"])
            elif v < 0.8:
                o = g.obj("index")
            else:
                o = g.any()
            ops.append({"op": rng.choice(["convert", "nonneg"]), "o": o, "cur": cur})
        elif w < 0.55:
            ops.append({"op": "check", "info": info(rng), "name": None if rng.random() < 0.3 else text(rng), "cur": None})
        elif w < 0.63:
            i = lambda: str(rng.choice(INTS) if rng.random() < 0.7 else rng.randrange(-(2**31), 2**31))
            ops.append({"op": "packfull", "x": i(), "y": i(), "z": i(), "level": i(), "serial": i()} if rng.random() < 0.6 else {"op": "pack", "x": i(), "y": i()})
        else:
            m = g.add(["obj", g.name(), {}])
            if rng.random() < 0.92:
                mods.append(m)
            op = rng.choice(["ref", "add", "object", "int", "string", "type"])
            o = {"op": op, "mod": m, "name": text(rng), "cur": None, "value": None}
            if op == "int":
                o["int"] = str(rng.choice([x for x in gta.EDGES if -(2**63) <= x < 2**63]))
                o["value"] = "made"
            elif op == "string":
                o["text"] = text(rng, 0.15)
                o["value"] = None if bytes(o["text"]) in BAD else "made"
            elif op == "type":
                o["o"] = g.add(["obj", g.name(), {}])
                name = rng.choice([b"x", b"m.X", b"a.b.C", b".", b"m.", b"X1", "m.\u00e9".encode()])
                ready = rng.random() < 0.4
                classes.append([o["o"], None if not ready and rng.random() < 0.25 else list(name), ready])
            else:
                o["value"] = None if rng.random() < 0.15 else g.add(["obj", g.name(), {}])
                o["cur"] = rng.randrange(3) if o["value"] is None and rng.random() < 0.5 else None
            ops.append(o)
    return {"mod": "corelibs", "fn": "msp.run", "vals": g.vals, "names": g.names, "error": rng.random() < 0.2, "mods": mods, "types": classes, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
