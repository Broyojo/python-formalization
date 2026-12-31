"""The iterator over the slots of a type or a module, Python/slots.c: lean/PyLean/CoreLibs/Slt against the four functions that python3 exports.

The shim corelibs_slt_shim.c lays the arrays of a case in memory and calls the functions; after each call all fields of the iterator are compared, an address as its array and the bytes behind its start."""

import importlib.util
import subprocess
import sysconfig
import tempfile
import warnings
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_slt_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_slt_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_slt_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
COUNT = {}
log = []
warnings.showwarning = lambda m, c, *a, **k: log.append("%s: %s" % (c.__name__, m))


def dump():
    states, cur, level, seen, kind, end, first, name, _, i, f, r, v = shim.dump()
    return "%s %d %d %s %d %d %d %s %d %d %d %s" % (" ".join("%d:%s" % s for s in states), cur, level, seen, kind, end, first, name, i, f, r, v)


def run_python(case):
    shim.setup(*[(k, tuple((i, f, r, (v[0],) if isinstance(v, list) else int(v)) for i, f, r, v in a)) for k, a in case["arrays"]])
    out = []
    items = 0
    failed = False
    for o in case["ops"]:
        op = o["op"]
        log.clear()
        warnings.simplefilter("error" if o["strict"] else "always")
        if op == "init":
            r = str(shim.init(o["a"], case["module"], o["legacy"], case["name"]))
        elif op == "rewind":
            # Before the end the array would be read as one of another structure.
            r = str(shim.rewind(o["a"])) if shim.dump()[5] else "not at the end"
        elif op == "saw":
            r = str(shim.saw(o["id"]))
        elif op == "rest":
            r = []
            for _ in range(100):
                more, e = shim.next()
                if not more or e is not None:
                    r.append("%s %s" % (more, "" if e is None else "%s: %s" % (type(e).__name__, e)))
                    failed |= e is not None
                    break
                d = shim.dump()
                r.append("%d %s" % (d[9], d[12]))
            r = ", ".join(r)
        else:
            more, e = shim.next()
            r = "%s %s" % (more, "" if e is None else "%s: %s" % (type(e).__name__, e))
            items += more and e is None
            failed |= e is not None
            key = "Next: " + ("the end" if not more else "a slot" if e is None else " ".join(w for w in str(e).split() if w.isalpha())[:60])
            COUNT[key] = COUNT.get(key, 0) + 1
        out.append("%s | %s | %s" % (r, log, dump()))
    key = "arrays read to the end without an exception" if not failed else "arrays with an exception"
    COUNT[key] = COUNT.get(key, 0) + 1
    return {"ok": out}


TYPE = [i for i in range(5, 84)] + [88, 89, 90, 91, 95, 96, 97, 98, 99, 107, 108]
MOD = [84, 85, 86, 87, 100, 101, 102, 103, 104, 105, 106, 109, 110]
LEAD = {0: 92, 1: 93, 2: 94}


def gen_case(rng):
    module = rng.random() < 0.6
    legacy = rng.random() < 0.4
    n = rng.choice([1, 1, 2, 3, 5, 7])
    kinds = [(2 if module else 1) if legacy else 0] + [rng.choice([0, 0, 2 if module else 1] if rng.random() < 0.95 else [1, 2]) for _ in range(n - 1)]
    clean = rng.random() < 0.6
    known = MOD if module else TYPE
    left = rng.sample(known, len(known))
    arrays = []
    for k, kind in enumerate(kinds):
        a = []
        for _ in range(rng.choice([0, 1, 2, 3, 6])):
            i = left.pop() if left and (clean or rng.random() < 0.7) else rng.choice(known)
            if clean and i in [x[0] for b in arrays for x in b[1]] + [x[0] for x in a] and i not in (85, 109):
                continue
            v = str(rng.choice([1, 2, 5, 4096, 2**31, 2**32, 2**63 - 1, 2**63, 2**64 - 1]))
            f = rng.choice([0, 0, 4, 2, 6])
            if clean:
                f |= 2
            elif rng.random() < 0.3:
                q = rng.random()
                if q < 0.4:
                    v = "0"
                elif q < 0.6:
                    i = rng.choice([0, 1, 2, 3, 4, 5, 92, 93, 94, 95, 100, 110, 111, 112, 128, 200, 32767, 32768, 65534, 65535] + TYPE + MOD)
                    v = "0" if i in (92, 93, 94) else v
                elif q < 0.8:
                    f = rng.choice([0, 1, 1, 2, 3, 5, 7, 8, 65534, 65535])
                else:
                    f |= 1
            if rng.random() < 0.05 and i > 83 and i < 92:
                i = {84: 1, 85: 2, 86: 3, 87: 4, 88: 1, 89: 2, 90: 3, 91: 4}[i]
            if kind != 0 and i not in (92, 93, 94) and rng.random() < 0.1:
                i += rng.choice([65536, -65536, 2 * 65536, 2**31 - 65536, -(2**31)])
            a.append([i, f, rng.choice([0, 0, 0, 1, 2**32 - 1]), v])
        # An array of a higher number, or rarely any one
        for _ in range(rng.choice([0, 1, 1, 2]) if n > 1 else rng.random() < 0.03):
            t = rng.randrange(k + 1, n) if k + 1 < n and rng.random() < 0.97 else rng.randrange(n)
            if clean and t <= k:
                continue
            a.insert(rng.randrange(len(a) + 1), [LEAD[kinds[t]], rng.choice([2, 2, 2, 6, 0 if not clean else 2]), 0, [t]])
        if rng.random() < 0.1:
            a.insert(rng.randrange(len(a) + 1), [0, rng.choice([0, 0, 2, 4, 1 if not clean else 0]), 0, "0"])
        arrays.append([kind, a])
    ops = [{"op": "init", "a": None if rng.random() < 0.03 else 0, "legacy": legacy}]
    m = rng.choice([0, 1, 3, 8])
    ops += [{"op": "next"} for _ in range(m)]
    if clean and rng.random() < 0.6:
        ops += [{"op": "rest"}] + [{"op": "rewind", "a": 0}] + [{"op": rng.choice(["next", "rest"])}, {"op": "rest"}]
    ops += [{"op": "saw", "id": rng.choice(known + [1, 31, 32, 63, 64, 95, 96, 110])} for _ in range(3)]
    for o in ops:
        o["strict"] = rng.random() < 0.3
    return {"mod": "corelibs", "fn": "slt.run", "module": module, "name": rng.choice([None, "m", "a.b", "\u00e9\u20ac", "x" * 30]), "arrays": arrays, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print(dict(sorted(COUNT.items())))
