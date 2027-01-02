"""The setup of Modules/unicodedata.c: lean/PyLean/CoreLibs/Ums against the C functions.

A case is one call for one of two modules, and the number of the outside call that fails, if there is one. The answer, the exception, the states of both modules and the calls with their arguments in order are compared."""

import common
import corelibs_cln

shim = corelibs_cln.build("corelibs_ums_shim")
COUNT = {}


def gen_case(rng):
    f = rng.choice(["state", "old", "old", "capi", "exec", "exec", "exec", "exec", "init"])
    last = {"exec": 8}.get(f, 0)
    return dict(mod="corelibs", fn="ums.run", f=f, m=rng.randrange(2), used=rng.randrange(2), refuse=rng.choice([-1, rng.randint(0, last), rng.randint(0, last + 1)]), t=rng.randrange(2),
                name=rng.choice(["3.2.0", "4.1.0", "", "x y", "17"]), getrecord=rng.choice(["get_change_3_2_0", "other_record", "NULL"]), normalization=rng.choice(["normalization_3_2_0", "other_norm", "NULL"]))


def run_python(c):
    r = shim.run(c["f"], c["m"], c["used"], c["refuse"], c["t"], c["name"], c["getrecord"], c["normalization"])
    k = c["f"] if c["f"] == "state" else "%s %s" % (c["f"], r[1])
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": str(r) if type(r) is int else "; ".join(r)}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
