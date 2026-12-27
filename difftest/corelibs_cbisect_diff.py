"""Differential test of Modules/_bisectmodule.c against lean/PyLean/CoreLibs/CBisect/.

Usage: python3 difftest/corelibs_cbisect_diff.py [--cases N] [--seed S]

The scripted objects are those of accel_bisect_eff.py, with `__index__`, `NotImplemented` as an outcome, and a dict as a sequence. The
result or exception, the log of all calls and the lists at the end are compared.
"""

import _bisect

import accel_bisect_eff as eff
import common


def index(self):
    r = self._call("index", (), None)
    return r if type(r) is int else self._v


eff.S.__index__ = index
eff.CONST.update({3: NotImplemented, 4: {}})


def run(c):
    st = eff.State(c)
    st.ids.update({id(eff.CONST[3]): 3, id(eff.CONST[4]): 4})
    a, x, lo, hi, key = map(st.obj, c["args"])
    try:
        out = {"ok": st.name(getattr(_bisect, c["op"])(a, x, lo, hi, key=key))}
    except Exception as e:
        out = {"exc": type(e).__name__, "msg": "" if type(e) is StopIteration else str(e.args[0])}
    return {"ok": [out, st.log, [[st.name(y) for y in o] if type(o) is list else None for o in st.objs.values()]]}


def gen(rng):
    c = eff.gen(rng)
    c.update(mod="corelibs", fn="cbisect.run")
    if rng.random() < .04:
        c["args"][0] = rng.choice([["r", 4], ["r", 4], ["r", 0], 7, ["r", 3]])
    if rng.random() < .02:
        c["args"][4] = ["r", 4]
    p = rng.choice([0, 0, .1, .4])
    for o in c["tape"]:
        if o[1][0] in "do" and rng.random() < p:
            o[1] = ["o", ["r", 3]]
    if rng.random() < .1:
        c["args"][2 + rng.randint(0, 1)] = rng.choice([-1, -2, -2**63, 2**63 - 1, 2**63, -2**63 - 1, 2**70])
    return c


if __name__ == "__main__":
    common.main(gen, run)
