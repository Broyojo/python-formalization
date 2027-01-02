"""The way through Modules/main.c from Py_Main() to the exit code: lean/PyLean/CoreLibs/Mrm against the C functions.

A case is one call with what each outside call answers. The exit code or that the process ends, unhandled_keyboard_interrupt and the calls with their arguments in order are compared."""

import os
import tempfile
from pathlib import Path

import common
import corelibs_cln

CALL = "    pymain_run_python(&exitcode);\n"
text = (corelibs_cln.SRC / "Modules/main.c").read_text()
assert text.count(CALL) == 1
with tempfile.TemporaryDirectory() as tmp:
    Path(tmp, "mrm_cut.c").write_text(text.replace(CALL, "    my_run(&exitcode);\n"))
    os.environ["CPATH"] = tmp
    shim = corelibs_cln.build("corelibs_mrm_shim")
    del os.environ["CPATH"]
COUNT = {}


def status(rng, good):
    k = 0 if rng.random() < good else rng.choice([1, 2])
    return [[0, "", "", 0], [1, rng.choice(["f", "init_x"]), rng.choice(["memory allocation failed", "no"]), 0], [2, "", "", rng.choice([0, 1, 2, 120, -1, 255])]][k]


def gen_case(rng):
    f = rng.choice(["init", "init", "free", "sigint", "error", "runmain", "runmain", "main", "main", "main", "pymain", "pymain", "bytesmain", "bytesmain"])
    good = rng.choice([1, .8, .8, .5])
    st = [status(rng, good) for _ in range(4)]
    if f == "error":
        st[0] = status(rng, 0)
    return dict(mod="corelibs", fn="mrm.run", f=f, args=[rng.choice([0, 1, 2, 2**31 - 1]), rng.randrange(2), rng.randrange(1, 99), rng.randrange(1, 99)], st=st,
                num=[rng.choice([0, 0, 1, 2, 120, 130, -1]), int(rng.random() < .25), rng.choice([0, 0, 0, -1, -1, 1]), int(rng.random() < .1), int(rng.random() < .3), rng.randrange(2), rng.randrange(2)])


def run_python(c):
    r, flag, log = shim.run(c["f"], tuple(c["args"]), tuple(map(tuple, c["st"])), tuple(c["num"]))
    k = c["f"] + (" ended" if r == "ended" else "" if r == "void" else " status " + r[0] if c["f"] == "init" else " 120" if r == "120" else " code")
    k += " " + next((w for w in ("perror", "kill", "exitStatus", "runPython") if any(l.startswith(w) for l in log)), "-")
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": "; ".join([r, str(flag), *log])}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
