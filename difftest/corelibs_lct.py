"""The location table of a code object, Objects/codeobject.c: lean/PyLean/CoreLibs/Lct against co_lines(), co_positions() and the C functions.

Tables come from the compiler (functions of the standard library and small sources) and from a writer here that makes each kind of entry; code.replace() puts them into a code object. The shim corelibs_lct_shim.c calls the functions
that Python code cannot reach, and switches code_debug_ranges off for one call of replace(), which then leaves the columns out."""

import importlib.util
import os
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_lct_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_lct_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_lct_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
SYM = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", os.path.realpath(sys.executable)], check=True, capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
shim.setup(*(SYM[n] for n in ("PyCode_Addr2Line", "_PyCode_InitAddressRange", "_PyCode_CheckLineNumber", "_PyLineTable_PreviousAddressRange", "_PyLineTable_NextAddressRange", "_PyCode_SafeAddr2Line")))
COUNT = {}


def inner(c):
    yield c
    for x in c.co_consts:
        if isinstance(x, types.CodeType):
            yield from inner(x)


REAL = []
for name in ("ast", "argparse", "bisect", "contextlib", "copy", "heapq", "textwrap", "queue", "types", "fractions"):
    source = Path(importlib.util.find_spec(name).origin).read_text()
    REAL += [c for c in inner(compile(source, name, "exec")) if len(c.co_linetable) < 700]
BASE = REAL[0]


def number(v):
    out = []
    while v > 63:
        out.append(64 + v % 64)
        v //= 64
    return out + [v]


def step(rng, wide):
    if wide:
        return rng.choice([0, 1, 2**31, 2**32 - 1, 2**32 - 2, 2**33 + 5, 2**36 - 1, 63, 64, 4095, 4096])
    d = rng.choice([0, 1, 1, 2, 5, 31, 32, 33, 100, 2000, -1, -1, -3, -32, -40])
    return 2 * d if d >= 0 else 1 - 2 * d


def entry(rng, wide):
    units = rng.randrange(8)
    kind = rng.choice([0, 1, 5, 9, 10, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15])
    head = [128 + 8 * kind + units]
    if kind < 10:
        return head + [rng.randrange(128)]
    if kind < 13:
        return head + [rng.randrange(128), rng.randrange(128)]
    if kind == 13:
        return head + number(step(rng, wide))
    if kind == 14:
        big = [0, 1, 2, 63, 64, 90, 200] + ([2**31, 2**31 - 1, 2**32 - 1, 2**36 - 1] if wide else [])
        return head + number(step(rng, wide)) + number(rng.choice([0, 0, 1, 3, 70])) + number(rng.choice(big[1:] if rng.random() < 0.8 else big)) + number(rng.choice(big))
    return head


def run_python(case):
    t = bytes(case["table"])
    co = BASE.replace(co_linetable=t, co_firstlineno=1, co_code=bytes([9, 0]) * (case["nbytes"] // 2))
    shim.first(co, case["first"])
    lines = [list(x) for x in co.co_lines()]
    positions = [list(x) for x in co.co_positions()]
    shim.ranges(False)
    try:
        bare = co.replace(co_firstlineno=1)
    finally:
        shim.ranges(True)
    COUNT["lines"] = COUNT.get("lines", 0) + len(lines)
    COUNT["none"] = COUNT.get("none", 0) + sum(x[2] is None for x in lines)
    return {"ok": {"lines": lines, "positions": positions, "law": True, "addr": [shim.addr2line(co, a) for a in case["addrs"]], "safe": [shim.safe(co, a) for a in case["safe"]],
                   "loc": [shim.location(co, a) for a in case["addrs"]] if t else [], "walk": shim.walk(co, case["walk"]), "bare": list(bare.co_linetable)}}


def gen_case(rng):
    if rng.random() < 0.4:
        c = rng.choice(REAL)
        table, first, units = list(c.co_linetable), rng.choice([c.co_firstlineno, c.co_firstlineno, 1, 0]), len(c.co_code) // 2
    else:
        wide = rng.random() < 0.1
        table = [b for _ in range(rng.choice([0, 1, 1, 2, 3, 5, 8, 12])) for b in entry(rng, wide)]
        first = rng.choice([1, 1, 10, 0, -1, -5, 2**31 - 1, -(2**31)] if wide else [1, 1, 1, 10, 100, 0, -1])
        units = sum(b % 8 + 1 for b in table if b > 127)
    n = 2 * units
    places = [0, n - 1, n - 2, n // 2] + [rng.randrange(n) for _ in range(4)] if n else []
    code = max(2, n + rng.choice([0, 0, 0, 0, 4, -4]))
    return {"mod": "corelibs", "fn": "lct.run", "table": table, "first": first, "nbytes": code, "addrs": places + [-1, n, n + 6], "safe": places + [-1, -2, code - 1, code, code + 9, 2**31 - 1],
            "walk": [rng.choice([-1000, -1000, -1000, -2000, -2000, -1, -2, n, n + 1] + places) for _ in range(rng.randrange(1, 14))]}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print(COUNT)
