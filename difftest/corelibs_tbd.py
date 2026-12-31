"""Python/traceback.c, dumping: lean/PyLean/CoreLibs/Tbd against PyUnstable_DumpTraceback(), PyUnstable_DumpTracebackThreads() and _Py_DumpStack(), called through corelibs_tbd_shim.c.

A case has some threads, each of which waits in a C function behind a stack of Python functions with names, names of files and lines that the case chooses, and has a name of its own; then the stack of one, or of all, is written to a file. The number of a thread is told by the order of the threads, and the frames of the main thread, which runs this file, are written as one.
For the C stack a thread of C code calls _Py_DumpStack() from functions that are called a known number of times. The addresses are read once from what it writes; the names and distances come from dladdr1()."""

import _thread
import gc
import importlib.util
import os
import re
import subprocess
import sys
import sysconfig
import tempfile
import types
from pathlib import Path

import common

with tempfile.TemporaryDirectory() as tmp:
    so = tmp + "/corelibs_tbd_shim.so"
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-fno-optimize-sibling-calls", "-w", "-I" + sysconfig.get_paths()["include"], str(Path(__file__).with_name("corelibs_tbd_shim.c")), "-o", so, "-ldl", "-lpthread"], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_tbd_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)

FD = os.memfd_create("tbd")
COMM = Path("/proc/self/comm").read_bytes().rstrip(b"\n")
COUNT = {}
gc.disable()


def f(s):
    return s[0](s[1:] if len(s) > 2 else s[1])


CODE = f.__code__
NOLINE = bytes([0x80 | 15 << 3 | 7]) * (len(CODE.co_code) // 16 + 1)


def written():
    n = os.lseek(FD, 0, os.SEEK_END)
    data = os.pread(FD, n, 0)
    os.ftruncate(FD, 0)
    os.lseek(FD, 0, os.SEEK_SET)
    return data


def function(j):
    code = CODE.replace(co_filename="".join(map(chr, j[0])), co_name="".join(map(chr, j[1])), **({"co_linetable": NOLINE} if j[2] is None else {"co_firstlineno": j[2] - 1}))
    return types.FunctionType(code, {"len": len})


STACKS = {}
for d in [0, 1, 2, 5, 20, 25, 26, 27, 28, 29, 30, 31, 32, 40, 50, 51, 52]:
    shim.stack(FD, d)
    at = [int(x, 16) for x in re.findall(rb" \[0x([0-9a-f]+)\]\n", written())]
    l = []
    for p in at:
        name, base, sym, addr = shim.info(p)
        l.append([p, name and list(name), base, None if sym is None else list(sym.encode()), addr])
    STACKS[d] = l


def run_python(case):
    op = case["op"]
    n = COUNT.setdefault(op, [0, 0])
    n[0] += 1
    if op == "stack":
        n[1] += 1
        shim.stack(FD, case["depth"])
        return {"ok": list(written())}
    ts = case["threads"]
    main = len(ts) - 1
    ids = {}
    # The newest thread is the first of the list.
    for k in reversed(range(main)):
        funs = [function(j) for j in ts[k]["frames"] if j is not None]
        end = (k, bytes(ts[k]["name"]))
        funs.reverse()
        if funs:
            _thread.start_new_thread(funs[0], ((*funs[1:], shim.park, end),))
        else:
            _thread.start_new_thread(shim.park, end)
        ids[k] = shim.wait_for(k)
    ids[main] = shim.me(main)
    r = []
    if op == "one":
        shim.one(FD, case["which"] - 1)
    else:
        go = lambda *_: r or r.append(shim.all(FD, case["interp"], -1 if case["null"] else case["current"] - 1, case["max"]))
        if case["gc"]:
            gc.callbacks.append(go)
            gc.collect(0)
            gc.callbacks.remove(go)
        else:
            go()
        assert r == [None], r
    data = written()
    for k in range(main):
        shim.release(k)
    while _thread._count() > 0:
        os.sched_yield()
    for k, x in ids.items():
        data = data.replace(b"0x%016x" % x, b"0x%016x" % (k + 1))
    i = data.find(b"hread 0x%016x" % (main + 1))
    if i >= 0:
        # The frames of the main thread
        i = data.index(b"\n", i) + 1
        if data.startswith(b"  Garbage", i):
            i = data.index(b"\n", i) + 1
        data = data[:i] + b'  File "main", line 1 in main\n'
    n[1] += b"File" in data and b"???" not in data
    return {"ok": list(data)}


def gen_case(rng):
    op = rng.choice(["one", "one", "one", "all", "all", "all", "all", "stack"])
    if op == "stack":
        d = rng.choice(list(STACKS))
        return {"mod": "corelibs", "fn": "tbd.run", "op": op, "depth": d, "at": STACKS[d]}

    def text():
        r = rng.random()
        if r < 0.6:
            return list(map(ord, rng.choice(["a.py", "f", "/tmp/x y.py", "<module>", "<stdin>", "~", "\\", '"', ""])))
        if r < 0.9:
            return [rng.choice([32, 126, 65, 127, 31, 10, 0, 0x80, 0xE9, 0xFF, 0x100, 0x20AC, 0xD800, 0xDCFF, 0xFFFF, 0x10000, 0x1F600, 0x10FFFF]) for _ in range(rng.randrange(1, 9))]
        c = rng.choice([[97], [97], [233], [97, 98, 0x20AC]])
        return (c * 502)[:rng.choice([499, 500, 501, 502, 502])]

    def thread():
        n = rng.choice([1, 1, 2, 3, 4]) if rng.random() < 0.94 else rng.choice([0, 0, 20, 98, 99, 100, 101, 102, 120])
        frames = [[text(), text(), rng.choice([1, 2, 7, 10, 99, 100, 123456, 2**31 - 1, 5, 6, None if rng.random() < 0.4 else 3])] for _ in range(min(n, 4))]
        frames = [frames[i % len(frames)] for i in range(n)]
        # Behind them are the frame of the C code that began the first function, and the last one of the thread.
        return {"frames": frames + [None] * (2 if n else 1), "name": list(rng.choice([b"", b"w", b"worker-1", b"abc def", b"123456789012345", b"\xc3\xa9"]))}

    nt = rng.choice([1, 1, 2, 2, 3, 4])
    threads = [thread() for _ in range(nt)]
    threads.append({"frames": [[list(b"main"), list(b"main"), 1]], "name": list(COMM)})
    null = rng.random() < 0.4
    return {"mod": "corelibs", "fn": "tbd.run", "op": op, "threads": threads, "which": rng.randrange(1, nt + 1), "null": null, "current": nt + 1 if null or rng.random() < 0.3 else rng.randrange(1, nt + 1), "interp": rng.random() < 0.5,
        "max": rng.choice([0, 0, 0, 100, 1, 2, nt, nt + 1, nt + 2, -1]), "gc": op == "all" and rng.random() < 0.15}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
