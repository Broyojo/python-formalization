"""Differential test: deleting io.BufferedReader/Writer/Random and io.BufferedRWPair
(`buffered_dealloc`, `bufferedrwpair_dealloc`) against `PyIO/BufDealloc.lean`.

Usage: python3 difftest/pyio_dealloc_diff.py [--cases N] [--seed S]

`buf_cdel`: a case of pyio_buffered_diff.py (C only, scripted raw stream: `closed`
answers that lie, raise or are objects whose `__bool__` raises, `write` failures,
`close()` failures, `_dealloc_warn`, re-entering hooks during the operations), then the
object's last reference is dropped with weak references to it whose callbacks log and
may raise. `sys.unraisablehook` logs what the finalizer and the callbacks report (class,
message, `__context__`, `err_msg`). With `keep`, the raw's `_dealloc_warn` stores its
`source` (the object resurrects); the harness then notes it and releases the object.
Compared: every operation's result, the raw's whole call log (with what the finalizer
called), its contents and position, and the events.

`rwpair_del`: io.BufferedRWPair over two scripted raws, some reads and writes through
the pair, then the pair's last reference is dropped (its weak reference callbacks, then
the reader's and the writer's own finalization). Compared: results, both raw logs, events.
"""

import gc
import io
import json
import os
import sys
import weakref

import common
import pyio_buffered_diff as B

EV = []
EV_ON = [False]


def hook(u):
    if not EV_ON[0]:
        return
    n = B.norm(u.exc_value)
    if u.err_msg is not None and u.err_msg.startswith("Exception ignored while calling weakref callback"):
        EV.append(["unrw", n["exc"], n["msg"]])
        return
    c = u.exc_value.__context__
    ctx = None
    if c is not None:
        nc = B.norm(c)
        ctx = [nc["exc"], nc["msg"]]
    EV.append(["unr", n["exc"], n["msg"], ctx, u.err_msg])


sys.unraisablehook = hook
BUFTYPES = (io.BufferedReader, io.BufferedWriter, io.BufferedRandom)
RawC = B.RAWS["c"]


class DelRaw(RawC):
    """The harness raw, whose `_dealloc_warn` logs the object itself as "self" once the
    harness has dropped its own reference (`deleting`), and keeps it when `keep`."""

    def __getattr__(self, a):
        d = self.__dict__
        if a == "_dealloc_warn" and d.get("deleting") and d.get("dw") is not None:
            def dealloc_warn(source):
                self.enter(["dealloc_warn", "self" if isinstance(source, BUFTYPES) else B.enc_obj(source)])
                if d.get("keep"):
                    self.kept = source
                if self.dw:
                    B.astep(self.dw.pop(0))
            return dealloc_warn
        return super().__getattr__(a)


def make_wrs(obj, flags):
    def mk(i, r):
        def cb(w):
            EV.append(["wr", i, w() is not None])
            if r:
                raise RuntimeError(f"cb{i}")
        return cb
    return [weakref.ref(obj, mk(i + 1, r)) for i, r in enumerate(flags)]


def run_ops(f, ops, out):
    for op in ops:
        out.append(B.outcome(lambda: B.apply(f, op)))
        if B.CTX["hung"]:
            return False
    return True


def run_case(c):
    B.CTX = {"hung": False}
    B.CUR_KEY[0] = "c"
    raw = DelRaw()
    raw.setup(c)
    B.CUR_RAW[0] = raw
    cls = B.CLS["c", c["kind"]]
    f = cls.__new__(cls)
    raw.buf = f
    out = []
    try:
        try:
            f.__init__(raw, c["size"])
        except Exception as e:
            r = dict(B.norm(e), log=list(raw.calls))
            raw.disarm()
            return r
        if not run_ops(f, c["ops"], out):
            return {"ok": None, "hang": True}
    except B.Deadlock:
        return {"ok": None, "hang": True}
    raw.buf = None
    raw.deleting, raw.keep = True, c["keep"]
    gc.collect()
    EV.clear()
    ws = make_wrs(f, c["wrs"])
    # a weak reference without a callback, cleared at the head of the list and so
    # invisible: it tells whether `del f` dropped the last reference
    probe = weakref.ref(f)
    EV_ON[0] = True
    del f
    if probe() is not None and getattr(raw, "kept", None) is None:
        EV_ON[0] = False
        raw.disarm()
        return {"harness": "refs"}
    if getattr(raw, "kept", None) is not None:
        EV.append(["kept"])
        raw.kept = None
        EV.append(["released"])
    EV_ON[0] = False
    del ws
    r = {"ok": out, "log": list(raw.calls), "data": list(raw.d), "pos": raw.p, "ev": list(EV)}
    raw.deleting = False
    raw.disarm()
    return r


def run_pair(c):
    B.CTX = {"hung": False}
    B.CUR_KEY[0] = "c"
    rr, rw = DelRaw(), DelRaw()
    rr.setup(c["r"])
    rw.setup(c["w"])
    rr.deleting = rw.deleting = True
    try:
        p = io.BufferedRWPair(rr, rw, c["size"])
    except Exception:
        return {"initfail": True}
    out = []
    for op in c["ops"]:
        out.append(B.outcome(lambda: B.apply(p, op)))
    gc.collect()
    EV.clear()
    ws = make_wrs(p, c["wrs"])
    probe = weakref.ref(p)
    EV_ON[0] = True
    del p
    EV_ON[0] = False
    if probe() is not None:
        return {"harness": "refs"}
    del ws
    r = {"ok": out, "logr": list(rr.calls), "logw": list(rw.calls), "ev": list(EV)}
    for x in (rr, rw):
        x.deleting = False
        x.disarm()
    return r


def run_python(c):
    if c["fn"] == "rwpair_del":
        return run_pair(c)
    if c["hooks"]:
        return forked(c)
    return run_case(c)


def forked(c):
    # run_forked of pyio_buffered_diff runs its own run_case: swap ours in for the child
    saved = B.run_case
    B.run_case = run_case
    try:
        return B.run_forked(c)
    finally:
        B.run_case = saved


def no_selfrepr(steps):
    return [{"obj": None} if "selfrepr" in s else s for s in steps]


def gen_buf(rng):
    while True:
        c = B.gen_case(rng)
        if c["fn"] != "buf_c" or c["mask"] or c.get("rlS"):
            continue
        break
    c["fn"] = "buf_cdel"
    # repr(self) inside the finalizer's report reads `name`: no SelfRepr, which needs the
    # harness's own reference to the object
    if c.get("nameS"):
        c["nameS"] = no_selfrepr(c["nameS"])
    if c["closeFail"] is None and rng.random() < 0.35:
        c["closeFail"] = ["ValueError", "cl"]
    if c.get("dwarn") is None and rng.random() < 0.35:
        c["dwarn"] = [B.astep_gen(rng) for _ in range(rng.choice([0, 1]))]
    c["keep"] = c.get("dwarn") is not None and rng.random() < 0.35
    # closed answers the finalizer may meet (lies, raises, objects, bad __bool__)
    if rng.random() < 0.4:
        c["cs"] = c["cs"] + [B.cstep(rng, "c") for _ in range(rng.choice([1, 2, 3]))]
    if rng.random() < 0.15:
        c["ops"].insert(len(c["ops"]) - 1, {"op": "set_finalizing", "b": False})
    c["wrs"] = [rng.random() < 0.4 for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    return c


def side_raw(rng, write):
    rs = [s for s in (B.rstep(rng, "c", write) for _ in range(rng.choice([0, 0, 2, 4])))
          if not (s and "bad" in s and 0 < s["bad"] < 2**63)]
    d = {"data": [rng.choice([97, 98, 10]) for _ in range(rng.choice([0, 3, 10]))],
         "rs": [] if write else rs, "ws": rs if write else [], "ss": [],
         "cs": [B.cstep(rng, "c") for _ in range(rng.choice([0, 0, 1, 3]))],
         "hooks": [], "qs": [], "flushRet": rng.choice([None, 42]),
         "closeFail": ["ValueError", "rc" if not write else "wc"] if rng.random() < 0.4 else None,
         "flags": [1, 1, 1], "mask": False}
    if rng.random() < 0.3:
        d["dwarn"] = [B.astep_gen(rng) for _ in range(rng.choice([0, 1]))]
    if rng.random() < 0.3:
        d["nameS"] = no_selfrepr([B.astep_gen(rng) for _ in range(rng.choice([1, 2]))])
    return d


def gen_pair(rng):
    size = rng.choice([1, 2, 4, 8])
    ops = []
    for _ in range(rng.choice([0, 1, 2, 4])):
        k = rng.choice(["read", "peek", "read1", "write", "write", "flush"])
        op = {"op": k, "side": "w" if k in ("write", "flush") else "r"}
        if k in ("read", "peek", "read1"):
            op["n"] = rng.choice([0, 1, 3, -1]) if k != "peek" else rng.choice([0, 1])
        if k == "write":
            op["b"] = [rng.choice([97, 122]) for _ in range(rng.choice([1, 2, 5]))]
        ops.append(op)
    return {"mod": "pyio", "fn": "rwpair_del", "size": size, "r": side_raw(rng, False), "w": side_raw(rng, True),
            "ops": ops, "wrs": [rng.random() < 0.4 for _ in range(rng.choice([0, 1, 2, 3]))]}


def gen_case(rng):
    return gen_pair(rng) if rng.random() < 0.3 else gen_buf(rng)


def main():
    import argparse
    import random
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=17000)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    rng = random.Random(args.seed)
    cases = [gen_case(rng) for _ in range(args.cases)]
    by_fn, bad, ub, shown = {}, 0, 0, 0
    seen = {"unr": 0, "unr_ctx": 0, "unr_nomsg": 0, "unrw": 0, "kept": 0, "hooks": 0}
    for c, lo in zip(cases, common.run_lean(cases)):
        ev = lo.get("ev") or []
        seen["unr"] += any(e[0] == "unr" for e in ev)
        seen["unr_ctx"] += any(e[0] == "unr" and e[3] is not None for e in ev)
        seen["unr_nomsg"] += any(e[0] == "unr" and e[4] is None for e in ev)
        seen["unrw"] += any(e[0] == "unrw" for e in ev)
        seen["kept"] += any(e[0] == "kept" for e in ev)
        seen["hooks"] += bool(c.get("hooks"))
        tot = by_fn.setdefault(c["fn"], [0, 0])
        if lo.get("ub"):
            ub += 1
            continue
        tot[0] += 1
        py = run_python(c)
        ok = "harness" not in py and common.agree(py, lo)
        if ok and "exc" in lo and "log" in lo:
            ok = py.get("log") == lo["log"]
        tot[1] += ok
        if not ok:
            bad += 1
            if shown < 20:
                shown += 1
                print(f"MISMATCH {json.dumps(c)}\n  python: {py}\n  lean:   {lo}", file=sys.stderr)
    for fn, (n, good) in sorted(by_fn.items()):
        print(f"{fn:12s} {good}/{n} agree")
    print("cases with:", seen)
    n = len(cases) - ub
    print(f"python {sys.version.split()[0]}: {n - bad}/{n} agree ({ub} ub, not compared)")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
