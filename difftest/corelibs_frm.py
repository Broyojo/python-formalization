"""The frame object, Objects/frameobject.c: lean/PyLean/CoreLibs/Frm against the attributes and methods of a frame and the C API.

A case has up to three frames: those that PyFrame_New() makes, and those of generators. Their code objects have the names, kinds, lines and flags of the case. The shim corelibs_frm_shim.c puts each frame into a
state (the fields of the frame object and of the interpreter frame, the chain of previous frames); the calls of a case then work on these frames in turn, and after each call all fields are read. An object is told
by its place in the table of the case, a new dict as D0, D1, a frame object that a call has made as N with the number of its frame."""

import gc
import importlib.util
import builtins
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
    so = tmp + "/corelibs_frm_shim.so"
    inc = sysconfig.get_paths()["include"]
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "-I" + inc, "-I" + inc + "/internal", str(Path(__file__).with_name("corelibs_frm_shim.c")), "-o", so], check=True)
    spec = importlib.util.spec_from_file_location("corelibs_frm_shim", so)
    shim = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shim)
# Two functions are not exported: their addresses come from the symbols of the program.
SYM = {l.split()[2]: int(l.split()[0], 16) for l in subprocess.run(["nm", os.path.realpath(sys.executable)], check=True, capture_output=True, text=True).stdout.splitlines() if len(l.split()) == 3}
shim.setbase(SYM["PyFrame_New"])
NULL = shim.NULL
COUNT = {}
log = []
XS = [ValueError("a"), KeyError("b"), TypeError("c"), NameError("d")]
now = {"vals": [], "frames": [], "dicts": [], "hook": None, "on": False}
Proxy = type((lambda: sys._getframe().f_locals)())


def hook(event, args):
    if event == "object.__getattr__" and now["on"] and args[1] == "f_code":
        log.append("audit " + shown(args[0]))
        if now["hook"] is not None:
            raise XS[now["hook"]]


sys.addaudithook(hook)


def shown(o):
    if o is NULL:
        return "NULL"
    for i, v in enumerate(now["vals"]):
        if v is o:
            return "v%d" % i
    for i, f in enumerate(now["codes"]):
        if f is o:
            return "C%d" % i
    if type(o) is types.FrameType:
        for i, f in enumerate(now["frames"]):
            if shim.same(o, f):
                return "N%d" % i
    if type(o) is dict and o == {}:
        for i, d in enumerate(now["dicts"]):
            if d is o:
                return "D%d" % i
        now["dicts"].append(o)
        return "D%d" % (len(now["dicts"]) - 1)
    return "? %r" % (o,)


class SSub(str):
    raises = None

    def __repr__(self):
        log.append("repr " + shown(self))
        if self.raises is not None:
            raise XS[self.raises]
        return "<%s>" % str.__str__(self)

    def __str__(self):
        log.append("str " + shown(self))
        if self.raises is not None:
            raise XS[self.raises]
        return "<%s>" % str.__str__(self)


def plain():
    a = 1
    b = 2
    return a + b


def closed(x):
    def fun():
        y = x
        return y + x

    def gen():
        yield x
        yield x + 1

    return fun, gen


def gener():
    yield 1
    yield 2


CODES = {"fun": plain.__code__, "gen": gener.__code__, "cfun": closed(1)[0].__code__, "cgen": closed(1)[1].__code__}
OPTIMIZED = 1


def build(c, filename, name):
    """The code object of a recipe"""
    n = len(c["texts"]) - c["nfree"]
    t = CODES[c["tmpl"]]
    flags = t.co_flags if c["optimized"] else t.co_flags & ~OPTIMIZED
    co = t.replace(co_varnames=tuple(c["texts"][:n]), co_nlocals=n, co_freevars=tuple(c["texts"][n:]), co_flags=flags, co_firstlineno=int(c["firstline"]), co_linetable=bytes(c["table"]), co_filename=filename, co_name=name)
    shim.kinds(co, bytes(c["kinds"]))
    return co


def make(case):
    vals = [None] * len(case["vals"])
    now.update(vals=vals, frames=[], codes=[], dicts=[])
    late = []
    for i, v in enumerate(case["vals"]):
        k = v[0]
        if k == "bool":
            vals[i] = v[1]
        elif k == "str":
            vals[i] = "".join(list(v[1]))
        elif k == "ssub":
            vals[i] = SSub(v[1])
            vals[i].raises = v[2]
        elif k == "cell":
            vals[i] = types.CellType()
        elif k == "dict":
            vals[i] = {"k": i}
        elif k == "globs":
            vals[i] = {"g": i}
        elif k == "obj":
            vals[i] = type(v[1], (), {})()
    vals[case["defaults"]] = builtins.__dict__
    for i, v in enumerate(case["vals"]):
        if v[0] == "cell" and v[1] is not None:
            vals[i].cell_contents = vals[v[1]]
        if v[0] == "globs" and v[1] is not None:
            vals[i]["__builtins__"] = vals[v[1]]
    v = lambda o: NULL if o is None else vals[o]
    keep = []
    for f in case["frames"]:
        c = f["code"]
        co = build(c, vals[c["filename"]], vals[c["name"]])
        now["codes"].append(co)
        cells = tuple(types.CellType() for _ in range(c["nfree"])) if f["closure"] in (None, []) else tuple(vals[i] for i in f["closure"])
        fun = types.FunctionType(co, {}, closure=cells or None)
        if "gen" in c["tmpl"]:
            g = fun()
            fr = g.gi_frame
            vals[f["gen"]] = g
        else:
            fr = shim.newframe(co, {}, NULL)
        vals[f["at"]] = fr
        now["frames"].append(fr)
        late.append((f, fr, fun))
    for f, fr, fun in late:
        func = None if f["closure"] is None else fun if f["closure"] else NULL
        keep.append((fr, shim.inner(fr, f["owner"], v(f["globals"]), v(f["builtins"]), v(f["locals"]), tuple(map(v, f["fast"])), f["sp"], int(f["lasti"]), func, v(f["obj"]), f["gstate"])))
        shim.outer(fr, v(f["back"]), v(f["trace"]), int(f["tlines"]), int(f["opcodes"]), int(f["lineno"]), v(f["extra"]), v(f["cache"]), v(f["saved"]))
    for f, fr, _ in late:
        if f["prevs"]:
            shim.previous(fr, now["frames"][f["prevs"][0]])
    return keep


def exc(e):
    for i, x in enumerate(XS):
        if x is e:
            return "E%d" % i
    return "%s: %s" % (type(e).__name__, re.sub(r"^\S*/(?=dictobject)", "", str(e)))


def lst(l):
    return "[" + ", ".join(map(shown, l)) + "]"


def obj(d, frame):
    return " ".join([frame, shown(d[0]), shown(d[1]), str(d[2]), str(d[3]), str(d[4]), shown(d[5]), shown(d[6]), shown(d[7])])


def ifr(d):
    return " ".join([str(d[8]), shown(d[9]), shown(d[10]), shown(d[11]), shown(d[12]), lst(d[13]), "NULL" if d[14] is NULL else str(d[14]), str(d[15]), shown(d[16])])


def ans(r):
    if type(r) is Proxy:
        return "proxy of " + shown(shim.frameof(r))
    if type(r) is int:
        return str(r)
    return shown(r)


def call(o):
    op, fr = o["op"], now["frames"][o["f"]]
    a = [NULL if i is None else now["vals"][i] for i in o["a"]]
    if op == "f_code":
        now["on"] = True
        try:
            return ans(fr.f_code)
        finally:
            now["on"] = False
    if op.endswith("="):
        if a[0] is NULL:
            delattr(fr, op[:-1])
        else:
            setattr(fr, op[:-1], a[0])
        return "0"
    if op[:2] == "f_":
        return ans(getattr(fr, op))
    if op == "clear":
        return ans(fr.clear())
    if op == "__sizeof__":
        return ans(fr.__sizeof__())
    if op == "repr":
        return re.sub(r"(?<=^<frame at )0x[0-9a-f]+", "ADDRESS", repr(fr))
    if op == "New":
        n = shim.newframe(now["codes"][o["f"]], a[0], a[1])
        d = shim.dump(n)
        return obj(d, "F0") + " / " + ifr(d)
    if op == "_New":
        d = shim.notrack(now["codes"][o["f"]])
        return obj(d, "F0")
    if op == "GetVarString":
        return ans(shim.call(op, fr, bytes(o["b"])))
    if op in ("_GetLocals", "HasHidden"):
        return ans(shim.call(op, fr, SYM["_PyFrame_" + ("GetLocals" if op == "_GetLocals" else "HasHiddenLocals")]))
    r = shim.call(op, fr, *a)
    return r if op in ("FastToLocals", "LocalsToFast") else ans(r)


def run_python(case):
    gc.disable()
    keep = make(case)
    res = []
    try:
        for o in case["ops"]:
            c = COUNT.setdefault(o["op"], [0, 0])
            c[0] += 1
            log.clear()
            now["hook"] = o["hook"]
            try:
                r = call(o)
                c[1] += 1
            except Exception as e:
                r = "raise " + exc(e)
            fs = []
            called = "[" + ", ".join(log) + "]"
            for i, f in enumerate(now["frames"]):
                d = shim.dump(f)
                fs.append("%s / %s %d" % (obj(d, "F%d" % i), ifr(d), d[17]))
            res.append("%s | %s | [%s]" % (r, called, ", ".join(fs)))
    finally:
        for k in keep:
            shim.restore(*k)
        for f in now["frames"]:
            shim.outer(f, NULL, NULL, 1, 0, 0, NULL, NULL, NULL)
        now.update(vals=[], frames=[], codes=[], dicts=[])
    return {"ok": res}


NAMES = ["aa", "bb", "cc", "dd", "it's"]
OPS = ["f_locals", "f_locals", "GetLocals", "_GetLocals", "_GetLocals", "HasHidden", "GetLineNumber", "GetLineNumber", "f_lineno", "f_lineno", "f_lasti", "GetLasti", "f_globals", "GetGlobals", "f_builtins", "GetBuiltins", "f_code", "GetCode", "f_generator",
       "GetGenerator", "f_back", "f_back", "GetBack", "GetBack", "IsEntry", "f_trace", "f_trace=", "f_trace=", "f_trace_opcodes", "f_trace_opcodes=", "f_trace_opcodes=", "tp_clear", "clear", "clear", "clear", "__sizeof__", "repr", "repr", "GetVar", "GetVar", "GetVar",
       "GetVarString", "GetVarString", "FastToLocalsWithError", "FastToLocals", "LocalsToFast", "New", "New", "_New"]


def svarint(n):
    n = -n << 1 | 1 if n < 0 else n << 1
    out = []
    while n >= 64:
        out.append(64 | n & 63)
        n >>= 6
    return out + [n]


def lines(rng, units, first):
    """A line table, and the line of each unit: -1 for a stretch without a line"""
    table, res, line = [], [], first
    while len(res) < units:
        n = min(rng.randint(1, 8), units - len(res))
        if rng.random() < 0.15:
            table.append(128 | 15 << 3 | n - 1)
            res += [-1] * n
        else:
            d = rng.choice([0, 1, 1, 2, 5, -1, 100, 5000, -line, -line - 3]) if rng.random() < 0.9 else rng.randint(-70, 70)
            line += d
            table += [128 | 13 << 3 | n - 1] + svarint(d)
            res += [line] * n
    return table, res


def gen_case(rng):
    vals = [["none"], ["bool", True], ["bool", False], ["dict"]]

    def add(v):
        vals.append(v)
        return len(vals) - 1

    names = [add(["str", n]) for n in NAMES]
    plain_ = [add(["obj", rng.choice(["Obj", "T", "a_class_" * 40])]) for _ in range(4)] + [0, 1, names[0]]
    dicts = [add(["dict"]) for _ in range(3)]
    cells = [add(["cell", rng.choice([None] + plain_ * 2)]) for _ in range(3)]
    count = rng.choice([1, 2, 3, 3])
    at = [add(["frame", k]) for k in range(count)]
    gens = [add(["gen", k]) for k in range(count)]
    ods = lambda p: None if rng.random() < p else rng.choice(plain_ + dicts)
    frames = []
    for k in range(count):
        tmpl = rng.choice(["fun", "fun", "gen", "cfun", "cgen"])
        isgen = "gen" in tmpl
        nfree = rng.choice([1, 1, 2]) if tmpl[0] == "c" else 0
        n = rng.choice([0, 1, 2, 2, 3]) + nfree
        ns = rng.sample(range(5), n)
        if n > 1 and rng.random() < 0.08:
            ns[-1] = ns[0]
        optimized = rng.random() < 0.6
        kinds = [rng.choice([0x20, 0x20, 0x26, 0x40, 0x60, 0x30, 0x30, 0x50]) for _ in range(n - nfree)] + [0x80] * nfree
        fn = add(["str", "dir/file.py"]) if rng.random() < 0.7 else add(["ssub", "f", rng.choice([None, None, rng.randrange(4)])])
        nm = add(["str", rng.choice(["fun", "a'b", "<module>"])]) if rng.random() < 0.7 else add(["ssub", "n", rng.choice([None, None, rng.randrange(4)])])
        first = rng.choice([1, 10, 700])
        code = {"tmpl": tmpl, "names": [names[i] for i in ns], "texts": [NAMES[i] for i in ns], "kinds": kinds, "optimized": optimized, "nfree": nfree, "firstline": str(first), "table": [128 | 15 << 3], "filename": fn, "name": nm}
        co = CODES[tmpl].replace(co_varnames=tuple("v%d" % i for i in range(n - nfree)), co_nlocals=n - nfree, co_freevars=tuple("f%d" % i for i in range(nfree)))
        start, stack, size, units, copyfree = shim.info(co)
        code["table"], ls = lines(rng, units, first)
        code.update(first=start, stack=stack, size=size, copyfree=bool(copyfree), lines=[str(l) for l in ls])
        gstate = rng.choice([0, 0, 0, 1, 1, 2, 3, 4, 5]) if isgen else 0
        owner = 1 if isgen else rng.choice([2, 2, 2, 2, 0, 3])
        lasti = rng.choice([-1, 0, 0, start, start + 1] + [rng.randrange(units) for _ in range(5)])
        closure = []
        if nfree and (lasti < 0 or rng.random() < 0.5):
            closure = rng.choice([None, [rng.choice(cells) for _ in range(nfree)], [rng.choice(cells) for _ in range(nfree)]])
        # The place of a free variable is empty only above stackpointer: the C code takes for granted that it holds a cell, once the frame has run COPY_FREE_VARS.
        sp = n if isgen and gstate == 0 else rng.choice([None, n, n, n, rng.randint(0, n)])
        fast = []
        for i, q in enumerate(kinds):
            w = rng.random()
            if q == 0x80:
                fast.append(rng.choice(cells) if w < 0.9 or sp is None or i < sp else None)
            elif q & 0x40:
                fast.append(rng.choice(cells) if w < 0.6 else rng.choice(plain_) if w < 0.8 else None)
            else:
                fast.append(rng.choice(plain_) if w < 0.65 else None)
        frames.append({"at": at[k], "gen": gens[k], "code": code, "owner": owner, "globals": rng.choice(dicts + [None]), "builtins": rng.choice(dicts + [None]), "locals": rng.choice(dicts + [None]), "fast": fast, "sp": sp, "lasti": str(lasti), "closure": closure,
                       "obj": at[k] if isgen or rng.random() < 0.3 else None, "gstate": gstate, "back": rng.choice([None, None, None, rng.choice(at)]), "trace": ods(0.5), "tlines": rng.random() < 0.5, "opcodes": rng.random() < 0.4, "lineno": str(rng.choice([0, 0, 0, -1, -1, 5, 99])),
                       "extra": ods(0.7), "cache": ods(0.7), "saved": ods(0.7), "prevs": []})
    # The chain of previous frames: each frame leads to one with a higher number. The frame of a generator that was not started stands in no chain.
    fresh = [f["owner"] == 1 and f["gstate"] == 0 for f in frames]
    for k in reversed(range(count)):
        later = [j for j in range(k + 1, count) if not fresh[j]]
        if later and not fresh[k] and rng.random() < 0.85:
            j = later[0] if rng.random() < 0.7 else rng.choice(later)
            frames[k]["prevs"] = [j] + frames[j]["prevs"]
    defaults = add(["dict"])
    globs = [add(["globs", rng.choice([None] + dicts)]) for _ in range(2)]
    ops = []
    for _ in range(rng.choice([1, 2, 4, 6, 8])):
        op = rng.choice(OPS)
        k = rng.randrange(count)
        f = frames[k]
        # A generator that was not started gives its frame away in clear(), and copies only the places below stackpointer: behind tp_clear() that is none, and the rest of the new frame is not initialised.
        if op == "tp_clear" and fresh[k]:
            op = "clear"
        o = {"op": op, "f": k, "a": [], "hook": rng.choice([None, None, None, rng.randrange(4)]) if op == "f_code" else None, "b": []}
        own = [i for i, x in enumerate(f["fast"]) if x is not None]
        text = NAMES[names.index(f["code"]["names"][rng.choice(own)])] if own and rng.random() < 0.75 else rng.choice(NAMES)
        if op == "f_trace=":
            o["a"] = [rng.choice([None, 0, f["trace"]] + plain_ * 2)]
        elif op == "f_trace_opcodes=":
            o["a"] = [rng.choice([1, 1, 1, 2, 2, 2, 0] + plain_[:1])]
        elif op == "GetVar":
            w = rng.random()
            o["a"] = [names[NAMES.index(text)] if w < 0.5 else add(["str", text]) if w < 0.75 else add(["ssub", text, rng.choice([None, None, rng.randrange(4)])]) if w < 0.9 else rng.choice(plain_ + dicts + at + cells)]
        elif op == "GetVarString":
            o["b"] = list(text.encode()) + ([255] if rng.random() < 0.1 else [])
        elif op == "New":
            o["a"] = [rng.choice(globs * 3 + dicts + [plain_[0]]), rng.choice([None] + dicts + plain_)]
        ops.append(o)
    return {"mod": "corelibs", "fn": "frm.run", "vals": vals, "defaults": defaults, "frames": frames, "ops": ops}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
