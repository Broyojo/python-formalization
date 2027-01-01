"""The names of the variables of a code object, Objects/codeobject.c: lean/PyLean/CoreLibs/Cln against the C functions.

A case is a code object, compiled from a function made at random or made with code.replace(), and calls in a row; after each one the answer and what the code object has cached are compared, tuples by identity. corelibs_cln_shim.c includes
the source of codeobject.c for the static functions; the getters are those of the interpreter, the ones with an underscore those of the source."""

import importlib.util
import os
import subprocess
import sys
import sysconfig
import tempfile
from pathlib import Path

import common

SRC = next(p for p in (Path(os.environ.get("CPYTHON_SRC", "/nonexistent")), Path(common.ROOT) / "vendor/cpython-3.15", Path.home() / "pf/vendor/cpython-3.15") if p.exists())


def build(name):
    """Compile a shim that includes a source file of CPython, and load it; functions that the interpreter does not export are looked up when they are called."""
    with tempfile.TemporaryDirectory() as tmp:
        so = "%s/%s.so" % (tmp, name)
        inc = sysconfig.get_paths()["include"]
        subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-fno-strict-overflow", "-w", "-DNDEBUG", "-Wl,-z,lazy", "-I" + inc, "-I" + inc + "/internal", "-I%s/Include" % SRC, "-I%s/Include/internal" % SRC, "-I%s/Objects" % SRC, "-I%s" % SRC,
                        str(Path(__file__).with_name(name + ".c")), "-o", so], check=True)
        spec = importlib.util.spec_from_file_location(name, so)
        old = sys.getdlopenflags()
        sys.setdlopenflags(os.RTLD_LAZY)
        shim = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(shim)
        sys.setdlopenflags(old)
    return shim


COUNT = {}
POOL = ["a", "b", "c", "d", "e", "long_name", "ä"]
GETTERS = {"varnames": "co_varnames", "cellvars": "co_cellvars", "freevars": "co_freevars"}


def base():
    pass


def compiled(src, name):
    """The code object called name somewhere in the code of src"""
    todo = [compile(src, "f.py", "exec")]
    while todo:
        co = todo.pop()
        if co.co_name == name:
            return co
        todo += [c for c in co.co_consts if type(c) is type(co)]
    raise AssertionError(src)


def make(c):
    if "src" in c:
        # A new object in each case: nothing is cached.
        return compiled(c["src"], c["name"])
    v, e, f = (tuple(c[k]) for k in ("varnames", "cellvars", "freevars"))
    return base.__code__.replace(co_varnames=v, co_cellvars=e, co_freevars=f, co_nlocals=len(v))


class Tuples:
    def __init__(self):
        self.made = []

    def label(self, t):
        if t is shim.NULL:
            return "-"
        assert type(t) is tuple
        if t == ():
            return "()"
        for i, x in enumerate(self.made):
            if x is t:
                return "t%d" % i
        self.made.append(t)
        return "t%d" % (len(self.made) - 1)


def run_python(c):
    if c["fn"] == "cln.counts":
        l, e, f = shim.counts(tuple(range(c["size"])), bytes(c["kinds"]), *c["ptrs"])
        return {"ok": [str(l), str(e), str(f)]}
    if c["fn"] == "cln.set":
        t, k = shim.setinfo(c["offset"], c["name"], c["kind"], [shim.NULL if x is None else x for x in c["names"]], bytes(c["kinds"]))
        return {"ok": ["-" if x is shim.NULL else x for x in t] + list(map(str, k))}
    co, tuples, out = make(c), Tuples(), []
    for op in c["ops"]:
        k = op["op"]
        n = COUNT.setdefault(k, [0, 0])
        n[0] += 1
        try:
            if k == "init":
                r = str(shim.init(co, op["how"]))
            elif k == "names":
                r = str(["-" if x is shim.NULL else x for x in shim.names(co, op["kind"], op["num"])])
            elif k == "oparg":
                r = co._varname_from_oparg(op["i"])
            else:
                t = getattr(co, k) if op["how"] == 0 and k in GETTERS.values() else shim.call(k, co, op["how"], op["num"])
                r = tuples.label(t) + " " + str(list(t))
            n[1] += 1
        except (MemoryError, IndexError) as e:
            r = "%s: %s" % (type(e).__name__, e)
        s = shim.cached(co)
        out.append(r + " | " + ("NULL" if s is None else " ".join(map(tuples.label, s))))
    return {"ok": out}


def source(rng):
    """A function with arguments of each sort, some of them used in a function inside, a comprehension in a class body, or a name of the function around"""
    names = rng.sample(POOL, 5)
    args, k = [], 0
    npos, nor, nkw = rng.choice([0, 0, 1]), rng.choice([0, 1, 2]), rng.choice([0, 0, 1])
    args += names[:npos] + (["/"] if npos else []) + names[npos:npos + nor]
    k = npos + nor
    if rng.random() < 0.3:
        args.append("*args")
    elif nkw:
        args.append("*")
    args += names[k:k + nkw]
    if rng.random() < 0.3:
        args.append("**kw")
    inner = rng.sample(names, rng.choice([0, 1, 2]))
    outer = [n for n in names[k + nkw:] if rng.random() < 0.5]
    body = ["x = 1", "def g(): return (%s)" % "".join(n + ", " for n in inner)] if inner else ["x = 2"]
    if outer:
        body.append("(%s)" % "".join(n + ", " for n in outer))
    if rng.random() < 0.3:
        body.append("[y for y in x]")
    if rng.random() < 0.2:
        return "def around():\n    %s = 0\n    class K:\n        z = [(y, %s) for y in %s]\n        [lambda: y for y in z]\n" % (names[0], names[0], names[0]), "K"
    own = names[:k + nkw]
    up = [n for n in inner + outer if n not in own] or ["q"]
    return "def around():\n    %s = 0\n    def f(%s):\n        %s\n" % (" = ".join(up), ", ".join(args), "\n        ".join(body)), "f"


def gen_case(rng):
    r = rng.random()
    if r < 0.1:
        n = rng.choice([0, 1, 2, 3, 6])
        return {"mod": "corelibs", "fn": "cln.counts", "size": n, "kinds": [rng.choice([32, 64, 96, 128, 0, 16, 2, 38, 102, 160, 192, 224, 255, rng.randrange(256)]) for _ in range(n)], "ptrs": [rng.random() < 0.8 for _ in range(3)]}
    if r < 0.15:
        n = rng.choice([1, 2, 4])
        return {"mod": "corelibs", "fn": "cln.set", "offset": rng.randrange(n), "name": rng.choice(POOL), "kind": rng.choice([32, 64, 128, 0, 255]), "names": [rng.choice([None, None, "x"]) for _ in range(n)], "kinds": [rng.randrange(256) for _ in range(n)]}
    c = {"mod": "corelibs", "fn": "cln.run"}
    if r < 0.6:
        c["src"], c["name"] = source(rng)
    else:
        v = rng.sample(POOL, rng.choice([0, 1, 2, 4]))
        c.update(varnames=v, cellvars=rng.sample(POOL, rng.choice([0, 1, 2, 3])), freevars=[rng.choice(POOL) for _ in range(rng.choice([0, 1, 2]))])
    co = make(c)
    names, kinds, c["nlocalsplus"], c["nlocals"], c["ncellvars"], c["nfreevars"] = shim.info(co)
    c["lnames"], c["lkinds"] = list(names), list(kinds)
    num = {"varnames": c["nlocals"], "cellvars": c["ncellvars"], "freevars": c["nfreevars"]}
    c["ops"] = ops = []
    for _ in range(rng.choice([1, 2, 4, 6])):
        k = rng.choice(["get", "get", "get", "get", "get", "init", "names", "oparg"])
        how = rng.choice([0, 0, 0, 0, 1, 2])
        if k == "get":
            g = rng.choice(list(GETTERS))
            ops.append({"op": rng.choice([g, "_" + g, GETTERS[g]]), "how": how, "num": num[g]})
        elif k == "init":
            ops.append({"op": k, "how": how % 2})
        elif k == "names":
            m = rng.choice([32, 32, 64, 64, 128, 2, 4, 14, 16, 96, 255, 0])
            ops.append({"op": k, "kind": m, "num": len([x for x in c["lkinds"] if x & m]) + rng.choice([0, 0, 0, 1, 2])})
        else:
            ops.append({"op": k, "i": rng.choice([0, 0, 1, 1, 2, 3, len(names) - 1, len(names), -1, 2**31 - 1, -2**31])})
    return c


if __name__ == "__main__":
    shim = build("corelibs_cln_shim")
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
