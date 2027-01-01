"""A code object is made, Objects/codeobject.c: lean/PyLean/CoreLibs/Cmk and Cnw against the C functions.

A case is a tuple of constants for intern_constants(), the parts of a struct _PyCodeConstructor for _PyCode_New(), or a call of PyCode_NewEmpty(), PyUnstable_Code_NewWithPosOnlyArgs(), PyUnstable_Code_New(), code() or code.replace(). Each object
that goes in has a label and is told to the model with its sort and contents; in the answer an object with a label is that object, and a new one is shown by its contents. An audit hook and a watcher note how they are called. All fields of the new
code object are compared, and what is in the tuples that went in."""

import sys
import types
import weakref

import common
from corelibs_cln import build

shim = build("corelibs_cmk_shim")
NULL = shim.NULL
CACHES = list(shim.caches())
COUNT = {}
RESULT = {}
LOG = shim.log
serial = [0]
SEEN = set()    # words of earlier cases: another object can stand for them


class Sub(str):
    pass


class TSub(tuple):
    pass


class FSub(frozenset):
    pass


class BSub(bytes):
    pass


Long = type("N" * 600, (), {})
POOL = [sys.intern(t) for t in ["a", "b", "c", "x1", "_", "", "a b", "é", "name", "f.py", "long_name_9", "a.b", "日本", "<module>"]]
KEEP = list(map(sys.intern, map(chr, range(128))))


class Reg:
    def __init__(self):
        self.ids, self.keep, self.objs, self.canon, self.tuples = {}, [], [], [], []

    def add(self, o):
        if o is NULL:
            return None
        if id(o) in self.ids:
            return self.ids[id(o)]
        t = type(o)
        label = "()" if t is tuple and not o else "b:" if t is bytes and o == b"" else "o%d" % len(self.keep)
        self.ids[id(o)] = label
        self.keep.append(o)
        if isinstance(o, str):
            self.objs.append([label, "str" if t is str else "sub", o])
            c = None
            if t is not str and (o in POOL or len(o) < 2 or o in SEEN):
                self.add(sys.intern(str(o)))
            if t is str and (o in POOL or len(o) < 2 or o in SEEN):
                c = sys.intern(o)
                if c is o:
                    self.canon.append([str(o), label])
                else:
                    self.add(c)
        elif isinstance(o, tuple):
            e = [label, "tuple" if t is tuple else "tsub", None]
            self.objs.append(e)
            self.tuples.append((label, o))
            e[2] = [self.add(x) for x in o]
        elif t is frozenset:
            e = [label, "frozen", None]
            self.objs.append(e)
            e[2] = [self.add(x) for x in o]
        elif isinstance(o, bytes):
            self.objs.append([label, "bytes", o.hex()])
        else:
            self.objs.append([label, "other", t.__name__])
        return label

    def show(self, o):
        l = self.ids.get(id(o))
        if l is not None:
            return l
        if type(o) is str:
            return "s:" + o
        if type(o) is tuple:
            return "(" + ",".join(map(self.show, o)) + ")"
        if type(o) is frozenset:
            return "{" + ",".join(sorted(map(self.show, o))) + "}"
        if type(o) is bytes:
            return "b:" + o.hex()
        return repr(o)

    def done(self):
        SEEN.update(str(x[2]) for x in self.objs if x[1] in ("str", "sub"))

    def after(self):
        return " ".join("%s=(%s)" % (l, ",".join(map(self.show, t))) for l, t in self.tuples)


def text(rng, word=None):
    if rng.random() < 0.5:
        return rng.choice(POOL)
    if serial[0] and rng.random() < 0.3:
        t = "uq%d" % rng.randrange(max(0, serial[0] - 3), serial[0] + 1)
    else:
        serial[0] += 1
        t = "uq%d" % serial[0]
    return "".join([t, "" if rng.random() < 0.75 else rng.choice([" x", ".", "é", "-"])])


def constant(rng, depth, old):
    r = rng.random()
    if old and r < 0.12:
        return rng.choice(old)
    if depth and r < 0.5:
        l = [constant(rng, depth - 1, old) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
        o = rng.choice([tuple, tuple, frozenset, frozenset, TSub, FSub])(l)
    elif r < 0.85:
        o = text(rng)
        if rng.random() < 0.1:
            o = Sub(o)
    else:
        o = rng.choice([None, 1, 2.5, 10 ** 30, b"xy", ..., True, int, -0.0])
    old.append(o)
    return o


def units(rng, hot=False):
    """Instructions, each with zeros in its cache entries"""
    out = []
    for _ in range(rng.choice([0, 1, 2, 3, 5, 9])):
        r = rng.random()
        if r < 0.3:
            for _ in range(rng.choice([0, 0, 0, 1, 1, 2, 3])):
                out.append((67, rng.choice([0, 0, 0, 0, 1, 127])))
            out.append((84, rng.choice([0, 0, 1, 1, 2, 3, 4, 6, 255])))
        elif r < 0.6:
            out.append((128, rng.choice([0, 0, 1, 2, 3, 4, 4, 5, 12, 8, 20, 255])))
        elif r < 0.7 and hot:
            # Any bytes: the start of an instruction is not looked for
            out.append((rng.randrange(256), rng.randrange(256)))
        else:
            out.append((rng.choice([33, 80, 81, 27, 82, 55, 103]), rng.randrange(256)))
        out += [(0, 0)] * CACHES[out[-1][0]]
    b = bytes(x for u in out for x in u)
    if rng.random() < 0.03:
        b += b"\x01"
    return b


FUNCS = []
for src in ["def f(): pass", "def f(a, b, /, c, *, d, **k):\n x = a\n return lambda: (a, x)", "def f(*a):\n return [g for g in a]", "class C:\n y = 1\n z = [y for y in (1, 2)]\n", "def f(a):\n def g():\n  return a\n return g", "x = [i for i in (1,)]"]:
    c = compile(src, "f.py", "exec")
    FUNCS.append(c)
    FUNCS += [x for x in c.co_consts if isinstance(x, types.CodeType)]
    FUNCS += [x for y in c.co_consts if isinstance(y, types.CodeType) for x in y.co_consts if isinstance(x, types.CodeType)]
TABLES = [c.co_linetable for c in FUNCS] + [b""]
NAMES = ["a", "b", "c", "x1", "long_name_9"]


def name(rng):
    r = rng.random()
    if r < 0.55:
        return rng.choice(NAMES)
    if r < 0.9:
        return text(rng)
    if r < 0.96:
        return Sub(text(rng))
    return rng.choice([1, None, b"a", Long(), ("a",)])


def good_name(rng):
    return rng.choice(NAMES) if rng.random() < 0.6 else text(rng)


def names(rng, n, good):
    t = tuple(good_name(rng) if good else name(rng) for _ in range(n))
    return TSub(t) if rng.random() < 0.05 else t


AUDIT = [None, False]


class Refused(Exception):
    pass


def audit(event, args):
    if AUDIT[0] is not None and event == "code.__new__":
        reg = AUDIT[0]
        LOG.append("audit " + " ".join(str(a) if type(a) is int else reg.show(a) for a in args))
        if AUDIT[1]:
            raise Refused("audit")


sys.addaudithook(audit)


def shown(reg, co, made):
    o, n, u = shim.fields(co)
    return " ".join(map(reg.show, o)) + " | " + " ".join(map(str, n)) + ((" | " + u.hex() + " " + made) if made is not None else "")


def call(c, reg, f, made, extra=None):
    """f() with the hooks; what is said and made"""
    LOG.clear()
    c["version"] = shim.version()

    def watch(event, co):
        q = LOG.pop() if made else None
        LOG.append("watch %d " % event + shown(reg, co, q))

    AUDIT[:] = [reg, c["auditfail"]]
    shim.hook(watch)
    try:
        co = f()
        r = "ok"
    except Exception as e:
        r = "%s: %s" % (type(e).__name__, e)
    finally:
        shim.hook(None)
        AUDIT[0] = None
    c["objs"], c["canon"] = reg.objs, reg.canon
    reg.done()
    return {"ok": [r] + list(LOG) + ["next %d" % shim.version(), reg.after()]}


def dying(kind, name):
    """A value of a subclass of kind that says its name when it goes away"""
    def gone(self):
        LOG.append(name)
    return type(name, (kind,), {"__del__": gone})


def dealloc(rng):
    """A code object that only the test has goes away: watchers, free functions, finalizers of the fields and callbacks of weak references say when they are called."""
    c = {"mod": "corelibs", "fn": "cdl.dealloc", "funcs": [True, False, True, True], "extra": None, "weak": [], "cached": rng.random() < 0.5, "keep": rng.random() < 0.25, "late": rng.random() < 0.2}
    kinds = [("consts", tuple, ()), ("names", tuple, ()), ("lnames", tuple, ("a", "b")), ("lkinds", bytes, b"\x20\x40"), ("filename", str, "f.py"), ("name", str, "f"), ("qualname", str, "g"), ("linetable", bytes, b""), ("exctable", bytes, b"zz")]
    seen = [k for k in kinds if rng.random() < 0.8]
    c["seen"] = [k[0] for k in seen]
    f = {n: dying(t, n)(v) if (n, t, v) in seen else v for n, t, v in kinds}
    LOG.clear()
    co = shim.make((3, 1, 0, 0, 0, 1), (f["filename"], f["name"], f["qualname"], bytes([128, 0, 0, 0]), f["linetable"], f["consts"], f["names"], f["lnames"], f["lkinds"], f["exctable"]), 0)
    f.clear()
    if c["cached"]:
        co.co_code, co.co_varnames, co.co_cellvars
    if rng.random() < 0.6:
        c["extra"] = []
        for i in rng.sample(range(4), rng.randrange(1, 5)):
            n = rng.choice([0, 1, 7, 12345])
            size = shim.extra(co, i, n)
            c["extra"] += [0] * (size - len(c["extra"]))
            c["extra"][i] = n
    refs = []
    for i in range(rng.choice([0, 0, 1, 2])):
        refs.append(weakref.ref(co, lambda r, i=i: LOG.append("weak %d" % i)))
        c["weak"].insert(0, "weak %d" % i)
    LOG.clear()
    saved = []
    start = shim.generation()

    def watch(event, co):
        LOG.append("destroy %d" % (shim.generation() - start))
        if c["keep"]:
            saved.append(co)
        if c["late"]:
            refs.append(weakref.ref(co, lambda r: LOG.append("late")))

    shim.hook(watch)
    del co
    shim.hook(None)
    told = list(LOG) + [str(shim.generation() - start)]
    return c, {"ok": ["kept" if saved else "gone"] + told}


def gen_case(rng):
    if rng.random() < 0.1:
        c, res = dealloc(rng)
        n = COUNT.setdefault("dealloc", [0, 0])
        n[0] += 1
        n[1] += res["ok"][0] == "gone"
        RESULT[id(c)] = res
        return c
    fn = rng.choice(["consts", "make", "empty", "pos", "plain", "code", "code", "replace", "replace"])
    c = {"mod": "corelibs", "fn": "cmk." + fn, "ranges": True, "special": True, "refuse": False, "auditfail": False, "caches": CACHES}
    reg = Reg()
    n = COUNT.setdefault(fn, [0, 0])
    if fn == "consts":
        old = []
        t = tuple(constant(rng, 3, old) for _ in range(rng.choice([0, 1, 2, 3, 5])))
        c["t"] = reg.add(t)
        c["m"] = m = rng.choice([-1, 0, 0, 1])
        r = shim.consts(t, m)
        c["objs"], c["canon"] = reg.objs, reg.canon
        reg.done()
        res = {"ok": [str(r), reg.after()]}
        good = True
    elif fn == "make":
        nv = rng.choice([0, 1, 2, 4])
        kinds = bytes(rng.choice([32, 38, 96, 64, 128, 48, 42, 102]) for _ in range(nv))
        ints = [rng.choice([0, 3, 4, 0x23, 1 << 30]), rng.choice([1, 0, 77, -3]), rng.randrange(3), rng.randrange(2), rng.randrange(2), rng.choice([0, 0, 1, 5, 2 ** 31 - 1, 2 ** 31 - 12])]
        old = []
        objs = [rng.choice([text, lambda r: Sub(text(r))])(rng), text(rng), text(rng), units(rng, True)[:None], rng.choice(TABLES), tuple(constant(rng, 2, old) for _ in range(rng.choice([0, 1, 3]))), names(rng, rng.randrange(4), rng.random() < 0.9), names(rng, nv, rng.random() < 0.9), kinds, rng.choice([b"", b"zz"])]
        objs[3] = objs[3][:len(objs[3]) // 2 * 2]
        c["ints"], c["args"] = ints, [reg.add(o) for o in objs]
        c["ranges"], c["special"], c["refuse"] = rng.random() < 0.6, rng.random() < 0.6, rng.random() < 0.05
        old = shim.setup(c["ranges"], c["special"])
        v = shim.version()
        if rng.random() < 0.1:
            shim.version(rng.choice([0, 2 ** 32 - 1, 1]))
        try:
            res = call(c, reg, lambda: shim.make(tuple(ints), tuple(objs), c["refuse"]), True)
        finally:
            shim.setup(*old)
            shim.version(v + 1)
        good = res["ok"][0] == "ok"
    elif fn == "empty":
        t = rng.choice(["f", "name", "é", "", "a b"]).encode()
        if rng.random() < 0.1:
            t += rng.choice([b"\xff", b"\xc3", b"\xed\xa0\x80"])
        try:
            c["name"] = ["ok", t.decode()]
        except UnicodeDecodeError as e:
            c["name"] = ["UnicodeDecodeError", str(e)]
        f = rng.choice(["f.py", "", "x/é.c", "name"])
        for s in (f, t.decode("utf-8", "replace")):
            SEEN.add(s)
            reg.add(sys.intern(s))
        c["file"], c["line"] = f, rng.choice([1, 0, 5, -1, 2 ** 31 - 1])
        c["nobytes"] = reg.add(b"")
        reg.add(())
        res = call(c, reg, lambda: shim.empty(f.encode(), t, c["line"]), False)
        good = res["ok"][0] == "ok"
    else:
        ok = rng.random() < 0.7
        nv = rng.choice([0, 1, 2, 3, 5])
        v = names(rng, nv, ok)
        fl = rng.choice([3, 3, 0, 2, 64, 1, 7, 15, 0x23])
        room = max(0, nv - (fl >> 2 & 1) - (fl >> 3 & 1))
        a = rng.randrange(room + 1)
        ints = [a, rng.randrange(a + 1), rng.randrange(room - a + 1), nv, rng.choice([0, 1, 9]), fl, rng.choice([1, 0, 40])]
        if not ok:
            for i in range(7):
                if rng.random() < 0.08:
                    ints[i] = rng.choice([-1, -1, -2 ** 31, 5, 1])
        cells = names(rng, rng.choice([0, 0, 1, 2, 3]), ok)
        free = names(rng, rng.choice([0, 0, 1, 2]), ok)
        objs = [units(rng), (None, text(rng), (text(rng),)), names(rng, rng.randrange(3), ok), v, free, cells, text(rng), text(rng), text(rng), rng.choice(TABLES), rng.choice([b"", b"zz", BSub(b"q")])]
        if rng.random() < 0.3:
            objs[1] = tuple(constant(rng, 2, []) for _ in range(rng.choice([1, 2, 3])))
        if fn != "code" and rng.random() < 0.12:
            # A name that is no str stands among names that it is compared with, and a frozenset can be among the constants.
            v = list(objs[3]) or ["a"]
            cells = list(objs[5]) or ["b"]
            for l in rng.choice([[v], [cells], [v, cells]]):
                l[rng.randrange(len(l))] = rng.choice([1, None, b"a", Long(), ("a",), 2.5])
            objs[3], objs[5] = tuple(v), tuple(cells)
            ints[3] = len(v)
            if rng.random() < 0.5:
                objs[1] += (frozenset([1, "a"][:rng.randrange(3)]),)
        if rng.random() < 0.04:
            objs[6 + rng.randrange(3)] = Sub(text(rng))
        c["auditfail"] = rng.random() < 0.04
        if fn in ("pos", "plain"):
            if not ok and rng.random() < 0.3:
                i = rng.randrange(11)
                # Without CO_OPTIMIZED the code is read before it is checked.
                if i or ints[5] & 1:
                    objs[i] = rng.choice([NULL, None, [], 5])
            c["ints"], c["args"] = ints, [reg.add(o) for o in objs]
            res = call(c, reg, lambda: shim.pos(tuple(ints), tuple(objs), fn == "plain"), False)
        elif fn == "code":
            k = rng.choice([0, 1, 2, 2, 2])
            if k < 2:
                objs[5] = NULL
            if k < 1:
                objs[4] = NULL
            c["ints"], c["args"] = ints, [reg.add(o) for o in objs]
            reg.add(())
            i, o = ints, objs
            res = call(c, reg, lambda: types.CodeType(i[0], i[1], i[2], i[3], i[4], i[5], o[0], o[1], o[2], o[3], o[6], o[7], o[8], i[6], o[9], o[10], *o[4:4 + k]), False)
        else:
            co = rng.choice(FUNCS)
            keys = ["argcount", "posonlyargcount", "kwonlyargcount", "nlocals", "stacksize", "flags", "firstlineno", "code", "consts", "names", "varnames", "freevars", "cellvars", "filename", "name", "qualname", "linetable", "exceptiontable"]
            vals = ints + objs
            some = rng.choice([0, 0.1, 0.3, 1]) if ok else rng.choice([0.1, 0.3, 1])
            pick = [rng.random() < some for _ in keys]
            if (pick[10] or any(not isinstance(x, str) for x in objs[3] + objs[5])) and rng.random() < 0.8:
                pick[10] = True
                if any(not isinstance(x, str) for x in objs[3] + objs[5]):
                    pick[8] = pick[12] = True
                pick[:4] = [True] * 4
                pick[5] = True
            args = {"co_" + k: v for k, v, p in zip(keys, vals, pick) if p}
            code = co.co_code
            f = shim.fields(co)
            c["self"] = {"objs": [reg.add(o) for o in f[0]], "ints": list(f[1]), "code": reg.add(code)}
            c["ints"] = [v if p else None for v, p in zip(ints, pick)]
            c["args"] = [reg.add(o) if p else None for o, p in zip(objs, pick[7:])]
            reg.add(())
            res = call(c, reg, lambda: co.replace(**args), False)
        good = res["ok"][0] == "ok"
    n[0] += 1
    n[1] += good
    RESULT[id(c)] = res
    return c


def run_python(c):
    return RESULT.pop(id(c))


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        print({k: "%d/%d" % (b, a) for k, (a, b) in sorted(COUNT.items())})
