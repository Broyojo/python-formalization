"""Lib/abc.py and Modules/_abc.c on scripted objects: ABCMeta.__new__, register, __instancecheck__, __subclasscheck__,
_dump_registry, and update_abstractmethods.

Every read of an attribute, call, truth test, iteration and `issubclass` on a scripted object writes a line to a log and
takes its outcome from a tape: a value, or an AttributeError, ValueError or TypeError. A step can also do something to the
caches meanwhile: register a class, run another check, empty the caches, drop a registered class, change the type of the
instance, or change the list that `__subclasses__()` returned. The result of a case is the outcome, the log, the two
`_abc_data` objects and the new one, the counter, and the collection flags of the classes, as in
lean/PyLean/CoreLibs/Operator/AbcObjTape.lean, which has the labels.

The generator runs the case once to choose for each step an outcome of the kind it can have."""

import _abc
import abc
import gc
import json
import re
import weakref

import common

DATA = type(abc.ABC._abc_impl)
FLAGS = 32 | 64
EXC = {"!A": lambda: AttributeError("a"), "!V": lambda: ValueError("v"), "!T": lambda: TypeError("t")}
ST = None


class State:
    def __init__(self, tape, pick=None):
        self.tape, self.pick, self.log, self.used = list(tape), pick, [], []
        self.objs, self.names, self.quiet, self.new = {}, {}, True, None

    def put(self, label, o):
        self.objs[label], self.names[id(o)] = o, label

    def step(self, line):
        self.log.append(line)
        if self.tape:
            out, fx = self.tape.pop(0)
        elif self.pick:
            out, fx = self.pick(line)
        else:
            out, fx = "!V", []
        self.used.append([out, fx])
        for f in fx:
            self.effect(f)
        if out in EXC:
            raise EXC[out]()
        return out

    def effect(self, f):
        old, self.quiet = self.quiet, True
        try:
            op, *a = f
            if op == "reg":
                _abc._abc_register(Holder(self.objs[a[0]]), self.objs[a[1]])
            elif op in ("cache", "neg"):
                _abc._abc_subclasscheck(Holder(self.objs[a[0]], op == "cache"), self.objs[a[1]])
            elif op == "clear":
                _abc._reset_caches(Holder(self.objs[a[0]]))
            elif op == "unreg":
                _abc._reset_registry(Holder(self.objs[a[0]]))
            elif op == "type":
                object.__setattr__(self.objs[a[0]], "__class__", self.objs[a[1]])
            elif op == "append":
                self.objs["L0"].append(self.objs[a[0]])
            elif op == "pop":
                if self.objs["L0"]:
                    self.objs["L0"].pop()
            elif op == "kill":
                k = self.objs.pop("K7", None)
                if k is not None:
                    del self.names[id(k)]
                    r = weakref.ref(k)
                    del k
                    gc.collect()
                    assert r() is None
        finally:
            self.quiet = old


class Holder:
    """Another ABC with this `_abc_impl`, for the effects."""

    def __init__(self, impl, answer=False):
        self._abc_impl, self.answer = impl, answer

    def __subclasshook__(self, c):
        return self.answer

    def __subclasscheck__(self, c):
        return False


def scripted_get(o, k):
    return dec(ST.step(f"get {enc(o)} {k}"))


class Meta(type):
    def __getattribute__(c, k):
        return type.__getattribute__(c, k) if ST.quiet else scripted_get(c, k)

    def __setattr__(c, k, v):
        if ST.quiet:
            return type.__setattr__(c, k, v)
        if type(v) is DATA:
            ST.new = v
        ST.step(f"set {enc(c)} {k} {enc(v)}")

    def __subclasscheck__(c, sub):
        return False if ST.quiet else ST.step(f"sub {enc(sub)} {enc(c)}") == "True"

    def __hash__(c):
        n = type.__dict__["__dict__"].__get__(c)["n"]
        if n == 5:
            raise TypeError("hash")
        if n == 6:
            raise ValueError("hash")
        return n


class Ext:
    def __init__(self, n):
        object.__setattr__(self, "n", n)

    def __getattribute__(self, k):
        return scripted_get(self, k)

    def __setattr__(self, k, v):
        if type(v) is DATA:
            ST.new = v
        ST.step(f"set {enc(self)} {k} {enc(v)}")

    def __call__(self, /, *args, **kw):
        return dec(ST.step(f"call {enc(self)}({','.join([enc(a) for a in args] + [f'{k}={enc(v)}' for k, v in kw.items()])})"))

    def __subclasscheck__(self, sub):
        return ST.step(f"sub {enc(sub)} {enc(self)}") == "True"

    def __bool__(self):
        return ST.step(f"bool {enc(self)}") == "True"

    def __iter__(self):
        return dec(ST.step(f"iter {enc(self)}"))

    def __next__(self):
        r = ST.step(f"next {enc(self)}")
        if r == "stop":
            raise StopIteration
        return dec(r)

    def __repr__(self):
        return dec(ST.step(f"repr {enc(self)}"))

    def __format__(self, spec):
        assert spec == ""
        return dec(ST.step(f"format {enc(self)}"))


class NoRef:
    """The namespace of a class and other things: no weak references."""

    __slots__ = ()

    def items(self):
        return [dec(x) for x in ST.step(f"items {enc(self)}")[4:].split("|") if x]


class Mid(type):
    def __new__(mcls, *args, **kw):
        return dec(ST.step("super " + ",".join([enc(mcls)] + [enc(a) for a in args] + [f"{k}={enc(v)}" for k, v in kw.items()])))


class MyMeta(abc.ABCMeta, Mid):
    pass


W = NoRef()
BAD = []
CONST = {"True": True, "False": False, "None": None, "NotImplemented": NotImplemented, "w": W, "bad": BAD, "meta": MyMeta}


def dec(s):
    if s in CONST:
        return CONST[s]
    if s[:2] == "s:":
        return s[2:]
    if s[:2] == "n:":
        return int(s[2:])
    if s[:6] == "tuple:":
        return tuple(dec(x) for x in s[6:].split(",") if x)
    if s[:5] == "pair:":
        l = [dec(x) for x in s[5:].split(",") if x]
        return l if len(s) % 2 else tuple(l)
    if s[:5] == "quad:":
        return tuple(dec(x) for x in s[5:].split(";") if x)
    return ST.objs[s]


def enc(o):
    for k, v in CONST.items():
        if v is o:
            return k
    t = type(o)
    if t is str:
        return "s:" + o
    if t is int:
        return f"n:{o}"
    if t is frozenset:
        return "fs:" + ",".join(sorted(enc(x) for x in o))
    if id(o) in ST.names:
        return ST.names[id(o)]
    if t is DATA:
        return "new"
    return f"?{t.__name__}"


def text(s):
    """The text that `_dump_registry` prints, with a set of weak references as the labels of its classes."""
    s = re.sub(r"<weakref at [^;]*; to '\w+' at 0x[0-9a-f]+ \((\w+)\)>", r"\1", s)
    return re.sub(r"\{(K[^}]*)\}", lambda m: "{" + ", ".join(sorted(m[1].split(", "))) + "}", s)


def run(c, st):
    global ST
    ST = st
    base = abc.get_cache_token()
    for i in range(1, 5):
        st.put(f"o{i}", Ext(i))
    parent = dict(c["parent"])
    get = lambda self, k: scripted_get(self, k) if k == "__class__" else object.__getattribute__(self, k)
    root = Meta("root", (), {"n": 9, "__getattribute__": get})
    for i in range(8):
        k = f"K{i}"
        st.put(k, Meta(k, (st.objs[parent[k]] if k in parent else root,), {"n": i}))
    for k, v in c["flags"]:
        cls = st.objs[k]
        type.__setattr__(cls, "__abc_tpflags__", int(v))
        _abc._abc_init(cls)
    for k, v in c["tp"]:
        type.__setattr__(st.objs[k], "__abc_tpflags__", dec(v))
    for i in range(5):
        st.put(f"x{i}", st.objs[f"K{i}"]())
    st.put("I0", DATA())
    st.put("I1", DATA())
    st.put("L0", [st.objs[x] for x in c["list"]])
    for f in c["init"]:
        st.effect(f)
    args = [dec(a) for a in c["args"]]
    kw = {k: dec(v) for k, v in c["kw"]}
    op, M = c["op"], abc.ABCMeta
    f = {"new": M.__new__, "register": M.register, "isinst": M.__instancecheck__, "issub": M.__subclasscheck__,
         "dump": M._dump_registry, "update": abc.update_abstractmethods}[op]
    abc.print = lambda t, file: dec(st.step(f"call print(s:{text(t)},file={enc(file)})"))
    old = {n: getattr(abc, n) for n in ("_abc_init", "get_cache_token", "_get_dump")}
    if c["fake"]:
        abc._abc_init = lambda cls: dec(st.step(f"init {enc(cls)}"))
        abc.get_cache_token = lambda: dec(st.step("token"))
        abc._get_dump = lambda cls: dec(st.step(f"dump {enc(cls)}"))
    else:
        # the counter and the version count from the start of the case
        abc.get_cache_token = lambda: _abc.get_cache_token() - base
        abc._get_dump = lambda cls: (lambda d: d[:3] + (d[3] - base,))(_abc._get_dump(cls))
    st.quiet = False
    exc = None
    try:
        r = enc(f(*args, **kw))
    except Exception as e:
        exc = [type(e).__name__, str(e)]
    finally:
        st.quiet = True
        del abc.print
        for n, v in old.items():
            setattr(abc, n, v)

    def data(impl):
        if impl is None:
            return [[], [], [], 0]
        *sets, v = _abc._get_dump(Holder(impl))
        return [sorted(st.names[id(x())] for x in s) for s in sets] + [v - base]

    state = [st.log, data(st.objs["I0"]), data(st.objs["I1"]), data(st.new), abc.get_cache_token() - base,
             [type.__dict__["__flags__"].__get__(st.objs[f"K{i}"]) & FLAGS for i in range(7)]]
    if exc:
        return {"exc": json.dumps([exc[0]] + state, separators=(",", ":")), "msg": exc[1]}
    return {"ok": [r] + state}


def run_python(c):
    return run(c, State(c["tape"]))


# --- generation ---

def ext(rng):
    return f"o{rng.randrange(1, 5)}"


def klass(rng, hashable=False):
    return f"K{rng.choice([0, 1, 2, 3, 4] if hashable or rng.random() < .93 else [5, 6])}"


def fx(rng, n=1):
    out = []
    for _ in range(n):
        r = rng.random()
        i = rng.choice(["I0", "I0", "I1"])
        k = klass(rng, True)
        out.append(["reg", i, k] if r < .35 else ["cache", i, k] if r < .5 else ["neg", i, k] if r < .7 else
                   ["clear", i] if r < .76 else ["unreg", i] if r < .82 else ["type", f"x{rng.randrange(5)}", k] if r < .9 else
                   ["append", klass(rng)] if r < .97 else ["pop"])
    return out


def pick_for(rng, c):
    fail = rng.choice([0, 0, .03, .08, .2])
    busy = rng.choice([0, 0, .1, .4])
    yes = rng.choice([.1, .3, .7])

    def value(line):
        op, *a = line.split(" ")
        if op == "get":
            k = a[1]
            if k == "_abc_impl":
                return rng.choice(["I0"] * 25 + ["I1", "o1", "None"])
            if k == "__class__":
                return rng.choice([klass(rng), klass(rng), c["args"][1].replace("x", "K"), "o2", "w", "None", "!A", "!A"])
            if k == "__dict__":
                return "w" if c["op"] == "new" else ext(rng)
            if k == "__bases__" and c["op"] == "new":
                return rng.choice(["tuple:" + ",".join(rng.choice([klass(rng), ext(rng)]) for _ in range(rng.randrange(4)))] * 9 + ["o1"])
            if k == "__abstractmethods__":
                return rng.choice([ext(rng), ext(rng), "!A"])
            if k == "__isabstractmethod__":
                return rng.choice(["True", "True", "False", "!A", ext(rng)])
            if k in ("__module__", "__qualname__"):
                return rng.choice(["s:m", "s:", "s:a.b", ext(rng)])
            if k == "items":
                return rng.choice([ext(rng)] * 9 + ["None"])
            return rng.choice([ext(rng), ext(rng), klass(rng), "None", "!A"] if k[:2] != "__" else [ext(rng)])
        if op in ("sub", "bool"):
            return "True" if rng.random() < yes else "False"
        if op == "call":
            return rng.choice(marks.get("next", [ext(rng)]))
        if op == "iter":
            return ext(rng)
        if op == "next":
            own = "own" in marks
            name = rng.choice(["s:a", "s:b", "s:c", ext(rng)] * 3 + ["bad"])
            if rng.random() < .35:
                return "stop"
            if own:
                return rng.choice([f"pair:{name},{ext(rng)}"] * 12 + [f"pair:{name},None", "pair:s:a", "pair:s:a,o1,o2", "None"])
            return rng.choice([name, name, klass(rng)])
        if op == "items":
            l = [rng.choice([f"pair:{rng.choice(['s:a', 's:b', 's:c', 'o3', 's:a', 's:d', 'bad'])},{rng.choice([ext(rng), ext(rng), 'None'])}"] * 20
                            + ["pair:s:a", "pair:s:a,o1,o2", "None"]) for _ in range(rng.randrange(4))]
            return "seq:" + "|".join(l)
        if op == "super":
            return rng.choice([klass(rng), klass(rng), ext(rng)])
        if op == "init":
            return rng.choice(["None", ext(rng)])
        if op == "token":
            return rng.choice(["n:7", ext(rng)])
        if op == "dump":
            return rng.choice(["quad:" + ";".join(rng.choice([ext(rng), "n:3"]) for _ in range(4))] * 9 + ["quad:o1;o2;o3"])
        if op in ("repr", "format"):
            return rng.choice(["s:", "s:r", "s:x y"])
        return "None"

    marks = {}

    def pick(line):
        out = rng.choice(["!A", "!V", "!T"]) if rng.random() < fail else value(line)
        if line.startswith("get "):
            k = line.split(" ")[2]
            if k == "__subclasshook__":
                marks["next"] = ["True", "False"] + ["NotImplemented"] * 6 + ["None", "o1"]
            elif k == "__subclasses__":
                marks["next"] = ["L0"] * 12 + ["o1", "None"]
            elif k == "__subclasscheck__":
                marks["next"] = ["True", "False", "False", "o1", "o2"]
            elif k == "items":
                marks["next"], marks["own"] = ["o1", "o2", "o3", "o4"], True
        extra = fx(rng, rng.choice([1, 1, 2])) if rng.random() < busy else []
        # _abc_subclasscheck holds K7 itself while it asks about it, so K7 cannot die there
        if c["op"] in ("issub", "register") and rng.random() < .002 and not line.endswith(" K7"):
            extra = [["kill"]]
        return out, extra

    return pick


def gen_case(rng):
    op = rng.choice(["new", "new", "register", "register", "isinst", "isinst", "issub", "issub", "issub", "dump", "update", "update"])
    parent = [[f"K{i}", f"K{rng.randrange(i)}"] for i in range(1, 5) if rng.random() < .6]
    flags = [[k, rng.choice(["32", "64"])] for k in rng.sample(["K0", "K1", "K2", "K3", "K4"], rng.choice([0, 0, 1, 2]))]
    c = {"mod": "corelibs", "fn": "operator.abcobj", "op": op, "tape": [], "parent": parent, "flags": flags, "kw": [],
         "tp": [], "list": [klass(rng) for _ in range(rng.randrange(4))],
         "init": fx(rng, rng.randrange(6)) + [["reg", "I0", "K7"]] * (rng.random() < .02), "fake": rng.random() < .4}
    c["init"] = [f for f in c["init"] if f[0] not in ("append", "pop", "type")]
    selfs = [klass(rng, rng.random() < .9)] * 4 + [ext(rng)]
    if op == "new":
        c["args"] = ["meta", rng.choice(["s:N", "o1"]), "o2", rng.choice(["o3", "w"])]
        c["kw"] = [[k, ext(rng)] for k in rng.sample(["a", "b", "name", "metaclass"], rng.randrange(3))]
        for k in ["K0", "K1", "K2", "K3", "K4"]:
            if rng.random() < .8:
                c["tp"].append([k, rng.choice(["n:32", "n:64", "n:96", "n:0", "n:1", "n:33", "n:-1", "n:-33", "n:-65", "n:-97", "o1", "True",
                                               f"n:{2**63}", f"n:{2**63 - 1}", f"n:{-2**63}", f"n:{-2**63 - 1}", "n:9223372036854775712"])])
    elif op == "register":
        c["args"] = [rng.choice(selfs), klass(rng) if rng.random() < .94 else rng.choice(["o1", "None", "x1", "w"])]
    elif op == "isinst":
        c["args"] = [rng.choice(selfs), f"x{rng.randrange(5)}"]
    elif op == "issub":
        c["args"] = [rng.choice(selfs), klass(rng) if rng.random() < .94 else rng.choice(["o1", "None", "x1", "w"])]
    elif op == "dump":
        c["args"] = [rng.choice(selfs)] + rng.choice([[], ["o1"], ["None"]])
        c["kw"] = [["file", ext(rng)]] if len(c["args"]) == 1 and rng.random() < .5 else []
        if c["kw"]:
            c["args"], c["kw"] = c["args"] + [c["kw"][0][1]], []
    else:
        c["args"] = [rng.choice(selfs)]
    st = State([], pick_for(rng, c))
    run(c, st)
    c["tape"] = st.used
    return c


if __name__ == "__main__":
    gc.collect()
    gc.freeze()
    common.main(gen_case, run_python)
