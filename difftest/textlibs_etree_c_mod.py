"""Differential test of lean/PyLean/TextLibs/EtC/Module.lean and of the memory that feed() reads (`etcm.*`) vs. `_elementtree` of the running CPython.

- etcm.big: XMLParser.feed() of bytes, str, bytearray, memoryview and of an object with `__buffer__` and `__release_buffer__`, of a few bytes or of more than 2**20, whose handlers write over the bytes while feed() runs, or raise
- etcm.exec: new modules made from the shared library, while `copy`, `xml.etree.ElementPath` and `pyexpat` are missing, have no such attribute, raise, or give another capsule
- etcm.state: up to three modules with their own factories, and classes on their types
- etcm.end: which finalizers and callbacks of weak references run at the end of a tree, in order
"""

import ctypes
import importlib.util
import sys
import types
import weakref

import copy
import pyexpat
import xml.etree.ElementPath
import xml.etree.ElementTree as ET
from common import main

M = 2 ** 20
SPEC = importlib.util.find_spec("_elementtree")
assert SPEC.origin and ET.Element is sys.modules["_elementtree"].Element


class Boom(Exception):
    pass


# --- feed
def big_case(rng):
    big = rng.random() < 0.02
    doc, size = [], 0

    def add(x):
        nonlocal size
        doc.append(x)
        size += len(x) if isinstance(x, str) else x
    names = []
    if rng.random() < 0.4:
        add(rng.randrange(5))
    add("<r>")
    calls = 1
    for border in range(1, (rng.choice([1, 1, 2]) if big else 0) + 1):
        for _ in range(rng.randrange(3)):
            names.append(size + 1)
            add("<%s/>" % rng.choice("abc"))
            calls += 2
        # a token over the border, at it, or behind it
        add(border * M - size - rng.randrange(7))
        names.append(size + 1)
        add("<%s/>" % rng.choice("abc"))
        calls += 2
    for _ in range(rng.randrange(4)):
        names.append(size + 1)
        add("<%s/>" % rng.choice("abc"))
        calls += 2
        if rng.random() < 0.5:
            add(rng.randrange(1, 9))
    add("</r>")
    if big and rng.random() < 0.2:
        add(-size % M)      # no rest, or a last piece that is full
        if size % M == 0 and rng.random() < 0.5:
            add(1)
    else:
        add(64)
    writes = []
    for _ in range(rng.randrange(4)):
        p = rng.choice(names) if names else 0
        if p:
            writes.append([rng.randrange(calls), p, rng.choice("xyz")])
    return {"doc": doc, "kind": rng.choice(["bytes", "str", "bytearray", "bytearray", "memoryview", "own"]), "writes": writes,
            "raises": rng.randrange(calls) if rng.random() < 0.3 else None}


def run_big(c):
    data = b"".join(x.encode() if isinstance(x, str) else b" " * x for x in c["doc"])
    log, ba = [], bytearray(data)
    mutable = c["kind"] not in ("bytes", "str")

    class Own:
        def __buffer__(self, flags):
            return memoryview(ba)

        def __release_buffer__(self, view):
            log.append("release")

    class Target:
        def note(self, t):
            n = len(log)
            log.append(t)
            if mutable:
                for k, at, b in c["writes"]:
                    if k == n:
                        ba[at:at + 1] = b.encode()
            if c["raises"] == n:
                raise Boom(n)

        def start(self, tag, attrs):
            self.note(tag)

        def end(self, tag):
            self.note("/" + tag)

    x = {"bytes": data, "str": data.decode(), "bytearray": ba, "memoryview": memoryview(ba), "own": Own()}[c["kind"]]
    p = ET.XMLParser(target=Target())
    try:
        r = p.feed(x)
        assert r is None
        return ["ok", log]
    except Boom as e:
        return [e.args[0], log]


# --- module_exec
class Capi(ctypes.Structure):
    _fields_ = [("magic", ctypes.c_char_p), ("size", ctypes.c_int), ("major", ctypes.c_int), ("minor", ctypes.c_int), ("micro", ctypes.c_int)]


new_capsule = ctypes.pythonapi.PyCapsule_New
new_capsule.restype, new_capsule.argtypes = ctypes.py_object, [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
get_pointer = ctypes.pythonapi.PyCapsule_GetPointer
get_pointer.restype, get_pointer.argtypes = ctypes.c_void_p, [ctypes.py_object, ctypes.c_char_p]
NAME = b"pyexpat.expat_CAPI"
SIZE = Capi.from_address(get_pointer(pyexpat.expat_CAPI, NAME)).size
KEEP = []


def exec_case(rng):
    def kind(*more):
        return rng.choice(["ok"] * 6 + ["none", "raise", *more])
    magic = rng.choice(["pyexpat.expat_CAPI 1.1"] * 8 + ["pyexpat.expat_CAPI 1.0", "pyexpat.expat_CAPI 1.10", "pyexpat.expat_CAPI 1.1\0x", "", "pyexpat.expat_CAPI 1"])
    version = [2, 9, 0]
    if rng.random() < 0.3:
        version[rng.randrange(3)] += rng.choice([-1, 1]) if version[2] else 1
    return {"copy": kind("noattr"), "path": rng.choice(["ok"] * 8 + ["none"]), "pyexpat": kind("noattr", "int", "name"), "sizeof": SIZE,
            "capi": {"magic": magic, "size": rng.choice([SIZE] * 6 + [SIZE - 1, SIZE + 8, 0]), "version": version}}


def fake(name, kind, attr, value):
    if kind == "none":
        return None

    class Mod(types.ModuleType):
        def __getattr__(self, n):
            if kind == "raise" and n == attr:
                raise Boom(7)
            raise AttributeError("module '%s' has no attribute '%s'" % (name, n))
    m = Mod(name)
    if kind not in ("noattr", "raise"):
        setattr(m, attr, value)
    return m


get_state = ctypes.pythonapi.PyModule_GetState
get_state.restype, get_state.argtypes = ctypes.c_void_p, [ctypes.py_object]


def fields(m):
    """Which of the 19 pointers of the state are set, in the order of the struct (Modules/_elementtree.c:82-107)"""
    return [bool(p) for p in (ctypes.c_void_p * 19).from_address(get_state(m))]


def run_exec(c):
    api = Capi.from_buffer_copy(ctypes.string_at(get_pointer(pyexpat.expat_CAPI, NAME), ctypes.sizeof(Capi)))
    whole = ctypes.create_string_buffer(ctypes.string_at(get_pointer(pyexpat.expat_CAPI, NAME), SIZE), SIZE)
    text = ctypes.create_string_buffer(c["capi"]["magic"].encode())
    api.magic = ctypes.cast(text, ctypes.c_char_p)
    api.size = c["capi"]["size"]
    api.major, api.minor, api.micro = c["capi"]["version"]
    ctypes.memmove(whole, ctypes.addressof(api), ctypes.sizeof(api))
    KEEP.append((whole, text, api))
    kind = c["pyexpat"]
    name = ctypes.create_string_buffer(b"pyexpat.CAPI" if kind == "name" else NAME)
    KEEP.append(name)
    capsule = 5 if kind == "int" else new_capsule(ctypes.addressof(whole), ctypes.addressof(name), None)

    def deepcopy(x, memo):
        return "copied"

    def iterfind(*a):
        return "found"
    fakes = {"copy": fake("copy", c["copy"], "deepcopy", deepcopy), "xml.etree.ElementPath": fake("xml.etree.ElementPath", c["path"], "iterfind", iterfind),
             "pyexpat": fake("pyexpat", kind, "expat_CAPI", capsule)}
    m = importlib.util.module_from_spec(SPEC)
    old = {k: sys.modules[k] for k in fakes}
    error = None
    try:
        sys.modules.update(fakes)
        SPEC.loader.exec_module(m)
    except Exception as e:
        error = [type(e).__name__, str(e)]
    finally:
        sys.modules.update(old)
    names = [n for n in vars(m) if not n.startswith("__")]
    state = None
    if error is None:
        e = m.Element((1,))
        P = m.ParseError
        named = [t.__module__ + "." + t.__name__ for t in (m.Element, m.TreeBuilder, m.XMLParser)] == ["xml.etree.ElementTree." + n for n in ("Element", "TreeBuilder", "XMLParser")]
        state = [e.__deepcopy__({}).tag == "copied", e.iterfind("a") == "found", False, P.__bases__ == (SyntaxError,) and set(vars(P)) <= {"__module__", "__doc__", "__weakref__"}, named]
        try:
            m.TreeBuilder().end("a")
        except IndexError:
            pass
        b = m.TreeBuilder()
        b.start("a", {})
        b.end("a")
        try:
            b.start("b", {})
        except SyntaxError as x:
            state[2] = type(x) is m.ParseError and m.ParseError.__module__ == "xml.etree.ElementTree"
    return [m.__name__, error, names, state, fields(m)]


# --- the state
def new_module():
    m = importlib.util.module_from_spec(SPEC)
    SPEC.loader.exec_module(m)
    return m


MODULES = [new_module() for _ in range(3)]


def make_classes(shapes):
    """A class is (type, module, mixins, depth)."""
    out = []
    for type_, i, mixin, depth in shapes:
        c = getattr(MODULES[i], type_)
        for k in range(depth):
            class P:
                pass
            c = type("C", (P, c) if mixin == 1 else (c, P) if mixin == 2 else (c,), {})
        out.append(c)
    return out


def number(c):
    for i, m in enumerate(MODULES):
        if c is m.Element:
            return 200 + i
        if c is m.TreeBuilder:
            return 300 + i
    return 1 if c is object else 99


def state_case(rng):
    shapes = [[rng.choice(["Element", "TreeBuilder"]), rng.randrange(3), rng.randrange(3), rng.randrange(4)] for _ in range(rng.randint(1, 4))]
    classes = make_classes(shapes)
    ops = [["set", i, rng.randrange(5)] for i in range(3)]
    for _ in range(rng.randint(1, 8)):
        k = rng.randrange(len(shapes))
        type_, i, _, depth = shapes[k]
        if rng.random() < 0.3:
            ops.append(["set", rng.randrange(3), rng.randrange(5)])
        elif type_ == "Element":
            ops.append(["make", 200 + i, k])
        else:
            ops.append(["build", 400 + k if depth else 300 + i, k])
    return {"shapes": shapes, "classes": [[400 + k if b is c and shapes[k][3] else number(b) for b in c.__mro__] for k, c in enumerate(classes)], "ops": ops}


def run_state(c):
    classes, out = make_classes(c["shapes"]), []
    for m in MODULES:
        m._set_factories(None, None)
    for op, a, *more in c["ops"]:
        if op == "set":
            old = MODULES[a]._set_factories(lambda text, v=more[0]: v, None)
            assert old[1] is None
            out.append(old[0] and old[0]("x"))
        elif op == "build":
            out.append(classes[more[0]]().comment("x"))
        else:
            t = type(classes[more[0]]("a").makeelement("b", {}))
            out.append(100 + [m.Element for m in MODULES].index(t))
    return out


# --- the end
def end_case(rng):
    n = rng.randint(1, 5)
    pool = list(range(1, rng.choice([3, 8, 30])))
    els = []
    for i in range(n):
        def obj():
            return rng.choice(pool)
        els.append({"id": 1000 + i, "sub": rng.random() < 0.3, "tag": obj(), "text": obj(), "tail": obj(),
                    "attrib": [obj() for _ in range(rng.randint(1, 3))] if rng.random() < 0.5 else None, "kids": [], "weak": []})
    for i in range(1, n):
        for _ in range(rng.choice([1, 1, 1, 2])):
            els[rng.randrange(i)]["kids"].append(1000 + i)
    k = 0
    for e in els:
        for _ in range(rng.choice([0, 0, 1, 2, 3])):
            e["weak"].append(k)
            k += 1
    return {"els": els, "held": [x for x in pool if rng.random() < 0.15] + [1000 + i for i in range(1, n) if rng.random() < 0.1]}


class Sub(ET.Element):
    pass


LOG = []


class D:
    def __init__(self, i):
        self.i = i

    def __del__(self):
        LOG.append(self.i)


def build(c, refs):
    objs, els = {}, {}

    def obj(i):
        if i not in objs:
            objs[i] = D(i)
        return objs[i]
    for e in c["els"]:
        x = els[e["id"]] = (Sub if e["sub"] else ET.Element)(obj(e["tag"]))
        x.text, x.tail = obj(e["text"]), obj(e["tail"])
        if e["attrib"] is not None:
            x.attrib = {"k%d" % i: obj(y) for i, y in enumerate(e["attrib"])}
    for e in c["els"]:
        for y in e["kids"]:
            els[e["id"]].append(els[y])
        for k in e["weak"]:
            def cb(r, k=k):
                LOG.append(["cb", k, r() is None])
            refs.append(weakref.ref(els[e["id"]], cb))
    for i in c["held"]:
        obj(i) if i < 1000 else els[i]
    held = [objs[i] if i < 1000 else els[i] for i in c["held"]]
    return els[1000], held


def run_end(c):
    refs = []
    root, held = build(c, refs)
    LOG.clear()
    del root
    out = list(LOG)
    del held
    LOG.clear()
    return out


FNS = {"etcm.big": (big_case, run_big), "etcm.exec": (exec_case, run_exec), "etcm.state": (state_case, run_state), "etcm.end": (end_case, run_end)}


def gen_case(rng):
    fn = rng.choice(list(FNS))
    return {"mod": "textlibs", "fn": fn, **FNS[fn][0](rng)}


def run_python(c):
    return {"ok": FNS[c["fn"]][1](c)}


if __name__ == "__main__":
    main(gen_case, run_python)
