"""The hash table of C, Python/hashtable.c: lean/PyLean/CoreLibs/Cht against the C functions.

A case is one table and the calls on it in a row. The functions with a name that begins with _Py_hashtable_ are those of python3 itself, called with ctypes; the hash, the comparison, the destroy functions, the one for foreach() and the allocator are functions of the test, which note their arguments, and a malloc() gives NULL where the case says so. The static functions come from corelibs_cht_shim.c, which includes the file as it is, and work on the same tables. After each call the whole table is read from memory: the numbers, and the entries of each bucket in their order."""

import ctypes
from ctypes import CFUNCTYPE, POINTER, Structure, byref, c_int, c_size_t, c_uint64, c_void_p

import common
from corelibs_cln import build

so = ctypes.PyDLL(build("corelibs_cht_shim").__file__)
api, libc = ctypes.pythonapi, ctypes.CDLL(None)
HASH, CMP, DROP, EACH = CFUNCTYPE(c_uint64, c_void_p), CFUNCTYPE(c_int, c_void_p, c_void_p), CFUNCTYPE(None, c_void_p), CFUNCTYPE(c_int, c_void_p, c_void_p, c_void_p, c_void_p)
MALLOC, FREE = CFUNCTYPE(c_void_p, c_size_t), CFUNCTYPE(None, c_void_p)


class Alloc(Structure):
    _fields_ = [("malloc", MALLOC), ("free", FREE)]


class Entry(Structure):
    _fields_ = [("next", c_void_p), ("hash", c_uint64), ("key", c_void_p), ("value", c_void_p)]


class Table(Structure):
    _fields_ = [("nentries", c_size_t), ("nbuckets", c_size_t), ("buckets", POINTER(c_void_p)), ("entry", c_void_p), ("hash", c_void_p), ("cmp", c_void_p), ("dropkey", c_void_p), ("dropval", c_void_p), ("malloc", c_void_p), ("free", c_void_p)]


def sig(f, res, *args):
    f.restype, f.argtypes = res, args
    return f


P = c_void_p
NEW, NEWFULL = sig(api._Py_hashtable_new, P, P, P), sig(api._Py_hashtable_new_full, P, P, P, P, P, P)
SET, GET, STEAL, FOREACH = sig(api._Py_hashtable_set, c_int, P, P, P), sig(api._Py_hashtable_get, P, P, P), sig(api._Py_hashtable_steal, P, P, P), sig(api._Py_hashtable_foreach, c_int, P, EACH, P)
SIZE, LEN, CLEAR, DESTROY = sig(api._Py_hashtable_size, c_size_t, P), sig(api._Py_hashtable_len, c_size_t, P), sig(api._Py_hashtable_clear, None, P), sig(api._Py_hashtable_destroy, None, P)
HASHPTR, DIRECT = sig(api._Py_hashtable_hash_ptr, c_uint64, P), sig(api._Py_hashtable_compare_direct, c_int, P, P)
ROUND, REHASH, PTR, GENERIC = sig(so.t_round, c_size_t, c_size_t), sig(so.t_rehash, c_int, P), sig(so.t_ptr, P, P, P), sig(so.t_generic, P, P, P)
INIT, PREPEND, REMOVE, DESTROYENTRY = sig(so.t_init, None, P), sig(so.t_prepend, None, P, P), sig(so.t_remove, None, P, P, P), sig(so.t_destroy_entry, None, P, P)
cmalloc, cfree = sig(libc.malloc, P, c_size_t), sig(libc.free, None, P)

log, sizes, now = [], {}, {}
COUNT = {}


def entry(p):
    e = Entry.from_address(p)
    return "%d/%d/%d" % (e.hash, e.key or 0, e.value or 0)


@MALLOC
def malloc(n):
    log.append("malloc %d" % n)
    now["nth"] += 1
    if now["nth"] - 1 in now["fails"] or now["nth"] > 2 and n in now["refuse"]:
        return None
    p = cmalloc(n)
    sizes[p] = n
    return p


@FREE
def free(p):
    n = sizes.pop(p)
    log.append("free " + ("table" if n == 80 else "entry " + entry(p) if n == 32 else "buckets %d" % (n // 8)))
    cfree(p)


@HASH
def hash_(k):
    k = k or 0
    log.append("hash %d" % k)
    d, f, g = now["hash"]
    return (k // d * f + g) % 2**64


@CMP
def cmp_(a, b):
    a, b = a or 0, b or 0
    log.append("cmp %d %d" % (a, b))
    m, c, less = now["cmp"]
    return c if (a % m <= b % m if less else a % m == b % m) else 0


@DROP
def dropkey(k):
    log.append("key %d" % (k or 0))


@DROP
def dropval(v):
    log.append("value %d" % (v or 0))


@EACH
def each(t, k, v, u):
    h = Table.from_address(t)
    log.append("each %d/%d %d %d %s%s" % (h.nentries, h.nbuckets, k or 0, v or 0, value(u), "" if t == now["table"] else " another table"))
    return now["stop"][1] if (k or 0) == now["stop"][0] else 0


ADDR = lambda f: ctypes.cast(f, c_void_p).value
ALLOC = Alloc(malloc, free)


def dump(p):
    t = Table.from_address(p)
    out = []
    for i in range(t.nbuckets):
        q, l = t.buckets[i], []
        while q:
            l.append(entry(q))
            q = Entry.from_address(q).next
        if l:
            out.append("%d: %s" % (i, " ".join(l)))
    return "%d %d {%s}" % (t.nentries, t.nbuckets, "; ".join(out))


def gen_case(rng):
    some, r = rng.choice, rng.randrange
    if rng.random() < 0.12:
        what = some(["round", "hashptr", "direct", "init", "prepend", "remove"])
        big = lambda: some([0, 1, 2, 15, 16, 17, 31, 32, 33, 2**62, 2**62 + 1, 2**63 - 1, 2**63, r(200), r(2**63), 1 << r(63), (1 << r(1, 62)) + 1, (1 << r(1, 62)) - 1])
        a, b = big(), big()
        if what == "hashptr":
            a = some([a, 2**64 - 1, r(2**64), 2**64 - 1 - r(40), r(5000)])
        if what == "direct":
            a = some([a, b])
        if what in ("init", "prepend", "remove"):
            b = r(0 if what != "remove" else 1, 7)
            a = r(b) if b else 0
        return {"mod": "corelibs", "fn": "cht.one", "what": what, "a": a, "b": b}
    wide = rng.random() < 0.3
    step = some([1, 8, 16, 16, 256])
    keys = [step * i for i in range(r(2, 9) if not wide else r(20, 75))] + some([[], [2**64 - 16, 2**63 + 8], [5]])
    hashfn = some([None, None, [1, 1, 0], [some([1, 3, 16]), some([1, 16, 17, 0, 2**60 + 1, 31]), some([0, 5, 2**64 - 3])]])
    cmp = some([None, None, [2**64, 1, False], [some([2**64, 48, 7, 1]), some([1, -1, 9]), some([True, False])]])
    ops, n = [], r(3, 14) if not wide else r(15, 60)
    grow = rng.random() < 0.7
    todo = list(keys)
    rng.shuffle(todo)
    if rng.random() < 0.3:
        # a full table, which is emptied again
        ops = [["set", k, r(1, 999)] for k in todo] + [["steal", k] for k in rng.sample(todo, len(todo) * 9 // 10)]
        todo, n = [], r(6)
    have = [o[1] for o in ops if o[0] == "set"]
    for _ in range(n):
        x = some(["set"] * (6 if grow else 2) + ["get", "get", "steal", "steal", "foreach", "size", "len", "rehash", "generic", "ptr", "clear"] + (["steal"] * 6 if not grow else []))
        if wide and x == "clear" and rng.random() < 0.8:
            x = "set"
        k = todo.pop() if x == "set" and todo and rng.random() < 0.97 else some(have) if x != "set" and have and rng.random() < 0.6 else some(keys)
        if x == "set":
            have.append(k)
        ops.append([x, k, some([0, 1, r(1000), 2**64 - 1])] if x == "set" else [x, k, some([1, -1, 300]), some([0, 1, 777, r(2**64), 2**64 - 1, k])] if x == "foreach" else [x, k] if x in ("get", "steal", "generic", "ptr") else [x])
    if rng.random() < 0.2:
        ops.append(["clear"])
    fails = [] if rng.random() < 0.6 else sorted({some([0, 1, 2, r(3, 12), r(3, 12), r(3, 60)]) if rng.random() < 0.3 else r(2, 60) for _ in range(some([1, 2, 4]))})
    full = some([0, 1, 2, 2, 2, 2, 2, 2])
    return {"mod": "corelibs", "fn": "cht.table", "hash": hashfn, "cmp": cmp, "dropkey": some([True, False]), "dropval": some([True, False]), "full": full, "fails": fails, "refuse": some([[], [], [128], [256], [512, 128], [128, 256, 512]]), "ops": ops}


def one(c):
    what, a, b = c["what"], c["a"], c["b"]
    if what == "round":
        return [str(ROUND(a))]
    if what == "hashptr":
        return [str(HASHPTR(a))]
    if what == "direct":
        return [str(DIRECT(a, b))]
    items = (c_void_p * 9)()
    at = [ctypes.addressof(items) + 8 * i for i in range(9)]
    head = c_void_p(at[0] if b else None)
    for i in range(b):
        items[i] = at[i + 1] if i + 1 < b else None
    if what == "init":
        INIT(byref(head))
    elif what == "prepend":
        PREPEND(byref(head), at[8])
    else:
        REMOVE(byref(head), at[a - 1] if a else None, at[a])
    out, q = [], head.value
    while q:
        out.append(at.index(q))
        q = items[at.index(q)]
    return [str(out)]


def value(p):
    return "NULL" if p is None else str(p)


def run_python(c):
    if c["fn"] == "cht.one":
        note("one " + c["what"])
        return {"ok": one(c)}
    log.clear()
    sizes.clear()
    now.update(nth=0, fails=set(c["fails"]), refuse=c["refuse"], hash=c["hash"], cmp=c["cmp"])
    h, m = ADDR(hash_) if c["hash"] else ADDR(api._Py_hashtable_hash_ptr), ADDR(cmp_) if c["cmp"] else ADDR(api._Py_hashtable_compare_direct)
    dk, dv = ADDR(dropkey) if c["dropkey"] else None, ADDR(dropval) if c["dropval"] else None
    if c["full"] == 0:
        t = NEW(h, m)
    else:
        t = NEWFULL(h, m, dk, dv, ctypes.addressof(ALLOC) if c["full"] == 2 else None)
    out = []

    def say(name, r):
        out.append("%s = %s %s [%s]" % (name, r, dump(t) if t else "", ", ".join(log)))
        log.clear()
    say("new", "NULL" if not t else "0")
    note("new " + ("table" if t else "NULL after %d" % now["nth"]))
    if t:
        for op, *a in c["ops"]:
            before = Table.from_address(t).nbuckets, Table.from_address(t).nentries
            if op == "set":
                r = str(SET(t, *a))
            elif op in ("get", "steal"):
                r = value((GET if op == "get" else STEAL)(t, *a))
            elif op == "foreach":
                now["stop"], now["table"] = a, t
                r = str(FOREACH(t, each, a[2] or None))
            elif op in ("size", "len", "rehash"):
                r = str({"size": SIZE, "len": LEN, "rehash": REHASH}[op](t))
            elif op in ("generic", "ptr"):
                r = (GENERIC if op == "generic" else PTR)(t, *a)
                r = entry(r) if r else "NULL"
            else:
                CLEAR(t)
                r = "0"
            after = Table.from_address(t).nbuckets
            refused = op in ("steal", "clear", "rehash") and after == before[0] and any(x.startswith("malloc") for x in log)
            note("%s %s%s%s" % (op, "-1 for the entry" if op == "set" and r == "-1" and len(log) == 1 else "-1" if r == "-1" and op != "foreach" else "NULL" if r == "NULL" else "other" if op == "foreach" and r != "0" else "value", " larger" if after > before[0] else " smaller" if after < before[0] else "", " no memory" if refused else ""))
            say(op, r)
        DESTROY(t)
        out.append("destroy [%s]" % ", ".join(log))
        assert not sizes
        note("destroy")
    return {"ok": out}


def note(w):
    COUNT[w] = COUNT.get(w, 0) + 1


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        # how often each call ended in each way
        print(dict(sorted(COUNT.items())))
