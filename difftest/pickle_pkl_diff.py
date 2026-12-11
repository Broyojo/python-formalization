"""Differential test: `_Framer` and `_Pickler` methods of `pickle.py` over a scripted file and
scripted callbacks vs. the Lean model (`lean/PyLean/Pickle/PDiff.lean`).

Usage: python3 difftest/pickle_pkl_diff.py [--cases N] [--seed S]

Each case builds a `pickle._Pickler` subclass on a scripted file, sets its frame, memo,
`proto`, `bin` and `fast`, then runs one of `_Framer.write`, `commit_frame`,
`write_large_bytes`, `end_framing`, `memoize` (alone or after `clear_memo`), `dump`,
`save_pers`, `save` and `save_float`; or a `dump` (or `commit_frame`) whose file raises,
retried inside the `except` block (`dump` again, or `framer.write(d)`: the export of the frame
is still held by the exception) or after it (the exception freed). The file's `write` logs its
argument, may re-enter the pickler on its first call (`clear_memo()`, `fast = 1`, `proto = 4`,
`framer.write(b'Z')`, `framer.commit_frame(force=True)`, `framer.start_framing()`,
`self.reducer_override = R2`, `objs[2].__class__ = O2`, `P.dispatch[O] = D`, `self.memo = {}`)
and may raise at a given call.
`persistent_id`, `save_pers`, `reducer_override`, `dispatch_table.get`, `__reduce_ex__`,
`__reduce__` and `__class__` lookups, the reduction calls, `str(pid)`, `save`,
`save_reduce` and `save_global` are scripted callbacks that log, may re-enter the same way on
their first call, and return an object or raise. The answer is the result or exception (with
`__notes__`), the log, the frame (bytes, and whether it is the first `BytesIO`), the memo,
`proto` and `fast`, whether `self.memo` is still the first `dict`, and that `dict`'s contents.
"""

import io
import re
import struct

import pickle

import common


class MyAttr(AttributeError):
    pass


class MyUEE(UnicodeEncodeError):
    def __init__(self, msg):
        super().__init__("ascii", "x", 0, 1, msg)

    def __str__(self):
        return self.reason


EXC = {}


def make_exc(cls, msg):
    if cls == "AttributeError":
        return AttributeError(msg)
    if cls == "MyAttr":
        return MyAttr(msg)
    if cls == "MyUEE":
        return MyUEE(msg)
    if cls == "UnicodeEncodeError":
        return UnicodeEncodeError("ascii", "x", 0, 1, msg)
    if cls not in EXC:
        EXC[cls] = type(cls, (Exception,), {})
    return EXC[cls](msg)


class Meta(type):
    pass


NAMES = {"__reduce_ex__": 1, "__reduce__": 2, "__class__": 3, "__new__": 4, "__name__": 5}


class O(metaclass=Meta):
    """Objects 2-6: the reduction lookups and `__class__` go to the scripted `ga`."""

    def __init__(self, n, case):
        object.__setattr__(self, "n", n)
        object.__setattr__(self, "case", case)

    def __getattribute__(self, name):
        if name == "__class__":
            case = object.__getattribute__(self, "case")
            return case["obj"](callback(case, "cls", [object.__getattribute__(self, "n")]))
        if name in NAMES:
            case = object.__getattribute__(self, "case")
            return case["obj"](callback(case, "ga", [object.__getattribute__(self, "n"), NAMES[name]]))
        return object.__getattribute__(self, name)

    def __str__(self):
        case = object.__getattribute__(self, "case")
        return case["obj"](callback(case, "str", [object.__getattribute__(self, "n")]))


class OC(O):
    """Object 9: a callable O."""

    def __call__(self, *a):
        return None


class O2(O):
    """The class user code may assign to object 2."""


class Red:
    """Object 7: calling it is the scripted `call`."""

    def __init__(self, case):
        self.case = case

    def __call__(self, *a):
        return self.case["obj"](callback(self.case, "call", [7] + [self.case["oid"](x) for x in a]))


class SStr(str, metaclass=Meta):
    pass


class RK:
    """Object 54: a dict key whose repr is the scripted `repr`."""

    def __init__(self, case):
        self.case = case

    def __repr__(self):
        callback(self.case, "repr", [54])
        return "rk"


class It:
    """Object 120: an iterator whose `__next__` runs the scripted `nx`, then yields the next
    scripted object (`None`: raise StopIteration; it may yield again afterwards)."""

    def __init__(self, case, seq):
        self.case = case
        self.seq = seq
        self.i = 0

    def __iter__(self):
        return self

    def __next__(self):
        callback(self.case, "nx", [120])
        if self.i >= len(self.seq):
            raise StopIteration
        v = self.seq[self.i]
        self.i += 1
        if v is None:
            raise StopIteration
        return self.case["obj"](v)


ATOM_OPS = ("save_bytes", "save_bytearray", "save_str", "save_picklebuffer", "T")


class EqM:
    """Object 233: the `__module__` of class `MQ`; `==` runs the scripted `eq`."""

    def __init__(self, case):
        self.case = case

    def __eq__(self, other):
        return callback(self.case, "eq", [self.case["oid"](other)])

    __hash__ = None

    def __format__(self, spec):
        return "mm"


class MQ:
    pass


class MN:
    pass


MN.__module__ = None


class MM:
    pass


MM.__module__ = "mymod"


CONT_OPS = ("save_tuple", "save_list", "save_dict", "save_set", "save_frozenset", "batch_appends",
            "batch_setitems")


class TS(tuple):
    """Objects 45, 52, 53: a tuple subclass whose iteration runs the scripted `next` before each
    item, so `cls, args, kwargs = args` runs user code and gets CPython's generic unpacking
    messages."""

    def __iter__(self):
        for x in tuple.__iter__(self):
            callback(self.case, "next", [self.case["oid"](self)])
            yield x


FLOATS = {20: 1.5, 21: -0.0, 22: 1e300, 23: float("nan")}


def callback(case, name, args):
    case["log"].append([name, list(args)])
    sp = case["c"]["cbs"].get(name, {"pre": "none", "ret": 0})
    first = sum(1 for e in case["log"] if e[0] == name) == 1
    if first:
        reenter(case, sp.get("pre", "none"))
    if sp.get("ret") is not None:
        return sp["ret"]
    raise make_exc(sp["exc"]["exc"], sp["exc"]["msg"])


def reenter(case, pre):
    p = case["p"]
    if pre == "clear":
        p.clear_memo()
    elif pre == "fast":
        p.fast = 1
    elif pre == "proto4":
        p.proto = 4
    elif pre == "fwrite":
        p.framer.write(b"Z")
    elif pre == "commit":
        p.framer.commit_frame(force=True)
    elif pre == "start":
        p.framer.start_framing()
    elif pre == "setro":
        p.reducer_override = lambda obj: case["obj"](callback(case, "ro2", [case["oid"](obj)]))
    elif pre == "setcls":
        object.__setattr__(case["objs"][2], "__class__", O2)
    elif pre == "setdisp":
        case["P"].dispatch[O] = lambda self, obj: callback(case, "disp", [case["oid"](obj)])
    elif pre == "rebindmemo":
        p.memo = {}


class File:
    def __init__(self, case):
        self.case = case
        self.n = 0

    def write(self, data):
        case = self.case
        k = self.n
        self.n += 1
        case["log"].append(["w", list(bytes(data))])
        fw = case["c"]["fw"]
        if k == 0:
            reenter(case, fw.get("pre", "none"))
        if fw.get("raise") == k:
            raise make_exc(fw.get("exc", "OSError"), fw.get("msg", "io"))
        return len(data)


class DT:
    def __init__(self, case):
        self.case = case

    def get(self, t, default):
        v = callback(self.case, "dt", [self.case["oid"](t)])
        return default if v == 99 else self.case["obj"](v)


def run_python(c):
    case = {"c": c, "log": []}
    objs = {0: None, 1: NotImplemented, 7: Red(case), 30: "glob", 32: "\xe9", 31: SStr, 50: O,
            40: None, 41: None, 42: 10 ** 20, 43: None, 44: None, 33: "__newobj__", 34: "__newobj_ex__",
            35: "f", 46: (), 49: {}}
    for n in range(2, 7):
        objs[n] = O(n, case)
    objs[9] = OC(9, case)
    objs[40] = (objs[2], objs[3])
    objs[41] = (objs[2],)
    objs[43] = (objs[2], objs[3], objs[4], objs[5], objs[6], objs[2], objs[3])
    objs[44] = (objs[2], objs[3], objs[4], objs[5], objs[6], objs[2])
    objs[48] = (objs[2], objs[40], objs[49])
    objs[45] = TS((objs[2], objs[3], objs[4], objs[5], objs[6]))
    objs[52] = TS((objs[2], objs[40], objs[49]))
    objs[53] = TS((objs[2], objs[3]))
    for k in (45, 52, 53):
        objs[k].case = case
    objs[54] = RK(case)
    objs[101] = (objs[2],)
    objs[102] = (objs[2], objs[3], objs[4])
    objs[103] = (objs[2], objs[3], objs[4], objs[5])
    objs[110] = [objs[2], objs[3], objs[4]]
    objs[111] = [objs[2]]
    objs[112] = []
    objs[113] = [objs[2], objs[3], objs[4], objs[5], objs[6]]
    objs[134] = (objs[30], 200)
    objs[135] = (objs[42], 201)
    objs[136] = (objs[30], 200, 201)
    objs[138] = [objs[134], objs[136]]
    objs[139] = [objs[134], objs[135]]
    objs[130] = {objs[30]: 200, objs[42]: 201}
    objs[131] = {objs[54]: 200}
    objs[132] = {}
    objs[150] = objs[130].items()
    objs[155] = objs[131].items()
    objs[157] = objs[132].items()
    objs[140] = {200, 201, 202}
    objs[141] = frozenset({200, 201, 202})
    objs[142] = set()
    objs[143] = frozenset()
    objs[120] = It(case, c.get("itseq", []))
    import codecs
    objs.update({170: b"", 171: b"ab", 172: b"x" * 300, 173: b"\xe9", 174: b"y" * 70000,
                 175: codecs.encode, 178: "latin1",
                 180: bytearray(), 181: bytearray(b"ab"), 182: bytearray(b"\xe9"), 183: bytearray(b"z" * 70000),
                 190: "", 191: "a\\\n\x00\r\x1a\u20ac\U0001f600\ud800\xe9", 192: "x" * 300,
                 193: "\xe9" * 40000, 194: "ab",
                 210: pickle.PickleBuffer(b"ab"), 211: pickle.PickleBuffer(bytearray(b"ab")),
                 212: pickle.PickleBuffer(b"ab"), 213: pickle.PickleBuffer(b"q" * 70000),
                 220: MQ(), 221: None, 222: float("2.5"), 224: MN(), 225: MM(), 226: "builtins", 227: "__main__",
                 234: "mymod"})
    objs[212].release()
    MQ.__module__ = EqM(case)
    objs[233] = MQ.__module__
    for k, v in FLOATS.items():
        objs[k] = v
    types = {type(None): 70, float: 71, Meta: 51, str: 72, tuple: 73, int: 74, Red: 75, O: 50, SStr: 31, O2: 78, OC: 79, dict: 80, set: 160, frozenset: 161, bytes: 176, bytearray: 177}

    def oid(x):
        if type(x) in (type, Meta) and x in types:
            return types[x]
        for k, v in objs.items():
            if v is x:
                return k
        if type(x) is int:
            return x
        return 77

    case["obj"] = lambda n: objs[n]
    case["objs"] = objs
    case["oid"] = oid
    f = File(case)

    class P(pickle._Pickler):
        dispatch = {type(None): pickle._Pickler.save_none, float: pickle._Pickler.save_float}

        def save_pers(self, pid):
            callback(case, "pers", [oid(pid)])

        def save_reduce(self, *args, obj=None):
            if c["op"] in ("save_bytes", "save_bytearray"):
                callback(case, "sr", [oid(args[0])] + [oid(x) for x in args[1]] + [oid(obj)])
            elif c["op"] in ("save_set", "save_frozenset"):
                callback(case, "sr", [oid(args[0])] + [oid(x) for x in args[1][0]] + [oid(obj)])
            else:
                callback(case, "sr", [oid(a) for a in args] + [oid(obj)])

        def _batch_appends(self, items, obj):
            callback(case, "ba", [oid(items), oid(obj)])

        def _batch_setitems(self, items, obj):
            callback(case, "bs", [oid(items), oid(obj)])

        def save_global(self, obj, name=None):
            callback(case, "sg", [oid(obj)] + ([] if name is None else [oid(name)]))

    case["P"] = P
    if c.get("haspid"):
        P.persistent_id = lambda self, obj: objs[callback(case, "pid", [oid(obj)])]
    if c.get("hasro"):
        P.reducer_override = lambda self, obj: objs[callback(case, "ro", [oid(obj)])]
    P._BATCHSIZE = c.get("bs", 1000)
    if c["op"] in ("dump", "save_pers", "dump_retry_in", "dump_retry_after", "save_reduce") + CONT_OPS:
        P.save = lambda self, obj, save_persistent_id=True: callback(
            case, "save", [oid(obj), 1 if save_persistent_id else 0])
    if c.get("inited", True):
        p = P(f, c["proto"])
    else:
        class NoInit(P):
            def __init__(self):
                pass
        p = NoInit()
        p.memo = {}
        p.framer = pickle._Framer(f.write)
        p.write = p.framer.write
    case["p"] = p
    p.proto = c["proto"]
    p.bin = c["bin"]
    p.fast = 1 if c["fast"] else 0
    if c.get("hasdt"):
        p.dispatch_table = DT(case)
    first = None
    if c["frame"] is not None:
        first = io.BytesIO()
        first.write(bytes(c["frame"]))
        p.framer.current_frame = first
    else:
        p.framer.current_frame = None
    for k, idx in c["memo"]:
        p.memo[id(objs[k])] = idx, objs[k]
    memo0 = p.memo
    op, o = c["op"], c.get("o", 0)
    r2 = None
    try:
        if op == "write":
            p.framer.write(bytes(c["d"]))
        elif op == "commit":
            p.framer.commit_frame(force=c["force"])
        elif op == "large":
            p.framer.write_large_bytes(bytes(c["d"]), bytes(c["p"]))
        elif op == "end":
            p.framer.end_framing()
        elif op == "memoize":
            p.memoize(objs[o])
        elif op == "clear_memoize":
            p.clear_memo()
            p.memoize(objs[o])
        elif op == "dump":
            p.dump(objs[o])
        elif op == "dump_retry_in":
            try:
                p.dump(objs[o])
            except Exception:
                r2 = attempt(lambda: p.dump(objs[o]))
                raise
        elif op == "dump_retry_after":
            res1 = attempt(lambda: p.dump(objs[o]))
            if "exc" in res1:
                r2 = attempt(lambda: p.dump(objs[o]))
                raise Replay(res1)
        elif op == "save_reduce":
            sr = c["sr"]
            pickle._Pickler.save_reduce(p, *[objs[k] for k in sr[:6]], obj=objs[sr[6]])
        elif op in ("save_tuple", "save_list", "save_dict", "save_set", "save_frozenset"):
            getattr(pickle._Pickler, op)(p, objs[o])
        elif op == "batch_appends":
            pickle._Pickler._batch_appends(p, objs[c["it"]], objs[o])
        elif op == "batch_setitems":
            pickle._Pickler._batch_setitems(p, objs[c["it"]], objs[o])
        elif op == "commit_write_in":
            try:
                p.framer.commit_frame(force=c["force"])
            except Exception:
                r2 = attempt(lambda: p.framer.write(bytes(c["d"])))
                raise
        elif op == "save_pers":
            pickle._Pickler.save_pers(p, objs[o])
        elif op in ("save_bytes", "save_bytearray", "save_str", "save_picklebuffer"):
            if c.get("hasbcb"):
                p._buffer_callback = lambda x: callback(case, "bcb", [oid(x)])
            getattr(pickle._Pickler, op)(p, objs[o])
        elif op == "T":
            v = pickle._T(objs[o])
            case["log"].append(["T", [ord(ch) for ch in v]])
        elif op == "save":
            pickle._Pickler.save(p, objs[o], c["spid"])
        else:
            p.save_float(objs[o])
        res = {"ok": None}
    except Replay as e:
        res = e.args[0]
    except Exception as e:
        res = excd(e)
    cf = p.framer.current_frame
    inv = {id(v): k for k, v in objs.items()}
    return {"ok": {
        "r": res,
        "log": [[n, bj(a)] for n, a in case["log"]],
        "frame": None if cf is None else [bj(cf.getvalue()), cf is first],
        "memo": [[inv.get(k, 77), v[0]] for k, v in p.memo.items()],
        "memoSame": p.memo is memo0,
        "memo0": [[inv.get(k, 77), v[0]] for k, v in memo0.items()],
        "r2": r2,
        "proto": p.proto,
        "fast": bool(p.fast),
    }}


class Replay(Exception):
    """Carries an already recorded outcome out of the try block."""


def excd(e):
    d = {"exc": type(e).__name__, "msg": re.sub(r" at 0x[0-9a-f]+>", ">", str(e)),
         "notes": list(getattr(e, "__notes__", []))}
    if type(e) is UnicodeEncodeError:
        d["msg"] = e.reason
    return d


def attempt(f):
    """Run f; its exception is recorded and freed on return."""
    try:
        f()
        return {"ok": None}
    except Exception as e:
        return excd(e)


def bj(b):
    b = list(b)
    if len(b) <= 64:
        return b
    return ["big", len(b), sum(b) % 2147483648, b[:16]]


PRES = ["none", "none", "none", "clear", "fast", "proto4", "fwrite", "commit", "start", "setro",
        "setcls", "setdisp", "rebindmemo"]
EXCS = [("KeyError", "k"), ("OSError", "io"), ("AttributeError", "ae"), ("MyAttr", "ma"),
        ("UnicodeEncodeError", "ue"), ("MyUEE", "mu")]


def cb(r, rets):
    sp = {"pre": r.choice(PRES)}
    if r.random() < 0.85:
        sp["ret"] = r.choice(rets)
    else:
        e = r.choice(EXCS)
        sp["ret"] = None
        sp["exc"] = {"exc": e[0], "msg": e[1]}
    return sp


def gen_case(r):
    op = r.choice(["write", "commit", "large", "end", "memoize", "clear_memoize", "dump", "save_pers",
                   "save", "save", "save", "save_float", "dump_retry_in", "dump_retry_after",
                   "commit_write_in", "save_reduce", "save_reduce", "save_reduce"] + list(CONT_OPS) * 2 + list(ATOM_OPS) * 2)
    proto = r.choice([0, 1, 2, 3, 4, 5])
    frame = None
    if r.random() < 0.6:
        n = r.choice([0, 1, 3, 4, 5, 9, 65535, 65536, 70000])
        frame = [r.randrange(256) for _ in range(min(n, 12))] + [0x41] * max(0, n - 12)
    memo = []
    for k in r.sample([2, 3, 4, 5, 6], r.randrange(4)):
        memo.append([k, r.choice([0, 1, 2, 3, 255, 256, 2**32 - 1, 2**32])])
    fw = {"pre": r.choice(PRES)}
    if r.random() < (0.85 if op in ("dump_retry_in", "dump_retry_after", "commit_write_in") else 0.2):
        fw["raise"] = r.randrange(4)
        e = r.choice(EXCS)
        fw["exc"], fw["msg"] = e
    objrets = [0, 0, 2, 3, 7, 30, 32, 40, 41, 42, 43, 44, 1]
    cbs = {
        "pid": cb(r, [0, 0, 0, 2, 30, 32]),
        "pers": cb(r, [0]),
        "ro": cb(r, [1, 1, 1, 40, 30, 42]),
        "dt": cb(r, [99, 99, 7]),
        "ga": cb(r, [7]),
        "cls": cb(r, [31, 31, 2, 7]),
        "call": cb(r, objrets),
        "sr": cb(r, [0]),
        "sg": cb(r, [0]),
        "save": cb(r, [0]),
        "ro2": cb(r, [1, 1, 40, 30]),
        "disp": cb(r, [0]),
        "str": cb(r, [30, 32]),
        "next": cb(r, [0]),
        "nx": cb(r, [0]),
        "repr": cb(r, [0]),
        "bcb": cb(r, [0, 1, 1]),
        "eq": cb(r, [0, 0, 1]),
    }
    if op == "save_reduce":
        cbs["ga"] = cb(r, [7, 33, 34, 34, 35, 50])
        cbs["save"] = cb(r, [0])
    if r.random() < (0.5 if op != "save_reduce" else 0.15):
        cbs["ga"]["exc"] = {"exc": r.choice(["AttributeError", "MyAttr", "MyAttr", "KeyError"]), "msg": "g"}
        cbs["ga"]["ret"] = None
    o = r.choice([0, 2, 3, 4, 5, 6, 20, 21, 22, 23, 50, 30, 32, 42, 7])
    if op in ("memoize", "clear_memoize"):
        o = r.choice([2, 3, 4, 5, 6])
    if op == "save_float":
        o = r.choice([20, 21, 22, 23])
    if op == "save":
        o = r.choice([0, 2, 3, 4, 5, 6, 20, 21, 22, 23, 50])
    if op == "save_pers":
        o = r.choice([2, 3, 4, 5, 6, 30, 32])
    itseq = []
    it = 0
    if op in CONT_OPS:
        o = r.choice({"save_tuple": [46, 101, 102, 103], "save_list": [110, 111, 112, 113],
                      "save_dict": [130, 131, 132], "save_set": [140, 142], "save_frozenset": [141, 143],
                      "batch_appends": [110, 0], "batch_setitems": [130, 0]}[op])
        if r.random() < 0.3 and o != 0:
            memo.append([o, r.choice([0, 1, 7, 255, 256])])
        if op == "batch_appends":
            it = r.choice([110, 111, 112, 113, 103, 120, 120])
            itseq = [r.choice([2, 3, 4, None]) for _ in range(r.randrange(7))]
        if op == "batch_setitems":
            it = r.choice([150, 155, 157, 138, 139, 120, 120])
            itseq = [r.choice([134, 135, 136, None, 134]) for _ in range(r.randrange(6))]
        if r.random() < 0.3:
            cbs["save"] = cb(r, [0])
    if op in ATOM_OPS:
        o = r.choice({"save_bytes": [170, 171, 172, 173, 174], "save_bytearray": [180, 181, 182, 183],
                      "save_str": [190, 191, 192, 193, 194], "save_picklebuffer": [210, 211, 212, 213],
                      "T": [220, 220, 220, 221, 222, 2, 224, 225]}[op])
        if r.random() < 0.2 and op != "T":
            memo.append([o, r.choice([0, 7, 300])])
    inited = r.random() < 0.9 or op != "dump"
    return {"mod": "pickle", "fn": "pkl", "op": op, "proto": proto, "bin": proto >= 1 if r.random() < 0.9 else proto < 1,
            "fast": r.random() < 0.1, "inited": inited, "frame": frame,
            "memo": memo, "fw": fw, "cbs": cbs, "o": o, "spid": r.random() < 0.7,
            "haspid": r.random() < 0.4, "hasbcb": r.random() < 0.5, "hasro": r.random() < 0.4, "hasdt": r.random() < 0.4,
            "force": r.random() < 0.5, "cls": "P" if inited else "NoInit",
            "it": it, "itseq": itseq, "bs": r.choice([1000, 1000, 2, 1, 0, 3]),
            "sr": [r.choice([7, 9, 9, 9, 9, 50, 2, 42, 0]), r.choice([40, 40, 41, 46, 48, 48, 2, 42, 43, 45, 52, 52, 53]),
                   r.choice([0, 0, 20, 3]), r.choice([0, 0, 40]), r.choice([0, 0, 49]), r.choice([0, 0, 7]),
                   r.choice([0, 3, 3, 3, 4])],
            "d": [r.randrange(256) for _ in range(r.choice([0, 1, 3]))],
            "p": [r.randrange(256) for _ in range(r.choice([0, 2]))]}


if __name__ == "__main__":
    common.main(gen_case, run_python)
