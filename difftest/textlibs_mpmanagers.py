"""Lib/multiprocessing/managers.py, in the way of textlibs_mpworkers.py: what is registered for pickling, Token, the messages, and the names of the methods.

The functions run unchanged, in a copy of the module; connections and objects are answered at random. No process, no server and no connection is made.
"""

import array
import collections
import multiprocessing.managers as managers
import sys
import types

import common
import textlibs_imaplib as I
import textlibs_mpworkers as K
import textlibs_platform as B
import textlibs_sax as A
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X

It, known, askable, thing, REFS, NS = K.It, K.known, K.askable, K.thing, K.REFS, types.SimpleNamespace
old_val, SEEN, FILE = K.val, collections.Counter(), managers.__file__
m = types.ModuleType("multiprocessing.managers_again")
m.__file__, m.__package__ = FILE, "multiprocessing"
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
FIRST = dict(vars(m))
SELF = {"Token": ["typeid", "address", "id"], "RemoteError": ["args"]}


def val(x):
    if x is array.array:
        return {"m": "array.array"}
    if isinstance(x, FIRST["Token"]) or getattr(x, "own", False) is True:
        return {"m": "self"}
    return old_val(x)


for _q in (K.C.F, K.C.P, K.C.Q0, K.C.L, M, X, I, K.S, A, B, K.C, K.R, K):
    _q.val = val
K.LOOK.add("typecode")
K.LOOK.discard("send")
K.ATTRS |= {"typecode", "tobytes"}
OPS = {"reduce_array": 1, "rebuild_as_list": 3, "Token.__init__": 1, "Token.__getstate__": 1, "Token.__setstate__": 3, "Token.__repr__": 3, "dispatch": 6, "convert_to_error": 6, "RemoteError.__str__": 3, "all_methods": 4, "public_methods": 4}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
KINDS = ["#RETURN", "#ERROR", "#TRACEBACK", "#UNSERIALIZABLE", "#PROXY"]


def kind(w):
    r = w.rng
    return r.choice(KINDS) if r.random() < .8 else r.choice([None, 5, "", "#return", "a'b", b"#ERROR", It(w), It(w), (), 1.5, ["a"]])


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    cls, name = op.split(".") if "." in op else (None, op)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = K.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member, w.gives, w.throws = lambda w: b"a", thing, askable if op == "dispatch" else thing, thing, None
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    vars(m).update(FIRST)
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    m.callable = lambda o: w.call("callable", (o,), {}, K.flag) if isinstance(o, It) else callable(o)
    m.type = lambda o: w.call("type", (o,), {}, lambda w: It(w)) if isinstance(o, It) else type(o)
    f, e = FIRST.get(name), None
    if cls:
        e = object.__new__(type("Token", (FIRST[cls],), {"__slots__": ()})) if cls == "Token" else FIRST[cls].__new__(FIRST[cls])
        if cls == "Token":
            type(e).__name__, type(e).__qualname__, type(e).__module__ = r.choice(["Token", "Sub", "\xe9%s"]), r.choice(["Token", "f.<locals>.Sub"]), r.choice([m.__name__, "a.b", "__main__"])
            for n in SELF[cls]:
                if r.random() < .97:
                    setattr(e, n, r.choice(["Queue", ("127.0.0.1", 5), "7f", None, It(w), 5, b"a", [1.5, "x"], "a'"]))
        else:
            e.args = (askable(w), *r.choice([(), (1,)])) if r.random() < .5 else r.choice([("Traceback\n",), ("",), (), ("a", "b"), (5,), ([1.5],)])
        f = getattr(e, name)
    a, kw, short = [], {}, []
    if op == "reduce_array":
        a = [It(w) if r.random() < .9 else r.choice([None, 5, [], "a", 1.5])]
    elif op == "rebuild_as_list":
        a = [K.items(w)]
        if isinstance(a[0], K.Sized):
            a = [It(w)]  # a length that is asked in Python is a limit of the entry
        w.member = thing
    elif op == "Token.__init__":
        a = [thing(w), thing(w), thing(w)]
    elif op == "Token.__setstate__":
        a = [r.choice([("a", ("h", 5), "7f"), ["a", None, It(w)], (1, 2, 3)]) if r.random() < .6 else r.choice([(), (1,), (1, 2), (1, 2, 3, 4), "abc", "ab", None, 5, 1.5, It(w), It(w), {"a": 1, "b": 2, "c": 3}])]
    elif op == "dispatch":
        a = [It(w) if r.random() < .97 else r.choice([None, 5, [], 1.5]), thing(w), thing(w)]
        for n in ("args", "kwds"):
            if r.random() < .6:
                kw[n] = thing(w)
            short.append([kw[n]] if n in kw else None)
        K.GIVE["recv"] = lambda w: (kind(w), thing(w)) if r.random() < .85 else r.choice([None, 5, (), (1,), "ab", ["#RETURN", 7], (1, 2, 3), It(w)])
        m.convert_to_error = call("convert_to_error", lambda w: K.R.error(w) if r.random() < .85 else r.choice([None, 5, "a", (), It(w)]))
    elif op == "convert_to_error":
        a = [kind(w), r.choice(["Traceback\n", "", "\xe9%s", "m"]) if r.random() < .6 else thing(w) if r.random() < .5 else K.R.error(w)]
        if (a[0] in ("#TRACEBACK", "#UNSERIALIZABLE") or isinstance(a[0], It)) and isinstance(a[1], BaseException):
            a[1] = askable(w)  # the class of an exception is shown with its module, a limit of the entry
    elif op == "all_methods":
        a = [thing(w)]
        m.dir = call("dir", lambda w: sorted(r.sample(["a", "_b", "__init__", "get", "\xe9", "x_"], r.randrange(6))))
        m.getattr = call("getattr", lambda w: askable(w), [AttributeError, ValueError])
    elif op == "public_methods":
        a = [thing(w)]
        m.all_methods = call("all_methods", lambda w: r.sample(["a", "_b", "__init__", "get", "\xe9", "x_", "a", "_"], r.randrange(7)) if r.random() < .95 else r.choice([["a", "", "b"], [], [""]]))
    given, left = [val(x) for x in a], [None if x is None else [val(x[0])] for x in short]
    names = ["self." + n for n in SELF.get(cls, [])]
    have = lambda n: (getattr(e, n),) if hasattr(e, n) else None
    attrs = [["the next object", {"i": 0}]] + [[n, val(have(n[5:])[0])] for n in names if have(n[5:])]
    if cls:
        attrs.append(["self.__class__.__name__", type(e).__name__])
        c = type(e)
        attrs.append(["type(self) in full", c.__qualname__ if c.__module__ == "__main__" else c.__module__ + "." + c.__qualname__])
    if cls == "Token":
        def change():
            n, v = r.choice(SELF[cls]), r.choice(["new", It(w), 9])
            setattr(e, n, v)
            return ["self." + n, val(v)]
        w.muts = [change]
    attrs += w.more
    w.more = []
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = bad, False, True
    sys.set_int_max_str_digits(4300)
    try:
        x = f(*a, **kw)
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        sys.set_int_max_str_digits(0)
        res = ["exc", [k.__name__ for k in type(y).__mro__], val(str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
        K.GIVE.pop("recv", None)
    after = [[val(have(n[5:])[0])] if have(n[5:]) else None for n in names]
    return {"mod": "textlibs", "fn": "mp.mgr", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [res, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
