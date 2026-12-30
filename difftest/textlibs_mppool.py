"""Lib/multiprocessing/pool.py, the classes of the results, in the way of textlibs_sysconfig.py.

The methods run unchanged, in a copy of the module, on an object without __init__; threading, collections.deque, job_counter, the pool, its cache, the event, the condition and the callbacks are answered at random.
No process and no thread is started.
"""

import collections
import multiprocessing.pool as pool
import sys
import types

import common
import textlibs_imaplib as I
import textlibs_platform as B
import textlibs_platform2 as C
import textlibs_shelve as S
import textlibs_sax as A
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X

thing, method = I.thing, S.method
old_val = C.val
P = C.P
SEEN = collections.Counter()
REFS = C.REFS
FILE = pool.__file__
m = types.ModuleType("multiprocessing.pool_again")
m.__file__, m.__package__ = FILE, "multiprocessing"
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
FIRST = dict(vars(m))
CLASSES = {n: FIRST[n] for n in ("ApplyResult", "MapResult", "IMapIterator", "IMapUnorderedIterator")}


def val(x):
    if isinstance(x, BaseException):  # an exception as a value has a mark of its own, so that no list looks like one
        return [{"m": "exception"}, old_val(str(x)), *(k.__name__ for k in type(x).__mro__)]
    return {"m": "self"} if isinstance(x, tuple(CLASSES.values())) else old_val(x.e if type(x) is Told else x)


class Told:
    """The exception that an __exit__ is told, which the module Ft writes as a list"""

    def __init__(self, e):
        self.e = e


for _q in (C.F, C.P, C.Q0, C.L, M, X, I, S, A, B, C):
    _q.val = val
for _c in CLASSES.values():
    _c.__repr__ = lambda self: X.NOW[0].call("repr", (self,), {}, lambda w: w.rng.choice(["<r>", "", "\xe9%s"]))


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]}


def some(w):
    return It(w) if w.rng.random() < .5 else I.known(w)


def unlike(w, *kinds):
    """A value that is of none of these kinds: a limit of the entry"""
    while isinstance(x := some(w), kinds):
        pass
    return x


class It(I.It):
    """An object here: a pool, its cache, an event, a condition, a deque, a callback"""
    _cache = property(method("._cache", lambda w: It(w)))
    is_set, set, wait, notify, append = method("is_set", X.truth), method("set"), method("wait"), method("notify"), method("append")
    popleft = method("popleft", lambda w: pair(w))
    __enter__ = method("__enter__")
    __next__ = method("next", lambda w: w.rng.randrange(9))
    __setitem__ = lambda self, k, v: (self.w.call("[]=", (self, k, v)), None)[1]
    __delitem__ = lambda self, k: (self.w.call("del[]", (self, k), {}, thing, [KeyError, KeyError, OSError]), None)[1]
    __sub__ = lambda self, o: self.w.call("-", (self, o), {}, lambda w: w.rng.randrange(3))
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, lambda w: w.rng.randrange(5))

    def __exit__(self, t, e, tb):
        return self.w.call("__exit__", (self, e and Told(e)), {}, lambda w: w.rng.choice([None, None, None, False, 0, True, 1, "a"]))


def error(w):
    e = w.rng.choice([ValueError, OSError, StopIteration, KeyboardInterrupt, KeyError, Exception])(w.rng.choice(["m", "", "\xe9"]))
    e.known = True
    return e


def pair(w):
    r = w.rng
    if r.random() < .06:
        return some(w)
    if r.random() < .06:
        return r.choice([(), (True,), (1, 2, 3), "ab", [True, 5], None])
    ok, good = r.choice([(True, 1), (True, 1), (True, 1), (False, 0), (False, 0), (1, 1), (0, 0), (None, 0), (It(w), r.random() < .5)])
    return (ok, some(w) if r.random() < .1 else r.choice([[1], ["a", "b"], [], [1, 2, 3, 4], ("x", "y"), "xy", [["a"], "b"], [["ValueError", "Exception"], "m"], [error(w), error(w)]]) if good else error(w) if r.random() < .9 else [["ValueError", "Exception"], "m"] if r.random() < .3 else thing(w))


OPS = {"ApplyResult.__init__": 4, "ApplyResult.ready": 1, "ApplyResult.successful": 3, "ApplyResult.wait": 2, "ApplyResult.get": 8, "ApplyResult._set": 12, "MapResult.__init__": 12, "MapResult._set": 24, "IMapIterator.__init__": 4, "IMapIterator.__iter__": 1, "IMapIterator.next": 20,
       "IMapIterator._set": 24, "IMapIterator._set_length": 8, "IMapUnorderedIterator._set": 10}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    cls, name = op.split(".")
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    vars(m).update(FIRST)
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    m.threading = types.SimpleNamespace(Event=call("threading.Event", It), Lock=call("threading.Lock", It), Condition=call("threading.Condition", It))
    m.collections = types.SimpleNamespace(deque=call("collections.deque", It))
    m.job_counter = It(w)
    if op == "MapResult.__init__":
        m.ApplyResult = types.SimpleNamespace(__init__=call("ApplyResult.__init__"))
    e = object.__new__(CLASSES[cls])
    f = getattr(e, name)
    on_left = lambda x: any(x is vars(e).get(n) for n in ("_index", "_number_left"))
    I.It.compare = lambda self, sign, o: self.w.call(sign, (self, o) if sign != "==" or on_left(self) else (o, self), {}, X.truth)
    index = r.randrange(4) if r.random() < .97 else r.choice([It(w), True])  # only the class sets it, a limit of the entry
    waiting = {k: pair(w) for k in r.sample([0, 1, 2, 3, 4, 5, "a", None], r.randrange(5))}
    left = r.choice([1, 1, 1, 2, 3, 0]) if r.random() < .97 else r.choice([It(w), True])
    told = lambda: r.choice([None, It(w), It(w), It(w), 5]) if r.random() < .97 else some(w)
    state = {"_pool": It(w), "_event": It(w), "_job": r.randrange(9), "_cache": It(w), "_callback": told(), "_error_callback": told(), "_success": X.truth(w), "_value": [None] * r.randrange(7) if cls == "MapResult" else error(w) if r.random() < .5 else thing(w),
             "_chunksize": r.choice([1, 2, 3, True]), "_number_left": left, "_cond": It(w) if r.random() < .99 else I.known(w), "_items": It(w), "_index": index, "_length": r.choice([None, index, index, 1, 5]) if r.random() < .95 else some(w), "_unsorted": waiting}
    if not name == "__init__":
        for n, v in state.items():
            if r.random() < .997:
                vars(e)[n] = v
    if op == "ApplyResult.successful" or op == "ApplyResult.get":
        vars(e)["_success"] = r.choice([True, False, It(w), 0, "a"])
        vars(e)["ready"], vars(e)["wait"] = call("self.ready", X.truth), call("self.wait")
    a, kw, short = [], {}, []
    if name in ("wait", "get", "next"):
        if r.random() < .5:
            kw["timeout"] = thing(w) if r.random() < .5 else r.choice([None, 0, 5, 1.5, -1])
        short = [None if not kw else [kw["timeout"]]]
    elif op == "ApplyResult.__init__":
        a = [It(w) if r.random() < .95 else I.known(w), thing(w), thing(w)]
    elif op == "MapResult.__init__":
        size = r.choice([0, 1, 2, 3, 4, 7, 8, 9, 12, True]) if r.random() < .95 else unlike(w, It, int)
        a = [thing(w), r.choice([1, 2, 3, 4, 5, 20, True, 0, -1, False]) if r.random() < .95 else unlike(w, It, float), size, thing(w), thing(w)]
    elif op == "IMapIterator.__init__":
        a = [It(w) if r.random() < .95 else I.known(w)]
    elif op == "MapResult._set":
        a = [r.choice([0, 0, 1, 1, 2, 3, True, -1, -2, 9]), pair(w)]
        # an object as the results of a piece is a limit of the entry; an object as the pair gives such ones
        while isinstance(a[1], P.Obj) or isinstance(a[1], (tuple, list)) and len(a[1]) == 2 and isinstance(a[1][1], (P.Obj, dict, bytes, bytearray)):
            a[1] = pair(w)
    elif name == "_set":
        a = [r.choice([index, index, 0, 1, 2, 3, 4, 7]) if r.random() < .96 else some(w), pair(w)]
    elif name == "_set_length":
        a = [r.choice([index, index, 0, 1, 5]) if r.random() < .95 else some(w)]
    REFS.append(waiting)
    given, left = [val(x) for x in a], [None if x is None else [val(x[0])] for x in short]
    names = ["self." + n for n in state]
    attrs = [["object 0", holds(waiting)], ["the next object", {"i": 1}], ["job_counter", val(m.job_counter)], ["self.__class__.__name__", cls]]
    attrs += [["self." + n, val(v)] for n, v in vars(e).items() if n not in ("ready", "wait")]
    new = {"_index": lambda w: w.rng.randrange(4), "_length": lambda w: w.rng.choice([None, 0, 1, 2]), "_success": X.truth, "_number_left": lambda w: w.rng.randrange(3), "_callback": lambda w: w.rng.choice([None, It(w)]), "_job": lambda w: w.rng.randrange(9),
           "_value": lambda w: [None] * w.rng.randrange(4) if cls == "MapResult" else error(w)}
    w.sets = [(e, "self.", [lambda w: (lambda k: (k, new[k](w)))(w.rng.choice([k for k in new if k in vars(e)] or ["_job"]))])]
    attrs += w.more
    w.more = []
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = .2
    missing = None
    asked = w.call

    def find():
        x = vars(e).get("_unsorted")
        if type(x) is dict and not any(x is y for y in REFS):
            REFS.append(x)

    def calls(*z, **k):
        find()
        return asked(*z, **k)
    w.call = calls
    sys.set_int_max_str_digits(4300)
    try:
        x = f(*a, **kw)
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        sys.set_int_max_str_digits(0)
        if type(y) is KeyError and y.args and not hasattr(y, "known"):
            missing = [val(y.args[0])]
        res = ["exc", [k.__name__ for k in type(y).__mro__], "" if missing else val(str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    find()
    after = [[val(vars(e)[n[5:]])] if n[5:] in vars(e) else None for n in names] + [[holds(x)] for x in REFS] + [missing]
    return {"mod": "textlibs", "fn": "mp.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": [*names, *("object %d" % i for i in range(len(REFS))), "the missing key"], "_py": [res, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
