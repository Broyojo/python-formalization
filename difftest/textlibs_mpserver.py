"""Differential test of Lib/multiprocessing/managers.py: Server, BaseManager, the proxies and the managers of shared memory.

    python3 difftest/textlibs_mpserver.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_cpprocess.py. process, threading, connection, util, sys, os, the listener and the registry are objects that write down what is asked of them: no server and no thread is started, no connection is
opened, no key is computed and no shared memory is made. A call that is made while an exception is handled has this exception in the log.
"""

import multiprocessing
import multiprocessing.managers as M
import sys
import types

import common
import textlibs_cpprocess as C
from textlibs_cpprocess import Dict, Each, F, Lock, Mod, NS, Named, Num, Patch, T, Text, U, Word, X, boolish, flt, known, many, meth, r_, real, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
SRV, MGR, LOCALS = M.Server, M.BaseManager, M.ProcessLocalSet
before = U.val


def val(x):
    if type(x) is types.FunctionType and x.__module__ == M.__name__:
        held = dict(zip(x.__code__.co_freevars, [c.cell_contents for c in x.__closure__ or ()]))
        if x.__code__.co_name == "temp":
            return [{"m": "temp"}, val(held["typeid"]), val(held["proxytype"])] if x.__name__ == held["typeid"] else {"m": "a temp with another name"}
        if x.__code__.co_name == "<lambda>" and x.__code__.co_names == ("clear",):
            return {"m": "lambda obj: obj.clear()"}
    return before(x)


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = val


def goes(self):
    """The members of an object are asked for one after the other."""
    def it(w):
        i = C.It(w)
        i.__dict__["members"] = [some] * w.rng.choice([0, 1, 2, 2, 2, 3, 4, 5])
        return i
    return self.w.call("iter", (self,), {}, it, [TypeError])


U.ERR = (*U.ERR, M.ProcessError, AssertionError, IndexError)
X.__iter__, X.__len__ = goes, None        # list() would ask an object for its length: a limit of the frame


def fails(w, name, args, e):
    """The call raises e."""
    w.log.append([name, [val(a) for a in args], []])
    e.known = True
    w.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], []])
    raise e


def has(self, k):
    d, n = self.__dict__, repr(val(k))
    if n not in d["real"] and n not in d["gone"]:
        if d["w"].rng.random() < d["odds"]:
            d["real"][n] = d["item"](d["w"])
        else:
            d["gone"].add(n)
    return n in d["real"]


class Store(X):
    """A dict that is asked for everything: what it answers is what a dict with these entries answers. Whether a key is in it is drawn when it is asked for the first time."""

    def __init__(self, w, item=some, odds=.6, gives={}):
        super().__init__(w, gives)
        self.__dict__.update(item=item, odds=odds, real={}, gone=set())

    def __getitem__(self, k):
        if not has(self, k):
            fails(self.w, "[]", (self, k), KeyError(k if type(k) in (str, type(None)) or type(k) is int and abs(k) < 10 ** 4000 else "k"))
        return self.w.call("[]", (self, k), {}, lambda w: self.__dict__["real"][repr(val(k))], [TypeError])

    def __setitem__(self, k, v):
        self.w.call("[]=", (self, k, v), {}, None, [TypeError])
        self.__dict__["real"][repr(val(k))] = v

    def __delitem__(self, k):
        if not has(self, k):
            fails(self.w, "del []", (self, k), KeyError(k if type(k) in (str, type(None)) or type(k) is int and abs(k) < 10 ** 4000 else "k"))
        self.w.call("del []", (self, k), {}, None, [TypeError])
        n = repr(val(k))
        del self.__dict__["real"][n]
        self.__dict__["gone"].add(n)

    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, r_(*[lambda w: has(self, k)] * 9, boolish), [TypeError])
    __len__ = lambda self: self.w.call("len", (self,), {}, lambda w: w.rng.randrange(5), [TypeError])


class Table(Named):
    """listener_client"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, pair, [KeyError])


class Count(Num):
    """A number of references that is no int"""
    __isub__ = lambda self, o: self.w.call("-=", (self, o), {}, count)
    __iadd__ = lambda self, o: self.w.call("+=", (self, o), {}, count)
    __eq__ = lambda self, o: self.w.call("==", (self, o), {}, boolish)
    __hash__ = object.__hash__
    __format__ = lambda self, spec: self.w.call("format", (self, spec) if spec else (self,), {}, r_("7", "é", "7"))


class Now(X):
    """sys.stdout"""
    __ne__ = lambda self, o: self.w.call("!=", (self, o), {}, boolish, [TypeError])


class Then(X):
    """sys.__stdout__; it is asked only when there is no object on the left."""
    __ne__ = lambda self, o: self.w.call("!=", (o, self), {}, boolish, [TypeError])


for c in (Store, Count, Now, Then):
    c.__name__ = c.__qualname__ = "AnObject"
pair = r_(*[lambda w: (X(w), X(w))] * 12, None, (1,), (1, 2, 3), lambda w: known([X(w), X(w)]), 5)
count = r_(0, 1, 1, 1, 2, 2, 3, True, -1, 10 ** 30, Count, Count)
IDS = ["a1", "a1", "a1", "b2", "0", "ff"]
ident = r_(*IDS * 3, None, 5, "zz", Text("a1"), "", "é", X)
NAMES = ["create", "append", "__str__", "__repr__", "#GETVALUE", "dummy", "append", "create", "pop"]
name = r_(*NAMES * 3, None, 5, "nope", Text("append"), "", "é", (1,), (), ("append", 2), b"append")
names = r_(*[lambda w: known(w.rng.sample(NAMES, w.rng.randrange(1, 9)))] * 6, *[lambda w: tuple(w.rng.sample(NAMES, 4))] * 3, *[lambda w: Store(w, some, .7)] * 4, None, 5, "append", ())
listed = lambda w: many(r_("append", "pop", "é", None, X), None, 5, "ab", b"ab", (), Text("ab"))(w)
typeids = r_(None, None, *[lambda w: Store(w, some, .5, {"get": meth(r_(None, None, "Iterator", "Iterator", X, ""))})] * 3, lambda w: X(w), 5, "", *[lambda w: known(w.rng.choice([{}, {"append": "Iterator"}, {"append": None, "pop": "x"}, {"é": some(w), "append": ""}]))] * 3)
entry = r_(*[lambda w: (thing(w), names(w), typeids(w))] * 20, (1,), None, (1, 2, 3, 4), lambda w: known([thing(w), names(w), typeids(w)]), X)
thing = r_(*[lambda w: X(w, {})] * 8, None, 5, "text", (1, 2), lambda w: known([1]))
kwds = r_(*[lambda w: known({})] * 6, *[lambda w: known({"k": some(w)})] * 3, lambda w: known({"a": 1, "é": X(w)}), None, 5, "ab", (), lambda w: known({5: 1}))
args_ = many(some)
request = r_(*[lambda w: (ident(w), name(w), args_(w), kwds(w))] * 30, None, 5, (1, 2, 3), lambda w: known([ident(w), name(w), args_(w), kwds(w)]), lambda w: Each(w, r_("a1", "append", None, (), 5)), "abcd")
IDLE = [OSError, EOFError, RuntimeError, AttributeError, KeyError, KeyboardInterrupt, SystemExit]
conn = lambda w: X(w, {"recv": meth(request, [EOFError, EOFError, OSError, AttributeError, KeyboardInterrupt]), "send": meth(some, [OSError, ValueError, TypeError, KeyboardInterrupt]), "close": meth(None, [OSError])})
event = lambda w: X(w, {"is_set": meth(r_(False, False, False, True, boolish), [RuntimeError]), "wait": meth(boolish, [KeyboardInterrupt, SystemExit, RuntimeError]), "set": meth(None, [RuntimeError])})
thread = lambda w: X(w, {"start": meth(None, [RuntimeError, OSError]), "name": r_("Thread-1", Text("t"), None, X)})
plan = r_(*[lambda w: (r_(None, None, *[lambda w: X(w)] * 3, 5)(w), r_(None, *[listed] * 3)(w), r_(None, None, None, lambda w: known({"pop": "Iterator", "é": 5}), lambda w: known({"k": X(w)}), lambda w: known({}), lambda w: Each(w, some), 5, (1,), "ab")(w), some(w))] * 20,
          None, (1, 2, 3), lambda w: known([X(w), None, None, None]))
ME = {"registry": lambda w: Store(w, plan, .95), "listener": lambda w: X(w, {"accept": meth(some, [OSError, OSError, KeyboardInterrupt, ValueError, StopIteration]), "address": some}), "id_to_obj": lambda w: Store(w, entry, .8), "id_to_local_proxy_obj": lambda w: Store(w, entry, .4),
      "id_to_refcount": lambda w: Store(w, count, .7, {"keys": meth(idents)}), "mutex": r_(*[Lock] * 30, None), "stop_event": event, "public": r_(*[lambda w: known(list(SRV.public))] * 4, names), "authkey": some, "address": some,
      "fallback_mapping": lambda w: Store(w, lambda w: X(w), .8), "_handle_request": meth(None, [SystemExit, SystemExit, KeyboardInterrupt, RuntimeError]), "create": meth(r_(*[lambda w: ("b2", ("append",))] * 9, pair, X), [ValueError, TypeError, AttributeError]),
      "incref": meth(None, [KeyError]), "serve_client": meth(some, [SystemExit, RuntimeError])}
idents = r_(*[lambda w: known(w.rng.sample(["0", "a1", "b2", "ff", "10", "é", "A"], w.rng.randrange(6)))] * 5, *[lambda w: Each(w, lambda w: w.rng.choice(["0", "a1", "b2", "", "a1"]))] * 5, (), None, 5, "ba")
me = lambda w, gives={}: X(w, {**ME, **{n: meth(some, [RuntimeError, AttributeError]) for n in ("shutdown", "dummy", "debug_info")}})
BUILTIN = {"isinstance": isinstance, "type": type, "callable": callable}


def out(w, **more):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w

    def fn(n, give=some, exc=(OSError,)):
        f = w.fn(n, give, list(exc))
        f.__name__ = n
        return f

    def leave(*a):
        w.log.append(["sys.exit", [val(x) for x in a], [] if sys.exception() is None else [["sys.exception()", val(sys.exception())]]])
        e = SystemExit(*a)
        e.known = True
        w.script.append(["exc", [["SystemExit", "BaseException", "object"], str(e)], []])
        raise e
    asked = lambda n, *make: lambda v, *a: w.call(n, (v, *a), {}, *make) if isinstance(v, U.P.Obj) else BUILTIN[n](v, *a)
    system = Mod(w, "sys", {"stdout": r_(Now, Now, Now, None, "x"), "__stdout__": r_(Then, Then, Then, None, "x"), "__stderr__": some})
    system.__dict__["held"] = {"exit": leave}
    state = fn("State", lambda w: X(w))
    state.INITIAL, state.STARTED, state.SHUTDOWN = 0, 1, 2
    return Patch((M, "isinstance", asked("isinstance", r_(True, True, True, False, X))), (M, "type", asked("type", X)), (M, "getattr", lambda o, n, *d: getattr(o, n, *d) if d else super(T.World, w).call("getattr", (o, n), {}, lambda w: X(w), [AttributeError, AttributeError, RuntimeError]) if isinstance(n, (str, U.P.Obj)) else getattr(o, n)),
                 (M, "sys", system), (M, "process", NS(AuthenticationString=fn("process.AuthenticationString"), current_process=fn("process.current_process", lambda w: X(w)))), (M, "callable", asked("callable", r_(True, True, True, False, X))), (M, "State", state), (M, "Server", fn("Server")), (M, "get_context", fn("get_context")),
                 (M, "dispatch", fn("dispatch", r_(pair, pair, some), [OSError, EOFError, ValueError])), (M, "signal", NS(signal=fn("signal.signal", some, [ValueError]), SIGINT=Named(w, "signal.SIGINT"), SIG_IGN=Named(w, "signal.SIG_IGN"))),
                 (M, "BaseProxy", Named(w, "BaseProxy", {"_address_to_local": lambda w: Store(w)})), (M, "AutoProxy", Named(w, "AutoProxy", {"_exposed_": listed, "_method_to_typeid_": method_types})), (M, "listener_client", Table(w, "listener_client")),
                 (M, "threading", NS(Lock=fn("threading.Lock"), Event=fn("threading.Event"), Thread=fn("threading.Thread", thread), current_thread=fn("threading.current_thread", thread))), (M, "util", NS(debug=fn("util.debug"), info=fn("util.info"), Finalize=fn("util.Finalize"), register_after_fork=fn("util.register_after_fork"))),
                 (M, "connection", NS(Pipe=fn("connection.Pipe", r_(*[lambda w: (conn(w), conn(w))] * 12, None, (1,), (1, 2, 3))), deliver_challenge=fn("connection.deliver_challenge", None, [OSError, EOFError, multiprocessing.AuthenticationError]), answer_challenge=fn("connection.answer_challenge", None, [OSError, multiprocessing.AuthenticationError]))),
                 (M, "format_exc", fn("format_exc", r_("Traceback\n", "é"), [RuntimeError])), (M, "Token", fn("Token")), (M, "public_methods", fn("public_methods", listed, [AttributeError])), (M, "id", fn("id", r_(161, 178, 255, 0, 2 ** 47 + 10, 161))),
                 (M, "set", lambda x: w.call("set", (tuple([y for y in x]),), {}, some, [TypeError])), (C.builtins, "__import__", importing(w)), *more.get("own", ()))


def importing(w):
    real_ = C.builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if n != "traceback" or not g or g.get("__name__") != M.__name__:
            return real_(n, g, l, names, level)
        w.call("import", (n,), {}, None, [ImportError])
        return NS(print_exc=lambda: w.call("traceback.print_exc", (), {}, None, [OSError]))
    return f


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    F.op(name, f, *fixed, **{"self_": me, "outside": out, "bad": bad, "weight": weight, **k})


key = r_(b"key", b"", *[lambda w: X(w)] * 3, "key", None, 5, (1,), lambda w: known([b"a"]), real)
serial = r_("pickle", "pickle", "xmlrpclib", None, 5)
fun("serverInit", SRV.__init__, some, some, key, serial, weight=3)
fun("serveForever", SRV.serve_forever, weight=4, bad=(0, .05, .1))
fun("accepter", SRV.accepter, weight=2, bad=(.2, .3))
fun("handleInner", SRV._handle_request, lambda w: X(w, {"recv": meth(r_(*[lambda w: (some(w), name(w), args_(w), kwds(w))] * 30, None, (1, 2, 3), 5, lambda w: Each(w, r_("dummy", "append", None, (), 5))), [EOFError, OSError, KeyboardInterrupt]), "send": meth(some, [OSError, ValueError, KeyboardInterrupt])}), weight=8, bad=(0, 0, .03, .1, .3))
fun("handleOuter", SRV.handle_request, conn, weight=2, bad=(0, .1, .4))
fun("serveClient", SRV.serve_client, conn, weight=16, bad=(0, 0, .02, .05, .15))
fun("fallbackValue", SRV.fallback_getvalue, some, some, some)
fun("fallbackStr", SRV.fallback_str, some, some, r_(some, thing, real, lambda w: known({"a": 1})), weight=2)
fun("fallbackRepr", SRV.fallback_repr, some, some, r_(some, thing, real, lambda w: known({"a": 1})), weight=2)
fun("dummyS", SRV.dummy, some)
fun("debugInfo", SRV.debug_info, some, weight=5)
fun("numberOfObjects", SRV.number_of_objects, some)
fun("shutdownS", SRV.shutdown, conn, weight=2, bad=(0, 0, .2, .4))
fun("createS", lambda o, c, t, a, k: SRV.create(o, c, t, *a, **k), some, r_("list", "dict", X, None), lambda w: tuple(some(w) for _ in range(w.rng.choice([1, 1, 1, 0, 2]))), lambda w: known(w.rng.choice([{}, {}, {}, {"typeid": 1}, {"k": some(w), "self": 2}])), weight=8)
fun("getMethods", SRV.get_methods, some, lambda w: X(w, {"id": ident}), weight=2)
fun("acceptConnection", SRV.accept_connection, conn, some)
fun("increfS", SRV.incref, some, ident, weight=5)
fun("decrefS", SRV.decref, some, ident, weight=8)



class Cls(X):
    """A class whose __dict__ is asked for by the module"""

    def __getattribute__(self, n):
        if str.__str__(n) == "__dict__" and sys._getframe(1).f_globals.get("__name__") == M.__name__:
            return self.w.call("getattr", (self, "__dict__"), {}, lambda w: known({k: 5 for k in w.rng.sample(["_registry", "x", "y"], w.rng.randrange(4))}) if w.rng.random() < .8 else Store(w), [AttributeError])
        return super().__getattribute__(n)


Cls.__name__ = Cls.__qualname__ = "AnObject"
method_types = r_(None, lambda w: known({}), *[lambda w: known({"__iter__": "Iterator", "é": "list"})] * 5, lambda w: known({5: "a"}), lambda w: known({"a": w.rng.choice([None, 5, (1,), (), (1, 2), b"a", some(w)])}), lambda w: X(w, {"items": meth(many(r_(("a", "b"), ("a", "b"), ("a", "b", "c"), (X(w), "b"), None), None, 5))}), 5, "")
numbers = r_(*[lambda w: (1,)] * 6, (1, 2), (3, 1, 2), (), lambda w: known([1, 2]), lambda w: Each(w, r_(1, 2, X, "a")), None, 5, "ab", lambda w: (1, X(w)))
running = lambda w: X(w, {"_identity": numbers, "start": meth(None, [OSError]), "join": meth(None, [ValueError]), "is_alive": meth(r_(True, True, False, X), [ValueError]), "terminate": meth(None, [OSError]), "kill": meth(None, [OSError])})
client = meth(conn, [OSError, ConnectionRefusedError])
MINE = {"_state": lambda w: X(w, {"value": r_(0, 0, 0, 0, 1, 1, 1, 2, 5, None, True, "x", X)}), "_process": r_(None, *[running] * 9), "_ctx": lambda w: X(w, {"Process": meth(running, [OSError])}), "_Client": client, "_registry": lambda w: Store(w, some, 1, {"copy": meth(lambda w: Store(w))}),
        "start": meth(None, [RuntimeError]), "shutdown": meth(some, [RuntimeError]), "_create": meth(r_(*[lambda w: (X(w), some(w))] * 9, pair, X), [AssertionError, OSError]), "_Server": meth(lambda w: X(w, {"serve_forever": meth(None, [SystemExit, SystemExit, RuntimeError])}), [OSError])}
mgr = lambda w, gives={}: X(w, MINE)
words = lambda w: known(w.rng.choice([{}, {}, {}, {"typeid": 1}, {"k": some(w), "self": 2}]))
more = lambda w: tuple(some(w) for _ in range(w.rng.choice([1, 1, 1, 0, 2])))
# start() refuses a tuple before _run_server() gets it: a limit of the frame.
starter_ = r_(None, None, *[lambda w: X(w)] * 5, 5, "a")
starter = r_(None, None, *[lambda w: X(w)] * 5, 5, "a", (1,))
cx = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": mgr, **k})


def init(o, *a, **k):
    if len(a) > 4:
        a, k = a[:4], {"shutdown_timeout": a[4]}
    return MGR.__init__(o, *a, **k)


def temp(o, typeid, proxytype, a, k):
    class Holder:
        _registry = {}
    MGR.register.__func__(Holder, typeid, None, proxytype, ("x",), {"a": "b"})
    return Holder.__dict__[typeid](o, *a, **k)


def clear(o):
    seen = []
    with Patch((M, "util", NS(register_after_fork=lambda s, f: seen.append(f)))):
        LOCALS.__init__(o)
    return seen[0](o)


some5 = ("address", "authkey", "serializer", "ctx", "shutdown_timeout")
cx("mgrInit", init, left=some5, some={**{n: some for n in some5}, "authkey": r_(None, b"k", b"k", X), "serializer": serial, "ctx": r_(None, X, X, 0)}, weight=3)
cx("getServer", MGR.get_server, weight=2)
cx("connectM", MGR.connect, weight=2)
cx("startM", MGR.start, left=("initializer", "initargs"), some={"initializer": starter, "initargs": args_}, weight=6)
cx("runServer", MGR._run_server.__func__, some, some, some, some, conn, left=("initializer", "initargs"), some={"initializer": starter_, "initargs": args_}, weight=4)
cx("createM", lambda o, t, a, k: MGR._create(o, t, *a, **k), some, more, words, weight=4)
cx("joinMgr", MGR.join, left=("timeout",), some={"timeout": r_(None, 5, 0, real)}, weight=2)
cx("infoMgr", MGR._debug_info, bad=(0, 0, .1, .3))
cx("numberMgr", MGR._number_of_objects, bad=(0, 0, .1, .3))
cx("enterMgr", MGR.__enter__, weight=3)
cx("exitMgr", MGR.__exit__, some, some, some)
cx("finalizeM", MGR._finalize_manager, some, some, lambda w: X(w), client, some, self_=lambda w, gives={}: running(w), weight=6, bad=(0, 0, .03, .1, .3))
cx("addressP", MGR.address.fget)
name5 = ("callable", "proxytype", "exposed", "method_to_typeid", "create_method")
proxy = lambda w: X(w, {"_exposed_": listed, "_method_to_typeid_": method_types})
cx("registerM", MGR.register.__func__, r_("list", "Queue", "é", None, 5, X, "list"), self_=lambda w, gives={}: Cls(w, MINE), left=name5, some={"callable": starter, "proxytype": r_(None, proxy, proxy, 5), "exposed": r_(None, (), ("a", "b"), lambda w: known(["a"]), X), "method_to_typeid": method_types, "create_method": boolish}, weight=8)
cx("tempF", temp, r_("list", "Queue"), r_(X, X, X, 5), more, words, weight=4)
cx("localSetInit", LOCALS.__init__)
cx("clearL", clear, self_=lambda w, gives={}: X(w, {"clear": meth(some)}))
cx("localSetReduce", LOCALS.__reduce__)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)

if __name__ == "__main__":
    common.main(T.gen_case, U.run_python)
