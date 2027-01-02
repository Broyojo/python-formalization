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
    if type(x) is slice:
        return [{"m": "slice"}, val(x.start), val(x.stop), val(x.step)]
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


U.ERR = (*U.ERR, OverflowError, M.ProcessError, AssertionError, IndexError)
X.__iter__ = goes
X.__len__ = C.Each.__len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 5), [TypeError, TypeError, ValueError, OverflowError, StopIteration])   # list(x) and f(a, *x) ask it behind iter(x)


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
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, r_(*[lambda w: (X(w, {}, lambda w: X(w, {"address": some})), X(w, {}, conn))] * 4, pair), [KeyError])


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
thread = lambda w: X(w, {"start": meth(None, [RuntimeError, OSError]), "name": r_("Thread-1", "MainThread", Text("t"), None, X)})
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
    server, base = fn("Server"), NS(__init__=fn("BaseManager.__init__", None, [ValueError]))
    server.__init__, server.create, server.shutdown = fn("Server.__init__", None, [TypeError, OSError]), fn("Server.create"), fn("Server.shutdown")
    files = Mod(w, "os", {"name": r_("posix", "posix", "posix", "nt", some)})
    files.__dict__["held"] = {"fsdecode": fn("os.fsdecode", r_("@abc", "x"))}
    state = fn("State", lambda w: X(w))
    state.INITIAL, state.STARTED, state.SHUTDOWN = 0, 1, 2
    return Patch((M, "isinstance", asked("isinstance", r_(True, True, True, False, X))), (M, "type", lambda v, *a: w.call("type", (v, *a), {}, lambda w: X(w, {}), [TypeError]) if a else asked("type", lambda w: X(w, {"__name__": r_("Manager", "Manager", "ListProxy", "é", some)}))(v)), (M, "getattr", lambda o, n, *d: getattr(o, n, *d) if d else super(T.World, w).call("getattr", (o, n), {}, lambda w: X(w), [AttributeError, AttributeError, RuntimeError]) if isinstance(n, (str, U.P.Obj)) else getattr(o, n)),
                 (M, "sys", system), (M, "process", NS(AuthenticationString=fn("process.AuthenticationString"), current_process=fn("process.current_process", lambda w: X(w, {"_manager_server": r_(None, *[lambda w: X(w, {"address": r_("h", "h", X), "id_to_obj": lambda w: Store(w, entry, .8), "id_to_local_proxy_obj": lambda w: Store(w, entry, .4)})] * 4), "_inheriting": boolish, "name": r_("P-1", "MainProcess", None, X), "authkey": some})))), (M, "callable", asked("callable", r_(True, True, True, False, X))), (M, "State", state), (M, "Server", server), (M, "BaseManager", base), (M, "os", files), (M, "getpid", fn("getpid", r_(7, 4242, 1))), (M, "_SharedMemoryTracker", fn("_SharedMemoryTracker", lambda w: X(w))),
                 (M, "shared_memory", NS(SharedMemory=fn("shared_memory.SharedMemory", block, [OSError, ValueError]), ShareableList=fn("shared_memory.ShareableList", lambda w: X(w, {"shm": block}), [TypeError]))), (M, "time", NS(monotonic=fn("time.monotonic", r_(1.0, 2.5, 100.25, 3, 7, X, real)))), (M, "array", NS(array=fn("array.array", some, [TypeError]))),
                 (M, "object", NS(__getattribute__=fn("object.__getattribute__", some, [AttributeError]), __setattr__=fn("object.__setattr__", None), __delattr__=fn("object.__delattr__", None, [AttributeError]))), (M, "get_context", fn("get_context")),
                 (M, "dispatch", fn("dispatch", r_(pair, pair, some), [OSError, EOFError, ValueError])), (M, "signal", NS(signal=fn("signal.signal", some, [ValueError]), SIGINT=Named(w, "signal.SIGINT"), SIG_IGN=Named(w, "signal.SIG_IGN"))),
                 (M, "BaseProxy", Named(w, "BaseProxy", {"_address_to_local": lambda w: Store(w, some, .5, {"get": meth(r_(None, None, *[lambda w: (X(w), X(w))] * 6, pair, (1,), 5, X))}), "_mutex": Lock, "_next_serial": r_(1, 2, 7, count)})), (M, "AutoProxy", Named(w, "AutoProxy", {"_exposed_": listed, "_method_to_typeid_": method_types})), (M, "RebuildProxy", Named(w, "RebuildProxy")), (M, "ProcessLocalSet", fn("ProcessLocalSet")), (M, "convert_to_error", fn("convert_to_error", r_(ValueError("x"), RuntimeError("é"), KeyError(), X))),
                 (M, "get_spawning_popen", fn("get_spawning_popen", r_(None, X))), (M, "exec", fn("exec", None, [SyntaxError])), (M, "MakeProxyType", fn("MakeProxyType", lambda w: X(w))), (M, "listener_client", Table(w, "listener_client")),
                 (M, "threading", NS(Lock=fn("threading.Lock"), Event=fn("threading.Event"), Thread=fn("threading.Thread", thread), current_thread=fn("threading.current_thread", thread))), (M, "util", NS(debug=fn("util.debug"), info=fn("util.info"), ForkAwareLocal=fn("util.ForkAwareLocal"), Finalize=fn("util.Finalize"), register_after_fork=fn("util.register_after_fork"))),
                 (M, "connection", NS(Pipe=fn("connection.Pipe", r_(*[lambda w: (conn(w), conn(w))] * 12, None, (1,), (1, 2, 3))), deliver_challenge=fn("connection.deliver_challenge", None, [OSError, EOFError, multiprocessing.AuthenticationError]), answer_challenge=fn("connection.answer_challenge", None, [OSError, multiprocessing.AuthenticationError]))),
                 (M, "format_exc", fn("format_exc", r_("Traceback\n", "é"), [RuntimeError])), (M, "Token", fn("Token")), (M, "public_methods", fn("public_methods", listed, [AttributeError])), (M, "id", fn("id", r_(161, 178, 255, 0, 2 ** 47 + 10, 161))),
                 (M, "set", lambda x: w.call("set", (tuple([y for y in x]),), {}, some, [TypeError])), (C.builtins, "__import__", importing(w)), *more.get("own", ()))


block = lambda w: X(w, {"name": r_("psm_1", some), "close": meth(None, [OSError]), "unlink": meth(None, [OSError])})


def importing(w):
    real_ = C.builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if n == "" and level == 1 and tuple(names) == ("resource_tracker",):
            w.call("import", ("resource_tracker",), {}, None, [ImportError])
            return NS(resource_tracker=NS(ensure_running=w.fn("resource_tracker.ensure_running", None, [OSError])))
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
    more, held = (), None

    def __getattribute__(self, n):
        if str.__str__(n) in ("__dict__", *type(self).more) and sys._getframe(1).f_globals.get("__name__") == M.__name__:
            if str.__str__(n) != "__dict__":
                return self.w.call("getattr", (self, n), {}, lambda w: X(w, {"__name__": type_name}), [AttributeError])
            return self.w.call("getattr", (self, "__dict__"), {}, type(self).held or (lambda w: known({k: 5 for k in w.rng.sample(["_registry", "x", "y"], w.rng.randrange(4))}) if w.rng.random() < .8 else Store(w)), [AttributeError])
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
begin = lambda w, gives={}: X(w, {**MINE, "_state": lambda w: X(w, {"value": r_(*[0] * 9, 1, 2, 5, X)}), "_process": running})
cx("startM", MGR.start, left=("initializer", "initargs"), some={"initializer": starter, "initargs": args_}, weight=6, self_=begin)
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


X.__delattr__ = lambda self, n: self.w.call("delattr", (self, n), {}, None, [AttributeError])


def made(w, x):
    """A dict that the function made when there were w.early calls"""
    if type(x) is tuple:
        for y in x:
            made(w, y)
    elif type(x) is dict and id(x) not in U.NEW and id(x) not in w.mine:
        U.NEW[id(x)] = w.early, 0, x


class World(U.World):
    early = None

    def call(self, name, args=(), kw={}, give=None, exc=None):
        if self.early is not None and name in ("()", "exec", "type"):
            made(self, tuple(args))
        return super().call(name, args, kw, give, exc)


U.World = World


class Memo(Store):
    """The dict _cache of MakeProxyType: dic is made when a type is not in it."""

    def __getitem__(self, k):
        try:
            return super().__getitem__(k)
        finally:
            self.w.early = len(self.w.log)


class Default(Memo):
    """The dict that the parameter _cache has when it is left out"""


class Addr(X):
    """An address on the right side: it is asked only when there is no object on the left."""
    __eq__ = lambda self, o: self.w.call("==", (o, self), {}, boolish)
    __hash__ = object.__hash__


Addr.__name__ = Addr.__qualname__ = "AnObject"
T.VALUES[Default] = lambda x: {"m": "_cache"}
MAKE = M.MakeProxyType


def make_type(*a, **k):
    MAKE.__defaults__ = (Default(C.LAST[0], some, .3),)
    try:
        return MAKE(*a, **k)
    finally:
        MAKE.__defaults__ = ({},)


PROXY, REBUILD = M.BaseProxy, M.RebuildProxy


def reduce_(o):
    w = C.LAST[0]
    w.early = len(w.log)
    r = PROXY.__reduce__(o)
    made(w, r)
    return r


def rebuild(f, token, serializer, k):
    v = REBUILD(f, token, serializer, k)
    return v, k


def via(meth_, o, a, k):
    """A call of the method that MakeProxyType makes, with the real exec() and type()"""
    w = C.LAST[0]
    w.early = len(w.log)
    return TYPES[meth_](o, *a, **k)


METHODS = ("append", "__getitem__", "pop", "é", "keys")
TYPES = {n: getattr(M.MakeProxyType("Made", METHODS, {}), n) for n in METHODS}
token = lambda w: X(w, {"address": some, "id": ident, "typeid": r_("list", "dict", some, (1,), (), (1, 2), real)})
tls = lambda w: X(w, {"connection": wire})
answer = r_(*[lambda w: ("#RETURN", some(w))] * 6, *[lambda w: ("#PROXY", (listed(w), token(w)))] * 6, *[lambda w: ("#ERROR", some(w)), lambda w: ("#TRACEBACK", "t"), lambda w: ("#PROXY", some(w)), lambda w: known(["#RETURN", 1])] * 2, None, (1, 2, 3), (1,), lambda w: Each(w, r_("#RETURN", 5)), lambda w: (X(w), 5))
wire = lambda w: X(w, {"recv": meth(answer, [EOFError, OSError]), "send": meth(None, [OSError, TypeError]), "close": meth(None, [OSError])})
pack = r_(*[lambda w: (some(w), None, some(w), r_(*[lambda w: X(w)] * 6, None)(w))] * 8, lambda w: known([1, X(w)]), (), None, 5, X)
owner = lambda w: X(w, {"_registry": lambda w: Store(w, pack, .95), "_state": r_(None, X), "_authkey": some})
HIS = {"_tls": tls, "_Client": client, "_callmethod": meth(some, [RuntimeError, EOFError, KeyError, KeyboardInterrupt]), "_token": token, "_manager": r_(None, *[owner] * 5), "_owned_by_manager": r_(True, False, False, boolish), "_all_serials": lambda w: X(w, {"add": meth(None), "discard": meth(None)}),
       "_incref": meth(None, [OSError, EOFError, KeyboardInterrupt]), "_connect": meth(None, [OSError]), "_isauto": boolish, "_getvalue": meth(some, [RuntimeError])}
prox = lambda w, gives={}: X(w, HIS)
px = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": prox, **k})
free = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": None, **k})


flag = r_(True, True, True, False, None, 0, "x", X)
four = ("manager", "authkey", "exposed", "incref", "manager_owned")
some4 = {"manager": r_(None, owner, owner, 5), "authkey": r_(None, None, b"k", X), "exposed": r_(None, None, ("a", "b"), listed), "incref": flag, "manager_owned": flag}
px("proxyInit", PROXY.__init__, token, serial, left=four, some=some4, weight=6)
px("connectP", PROXY._connect, weight=2)
px("callMethodP", PROXY._callmethod, r_("append", "pop", None), left=("args", "kwds"), some={"args": args_, "kwds": kwds}, weight=8, bad=(0, 0, 0, .03, .1))
px("getValueP", PROXY._getvalue)
px("increfP", PROXY._incref, weight=3)
free("decrefP", PROXY._decref, token, some, some, r_(None, *[lambda w: X(w, {"value": r_(1, 1, 1, 0, 2, None, X, True)})] * 4), tls, lambda w: X(w, {"discard": meth(None, [TypeError])}), client, weight=5, bad=(0, 0, .05, .2))
px("afterForkP", PROXY._after_fork, weight=2, bad=(0, .3))
px("reduceP", reduce_, weight=3)
px("deepcopyP", PROXY.__deepcopy__, some)
px("reprP", PROXY.__repr__, weight=2)
px("strP", PROXY.__str__, weight=2, bad=(0, .3))
free("rebuildP", rebuild, some, lambda w: X(w, {"address": r_("h", "h", "x", Addr, None), "id": ident}), serial, lambda w: known({k: some(w) for k in w.rng.sample(["authkey", "exposed", "incref", "manager_owned", "é"], w.rng.randrange(5))}), weight=6)
free("typeMake", make_type, r_("AutoProxy[list]", "é", None, X), r_(*[lambda w: tuple(w.rng.sample(["append", "pop", "é", "__len__"], w.rng.randrange(5)))] * 4, listed, listed), left=("_cache",), some={"_cache": lambda w: Memo(w, some, .3)}, weight=5)
free("viaMethod", via, r_(*METHODS), prox, more, words)
free("autoP", M.AutoProxy, token, serial, left=four, some=some4, weight=6)
type_name = r_("Namespace", "Value", "é", None, X)
pairs = r_(*[lambda w: known({k: some(w) for k in w.rng.sample(["b", "a", "_hidden", "é", "", "__x", "z1"], w.rng.randrange(6))})] * 6, lambda w: X(w, {"items": meth(many(r_(("a", 1), lambda w: ("b", X(w)), ("_c", 1), lambda w: (X(w, {"startswith": meth(boolish)}), 1), (5, 5), (None, 1), ("a",), None), None, 5))}))


class Space(Cls):
    """An object of the class Namespace"""
    more, held = ("__class__",), pairs


class Fresh(Cls):
    """The same, before its attributes are set"""
    held = lambda w: X(w, {"update": meth(None, [TypeError])})


class Shared(X):
    """An object whose class is asked for by the module"""

    def __getattribute__(self, n):
        if str.__str__(n) == "__class__" and sys._getframe(1).f_globals.get("__name__") == M.__name__:
            return self.w.call("getattr", (self, n), {}, lambda w: X(w, {"__name__": type_name}), [AttributeError])
        return super().__getattribute__(n)


for c in (Space, Fresh, Shared):
    c.__name__ = c.__qualname__ = "AnObject"


def early(f):
    """The dict of the function is made before its first call of the outside."""
    def g(*a, **k):
        C.LAST[0].early = len(C.LAST[0].log)
        return f(*a, **k)
    return g


def named(names, cls):
    """The method, or property, of that name"""
    def f(n, o, *a):
        v = {**vars(M.AcquirerProxy), **vars(cls)}[names.get(n, n)] if cls is M.ConditionProxy else vars(cls)[names.get(n, n)]
        return (v.fget if isinstance(v, property) else v)(o, *a)
    return f


def one_of(*fs):
    return lambda *a, **k: C.LAST[0].rng.choice(fs)(*a, **k)


V, NAMES_ = M.Value, M.Namespace
fun("spaceInit", early(lambda o, k: NAMES_.__init__(o, **k)), words, self_=lambda w, gives={}: Fresh(w), weight=1)
fun("spaceRepr", NAMES_.__repr__, self_=lambda w, gives={}: Space(w), weight=5)
hold = lambda w, gives={}: X(w, {"_typecode": r_("i", "d", X, real), "_value": some, "__name__": type_name})
val_ = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": hold, **k})
val_("valueInit", V.__init__, some, some, left=("lock",), some={"lock": some})
val_("valueGet", one_of(V.get, V.value.fget))
val_("valueSet", one_of(V.set, V.value.fset), some)
val_("valueRepr", V.__repr__, weight=2)
free("arrayP", M.Array, some, some, left=("lock",), some={"lock": some})
for cls, names_, op in ((M.AcquirerProxy, ("release", "locked", "acquire"), "askP"), (M.ConditionProxy, ("notify_all",), "askP"), (M.EventProxy, ("is_set", "set", "clear"), "askP"), (M.BarrierProxy, ("abort", "reset"), "askP"), (M.ValueProxy, ("get",), "askP"), (M.BarrierProxy, ("parties", "n_waiting", "broken"), "readPx"),
                        (M.ListProxy, ("extend", "__imul__"), "inPlace"), (M.DictProxy, ("__ior__",), "inPlace"), (M.SetProxy, ("__ior__", "__iand__", "__ixor__", "__isub__"), "inPlace")):
    k_ = cls.__name__ + op
    free(k_, named({"acquire": "__enter__", "extend": "__iadd__"}, cls), r_(*names_), prox, *([some] if op == "inPlace" else []))
    F.OPS[op + "." + k_], F.WEIGHTS[op + "." + k_] = F.OPS.pop(k_), F.WEIGHTS.pop(k_)
free("sendP", lambda n, o, l: getattr(M.IteratorProxy, n)(o, *l), r_("__next__", "send", "throw", "close"), prox, more)
px("waitP", one_of(M.ConditionProxy.wait, M.EventProxy.wait, M.BarrierProxy.wait), left=("timeout",), some={"timeout": r_(None, 0, 5, 2.5, X)})
px("notifyP", M.ConditionProxy.notify, left=("n",), some={"n": r_(1, 2, 0, X)})
px("setVP", one_of(M.ValueProxy.set, M.ValueProxy.value.fset), some)
px("selfP", one_of(M.IteratorProxy.__iter__, M.PoolProxy.__enter__))
px("acquireP", M.AcquirerProxy.acquire, left=("blocking", "timeout"), some={"blocking": flag, "timeout": r_(None, 0, 5, 2.5, X)})
px("leaveP", M.AcquirerProxy.__exit__, some, some, some)
fun("leavePool", M.PoolProxy.__exit__, some, some, some, self_=lambda w, gives={}: X(w, {"terminate": meth(some, [OSError])}))
result = r_(False, False, None, 0, boolish, True, "x", X)
fun("waitForP", M.ConditionProxy.wait_for, lambda w: X(w, {}, result), left=("timeout",), some={"timeout": r_(None, 0, 1, 2.5, 0.5, 10, X, "a", real, True)}, self_=lambda w, gives={}: X(w, {"wait": meth(boolish, [KeyboardInterrupt])}), weight=8, bad=(0, 0, 0, .05))
key_ = r_("x", "value", "_id", "__class__", "", "é", Text("_y"), (), ("_",), None, 5, X)
px("spaceGet", M.NamespaceProxy.__getattr__, key_, weight=2)
px("spaceSet", M.NamespaceProxy.__setattr__, key_, some, weight=2)
px("spaceDel", M.NamespaceProxy.__delattr__, key_, weight=2)
R_, S_, SM = M._SharedMemoryTracker, M.SharedMemoryServer, M.SharedMemoryManager
blocks = lambda w: X(w, {"append": meth(None), "remove": meth(None, [ValueError])})
sliced = r_(*[lambda w: known(w.rng.sample(["psm_1", "psm_2", "wnsm_3"], w.rng.randrange(4)))] * 5, many(some))


class Blocks(X):
    """segment_names, of which a copy is asked for"""
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, sliced, [TypeError])


Blocks.__name__ = Blocks.__qualname__ = "AnObject"
tracker = lambda w, gives={}: Shared(w, {"shared_memory_context_name": r_("shm_1", some), "segment_names": r_(blocks, Blocks), "destroy_segment": meth(None, [OSError, ValueError]), "unlink": meth(None, [OSError]), "register_segment": meth(None, [OSError]), "__init__": meth(None, [TypeError])})
tr = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": tracker, **k})
tr("trackInit", R_.__init__, some, left=("segment_names",), some={"segment_names": r_(None, blocks, ("a",), some)})
tr("trackAdd", R_.register_segment, some)
tr("trackDrop", R_.destroy_segment, some, weight=2)
tr("trackAll", R_.unlink, self_=lambda w, gives={}: X(w, {"segment_names": Blocks, "destroy_segment": meth(None, [OSError, ValueError])}), weight=2)
tr("trackDel", R_.__del__)
tr("trackGet", R_.__getstate__)
tr("trackSet", R_.__setstate__, r_(*[lambda w: ("shm", known([]))] * 5, *[args_] * 5))
plan_ = r_(*[lambda w: (some(w), None, None, X(w, {}))] * 9, lambda w: known([1, X(w)]), (), None, 5, X)
shared = lambda w, gives={}: Shared(w, {**HIS, **MINE, "registry": lambda w: Store(w, plan_, .95), "shared_memory_context": tracker, "address": r_("/tmp/x", b"\0abc", ("h", 5), None, X), "_Client": meth(lambda w: Line(w), [OSError, ConnectionRefusedError])})
extra = lambda w: known(w.rng.choice([{}, {}, {"address": some(w)}, {"k": some(w), "typeid": 2}]))      # a keyword self is refused before the body
sh = lambda name, f, *a, **k: fun(name, f, *a, **{"self_": shared, **k})


class Line(Lock):
    """A connection in a with statement"""


Line.__name__ = Line.__qualname__ = "AnObject"
sh("sharedInit", lambda o, a, k: S_.__init__(o, *a, **k), more, extra, weight=2)
sh("sharedCreate", lambda o, c, t, a, k: S_.create(o, c, t, *a, **k), some, r_("list", None, X), more, lambda w: known({k: some(w) for k in w.rng.sample(["k", "shared_memory_context", "self", "typeid"], w.rng.randrange(4))}), weight=4)
sh("sharedShut", S_.shutdown, some)
sh("trackIt", S_.track_segment, some, some)
sh("releaseIt", S_.release_segment, some, some)
sh("listThem", S_.list_segments, some)
sh("sharedMgrInit", lambda o, a, k: SM.__init__(o, *a, **k), more, extra, weight=2)
sh("sharedMgrDel", SM.__del__)
sh("sharedServer", SM.get_server, weight=2)
sh("sharedBlock", SM.SharedMemory, r_(128, some), weight=3)
sh("sharedList", SM.ShareableList, r_((1, 2), some), weight=3)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)



def gen_case(r):
    c = T.gen_case(r)
    c["op"] = c["op"].split(".")[0]        # one function of the model for the classes that share a body
    return c


if __name__ == "__main__":
    common.main(gen_case, U.run_python)
