"""Differential test: Lib/logging/handlers.py against lean/PyLean/TextLibs/Lh. See steplib.py for how the functions run, and textlibs_logging.py for the expressions that are made calls of a step.

Here also: a comparison by <, >, <= and >=, so that the order of the two is that of the source; `X.__init__(...)` by the text of X; `l.sort()` and `l[:n]` of a list of the body; `x.upper()`; a dict of the source that is kept in an attribute; `dict(x)`.
No file, socket, connection or thread is made.

Usage: python3 difftest/textlibs_loghandlers.py --cases 20000 --seed 1
"""

import ast
import logging
import logging.handlers as H
import types

import common
import steplib as L
import textlibs_logging as G
from steplib import S, X, Mod, T, Ob, ob, obj, LEFT, Cfg

for n, b in [("socket.gaierror", "OSError"), ("io.UnsupportedOperation", "OSError"), ("queue.Empty", "Exception"), ("queue.Full", "Exception")]:
    L.xclass(n, b)
call, const = G.call, G.const
OPS = {ast.Lt: "<", ast.Gt: ">", ast.LtE: "<=", ast.GtE: ">="}


class Steps(G.Steps):
    def visit_FunctionDef(self, n):
        self.generic_visit(n)
        a = n.args
        if a.vararg:
            a.args, a.defaults = a.args + [ast.arg(a.vararg.arg)] + a.kwonlyargs, a.kw_defaults
            a.vararg, a.kwonlyargs, a.kw_defaults = None, [], []
        return n

    def visit_Compare(self, n):
        self.generic_visit(n)
        return call("_cmp", ast.Constant(OPS[type(n.ops[0])]), n.left, n.comparators[0]) if type(n.ops[0]) in OPS else n

    def visit_Assign(self, n):
        self.generic_visit(n)
        if isinstance(n.targets[0], ast.Attribute) and isinstance(n.value, ast.List):
            assert not n.value.elts
            n.value = call("_list")
        return n

    def visit_Expr(self, n):
        self.generic_visit(n)
        c = n.value
        if isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute) and c.func.attr == "sort":
            assert not c.args and not c.keywords
            return ast.Assign([ast.Name(c.func.value.id, ast.Store())], call("_sort", c.func.value))
        return n

    def visit_Attribute(self, n):
        self.generic_visit(n)
        return call("_file", n.value) if n.attr == "__file__" else n

    def visit_Dict(self, n):
        return self.generic_visit(n)

    def visit_Subscript(self, n):
        self.generic_visit(n)
        return call("_cut", n.value, n.slice.upper) if isinstance(n.slice, ast.Slice) and n.slice.lower is None and n.slice.step is None else n

    def visit_Call(self, n):
        self.generic_visit(n)
        f = n.func
        if isinstance(f, ast.Attribute) and const(f.value) and f.attr == "join":
            return call("_join", f.value, *n.args)
        if isinstance(f, ast.Attribute) and f.attr == "__init__":
            return ast.Call(ast.Name("_init", ast.Load()), [ast.Constant(ast.unparse(f)), *n.args], n.keywords)
        if isinstance(f, ast.Attribute) and f.attr == "upper":
            return call("_upper", f.value)
        return n


FNS = {}


def collect(module, tree, steps, prefix="", consts={}):
    """The functions, and those in them, each made alone. The default values are what the source says."""
    for x in tree:
        if isinstance(x, ast.ClassDef):
            c = {k: v for k, v in vars(vars(module)[x.name]).items() if type(v) is int}
            collect(module, x.body, steps, x.name + ".", c)
        elif isinstance(x, ast.FunctionDef):
            x.decorator_list = []
            x = steps().visit(x)
            ns = {**consts, **{k: v for k, v in vars(module).items() if type(v) is int}, "logging": logging, "f_5.0": Mod("5.0")}
            exec(compile(ast.fix_missing_locations(ast.Module([x], [])), module.__file__, "exec"), ns)
            assert prefix + x.name not in FNS
            FNS[prefix + x.name] = ns[x.name]


collect(H, ast.parse(open(H.__file__).read()).body, Steps)
F = dict(FNS)
plain = lambda x: type(x) in (int, str)


def cmp(op, a, b):
    if plain(a) and plain(b):
        return {"<": a < b, ">": a > b, "<=": a <= b, ">=": a >= b}[op]
    return L.step(f"_ {op} _", [a, b], S.cfg.cmp)


def shuffled(a):
    r = list(a[0])
    S.rng.shuffle(r)
    return r


Ob.__rsub__ = lambda s, o: L.step("_ - _", [o, s])
Ob.__lshift__ = lambda s, o: L.step("_ << _", [s, o])
Ob.__ror__ = lambda s, o: L.step("_ | _", [o, s])


def imp(name, g=None, l=None, fromlist=(), level=0):
    """`import a.b` gives `a`."""
    return IMP(name, g, l, fromlist, level) if fromlist else (IMP(name), Mod(name.split(".")[0]))[1]


IMP, L.imp = L.imp, imp
GIVEN = {"_mod": G.GIVEN["_mod"], "_list": G.GIVEN["_list"], "_join": G.GIVEN["_join"], "_ValueError": ValueError, "_file": lambda m: L.step(".__file__", [m]), "_cmp": cmp, "_sort": lambda l: L.step("_.sort()", [l], shuffled), "_upper": lambda x: L.step("_.upper()", [x]),
         "_cut": lambda x, i: x[:i] if isinstance(x, Ob) else L.step("_[:_]", [x, i]), "_init": lambda t, *a, **k: L.step(f"{t}({L.sig(a, k)})", [*a, *k.values()]), "dict": lambda x: L.step("dict(_)", [x]), **{"f_" + t: Mod(t) for t in ("1.0", "30.0", "2.0", "5.0")}}
OUT = {"logging", "os", "io", "re", "time", "socket", "pickle", "struct", "threading", "queue", "copy", "range", "str", "int", "callable", "BaseRotatingHandler", "SocketHandler", "BufferingHandler"}
METHODS = set("""shouldRollover doRollover handleError rotation_filename rotate close _open tell format upper startswith computeRollover search start fullmatch getFilesToDelete fileno _statstream flush reopenIfNeeded settimeout connect makeSocket
    createSocket sendall getMessage pop send makePickle sendto _connect_unixsocket get mapPriority encodePriority encode getSubject set_content ehlo starttls login send_message quit _add_source_to_registry getMessageID getEventCategory getEventType
    RegisterEventSource ReportEvent DeregisterEventSource find putheader putrequest strip decode getConnection mapLogRecord endheaders getresponse append shouldFlush clear handle put_nowait prepare enqueue stop dequeue task_done enqueue_sentinel join
    warning""".split()) - {"warning"}
rnd, pick, maybe, none, ns = G.rnd, G.pick, G.maybe, G.none, G.ns
two = lambda: (obj(), obj())
MAIN = {}


def case(name, args, weight=1, **c):
    f = F[name]
    c["kinds"] = {"_.find(_)": "n", "callable(_)": "b", **c.get("kinds", {})}
    c["ints"] = {"_.find(_)": [-1, 0, 3], **c.get("ints", {})}
    c["raises"] = c.get("raises", []) + ["OSError", "ValueError", "KeyboardInterrupt"]
    c["given"] = GIVEN
    c["dunder"] = {"__name__", "__dict__"}
    c["globs"] = set()
    c["consts"] = {"logging." + k: getattr(logging, k) for k in ("DEBUG", "INFO", "WARNING", "ERROR", "CRITICAL")}
    c["never"] = set()
    MAIN[name] = (f, args, Cfg(H, OUT, methods=METHODS, iters=True, dicts=True, **c), weight)


stream = {".stream": G.first(".stream")}
sock = {".sock": G.first(".sock"), ".port": none, ".retryTime": none, ".socktype": none}
timed = {"kinds": {"os.path.split(_)": two, ".namer": G.first(".namer"), ".atTime": G.first(".atTime")}, "weight": 8}
case("BaseRotatingHandler.__init__", ns(3, maybe, maybe, maybe), weight=2)
case("BaseRotatingHandler.emit", ns(2), weight=4)
case("BaseRotatingHandler.rotation_filename", ns(2), weight=2)
case("BaseRotatingHandler.rotate", ns(3), weight=3)
case("RotatingFileHandler.__init__", ns(2, pick(LEFT, "a", "w", "ab", ob(1)), pick(LEFT, 0, -1, 100, ob(2)), maybe, maybe, maybe, maybe), weight=4)
case("RotatingFileHandler.doRollover", ns(1), weight=9, odds={"truth": .7, "_ > _": .8})
case("RotatingFileHandler.shouldRollover", ns(2), weight=8, kinds=stream, raises=["io.UnsupportedOperation"] * 3, odds={"truth": .8, "_ > _": .8, "_ >= _": .7})
case("TimedRotatingFileHandler.__init__", ns(2, maybe, maybe, maybe, maybe, maybe, maybe, maybe, maybe), weight=9, odds={"_ == _": .2, "_ < _": .2, "_ > _": .2, "truth": .7}, ints={"len(_)": [2, 2, 2, 2, 1]})
case("TimedRotatingFileHandler.computeRollover", ns(2), odds={"_ == _": .6}, **timed)
case("TimedRotatingFileHandler.shouldRollover", ns(2), weight=4, odds={"truth": .7})
case("TimedRotatingFileHandler.getFilesToDelete", ns(1), odds={"truth": .8}, **timed)
case("TimedRotatingFileHandler.doRollover", ns(1), weight=9, kinds={"os.path.exists(_)": lambda: rnd(False, False, ob(1))})
case("WatchedFileHandler.__init__", ns(2, pick(LEFT, "a", "wb", ob(1)), maybe, maybe, maybe), weight=3)
case("WatchedFileHandler._statstream", ns(1), weight=2, kinds=stream)
case("WatchedFileHandler.reopenIfNeeded", ns(1), weight=5, kinds=stream, raises=["FileNotFoundError"] * 3)
case("WatchedFileHandler.emit", ns(2), weight=2)
case("SocketHandler.__init__", ns(2, none), weight=2)
case("SocketHandler.makeSocket", ns(1, maybe), weight=4, kinds=sock)
case("SocketHandler.createSocket", ns(1), weight=6, kinds=sock, odds={"_ >= _": .8})
case("SocketHandler.send", ns(2), weight=4, kinds=sock)
case("SocketHandler.makePickle", ns(2), weight=3)
case("SocketHandler.handleError", ns(2), weight=2, odds={"truth": .8})
case("SocketHandler.emit", ns(2), weight=2)
case("SocketHandler.close", ns(1), weight=3)
case("DatagramHandler.__init__", ns(2, none))
case("DatagramHandler.makeSocket", ns(1), weight=2, kinds=sock)
case("DatagramHandler.send", ns(2), weight=2, kinds=sock)
case("SysLogHandler.__init__", ns(1, maybe, maybe, maybe, maybe), weight=3, raises=["socket.gaierror"])
case("SysLogHandler._connect_unixsocket", ns(2), weight=5, kinds=sock)
case("SysLogHandler.createSocket", ns(1), weight=9, kinds={**sock, ".address": two, ".timeout": none}, odds={"isinstance(_, str)": .2, "truth": .8}, items={"next": lambda: tuple(obj() for _ in range(rnd(*[5] * 12, 0, 4, 6)))})
case("SysLogHandler.encodePriority", ns(3), weight=2)
case("SysLogHandler.close", ns(1), weight=3)
case("SysLogHandler.mapPriority", ns(2))
case("SysLogHandler.emit", ns(2), weight=8)
case("SMTPHandler.__init__", ns(1, two, obj, obj, obj, pick(LEFT, None, (ob(1), ob(2)), (ob(1), ob(2))), maybe, maybe), weight=4)
case("SMTPHandler.getSubject", ns(2))
case("SMTPHandler.emit", ns(2), weight=9, raises=["IndexError"], odds={"truth": .7}, kinds={".secure": G.first(".secure")})
case("NTEventLogHandler.__init__", ns(2, maybe, pick(LEFT, "System", ob(1))), weight=5, raises=["ImportError", "PermissionError"])
case("NTEventLogHandler._add_source_to_registry", ns(1, none, obj), weight=3)
case("NTEventLogHandler.getMessageID", ns(2))
case("NTEventLogHandler.getEventCategory", ns(2))
case("NTEventLogHandler.getEventType", ns(2))
case("NTEventLogHandler.emit", ns(2), weight=4)
case("NTEventLogHandler.close", ns(1))
case("HTTPHandler.__init__", ns(3, pick(LEFT, "GET", "post", ob(1)), maybe, maybe, maybe), weight=4)
case("HTTPHandler.mapLogRecord", ns(2))
case("HTTPHandler.getConnection", ns(3), weight=2)
case("HTTPHandler.emit", ns(2), weight=12)
case("BufferingHandler.__init__", ns(2))
case("BufferingHandler.shouldFlush", ns(2), kinds={".capacity": lambda: rnd(0, 1, 2, ob(1))}, cmp=None)
case("BufferingHandler.emit", ns(2), weight=2)
case("BufferingHandler.flush", ns(1), weight=2)
case("BufferingHandler.close", ns(1), weight=2)
case("MemoryHandler.__init__", ns(2, pick(LEFT, 10, "INFO", ob(1)), maybe, maybe), weight=2)
case("MemoryHandler.shouldFlush", ns(2), weight=3, kinds={".capacity": lambda: rnd(0, 1, 2, ob(1))}, cmp=None)
case("MemoryHandler.setTarget", ns(2), weight=2)
case("MemoryHandler.flush", ns(1), weight=5, odds={"truth": .8})
case("MemoryHandler.close", ns(1), weight=4)
case("QueueHandler.__init__", ns(2))
case("QueueHandler.enqueue", ns(2))
case("QueueHandler.prepare", ns(2), weight=2)
case("QueueHandler.emit", ns(2), weight=2)
case("QueueListener.__init__", ns(2, lambda: tuple(L.objs()), maybe), weight=2)
case("QueueListener.__enter__", ns(1))
case("QueueListener.__exit__", ns(1, lambda: tuple(L.objs())))
case("QueueListener.dequeue", ns(2))
case("QueueListener.start", ns(1), weight=2, kinds={"._thread": none})
case("QueueListener.prepare", ns(2))
case("QueueListener.handle", ns(2), weight=5, cmp=None)
case("QueueListener._monitor", ns(1), weight=6, raises=["queue.Empty"] * 2, kinds={"._sentinel": lambda: ob(1)})
case("QueueListener.enqueue_sentinel", ns(1), weight=2)
case("QueueListener.stop", ns(1), weight=2, odds={"truth": .8})


def make(MAIN, key):
    """`gen_case` for these functions"""
    names_ = [n for n, v in MAIN.items() for _ in range(v[3])]

    def gen_case(rng, name=None, p=None):
        S.rng = rng
        name = name or rng.choice(names_)
        f, args, cfg, _ = MAIN[name]
        S.cfg = cfg
        a = args()
        S.p = rng.choice([0, 0, .03, .1, .25]) if p is None else p
        c = dict(mod="textlibs", fn=f"{key}.{name}", args=[x if x is LEFT else L.enc(x) for x in a])
        names = f.__code__.co_varnames
        n = next((i for i, x in enumerate(a) if x is LEFT), min(len(a), f.__code__.co_argcount))
        k = {names[i]: x for i, x in enumerate(a) if i >= n and x is not LEFT}
        try:
            c["py"] = L.run(cfg, f, a[:n], k)
        except TypeError as e:      # of an unpacking
            assert str(e).startswith("cannot unpack non-iterable"), e
            c["py"] = {"ok": [{"r": {"l": [9, T("TypeError"), [L.enc(str(e))]]}}, S.log]}
        except UnboundLocalError as e:
            c["py"] = {"ok": [{"r": {"l": [9, T("UnboundLocalError"), [L.enc(str(e))]]}}, S.log]}
        c["tape"] = S.tape
        return c
    return gen_case


assert set(MAIN) == set(F) and len(F) == 72, (set(F) ^ set(MAIN), len(F))
gen_case = make(MAIN, "lh")

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
