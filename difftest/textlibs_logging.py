"""Differential test: Lib/logging/__init__.py against lean/PyLean/TextLibs/Lg. See steplib.py for how the functions run.

The functions come from a copy of the module in which these expressions are calls of a step, because Python does not ask an object of ours for them: `fmt % x` and `sep.join(x)` with a text of the source on the left (but not
`fmt % (a, b)` with only %s and %r, which the compiler makes into the texts of a and b), `x in 'rsa'`, a new list or dict that is stored in an attribute, `{**a, **b}`, the dict of `__getattr__`, `C.__init__(...)`, `x.__traceback__`, `x.__class__`. `except ValueError` also takes the real ValueError, which Python itself raises for an unpacking.
The tuple of `*args` and the dict of `**kwargs` are one object each: `def f(msg, *args, **kwargs)` is `def f(msg, args, kwargs)`, and a call with `*args, **kwargs` is a step with `*_` and `**_` in its text. A float is known by its text.
Nothing else of the source is changed.

Usage: python3 difftest/textlibs_logging.py --cases 20000 --seed 1
"""

import ast
import logging
import re
import types

import common
import steplib as L
from steplib import Cfg, S, X, Mod, T, Ob, ob, obj, LEFT

for n, b in [("RecursionError", "RuntimeError"), ("IndexError", "LookupError"), ("pickle.PicklingError", "Exception")]:
    L.xclass(n, b)
L.XBase.__name__ = "BaseException"
call = lambda f, *a: ast.Call(ast.Name(f, ast.Load()), list(a), [])
const = lambda n: isinstance(n, ast.Constant) and isinstance(n.value, str)


class Steps(ast.NodeTransformer):
    def visit_FunctionDef(self, n):
        self.generic_visit(n)
        a = n.args
        more = [ast.arg(x.arg) for x in (a.vararg, a.kwarg) if x]
        if n.name == "exception":
            a.args, a.kwonlyargs, a.defaults, a.kw_defaults = a.args + more + a.kwonlyargs, [], a.kw_defaults, []
        elif more and n.name != "__init__" or n.name == "__init__" and a.vararg:
            assert not a.kwonlyargs and not a.defaults, n.name
            a.args = a.args + more
        elif more:  # LogRecord.__init__ takes other keywords and does not look at them
            more = []
            return n
        a.vararg = a.kwarg = None
        return n

    def visit_ExceptHandler(self, n):
        """The ValueError that Python itself raises for an unpacking is not the class that stands for ValueError here."""
        self.generic_visit(n)
        if isinstance(n.type, ast.Name) and n.type.id == "ValueError":
            n.type = ast.Tuple([n.type, ast.Name("_ValueError", ast.Load())], ast.Load())
        return n

    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Mod) and const(n.left) and not (isinstance(n.right, ast.Tuple) and not re.search(r"%[^sr]", n.left.value)):
            return call("_mod", n.left, n.right)
        return n

    def visit_Compare(self, n):
        self.generic_visit(n)
        if len(n.ops) == 1 and isinstance(n.ops[0], ast.NotIn) and const(n.comparators[0]):
            return ast.UnaryOp(ast.Not(), call("_in", n.left, n.comparators[0]))
        return n

    def visit_Assign(self, n):
        self.generic_visit(n)
        if isinstance(n.targets[0], ast.Attribute) and isinstance(n.value, (ast.List, ast.Dict)):
            v = ast.unparse(n.value)
            n.value = {"[]": call("_list"), "{}": call("_dict"), "{alogger: None}": call("_one", ast.Name("alogger", ast.Load()))}[v]
        return n

    def visit_Constant(self, n):
        return ast.Name("f_" + repr(n.value), ast.Load()) if isinstance(n.value, float) else n

    def visit_Attribute(self, n):
        self.generic_visit(n)
        return call(n.attr, n.value) if n.attr in ("__traceback__", "__class__") else n

    def visit_Dict(self, n):
        self.generic_visit(n)
        return call("_merge", *n.values) if None in n.keys else n

    def visit_Subscript(self, n):
        self.generic_visit(n)
        return call("_table", ast.List([ast.Tuple([k, v], ast.Load()) for k, v in zip(n.value.keys, n.value.values)], ast.Load()), n.slice) if isinstance(n.value, ast.Dict) else n

    def visit_Call(self, n):
        self.generic_visit(n)
        f = n.func
        if any(isinstance(a, ast.Starred) for a in n.args) or any(k.arg is None for k in n.keywords):
            own = isinstance(f, ast.Name)
            sup = isinstance(f, ast.Attribute) and isinstance(f.value, ast.Call)
            t = (f.id if own else "super().__init__" if sup else "_." + f.attr) + "(" + ", ".join(["*_" if isinstance(a, ast.Starred) else "_" for a in n.args] + [f"{k.arg}=_" if k.arg else "**_" for k in n.keywords]) + ")"
            return call("_star", ast.Constant(t), *([] if own or sup else [f.value]), *[a.value if isinstance(a, ast.Starred) else a for a in n.args], *[k.value for k in n.keywords])
        if isinstance(f, ast.Attribute) and const(f.value) and f.attr == "join":
            return call("_join", f.value, *n.args)
        if isinstance(f, ast.Attribute) and f.attr == "__init__":
            return call("_init_" + f.value.id, *n.args)
        return n


M = types.ModuleType("logging")
FNS = {}
TREE = ast.parse(open(logging.__file__).read())


def collect(body, prefix):
    for x in body:
        if isinstance(x, ast.ClassDef):
            collect(x.body, x.name + ".")
        elif isinstance(x, ast.If):
            collect(x.body + x.orelse, prefix)
        elif isinstance(x, ast.FunctionDef):
            line, x.decorator_list = x.lineno, []
            x = Steps().visit(x)
            ns = {}
            for d in x.args.defaults + x.args.kw_defaults:  # defaults that are names of the module
                if isinstance(d, ast.Name):
                    ns[d.id] = {"NOTSET": 0, "CRITICAL": 50}.get(d.id) if d.id != "_handlerList" else "_handlerList"
            exec(compile(ast.fix_missing_locations(ast.Module([x], [])), logging.__file__, "exec"), ns)
            FNS.setdefault(prefix + x.name, []).append((line, ns[x.name]))


collect(TREE.body, "")
F = {k if len(v) == 1 else f"{k}:{line}": f for k, v in FNS.items() for line, f in v}
M.__dict__.update({k: v for k, v in vars(logging).items() if k.isupper() or k[:2] == "__"})

BASE = 20
FIXED = ["_lock", "root", "_handlers", "_handlerList", "_levelToName", "_nameToLevel", "_defaultFormatter", "_STYLES", "_at_fork_reinit_lock_weakset", "_str_formatter", "__path__", "warnings"]
KNOWN = {n: ob(BASE + i) for i, n in enumerate(FIXED)}
TYPES = {BASE + i: n for i, n in enumerate(FIXED)}
assert logging.shutdown.__defaults__[0] is logging._handlerList


def getitem(f, s, i):
    if isinstance(i, slice) and i.step is None and i.start is None and i.stop is None:
        return L.step("_[:]", [s])
    return f(s, i)


Ob.__getitem__ = (lambda f: lambda s, i: getitem(f, s, i))(Ob.__getitem__)
Ob.__mod__ = lambda s, o: L.step("_ % _", [s, o])
Ob.__floordiv__ = lambda s, o: L.step("_ // _", [s, o])
Ob.__iadd__ = lambda s, o: L.step("_ += _", [s, o])

GIVEN = {**KNOWN, "_mod": lambda a, b: L.step("_ % _", [a, b]), "_in": lambda a, b: a in b if isinstance(a, str) else L.step("_ in _", [a, b], "b"), "_list": lambda: L.step("[]"), "_dict": lambda: L.step("{}"), "_one": lambda a: L.step("{_: None}", [a]),
         "__traceback__": lambda e: L.step(".__traceback__", [e]), "__class__": lambda e: L.step(".__class__", [e]), "_merge": lambda a, b: L.step("{**_, **_}", [a, b]), "_star": lambda t, *a: L.step(t, a), "_join": lambda a, b: L.step("_.join(_)", [a, b]),
         "_table": lambda d, k: dict(d)[k] if isinstance(k, str) else L.step("{_: _, _: _}[_]", [x for p in d for x in p] + [k]), "set": lambda g=None: set() if g is None else L.step("set(_)", [list(g)]),
         "issubclass": lambda a, b: L.step(f"issubclass(_, {L.nm(b)})", [a], "b"), "__name__": "logging", "_ValueError": ValueError,
         **{"f_" + t: Mod(t) for t in ("1e9", "0.0", "999.0", "1e6")}, "f_1000000000.0": Mod("1e9"), "f_1000000.0": Mod("1e6"),
         **{"_init_" + c: (lambda c: lambda *a: L.step(f"{c}.__init__({L.sig(a, {})})", a))(c) for c in ("Filterer", "Handler", "StreamHandler", "Logger")}}
OUT = {"os", "sys", "io", "time", "threading", "traceback", "weakref", "collections", "Template", "str", "int", "type", "frozenset", "reversed", "open", "LogRecord", "Logger", "PlaceHolder", "Formatter", "FileHandler", "StreamHandler",
       "NullHandler", "_startTime", "_removeHandlerRef", "_showwarning", "DeprecationWarning", "getLevelName", "_checkLevel", "_addHandlerRef", "_register_at_fork_reinit_lock", "getLogger", "currentframe", "_is_internal_frame",
       "basicConfig", "BaseException", "tuple", "Filterer"}
GLOBS = {"_srcfile", "raiseExceptions", "logThreads", "logProcesses", "logMultiprocessing", "logAsyncioTasks", "_logRecordFactory", "_loggerClass", "lastResort", "_warnings_showwarning", "sys.stderr", "Template.pattern", "Logger.manager"}
METHODS = set("""get copy release acquire add _at_fork_reinit update search _format parse match validate converter getvalue close usesTime format getMessage formatTime formatMessage formatException formatStack formatHeader formatFooter
    finditer groupdict group find filter append remove createLock emit write flush handleError _open _fixupChildren _fixupParents rfind keys values clear _clear_cache isEnabledFor getEffectiveLevel findCaller makeRecord handle callHandlers
    getLogger count process setLevel hasHandlers current_process current_task get_name removeHandler pop setFormatter addHandler warn formatwarning warning join""".split())
rnd = lambda *a: S.rng.choice(a)
pick = lambda *v: lambda: S.rng.choice(v)
maybe = lambda *a: rnd(LEFT, None, obj(), *a)
none = lambda: rnd(None, obj())
few = lambda a: S.rng.choice([-1, 0, 1, 2, 3, 5])
MAIN = {}
first = lambda n: lambda: rnd(None, obj(), obj()) if sum(x[0] == n for x in S.log) == 1 else obj()  # None only when it is read for the first time
flag = lambda: rnd(True, False, True, ob(1))


def case(name, args, weight=1, **c):
    f = F[name]
    c["kinds"] = {"_.get(_)": none, "_.rfind(_)": "n", "_.rfind(_, _, _)": "n", "_.find(_)": "n", "_.find(_, _, _)": "n", "_.count(_)": "n", "raiseExceptions": flag, "logThreads": flag, "logProcesses": flag, "logMultiprocessing": flag,
                  "logAsyncioTasks": flag, "sys.modules.get(_)": none, "sys.stderr": first("sys.stderr"), "_warnings_showwarning": first("_warnings_showwarning"), **c.get("kinds", {})}
    c["ints"] = {"_.rfind(_)": [-1, 0, 1, 3, 5], "_.rfind(_, _, _)": [-1, 0, 1, 2, 3], "_.find(_)": [-1, 0, 3], "_.find(_, _, _)": [0, 0, 0, -1, 2], **c.get("ints", {})}
    c["raises"] = c.get("raises", []) + ["OSError", "ValueError", "KeyboardInterrupt"]
    c["given"] = GIVEN | c.get("given", {})
    c["dunder"] = {"__name__", "__dict__"}
    c["globs"] = GLOBS
    c["never"] = set()
    c["types"] = TYPES
    MAIN[name] = (f, args, Cfg(M, OUT, methods=METHODS, iters=True, dicts=True, **c), weight)


ns = lambda k, *more: lambda: [*(obj() for _ in range(k)), *(m() for m in more)]
quad = lambda: (obj(), rnd("", ob(1), ob(2), None), rnd("", None, ob(3)), rnd(None, "r", "s", "a", "x", ob(2)))
four = lambda: rnd(None, 7, tuple(obj() for _ in range(rnd(4, 4, 4, 4, 4, 4, 3, 5, 0))), tuple(obj() for _ in range(4)))
case("getLevelNamesMapping", ns(0))
case("getLevelName", ns(1), weight=2)
case("addLevelName", ns(2))
case("currentframe", ns(0))
case("_is_internal_frame", ns(1), weight=2, cmp=None)
case("_checkLevel", ns(1), weight=3)
case("_prepareFork", ns(0), weight=2, raises=["RuntimeError"])
case("_afterFork", ns(0))
case("_register_at_fork_reinit_lock:254", ns(1))
case("_register_at_fork_reinit_lock:262", ns(1))
case("_after_at_fork_child_reinit_locks", ns(0))
case("LogRecord.__init__", ns(8, maybe, maybe), weight=12, raises=["TypeError", "AttributeError"], ints={"len(_)": [1, 1, 1, 0, 2]}, odds={"isinstance(_, collections.abc.Mapping)": .7, "truth": .8, "hasattr(os, 'getpid')": .8, "_ == _": .7})
case("LogRecord.__repr__", ns(1))
case("LogRecord.getMessage", ns(1), weight=2)
case("setLogRecordFactory", ns(1), stores={"_logRecordFactory": L.ANY})
case("getLogRecordFactory", ns(0))
case("makeLogRecord", ns(1))
case("PercentStyle.__init__", ns(2, maybe), weight=2)
case("PercentStyle.usesTime", ns(1))
case("PercentStyle.validate", ns(1), weight=2)
case("PercentStyle._format", ns(2), weight=2)
case("PercentStyle.format", ns(2), weight=2, raises=["KeyError"] * 3)
case("StrFormatStyle._format", ns(2), weight=2)
case("StrFormatStyle.validate", ns(1), weight=6, items={"next": quad}, odds={"truth": .7})
case("StringTemplateStyle.__init__", ns(3))
case("StringTemplateStyle.usesTime", ns(1), weight=2)
case("StringTemplateStyle.validate", ns(1), weight=4, odds={"_ == _": .3})
case("StringTemplateStyle._format", ns(2), weight=2)
case("Formatter.__init__", ns(1, maybe, maybe, maybe, maybe, maybe), weight=4, odds={"_ in _": .75})
case("Formatter.__repr__", ns(1))
case("Formatter.formatTime", ns(2, maybe), weight=3)
case("Formatter.formatException", ns(2), weight=2)
case("Formatter.usesTime", ns(1))
case("Formatter.formatMessage", ns(2))
case("Formatter.formatStack", ns(2))
case("Formatter.format", ns(2), weight=6)
case("BufferingFormatter.__init__", ns(1, maybe), weight=2)
case("BufferingFormatter.formatHeader", ns(2))
case("BufferingFormatter.formatFooter", ns(2))
case("BufferingFormatter.format", ns(2), weight=2)
case("Filter.__init__", ns(1, pick(LEFT, "", "a.b", ob(1), ob(2))), weight=2)
case("Filter.__repr__", ns(1))
case("Filter.filter", ns(2), weight=4, cmp=None, odds={"truth": .3}, kinds={".nlen": lambda: rnd(0, 1, 3, ob(2))})
case("Filterer.__init__", ns(1))
case("Filterer.addFilter", ns(2), weight=2)
case("Filterer.removeFilter", ns(2), weight=2)
case("Filterer.filter", ns(2), weight=5, odds={"truth": .75})
case("_removeHandlerRef", ns(1), weight=2, raises=["ValueError"] * 3, odds={"truth": .8})
case("_addHandlerRef", ns(1))
case("getHandlerByName", ns(1))
case("getHandlerNames", ns(0))
case("Handler.__init__", ns(1, pick(LEFT, 0, 10, ob(1), "INFO")), weight=2)
case("Handler.get_name", ns(1))
case("Handler.set_name", ns(1, none), weight=3)
case("Handler.createLock", ns(1))
case("Handler._at_fork_reinit", ns(1))
case("Handler.acquire", ns(1), weight=2, kinds={".lock": first(".lock")})
case("Handler.release", ns(1), weight=2, kinds={".lock": first(".lock")})
case("Handler.setLevel", ns(2))
case("Handler.format", ns(2), weight=2, kinds={".formatter": first(".formatter")})
case("Handler.emit", ns(2))
case("Handler.handle", ns(2), weight=4)
case("Handler.setFormatter", ns(2))
case("Handler.flush", ns(1))
case("Handler.close", ns(1), weight=3)
case("Handler.handleError", ns(2), weight=8, raises=["RecursionError"], odds={"truth": .8}, kinds={"raiseExceptions": lambda: rnd(True, True, True, False)})
case("Handler.__repr__", ns(1))
case("StreamHandler.__init__", ns(1, maybe), weight=2)
case("StreamHandler.flush", ns(1), weight=2, odds={"truth": .8})
case("StreamHandler.emit", ns(2), weight=4, raises=["RecursionError"])
case("StreamHandler.setStream", ns(2), weight=3)
case("StreamHandler.__repr__", ns(1), weight=2, odds={"truth": .7})
case("FileHandler.__init__", ns(2, pick(LEFT, "w", ob(1)), maybe, pick(LEFT, True, False, ob(1)), maybe), weight=4, given={"__name__": "logging"})
case("FileHandler.close", ns(1), weight=5, odds={"truth": .8})
case("FileHandler._open", ns(1))
case("FileHandler.emit", ns(2), weight=6, kinds={".stream": none}, raises=["RecursionError"])
case("FileHandler.__repr__", ns(1))
case("_StderrHandler.__init__", ns(1, pick(LEFT, 30, ob(1))))
case("_StderrHandler.stream", ns(1))
case("PlaceHolder.__init__", ns(2))
case("PlaceHolder.append", ns(2))
case("setLoggerClass", ns(1), weight=3, stores={"_loggerClass": L.ANY})
case("getLoggerClass", ns(0))
case("Manager.__init__", ns(2))
case("Manager.disable:1363", ns(1))
case("Manager.disable:1367", ns(2))
case("Manager.getLogger", ns(2), weight=6, odds={"isinstance(_, str)": .9})
case("Manager.setLoggerClass", ns(2), weight=2)
case("Manager.setLogRecordFactory", ns(2))
case("Manager._fixupParents", ns(2), weight=6, odds={"isinstance(_, Logger)": .3, "isinstance(_, PlaceHolder)": .8})
case("Manager._fixupChildren", ns(3), weight=3)
case("Manager._clear_cache", ns(1), weight=2)
case("Logger.__init__", ns(2, pick(LEFT, 0, "INFO", ob(1))), weight=2)
case("Logger.setLevel", ns(2))
for n in ("debug", "info", "warning", "error", "critical"):
    case("Logger." + n, ns(4))
    case("LoggerAdapter." + n, ns(4))
    case(n, ns(3))
for n in ("Logger.warn", "Logger.fatal", "LoggerAdapter.warn"):
    case(n, ns(4))
for n in ("Logger.exception", "LoggerAdapter.exception"):
    case(n, ns(4, maybe))
case("Logger.log", ns(5), weight=2)
case("Logger.findCaller", ns(1, pick(LEFT, False, True, ob(1)), pick(LEFT, -1, 0, 1, 2, 3)), weight=5, kinds={"currentframe()": lambda: rnd(None, *[ob(i) for i in range(6)]), ".f_back": lambda: rnd(None, *[ob(i) for i in range(6)])})
case("Logger.makeRecord", ns(8, maybe, maybe, maybe), weight=4, odds={"_ == _": .1, "_ in _": .2})
case("Logger._log", ns(4, maybe, maybe, maybe, maybe), weight=5, kinds={"_.findCaller(_, _)": four})
case("Logger.handle", ns(2), weight=3)
case("Logger.addHandler", ns(2), weight=2)
case("Logger.removeHandler", ns(2), weight=2)
case("Logger.hasHandlers", ns(1), weight=2, kinds={".parent": none}, odds={"truth": .7})
case("Logger.callHandlers", ns(2), weight=8, kinds={".parent": none, "lastResort": first("lastResort"), "sys.stderr": obj}, odds={"truth": .8})
case("Logger.getEffectiveLevel", ns(1), weight=2, kinds={".parent": none, ".level": lambda: rnd(0, 0, 10, ob(1))}, odds={"truth": .7})
case("Logger.isEnabledFor", ns(2), weight=5, cmp=None, raises=["KeyError"] * 4, odds={"truth": .3})
case("Logger.getChild", ns(2), weight=2, kinds={".root": lambda: ob(rnd(0, 1))})
case("Logger.getChildren", ns(1), weight=5, odds={"isinstance(_, Logger)": .9}, kinds={".parent": lambda: ob(rnd(0, 1)), ".root": lambda: ob(rnd(0, 1))}, ints={"_.count(_)": [0, 0, 1, 1, 2]})
case("Logger.__repr__", ns(1))
case("Logger.__reduce__", ns(1), weight=2, kinds={"getLogger(_)": lambda: ob(rnd(0, 1, 2))})
case("RootLogger.__init__", ns(2))
case("RootLogger.__reduce__", ns(1))
case("LoggerAdapter.__init__", ns(2, maybe, pick(LEFT, True, False, ob(1))), weight=2)
case("LoggerAdapter.process", ns(3), weight=4, kinds={".extra": none, ".merge_extra": pick(True, False, ob(1))})
case("LoggerAdapter.log", ns(5), weight=2, kinds={"_.process(_, _)": lambda: (obj(), obj())})
case("LoggerAdapter.isEnabledFor", ns(2))
case("LoggerAdapter.setLevel", ns(2))
case("LoggerAdapter.getEffectiveLevel", ns(1))
case("LoggerAdapter.hasHandlers", ns(1))
case("LoggerAdapter._log", ns(5))
case("LoggerAdapter.manager:1991", ns(1))
case("LoggerAdapter.manager:1995", ns(2))
case("LoggerAdapter.name", ns(1))
case("LoggerAdapter.__repr__", ns(1))
case("basicConfig", ns(1), weight=16, ints={"len(_)": [0, 0, 0, 1]}, odds={"_ in _": .35, "truth": .5}, kinds={"_.pop(_, _)": lambda a: obj() if a[1] in ("filemode", "style") else rnd(None, None, obj()), ".formatter": none})
case("getLogger", ns(0, pick(LEFT, None, ob(1), ob(2))), weight=2)
case("fatal", ns(3))
case("exception", ns(3, maybe))
case("warn", ns(3))
case("log", ns(4))
case("disable", ns(0, pick(LEFT, 0, ob(1), "INFO")))
case("shutdown", ns(0, pick(LEFT, ob(1))), weight=8, raises=["OSError"], odds={"truth": .8})
case("NullHandler.handle", ns(2))
case("NullHandler.emit", ns(2))
case("NullHandler.createLock", ns(1))
case("NullHandler._at_fork_reinit", ns(1))
case("_showwarning", ns(4, maybe, maybe), weight=4)
case("captureWarnings", ns(1), weight=3, stores={"_warnings_showwarning": L.ANY})
case("__getattr__", lambda: [rnd(ob(1), "__version__", "__date__", "x")], weight=2)
assert set(MAIN) == set(F) - {"_hierlevel"} and len(F) == 158, set(F) ^ set(MAIN)
NAMES = [n for n, v in MAIN.items() for _ in range(v[3])]


def gen_case(rng, name=None, p=None):
    S.rng = rng
    name = name or rng.choice(NAMES)
    f, args, cfg, _ = MAIN[name]
    S.cfg = cfg
    a = args()
    S.p = rng.choice([0, 0, .03, .1, .25]) if p is None else p
    c = dict(mod="textlibs", fn="lg." + name, args=[x if x is LEFT else L.enc(x) for x in a])
    if name == "shutdown" and a[0] is LEFT:
        a = [KNOWN["_handlerList"]]
    names = f.__code__.co_varnames
    n = next((i for i, x in enumerate(a) if x is LEFT), min(len(a), f.__code__.co_argcount))
    k = {names[i]: x for i, x in enumerate(a) if i >= n and x is not LEFT}
    try:
        c["py"] = L.run(cfg, f, a[:n], k)
    except TypeError as e:      # of an unpacking
        assert str(e).startswith("cannot unpack non-iterable"), e
        c["py"] = {"ok": [{"r": {"l": [9, T("TypeError"), [L.enc(str(e))]]}}, S.log]}
    except AssertionError as e:
        if e.args:
            raise
        c["py"] = {"ok": [{"r": {"l": [9, T("AssertionError"), []]}}, S.log]}
    c["tape"] = S.tape
    return c


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
