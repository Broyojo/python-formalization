"""Differential test: logging.basicConfig and logging.config.DictConfigurator.configure_handler, one call each with real arguments.

basicConfig works on the real root logger with some handlers, with and without formatters. FileHandler, StreamHandler and
Formatter are the real classes under a subclass that notes the arguments of each call and what it raises; files are /dev/null
and a path that is not there. Compared are the exception with its arguments, the level, the handlers of the root in order, and
for each handler, the new one too, what it was made of, its formatter and whether it was closed.
configure_handler gets a dict or a ConvertingDict (as from dictConfig) with real subclasses of the handler classes. Compared are the result or
the exception, the dict as it is left with its order, and through the notes each call of a class and each step after it.
The bodies are in lean/PyLean/TextLibs/Rt/LogBasic.lean and LogDictH.lean.

Usage: python3 difftest/textlibs_logcall.py --cases 20000 --seed 1
"""

import collections
import io
import logging
import logging.config
import logging.handlers
import pathlib
import queue
import sys
import types
import warnings

import common

warnings.simplefilter("ignore")


def out(thunk):
    try:
        return {"v": thunk()}
    except Exception as e:
        return {"e": [type(e).__name__, exc_arg(e)]}


def exc_arg(e):
    return e.args[0] if len(e.args) == 1 and isinstance(e.args[0], str) else str(e)


# ---- basicConfig
class Obj:
    def __init__(self, n):
        self.n = n

    def __repr__(self):
        return "<Obj %d>" % self.n


NULL = pathlib.Path("/dev/null")
OBJS = [Obj(0), Obj(1), NULL, io.StringIO(), logging.Formatter()]


def enc(x, hands=()):
    if x is None or isinstance(x, (bool, int, str)):
        return x
    if isinstance(x, list):
        return {"hs": [hands.index(h) for h in x]}
    return {"o": next(i for i, o in enumerate(OBJS) if o is x)}


def basic(rng):
    calls, fmts, made = [], [], []

    class Mine(logging.Handler):
        closed = False

        def close(self):
            self.closed = True
            super().close()

    class File(logging.FileHandler):
        closed = False

        def __init__(self, filename, mode="a", encoding=None, delay=False, errors=None):
            k = [enc(filename), enc(mode), enc(encoding), enc(errors)]
            r = out(lambda: logging_file.__init__(self, filename, mode, encoding=encoding, delay=delay, errors=errors))
            r = {"v": None} if "v" in r else r
            calls.append(k + [r])
            if "e" in r:
                logging_file.__init__(self, filename, mode, encoding=encoding, delay=delay, errors=errors)
            made.append((self, ["file"] + k))

    class Stream(logging.StreamHandler):
        closed = False

        def __init__(self, stream=None):
            logging_stream.__init__(self, stream)
            made.append((self, ["stream", enc(stream)]))

    class Fmt(logging.Formatter):
        def __init__(self, fmt=None, datefmt=None, style="%"):
            self.made = [enc(fmt), enc(datefmt), enc(style)]
            r = out(lambda: logging_fmt.__init__(self, fmt, datefmt, style))
            fmts.append(self.made + [{"v": None} if "v" in r else r])
            logging_fmt.__init__(self, fmt, datefmt, style)

    pool = [Mine() for _ in range(rng.randrange(1, 5))]
    given = []
    for h in pool:
        h.formatter = rng.choice([None, None, OBJS[4], OBJS[0]])
        given.append(enc(h.formatter))
    hands = rng.sample(pool, rng.randrange(0, len(pool) + 1)) if rng.random() < 0.5 else []
    level0 = rng.choice([0, 10, 30, 30])
    choice = {
        "force": lambda: rng.choice([True, True, True, False, None, 0, 1, "", "x"]),
        "encoding": lambda: rng.choice([None, "utf-8", "latin-1", "locale", "nope"]),
        "errors": lambda: rng.choice([None, "strict", "replace", "backslashreplace", "nope"]),
        "handlers": lambda: rng.choice([None, [rng.choice(pool) for _ in range(rng.randrange(0, 4))], [rng.choice(pool)]]),
        "stream": lambda: rng.choice([None, OBJS[3], OBJS[0]]),
        "filename": lambda: rng.choice(["/dev/null", "/dev/null", NULL, None, "", "/nonexistent/x", "a\0b"]),
        "filemode": lambda: rng.choice(["a", "w", "ab", "wb", "r", "x", "q", "", "b", None, 5]),
        "formatter": lambda: rng.choice([None, OBJS[4], OBJS[0], "x", False]),
        "datefmt": lambda: rng.choice([None, "%Y", "", 5]),
        "style": lambda: rng.choice(["%", "{", "$", "$", "{", "x", None, 5, ""]),
        "format": lambda: rng.choice([None, "%(message)s", "{message}", "${message}", "plain", "", "%(x", "{x", 5]),
        "level": lambda: rng.choice([None, 10, 0, "INFO", "DEBUG", "info", "", True, -3, OBJS[0]]),
        "zz": lambda: rng.choice([None, 1]),
        "Level": lambda: 10,
    }
    p = rng.choice([0.1, 0.2, 0.35])
    names = [k for k in choice if rng.random() < (p if k not in ("zz", "Level") else p / 3)]
    if hands and rng.random() < 0.7 and "force" not in names:
        names.append("force")
    rng.shuffle(names)
    kw = {k: choice[k]() for k in names}
    if "handlers" in kw and rng.random() < 0.6:
        kw.pop("stream", None), kw.pop("filename", None)
    c = {"mod": "textlibs", "fn": "lm.basic", "kw": [[k, enc(v, pool)] for k, v in kw.items()], "tab": given, "hands": [pool.index(h) for h in hands], "root": level0}
    mode = kw.get("filemode", "a")
    c["hasB"] = [[enc(mode), out(lambda: "b" in mode)]]
    e = kw.get("encoding")
    c["enc"] = [[e, out(lambda: io.text_encoding(e))]]
    c["level"] = [[enc(kw.get("level")), out(lambda: int(logging._checkLevel(kw.get("level"))))]]
    root = logging.root
    old = root.handlers, root.level
    logging_file, logging_stream, logging_fmt = logging.FileHandler, logging.StreamHandler, logging.Formatter
    try:
        root.handlers, root.level = list(hands), level0
        logging.FileHandler, logging.StreamHandler, logging.Formatter = File, Stream, Fmt
        r = out(lambda: logging.basicConfig(**kw))
        assert r.get("v") is None
        everyone = pool + [h for h, _ in made]

        def f(h):
            x = h.formatter
            return None if x is None else ["new"] + x.made if isinstance(x, Fmt) else ["given", enc(x)]

        c["_py"] = {"ok": [r["e"] if "e" in r else None, int(root.level), [everyone.index(h) for h in root.handlers],
                           [[["there"], f(h), h.closed] for h in pool] + [[k, f(h), h.closed] for h, k in made]]}
    finally:
        logging.FileHandler, logging.StreamHandler, logging.Formatter = logging_file, logging_stream, logging_fmt
        root.handlers, root.level = old
        for h, _ in made:
            if isinstance(h, logging_file):
                h.close()
    c["opens"], c["fmt"] = calls, fmts
    return c


# ---- configure_handler
NOTES = []


def handler_class(name, base, fails):
    def init(self, **kw):
        err = fails(kw)
        NOTES.append(["make", cls, kw, err])
        if err is not None:
            raise err
        logging.Handler.__init__(self)
        self.__dict__["ready"] = True

    def setattr_(self, n, v):
        if self.__dict__.get("ready"):
            err = AttributeError("no " + n) if n == "bad" else None
            NOTES.append(["attr", n, v, err])
            if err:
                raise err
        self.__dict__[n] = v

    def set_formatter(self, v):
        err = ValueError("bad formatter") if v == "badfmt" else None
        NOTES.append(["fmt", v, err])
        if err:
            raise err

    def set_level(self, v):
        err = ValueError("bad level") if v == 13 else None
        NOTES.append(["level", v, err])
        if err:
            raise err

    cls = type(name, (base,), {"__init__": init, "__setattr__": setattr_, "setFormatter": set_formatter, "setLevel": set_level, "__hash__": object.__hash__})
    return cls


def no(kw):
    return None


def new_only(kw):
    return TypeError("got an unexpected keyword argument 'stream'") if "stream" in kw else TypeError("strm must not be None") if kw.get("strm", 1) is None else None


def picky(kw):
    return TypeError("got an unexpected keyword argument 'a'") if "a" in kw else ValueError("the 'stream' is bad") if "stream" in kw else None


def always(kw):
    return TypeError("needs 'stream' and more")


LH = logging.handlers
M = types.ModuleType("mendpool")
M.Mem = handler_class("Mem", LH.MemoryHandler, no)
M.Q = handler_class("Q", LH.QueueHandler, no)
M.Smtp = handler_class("Smtp", LH.SMTPHandler, no)
M.Sys = handler_class("Sys", LH.SysLogHandler, no)
M.Plain = handler_class("Plain", logging.Handler, no)
M.New = handler_class("New", logging.Handler, new_only)
M.Picky = handler_class("Picky", logging.Handler, picky)
M.Always = handler_class("Always", logging.Handler, always)
M.Lis = type("Lis", (LH.QueueListener,), {})
M.NoLis = type("NoLis", (), {})
M.READY1, M.READY2 = logging.Handler(), logging.Handler()
M.LATER = {"class": "x"}
M.QUEUE = queue.Queue()
M.TWO = ("h", 1)


class Part:
    """gives some names, and then raises"""
    def __init__(self, *names):
        self.names = names

    def __iter__(self):
        yield from self.names
        raise KeyError("stop")


Pair = collections.namedtuple("Pair", "a b")
TUPLES = [(), ("f",), ("h1",), ("none",), ("f", 1), (("a", 2),), Pair("h1", 3), (None,), ("later", "x"), ("mendpool.give_queue",)]


def give_queue():
    return M.QUEUE


def give_lis():
    return M.Lis


def boom(**kw):
    raise RuntimeError("boom")


def fac(**kw):
    NOTES.append(["make", fac, kw, None])
    r = M.Plain.__new__(M.Plain)
    logging.Handler.__init__(r)
    r.__dict__["ready"] = True
    return r


M.give_queue, M.give_lis, M.boom, M.fac = give_queue, give_lis, boom, fac
sys.modules["mendpool"] = M
POOL = [M.Mem, M.Q, M.Smtp, M.Sys, M.Plain, M.New, M.Picky, M.Always, M.Lis, M.NoLis, M.READY1, M.READY2, M.LATER, M.QUEUE, M.TWO,
        give_queue, give_lis, boom, fac, ["h", 1], {"()": give_queue}, {"()": give_lis}, {"()": boom}, {"x": 1}, {}, [], ["h1", "h2"], ["h1", "later", "h2"],
        ("h2", "none"), ["h1"], ["h2", "h1", "h1"], 0, 5, 10, 20, 13, {"p": 1, "bad": 2, "r": 5}, {"p": 5, "r": 20}, "badfmt!", object(), LH.QueueListener, logging.Handler, ["later", "none"], 1, 2, True,
        Part(), Part("h1"), Part("h1", "none"), Part("h2", "later"), Part("h1", "h2"), [("h1", 2)], ["h1", ()], [("h1",)], [("h2", "h2")], *TUPLES]
HANDS = {"h1": M.READY1, "h2": M.READY2, "later": M.LATER, ("later", "x"): M.LATER, ("h2", "h2"): M.READY2}
FORMATTERS = {"f": POOL[39], "g": "badfmt", "e": ""}
ITEMS = ("target", "handlers")


def num(x):
    if x is None or type(x) is str:
        return x
    for i, o in enumerate(POOL):
        if o is x or (type(o) is type(x) and isinstance(x, (int, tuple)) and o == x):
            return i
    if isinstance(x, list) and x and all(isinstance(y, logging.Handler) for y in x):  # the new list of handlers
        n = 10
        for y in x:
            n = n * 100 + num(y)
        return n
    for i, o in enumerate(POOL):
        if isinstance(o, dict) and isinstance(x, dict) and dict(x) == o or type(o) is tuple and isinstance(x, tuple) and tuple(x) == o or type(o) is list and isinstance(x, list) and list(x) == o:
            return i
    POOL.append(x)
    return len(POOL) - 1


SIZE = len(POOL)
PARTS = [x for x in POOL if isinstance(x, Part)] + [x for x in POOL if type(x) is list and x and any(type(y) is tuple for y in x)]


class Conf(logging.config.DictConfigurator):
    def _configure_queue_handler(self, klass, **kw):
        NOTES.append(["makeq", klass, kw, None])
        r = klass.__new__(klass)
        logging.Handler.__init__(r)
        r.__dict__["ready"] = True
        return r

    def add_filters(self, filterer, filters):
        err = ValueError("bad filters") if filters == 5 else None
        NOTES.append(["filters", filters, err])
        if err:
            raise err


def desc(cf, x, deep):
    d = {"truth": {"v": bool(x)}, "repr": {"v": repr(x)}, "callable": {"v": callable(x)}, "isH": {"v": isinstance(x, logging.Handler)},
         "isType": {"v": isinstance(x, type)}, "isListener": {"v": isinstance(x, type) and issubclass(x, LH.QueueListener)}, "isDict": {"v": isinstance(x, dict)},
         "parens": {"v": isinstance(x, dict) and "()" in x}, "queueLike": {"v": logging.config._is_queue_like_object(x)}}
    if isinstance(x, type):
        d["kind"] = {"v": next((n for n, k in (("mem", LH.MemoryHandler), ("queue", LH.QueueHandler), ("smtp", LH.SMTPHandler), ("syslog", LH.SysLogHandler)) if issubclass(x, k)), "other")}
    todo = []
    if isinstance(x, tuple):
        d["tup"] = {"v": [num(y) for y in x]}
        todo.extend(x)

    def res(name, thunk, show=num):
        def go():
            v = thunk()
            if show is num:
                todo.append(v)
            return show(v)
        r = out(go)
        d[name] = r
    try:
        hash(x)
        res("fmt", lambda: FORMATTERS[x])
        res("hand", lambda: HANDS[x])
    except TypeError:
        d["fmt"] = d["hand"] = {"e": ["TypeError", "unhashable"]}
    if not callable(x):
        res("resolve", lambda: cf.resolve(x))
    if isinstance(x, dict) and "()" in x:
        res("custom", lambda: cf.configure_custom(dict(x)))
    if x in (give_queue, give_lis, boom, M.NoLis) and callable(x):
        res("call0", x) if x is not M.NoLis else None
    res("tuple", lambda: cf.as_tuple(x))
    res("level", lambda: logging._checkLevel(x))

    def items():
        l, it, ends = [], iter(x), False
        while not ends:
            try:
                l.append(next(it))
            except StopIteration:
                break
            except KeyError:
                ends = True
        todo.extend(l if deep else [])
        return [[num(y) for y in l], ends]
    if not isinstance(x, (dict, queue.Queue)):
        res("items", items, lambda v: v)
    if isinstance(x, dict) and all(isinstance(k, str) for k in x):
        res("props", lambda: [[k, num(v)] for k, v in x.items()], lambda v: v)
        todo.extend(x.values())
    return d, todo


def conf(rng):
    del POOL[SIZE:]
    P = POOL
    cls = rng.choice(["Mem", "Mem", "Q", "Q", "Q", "Smtp", "Sys", "Plain", "New", "Picky", "Always"])
    c = {}
    r = rng.random()
    if r < 0.9:
        c["class"] = rng.choice([getattr(M, cls), "mendpool." + cls, "mendpool." + cls])
    elif r < 0.95:
        c["class"] = rng.choice([None, "nope.x", "mendpool.zz", "mendpool.READY1", "mendpool.fac", fac, "", 5])
    if rng.random() < 0.08:
        c["()"] = rng.choice([fac, "mendpool.fac", M.Plain, "mendpool.zz", M.New, "mendpool.Q"])
    special = {
        "flushLevel": lambda: rng.choice([10, 20, "INFO", "DEBUG", "bad", None]),
        "target": lambda: rng.choice(["h1", "h1", "h2", "later", "none", None, P[19], rng.choice(TUPLES)]),
        "queue": lambda: rng.choice([M.QUEUE, "mendpool.give_queue", "mendpool.QUEUE", "mendpool.boom", P[20], P[22], P[23], 5, None, "mendpool.zz", rng.choice(TUPLES)]),
        "listener": lambda: rng.choice([M.Lis, M.NoLis, "mendpool.Lis", "mendpool.NoLis", "mendpool.give_lis", "mendpool.QUEUE", P[21], P[20], P[23], P[24], 5, None, LH.QueueListener, rng.choice(TUPLES)]),
        "handlers": lambda: rng.choice([P[26], P[27], P[28], P[29], P[30], P[25], P[42], P[26], None, 5, "h1", "", rng.choice(TUPLES), rng.choice(PARTS), rng.choice(PARTS)]),
        "mailhost": lambda: rng.choice([P[19], M.TWO, "host", None]),
        "address": lambda: rng.choice([P[19], M.TWO, "/dev/log", None]),
    }
    mine = {"Mem": ("flushLevel", "target"), "Q": ("queue", "listener", "handlers"), "Smtp": ("mailhost",), "Sys": ("address",)}.get(cls, ())
    for k, f in special.items():
        if rng.random() < (0.6 if k in mine else 0.04):
            c[k] = f()
    if rng.random() < 0.3:
        c["formatter"] = rng.choice(["f", "f", "g", "e", "none", None, "", P[19], rng.choice(TUPLES)])
    if rng.random() < 0.3:
        c["level"] = rng.choice([10, 20, "INFO", "DEBUG", "bad", 13, None, 0, ""])
    if rng.random() < 0.3:
        c["filters"] = rng.choice([P[29], P[25], None, 5, M.TWO, 0])
    if rng.random() < 0.25:
        c["."] = rng.choice([P[36], P[37], P[24], None])
    for k in ("a", "B_1", "stream", "a-b", "1x", "é", "", "strm"):
        if rng.random() < (0.2 if k in ("a", "B_1") else 0.3 if k == "stream" and cls in ("New", "Picky", "Always") else 0.03):
            c[k] = rng.choice([None, "v", 5, P[19]])
    l = list(c.items())
    rng.shuffle(l)
    c = dict(l)
    cf = Conf({"version": 1})
    cf.config = {"handlers": HANDS, "formatters": FORMATTERS}
    case = {"mod": "textlibs", "fn": "lm.handler", "config": [[k, num(v)] for k, v in c.items()]}
    vals, seen, todo = [], [], list(c.values()) + [None] + [k for k in c]
    while todo:
        x = todo.pop()
        n = num(x)
        if n in [s for s in seen if type(s) is type(n)]:
            continue
        seen.append(n)
        d, more = desc(cf, x, x is c.get("handlers"))
        vals.append([n, d])
        todo += more
    case["vals"] = vals
    case["badids"] = [k for k in c if not logging.config.IDENTIFIER.match(k)]
    NOTES.clear()
    logging._handlerList.clear()
    conf_d = c
    if rng.random() < 0.5:
        conf_d = logging.config.ConvertingDict(c)
        conf_d.configurator = cf
    case["conv"] = conf_d is not c
    r = out(lambda: cf.configure_handler(conf_d))
    makes, acts = [], []

    def o(err):
        return {"v": None} if err is None else {"e": [type(err).__name__, exc_arg(err)]}
    for n in NOTES:
        if n[0] in ("make", "makeq"):
            makes.append([[["call" if n[0] == "make" else "queue", num(n[1])], [[k, num(v)] for k, v in n[2].items()]], o(n[3])])
        elif n[0] == "attr":
            acts.append([["attr", n[1], num(n[2])], o(n[3])])
        else:
            acts.append([[n[0], num(n[1])], o(n[2])])
    logging._handlerList.clear()
    case["makes"], case["acts"] = makes, acts
    case["_py"] = {"ok": [r["e"] if "e" in r else 0, [[k, num(dict.__getitem__(conf_d, k))] for k in conf_d]]}
    return case


if __name__ == "__main__":
    common.main(lambda rng: basic(rng) if rng.random() < 0.5 else conf(rng), lambda c: c["_py"])
