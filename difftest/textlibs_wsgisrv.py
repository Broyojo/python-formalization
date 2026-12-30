"""Differential test of Lib/wsgiref/simple_server.py.

    python3 difftest/textlibs_wsgisrv.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_wsgimod.py. No server is started and no socket is made: HTTPServer, ServerHandler and SimpleHandler are functions of the test.
"""

import types
from wsgiref import simple_server as SS

import common
import textlibs_wsgimod as Q
from textlibs_wsgimod import F, M, NS, U, Deaf, Loose, Patch, X, box, boolish, flt, known, meth, some

U.OPS.clear()
U.WEIGHTS.clear()
F.OPS.clear()
F.WEIGHTS.clear()


class World(Q.World):
    filled, seen = None, 0

    def call(self, name, args=(), kw={}, give=None, exc=None):
        if name == "setattr" and args[1] == "base_environ":
            self.filled = args[2]
            U.NEW[id(args[2])] = len(self.log), 0, args[2]
            self.is_named = U.val(args[2])
        return super().call(name, args, kw, give, exc)

    def scan(self, more=()):
        """What was set in the dict that is self.base_environ since the last call"""
        if self.filled is not None:
            for k in list(self.filled)[self.seen:]:
                self.seen += 1
                self.log.append(["[]=", [self.is_named, k, U.val(self.filled[k])], []])
                self.script.append(["ok", None, []])
        super().scan(more)


U.World = World


class Env(X):
    """An environ of the outside"""

    def __getitem__(self, k):
        return self.w.call("[]", (self, k), {}, value, [KeyError])

    def __contains__(self, k):
        return self.w.call("in", (k, self), {}, boolish)


class Path(X):
    def __contains__(self, k):
        return self.w.call("in", (k, self), {}, boolish)


class Line(X):
    def __len__(self):
        return self.w.call("len", (self,), {}, lambda w: w.rng.choice([65535, 65536, 65537, 65537, 0, 5, 10 ** 9]))


for c in (Env, Path, Line):
    c.__name__ = "AnObject"
written = lambda w: "Hello world!\n\n" + "".join(w.rng.choice(["a = 'b'\n", "é", "\x7f\x80", "\u07ff\u0800", "\uffff", "\U00010000\U0010ffff", *(["\ud800", "\udfff\udc00", "\ud83d\ude00"] if w.rng.random() < .3 else [])]) for _ in range(w.rng.randrange(5)))
value = lambda w: w.rng.choice([*["a", "", " a ", "\xa0b\t", "a, b", "é", "text/html"] * 2, None, 5, True, 10 ** 4300, flt(w, 1.5), b" a ", bytearray(b"\ta"), Loose(w), Loose(w), Loose(w)])
shown = lambda w: w.rng.choice(["a", "", "é'", "\n", None, 5, True, 10 ** 4300, flt(w, 1.5), b"a'", bytearray(b"a"), box(w, ("a", 1)), box(w, ["a"]), box(w, {}), Loose(w), Loose(w)])
name = lambda w: w.rng.choice([*["Content-Type", "content-length", "X-Forwarded-For", "x-a", "X_A", "", "Straße-é", "-", "a"] * 3, None, 5, Loose(w), Loose(w, {"replace": meth(lambda w: Loose(w, {"upper": meth(value)}))}), Loose(w, {"replace": meth(lambda w: "x_y")}), box(w, b"a-b")])
pairs = lambda k, v: lambda w: w.rng.choice([known([w.rng.choice([(k(w), v(w))] * 14 + [known([k(w), v(w)]), (k(w),), (), (1, 2, 3), "ab", "a", None, 5, Loose(w)]) for _ in range(w.rng.randrange(5))])] * 14 + [(("a", "b"),), (), None, 5, "ab", "", Loose(w)])
heads = lambda w: X(w, {"get": meth(lambda w: w.rng.choice([None, None, "", "text/html", "12", value(w)])), "get_content_type": meth(value), "items": meth(pairs(name, value))}, items=value) if w.rng.random() < .97 else w.rng.choice([None, 5, "x"])
paths = lambda w: w.rng.choice([*["/", "/a?b", "/a?b?c", "?", "", "/?", "a?", "/é", "?b"] * 2, None, 5, *[Path(w, {"split": meth(lambda w: w.rng.choice([known(["/a", "b"]), ("/a", "b"), known(["/a"]), (), "ab", "abc", None, 5, Loose(w)]))})] * 3])
fresh = lambda w: Env(w) if w.rng.random() < .97 else w.rng.choice([None, 5, "x"])
split = lambda w: w.rng.choice([known(["200", "OK"]), known([]), ("a",), (), "ab", "", None, 5, b"a", b"", X(w, items=some)])
ATTRS = {"request_handler": lambda w: X(w, {"log_request": meth()}) if w.rng.random() < .95 else None, "status": lambda w: w.rng.choice(["200 OK", "200", "", " x", "404 Not Found", None, 5, X(w, {"split": meth(split)}), X(w, {"split": meth(split)})]),
         "setup_environ": meth(), "server": lambda w: X(w, {"base_environ": lambda w: X(w, {"copy": meth(fresh)}), "get_app": meth()}) if w.rng.random() < .97 else None, "path": paths, "headers": heads,
         "client_address": lambda w: w.rng.choice([("1.2.3.4", 5)] * 9 + [(), "ab", "", None, 5, known(["h", 1]), known([]), b"h", X(w, items=some)]), "server_port": lambda w: w.rng.choice([80, 80, 80, shown(w)]),
         "rfile": lambda w: X(w, {"readline": meth(lambda w: w.rng.choice([b"GET", Line(w)]))}) if w.rng.random() < .97 else None, "raw_requestline": lambda w: w.rng.choice([b"", b"GET / HTTP/1.1\r\n", "x", (1, 2), None, 5, *[Line(w)] * 9]),
         "send_error": meth(), "parse_request": meth(boolish), "get_stderr": meth(), "get_environ": meth(), "set_app": meth()}
me = lambda w, gives={}: X(w, ATTRS)


def out(w):
    w.read = Deaf()
    io_, warn = M.Class(w, "io"), M.Class(w, "warnings")
    io_.StringIO = w.fn("StringIO", lambda w: X(w, {"getvalue": meth(lambda w: written(w) if w.rng.random() < .8 else w.rng.choice([X(w, {"encode": meth()}), X(w, {"encode": meth()}), None]))}))
    warn._deprecated = w.fn("_deprecated", None, [DeprecationWarning, RuntimeError])
    more = {"demoApp": [(SS, "print", w.fn("print")), (SS, "sorted", w.fn("sorted", pairs(shown, shown), [TypeError])), F.importing(w, "io", lambda w: io_)], "moduleGet": [F.importing(w, "warnings", lambda w: warn)]}
    return Patch((SS, "SimpleHandler", NS(close=w.fn("SimpleHandler.close"))), (SS, "HTTPServer", NS(server_bind=w.fn("HTTPServer.server_bind", None, [OSError]))), (SS, "urllib", NS(parse=NS(unquote=w.fn("urllib.parse.unquote", value)))),
                 (SS, "ServerHandler", w.fn("ServerHandler", lambda w: X(w, {"run": meth()}) if w.rng.random() < .95 else None)), (SS, "sys", Q.W.Sys(w)), *more.get(w.op, []))


few = (0, 0, 0, .02, .05)
op = lambda name, f, *fixed, **k: Q.op_with(out, name, f, *fixed, **{"self_": me, "bad": few, **k})
op("shutLog", SS.ServerHandler.close, weight=3, bad=(0, .05, .2))
op("bindM", SS.WSGIServer.server_bind, bad=(0, .3))
op("baseEnv", SS.WSGIServer.setup_environ, weight=2)
op("getApp", SS.WSGIServer.get_app, weight=.3, bad=(0, .3))
op("setApp", SS.WSGIServer.set_app, some, weight=.3, bad=(0, .3))
op("getEnviron", SS.WSGIRequestHandler.get_environ, weight=12)
op("sysStderr", SS.WSGIRequestHandler.get_stderr, weight=.3, bad=(0, .3))
op("handleOne", SS.WSGIRequestHandler.handle, weight=4)
op("demoApp", SS.demo_app, lambda w: X(w, {"items": meth()}) if w.rng.random() < .97 else None, lambda w: X(w) if w.rng.random() < .95 else None, self_=None, weight=4)
assert SS.make_server.__defaults__ == (SS.WSGIServer, SS.WSGIRequestHandler)


class Default(M.Class):
    """A class as a default, whose call is written like that of each other value"""

    def __call__(self, *a, **k):
        return self.w.call("()", (self, *a), k, self.give)


SERVE = lambda w: X(w, {}, lambda w: X(w, {"set_app": meth()}) if w.rng.random() < .95 else None) if w.rng.random() < .95 else None


@F.of_world
def make(w):
    """make_server with classes of the test in the place of the two defaults, which are looked at above"""
    f = SS.make_server
    return types.FunctionType(f.__code__, f.__globals__, f.__name__, (Default(w, "WSGIServer", lambda w: X(w, {"set_app": meth()})), M.Class(w, "WSGIRequestHandler")))


op("makeServer", make, some, some, some, self_=None, left=("server_class", "handler_class"), some={"server_class": SERVE, "handler_class": some}, weight=2)
op("moduleGet", SS.__getattr__, lambda w: "__version__" if w.rng.random() < .4 else Q.compared(w, shown(w)), self_=None)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
gen_case = Q.gen_case

if __name__ == "__main__":
    common.main(gen_case, U.run_python)
