"""Differential test of Lib/wsgiref/validate.py.

    python3 difftest/textlibs_wsgivalid.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_wsgimod.py. Lists, tuples and dicts are real ones here, so the repr of a container asks its members.
"""

import builtins
import types
from wsgiref import validate as V

import common
import textlibs_wsgimod as Q
from textlibs_wsgimod import F, K, NS, U, Deaf, Patch, X, box, boolish, flt, known, meth, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
P = Q.P
P.EXC.append(StopIteration)
U.ERR.extend([StopIteration, IndexError, KeyError])
before = U.val
INNER = {"validator.<locals>.lint_app": ("application",), "validator.<locals>.lint_app.<locals>.start_response_wrapper": ("start_response", "start_response_started")}


def val(x):
    if type(x) is types.FunctionType and x.__qualname__ in INNER:
        held = dict(zip(x.__code__.co_freevars, x.__closure__))
        return [{"m": x.__qualname__}, *(val(held[n].cell_contents) for n in INNER[x.__qualname__])]
    if type(x) in HOLDS:
        return before(HOLDS[type(x)](x))
    if x is V.WSGIWarning:
        return {"m": "WSGIWarning"}
    if x is str or x is bytes:
        return {"m": x.__name__}
    return before(x)


def key(w, x):
    """A tuple or bytes as a key: it is asked whether '.' is in it."""
    return U.with_w(next(c for c in HOLDS if type(x) is HOLDS[c])(x), w)


HOLDS = {type(c.__name__, (c,), {"__contains__": lambda self, x: self.w.call("in", (x, self), {}, boolish), "__module__": "builtins"}): c for c in (tuple, bytes)}
U.val = U.P.val = F.B.val = Q.M.val = val


class World(Q.World):
    begun = 0

    def call(self, name, args=(), kw={}, give=None, exc=None):
        for x in args:
            if type(x) is dict and id(x) in Q.GIVEN:
                self.mine[id(x)] = x
            if type(x) is types.FunctionType and x.__qualname__.endswith("start_response_wrapper"):
                l = x.__closure__[x.__code__.co_freevars.index("start_response_started")].cell_contents
                U.NEW.setdefault(id(l), (self.begun, 0, l))
        r = super().call(name, args, kw, give, exc)
        if name == "check_environ":
            self.begun = len(self.log)
        return r


U.World = World


class Stream(X):
    """wsgi.input: `__iter__` is an attribute like the others."""

    def __getattribute__(self, n):
        if n == "__iter__":
            return self.w.call("getattr", (self, n), {}, some, [AttributeError])
        return super().__getattribute__(n)


class Steps(X):
    def __next__(self):
        return self.w.call("next", (self,), {}, lambda w: w.rng.choice(["a", "b", None, X(w)]), [StopIteration, StopIteration, ValueError])


class Walk(X):
    """What is gone through one step at a time"""

    def __iter__(self):
        return self.w.call("iter", (self,), {}, Steps, [TypeError])


for c in (Stream, Steps, Walk):
    c.__name__ = c.__qualname__ = "AnObject"


asked_format = lambda self, spec: self.w.call("format", (self,), {}, F.text)


asked_attr = lambda self, n: self.w.call("getattr", (self, n), {}, some, [AttributeError]) if n in ("read", "readline", "readlines", "flush", "write", "writelines") else object.__getattribute__(self, n)


class Loose(Q.Loose):
    __format__ = asked_format


class Texts(K.Texts):
    __format__ = asked_format
    __getattr__ = asked_attr
    __str__ = lambda self: self.w.call("str", (self,), {}, F.text)


class Tuples(K.Tuples):
    __format__ = asked_format
    __getattr__ = asked_attr
    __repr__ = lambda self: self.w.call("repr", (self,), {}, F.text)
    __eq__ = lambda self, other: self.w.call("==", (self, other), {}, boolish)
    __hash__ = object.__hash__


for c in (Loose, Texts, Tuples, Stream, Steps, Walk):
    c.__module__ = "textlibs_wsgivalid"
real_flt = lambda w: U.with_w(F.Flt(1.5), w)


def deep(w, d=2):
    """Any value; containers are real and hold what their repr asks"""
    r = w.rng
    if d and r.random() < .3:
        l = [deep(w, d - 1) for _ in range(r.randrange(4))]
        k = r.randrange(3)
        return tuple(l) if k == 0 else known(l) if k == 1 else known(dict((r.choice(["a", "é", 5, None, (), ("k", 1), Loose(w)]), v) for v in l))
    return r.choice(["", "a", "é'\n", "200 OK", "x" * 40, None, True, 0, 5, -7, 10 ** 4300, b"ab", b"", bytearray(b"a"), flt(w, 1.5), *[Loose(w) for _ in range(4)], Texts(w, "te"), Tuples(w, (1, 2))])


few = (0, 0, 0, .02, .05)
fail = (0, .05, .2)
ATTRS = {"input": lambda w: X(w, {n: meth(lambda w: w.rng.choice([b"ab", b"", b"x\n", bytearray(b"a"), "a", None, X(w)])) for n in ("read", "readline")} | {"readlines": meth(lambda w: w.rng.choice([known([b"a", b""]), known([b"a"]), known([]), known([b"a", "b"]), known([bytearray(b"a")]), (b"a",), None, X(w), b"a"]))}) if w.rng.random() < .95 else None,
         "readline": meth(lambda w: w.rng.choice([b"ab", b"c", b"d", "x", b"", None, X(w), 5])), "errors": lambda w: X(w, {"write": meth(), "flush": meth()}) if w.rng.random() < .95 else None, "write": meth(), "writer": lambda w: X(w) if w.rng.random() < .95 else None,
         "iterator": some, "original_iterator": lambda w: w.rng.choice([X(w, {"close": meth()}), X(w, {"close": meth()}), X(w), known([b"a"]), (), "a", None]), "closed": boolish, "check_start_response": lambda w: w.rng.choice([None, None, known([]), known([None]), X(w), boolish(w)])}
me = lambda w, gives={}: X(w, ATTRS)
number = lambda w: w.rng.choice([200, 204, 304, 99, 100, 101, 0, -1, 404, 5, 999])


def out(w):
    w.read = Deaf()
    asked = lambda *names: [(V, n, w.fn(n)) for n in names]
    of = {"assertM": lambda: [(V, "AssertionError", w.fn("AssertionError", lambda w: P.make(AssertionError, w.rng.choice(["", "m", "é"]))))],
          "lintApp": lambda: asked("check_environ", "InputWrapper", "ErrorWrapper", "check_iterator", "IteratorWrapper"), "startWrapper": lambda: asked("check_status", "check_headers", "check_content_type", "check_exc_info", "WriteWrapper"),
          "partIter": lambda: asked("IteratorWrapper"), "checkEnviron": lambda: asked("check_input", "check_errors")}
    ints = lambda v: isinstance(v, (int, type(None)))
    return Patch((V, "int", w.fn("int", number, [ValueError])), (V, "warnings", NS(warn=w.fn("warnings.warn", None, [RuntimeWarning, UserWarning]))), (V, "sys", Q.W.Sys(w)),
                 (V, "next", w.fn("next", lambda w: w.rng.choice([b"ab", b"", b"ab", b"x", *[deep(w)] * 2]), [StopIteration])), (V, "iter", lambda v: iter(v) if ints(v) else w.call("iter", (v,))),
                 (V, "isinstance", lambda v, t: w.call("isinstance", (v, t), {}, boolish) if isinstance(v, (X, K.Texts, K.Tuples)) else isinstance(v, t)), *of.get(w.op, list)())


op = lambda name, f, *fixed, **k: Q.op_with(out, name, f, *fixed, **{"self_": me, "bad": few, **k})
fun = lambda name, f, *fixed, **k: op(name, f, *fixed, **{"self_": None, **k})
several = lambda w: tuple(w.some() for _ in range(w.rng.choice([1, 1, 1, 0, 2, 3])))
fun("assertM", lambda c, a: V.assert_(c, *a), boolish, several)
fun("stringType", V.check_string_type, deep, lambda w: w.rng.choice(["Status", "Header name", "", "é", deep(w)]), weight=2)
fun("validatorM", V.validator, some, weight=.2)
values = lambda w: w.rng.choice([*[X(w)] * 4, X(w), None, 0, 1, True, False, "", "a", 10 ** 4300, flt(w, 0.0), box(w, ()), box(w, [b"a"])])
env = lambda w: X(w, {}, items=some) if w.rng.random() < .97 else w.rng.choice([None, 5])
fun("lintApp", lambda app, a, k: V.validator(app)(*a, **({"k": None} if k else {})), lambda w: X(w, {}, values) if w.rng.random() < .96 else None, lambda w: w.rng.choice([(env(w), w.some())] * 9 + [(), (1,), (env(w), 2, 3)]), lambda w: w.rng.random() < .1, weight=4)
CODE = next(c for c in next(c for c in V.validator.__code__.co_consts if isinstance(c, types.CodeType)).co_consts if isinstance(c, types.CodeType))


def start_wrapper(start, started, a, k):
    held = {"start_response": start, "start_response_started": started}
    f = types.FunctionType(CODE, vars(V), closure=tuple(types.CellType(held[n]) for n in CODE.co_freevars))
    return f(*a, **({"k": None} if k else {}))


fun("startWrapper", start_wrapper, lambda w: X(w) if w.rng.random() < .95 else None, lambda w: box(w, []), lambda w: tuple(deep(w) for _ in range(w.rng.choice([2, 2, 2, 3, 3, 3, 0, 1, 4]))), lambda w: w.rng.random() < .1, weight=4)
I, E, W_, R, T = V.InputWrapper, V.ErrorWrapper, V.WriteWrapper, V.PartialIteratorWrapper, V.IteratorWrapper
for n, c in (("input", I), ("errors", E), ("writer", W_), ("iterator", R)):
    op("wrap_" + n, c.__init__, some, weight=.2, bad=fail)
star = lambda f: lambda self, a: f(self, *a)
op("read1", star(I.read), several, bad=fail)
op("line1", star(I.readline), several, bad=fail)
op("linesW", star(I.readlines), several, bad=fail)


def next_line(self, n):
    g = I.__iter__(self)
    for _ in range(n):
        try:
            next(g)
        except BaseException:
            pass
    return next(g)


op("lineNext", next_line, lambda w: w.rng.randrange(4), weight=2, bad=(0, 0, .05, .2))
op("closeIn", I.close, weight=.2)
op("errWrite", E.write, lambda w: w.rng.choice(["a", "", "é", deep(w)]), bad=fail)
op("errFlush", E.flush, weight=.4, bad=fail)


class Now:
    """What is in seq, a real list, bytearray or dict: the test sets it while the lines are written."""

    def __init__(self, x):
        self.__dict__["x"] = x

    def __setattr__(self, n, v):
        if type(self.x) is dict:
            self.x.clear()
            self.x.update(v)
        else:
            self.x[:] = v


def changing(w):
    """A container that other code may change while it is gone through"""
    r = w.rng
    kind = r.choice([list, list, dict, bytearray])
    new = lambda w: known(kind(b"".join(r.choice([b"a", b"\xff"]) for _ in range(r.randrange(5))))) if kind is bytearray else known(dict.fromkeys(r.sample(["a", "b", "é", 5, None], r.randrange(4)), 1)) if kind is dict else known([r.choice(["a", "b", "é\n", None, X(w)]) for _ in range(r.randrange(5))])
    x = new(w)
    w.sets = [(Now(x), "", [lambda w: ("seq", new(w))])]
    return x


op("writeLines", E.writelines, lambda w: w.rng.choice([known(["a", "b"]), known([]), ("a", 5, None), "abc", "", None, 5, b"ab", b"", flt(w, 1.5), {}, *[Walk(w)] * 6]) if w.rng.random() < .5 else changing(w), weight=5, bad=(0, 0, .05, .2))
op("closeErr", E.close, weight=.2)
op("writeCall", W_.__call__, lambda w: w.rng.choice([b"a", b"", b"\xff", deep(w)]), bad=fail)
op("partIter", R.__iter__, weight=.3, bad=fail)
op("iterInit", T.__init__, deep, some, bad=fail)
op("iterSelf", T.__iter__, weight=.2)
op("iterNext", T.__next__, weight=4, bad=(0, 0, .05, .2))
op("iterClose", T.close, bad=fail)
op("iterDel", T.__del__, bad=fail)


def stream(w):
    v = Stream(w) if w.rng.random() < .9 else deep(w)
    return stream(w) if isinstance(v, (float, K.Texts, K.Tuples)) else v     # these have attributes that are not logged


fun("checkInput", V.check_input, stream, bad=(0, 0, .03, .1))
fun("checkErrors", V.check_errors, stream, bad=(0, 0, .03, .1))
status = lambda w: w.rng.choice(["200 OK", "200", "200  x", "204 No", " 200 OK", "\t200\n", "2000 x", "20 x", "", " ", "abc def", "\u0662\u0660\u0660 x", "200\u3000OK", "200\x1fOK", "\x85", "200 ", deep(w)])
fun("checkStatus", V.check_status, status, weight=3)
NAMES = ["Content-Type", "content-type", "CONTENT-TYPE", "X-A", "x_9", "a", "Status", "STATUS", "a\nb", "a:b", "a\n", "", "9a", "-a", "é", "a-", "a_", "aé", "A b", "\u212b", "S", "Z9-z", "\u017ftatus", "status-x", "a[", "a@", "a`", "a{", "@a", "[a", "`a", "{a"]
TEXTS = ["text/plain", "", "a\tb", "a\x1f", "a b", "\x00", "é\x7f", "'\"", "a\n\r", "x\x20", "\x80", "~"]


def item(w, wide=True):
    r = w.rng
    if r.random() < .85:
        return r.choice(NAMES[:6] * 5 + NAMES), r.choice(TEXTS[:1] * 6 + TEXTS)
    return r.choice([(deep(w), "a"), ("a", deep(w)), ("a",), (), ("a", "b", "c"), known(["a", "b"]), "ab", Tuples(w, ("a", "b")), deep(w)] if wide else [(deep(w), "a"), ("a", deep(w)), ("a",), (), ("a", "b", "c"), known(["a", "b"]), "ab", None, 5, Loose(w)])


heads = lambda w: known([item(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .93 else deep(w)
fun("checkHeaders", V.check_headers, heads, weight=6)
heads2 = lambda w: w.rng.choice([known, known, known, tuple, lambda l: K.Tuples(w, l)])([item(w, False) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .93 else w.rng.choice([None, 5, "", "ab", "a", {}, {"ab": 1}, Loose(w)])
fun("checkType", V.check_content_type, status, lambda w: (lambda h: Loose(w) if type(h) is K.Tuples else h)(heads2(w)), weight=6)
fun("checkExc", V.check_exc_info, lambda w: w.rng.choice([None, (ValueError and "a", 1, None), (), deep(w)]))
fun("checkIter", V.check_iterator, lambda w: w.rng.choice(["a", b"a", bytearray(b"a"), known([b"a"]), deep(w)]))
GOOD = {"REQUEST_METHOD": ["GET", "GET", "POST", "PUT", "TRACE", "PATCH", "DELETE", "HEAD", "OPTIONS", "get", "", "FOO"], "SERVER_NAME": ["s", ""], "SERVER_PORT": ["80"], "wsgi.version": [(1, 0)] * 3 + [(), (1,), (1, (2, "a"))], "wsgi.url_scheme": ["http", "https"] * 3 + ["ftp", ""],
        "SCRIPT_NAME": ["", "/a", "/a", "/", "a"], "PATH_INFO": ["", "/", "/x", "x"], "QUERY_STRING": ["", "a=b"], "CONTENT_LENGTH": ["", "5", "-1", "x"], "HTTP_X": ["1"], "a.b": ["x"]}


def environ(w):
    r = w.rng
    if r.random() < .05:
        return deep(w)
    d = {}
    keys = list(GOOD) + ["wsgi.input", "wsgi.errors", "wsgi.multithread", "wsgi.multiprocess", "wsgi.run_once"]
    r.shuffle(keys)
    for k in keys:
        if r.random() < (.03 if k not in ("CONTENT_LENGTH", "QUERY_STRING", "HTTP_X", "a.b") else .4):
            continue
        v = r.choice(GOOD.get(k, [True, False, Loose(w)])) if r.random() < (.96 if k in GOOD else .8) else deep(w)
        if k == "wsgi.url_scheme" and type(v) in (float, F.Flt) or type(v).__name__ == "float":
            v = real_flt(w)
        d[Texts(w, k) if r.random() < .01 and k != "a.b" else k] = v
    for k in ("HTTP_CONTENT_TYPE", "HTTP_CONTENT_LENGTH"):
        if r.random() < .02:
            d[k] = "x"
    if r.random() < .06:
        d[r.choice([None, 5, "", ".", "é", True, *[key(w, k) for k in ((), ("k", 1), (("k", "."), "a"), b"a", b".")]])] = deep(w)
    return known(d)


fun("checkEnviron", V.check_environ, environ, weight=20)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
gen_case = Q.gen_case

if __name__ == "__main__":
    common.main(gen_case, U.run_python)
