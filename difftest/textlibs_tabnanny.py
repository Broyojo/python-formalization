"""Lib/tabnanny.py, in the way of textlibs_getpass.py.

The functions run unchanged, in a copy of the module; os, sys, tokenize, getopt, print and the other functions of the module are calls that are answered at random.
No file is opened, and the program does not exit.
"""

import builtins
import collections
import getopt
import sys
import tabnanny
import tokenize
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
val = C.val
P = C.P
SEEN = collections.Counter()
FILE = tabnanny.__file__
m = types.ModuleType("tabnanny_again")
m.__file__ = FILE
with open(FILE, encoding="utf-8") as _f:
    SOURCE = _f.read()
exec(compile(SOURCE, FILE, "exec"), vars(m))
FIRST = dict(vars(m))
Space, Nag = m.Whitespace, m.NannyNag
JUNK_LINE = 1 + SOURCE.split("\n").index("        elif check_equal and type not in JUNK:")
NOW = [None]
RIGHT = []


class Number:
    """The attribute n: the number of the object for this test, and a question of tabnanny.py"""

    def __get__(self, o, c):
        return vars(o)["n"] if sys._getframe(1).f_code.co_filename != FILE else o.w.call(".n", (o,), {}, lambda w: right(level(w)))

    def __set__(self, o, v):
        vars(o)["n"] = v


class It(I.It):
    """An object here: a file, a name, a Whitespace"""
    write, close, readline = method("write"), method("close"), property(method(".readline", lambda w: It(w)))
    less, equal = method("less", X.truth), method("equal", X.truth)
    not_less_witness, not_equal_witness = method("not_less_witness"), method("not_equal_witness")
    longest_run_of_spaces = method("longest_run_of_spaces", lambda w: length(w))
    indent_level = method("indent_level", lambda w: right(level(w)))
    n = Number()
    norm, nt = property(method(".norm", lambda w: right(norm(w) if w.rng.random() < .8 else thing(w)))), property(method(".nt", lambda w: right(level(w))))
    is_simple = property(method(".is_simple", X.truth))
    keys = None
    __ne__ = lambda self, o: compare(self, "!=", o)
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, lambda w: w.rng.random() < .5)
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, small)
    __int__ = lambda self: self.w.call("%d", (self,), {}, lambda w: w.rng.choice([5, -3, 0, 10 ** 4300]))
    __index__ = lambda self: self.w.call("index", (self,), {}, lambda w: w.rng.randrange(4))


def compare(self, sign, o):
    g = sys._getframe(1)
    while g and g.f_code.co_filename != FILE:
        g = g.f_back
    back = not isinstance(o, P.Obj) and (any(self is x for x in RIGHT) or g is not None and g.f_code.co_name == "_process_tokens" and g.f_lineno == JUNK_LINE)
    return self.w.call({**M.MIRROR, "!=": "!="}[sign] if back else sign, (o, self) if back else (self, o), {}, X.truth)


def right(x):
    """x stands on the right of the next comparison"""
    RIGHT.append(x)
    return x


def some(w):
    return It(w) if w.rng.random() < .5 else I.known(w)


def level(w):
    return w.rng.choice([0, 1, 2, 3, 4, 8, 9]) if w.rng.random() < .9 else w.rng.choice([1.5, 2.0, True]) if w.rng.random() < .3 else small(w)


def small(w):
    """No number that a loop could not reach"""
    while type(x := some(w)) is int and x > 9 or type(x) in (list, tuple, dict, bytes, bytearray):  # a container as a level is a limit of the entry
        pass
    return x


def length(w):
    return w.rng.choice([-1, 0, 1, 2, 3]) if w.rng.random() < .9 else w.rng.choice([True, False]) if w.rng.random() < .4 else unlike(w, small, float)


def unlike(w, f, *kinds):
    """What f gives, but none of these kinds: a limit of the entry"""
    while type(x := f(w)) in kinds:
        pass
    return x


def norm(w):
    r = w.rng
    return tuple(r.choice([0, 0, 1, 2, 5]) for _ in range(r.choice([0, 1, 1, 2, 3, 5]))), r.choice([0, 0, 1, 3, 4, 8])


NAMES = ["a.py", "b", "x y.py", "", "p", "a.PY", ".py", "\xe9.py", "a'b.py", "py", "a.pyc", "\ud800.py", "d"]
LINES = ["", "  x\n", "\tx\n", " \t  x\n", "a", "\n", "\t \tx"]
SPACES = " \t"


def name(w):
    r = w.rng
    return r.choice(NAMES) if r.random() < .88 else r.choice([b"a b", b"a.py", ("a",), ("a", "b"), 5, None, 10 ** 4300]) if r.random() < .5 else some(w)


def blank(w):
    r = w.rng
    return "".join(r.choice("  \t") for _ in range(r.choice([0, 1, 2, 3, 5, 9]))) + r.choice(["", "x", "x \t", "\n", "\x0c ", "\xa0"])


def token(w):
    r = w.rng
    if r.random() < .03:
        return some(w)
    k = r.choice([tokenize.NEWLINE] * 4 + [tokenize.INDENT] * 3 + [tokenize.DEDENT] * 3 + [tokenize.NAME] * 4 + [tokenize.COMMENT, tokenize.NL, tokenize.ENDMARKER, tokenize.OP]) if r.random() < .95 else some(w)
    l = (k, blank(w), (r.randrange(1, 9), 0) if r.random() < .96 else unlike(w, some, bytes, bytearray, dict), (1, 5), r.choice(LINES))
    return l if r.random() < .97 else l[:4] if r.random() < .5 else [*l, 1]


OPS = {"errprint": 6, "main": 14, "nag.__init__": 1, "get_lineno": 1, "get_msg": 1, "get_line": 1, "check": 40, "__init__": 14, "longest_run_of_spaces": 3, "indent_level": 9, "equal": 4, "not_equal_witness": 8, "less": 12, "not_less_witness": 8, "format_witnesses": 10,
       "process_tokens": 5, "_process_tokens": 24, "__getattr__": 4}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
METHODS = ["longest_run_of_spaces", "indent_level", "equal", "less", "not_equal_witness", "not_less_witness"]


def asked_for(w, n, give):
    return lambda self, *z: w.call("self." + n, z, {}, give)


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    C.REFS.clear()
    B.REFS.clear()
    RIGHT.clear()
    w = X.NOW[0] = NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", lambda w: w.rng.choice([".py", "x"]) if w.rng.random() < .7 else thing(w), lambda w: member(w)
    I.It.compare = compare
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    vars(m).pop("print", None)
    vars(m).update(FIRST)
    Space.S, Space.T = " ", "\t"
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    member = {"main": lambda w: option(w), "check": name, "__init__": lambda w: r.choice(" \t x") if r.random() < .9 else some(w), "format_witnesses": lambda w: witness(w), "_process_tokens": token}.get(op, thing)

    def option(w):
        return (r.choice(["-q", "-v", "-v", "-x"]) if r.random() < .93 else some(w), "") if r.random() < .93 else r.choice([("-v",), "-v", some(w)])

    def witness(w):
        return (r.randrange(1, 9), 1, 2) if r.random() < .8 else r.choice([(), [5], "ab", ("x",), (unlike(w, some, float),), ((1, "b"),), 5, unlike(w, some, bytes, bytearray, dict)])
    now = types.ModuleType("sys")
    vars(now).clear()
    vars(now)["__name__"] = "sys"
    now.stderr = It(w) if r.random() < .93 else I.known(w)
    now.argv = ["tabnanny", *(r.choice(NAMES + ["-v", "-q"]) for _ in range(r.randrange(4)))]
    now.executable = "/usr/bin/python3" if r.random() < .85 else r.choice([None, "", "\xe9", some(w)])
    if r.random() < .04:
        delattr(now, r.choice(["stderr", "argv", "executable"]))
    now.exit = call("sys.exit", lambda w: None)
    m.sys = now
    m.os = types.SimpleNamespace(listdir=call("os.listdir", lambda w: [name(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .85 else thing(w), [OSError]), path=types.SimpleNamespace(isdir=call("os.path.isdir", X.truth), islink=call("os.path.islink", X.truth), join=call("os.path.join", name),
                                 normcase=call("os.path.normcase", lambda w: w.rng.choice([".py", ".py", "", ".PY", "x"]) if w.rng.random() < .9 else some(w))))
    m.verbose, m.filename_only = (r.choice([0, 0, 1, 2, True]) if r.random() < .93 else r.choice([None, "a", unlike(w, some, float)] + [1.5, 0.5] * (op != "main")) for _ in range(2))

    class NannyNag(Exception):
        get_lineno = lambda self: w.call("get_lineno", (self,), {}, lambda w: w.rng.choice([1, 2, 77]) if w.rng.random() < .85 else number(w))
        get_msg = lambda self: w.call("get_msg", (self,), {}, lambda w: "indent not equal e.g. at tab size 1")
        get_line = lambda self: w.call("get_line", (self,), {}, lambda w: w.rng.choice(LINES) if w.rng.random() < .9 else some(w))

    number = lambda w: unlike(w, some, float)
    m.tokenize = types.SimpleNamespace(open=call("tokenize.open", It, [OSError, FileNotFoundError, SyntaxError]), generate_tokens=call("tokenize.generate_tokens"), TokenError=tokenize.TokenError, **{n: getattr(tokenize, n) for n in ("INDENT", "DEDENT", "NEWLINE", "COMMENT", "NL")})
    m.print = call("print")
    faults = [IndentationError, TabError, SyntaxError, tokenize.TokenError, NannyNag, NannyNag, NannyNag, NannyNag]

    def walked(t):
        """The tokenizer gives a TabError its three attributes"""
        try:
            return w.call("_process_tokens", (t,), {}, thing, [TabError])
        except TabError as e:
            l = [w.rng.choice([1, 5, None]), w.rng.choice(["inconsistent use of tabs", some(w)]), w.rng.choice(LINES)]
            e.lineno, e.msg, e.text = l
            w.script[-1][2] += [["error." + n, val(x)] for n, x in zip(("lineno", "msg", "text"), l)] + w.more
            w.more = []
            raise
    others = {"errprint": call("errprint", lambda w: None), "check": call("check"), "process_tokens": call("process_tokens", None, faults), "_process_tokens": walked, "Whitespace": call("Whitespace", It), "format_witnesses": call("format_witnesses", lambda w: "at tab size 1" if w.rng.random() < .9 else some(w))}
    e, a, names = None, [], ["verbose", "filename_only", "raised.lineno", "raised.msg", "raised.line"]
    w.sets = []
    if op == "check":
        m.NannyNag = NannyNag
        a = [name(w)]
        w.sets = [(m, "", [lambda w: ("verbose", w.rng.choice([0, 1, 2])), lambda w: ("filename_only", w.rng.choice([0, 1]))])]
        SEEN["check of %s" % type(a[0]).__name__] += 1
    elif op == "errprint":
        a = [r.choice(NAMES) if r.random() < .7 else thing(w) for _ in range(r.randrange(4))]
        w.sets = [(now, "sys.", [lambda w: ("stderr", It(w))])]
    elif op == "main":
        w.sets = [(m, "", [lambda w: ("verbose", w.rng.choice([0, 1, 2]))])]
    elif op == "format_witnesses":
        a = [r.choice([list, list, tuple])(witness(w) for _ in range(r.randrange(5))) if r.random() < .8 else some(w)]
    elif op == "process_tokens":
        a = [some(w)]
    elif op == "_process_tokens":
        a = [[token(w) for _ in range(r.randrange(9))] if r.random() < .85 else some(w)]
    elif op == "__getattr__":
        m.__name__ = "tabnanny" if r.random() < .9 else r.choice(["a'b", None])
        a = ["__version__" if r.random() < .4 else r.choice(["x", "", "it's", "\xe9"]) if r.random() < .7 else some(w)]
    elif op == "nag.__init__" or op.startswith("get_"):
        e = Exception.__new__(Nag)
        for n in "lineno", "msg", "line":
            if op != "nag.__init__" and r.random() < .9:
                setattr(e, n, some(w))
        names += ["self." + n for n in ("lineno", "msg", "line")]
        a = [some(w) for _ in range(3)] if op == "nag.__init__" else []
        f = getattr(e, op.removeprefix("nag."))
    else:
        cls = type("Whitespace", (Space,), {n: asked_for(w, n, lambda w: right(length(w)) if w.log[-1][0] == "self.longest_run_of_spaces" else level(w)) for n in METHODS if n != op})
        e = object.__new__(cls)
        f = getattr(e, op)
        fields = ["raw", "n", "nt", "norm", "is_simple"]
        names += ["self." + n for n in fields]
        if op != "__init__":
            c = norm(w)
            for n, x in zip(fields, ["", sum((i + 1) * k for i, k in enumerate(c[0])) + c[1], sum(c[0]), c, len(c[0]) <= 1 if r.random() < .5 else True]):
                if r.random() < .98:
                    setattr(e, n, x)
            w.sets = [(e, "self.", [lambda w: ("norm", norm(w)), lambda w: ("nt", w.rng.randrange(4)), lambda w: ("is_simple", w.rng.random() < .5)])]
        if op == "__init__":
            a = [blank(w) if r.random() < .75 else X.Word(w, blank(w)) if r.random() < 0 else r.choice([[" ", "\t"], ("\t", " ", "x"), b" \t", {" ": 1, "\t": 2}, ["  "], [some(w), " "], [" ", some(w), "\t"]]) if r.random() < .5 else some(w)]
            if r.random() < .1:
                Space.S, Space.T = r.choice([("x", "\t"), ("\t", " "), (32, 9)])
        elif op == "indent_level":
            a = [r.choice([1, 2, 3, 4, 8, 8, 1, 0, -1, -2, -7, True, 2 ** 64, -2 ** 63, -2 ** 63 - 1, -2 ** 64]) if r.random() < .9 else unlike(w, some, It)]
        elif op != "longest_run_of_spaces":
            a = [It(w) if r.random() < .95 else I.known(w)]
    for n, g in others.items():
        setattr(m, n, g)
    if op in METHODS or op == "__init__":
        m.Whitespace = Space
    if e is None:
        f = FIRST[op]
    given = [val(x) for x in a]
    attrs = [["sys." + n, val(v)] for n, v in vars(now).items() if n not in ("__name__", "exit")] + [["verbose", val(m.verbose)], ["filename_only", val(m.filename_only)], ["Whitespace.S", val(Space.S)], ["Whitespace.T", val(Space.T)], ["__name__", val(m.__name__)]]
    attrs += [["tokenize." + n, val(v)] for n, v in vars(m.tokenize).items() if type(v) is int]
    if e is not None:
        attrs += [["self." + n, val(v)] for n, v in vars(e).items()]
    bring_in = {"getopt": types.SimpleNamespace(error=getopt.error, getopt=call("getopt.getopt", lambda w: ([option(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .9 else thing(w), [name(w) for _ in range(w.rng.randrange(3))] if w.rng.random() < .9 else thing(w)) if w.rng.random() < .95 else thing(w), [getopt.error])),
                "warnings": types.SimpleNamespace(_deprecated=call("_deprecated"))}
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(m) or n not in bring_in:
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError, ModuleNotFoundError])
        return bring_in[n]
    attrs += w.more
    w.more = []
    w.log.clear()
    w.script.clear()
    w.bad, w.hashes, w.unm = max(bad, .1) if op == "check" and r.random() < .5 or op == "process_tokens" else bad, True, True
    w.ends = .2
    sys.set_int_max_str_digits(4300)
    raised = {}
    try:
        builtins.__import__ = bring
        try:
            x = f(*a)
        finally:
            builtins.__import__ = importer
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        sys.set_int_max_str_digits(0)
        if type(y) is Nag:
            raised = {"raised.lineno": y.lineno, "raised.msg": y.msg, "raised.line": y.line}
        res = ["exc", [k.__name__ for k in type(y).__mro__], "" if raised else val(str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    after = []
    for n in names:
        if n in raised:
            after.append([val(raised[n])])
        elif n.startswith("raised."):
            after.append(None)
        elif n.startswith("self."):
            after.append([val(vars(e)[n[5:]])] if n[5:] in vars(e) else None)
        else:
            after.append([val(getattr(m, n))])
    return {"mod": "textlibs", "fn": "tn.run", "op": op, "args": given, "attrs": attrs, "script": w.script, "names": names, "_py": [res, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
