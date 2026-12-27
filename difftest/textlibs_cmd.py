"""Differential test: Lib/cmd.py against lean/PyLean/TextLibs/Cm.

Each method of Cmd runs with a stand-in for `self`: every attribute, every method called on it, readline, inspect, input and the files are steps that write their arguments to a log and give something
chosen when the case is made; the model gets these outcomes as a tape and must give the same outcome and the same log. The source is not changed.

Usage: python3 difftest/textlibs_cmd.py --cases 20000 --seed 1
"""

import builtins
import cmd as REAL
from types import SimpleNamespace

import common

M = type(REAL)("cmd_under_test")
M.__dict__["__builtins__"] = dict(vars(builtins))
exec(compile(open(REAL.__file__).read(), REAL.__file__, "exec"), M.__dict__)
S = SimpleNamespace(rng=None, log=[], p=0, out=[], play=None, fn="", ident="")
T = lambda s: [ord(c) for c in s]
U = lambda t: "".join(map(chr, t))


def step(name, args=(), ints=(), make=lambda: None, raises=("ValueError", "TypeError", "OSError")):
    S.log.append([name, [T(a) for a in args], list(ints)])
    if S.play is not None:
        o = S.play.pop(0)
    else:
        o = {"raise": [S.rng.choice(raises), "x"]} if S.rng.random() < S.p else make()
        o = o if isinstance(o, dict) else {"v": o}
        S.out.append(o)
    if "raise" in o:
        raise getattr(builtins, o["raise"][0])(o["raise"][1])
    return o["v"]


def name(x):
    return "None" if x is None else x.n if isinstance(x, Obj) else '"' + x if isinstance(x, str) else "[]" if x == [] else 1 / 0


def obj(t):
    return None if U(t) == "None" else Obj(U(t))


ob = lambda: T(S.rng.choice(["o1", "o2", "o3"]))
flag = lambda: S.rng.random() < .5
unit = lambda f, *a, **k: step(f, *a, **k) and None


class Obj:
    def __init__(self, n):
        self.n = n

    def __bool__(self):
        return step("truth", [self.n], make=lambda: S.rng.random() < .3 if S.fn == "cmdloop" else flag())

    def __str__(self):
        return U(step("text", [self.n], make=lambda: T(word())))

    def __call__(self, *a):
        if not a:
            return unit("call0", [self.n], raises=["AttributeError", "OSError"])
        if len(a) == 1:
            return obj(step("call", [self.n, name(a[0])], make=ob))
        return obj(step("comp", [self.n, a[0], a[1]], a[2:], make=ob))

    def __getitem__(self, i):
        return obj(step("item", [self.n], [i], make=lambda: ob() if flag() else {"raise": ["IndexError", "no"]}))

    @property
    def __doc__(self):
        return Obj(U(step("doc", [self.n], make=ob, raises=["AttributeError", "OSError"])))


class Queue:
    def __bool__(self):
        self.x = step("pop", make=lambda: T(rline()) if S.rng.random() < .3 else None)
        return self.x is not None

    def pop(self, i):
        assert i == 0
        return U(self.x)


def word():
    return S.rng.choice(["", "a", "help", "do", "x y", "é", "help", "quit"])


def rline():
    r = S.rng
    s = r.choice(["", "", " ", "\t"]) + r.choice(["", "?", "!", "", "", "??", "! ", "."]) + word() + r.choice(["", " ", "  ", "-", "=1 "]) + r.choice(["", "x", " y z", "EOF"]) + r.choice(["", "\n", "\r\n", " \n", "\n\r", "\r"])
    return "EOF" if r.random() < .1 else s


TEXTS = {"prompt": ["(Cmd) ", ""], "doc_leader": ["", "lead"], "doc_header": ["doc", ""], "misc_header": ["misc"], "undoc_header": ["un"], "ruler": ["=", "", "-="], "lastcmd": ["", "last", "x y"], "completekey": ["tab", "tab", "", "f1"]}
names = lambda: [T(S.rng.choice(["do_", "do_", "help_", "x", "do", "complete_", "help_do_"]) + S.rng.choice(["a", "b", "ab", "", "c", "abc", "help"])) for _ in range(S.rng.choice([0, 1, 3, 6, 12]))]
STDOUT = SimpleNamespace(write=lambda t: unit("out", [t], raises=["OSError", "AttributeError"]), flush=lambda: unit("flush"))
STDIN = SimpleNamespace(readline=lambda: U(step("readline", make=lambda: T(rline()))))


def parse(l):
    r = step("parse", [l], make=lambda: [None if S.rng.random() < .15 else T(word()), None if S.rng.random() < .15 else T(word()), T(rline().strip() if flag() else S.rng.choice(["EOF", "", "a b"]))])
    return tuple(None if x is None else U(x) for x in r)


METHODS = {
    "preloop": lambda: unit("preloop"), "postloop": lambda: unit("postloop"), "precmd": lambda l: U(step("precmd", [l], make=lambda: T(rline()))), "onecmd": lambda l: obj(step("onecmd", [l], make=ob)),
    "postcmd": lambda s, l: obj(step("postcmd", [name(s), l], make=ob)), "parseline": parse, "emptyline": lambda: obj(step("emptyline", make=ob)), "default": lambda l: obj(step("default", [l], make=ob)),
    "get_names": lambda: list(map(U, step("names", make=names))), "print_topics": lambda h, l, a, b: unit("topics", [h, *l], [a, b]), "columnize": lambda l, w: unit("columns", l, [w])}


class Self:
    def __getattribute__(self, n):
        if n == "__class__":
            return Self
        if n == "identchars":
            return S.ident
        if n == "stdout":
            return STDOUT
        if n == "stdin":
            return STDIN
        if n == "cmdqueue":
            return QUEUE
        if n == "use_rawinput":
            return step("raw", make=flag)
        if n in TEXTS:
            return U(step("attr", [n], make=lambda: T(S.rng.choice(TEXTS[n]))))
        if n in METHODS:
            return METHODS[n]
        if n == "completenames" and S.fn == "complete_help":
            return lambda *a: list(map(U, step("cnames", a, make=lambda: [T(word()) for _ in range(S.rng.randrange(4))])))
        if n == "nohelp":
            return type("N", (), {"__mod__": lambda s, a: U(step("nohelp", a, make=lambda: T("no " + a[0])))})()
        if n == "do_shell" and S.fn == "parseline":
            if step("shell", make=flag):
                return 1
            raise AttributeError
        none = S.fn == "onecmd"
        return obj(step("attr", [n], make=lambda: {"raise": ["AttributeError", "no"]} if S.rng.random() < .35 and n[:3] in ("do_", "hel", "com") and n not in ("complete", "completion_matches") else T("None") if none and S.rng.random() < .2 else ob(),
                        raises=["OSError", "AttributeError"]))

    def __setattr__(self, n, v):
        unit("set", [n, name(v)])


NUM = lambda n: lambda: step(n, make=lambda: S.rng.randrange(6))
READLINE = type("R", (), {
    "backend": property(lambda s: U(step("backend", make=lambda: T(S.rng.choice(["readline", "editline"])), raises=["AttributeError", "ImportError"]))), "get_completer": staticmethod(lambda: obj(step("getcompleter", make=ob))),
    "set_completer": staticmethod(lambda o: unit("setcompleter", [name(o)])), "parse_and_bind": staticmethod(lambda t: unit("bind", [t], raises=["ImportError", "OSError"])),
    "get_line_buffer": staticmethod(lambda: U(step("buffer", make=lambda: T(rline())))), "get_begidx": staticmethod(NUM("beg")), "get_endidx": staticmethod(NUM("end"))})()


def imports(n, *a):
    if n == "readline":
        step("imp", make=lambda: {"raise": ["ImportError", "no"]} if S.rng.random() < .15 else None, raises=["ImportError", "OSError", "ModuleNotFoundError"])
        return READLINE
    assert n == "inspect"
    step("impinspect", raises=["ImportError", "AttributeError"])
    return SimpleNamespace(cleandoc=lambda d: U(step("clean", [name(d)], make=lambda: T(word()) if S.rng.random() < .7 else {"raise": ["AttributeError", "None"]}, raises=["AttributeError", "OSError"])))


M.__dict__["__builtins__"].update(__import__=imports, input=lambda p: U(step("input", [p], make=lambda: T(rline()) if S.rng.random() < .9 else {"raise": ["EOFError", ""]}, raises=["EOFError", "KeyboardInterrupt"])),
                                  dir=lambda c: list(map(U, step("dir", make=names))))
M.sys = type("Y", (), {"stdin": property(lambda s: obj(step("sysin", make=ob))), "stdout": property(lambda s: obj(step("sysout", make=ob)))})()
C = M.Cmd
me, QUEUE = Self(), Queue()
texts = lambda l: [T(x) for x in l]


def completehelp(t, r):
    x = C.complete_help(me, U(t), *map(U, r))
    assert len(x) == len(set(x))
    return texts(sorted(x))


opt = lambda x: None if x is None else T(x)
res = lambda o: T(name(o))
FNS = {
    "init": lambda k, i, o: C.__init__(me, obj(k), obj(i), obj(o)), "cmdloop": lambda i: C.cmdloop(me, obj(i)), "precmd": lambda l: T(C.precmd(me, U(l))), "postcmd": lambda s, l: res(C.postcmd(me, obj(s), U(l))),
    "preloop": lambda: C.preloop(me), "postloop": lambda: C.postloop(me), "parseline": lambda l: [opt(x) for x in C.parseline(me, U(l))], "onecmd": lambda l: res(C.onecmd(me, U(l))), "emptyline": lambda: res(C.emptyline(me)),
    "default": lambda l: C.default(me, U(l)), "completedefault": lambda: C.completedefault(me, 1, 2), "completenames": lambda t: texts(C.completenames(me, U(t), 1)), "complete": lambda t, s: res(C.complete(me, U(t), s)),
    "get_names": lambda: texts(C.get_names(me)), "complete_help": completehelp, "do_help": lambda a: C.do_help(me, U(a)), "print_topics": lambda h, l, w: C.print_topics(me, U(h), list(map(U, l)), 15, w),
    "columnize": lambda l, w: C.columnize(me, [5 if x is None else U(x) for x in l], w)}


def execute(c):
    S.log, S.fn, S.ident = [], c["fn"][3:], U(c["ident"])
    try:
        r = {"ok": FNS[S.fn](*c["args"])}
    except BaseException as e:
        r = [type(e).__name__, str(e)]
    return {"ok": [r, S.log]}


def run_python(c):
    S.play = [dict(o) for o in c["tape"]]
    r = execute(c)
    assert not S.play
    return r


def gen_case(rng):
    S.rng = rng
    f = rng.choice([*FNS, "cmdloop", "cmdloop", "parseline", "parseline", "onecmd", "complete", "do_help", "do_help", "do_help", "columnize", "columnize", "columnize"])
    o = lambda: T(rng.choice(["None", "o1", "o2"]))
    w = lambda k: T("".join(rng.choice("abcé") for _ in range(rng.randrange(k))))
    k = rng.choice([1, 3, 9])
    items = [w(k) for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 13, 30]))]
    if rng.random() < .1:
        items = [x if rng.random() < .7 else None for x in items]
    args = {"init": lambda: [T(rng.choice(["None", "o1"])), o(), o()], "cmdloop": lambda: [o()], "precmd": lambda: [T(rline())], "postcmd": lambda: [o(), T(rline())], "parseline": lambda: [T(rline())], "onecmd": lambda: [T(rline())],
            "default": lambda: [T(rline())], "completenames": lambda: [T(rng.choice(["", "a", "ab", "x"]))], "complete": lambda: [T(word()), rng.choice([0, 0, 0, 1, -1])], "complete_help": lambda: [T(rng.choice(["", "a", "do"])), texts(["b", "c"][:rng.randrange(3)])],
            "do_help": lambda: [T(rng.choice(["", "a", "x y"]))], "print_topics": lambda: [T(rng.choice(["head", ""])), texts(["a", "bc"][:rng.randrange(3)]), rng.choice([80, 0, 5])],
            "columnize": lambda: [items, rng.choice([80, 80, 10, 20, 5, 0, 1, 40, -1, -3])]}
    c = dict(mod="textlibs", fn="cm." + f, args=args.get(f, list)(), ident=T(rng.choice([M.IDENTCHARS, M.IDENTCHARS, "", "ax-"])))
    S.p, S.play, S.out = rng.choice([0, 0, 0, .05, .2]), None, []
    execute(c)
    c["tape"] = S.out
    return c


if __name__ == "__main__":
    common.main(gen_case, run_python)
