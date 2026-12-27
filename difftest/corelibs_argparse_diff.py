"""Differential test of Lib/argparse.py against lean/PyLean/CoreLibs/ArgMod/.

Usage: python3 difftest/corelibs_argparse_diff.py [--cases N] [--seed S]

`parse`: a parser made with random calls of the public methods (options of every action and nargs, positionals, groups, subparsers, defaults), then
parse_args, parse_known_args, parse_intermixed_args or parse_known_intermixed_args on random words. Compared are the result or the exception, the namespace also
after an exception, and the log of every call of something outside: type functions, actions of the user, containers, copies, files, repr() and str() of objects, and
error(), exit(), print_help() and _warning() of the parser. Any of these calls may raise.

`build`: a list of random calls of add_argument, add_argument_group, add_mutually_exclusive_group, set_defaults, get_default, add_subparsers and ArgumentParser itself,
register for types, with parents (also what is no parser), parser_class, action, prefix_chars and argument_default of groups, on random containers. Compared are the result or exception of each call, the warnings and what _prog_name asks for, and at the end every action, container and shared list.

`small`: repr() of an object, Namespace, FileType, _prog_name, __getattr__, the printing methods, error, exit, _warning and add_parser, with their calls of the outside.

`help`: HelpFormatter and its subclasses, filled by random calls; the results of textwrap are taken from CPython.
"""

import argparse
import builtins
import difflib
import re
import os
import sys

import common

A = argparse
S = A.SUPPRESS
LOG = None
TABLE = {}


def cps(s):
    return [ord(c) for c in s]


def I(s):
    """The one str object with this text."""
    return TABLE.setdefault(s, s)


class World:
    def __init__(self, fails, files, argv):
        self.log, self.fails, self.files = [], dict(fails), {k: v for k, v in files}
        self.argv = argv

    def op(self, name):
        self.log.append(name)
        k = self.fails.get(len(self.log))
        if k == "UnicodeDecodeError":
            e = UnicodeDecodeError("utf-8", b"x", 0, 1, "x")
            e.boom = True
            raise e
        if k == "ArgumentError":
            raise A.ArgumentError(None, "boom")
        if k == "ArgumentTypeError":
            raise A.ArgumentTypeError("boom")
        if k == "SystemExit":
            raise SystemExit(7)
        if k:
            raise getattr(builtins, k)("boom")


def show(v):
    if v is None or v is True or v is False:
        return str(v)
    if isinstance(v, int):
        return str(int(v))
    if isinstance(v, str):
        return str(cps(v))
    if isinstance(v, list):
        return "L[" + ", ".join(map(show, v)) + "]"
    return f"{v.kind}{v.i}"


class Obj:
    kind = "o"
    value = False

    def __init__(self, i):
        self.i = i

    def __repr__(self):
        LOG.op(f"repr {self.kind}{self.i}")
        return f"<R{self.i}>"

    def __str__(self):
        LOG.op(f"str {self.kind}{self.i}")
        return f"S{self.i}"

    def __eq__(self, o):
        # `v in choices`: the item of the choices is shown
        LOG.op(f"eq {show(o if self.value else self)}")
        return type(self) is type(o) and self.i == o.i

    __hash__ = None


class Ty(Obj):
    kind = "ty"
    __hash__ = object.__hash__

    def __call__(self, s):
        LOG.op(f"call {self.i} {cps(s)}")
        i = self.i
        if i == 0:
            if s and all(c in "0123456789" for c in s):
                return int(s)
            raise ValueError("no")
        if i == 1:
            if s[:1] == "a":
                raise A.ArgumentTypeError("bad: " + s)
            return [s]
        if i == 2:
            if not s:
                raise TypeError("empty")
            return len(s)
        if i == 3:
            if s[:1] == "b":
                raise RuntimeError("b")
            r = Obj(len(s))
            r.value = True
            return r
        if i == 4:
            if len(s) == 1:
                e = A.ArgumentError(None, s)
                e.argument_name = "own"
                raise e
            return s + s
        if i == 5:
            return S
        if i == 6:
            if s[:1] == "c":
                raise UnicodeDecodeError("utf-8", b"x", 0, 1, "c")
            return len(s) % 2 == 1
        return None

    def __getattr__(self, n):
        if n == "__name__":
            LOG.op(f"name {self.i}")
            if self.i % 2 == 0:
                return f"ty{self.i}"
        raise AttributeError(n)


class Cont(Obj):
    """A container of choices."""
    kind = "cont"

    def __contains__(self, v):
        LOG.op(f"contains {self.i} {show(v)}")
        return isinstance(v, str) and len(v) == self.i

    def __iter__(self):
        LOG.op(f"iter {self.kind}{self.i}")
        return iter(["x", "yy"] if self.i % 2 == 0 else [1, "yy"])

    def __bool__(self):
        LOG.op(f"bool {self.i}")
        return self.i % 3 != 0


class Items(Obj):
    """A default for append, extend and count that is no list."""
    kind = "items"

    def __copy__(self):
        LOG.op(f"copy {self.i}")
        return self

    def append(self, v):
        LOG.op(f"append {self.i} {show(v)}")

    def extend(self, v):
        LOG.op(f"extend {self.i} {show(v)}")

    def __add__(self, n):
        LOG.op(f"add {self.i}")
        return Items(self.i + 1)

    def __iter__(self):
        LOG.op(f"iter {self.kind}{self.i}")
        return iter(["x", "yy"] if self.i % 2 == 0 else [1, "yy"])


class UAct(A.Action):
    n = 0

    def __call__(self, parser, namespace, values, option_string=None):
        LOG.op(f"action {self.n} {parser.num} {cps(self.dest)} {show(values)} {'None' if option_string is None else cps(option_string)}")
        if self.n == 0:
            setattr(namespace, self.dest, [values, option_string])
        elif self.n == 1:
            raise A.ArgumentError(self, "refused")
        else:
            namespace.extra = values


UACTS = [type(f"U{i}", (UAct,), {"n": i}) for i in range(3)]


class Fmt(A.HelpFormatter):
    """For --version alone: the text that it prints."""


class P(A.ArgumentParser):
    count = 0

    def __init__(self, *a, **k):
        self.num = P.count
        P.count += 1
        ALL.append(self)
        super().__init__(*a, **k)
        self.register("type", "num", Ty(0))

    def error(self, m):
        LOG.op(f"error {self.num} {cps(m)}")
        if self.num % 4 != 3:
            raise SystemExit(2)

    def _warning(self, m):
        LOG.op(f"warning {self.num} {cps(m)}")

    def print_help(self, file=None):
        LOG.op(f"help {self.num}")

    def exit(self, status=0, message=None):
        LOG.op(f"exit {self.num}")
        if self.num % 4 != 3:
            raise SystemExit(status)

    def _get_formatter(self, file=None):
        return Text() if LOG is not None and LOG.on else super()._get_formatter(file)

    def _print_message(self, m, file=None):
        LOG.op(f"text {self.num} {cps(m)}")

    def convert_arg_line_to_args(self, s):
        LOG.op(f"convert {self.num} {cps(s)}")
        return [I(x) for x in s[1:].split(",")] if s[:1] == "!" else [s]


class Text:
    def add_text(self, t):
        self.t = t

    def format_help(self):
        return self.t


ALL = []


class File:
    def __init__(self, name):
        LOG.op(f"open {cps(name)}")
        if name not in LOG.files:
            raise FileNotFoundError("no file " + name)
        self.name = name

    def __enter__(self):
        return self

    def __exit__(self, *a):
        LOG.op(f"close {cps(self.name)}")

    def read(self):
        return "".join(x + "\n" for x in LOG.files[self.name])


A.open = lambda name, encoding=None, errors=None: File(name)
# any function would do for the suggestion; this one is easy to say
difflib.get_close_matches = lambda v, l, n: [c for c in l if c[:1] == v[:1]][:1]

NAMES = ["--foo", "--foobar", "--fo", "--no-x", "--bar", "-f", "-b", "-x", "-xy", "-foo", "-1", "-.5", "--b=c", "-v", "+p", "++plus", "+q", "-", "--", "-x=y", "--s p", "--ba-z"]
WORDS = ["a", "b", "c1", "12", "3", "", "-", "--", "-1", "-.5", "-1a", "-9", "- x", "-z", "--zz", "--zz=1", "--f", "--fo", "--foo", "--foo=", "--foo=1", "--fooba", "--fooba=a", "--b", "--b=c", "--b=c=d",
         "-f", "-f1", "-f=1", "-fx", "-xf", "-xb1", "-xfb=q", "-xyz", "-xy", "-xz", "-x=1", "-x-f", "-x=", "-fo", "-foo", "-foo=2", "-b", "-bx", "-vv", "-vvv", "-vxf", "-h", "--help", "--h", "+p", "+pq", "+p1", "++pl", "++plus=3",
         "+", "++", "--s p", "--s p=1", "--s x", "x y", "-x y", "sub", "sb", "two", "@f1", "@f2", "@no", "%f1", "x", "yy", "Qd", "7", "-\u0661", "--no", "--no-x", "--no-foo", "--ba-z", "--ba", "-=", "-=1", "-x=y", "a=b"]
FAILS = ["ValueError", "TypeError", "OSError", "ArgumentError", "ArgumentTypeError", "RuntimeError", "SystemExit", "UnicodeDecodeError"]


def some_value(rng, kind=None):
    r = rng.random()
    if r < 0.35:
        return None
    if r < 0.6:
        return I(rng.choice(["7", "Qd", "aQ", "bQ", "", "x", "cQ"]))
    if r < 0.7:
        return rng.choice([0, 5, True, False, -1])
    if r < 0.82:
        return rng.choice([[], ["p"], [1, None]])
    if r < 0.9:
        return S
    return Items(rng.randrange(3))


def add(rng, c, depth, i):
    kw = {}
    opt = rng.random() < 0.62
    args = []
    if opt:
        args = [I(x) for x in rng.sample(NAMES[:-6] if rng.random() < 0.8 else NAMES, rng.choice([1, 1, 2, 3]))]
        if rng.random() < 0.3 or any(not x.strip("-+") for x in args):
            kw["dest"] = I(rng.choice(["d", "e", "dd-x", S if rng.random() < 0.2 else "f"]))
    else:
        args = [I(rng.choice(["p1", "p2", "p3", "d", S if rng.random() < 0.2 else "q"]))]
    act = rng.choice(["store"] * 9 + ["store_const", "store_true", "store_false", "append", "append", "append_const", "count", "extend", "help", "version", A.BooleanOptionalAction] + UACTS) if opt else rng.choice(
        ["store"] * 9 + ["append", "extend"] + UACTS)
    if act != "store" or rng.random() < 0.3:
        kw["action"] = act
    takes = act in ("store", "append", "extend") or act in UACTS
    if takes and rng.random() < 0.65:
        kw["nargs"] = rng.choice(["?", "?", "*", "*", "+", "+", 1, 2, 2, 3, "...", "A...", S] + ([0] if act in UACTS else []))
    if (takes and kw.get("nargs") == "?" or act in ("store_const", "append_const")) and rng.random() < 0.6:
        kw["const"] = some_value(rng)
    if takes and rng.random() < 0.45:
        kw["type"] = Ty(rng.randrange(8)) if rng.random() < 0.85 else "num"
    if takes and rng.random() < 0.25:
        kw["choices"] = rng.choice([["a", "b", "12"], "abc", [1, 12, 3], [["a"]], Cont(rng.randrange(4)), [], ["yy", 1, None, True], [Obj(1), Obj(2)], ["x", "yy", "-1"]])
    if act not in ("help", "version") and rng.random() < 0.4 or act in ("append", "extend", "count") and rng.random() < 0.3:
        kw["default"] = some_value(rng)
    if opt and act not in ("help", "version") and rng.random() < 0.15:
        kw["required"] = True
    if rng.random() < 0.15:
        kw["deprecated"] = True
    if act == "version" and rng.random() < 0.9:
        kw["version"] = "V1"
    if rng.random() < 0.2:
        kw["help"] = S
    if takes and rng.random() < 0.15:
        kw["metavar"] = rng.choice(["M", ("M", "N"), S, "", ("Z",)])
    c.add_argument(*args, **kw)


def build(rng, p, depth):
    conts = [p]
    for _ in range(rng.randrange(0, 7)):
        try:
            r = rng.random()
            if r < 0.12:
                conts.append(p.add_mutually_exclusive_group(required=rng.random() < 0.3))
            elif r < 0.17:
                conts.append(p.add_argument_group("g"))
            elif r < 0.27 and depth < 2:
                k = {}
                if rng.random() < 0.6:
                    k["dest"] = rng.choice(["cmd", "d"])
                if rng.random() < 0.3:
                    k["required"] = True
                if rng.random() < 0.2:
                    k["metavar"] = "CMD"
                s = p.add_subparsers(**k)
                for n in rng.sample(["sub", "two", "x", "12"], rng.randrange(0, 4)):
                    q = s.add_parser(n, **parser_kw(rng), aliases=rng.sample(["sb", "s2"], rng.randrange(2)), deprecated=rng.random() < 0.2)
                    build(rng, q, depth + 1)
            elif r < 0.33:
                p.set_defaults(**{rng.choice(["d", "zz", "foo"]): some_value(rng)})
            else:
                add(rng, rng.choice(conts), depth, 0)
        except (ValueError, TypeError, A.ArgumentError, IndexError):
            pass


def parser_kw(rng):
    kw = {"prog": "prog", "add_help": rng.random() < 0.5}
    if rng.random() < 0.25:
        kw["prefix_chars"] = rng.choice(["-+", "+", "-/"])
    for k, pr in (("allow_abbrev", 0.2), ("exit_on_error", 0.4), ("suggest_on_error", 0.3)):
        if rng.random() < pr:
            kw[k] = False
    if rng.random() < 0.25:
        kw["fromfile_prefix_chars"] = rng.choice(["@", "@%"])
    if rng.random() < 0.1:
        kw["argument_default"] = some_value(rng)
    if rng.random() < 0.4:
        kw["conflict_handler"] = "resolve"
    return kw


KINDS = [(A._StoreTrueAction, "storeConst"), (A._StoreFalseAction, "storeConst"), (A._StoreConstAction, "storeConst"), (A._StoreAction, "store"), (A._ExtendAction, "extend"), (A._AppendAction, "append"),
         (A._AppendConstAction, "appendConst"), (A._CountAction, "count"), (A._HelpAction, "help"), (A._VersionAction, "version"), (A._SubParsersAction, "parsers"), (A.BooleanOptionalAction, "boolean")]


def val(v):
    if v is None or isinstance(v, (bool, int)):
        return v
    if isinstance(v, str):
        return {"s": cps(v)}
    if isinstance(v, list):
        return {"l": [val(x) for x in v]}
    return {"o": v.kind, "i": v.i}


def dump_action(a, i):
    kind = a.n if isinstance(a, UAct) else next(k for c, k in KINDS if isinstance(a, c))
    subs = a._name_parser_map if kind == "parsers" else {}
    return {"id": i, "kind": kind, "opts": [cps(o) for o in a.option_strings], "dest": cps(a.dest), "nargs": a.nargs, "const": val(a.const), "default": val(a.default),
            "type": None if a.type is None else {"o": "tystr", "i": 0} if a.type == "num" else val(a.type), "choices": val(list(a.choices) if isinstance(a.choices, dict) else a.choices), "required": bool(a.required),
            "help": None if a.help is None else cps(a.help), "metavar": None if a.metavar is None else {"t": [cps(x) for x in a.metavar]} if isinstance(a.metavar, tuple) else cps(a.metavar),
            "deprecated": bool(a.deprecated), "neg": [cps(o) for o in getattr(a, "neg_option_strings", [])], "version": cps(a.version) if getattr(a, "version", None) is not None else None,
            "subs": [[cps(k), v.num] for k, v in subs.items()], "subDepr": [cps(x) for x in getattr(a, "_deprecated", ())]}


def dump(p):
    acts = list(p._actions)
    for a in p._option_string_actions.values():
        if a not in acts:
            acts.append(a)
    for g in p._mutually_exclusive_groups:
        for a in g._group_actions:
            if a not in acts:
                acts.append(a)
    ids = {id(a): i for i, a in enumerate(acts)}
    return {"id": p.num, "chars": cps(p.prefix_chars), "all": [dump_action(a, i) for i, a in enumerate(acts)], "acts": [ids[id(a)] for a in p._actions],
            "map": [[cps(k), ids[id(a)]] for k, a in p._option_string_actions.items()], "neg": bool(p._has_negative_number_optionals),
            "mutex": [{"required": bool(g.required), "acts": [ids[id(a)] for a in g._group_actions]} for g in p._mutually_exclusive_groups],
            "defaults": [[cps(k), val(v)] for k, v in p._defaults.items()], "abbrev": p.allow_abbrev, "exit": p.exit_on_error, "suggest": p.suggest_on_error,
            "fromfile": None if p.fromfile_prefix_chars is None else cps(p.fromfile_prefix_chars)}


CASES = {}


class NoCall(Obj):
    """No callable, but fit for a dict."""
    value = True
    __hash__ = object.__hash__


class Made(A.Action):
    """Classes of the user, as their constructor sees them."""
    n = 0

    def __init__(self, option_strings, dest, **kw):
        LOG.op(f"make {self.n}")
        if self.n == 1:
            kw["nargs"] = 0
        super().__init__([] if self.n == 2 else option_strings, dest, **kw)


class SubAct(A._SubParsersAction):
    n = 3

    def __init__(self, option_strings, **kw):
        LOG.op("make 3")
        super().__init__(option_strings, **kw)


MADE = [type(f"M{i}", (Made,), {"n": i}) for i in range(3)]
TYS, NOCALL = [Ty(i) for i in range(8)], [NoCall(i) for i in range(5)]
CONTS, ACTS = [], []
real_init, real_check = A._ActionsContainer.__init__, A._ActionsContainer._check_help


def init(self, *a, **k):
    real_init(self, *a, **k)
    CONTS.append(self)


def check(self, action):
    real_check(self, action)
    ACTS.append(action)


class Check:
    """The formatter that checks a metavar and a help text."""

    def _format_args(self, action, default):
        LOG.op(f"args {cps(action.dest)}")

    def _expand_help(self, action):
        LOG.op(f"expand {cps(action.dest)}")


class Usage:
    kind, n = "fmt", 0

    def __init__(self, prog):
        self.prog = prog

    def _set_color(self, c):
        assert c is False

    def add_usage(self, usage, actions, groups, prefix):
        assert usage is None and prefix == ""
        self.t = f"usage fmt{self.n} {show(self.prog)} {[ACTS.index(a) for a in actions]} {[CONTS.index(g) for g in groups]}"

    def format_help(self):
        LOG.op(self.t)
        return "\n U  "


class Usage1(Usage):
    n = 1


class Q(A.ArgumentParser):
    kind, n = "Q", 0

    def _get_validation_formatter(self):
        return Check()


class Q1(Q):
    n = 1


def bval(v):
    if v is A.FileType:
        return {"o": "ft", "i": 0}
    if v is A.BooleanOptionalAction:
        return {"o": "bool", "i": 0}
    if isinstance(v, type):
        return {"o": getattr(v, "kind", "cls") if not issubclass(v, A.Action) else "cls", "i": v.n}
    return val(v)


def gen_kw(rng):
    kw = {}

    def put(p, n, l):
        if rng.random() < p:
            v = rng.choice(l)
            kw[n] = v() if callable(v) and not isinstance(v, (type, Obj)) else v
    act = rng.choice(["store"] * 4 + ["store_const", "store_true", "store_false", "append", "append_const", "count", "extend", "help", "version", None, A.BooleanOptionalAction] + MADE + ["parsers", SubAct])
    subs = act in ("parsers", SubAct)
    put(0.6, "action", [act])
    put(0.03, "action", ["stor", 3, [], NOCALL[1]])
    put(0.25, "dest", ["d", "e-x", "foo", "", "p", S])
    p = 0.03 if subs else 0.1 if act in ("store_const", "store_true", "store_false", "append_const", "count", "help", "version", A.BooleanOptionalAction) else 1
    put(0.4 * p, "nargs", ["?", "*", "+", 1, 2, 0, False, "...", "A...", S, NOCALL[4]])
    put(0.2 * p if act not in ("store_const", "append_const") else 0.5, "const", [1, "c", None])
    put(0.3 * p if subs else 0.3, "default", [None, 1, "x", [], S])
    put(0.35 * p, "type", [None, TYS[1], TYS[2], A.FileType, "int", "hex", "hex", "hex", 3, 1, [], NOCALL[2]])
    put(0.1 * p, "choices", [["a"], "ab", None])
    put(0.2, "required", [True, True, False, 0, 1])
    put(0.4, "help", [None, "", "h", "%(x)s", S])
    put(0.2 * p, "metavar", [None, "M"])
    put(0.15 * p if subs else 0.15, "deprecated", [True, False])
    put(0.9 if subs else 0.01, "prog", ["pr", None])
    put(0.9 if subs else 0.01, "parser_class", [Q, Q1, "x", None])
    put(0.7 if act == "version" else 0.02, "version", ["1", None])
    return kw


def gen_build(rng):
    names = ["-f", "--foo", "--foo-bar", "-foo", "-x", "-xy", "--x", "-1", "-.5", "+p", "++plus", "+", "-", "--", "---", "--no-a", "-no", "/a", "-a-b"]
    ops = []

    def parser():
        return {"op": "parser", "chars": rng.choice(["-"] * 5 + ["-+", "+-", "+", "/", ""]), "argdef": rng.choice([None] * 4 + [5, S, "ad"]), "handler": rng.choice(["error"] * 4 + ["resolve"] * 5 + ["bad"]),
                "help": rng.random() < 0.5, "parents": [-1 if (r := rng.random()) < 0.07 else 100 + rng.randrange(60) if r < 0.14 else rng.randrange(9) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))] if ops else [], "desc": rng.choice([None, "D"]),
                "prog": rng.choice([None, "prog", "", "p q"]), "usage": rng.choice([None, "u", 1]), "epilog": rng.choice([None, "e", []]), "formatter": rng.choice([Usage, Usage1]), "fromfile": rng.choice([None, "@", "@%"]), "cls": rng.choice([Q, Q1]),
                **{n: rng.choice([True, True, False, 0, None]) for n in ("abbrev", "exit", "suggest", "color")}}
    ops.append(parser())
    for _ in range(rng.randrange(1, 15)):
        r, c = rng.random(), rng.randrange(60)
        if r < 0.6:
            if rng.random() < 0.72:
                args = [rng.choice(names) for _ in range(rng.choice([1, 1, 1, 2, 2, 3]))] if rng.random() < 0.95 else rng.choice([["-x", ""], ["-x", "p"], ["p", "q"]])
            else:
                args = [rng.choice(["p", "q", "foo", "d-e"])] if rng.random() < 0.8 else rng.choice([[], [""]])
            kw = gen_kw(rng)
            if not args and "dest" not in kw and rng.random() < 0.8:
                kw["dest"] = "pd"
            ops.append({"op": "arg", "c": c, "args": args, "kw": kw})
        elif r < 0.7:
            ops.append({"op": "group", "c": c, "title": rng.choice([None, "g", "h", "options"]), "desc": rng.choice([None, "D"]), "handler": rng.choice([None, None, None, "error", "resolve", "bad"]),
                        **({"chars": rng.choice(["-", "+", "/-", ""])} if rng.random() < 0.3 else {}), **({"argdef": rng.choice([None, 6, "gd"])} if rng.random() < 0.3 else {})})
        elif r < 0.8:
            ops.append({"op": "mutex", "c": c, "required": rng.random() < 0.5})
        elif r < 0.83:
            ops.append({"op": "reg", "c": c, "v": rng.choice(["hex", "hex", "hex", "int", 1, True, None, NOCALL[2], []]), "o": rng.choice([TYS[1], TYS[2], TYS[2], TYS[3], A.FileType, "y", 3, None, NOCALL[3], [1]])})
        elif r < 0.86:
            ops.append({"op": "set", "c": c, "kw": {rng.choice(["d", "foo", "p", "x"]): rng.choice([None, 1, "s"]) for _ in range(2)}})
        elif r < 0.9:
            ops.append({"op": "get", "c": c, "dest": rng.choice(["d", "foo", "p", "x", "help"])})
        elif r < 0.95:
            kw = {}
            for n, l in (("title", ["t", None]), ("description", ["D", None]), ("prog", ["pr", None]), ("dest", ["cmd"]), ("required", [True, False]), ("help", ["h", None, ""]), ("metavar", ["M"]), ("bad", [1]),
                         ("parser_class", [Q, Q1, "x", None]), ("action", ["parsers", SubAct, SubAct, SubAct, MADE[0], "store", "nope", None, [], NOCALL[1]])):
                if rng.random() < (0.3 if n != "bad" else 0.04):
                    kw[n] = rng.choice(l)
            ops.append({"op": "subs", "c": c, "kw": kw})
        else:
            ops.append(parser())
    fails = [(rng.randrange(1, 12), rng.choice(FAILS + ["KeyError"]))] if rng.random() < 0.3 else []
    argv0 = rng.choice(["/a/b.py", "b.py", ""])
    host = {"argv0": argv0, "spec": None if rng.random() < 0.3 else (rng.choice(["__main__", "m", "m.__main__"]), rng.choice([argv0, argv0, "/o"])), "none": rng.choice([{}, {"__main__": 1}])}
    k = len(CASES)
    CASES[k] = (ops, fails, host)

    def js(o):
        o = dict(o)
        for n in ("args", ):
            if n in o:
                o[n] = [cps(x) for x in o[n]]
        for n in ("chars", "handler", "title", "dest", "prog"):
            if n in o:
                o[n] = None if o[n] is None else cps(o[n])
        if "kw" in o:
            o["kw"] = [[n, bval(v)] for n, v in o["kw"].items()]
        for n in ("argdef", "desc", "usage", "epilog", "formatter", "fromfile", "abbrev", "exit", "suggest", "color", "cls", "v", "o"):
            if n in o:
                o[n] = bval(o[n])
        return o
    return {"mod": "corelibs", "fn": "argparse.build", "n": k, "ops": [js(o) for o in ops], "argv0": cps(argv0), "spec": None if host["spec"] is None else [cps(x) for x in host["spec"]], "fails": fails, "files": [], "argv": []}


ATTRS = ["dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]


def run_build(c):
    global LOG
    import warnings
    ops, fails, host = CASES.pop(c["n"])
    LOG = World(fails, [], [])
    CONTS.clear()
    ACTS.clear()
    A._ActionsContainer.__init__, A._ActionsContainer._check_help = init, check
    old = A._sys, warnings.warn

    def warn(m, category=None, stacklevel=1, **k):
        LOG.op(f"warn {cps(m)} {category.__name__} {stacklevel}")
    A._sys, warnings.warn = Sys(host), warn
    out = []
    try:
        for o in ops:
            C = CONTS[o["c"] % len(CONTS)] if "c" in o and CONTS else None
            ps = [x for x in CONTS if isinstance(x, Q)]
            try:
                if o["op"] == "parser":
                    p = o["cls"](prog=o["prog"], usage=o["usage"], epilog=o["epilog"], fromfile_prefix_chars=o["fromfile"], allow_abbrev=o["abbrev"], exit_on_error=o["exit"], suggest_on_error=o["suggest"], color=o["color"], description=o["desc"], prefix_chars=o["chars"], argument_default=o["argdef"], conflict_handler=o["handler"], add_help=o["help"], formatter_class=o["formatter"],
                          parents=[object() if i == -1 else CONTS[i % len(CONTS)] if i >= 100 else ps[i % len(ps)] for i in o["parents"]] if ps else [])
                    r = CONTS.index(p)
                elif C is None:
                    r = None
                elif o["op"] == "arg":
                    r = ACTS.index(C.add_argument(*o["args"], **o["kw"]))
                elif o["op"] == "group":
                    r = CONTS.index(C.add_argument_group(o["title"], o["desc"], **({} if o["handler"] is None else {"conflict_handler": o["handler"]}), **({"prefix_chars": o["chars"]} if "chars" in o else {}), **({"argument_default": o["argdef"]} if "argdef" in o else {})))
                elif o["op"] == "reg":
                    r = C.register("type", o["v"], o["o"])
                elif o["op"] == "mutex":
                    r = CONTS.index(C.add_mutually_exclusive_group(required=o["required"]))
                elif o["op"] == "set":
                    r = C.set_defaults(**o["kw"])
                elif o["op"] == "get":
                    r = val(C.get_default(o["dest"]))
                elif isinstance(C, Q):
                    r = ACTS.index(C.add_subparsers(**o["kw"]))
                else:
                    r = None
                out.append({"ok": r})
            except (Exception, SystemExit) as e:
                out.append({"exc": exc(e)})
                if CONTS and isinstance(CONTS[-1], Q) and not hasattr(CONTS[-1], "prog"):
                    break  # _prog_name raised: nobody has this parser
        ai, ci = {id(a): i for i, a in enumerate(ACTS)}, {id(x): i for i, x in enumerate(CONTS)}
        acts = [{"opts": [cps(o) for o in a.option_strings], "attrs": [bval([] if isinstance(getattr(a, n), dict) else getattr(a, n)) for n in ATTRS], "owner": ci[id(a.container)] if hasattr(a, "container") else 0,
                 "cls": bval(getattr(a, "_parser_class", None)), "color": bval(getattr(a, "_color", None)), "more": val(getattr(a, "version", getattr(a, "_prog_prefix", None)))} for a in ACTS]
        kept = ["prog", "usage", "epilog", "formatter_class", "fromfile_prefix_chars", "add_help", "allow_abbrev", "exit_on_error", "suggest_on_error", "color"]
        conts = [{"kept": [bval(getattr(x, n, None)) for n in kept] + [cps(x.prefix_chars), val(x.argument_default)], "gacts": [ai[id(a)] for a in getattr(x, "_group_actions", [])], "groups": [ci[id(g)] for g in (x._action_groups if isinstance(x, Q) else [])], "acts": [ai[id(a)] for a in x._actions],
                  "map": [[cps(k), ai[id(a)]] for k, a in x._option_string_actions.items()], "neg": bool(x._has_negative_number_optionals), "mutex": [ci[id(g)] for g in x._mutually_exclusive_groups],
                  "defaults": [[cps(k), val(v)] for k, v in x._defaults.items()], "handler": cps(x.conflict_handler), "title": None if getattr(x, "title", None) is None else cps(x.title), "desc": val(x.description),
                  "sub": ci[id(x._subparsers)] if getattr(x, "_subparsers", None) is not None else None,
                  "opt": [ACTS.index(a) for a in x._get_optional_actions()] if isinstance(x, Q) else [], "pos": [ACTS.index(a) for a in x._get_positional_actions()] if isinstance(x, Q) else []} for x in CONTS]
    finally:
        A._ActionsContainer.__init__, A._ActionsContainer._check_help = real_init, real_check
        A._sys, warnings.warn = old
    return {"ok": {"out": out, "acts": acts, "conts": conts, "log": LOG.log}}


def gen_parse(rng):
    global LOG
    LOG = World([], [], [])
    LOG.on = False
    P.count = 0
    ALL.clear()
    p = P(**parser_kw(rng))
    build(rng, p, 0)
    if rng.random() < 0.25:
        p.num = 3
        P_ = [q for q in ALL if q is not p and q.num == 3]
        for q in P_:
            q.num = 0
    words = WORDS + [w for w in p._option_string_actions] * 2 + ["a", "b", "12", "x", "3"] * 8
    if any(isinstance(a, A._SubParsersAction) for a in p._actions):
        words += ["sub", "two", "x", "12", "sb"] * 10

    def ws(n):
        return [I(rng.choice(words)) for _ in range(n)]
    args = ws(rng.randrange(0, 8)) if rng.random() < 0.97 else None
    files = [(n, [rng.choice(["a", "-f", "@f2", "!a,b", "", "!--foo,-x,@f1", "--", "12"]) for _ in range(rng.randrange(1, 4))]) for n in ("f1", "f2") if rng.random() < 0.9]
    files = [(n, l if l[-1] else l + ["z"]) for n, l in files]
    files = [(n, [x for x in l if n == "f1" and "f1" not in x or "@f" not in x] or ["b"]) for n, l in files]  # no file in itself
    fails = [(rng.randrange(1, 12), rng.choice(FAILS))] if rng.random() < 0.2 else []
    ns = {}
    if rng.random() < 0.2:
        ns = {rng.choice(["d", "foo", "p1", "q", "zz"]): some_value(rng) for _ in range(2)}
    argv = ws(3)
    k = len(CASES)
    mode = rng.choice(["args", "known", "known", "iargs", "iknown"])
    CASES[k] = (p, args, ns, mode, fails, files, argv)
    return {"mod": "corelibs", "fn": "argparse.parse", "n": k, "parsers": [dump(q) for q in ALL], "root": p.num, "args": None if args is None else [cps(a) for a in args],
            "ns": [[cps(a), val(b)] for a, b in ns.items()], "mode": mode, "fails": fails, "files": [[cps(a), [cps(x) for x in l]] for a, l in files], "argv": [cps(a) for a in argv]}


def exc(e):
    n = type(e).__name__
    if n == "ArgumentError":
        return [n, "None" if e.argument_name is None else str(cps(e.argument_name)), str(cps(e.message))]
    if n == "SystemExit":
        return [n, str(e.code)]
    if n == "UnicodeDecodeError":
        return [n, str(cps("boom" if hasattr(e, "boom") else e.reason))]
    if n == "KeyError":
        return [n, str(cps(e.args[0]))]
    return [n, str(cps(str(e)))]


def run_parse(c):
    global LOG
    p, args, ns, mode, fails, files, argv = CASES.pop(c["n"])
    LOG = World(fails, files, argv)
    LOG.on = True
    N = A.Namespace()
    for k, v in ns.items():
        setattr(N, k, v)
    sys.argv = ["prog"] + argv
    f = {"args": p.parse_args, "known": p.parse_known_args, "iargs": p.parse_intermixed_args, "iknown": p.parse_known_intermixed_args}[mode]
    try:
        r = f(args, N)
        if mode in ("known", "iknown"):
            assert r[0] is N
            r = {"ok": [cps(x) for x in r[1]]}
        else:
            assert r is N
            r = {"ok": None}
    except (Exception, SystemExit) as e:
        r = {"exc": exc(e)}
    un = N.__dict__.pop("_unrecognized_args", None)
    log = LOG.log
    LOG.on = False
    return {"ok": {"r": r, "ns": [[cps(k), val(v)] for k, v in vars(N).items()], "unrec": None if un is None else [cps(x) for x in un], "log": log}}


# The small functions: texts of objects, Namespace, FileType, _prog_name, printing, add_parser.

class Stream:
    """A file: number 0 counts as false, and 3 has no write."""

    def __init__(self, i):
        self.i = i

    def __bool__(self):
        LOG.op(f"bool f{self.i}")
        return self.i != 0

    def __getattr__(self, n):
        if n == "buffer":
            LOG.op(f"buffer f{self.i}")
            return Stream(self.i + 10)
        if n == "write" and self.i != 3:
            return lambda t: LOG.op(f"write f{self.i} {cps(t)}")
        raise AttributeError("no")


class Out:
    """The formatter that notes its calls."""

    def __init__(self, prog):
        LOG.op(f"new {cps(prog)}")

    def _set_color(self, c, **k):
        LOG.op(f"color {c} {'-' if not k else 'None' if k['file'] is None else 'f%d' % k['file'].i}")

    def add_usage(self, u, actions, groups):
        assert len(actions) == 3 and len(groups) == 1
        LOG.op(f"usage {show(u)}")

    def add_text(self, t):
        LOG.op(f"text {show(t)}")

    def start_section(self, t):
        LOG.op(f"start {show(t)}")

    def add_arguments(self, a):
        LOG.op(f"arguments {[int(x.dest) for x in a]}")

    def end_section(self):
        LOG.op("stop")

    def format_help(self):
        LOG.op("format")
        return LOG.body


class Colors:
    class argparse:
        error, warning, message, reset = "<E>", "<W>", "<M>", "<R>"


class Sys:
    """sys, as the module sees it."""

    def __init__(self, c):
        self.c = c

    def __getattr__(self, n):
        c = self.c
        if n in ("stdin", "stdout", "stderr"):
            LOG.op(n)
            return Stream({"stdin": 5, "stdout": 1, "stderr": 2}[n])
        if n == "argv":
            LOG.op(n)
            return [c["argv0"]]
        if n == "executable":
            LOG.op(n)
            return "/usr/bin/py"
        if n == "modules":
            LOG.op(n)
            M = type("M", (), {})
            if c["spec"] is None:
                return c["none"]
            M.__spec__ = type("S", (), {"name": c["spec"][0], "origin": c["spec"][1]})
            return {"__main__": M}
        return getattr(sys, n)


def file_of(i):
    return None if i is None else Stream(i)


def fval(v):
    return {"o": "f", "i": v.i} if isinstance(v, Stream) else val(v)


OBJS = [Obj(i) for i in range(3)]


def gen_small(rng):
    kind = rng.choice(["repr", "nseq", "nshas", "ftinit", "ftcall", "ftrepr", "prog", "attr", "print", "print", "print", "addparser", "addparser", "usage", "errtext", "theme"])
    text = lambda: rng.choice(["", "a", "it's", 'q"', "\n", "%s", "\u00e9", "x y"])
    names = ["a", "b", "c d", "1x", "", "class", "\u00e9"]
    value = lambda: rng.choice([None, True, 1, 0, 5, "s", "", ["p", 1], [], lambda: OBJS[rng.randrange(3)], lambda: OBJS[1]])
    c = {"kind": kind}

    def ns(ks):
        d = {}
        for k in ks:
            v = value()
            d[k] = v() if callable(v) else v
        return d
    if kind == "repr":
        c["ns"] = ns(rng.sample(names, rng.randrange(5)))
    elif kind in ("nseq", "nshas"):
        a = ns(rng.sample(names, rng.randrange(4)))
        b = dict(sorted(a.items(), key=lambda _: rng.random())) if rng.random() < 0.7 else ns(rng.sample(names, rng.randrange(4)))
        if b and rng.random() < 0.4:
            k = rng.choice(list(b))
            b[k] = rng.choice([1, "s", True, "t"]) if not isinstance(b[k], Obj) else OBJS[rng.randrange(3)]
        if any(isinstance(b.get(k), Obj) != isinstance(a[k], Obj) for k in a if k in b):
            b = dict(a)
        c.update(a=a, b=b if rng.random() < 0.9 else None, key=rng.choice(names))
    elif kind[:2] == "ft":
        c.update(mode=rng.choice(["r", "rb", "w", "wb", "a", "xb", "b", "", "r+", "U"]), size=rng.choice([-1, 0, 1, -2]), enc=rng.choice([None, "utf-8", "it's", ""]), err=rng.choice([None, "strict"]), name=rng.choice(["-", "-", "no", "ok", "--", ""]))
    elif kind == "prog":
        c.update(prog=rng.choice([None] * 9 + ["", "pp"]), argv0=rng.choice(["/a/b.py", "b.py", "", "/a/", "x.zip"]))
        c["spec"] = None if rng.random() < 0.2 else (rng.choice(["__main__", "m", "m.__main__", "p.q", ".__main__", "m.__main__.__main__"]), rng.choice([c["argv0"], c["argv0"], "/o", None]))
        c["none"] = rng.choice([{}, {"__main__": 1}, {"__main__": type("M", (), {"__spec__": None})}])
    elif kind == "attr":
        c["name"] = rng.choice(["__version__", "x", "it's"])
    elif kind == "usage":
        c["opts"] = rng.sample(["-a", "--no-a", "-b", "c"], rng.randrange(4))
    elif kind == "theme":
        c.update(can=rng.random() < 0.6, width=rng.choice([None, 50, 10, 0]), inc=rng.choice([2, 0, 7]), max=rng.choice([24, 5]), steps=[rng.choice([["set", True, 3], ["set", True, None], ["set", False, 4], ["theme"], ["decolor"], ["theme"]]) for _ in range(rng.randrange(1, 7))])
    elif kind == "errtext":
        c.update(name=rng.choice([None, "n", ""]), msg=text())
    elif kind == "print":
        c.update(fn=rng.choice(["print_usage", "print_help", "_print_message", "error", "_warning", "exit", "format_usage", "format_help", "_get_validation_formatter"]), file=rng.choice([None, 0, 3, 4]), text=text(), color=rng.random() < 0.6,
                 can=rng.random() < 0.6, body=rng.choice(["T\n", "T\n", ""]), prog=rng.choice(["p", "p %s"]), usage=rng.choice([None, "u"]), desc=rng.choice([None, "d"]), epi=rng.choice([None, "e"]), status=rng.randrange(3))
    else:
        kw = {}
        for n, l in (("prog", [None, "pr"]), ("color", [None, False, True]), ("help", [None, "h", ""]), ("epilog", ["e"])):
            if rng.random() < 0.4:
                kw[n] = rng.choice(l)
        c.update(name=rng.choice(["x", "y", "z"]), aliases=rng.sample(["x", "y", "w", "v"], rng.randrange(3)), dep=rng.random() < 0.4, kw=kw, pre=rng.choice(["P", None, 3]), color=rng.random() < 0.5)
    fails = [(rng.randrange(1, 9), rng.choice(FAILS + ["AttributeError"]))] if rng.random() < 0.35 else []
    k = len(CASES)
    CASES[k] = (c, fails)

    def js(n, v):
        if n in ("ns", "a", "b") and v is not None:
            return [[cps(k), val(x)] for k, x in v.items()]
        if n == "kw":
            return [[k, val(x)] for k, x in v.items()]
        if n in ("opts", "aliases"):
            return [cps(x) for x in v]
        if n == "spec":
            return None if v is None else [cps(v[0]), None if v[1] is None else cps(v[1])]
        if n in ("pre", "usage", "desc", "epi"):
            return val(v)
        if n in ("kind", "fn", "steps"):
            return v
        return cps(v) if isinstance(v, str) else v
    j = {n: js(n, v) for n, v in c.items() if n != "none"}
    if kind == "repr":
        j["ident"] = [cps(n) for n in names if n.isidentifier()]
    return {"mod": "corelibs", "fn": "argparse.small", "n": k, "c": j, "fails": fails, "files": [], "argv": []}


def run_small(case):
    global LOG
    import warnings
    c, fails = CASES.pop(case["n"])
    LOG = World(fails, [], [])
    kind = c["kind"]
    p = None
    if kind == "print":
        p = A.ArgumentParser(prog=c["prog"], usage=c["usage"], description=c["desc"], epilog=c["epi"], add_help=False)
        p.add_argument("1")
        p.add_mutually_exclusive_group().add_argument("--two", dest="2")
        p.add_argument_group("g", "gd").add_argument("--three", dest="3")
        p._cached_formatter = None
        p.color, p.formatter_class = c["color"], Out
        LOG.body = c["body"]
    ft = None
    if kind in ("ftcall", "ftrepr"):
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            ft = A.FileType(c["mode"], c["size"], c["enc"], c["err"])
    LOG.log.clear()
    extra = None

    def warn(m, category=None, stacklevel=1, **k):
        LOG.op(f"warn {cps(m)} {category.__name__} {stacklevel}")

    def fopen(*a):
        LOG.op(f"open {cps(a[0])} {cps(a[1])} {a[2]} {'None' if a[3] is None else cps(a[3])} {'None' if a[4] is None else cps(a[4])}")
        if a[0] == "no":
            raise FileNotFoundError("gone")
        return Stream(6)

    class Color:
        decolor = "decolor"

        def can_colorize(file):
            LOG.op(f"can {'None' if file is None else 'f%d' % file.i}")
            return c["can"]

        def get_theme(force_color):
            assert force_color is True
            LOG.op("theme")
            return Colors
    old = A._sys, A.open, warnings.warn
    had = A.__dict__.get("_colorize")
    A._sys, A.open, warnings.warn = Sys(c), fopen, warn
    A.__dict__["_colorize"] = Color
    try:
        if kind == "repr":
            r = cps(repr(A.Namespace(**c["ns"])))
        elif kind == "nseq":
            x = A.Namespace(**c["a"])
            r = x.__eq__(3 if c["b"] is None else A.Namespace(**c["b"]))
            r = None if r is NotImplemented else r
        elif kind == "nshas":
            r = c["key"] in A.Namespace(**c["a"])
        elif kind == "ftinit":
            f = A.FileType(c["mode"], c["size"], c["enc"], c["err"])
            r = [cps(f._mode), f._bufsize, None if f._encoding is None else cps(f._encoding), None if f._errors is None else cps(f._errors)]
        elif kind == "ftcall":
            r = fval(ft(c["name"]))
        elif kind == "ftrepr":
            r = cps(repr(ft))
        elif kind == "prog":
            r = cps(A._prog_name(c["prog"]))
        elif kind == "attr":
            r = val(A.__getattr__(c["name"]))
        elif kind == "usage":
            a, b = A.Action(c["opts"], "d"), A.BooleanOptionalAction([], "d")
            b.option_strings = c["opts"]
            r = [cps(b.format_usage()), cps(a.format_usage())]
        elif kind == "theme":
            import shutil
            real_size = shutil.get_terminal_size

            def size():
                LOG.op("term")
                return os.terminal_size((70, 20))
            shutil.get_terminal_size = size
            try:
                h = A.HelpFormatter("p", c["inc"], c["max"], c["width"])
            finally:
                shutil.get_terminal_size = real_size
            r = [h._max_help_position, h._width, h._current_indent, h._level, h._action_max_length, h._root_section is h._current_section and h._root_section.parent is None]
            for st in c["steps"]:
                try:
                    if st[0] == "set":
                        h._set_color(st[1], file=file_of(st[2]))
                        r.append("set")
                    elif st[0] == "theme":
                        r.append(h._theme is Colors.argparse)
                    else:
                        r.append(h._decolor == "decolor")
                except (Exception, SystemExit) as e:
                    r.append(exc(e))
        elif kind == "errtext":
            e = A.ArgumentError(None, c["msg"])
            e.argument_name = c["name"]
            r = cps(str(e))
        elif kind == "print":
            f = getattr(p, c["fn"])
            file = file_of(c["file"])
            fn = c["fn"]
            if fn == "_get_validation_formatter":
                r = f() is f()
            else:
                r = f(*{"_print_message": [c["text"], file], "print_usage": [file], "print_help": [file], "exit": [c["status"], c["text"]]}.get(fn, [c["text"]] if fn in ("error", "_warning") else []))
                r = cps(r) if isinstance(r, str) else r
        else:
            class Pr:
                def __init__(self, **k):
                    LOG.op("make " + ", ".join(f"{n}={show(v)}" for n, v in k.items()))

                def _check_help(self, a):
                    LOG.op(f"check {show(a.dest)} {show(a.metavar)} {show(a.help)}")
            s = A._SubParsersAction([], c["pre"], Pr)
            s._color = c["color"]
            old_p = Pr.__new__(Pr)
            s._name_parser_map["x"] = old_p
            extra = lambda: [[cps(n), 0 if v is old_p else 1] for n, v in s._name_parser_map.items()] + [[cps(a.dest), val(a.metavar), val(a.help)] for a in s._choices_actions] + [sorted(map(cps, s._deprecated))]
            s.add_parser(c["name"], aliases=c["aliases"], deprecated=c["dep"], **c["kw"])
            r = 1
        r = {"ok": r}
    except (Exception, SystemExit) as e:
        r = {"exc": exc(e)}
    finally:
        A._sys, A.open, warnings.warn = old
        if had is None:
            A.__dict__.pop("_colorize", None)
        else:
            A.__dict__["_colorize"] = had
    return {"ok": {"r": r, "extra": extra() if extra else None, "log": [("eq" if x[:3] == "eq " else x) for x in LOG.log]}}


# HelpFormatter and its subclasses: a formatter of a random class is filled by random calls.

class Ty2:
    """A type for the help text: 0 and 1 have a __name__."""
    kind = "ty"

    def __init__(self, i):
        self.i = i
        if i < 2:
            self.__name__ = ["int", "%s"][i]

    def __str__(self):
        if self.i == 3:
            raise RuntimeError("str")
        return f"T{self.i}"


class Box:
    """Choices for the help text that are no list: their items, an item whose str() raises, or an exception."""
    kind = "box"

    def __init__(self, i):
        self.i = i

    def __iter__(self):
        if self.i == 3:
            raise RuntimeError("box")
        return iter([["x", 1, Ty2(2)], [], [1, Ty2(3)]][self.i])


class Holder(A.Action):
    def _get_subactions(self):
        return self.below


CODES = ["usage", "prog", "prog_extra", "heading", "summary_long_option", "summary_short_option", "summary_label", "summary_action", "long_option", "short_option", "label", "action", "default", "interpolated_value", "reset"]


def gen_help(rng):
    import textwrap
    import shutil
    import types
    words = ["a", "bb", "ccc-ddd", "word", "longer-than-most-words", "`code`", "``x y``", "`", "(e)", "x" * 30, "\u00e9", "tail."]
    marks = ["%(default)s", "%(default)s", "%(prog)s", "%%", "%(choices)s", "%(type)s", "%(dest)s", "%(metavar)s", "%(default)6s", "%(default)-4s|", "`%(default)s`"]
    gaps = [" "] * 8 + ["  ", "\n", "\n\n", "\t", "\u2003", "\x1c"]

    def text(marked):
        if rng.random() < 0.12:
            return rng.choice(["", " ", "\n", "%(default)s", "\n\n\nx", S])
        l = [rng.choice(marks) if marked and rng.random() < 0.25 else rng.choice(words) for _ in range(rng.choice([1, 2, 3, 6, 12]))]
        if rng.random() < 0.02 and marked:
            l.append("%(nope)s")
        return "".join(w + rng.choice(gaps) for w in l)[:-1]
    acts = []

    def action(deep=True):
        names = ["-a", "-b", "--long", "--a-much-longer-option", "-xy", "--no-a", "+p"]
        opts = rng.sample(names, rng.choice([0, 0, 1, 1, 2, 3]))
        cls = Holder if deep and rng.random() < 0.15 else A.BooleanOptionalAction if opts and rng.random() < 0.15 else A.Action
        kw = {"help": text(True) if rng.random() < 0.8 else rng.choice([None, S]), "default": rng.choice([None, 5, "s", "", " ", S, "two words", Ty2(0), Ty2(3), True, "%%", "`t`"])}
        a = cls([], rng.choice(["d", "dest", "a_long_destination", "", S] if rng.random() < 0.3 else ["d", "dest"]), **kw)
        a.option_strings = opts
        a.required = rng.random() < 0.3
        if cls is not A.BooleanOptionalAction:
            a.nargs = rng.choice([None, None, None, 0, 0, 1, 2, 3, "?", "*", "+", A.REMAINDER, A.PARSER, S] + ["bad"] * (rng.random() < 0.1))
            a.type = rng.choice([None, None, Ty2(0), Ty2(0), Ty2(1)] + [Ty2(2), Ty2(3)] * (rng.random() < 0.2))
            a.choices = rng.choice([None] * 5 + [["x", 1], [], "abc", ["one", "two"], Box(0), Box(rng.randrange(4))])
            r = rng.random()
            a.metavar = None if r < 0.6 else rng.choice(["M", "", "[N]", "A B", "META" * 5]) if r < 0.9 else rng.choice([("A", "B"), ("A",), ("A", "B", "C"), ()])
        if cls is Holder:
            a.below = [action(False) for _ in range(rng.randrange(3))]
        acts.append(a)
        return a
    bases = [A.RawDescriptionHelpFormatter, A.RawTextHelpFormatter, A.ArgumentDefaultsHelpFormatter, A.MetavarTypeHelpFormatter]
    mix = rng.choice([[], [], [], [], [0], [1], [2], [2], [3], [2, 3], [0, 2], [1, 2, 3]])
    cls = type("H", tuple(bases[i] for i in mix) or (A.HelpFormatter,), {})
    color = rng.random() < 0.4
    init = {"prog": rng.choice(["p", "prog", "a long program name", "x" * 40, "", "%s"]), "inc": rng.choice([2, 2, 2, 0, 5]), "max": rng.choice([24, 24, 10, 4, 60]), "width": rng.choice([None, 78, 40, 30, 20, 12, 5, 1, 0]), "columns": rng.choice([80, 50, 10])}
    tape = {"wrap": [], "fill": []}
    real = textwrap.wrap, textwrap.fill, shutil.get_terminal_size, A.__dict__.get("_colorize")

    def note(kind, a, f):
        try:
            r = f()
        except Exception as e:
            tape[kind].append(a + [{"exc": [type(e).__name__, cps(str(e))]}])
            raise
        tape[kind].append(a + [[cps(x) for x in r] if kind == "wrap" else cps(r)])
        return r

    def wrap(t, w):
        return note("wrap", [cps(t), w], lambda: real[0](t, w))

    def fill(t, w, *, initial_indent, subsequent_indent):
        assert initial_indent == subsequent_indent
        return note("fill", [cps(t), w, cps(initial_indent)], lambda: "\n".join(real[0](t, w, initial_indent=initial_indent, subsequent_indent=subsequent_indent)))
    theme = types.SimpleNamespace(**{n: f"\x1b[{i + 30}m" for i, n in enumerate(CODES)})
    fake = types.SimpleNamespace(can_colorize=lambda file: True, get_theme=lambda force_color: types.SimpleNamespace(argparse=theme), decolor=lambda t: re.sub("\x1b\\[[0-9]+m", "", t))
    ops, groups = [], []
    depth = 0

    def dump_act(a):
        return {"id": acts.index(a), "kind": "boolean" if isinstance(a, A.BooleanOptionalAction) else "store", "opts": [cps(o) for o in a.option_strings], "dest": cps(a.dest), "nargs": a.nargs, "const": None, "default": val(a.default),
                "type": None if a.type is None else val(a.type), "choices": val(a.choices), "required": a.required, "help": None if a.help is None else cps(a.help),
                "metavar": None if a.metavar is None else {"t": [cps(x) for x in a.metavar]} if isinstance(a.metavar, tuple) else cps(a.metavar), "deprecated": False, "neg": [], "version": None, "subs": [], "subDepr": []}
    textwrap.wrap, textwrap.fill, shutil.get_terminal_size = wrap, fill, lambda: types.SimpleNamespace(columns=init["columns"])
    A.__dict__["_colorize"] = fake
    try:
        fmt = cls(init["prog"], init["inc"], init["max"], init["width"])
        w = [fmt._max_help_position, fmt._width]
        fmt._set_color(color)
        r = state = None
        try:
            for _ in range(rng.randrange(1, 8)):
                k = rng.choice(["usage", "usage", "text", "text", "start", "start", "end", "act", "act", "act", "act", "act"])
                if k == "end" and depth == 0 and rng.random() < 0.9:
                    k = "act"
                if k == "start":
                    depth += 1
                    h = rng.choice(["options", None, S, "", "%s"])
                    ops.append([k, None if h is None else cps(h)])
                    fmt.start_section(h)
                elif k == "end":
                    depth -= 1
                    ops.append([k])
                    fmt.end_section()
                elif k == "text":
                    t = rng.choice([None, S]) if rng.random() < 0.1 else rng.choice(["%(prog)s is %% good", "%(prog)s", "100% x"]) if rng.random() < 0.2 else text(False)
                    ops.append([k, None if t is None else cps(t)])
                    fmt.add_text(t)
                elif k == "act":
                    a = action()
                    ops.append([k, acts.index(a)])
                    fmt.add_argument(a)
                else:
                    u = rng.choice([S, "%(prog)s [x]", "u %% x", ""]) if rng.random() < 0.2 else None
                    n = [action() for _ in range(rng.choice([0, 1, 2, 3, 5, 8]))]
                    gs = [(rng.random() < 0.5, rng.sample(n, rng.randrange(0, min(4, len(n)) + 1))) for _ in range(rng.choice([0, 0, 1, 1, 2, 3]))]
                    pre = rng.choice([None, None, None, "", "Use: "])
                    ops.append([k, None if u is None else cps(u), [acts.index(a) for a in n], [[q, [acts.index(a) for a in l]] for q, l in gs], None if pre is None else cps(pre)])
                    fmt.add_usage(u, n, [types.SimpleNamespace(required=q, _group_actions=l) for q, l in gs], pre)
            state = {"ind": fmt._current_indent, "level": fmt._level, "most": fmt._action_max_length}
            r = {"ok": cps(fmt.format_help())}
        except Exception as e:
            r = {"exc": [type(e).__name__, "~" if isinstance(e, ValueError) and "nargs" not in str(e) or "format:" in str(e) else exc(e)[1]]}
        res = {"r": r, "widths": w, **(state or {"ind": fmt._current_indent, "level": fmt._level, "most": fmt._action_max_length})}
    finally:
        textwrap.wrap, textwrap.fill, shutil.get_terminal_size = real[:3]
        A.__dict__.pop("_colorize", None)
        if real[3] is not None:
            A.__dict__["_colorize"] = real[3]
    k = len(CASES)
    CASES[k] = res
    names = ["option_strings", "dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar"]
    return {"mod": "corelibs", "fn": "argparse.help", "n": k, "init": {"prog": cps(init["prog"]), "inc": init["inc"], "max": init["max"], "width": init["width"], "columns": init["columns"]}, "mix": mix,
            "codes": [cps(getattr(theme, n)) for n in CODES] if color else [[] for _ in CODES], "ops": ops, "acts": [dump_act(a) for a in acts], "below": [[acts.index(b) for b in a.below] if isinstance(a, Holder) else None for a in acts],
            "vars": [[[cps(n), val(v) if not isinstance(v := getattr(a, n), tuple) else {"s": cps(str(v))}] for n in names] for a in acts], "wrap": tape["wrap"], "fill": tape["fill"]}


def gen(rng):
    r = rng.random()
    return gen_build(rng) if r < 0.2 else gen_small(rng) if r < 0.35 else gen_help(rng) if r < 0.7 else gen_parse(rng)


def run(c):
    return {"argparse.build": run_build, "argparse.small": run_small, "argparse.parse": run_parse, "argparse.help": lambda c: {"ok": CASES.pop(c["n"])}}[c["fn"]](c)


def plain(x):
    """For reading a mismatch."""
    return re.sub(r"\[(\d+(?:, \d+)*)\]", lambda m: repr("".join(chr(int(k)) for k in m[1].split(", "))), str(x))


def where(a, b, p=""):
    if isinstance(a, dict) and isinstance(b, dict) and a.keys() == b.keys():
        return [r for k in a for r in where(a[k], b[k], f"{p}.{k}")]
    if isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        return [r for i, (x, y) in enumerate(zip(a, b)) for r in where(x, y, f"{p}.{i}")]
    return [] if a == b else [(p, a, b)]


if __name__ == "__main__":
    shown = [0] * 6

    def agree2(py, lean):
        a, b = py.get("ok"), lean.get("ok")
        if isinstance(b, dict) and "exc" in b.get("r", {}) and isinstance(a, dict) and "exc" in a["r"] and b["r"]["exc"][1:] == ["~"]:
            a["r"]["exc"][1] = "~"
        if isinstance(b, dict) and "out" in b and isinstance(a, dict) and "out" in a:
            for x, y in zip(a["out"], b["out"]):
                if "exc" in x and "exc" in y and y["exc"][1:] == ["~"]:
                    x["exc"][1] = "~"
        if a != b and shown:
            shown.pop()
            print("DIFF", *(f"{plain(p)}: {plain(x)} | {plain(y)}" for p, x, y in where(a, b)), sep="\n  ", file=sys.stderr)
        return a == b
    common.agree = agree2
    common.main(gen, run)
