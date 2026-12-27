"""Differential test of Lib/argparse.py against lean/PyLean/CoreLibs/ArgMod/.

Usage: python3 difftest/corelibs_argparse_diff.py [--cases N] [--seed S]

`parse`: a parser made with random calls of the public methods (options of every action and nargs, positionals, groups, subparsers, defaults), then
parse_args, parse_known_args, parse_intermixed_args or parse_known_intermixed_args on random words. Compared are the result or the exception, the namespace also
after an exception, and the log of every call of something outside: type functions, actions of the user, containers, copies, files, repr() and str() of objects, and
error(), exit(), print_help() and _warning() of the parser. Any of these calls may raise.

`build`: a list of random calls of add_argument, add_argument_group, add_mutually_exclusive_group, set_defaults, get_default, add_subparsers and ArgumentParser itself,
with parents, on random containers. Compared are the result or exception of each call, and at the end every action, container and shared list.
"""

import argparse
import builtins
import difflib
import re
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
        kw["type"] = Ty(rng.randrange(8))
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
            "type": None if a.type is None else val(a.type), "choices": val(list(a.choices) if isinstance(a.choices, dict) else a.choices), "required": bool(a.required),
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


MADE = [type(f"M{i}", (Made,), {"n": i}) for i in range(3)]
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
    def __init__(self, prog):
        pass

    def _set_color(self, c):
        assert c is False

    def add_usage(self, usage, actions, groups, prefix):
        assert usage is None and prefix == ""
        self.t = f"usage {[ACTS.index(a) for a in actions]} {[CONTS.index(g) for g in groups]}"

    def format_help(self):
        LOG.op(self.t)
        return "\n U  "


class Q(A.ArgumentParser):
    def _get_validation_formatter(self):
        return Check()


def bval(v):
    if v is A.FileType:
        return {"o": "ft", "i": 0}
    if v is A.BooleanOptionalAction:
        return {"o": "bool", "i": 0}
    if isinstance(v, type):
        return {"o": "cls", "i": v.n}
    return val(v)


def gen_kw(rng):
    kw = {}

    def put(p, n, l):
        if rng.random() < p:
            v = rng.choice(l)
            kw[n] = v() if callable(v) and not isinstance(v, (type, Obj)) else v
    act = rng.choice(["store"] * 4 + ["store_const", "store_true", "store_false", "append", "append_const", "count", "extend", "help", "version", None, A.BooleanOptionalAction] + MADE)
    put(0.6, "action", [act])
    put(0.03, "action", ["stor", 3, lambda: NoCall(1)])
    put(0.25, "dest", ["d", "e-x", "foo", "", "p", S])
    p = 0.1 if act in ("store_const", "store_true", "store_false", "append_const", "count", "help", "version", A.BooleanOptionalAction) else 1
    put(0.4 * p, "nargs", ["?", "*", "+", 1, 2, 0, False, "...", "A...", S, lambda: NoCall(4)])
    put(0.2 * p if act not in ("store_const", "append_const") else 0.5, "const", [1, "c", None])
    put(0.3, "default", [None, 1, "x", [], S])
    put(0.35 * p, "type", [None, lambda: Ty(1), lambda: Ty(2), A.FileType, "int", 3, [], lambda: NoCall(2)])
    put(0.1 * p, "choices", [["a"], "ab", None])
    put(0.2, "required", [True, True, False, 0, 1])
    put(0.4, "help", [None, "", "h", "%(x)s", S])
    put(0.2 * p, "metavar", [None, "M"])
    put(0.15, "deprecated", [True, False])
    put(0.7 if act == "version" else 0.02, "version", ["1", None])
    return kw


def gen_build(rng):
    names = ["-f", "--foo", "--foo-bar", "-foo", "-x", "-xy", "--x", "-1", "-.5", "+p", "++plus", "+", "-", "--", "---", "--no-a", "-no", "/a", "-a-b"]
    ops = []

    def parser():
        return {"op": "parser", "chars": rng.choice(["-"] * 5 + ["-+", "+-", "+", "/", ""]), "argdef": rng.choice([None] * 4 + [5, S, "ad"]), "handler": rng.choice(["error"] * 4 + ["resolve"] * 5 + ["bad"]),
                "help": rng.random() < 0.5, "parents": [rng.randrange(9) for _ in range(rng.choice([0, 0, 1, 1, 2]))] if ops else [], "desc": rng.choice([None, "D"])}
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
            ops.append({"op": "group", "c": c, "title": rng.choice([None, "g", "h", "options"]), "desc": rng.choice([None, "D"]), "handler": rng.choice([None, None, None, "error", "resolve", "bad"])})
        elif r < 0.8:
            ops.append({"op": "mutex", "c": c, "required": rng.random() < 0.5})
        elif r < 0.85:
            ops.append({"op": "set", "c": c, "kw": {rng.choice(["d", "foo", "p", "x"]): rng.choice([None, 1, "s"]) for _ in range(2)}})
        elif r < 0.9:
            ops.append({"op": "get", "c": c, "dest": rng.choice(["d", "foo", "p", "x", "help"])})
        elif r < 0.95:
            kw = {}
            for n, l in (("title", ["t", None]), ("description", ["D", None]), ("prog", ["pr", None]), ("dest", ["cmd"]), ("required", [True, False]), ("help", ["h", None, ""]), ("metavar", ["M"]), ("bad", [1])):
                if rng.random() < (0.3 if n != "bad" else 0.04):
                    kw[n] = rng.choice(l)
            ops.append({"op": "subs", "c": c, "kw": kw})
        else:
            ops.append(parser())
    fails = [(rng.randrange(1, 12), rng.choice(FAILS + ["KeyError"]))] if rng.random() < 0.3 else []
    k = len(CASES)
    CASES[k] = (ops, fails)

    def js(o):
        o = dict(o)
        for n in ("args", ):
            if n in o:
                o[n] = [cps(x) for x in o[n]]
        for n in ("chars", "handler", "title", "dest"):
            if n in o:
                o[n] = None if o[n] is None else cps(o[n])
        if "kw" in o:
            o["kw"] = [[n, bval(v)] for n, v in o["kw"].items()]
        for n in ("argdef", "desc"):
            if n in o:
                o[n] = val(o[n])
        return o
    return {"mod": "corelibs", "fn": "argparse.build", "n": k, "ops": [js(o) for o in ops], "fails": fails, "files": [], "argv": []}


ATTRS = ["dest", "nargs", "const", "default", "type", "choices", "required", "help", "metavar", "deprecated"]


def run_build(c):
    global LOG
    ops, fails = CASES.pop(c["n"])
    LOG = World(fails, [], [])
    CONTS.clear()
    ACTS.clear()
    A._ActionsContainer.__init__, A._ActionsContainer._check_help = init, check
    out = []
    try:
        for o in ops:
            C = CONTS[o["c"] % len(CONTS)] if "c" in o and CONTS else None
            ps = [x for x in CONTS if isinstance(x, Q)]
            try:
                if o["op"] == "parser":
                    p = Q(prog="prog", description=o["desc"], prefix_chars=o["chars"], argument_default=o["argdef"], conflict_handler=o["handler"], add_help=o["help"], formatter_class=Usage,
                          parents=[ps[i % len(ps)] for i in o["parents"]] if ps else [])
                    r = CONTS.index(p)
                elif C is None:
                    r = None
                elif o["op"] == "arg":
                    r = ACTS.index(C.add_argument(*o["args"], **o["kw"]))
                elif o["op"] == "group":
                    r = CONTS.index(C.add_argument_group(o["title"], o["desc"], **({} if o["handler"] is None else {"conflict_handler": o["handler"]})))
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
        ai, ci = {id(a): i for i, a in enumerate(ACTS)}, {id(x): i for i, x in enumerate(CONTS)}
        acts = [{"opts": [cps(o) for o in a.option_strings], "attrs": [bval([] if isinstance(getattr(a, n), dict) else getattr(a, n)) for n in ATTRS], "owner": ci[id(a.container)] if hasattr(a, "container") else 0,
                 "more": val(getattr(a, "version", getattr(a, "_prog_prefix", None)))} for a in ACTS]
        conts = [{"gacts": [ai[id(a)] for a in getattr(x, "_group_actions", [])], "groups": [ci[id(g)] for g in (x._action_groups if isinstance(x, Q) else [])], "acts": [ai[id(a)] for a in x._actions],
                  "map": [[cps(k), ai[id(a)]] for k, a in x._option_string_actions.items()], "neg": bool(x._has_negative_number_optionals), "mutex": [ci[id(g)] for g in x._mutually_exclusive_groups],
                  "defaults": [[cps(k), val(v)] for k, v in x._defaults.items()], "handler": cps(x.conflict_handler), "title": None if getattr(x, "title", None) is None else cps(x.title), "desc": val(x.description),
                  "sub": ci[id(x._subparsers)] if getattr(x, "_subparsers", None) is not None else None,
                  "opt": [ACTS.index(a) for a in x._get_optional_actions()] if isinstance(x, Q) else [], "pos": [ACTS.index(a) for a in x._get_positional_actions()] if isinstance(x, Q) else []} for x in CONTS]
    finally:
        A._ActionsContainer.__init__, A._ActionsContainer._check_help = real_init, real_check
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


def gen(rng):
    return gen_build(rng) if rng.random() < 0.4 else gen_parse(rng)


def run(c):
    return run_build(c) if c["fn"] == "argparse.build" else run_parse(c)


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
