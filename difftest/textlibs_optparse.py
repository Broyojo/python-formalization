"""Differential test: Lib/optparse.py against lean/PyLean/TextLibs/Op. See steplib.py for how the functions run.

The functions come from a copy of the module in which these expressions are calls of a step, because Python does not ask an object of ours for them: `fmt % x` and `sep.join(x)` with a text of the source on the left (but not `fmt % (a, b)`
with only %s and %r, which the compiler makes into the texts of a and b), `'=-'[x]`, a new empty list or dict that is stored in an attribute or in `vars`, `C.__init__(...)`, `l.sort()`, and a call with `*args, **kwargs` of an attribute.
Nothing else of the source is changed.

Usage: python3 difftest/textlibs_optparse.py --cases 20000 --seed 1
"""

import ast
import builtins
import optparse
import re
import types

import common
import steplib as L
from steplib import Cfg, S, X, Mod, T, Ob, ob, obj, objs, LEFT

for n, b in [("IndexError", "LookupError"), ("UnboundLocalError", "Exception"), ("OptParseError", "Exception"), ("OptionError", "OptParseError"), ("OptionConflictError", "OptionError"), ("OptionValueError", "OptParseError"),
             ("BadOptionError", "OptParseError"), ("AmbiguousOptionError", "BadOptionError")]:
    L.xclass(n, b)


class Steps(ast.NodeTransformer):
    def visit_BinOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Constant) and not (isinstance(n.right, ast.Tuple) and not re.search(r"%[^sr]", n.left.value)):
            return ast.Call(ast.Name("_mod", ast.Load()), [n.left, n.right], [])
        return n

    def visit_Subscript(self, n):
        self.generic_visit(n)
        return ast.Call(ast.Name("_item", ast.Load()), [n.value, n.slice], []) if isinstance(n.value, ast.Constant) else n

    def visit_Assign(self, n):
        self.generic_visit(n)
        if isinstance(n.value, (ast.List, ast.Dict)) and ast.unparse(n.value) in ("[]", "{}") and any(isinstance(t, ast.Attribute) or t.id == "vars" for t in n.targets):
            n.value = ast.Call(ast.Name("_list" if isinstance(n.value, ast.List) else "_dict", ast.Load()), [], [])
        return n

    def visit_Expr(self, n):
        self.generic_visit(n)
        f = getattr(n.value, "func", None)
        if isinstance(f, ast.Attribute) and f.attr == "sort":
            return ast.Assign([ast.Name(f.value.id, ast.Store())], ast.Call(ast.Name("_sort", ast.Load()), [f.value], []))
        return n

    def visit_Call(self, n):
        self.generic_visit(n)
        f = n.func
        if not isinstance(f, ast.Attribute):
            return n
        if isinstance(f.value, ast.Constant) and f.attr == "join":
            return ast.Call(ast.Name("_join", ast.Load()), [f.value, *n.args], [])
        if f.attr == "__init__":
            return ast.Call(ast.Name("_init_" + f.value.id, ast.Load()), n.args, [])
        if f.attr == "callback":
            assert isinstance(n.args[-1], ast.Starred) and n.keywords[0].arg is None and len(n.args) == 5
            return ast.Call(ast.Name("_star", ast.Load()), [f, *n.args[:-1], n.args[-1].value, n.keywords[0].value], [])
        return n


M = types.ModuleType("optparse")
TREE = ast.parse(open(optparse.__file__).read())
for x in TREE.body:
    if isinstance(x, (ast.ClassDef, ast.FunctionDef)):
        for i, f in enumerate(x.body if isinstance(x, ast.ClassDef) else [x]):
            if isinstance(f, ast.FunctionDef):
                Steps().visit(f)
HELP = {"_mod": lambda a, b: a % b, "_item": lambda a, b: a[b], "_list": list, "_dict": dict, "_join": lambda a, b: a.join(b), "_sort": sorted}
M.__dict__.update(HELP)
exec(compile(ast.fix_missing_locations(TREE), optparse.__file__, "exec"), M.__dict__)

enc0 = L.enc


def enc(x):
    if x is NotImplemented:
        return {"a": [4, T("NotImplemented")]}
    if type(x) is dict and "_kw" in x:
        return enc0(ob(x["_kw"].n))
    return enc0(x)


L.enc = enc


def getitem(f, s, i):
    if isinstance(i, slice) and i.step is None:
        if i.start is None and i.stop is None:
            return L.step("_[:]", [s])
        if i.start is not None and i.stop is not None:
            return L.step("_[_:_]", [s, i.start, i.stop])
    return f(s, i)


Ob.__getitem__ = (lambda f: lambda s, i: getitem(f, s, i))(Ob.__getitem__)
Ob.__delitem__ = lambda s, i: L.quiet("del _[_:_]", [s, i.start, i.stop]) if isinstance(i, slice) else L.quiet("del _[_]", [s, i])
Ob.__rmul__ = lambda s, o: L.step("_ * _", [o, s])
Ob.__mod__ = lambda s, o: L.step("_ % _", [s, o])
Ob.__isub__ = lambda s, o: L.step("_ -= _", [s, o])
Ob.__gt__ = lambda s, o: L.step("_ < _", [o, s], "b")  # only asked where an int is on the left
Mod.__getitem__ = (lambda f: lambda s, i: L.step(f"{s._p}[_:]", [i.start]) if isinstance(i, slice) else f(s, i))(Mod.__getitem__)

GIVEN = {"_": Mod("gettext"), "ngettext": Mod("ngettext"), "NO_DEFAULT": Mod("NO_DEFAULT"), "SUPPRESS_HELP": Mod("SUPPRESS_HELP"), "SUPPRESS_USAGE": Mod("SUPPRESS_USAGE"), "__name__": "optparse",
         "_mod": lambda a, b: L.step("_ % _", [a, b]), "_item": lambda a, b: L.step("_[_]", [a, b]), "_list": lambda: L.step("[]"), "_dict": lambda: L.step("{}"), "_join": lambda a, b: L.step("_.join(_)", [a, b]),
         "_sort": lambda a: L.step("_.sort()", [a]), "_star": lambda f, *a: L.step("_(_, _, _, _, *_, **_)", [f, *a]),
         **{"_init_" + c: (lambda c: lambda *a: L.step(f"{c}.__init__({L.sig(a, {})})", a))(c) for c in ("HelpFormatter", "OptionContainer", "BadOptionError")}}
OUT = {"os", "sys", "str", "type", "id", "int", "float", "complex", "repr", "max", "min", "map", "sorted", "callable", "setattr", "getattr", "hasattr", "tuple", "list", "dict", "vars", "dir", "open", "exec", "print", "__import__",
       "Option", "Values", "OptionGroup", "OptionContainer", "IndentedHelpFormatter", "_builtin_cvt"}
METHODS = set("""_format_text get replace expand_default format_option_strings indent dedent takes_value upper format_heading lower _check_opt_strings _set_opt_strings _set_attrs append keys split check_value convert_value take_action
    ensure_value print_help exit print_version items update _update_careful _update_loose _update read _create_option_list set_conflict_handler set_description startswith remove _check_conflict add_option format_option get_description
    format_description format_option_help _share_option_mappings set_usage set_parser _populate_option_list _init_parsing_state destroy _create_option_mappings add_options _add_version_option _add_help_option extend copy
    _get_all_options get_opt_string _get_args get_default_values _process_args error check_values pop insert _match_long_opt process _process_long_opt _process_short_opts get_prog_name expand_prog_name print_usage format_usage
    get_usage get_version store_option_strings format_help format_epilog write""".split())
KEY = {"action", "type", "dest", "const", "choices", "nargs", "callback", "callback_args", "callback_kwargs", "parser", "prog"}
rnd = lambda *a: S.rng.choice(a)
pick = lambda *v: lambda: S.rng.choice(v)
maybe = lambda *a: rnd(LEFT, None, obj(), *a)
none = lambda: rnd(None, obj())
pair = lambda: (obj(), obj())
MAIN = {}
TESTS = {n: "b" for n in ["callable(_)", "hasattr(_, _)"]}


def case(name, args, weight=1, kw=None, **c):
    f = getattr(M, name) if "." not in name else vars(getattr(M, name.split(".")[0]))[name.split(".")[1]]
    c["kinds"] = {**{"." + k: none for k in KEY}, "_.get(_)": none, ".default": pick(Mod("NO_DEFAULT"), ob(0), None), ".help": lambda: rnd(Mod("SUPPRESS_HELP"), obj(), obj()), **TESTS, **c.get("kinds", {})}
    c["raises"] = c.get("raises", []) + ["OSError", "ValueError", "KeyboardInterrupt"]
    c["given"] = GIVEN | c.get("given", {})
    c["dunder"] = {"__name__", "__dict__", *c.get("dunder", ())}
    c["globs"] = set()
    MAIN[name] = (f, args, kw, Cfg(M, OUT, methods=METHODS, iters=True, dicts=True, **c), weight)


ns = lambda k, *more: lambda: [*(obj() for _ in range(k)), *(m() for m in more)]
H, I, D, O, V, C, G, P = "HelpFormatter.", "IndentedHelpFormatter.", "TitledHelpFormatter.", "Option.", "Values.", "OptionContainer.", "OptionGroup.", "OptionParser."
case("_repr", ns(1), dunder=["__class__"])
case("OptParseError.__init__", ns(2))
case("OptParseError.__str__", ns(1))
case("OptionError.__init__", ns(3))
case("OptionError.__str__", ns(1))
case("BadOptionError.__init__", ns(2))
case("BadOptionError.__str__", ns(1))
case("AmbiguousOptionError.__init__", ns(3))
case("AmbiguousOptionError.__str__", ns(1))
case(H + "__init__", ns(3, none, obj), weight=3, raises=["KeyError", "ValueError"])
case(H + "set_parser", ns(2))
case(H + "set_short_opt_delimiter", ns(1, pick(ob(1), "", " ", "x")), weight=2)
case(H + "set_long_opt_delimiter", ns(1, pick(ob(1), "=", " ", "")), weight=2)
for n in ("indent", "dedent"):
    case(H + n, ns(1), odds={"_ >= _": .7})
for n in ("format_usage", "format_heading", "_format_text", "format_description", "format_epilog"):
    case(H + n, ns(2))
case(H + "expand_default", ns(2), weight=2, odds={"truth": .8}, kinds={".help": obj, "_.get(_)": pick(None, Mod("NO_DEFAULT"), ob(1), "x")})
case(H + "format_option", ns(2), weight=4)
case(H + "store_option_strings", ns(2), weight=2)
case(H + "format_option_strings", ns(2), weight=3, kinds={".dest": obj})
for n in (I, D):
    case(n + "__init__", ns(1, maybe, maybe, maybe, maybe))
    case(n + "format_usage", ns(2))
    case(n + "format_heading", ns(2))
case("_parse_num", ns(2), weight=3, odds={"_ == _": .3})
case("_parse_int", ns(1))
case("check_builtin", ns(3), weight=2, raises=["ValueError"] * 2, kinds={"_builtin_cvt[_]": pair})
case("check_choice", ns(3), kinds={".choices": obj})
case(O + "__init__", lambda: [obj(), *objs(3), ob(4)], kw="dict", weight=2)
case(O + "_check_opt_strings", ns(2), weight=2)
case(O + "_set_opt_strings", ns(2), weight=5, ints={"len(_)": [0, 1, 2, 2, 2, 3, 4]}, odds={"_ == _": .75, "_ != _": .75})
case(O + "_set_attrs", ns(2), weight=3, items={"next": pick(ob(1), "default", "help")})
for n, w in [("action", 1), ("type", 4), ("choice", 3), ("dest", 3), ("const", 2), ("nargs", 2), ("callback", 5)]:
    case(O + "_check_" + n, ns(1), weight=w, odds={"_ in _": .6, "isinstance(_, tuple)": .7, "isinstance(_, dict)": .7, "callable(_)": .8})
for n in ("__str__", "takes_value", "get_opt_string"):
    case(O + n, ns(1))
case(O + "check_value", ns(3))
case(O + "convert_value", ns(2, none), weight=2)
case(O + "process", ns(5))
case(O + "take_action", ns(7), weight=8, odds={"_ == _": .18})
case(V + "__init__", ns(1, maybe), weight=2, items={"next": pair}, odds={"truth": .8})
case(V + "__str__", ns(1))
case(V + "__eq__", ns(2), weight=2, cmp=None)
case(V + "_update_careful", ns(2), weight=2, kinds={"_[_]": none})
case(V + "_update_loose", ns(2))
case(V + "_update", ns(3), weight=2)
case(V + "read_module", ns(2, maybe))
case(V + "read_file", ns(2, maybe))
case(V + "ensure_value", ns(3), weight=2, kinds={"getattr(_, _)": none})
case(C + "__init__", ns(4))
case(C + "_create_option_mappings", ns(1))
case(C + "_share_option_mappings", ns(2))
case(C + "set_conflict_handler", ns(1, pick(ob(1), "error", "resolve", "")), weight=2)
case(C + "set_description", ns(2))
case(C + "get_description", ns(1))
case(C + "destroy", ns(1))
case(C + "_check_conflict", ns(2), weight=6, odds={"_ in _": .7})
KWS = lambda: {n: obj() for n in S.rng.sample(["help", "action", "b"], S.rng.choice([0, 0, 1, 2]))}
ARGS = lambda: [obj(), *(obj() for _ in range(rnd(0, 1, 1, 1, 1, 2)))]
case(C + "add_option", ARGS, kw=KWS, weight=6)
case(C + "add_options", ns(2))
case(C + "get_option", ns(2))
case(C + "has_option", ns(2))
case(C + "remove_option", ns(2), weight=3)
case(C + "format_option_help", ns(2), weight=2, odds={"truth": .8})
case(C + "format_description", ns(2))
case(C + "format_help", ns(2), weight=2)
case(G + "__init__", ns(3, maybe))
case(G + "_create_option_list", ns(1))
case(G + "set_title", ns(2))
case(G + "destroy", ns(1))
case(G + "format_help", ns(2))
case(P + "__init__", ns(1, *[maybe] * 10), weight=3)
case(P + "destroy", ns(1))
for n in ("_create_option_list", "_add_help_option", "_add_version_option", "_init_parsing_state", "enable_interspersed_args", "disable_interspersed_args"):
    case(P + n, ns(1))
case(P + "_populate_option_list", ns(1, none, pick(LEFT, True, False, ob(1))), weight=2)
case(P + "set_usage", ns(1, pick(None, Mod("SUPPRESS_USAGE"), ob(1), ob(2))), weight=2)
case(P + "set_process_default_values", ns(2))
case(P + "set_default", ns(3))
case(P + "set_defaults", ns(2), kw="dict")
case(P + "_get_all_options", ns(1))
case(P + "get_default_values", ns(1), weight=4, odds={"truth": .8})
case(P + "add_option_group", ARGS, kw=KWS, weight=4, kinds={".parser": lambda: ob(rnd(0, 1))})
case(P + "get_option_group", ns(2), weight=3, kinds={".container": lambda: ob(rnd(0, 1))})
case(P + "_get_args", ns(1, none))
case(P + "parse_args", ns(1, maybe, maybe), weight=4, raises=["BadOptionError", "OptionValueError", "AmbiguousOptionError"])
case(P + "check_values", ns(3))
case(P + "_process_args", ns(4), weight=5, odds={"_ == _": .3, "truth": .7})
case(P + "_match_long_opt", ns(2))
case(P + "_process_long_opt", ns(3), weight=6, kinds={"_.split(_, _)": pair, ".nargs": pick(0, 1, 1, 2, ob(1))}, odds={"_ < _": .3})
case(P + "_process_short_opts", ns(3), weight=6, kinds={".nargs": pick(0, 1, 1, 2, ob(1))}, odds={"_ < _": .3, "truth": .7})
case(P + "get_prog_name", ns(1))
case(P + "expand_prog_name", ns(2))
case(P + "get_description", ns(1))
case(P + "exit", ns(1, maybe, maybe), weight=2)
case(P + "error", ns(2))
for n in ("get_usage", "get_version"):
    case(P + n, ns(1))
for n in ("print_usage", "print_version", "format_help", "print_help"):
    case(P + n, ns(1, maybe), weight=2, **(dict(given={"sys": types.SimpleNamespace(stdout=ob(7))}, types={7: "sys.stdout"}) if n == "print_help" else {}))
case(P + "format_option_help", ns(1, maybe), weight=3)
case(P + "format_epilog", ns(2))
case("_match_abbrev", ns(2), weight=4)
case("__getattr__", lambda: [rnd(ob(1), "__version__", "x")])
NAMES = [n for n, v in MAIN.items() for _ in range(v[4])]


def native(e):
    """An exception that Python itself raises"""
    return {"r": enc(X[type(e).__name__](str(e)))}


def gen_case(rng, name=None, p=None):
    S.rng = rng
    name = name or rng.choice(NAMES)
    f, args, kw, cfg, _ = MAIN[name]
    S.cfg = cfg
    a = args()
    S.p = rng.choice([0, 0, .05, .15, .3]) if p is None else p
    k = kw() if callable(kw) else {}
    c = dict(mod="textlibs", fn="op." + name, args=[x if x is LEFT else enc(x) for x in a] + ([{"l": [13, [], [enc(x) for x in k.items()]]}] if callable(kw) else []))
    if kw == "dict":
        k = {"_kw": L.Kw(a.pop().n)}
    names = f.__code__.co_varnames
    n = next((i for i, x in enumerate(a) if x is LEFT), len(a))
    k |= {names[i]: x for i, x in enumerate(a) if i > n and x is not LEFT}
    try:
        c["py"] = L.run(cfg, f, a[:n], k)
    except (IndexError, UnboundLocalError, AssertionError) as e:
        c["py"] = {"ok": [native(e), S.log]}
    c["tape"] = S.tape
    return c


if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
