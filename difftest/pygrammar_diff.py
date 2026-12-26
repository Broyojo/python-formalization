"""Differential tests of `PyGrammar`: Lean model vs the running CPython.

  --part peg       the whole parser, against `compile(..., PyCF_ONLY_AST)` (default)
  --part lexer     `_tokenize.TokenizerIter`, with and without extra_tokens
  --part check     `Python/ast.c` and `Python/ast_preprocess.c`
  --part tree      the validator of `Python/ast.c` on trees built from the ASDL, with several faults
  --part unparse   `Lib/_ast_unparse.py` and `Python/ast_unparse.c`
  --part tokenize  the pure-Python functions of `Lib/tokenize.py`, with fallible `readline`, filename,
                   codec registry and a stand-in `TokenizerIter`
  --part astlib    the tree helpers of `Lib/ast.py` on an object heap: shared and mutated nodes,
                   subclasses with raising properties, duck-typed objects, fallible visitors

Source text comes from four places: a random derivation of `Grammar/python.gram`, read with pegen,
invalid_ rules included; mutations of such programs and of corpus snippets; every string in
CPython's own syntax tests that looks like code; lines and whole files of `Lib/`.

Trees are exchanged in the JSON encoding of `lean/PyLean/PyGrammar/Ast.lean`:
  node        {"c": name, "l": [lineno, col, end_lineno, end_col] | null, "f": [fields]}
  seq         JSON array;  None for an absent optional field: null
  identifier  {"id": [cps]};  string {"s": [cps]};  int {"n": i}
  constant    {"k": kind, "v": value}
Errors compare by class, message, lineno, offset, end_lineno, end_offset and text.
"""

import _ast_unparse
import _tokenize
import ast
import builtins
import codecs
import copy
import dis
import types
import io
import json
import os
import random
import re
import struct
import threading
import token
import sys
import tokenize
import types as _types
import unicodedata
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import common  # noqa: E402

warnings.simplefilter("ignore")


# ---- encoding of ast trees

def bits(x):
    return str(struct.unpack("<Q", struct.pack("<d", x))[0])


def enc_const(v):
    if v is None:
        return {"k": "None"}
    if v is True:
        return {"k": "True"}
    if v is False:
        return {"k": "False"}
    if v is Ellipsis:
        return {"k": "Ellipsis"}
    if isinstance(v, int):
        return {"k": "int", "v": str(v)}
    if isinstance(v, float):
        return {"k": "float", "v": bits(v)}
    if isinstance(v, complex):
        return {"k": "complex", "v": [bits(v.real), bits(v.imag)]}
    if isinstance(v, str):
        return {"k": "str", "v": [ord(c) for c in v]}
    if isinstance(v, bytes):
        return {"k": "bytes", "v": list(v)}
    if isinstance(v, tuple):
        return {"k": "tuple", "v": [enc_const(x) for x in v]}
    if isinstance(v, frozenset):
        return {"k": "frozenset", "v": [enc_const(x) for x in v]}
    raise TypeError(f"not a constant: {v!r}")


def enc_cps(s):
    return [ord(c) for c in s]


ATTRS = ("lineno", "col_offset", "end_lineno", "end_col_offset")


def _enc_field(typ, v):
    """`typ` is one of identifier/int/string/constant or anything else for a node."""
    if v is None and typ != "constant":
        return None
    if isinstance(v, list):
        return [_enc_field(typ, x) for x in v]
    if typ == "identifier":
        return {"id": enc_cps(v)}
    if typ == "string":
        return {"s": enc_cps(v)}
    if typ == "int":
        return {"n": v}
    if typ == "constant":
        return enc_const(v)
    return enc(v)


def enc(node):
    """Encode an `ast.AST`. Field order and builtin types come from `_field_types`."""
    fields = []
    types = getattr(node, "_field_types", {})
    for name in node._fields:
        t = types.get(name)
        v = getattr(node, name, None)
        fields.append(_enc_field(_base(t), v))
    has_loc = "lineno" in node._attributes
    loc = [getattr(node, a, None) for a in ATTRS] if has_loc else None
    if loc is not None:
        loc = [-1 if x is None else x for x in loc]
    return {"c": type(node).__name__, "l": loc, "f": fields}


def _base(t):
    """Reduce an `_field_types` annotation to the ASDL base name."""
    if isinstance(t, _types.UnionType):
        args = [a for a in t.__args__ if a is not _types.NoneType]
        return _base(args[0]) if args else "constant"
    origin = getattr(t, "__origin__", None)
    if origin is list:
        return _base(t.__args__[0])
    if t is str:
        return "string"
    if t is int:
        return "int"
    if t is object:
        return "constant"
    name = getattr(t, "__name__", "")
    if name == "_Identifier" or name == "identifier":
        return "identifier"
    return "node"


# `_field_types` calls identifiers `str` too, so the exact ASDL types come from this
# table of the identifier-typed fields in Python.asdl.
_IDENT = {("FunctionDef", "name"), ("AsyncFunctionDef", "name"), ("ClassDef", "name"),
          ("ImportFrom", "module"), ("Global", "names"), ("Nonlocal", "names"),
          ("Attribute", "attr"), ("Name", "id"), ("ExceptHandler", "name"),
          ("arg", "arg"), ("keyword", "arg"), ("alias", "name"), ("alias", "asname"),
          ("MatchMapping", "rest"), ("MatchClass", "kwd_attrs"), ("MatchStar", "name"),
          ("MatchAs", "name"), ("TypeVar", "name"), ("ParamSpec", "name"),
          ("TypeVarTuple", "name")}


def _fix_ident(node, fields):
    cls = type(node).__name__
    for i, name in enumerate(node._fields):
        if (cls, name) in _IDENT:
            f = fields[i]
            if isinstance(f, dict):
                fields[i] = {"id": f["s"]}
            elif isinstance(f, list):
                fields[i] = [{"id": x["s"]} for x in f]
    return fields


_enc = enc


def enc(node):  # noqa: F811
    r = _enc(node)
    _fix_ident(node, r["f"])
    return r


# ---- part peg

for V in (Path(os.environ.get("CPYTHON_SRC", Path(__file__).resolve().parents[1] / "vendor" / "cpython-3.15")),
          Path.home() / "pf" / "vendor" / "cpython-3.15"):
    if V.exists():
        break
sys.path.insert(0, str(V / "Tools" / "peg_generator"))
from pegen import grammar as G  # noqa: E402
from pegen.grammar_parser import GeneratedParser  # noqa: E402
from pegen.tokenizer import Tokenizer  # noqa: E402

warnings.simplefilter("ignore")

with open(V / "Grammar" / "python.gram") as f:
    GRAMMAR = GeneratedParser(Tokenizer(tokenize.generate_tokens(f.readline))).start()
RULES = GRAMMAR.rules

NAMES = ["a", "b", "c", "x", "y", "foo", "print", "exec", "match", "case", "type", "_",
         "é", "数", "None_", "self", "__debug__", "async_", "lambda_", "ª"]
NUMBERS = ["0", "1", "42", "1_000", "0x1F", "0o17", "0b101", "1.5", "1e3", "1e-3", "2j", ".5",
           "1.", "1_0.0_1e1_0j", "0_0", "00", "9" * 20, "1e400", "4.9e-324", "1.7976931348623157e308",
           "2.2250738585072009e-308", "0.1", "123456789012345678901234567890"]
STRINGS = ["''", '""', "'a'", '"b"', "'''c'''", 'r"\\d"', "b'x'", "rb'\\n'", "u'u'", "'\\n'",
           "'\\x41'", "'\\u00e9'", "'\\N{BULLET}'", "'é'", "'''\na\n'''", "'\\\n'", "b'\\x00'",
           "'\\777'", "'\\q'", "b'\\q'", "b'\\400'", "R'x'", "U'x'", "Rb''", "bR''"]
FSTR = ["f''", 'f"a"', "f'{x}'", "f'{x!r}'", "f'{x:>3}'", "f'{x=}'", "f'{x!s:{y}}'", "f'{{}}'",
        "f'''{\nx\n}'''", "rf'\\d{x}'", "f'{x:{y:{z}}}'", "f'{x = }'", "f'{x=!r}'", "f'{x=:3}'",
        "f'\\N{BULLET}{x}'", "f'{f\"{x}\"}'", "t''", "t'{x}'", "t'a{x!r:3}b'", "t'{x=}'", "rt'\\d{x}'",
        "f'{x#c\n}'", "f'''{x=#c\n}'''", "t'''{x=\n}'''", "f'\\{x}'"]


def gen_item(it, depth, rng, out):
    if isinstance(it, G.NamedItem):
        return gen_item(it.item, depth, rng, out)
    if isinstance(it, (G.PositiveLookahead, G.NegativeLookahead, G.Cut)):
        return
    if isinstance(it, G.Forced):
        return gen_item(it.node, depth, rng, out)
    if isinstance(it, G.Opt):
        if rng.random() < (0.5 if depth < 12 else 0.1):
            gen_item(it.node, depth, rng, out)
        return
    if isinstance(it, G.Repeat0):
        for _ in range(rng.choice([0, 0, 1, 2] if depth < 12 else [0])):
            gen_item(it.node, depth, rng, out)
        return
    if isinstance(it, G.Repeat1):
        for _ in range(rng.choice([1, 1, 2] if depth < 12 else [1])):
            gen_item(it.node, depth, rng, out)
        return
    if isinstance(it, G.Gather):
        n = rng.choice([1, 1, 2, 3] if depth < 12 else [1])
        for i in range(n):
            if i:
                gen_item(it.separator, depth, rng, out)
            gen_item(it.node, depth, rng, out)
        return
    if isinstance(it, G.Group):
        return gen_rhs(it.rhs, depth, rng, out)
    if isinstance(it, G.Rhs):
        return gen_rhs(it, depth, rng, out)
    if isinstance(it, G.StringLeaf):
        out.append(ast.literal_eval(it.value))
        return
    if isinstance(it, G.NameLeaf):
        v = it.value
        if v == "NAME":
            out.append(rng.choice(NAMES))
        elif v == "NUMBER":
            out.append(rng.choice(NUMBERS))
        elif v == "STRING":
            out.append(rng.choice(STRINGS))
        elif v == "NEWLINE":
            out.append("\n")
        elif v == "INDENT":
            out.append("\x01")
        elif v == "DEDENT":
            out.append("\x02")
        elif v == "ENDMARKER":
            pass
        elif v == "TYPE_COMMENT":
            out.append("# type: int\n")
        elif v in ("FSTRING_START", "TSTRING_START"):
            out.append(v[0].lower() + "'")
        elif v in ("FSTRING_END", "TSTRING_END"):
            out.append("'")
        elif v in ("FSTRING_MIDDLE", "TSTRING_MIDDLE"):
            out.append("m")
        elif v == "SOFT_KEYWORD":
            out.append(rng.choice(["match", "case", "type", "_"]))
        elif v in RULES:
            gen_rule(v, depth + 1, rng, out)
        return


def gen_rhs(rhs, depth, rng, out):
    alts = rhs.alts
    if depth >= 14:
        # prefer the shortest alternatives once deep
        alts = sorted(alts, key=lambda a: len(a.items))[:max(1, len(alts) // 3)]
    alt = rng.choice(alts)
    for it in alt.items:
        gen_item(it, depth, rng, out)


def gen_rule(name, depth, rng, out):
    if depth > 26:
        out.append(rng.choice(NAMES))
        return
    gen_rhs(RULES[name].rhs, depth, rng, out)


def render(tokens):
    """Join a token list into source, turning INDENT/DEDENT markers into indentation."""
    lines, cur, indent, parts = [], [], 0, []
    src = ""
    prev = ""
    at_line_start = True
    for t in tokens:
        if t == "\x01":
            indent += 1
            continue
        if t == "\x02":
            indent = max(0, indent - 1)
            continue
        if t == "\n" or t.endswith("\n") and t.startswith("#"):
            src += " " + t if t.startswith("#") else t
            at_line_start = True
            prev = ""
            continue
        if at_line_start:
            src += "    " * indent
            at_line_start = False
        elif prev and t and (prev[-1].isalnum() or prev[-1] in "_'\"") and (t[0].isalnum() or t[0] in "_'\""):
            src += " "
        elif t in ("=", "==", ":", "->", "+", "-", "if", "else", "in", "for") or prev in (",",):
            src += " "
        src += t
        prev = t
    return src


def gen_source(rng):
    r = rng.random()
    out = []
    if r < 0.45:
        gen_rule("statements", 0, rng, out)
    elif r < 0.7:
        gen_rule("expressions", 3, rng, out)
    elif r < 0.85:
        names = [n for n in RULES if n.startswith("invalid_")]
        gen_rule(rng.choice(names), 3, rng, out)
    else:
        gen_rule(rng.choice(["compound_stmt", "simple_stmts", "match_stmt", "class_def",
                             "function_def", "try_stmt", "with_stmt", "for_stmt", "lambdef",
                             "strings", "fstring", "tstring", "type_alias", "import_stmt"]),
                 2, rng, out)
    src = render(out)
    if rng.random() < 0.3 and "\n" not in src[:-1]:
        src = src.rstrip("\n")
    return src


# ---- corpus of snippets from CPython's tests

def corpus():
    base = V / "Lib" / "test"
    out = []
    for name in ["test_syntax.py", "test_exceptions.py", "test_fstring.py", "test_tstring.py",
                 "test_grammar.py", "test_string_literals.py", "test_future_stmt/test_future.py",
                 "test_patma.py", "test_type_params.py", "test_type_aliases.py", "test_tokenize.py",
                 "test_named_expressions.py", "test_positional_only_arg.py", "test_unpack_ex.py",
                 "test_generators.py", "test_coroutines.py", "test_compile.py", "test_ast/test_ast.py",
                 "test_unparse.py", "test_eof.py", "test_keywordonlyarg.py", "test_with.py"]:
        p = base / name
        if not p.exists():
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        try:
            tree = ast.parse(text)
        except SyntaxError:
            continue
        for n in ast.walk(tree):
            if isinstance(n, ast.Constant) and isinstance(n.value, str) and 0 < len(n.value) < 400:
                if "\0" in n.value:
                    continue
                if name == "test_syntax.py" and ">>>" in n.value:
                    for m in re.finditer(r">>> (.*(?:\n\.\.\. .*)*)", n.value):
                        s = re.sub(r"\n\.\.\. ?", "\n", m.group(1))
                        out.append(s)
                out.append(n.value)
    return sorted(set(out))


CORPUS = corpus()

REPIN = [
    # lazy imports, PEP 810
    "lazy import a\n", "lazy import a.b as c, d\n", "lazy from a import b\n", "lazy from . import b\n",
    "lazy from .a import b as c\n", "lazy from a import (b, c)\n", "lazy from a import *\n",
    "lazy from ... import b\n", "def f():\n  lazy import a\n", "try:\n  lazy import a\nfinally: pass\n",
    "lazy from __future__ import annotations\n", "lazy from __future__ import barry_as_FLUFL\n",
    "lazy = 1\n", "lazy\n", "lazy.a\n", "lazy(1)\n", "lazy import\n", "lazy from\n", "lazy from a\n",
    "lazy lazy import a\n", "lazy import lazy\n", "from lazy import lazy\n", "lazy: int\n",
    # `_warn_relative_import_of_lazy`
    "from . lazy import a\n", "from .. lazy import a\n", "from ... lazy import a\n", "from . . lazy import a\n",
    "from .lazy import a\n", "from ..lazy import a\n", "from .\\\n lazy import a\n", "from . lazy.b import a\n",
    "from . lazy2 import a\n", "from lazy import a\n", "x = 1\nfrom .  lazy import a\n",
    "from a lazy import b\n", "from . a lazy import b\n", "from a.b lazy import *\n",
    # `tok->barry_as_bdfl`
    "1 <> 2\n", "a <> b\n", "a<>b\n", "a <>= b\n", "(a <> b)\n",
    "from __future__ import barry_as_FLUFL\n1 <> 2\n", "from __future__ import barry_as_FLUFL\n1 != 2\n",
    "from __future__ import barry_as_FLUFL; 1 <> 2\n", "from __future__ import division, barry_as_FLUFL\na<>b\n",
    "from . import barry_as_FLUFL\n1 <> 2\n", "from __future__ import barry_as_FLUFL as x\n1 <> 2\n",
    # DictComp with no value
    "{**d for d in x}\n", "{**d for d in x if d}\n", "{**d async for d in x}\n", "{**a, **b for a in x}\n",
    "{**a: b for a in x}\n", "{a: **b for a in x}\n", "{*a for a in x}\n", "[*a for a in x]\n",
    "(*a for a in x)\n", "{a: *b for a in x}\n", "{**(a or b) for a in x}\n", "f(**a for a in x)\n",
    # signed patterns
    "match x:\n  case +1: pass\n", "match x:\n  case +1.5: pass\n", "match x:\n  case +1j: pass\n",
    "match x:\n  case +1+2j: pass\n", "match x:\n  case +1-2j: pass\n", "match x:\n  case {+1: a}: pass\n",
    "match x:\n  case +'a': pass\n", "match x:\n  case +x: pass\n", "match x:\n  case ++1: pass\n",
    "match x:\n  case -+1: pass\n", "match x:\n  case [+1, *a]: pass\n", "match x:\n  case 1+-2j: pass\n",
    # a missing comma
    "(a b)\n", "[a b]\n", "{a b}\n", "(a\nb)\n", "('a'\n 'b'\n c)\n", "(print a)\n", "print a\n", "exec a\n",
    "(1 2)\n", "f(a b)\n", "x = (1\n 'a'\n 2)\n", "a b\n", "[a\n b\n c]\n", "(a if b c)\n", "(a.b c.d)\n",
    "(print a b)\n", "('''a\nb''' c)\n", "(a\\\n b)\n", "{1: a b}\n", "[x for x in y z]\n",
    # `expecting '}'`
    "f'{a\n", "f'''{a\n\n'''\n", "f'{{a'\n", "f\"{a\n\"\n", "t'''{a\n'''\n", "f'''{\n\nx\n'''\n", "f'''{a:{b\n}'''\n",
    "f'''\n{a\n'''\n", "f'''{a\n{b\n'''\n", "x = f'''{(\n'''\n", "f'''{[a,\nb'''\n", "f'''{a}{b\n'''\n",
    # interpolation text
    "t'{x}'", "t'{x=}'", "t'{x = }'", "t'{ x = !r}'", "t'{x=:>3}'", "t'''{x=\n}'''", "t'''{x=\\\n}'''",
    "t'''{x=\\\n\\\n}'''", "t'''{x= \\\n }'''", "t'{x = y}'", "t'{x==y}'", "t'{x==y=}'", "t'{x   }'", "t'  {  x  }'",
    "t'''{x # c\n=}'''", "t'''{x=#c\n}'''", "t'''{'#'=}'''", "t'''{\"\\\"#x\"=#c\n}'''", "t'{a=!s:{b}}'",
    "f'''{\"\\\"#x\"=#c\n}'''", "f'''{'\\'#'=}'''", "f'''{x=#c\n}'''", "f'''{x#c\n=}'''", "f'''{x=\n#c\n}'''",
    "t'{x\u00a0=\u00a0}'", "t'''{x=\u2028}'''", "f'''{'é#'=#c\n}'''", "f'''{\"\\\\\"=#c\n}'''",
    # decode errors at a known location
    "f'\\N{foo}'", "f'''\n\\N{foo}'''", "t'\\xZ'", "f'a\\N{foo}b{x}'", "f'{x}\\U00110000'", "f'\\N{'", "'\\N{foo}'",
    "f'''a\nb\\xZ{x}'''", "x = f'\\u12'\n", "rf'\\N{foo}'", "f'{x:\\N{foo}}'",
    # lexer columns are characters now
    "é (]\n", "é = 0x\n", "é = 1__0\n", "é = 1e\n", "é = 012\n", "é = 0b2\n", "é = 0o8\n", "'é' 0xg\n",
    "éé = 1_\n", "数 = 0_\n", "'😀' = 0x\n", "é = 1é\n", "é = 0777\n", "é = 1.2.3e\n", "x = 'é'; y = 0b\n",
    # handler and alias names, as the parser sees them
    "try: pass\nexcept A as None: pass\n", "try: pass\nexcept* A as None: pass\n", "import a as None\n",
    "from a import b as True\n", "def None(): pass\n", "class False: pass\n", "async def None(): pass\n",
    "try: pass\nexcept A as b: pass\n", "try: pass\nexcept* A as b: pass\n",
]
LIBFILES = sorted(p for p in (V / "Lib").glob("*.py") if p.stat().st_size < 60000)


def mutate(src, rng):
    try:
        import io
        toks = [t.string for t in tokenize.generate_tokens(io.StringIO(src).readline)
                if t.type not in (tokenize.ENDMARKER,)]
    except Exception:
        toks = re.findall(r"\w+|\s+|.", src)
    if not toks:
        return src
    i = rng.randrange(len(toks))
    k = rng.random()
    if k < 0.3:
        del toks[i]
    elif k < 0.6:
        toks.insert(i, rng.choice(["(", ")", "[", "]", "{", "}", ":", ",", "=", "==", "*", "**", "if",
                                   "else", "for", "in", "lambda", "not", "yield", "await", "async",
                                   "1", "x", "'s'", "f'", "\\", "\n", "    ", "\t", "#", ".", "...",
                                   "->", ":=", "!", "@", "$", "?", "`", "None", "True", "import",
                                   "from", "as", "del", "class", "def", "return", "pass", "try",
                                   "except", "finally", "while", "with", "match", "case", "type"]))
    elif k < 0.8:
        j = rng.randrange(len(toks))
        toks[i], toks[j] = toks[j], toks[i]
    else:
        toks[i] = toks[i][:len(toks[i]) // 2]
    out = ""
    for t in toks:
        if out and out[-1].isalnum() and t[:1].isalnum():
            out += " "
        out += t
    return out


def source_names(src):
    """Runs of identifier characters in `src`. `\\w` will not do: an identifier may
    hold combining marks, which are XID_Continue but not alphanumeric."""
    run = ""
    for c in src + " ":
        if ("a" + c).isidentifier():
            run += c
        else:
            word = run.lstrip("0123456789")
            if word:
                yield word
            run = ""


def oracle_tables(src):
    """The two explicit oracles of the model (`Cfg`): names and NFKC."""
    ucn = {}
    for m in re.finditer(r"\\N\{([^}]*)\}", src):
        n = m.group(1)
        try:
            ucn[n] = ord(unicodedata.lookup(n))
        except (KeyError, TypeError):
            pass
    nfkc = []
    for w in source_names(src):
        if not w.isascii():
            n = unicodedata.normalize("NFKC", w)
            if n != w:
                nfkc.append([[ord(c) for c in w], [ord(c) for c in n]])
    return [[k, v] for k, v in ucn.items() if k.isascii()], nfkc


def make_case(src, rng):
    try:
        data = src.encode("utf-8")
    except UnicodeEncodeError:
        return None
    mode = rng.choices(["exec", "eval", "single", "func_type"], [80, 10, 8, 2])[0]
    ucn, nfkc = oracle_tables(src)
    c = {"mod": "pygrammar", "fn": "peg.parse", "src": list(data), "mode": mode,
         "ucn": ucn, "nfkc": nfkc}
    if rng.random() < 0.1:
        c["type_comments"] = True
    if rng.random() < 0.05:
        c["feature_version"] = rng.choice([4, 5, 6, 7, 8, 9, 10, 12, 13, 14])
    if rng.random() < 0.15:
        # PyCF_DONT_IMPLY_DEDENT, PyCF_ALLOW_INCOMPLETE_INPUT, CO_FUTURE_BARRY_AS_BDFL
        c["flags"] = rng.choice([0x200, 0x4000, 0x4200, 0x400000, 0x404200])
    return c


# ---- statements of the rules with rule-specific theorems (Peg/Rules/)

RULE_EXPRS = ["x", "a.b", "f(x)", "1", "-1", "+1", "~x", "(a, b)", "x if y else z", "lambda: 0",
              "await x", "[x]", "x ** y", "not x", "*x", "x := 1", "(x := 1)", "yield", "from",
              "import", "lazy", "raise", "1 2", "", "a, b", "-x ** -y", "2 ** 3 ** 4"]
RULE_NAMES = ["a", "a.b", "a.b.c", "a as b", "a, b", "lazy", "a as", ".a", "", "(a)", "*"]
RULE_FORMS = [
    "raise {e}", "raise {e} from {f}", "raise from {e}", "raise {e} from", "raise", "raise from",
    "return {e}", "return", "return {e}, {f}", "yield {e}", "yield from {e}", "yield",
    "x = yield {e}", "x = yield from {e}", "assert {e}", "assert {e}, {f}", "assert {e} = {f}",
    "assert {e}, {f} = {e}", "assert {e} := {f}", "import {n}", "lazy import {n}", "import",
    "lazy import", "import {n} from {m}", "lazy import {n} from {m}", "lazy from {n} import {m}",
    "lazy from {n} import", "from {n} import", "from {n} lazy import {m}", "lazy {n}",
    "match x:\n case {s}{k}: pass", "match x:\n case {s}{k} | {s}{k}j: pass",
    "{u}{u}{e}", "{e} ** {u}{f}", "{e} ** {f} ** {e}", "{u}{e} ** {f}", "await {e} ** {f}",
    "pass", "break", "continue", "pass; break", "x += {e}", "x @= {e}", "x **= {e}", "x //= {e}",
    "for {n} in {e}:\n pass", "for {n} in {e}:\n pass\nelse:\n pass", "for {n} in :\n pass",
    "for {n} in {e} pass", "async for {n} in {e}:\n pass", "@{n}\nclass C: pass", "@{n}\ndef f(): pass",
    "class C({e}): pass", "while {e}:\n pass", "try:\n pass\nfinally:\n pass", "match {e}:\n case {k}: pass",
    "match = {e}", "type = {e}", "type X = {e}", "global {n}", "nonlocal {n}", "global",
    "not {e}", "not not {e}", "{e} < {f}", "{e} < {f} <= {e}", "{e} not in {f}", "{e} is not {f}",
    "x: {e}", "x: {e} = {f}", "(x): {e}", "x.y: {e} = {f}", "{n} = {e}", "a = b = {e}", "{e} = {f}",
    "x = {e} = {f}", "x += ", "x += {e} = {f}", "{n} += {e}", "from {n} import {m}", "from . import {m}",
    "from .. {n} import {m}", "lazy from . import {m}", "from {n} import", "from import {m}",
    "async def f():\n async for {n} in {e}:\n  pass", "x = {e} = {f} = 2", "f() = {e}", "del f()",
    "del {e}", "if {e}:\n pass\nelif {f}:\n pass\nelse:\n pass", "if {e}: pass\nelse pass",
    "if {e}:\npass", "while {e}:\n pass\nelse:\n pass", "while {e}: {f}", "if {e}: {f}; {e}",
    "{e}, {f}", "{e},", "{e}, {f},", "x = {e} if {f} else {e}", "lambda: {e}", "type X[T] = {e}",
    # try / except / except* / finally / elif (Peg/Rules/Try.lean, Except.lean)
    "try:\n pass\nexcept {e}:\n pass", "try:\n pass\nexcept {e} as {n}:\n pass",
    "try:\n pass\nexcept {e}, {f}:\n pass", "try:\n pass\nexcept:\n pass\nelse:\n pass\nfinally:\n pass",
    "try:\n pass\nexcept* {e}:\n pass", "try:\n pass\nexcept* {e} as {n}:\n pass",
    "try:\n pass\nexcept* {e}, {f}:\n pass", "try:\n pass\nexcept*:\n pass", "try pass", "try:\n pass",
    "try:\n pass\nfinally pass", "try:\n pass\nfinally:\n pass", "try:\n pass\nexcept {e}:\n pass\nexcept* {f}:\n pass",
    "try:\n pass\nexcept {e} {f}:\n pass", "try:\n pass\nexcept* {e} as {f}:\n pass", "try:\n pass\nelse:\n pass",
    "if {e}:\n pass\nelif {f}:\n pass\nelif {e}:\n pass", "if {e}:\n pass\nelif {f} pass", "if {e}:\n pass\nelif:\n pass",
    # with (Peg/Rules/With.lean)
    "with {e}:\n pass", "with {e} as {n}:\n pass", "with ({e}, {f}):\n pass", "with ({e} as x, {f} as y,):\n pass",
    "with ({e}, {f}) as {n}:\n pass", "with ({e}): # type: int\n pass", "async with ({e}, {f}): # type: int\n pass",
    "async with ({e} as x): # type: int\n pass", "async with {e} as {n}: # type: int\n pass",
    "with {e} as {n}, {f}: # type: int\n pass", "async with ({e}):\n pass", "with {e} as {f} {e}:\n pass",
    "with {e}\n pass", "with ({e} as {f}):\n pass", "async with {e}:\n pass", "with:\n pass",
    # imports, definitions, annotations, defaults (Peg/Rules/Defs.lean)
    "from x import ({n})", "from x import ({n},)", "from x import {n},", "from x import *", "from x import (*)",
    "from x import {n} {m}", "@{e}\nclass C: pass", "@{e}\n@{f}\nclass C({e}): pass", "class C[T]({e}, x={f}): pass",
    "class C(): pass", "class {n}: pass", "class C:\npass", "@{e}\ndef f(): pass", "@{e}\nasync def f(): pass",
    "def f({n}) -> {e}: pass", "def f[T](x: {e} = {f}, *a: *{e}): pass", "async def f(x={e}): pass",
    "def f(x=): pass", "def f(): # type: () -> int\n pass", "def f(*a: {e}): pass", "def f(x: {e}, y={f}): pass",
    "@{e}\nx = 1", "def f({e}): pass", "lambda x={e}: x",
    # left-recursive operators and invalid_assert_stmt (Peg/Rules/LeftRec*.lean, InvalidAssert.lean)
    "{e} - {f} - {e}", "{e} + {f} - {e} + {f}", "{e} * {f} @ {e}", "{e} @ {f}", "{e} // {f} % {e} / {f}",
    "{e} << {f} >> {e}", "{e} | {f} ^ {e} & {f}", "{e} | {f} | {e}", "{e} + not {f}", "{e} * not {f}",
    "{e} << not {f}", "{e} -", "{e} & & {f}", "assert {e}, {f} := {e}", "assert {e} = {f}, {e}",
    "assert ({e}) = {f}", "assert {e}, ({f}) = {e}",
    # match_stmt and decorators (Peg/Rules/Match.lean, Decorators.lean)
    "match {e}:\n case 1: pass", "match {e}\n case 1: pass", "match {e}:\ncase 1: pass", "match {e}, {f}:\n case _: pass",
    "match:\n case 1: pass", "@{e}\n@{f}\n@{e}\ndef g(): pass", "@{e} @{f}\ndef g(): pass", "@\ndef g(): pass",
    "@{e}\n\ndef g(): pass", "@{e}\nclass C: pass",
    # primary, t_primary, atom, slices, targets (Peg/Rules/Primary.lean, TPrimary.lean, Atom.lean,
    # Targets.lean, Targets2.lean)
    "{e}.b(c)[d]", "f({e} for x in y)", "f({e} for x in y, 1)", "f({e})({f})", "f(x for x in {e})[0]",
    "a[{e}:{f}:{e}]", "a[{e}, {f}]", "a[{e},]", "a[*{e}]", "a[::]", "a[{e}:]", "a[:{f}]", "a[{e}, *{f}]",
    "{e}.b = 1", "{e}[0] = 1", "{e}.b.c = 1", "{e}(x).b = 1", "*{e}, = 1", "{e}, {f} = 1", "[{e}, *{f}] = 1",
    "({e}) = 1", "({e}, {f}) = 1", "[{e}] = 1", "* {e} = 1", "**{e}, = 1", "{e}(x for x in y).b = 1",
    "del {e}.x, {f}[0]", "del ({e}, {f})", "del [{e}]", "del {e},", "del ({e})", "del {e}[{f}:]",
    "a.{n}", "True.x", "None[0]", "...", "...[0]", "f(**{e})", "a.b(c)[{e}].d = {f}", "x[a := 1]",
    "x[a, b:c]", "{e}.", "{e}[", "{e}(", "{e}[]", "(x for x in {e})", "[{e}]", "{{{e}}}", "{{{e}: {f}}}",
    "'s'.x", "1 .real", "1.real", "f'{e}'.x", "for {e}.x in y: pass", "for {e}[0] in y: pass",
    "with a as {e}.b: pass", "with a as ({e}, {f}): pass", "x: {e}[0] = 1", "{e}.x: int",
    # imports, patterns, invalid assignments (Peg/Rules/Imports.lean, Patterns.lean, InvalidTargets.lean)
    "import {n}.x as y", "import a . b . c", "import a.b as {n}", "from x import a as b, c as {n}",
    "from x import ({n}, a as b,)", "import a, b.c as d, {n}",
    "match {e}:\n case (a): pass", "match {e}:\n case (a,): pass", "match {e}:\n case a | {k}: pass",
    "match {e}, {f}:\n case _: pass", "match {e},:\n case [a, *_]: pass", "match {e}:\n case (): pass",
    "match {e}:\n case a.b | c.d: pass", "match {e}:\n case (a | b) as c: pass", "match {e}:\n case {k}, *r: pass",
    "match {e}:\n case [{k}, (a, b)]: pass", "match {e}:\n case _ | _: pass", "match *{e}, {f}:\n case _: pass",
    "({e}, {f}): int", "[{e}]: int", "(({e}, {f})): int", "{e}, {f}: int", "{e}: int", "{e} += 1",
    "({e}) += 1", "{e}, {f} += 1", "del {e}, f()", "del ({e}, {e} + 1)", "{e} = yield = 1",
    # invalid_assignment '=' alternatives, t_primary fallbacks, import-as targets
    # (Peg/Rules/InvalidTargets.lean, TPrimary.lean, AsTarget2.lean)
    "x = {e} = 1", "x = y = {e} = 1", "a, {e} = 1", "x = yield {e} = 1", "yield = {e}", "x = (yield) = {e}",
    "[a, {e}] = 1", "x = {e}, {f} = 1", "{e}[0] = 1", "{e}(x) = 1", "{e}(x for x in y) = 1",
    "{e}[0](1) = 2", "a.b[{e}].c = 1", "for {e}(x)[0] in y: pass", "del {e}(x)[0]", "{e}.b(c)[d] = 1",
    "import a as {e}", "from x import a as {e}", "import a.b as {e}, c", "from x import (a as {e})",
    "import a as {n} {m}", "from x import a as {n}; y", "import a as b{u}", "import a as ({n})",
    "if x: import a as b else: pass", "import a as b = {e}", "from x import a as b, c as {e}",
    # patterns (Peg/Rules/Patterns2.lean)
    "match x:\n case {s}{k} {s}{k}j: pass", "match x:\n case {s}1.5 + 2j: pass", "match x:\n case -1 - 1j: pass",
    "match x:\n case 1 + 1: pass", "match x:\n case 1j + 1j: pass", "match x:\n case -{k}: pass",
    "match x:\n case None | True | False: pass", "match x:\n case 'a' 'b' | f'{e}': pass",
    "match x:\n case a.b.c: pass", "match x:\n case a.b(): pass", "match x:\n case a.b = 1: pass",
    "match x:\n case a.b as {n}: pass", "match x:\n case {k} as _: pass", "match x:\n case {k} as y.z: pass",
    "match x:\n case {{}}: pass", "match x:\n case {{**r}}: pass", "match x:\n case {{**r,}}: pass",
    "match x:\n case {{{k}: a}}: pass", "match x:\n case {{{k}: a, **r}}: pass", "match x:\n case {{{k}: a,}}: pass",
    "match x:\n case {{a.b: c, 'k': d, None: e, -1: f, 1+2j: g}}: pass", "match x:\n case {{**_}}: pass",
    "match x:\n case {{{k}: a, **r, }}: pass", "match x:\n case {{**r, {k}: a}}: pass", "match x:\n case {{x: 1}}: pass",
    "match x:\n case C(): pass", "match x:\n case C({k}): pass", "match x:\n case C({k},): pass",
    "match x:\n case C(a={k}): pass", "match x:\n case C(a={k},): pass", "match x:\n case C({k}, a={k}): pass",
    "match x:\n case a.b.C({k}, *r): pass", "match x:\n case C(a=1, {k}): pass", "match x:\n case C(a.b=1): pass",
    "match x:\n case [*_, *r]: pass", "match x:\n case [*{n}]: pass", "match x:\n case (*a, b): pass",
    "match x:\n case *a: pass", "match x:\n case {k} if {e}: pass", "match x:\n case {k} if {e} := 1: pass",
    "match x:\n case {k} if: pass", "match x:\n case {k}:\n  pass\n case _:\n  pass",
    "match x:\n case {k} if {e}:\n  {f}", "match x:\n case a, b if {e}: pass",
    # parameters and their lambda twins, group/invalid_group, star sequences
    # (Peg/Rules/Params*.lean, Invalid2.lean, Exprs4.lean)
    "def f({p}): pass", "def f({p}, /): pass", "def f({p}, /, {q}): pass", "def f({p}, *, {q}): pass",
    "def f({p}, *{n}, {q}): pass", "def f(*, {q}): pass", "def f({p}, **{n}): pass", "def f(*{n}: *{e}): pass",
    "def f({p}, *{n}, {q}, **k): pass", "def f(a=1, {p}): pass", "def f({p}, /, *, {q}, **k,): pass",
    "def f(\n {p}, # type: int\n {q}\n): pass", "def f({p}, # type: int\n): pass", "def f(*, **k): pass",
    "def f(**k, {p}): pass", "def f(/, {p}): pass", "def f({p}, /, /): pass", "def f(*a, *b): pass",
    "lambda {p}: 0", "lambda {p}, /: 0", "lambda {p}, /, {q}: 0", "lambda {p}, *, {q}: 0",
    "lambda {p}, *{n}, {q}: 0", "lambda *, {q}: 0", "lambda {p}, **{n}: 0", "lambda *{n}, {q}, **k: 0",
    "lambda a=1, {p}: 0", "lambda ({p}): 0", "lambda {p}, /, *, {q}, **k,: 0", "lambda **k, {p}: 0",
    "lambda /, {p}: 0", "lambda *, **k: 0", "lambda {p} {q}: 0", "lambda *a, *b: 0", "lambda {p}, (b): 0",
    "({e})", "(*{e})", "(**{e})", "(*{e}, {f})", "({e}, *{f})", "(yield {e})", "({e} := 1)", "(*{e} for x in y)",
    "[*{e}]", "[{e}, *{f},]", "{{*{e}, {f}}}", "({e},)", "(*{e},)", "[*{e} if x else y]", "{{*{e} or z}}",
    "(**{e} for x in y)", "f(**{e}, *{f})", "print((*{e}))", "x = (**{e})",
    # displays, comprehensions, call arguments, type parameters
    # (Peg/Rules/Comps*.lean, Args*.lean)
    "{{{e}: {f}, **{e}}}", "{{**{e}, {f}: 1,}}", "{{{e}:}}", "{{{e}: {f} for x in y}}", "{{**{e} for x in y}}",
    "{{**{e} for x in y if {f}}}", "[{e} for x in y if {f} if z]", "{{{e} for x in y}}", "({e} for x in y)",
    "({e} async for x in y)", "[{e} async for x in y]", "[{e} for x in]", "[{e} for {f} in y]",
    "[{e} for x in y for z in {f}]", "({e} := 1 for x in y)", "(*{e} for x in y)", "[*{e} for x in y]",
    "{{*{e} for x in y}}", "async def g():\n [{e} async for x in y]", "{e}, {f}, {e}", "({e}, {f},)",
    "f({e}, {f})", "f({e}, *{f})", "f({e}, x={f})", "f(**{e}, x={f})", "f(x={e}, *{f})", "f(*{e}, **{f})",
    "f({e}, {f}=1)", "f({e} for x in y)", "f(x={e} for x in y)", "f({e},)", "f(x={e},)", "f(**{e}, *{f})",
    "f(x=1, {e})", "f({e} := 1)", "f(x := {e})", "f(*{e} if x else y)",
    "def f[{n}](): pass", "def f[{n}: {e}](): pass", "def f[{n} = {e}](): pass", "def f[*{n}](): pass",
    "def f[*{n} = *{e}](): pass", "def f[**{n}](): pass", "def f[**{n} = {e}](): pass", "class C[{n},]: pass",
    "type X[{n}: {e} = {f}] = int", "def f[{n}, *Ts, **P](): pass", "def f[](): pass", "def f[*{n}: {e}](): pass",
    # rules stated as equations (Peg/Rules/Spec*.lean): invalid_ rules, statements, targets, strings
    "def f(**{n}={e}): pass", "def f(**{n}, {p}): pass", "def f(**{n}, *a): pass", "def f(**{n}, /): pass",
    "lambda **{n}={e}: 0", "lambda **{n}, {p}: 0", "lambda **{n}, **b: 0", "class C[]: pass", "type X[] = {e}",
    "{e} <> {f}", "{e} < > {f}", "{e} <>", "f(*)", "print(*)", "x = {e} if {f} else *{e}",
    "x = {e} if {f} else **{e}", "{{**{e} if {f} else {e}}}", "{{*{e}: 1}}", "{{**{e}: 1}}", "{{{e}: *{f}}}",
    "{{{e}: **{f}}}", "{{{e}: 1, {f}}}", "{{{e}:}}", "{{{e}:,}}", "{{{e}: 1, *{f}: 2}}", "{u}not {e}",
    "{e} + not {f}", "{e} // not {f}", "{e} @ not {f}", "{e} % not {f}", "{e} | not {f}",
    "if {e}\n pass", "if {e}:\npass", "if x:\n pass\nelif {e}\n pass", "if x:\n pass\nelif {e}:\npass",
    "if x:\n pass\nelse:\npass", "if x:\n pass\nelse:\n pass\nelif {e}:\n pass", "while {e}\n pass",
    "while {e}:\npass", "for {n} in {e}\n pass", "for {n} in {e}:\npass", "async def g():\n async for {n} in {e}:\n pass",
    "def f({p}):\npass", "async def f({p}) -> {e}:\npass", "def f[T]({p}):\npass", "def f:\n pass", "def f({p}) pass",
    "class C\n pass", "class C({e}):\npass", "class C[T]({e})\n pass", "try:\npass", "try:\n pass\n{e}",
    "try:\n pass\nexcept {e}, {f} as y:\n pass", "try:\n pass\nexcept {e}\n pass", "try:\n pass\nexcept\n pass",
    "try:\n pass\nexcept {e} as {f}:\n pass", "try:\n pass\nexcept* {e}, {f} as y:\n pass",
    "try:\n pass\nexcept* {e}\n pass", "try:\n pass\nexcept*:\n pass", "try:\n pass\nexcept*\n pass",
    "try:\n pass\nexcept* {e} as {f}:\n pass", "try:\n pass\nfinally:\npass", "try:\n pass\nexcept {e}:\npass",
    "try:\n pass\nexcept:\npass", "try:\n pass\nexcept* {e}:\npass", "try:\n pass\nexcept* {e}:\n pass\nexcept {f}:\n pass",
    "match {e}\n case 1: pass", "match {e}:\ncase 1: pass", "case {k}:\n pass", "match x:\n case {k}\n  pass",
    "match x:\n case {k}:\n pass", "with {e}, {f},:\n pass", "with {e}\n pass", "with ({e}, {f})\n pass",
    "with {e}:\npass", "async def g():\n async with ({e} as b):\n pass", "with {e} as {f}:\n pass",
    "with {e} as ({f}, 1):\n pass", "for {e} in x: pass", "[x for {e} in y]", "[x for a {e} in y]",
    "from {n} lazy import {m}", "from .{n} lazy import ({m})", "from a import {m},\n", "from a import\n",
    "match x:\n case a as {e}: pass", "match x:\n case C(a=1, {k}): pass", "match x:\n case C({k}, a=1, b, c): pass",
    "match x:\n case {{**r, {k}: a}}: pass", "match x:\n case {{{k}: a, **r, 2: b,}}: pass",
    "f(**{e}, *{f})", "f({e} for a in b, {f})", "f({n}={e} for a in b)", "f({e}, {n}=)", "f({n}=)",
    "f({e}, {f} for b in c)", "f({e}, {f} for b in c, d)", "f({n}=1, {e})", "f(**{e}, {f})", "f(True=1)",
    "f(None=1)", "f({e}={f})", "f(**{e}={f})", "print {e}", "exec {e}", "{n} {e}", "def f[*T: {e}](): pass",
    "def f[**P: {e}](): pass", "'a' {e} 'b'", "{e} {f}", "{e} if {f}", "{e} if {f} else pass",
    "pass if {e} else pass", "f'{{lambda x: {e}}}'", "t'{{lambda x: {e}}}'", "({e} := 1) := 2",
    "{e} := 1", "if {n} = {e}: pass", "if {e} = 1: pass", "if ({e}) = 1: pass", "[**{e} for a in b]",
    "(**{e} for a in b)", "[{e}, {f} for a in c]", "{{{e}, {f} for a in c}}", "[{e}, for a in c]",
    "def f(*): pass", "def f(*, **k): pass", "def f(*{n}={e}): pass", "def f(*a, *b): pass", "def f(*, # type: int\n): pass",
    "lambda *: 0", "lambda *, **k: 0", "lambda *{n}={e}: 0", "lambda *,: 0", "lambda {n}=: 0", "lambda {p}=, b: 0",
    "type X = {e}", "type {n}[T] = {e}", "x = 1; {e}", "{e};", "{e}; {f};", "del ({e}, {f}), [{e}]",
    "[{e}, *{f}] = 1", "({e}, {f},) = 1", "[] = {e}", "() = {e}", "{e}.x: int = 1", "{e}[0]: int",
    "f'{{{e}}}'", "f'{{{e}!r}}'", "f'{{{e}=}}'", "f'{{{e}:>{f}}}'", "f'{{{e}!}}'", "f'{{{e}!z}}'", "f'{{{e}:{{{f}}}}}'",
    "t'{{{e}}}'", "t'{{{e}!r}}'", "t'{{{e}=}}'", "t'{{{e}:>{f}}}'", "t'{{{e}!}}'", "t'{{{e}!z}}'", "t'{{{e}:{{{f}}}}}'",
    "f'{{x:{{{e}:}}'", "t'{{x:{{{e}:}}'", "t'{{x:{{{e}}}'", "f'{{{e}'", "t'{{{e}'", "f'{{'", "t'{{'", "f'{{=}}'",
    "t'{{!}}'", "f'{{:}}'", "t'{{}}}}'", "'a' t'{{{e}}}'", "t'{{{e}}}' 'a'", "t'a' t'b'", "f'a' 'b' f'{{{e}}}'",
    "b'a' t'b'", "u'a' 'b'", "'a' b'b'",
]
RULE_PARAMS = ["a", "a, b", "a=1", "a, b=2", "a: int", "a: int = 1", "a=1, b", "*a", "**a", "a, *b",
               "a=1, /", "a, /", "*, a", "a, b, /, c", "a=1, b=2", "a=", "1", "(a)", "a:", "a b", ""]


def gen_rule_target(rng):
    def pick(xs):
        return rng.choice(xs)
    form = pick(RULE_FORMS)
    src = form.format(e=pick(RULE_EXPRS), f=pick(RULE_EXPRS), n=pick(RULE_NAMES),
                      m=pick(RULE_NAMES), s=pick(["", "+", "-", "+ ", "- ", "--", "~"]),
                      k=pick(["1", "0", "1.5", "1j", "0x10", "1_0", "x", "(1)"]),
                      u=pick(["", "-", "+", "~", "not ", "- "]),
                      p=pick(RULE_PARAMS), q=pick(RULE_PARAMS))
    if rng.random() < 0.3:
        src = "def f():\n    " + src.replace("\n", "\n    ")
    if rng.random() < 0.2:
        src = rng.choice(["while x:\n    ", "for a in b:\n    ", "if x:\n    "]) + src
    return src + rng.choice(["\n", "\n", "", " \n", "\nx\n", ";\n", " # c\n"])


# ---- the string helpers of Parser/action_helpers.c (Peg/HelperProps.lean): literal parts and
# their escapes, conversions (repr of the name, ZWJ), debug fields, format specs (\N{...} splits a
# spec into two constants), concatenation of u/U/b/B/r/f/t literals, invalid escapes in multi-line
# strings (the warning lines)

STR_BODIES = ["", "a", "ab", r"\d", r"\n", r"a\db", r"\x41", r"\N{DIGIT ONE}", r"\N{BEL}x",
              r"\u00e9", r"\101", r"\777", r"\8", "é", r"é\d", "\\\n", "\n\\d\n", "a\nb",
              r"\{", r"\xZ", r"\N{foo}", "''", r"\'", "\n\n\\d"]
STR_FIELDS = ["{x}", "{x!r}", "{x!s}", "{x!a}", "{x!z}", "{x!ab}", "{x! r}", "{x!r }", "{x!\u200d}",
              "{x!a\u200d}", "{x!\ufb01}", "{x=}", "{x = }", "{x=!r}", "{x=:>3}", "{x=!s:^{w}}",
              "{x:}", "{x:>3}", "{x:{y}}", "{x:a{y}b}", r"{x:\N{DIGIT ONE}b}", r"{x:\N{DIGIT ONE}}",
              r"{x:\N{DIGIT ONE}\N{DIGIT TWO}}", r"{x:a\N{BEL}}", r"{x:{y}\N{BEL}}", r"{x:\xZ}",
              r"{x:\d}", "{x:{{}}}", "{{", "}}", "{x:{y=}}", "{ x }", "{x\n=}", "{x:{y:{z}}}"]
STR_PREFIXES = ["", "u", "U", "r", "R", "b", "B", "rb", "Br", "f", "F", "rf", "fR", "t", "T", "rt",
                "tR"]
STR_QUOTES = ["'", '"', "'" * 3, '"' * 3]


def gen_str_literal(rng):
    pfx = rng.choice(STR_PREFIXES)
    q = rng.choice(STR_QUOTES)
    fields = "f" in pfx.lower() or "t" in pfx.lower()
    parts = []
    for _ in range(rng.choice([0, 1, 1, 2, 3])):
        parts.append(rng.choice(STR_FIELDS if fields and rng.random() < 0.5 else STR_BODIES))
    body = "".join(parts)
    if len(q) == 1 and rng.random() < 0.9:
        body = body.replace("\n", "")
    return pfx + q + body + q


def gen_string_helpers(rng):
    lits = [gen_str_literal(rng) for _ in range(rng.choice([1, 1, 2, 2, 3]))]
    src = rng.choice([" ", "", "\n "]).join(lits)
    head = rng.choice(["x = ", "", "f(", "(", "print("])
    if head.endswith("("):
        return head + src + ")\n"
    if "\n " in src:
        src = "(" + src + ")"
    return head + src + "\n"


LAZY_FORMS = ["from {d} lazy import x\n", "from {d}lazy import x\n", "from {d} lazy import (a,\n b)\n",
              "x = 1\nfrom {d} lazy import x\n", "from {d} lazy import x\ny = (\n",
              "from {d} lazy import x\nfrom {d} lazy import y\n", "lazy from {d} import x\n",
              "from {d} lazy import *\n", "def f():\n    from {d} lazy import x\n",
              "from {d}  lazy import x as y, z\n", "from {d} lazy import x\n1 +\n",
              "if x:\n  from {d} lazy import x\nelse:\n  pass\n", "from {d} lazy.b import x\n",
              "from {d} lazy import x; from {d} lazy import y\n", "from {d} \\\n lazy import x\n",
              "from {d}\tlazy import x\n", "from {d} lazy import x # c\n", "from {d} lazy import\n",
              "from {d} lazy import x\n'\\d'\n", "lazy from {d} lazy import x\n"]
LAZY_DOTS = [".", "..", "...", ". .", ". ...", "....", ".. .", "", "a"]


def gen_lazy_case(rng):
    """`_warn_relative_import_of_lazy` under a warnings filter that may turn it into an error."""
    src = rng.choice(LAZY_FORMS).replace("{d}", rng.choice(LAZY_DOTS))
    c = make_case(src, rng)
    if c is None:
        return None
    c["fn"] = "peg.parse"
    c["mode"] = rng.choice(["exec", "exec", "exec", "single"])
    c.pop("flags", None)
    c.pop("feature_version", None)
    # Only warnings the model turns into errors may be present.
    with warnings.catch_warnings(record=True) as seen:
        warnings.simplefilter("always")
        try:
            compile(src, "<unknown>", c["mode"], flags=ast.PyCF_ONLY_AST, dont_inherit=True)
        except Exception:
            pass
    if any(not str(w.message).startswith("'from ") for w in seen):
        return c
    c["warn_error"] = rng.choice([["SyntaxWarning"], ["SyntaxWarning", "DeprecationWarning"],
                                  ["DeprecationWarning"], []])
    return c


def gen_case_peg(rng):
    if rng.random() < 0.04:
        return gen_lazy_case(rng)
    if rng.random() < 0.15:
        c = make_case(gen_string_helpers(rng), rng)
        if c is not None and rng.random() < 0.35:
            c["fn"] = "peg.warn"
        return c
    if rng.random() < 0.3:
        c = make_case(gen_rule_target(rng), rng)
        # the rule statements pin type comments and CHECK_VERSION paths: reach them more often
        if c is not None and c["mode"] == "exec":
            if rng.random() < 0.2:
                c["type_comments"] = True
            if rng.random() < 0.1:
                c["feature_version"] = rng.choice([4, 9, 10, 13])
        return c
    if rng.random() < 0.12:
        src = rng.choice(REPIN)
        if rng.random() < 0.3:
            src = mutate(src, rng)
        c = make_case(src, rng)
        if c is not None and rng.random() < 0.4:
            c["fn"] = "peg.warn"
        return c
    r = rng.random()
    if r < 0.4:
        src = gen_source(rng)
    elif r < 0.5:
        src = mutate(gen_source(rng), rng)
    elif r < 0.75:
        src = rng.choice(CORPUS)
    elif r < 0.95:
        src = mutate(rng.choice(CORPUS), rng)
    elif r < 0.995:
        path = rng.choice(LIBFILES)
        text = path.read_text(encoding="utf-8", errors="replace")
        lines = text.splitlines(True)
        i = rng.randrange(len(lines))
        src = "".join(lines[i:i + rng.choice([1, 2, 5, 20])])
    else:
        src = rng.choice(LIBFILES).read_text(encoding="utf-8", errors="replace")
    return make_case(src, rng)


def run_python_peg(c):
    src = bytes(c["src"]).decode("utf-8")
    flags = ast.PyCF_ONLY_AST | c.get("flags", 0)
    if c.get("type_comments"):
        flags |= ast.PyCF_TYPE_COMMENTS
    fv = c.get("feature_version", -1)
    if c["fn"] == "peg.warn":
        with warnings.catch_warnings(record=True) as seen:
            warnings.simplefilter("always")
            try:
                compile(src, "<unknown>", c["mode"], flags=flags, _feature_version=fv, dont_inherit=True)
            except Exception:
                pass
        return {"ok": [[w.category.__name__, str(w.message), w.lineno] for w in seen]}
    try:
        with warnings.catch_warnings():
            for cat in c.get("warn_error", []):
                warnings.simplefilter("error", getattr(builtins, cat))
            t = compile(src, "<unknown>", c["mode"], flags=flags, _feature_version=fv, dont_inherit=True)
        return {"ok": enc(t)}
    except SyntaxError as e:
        text = None if e.text is None else [ord(x) for x in e.text]
        return {"exc": type(e).__name__,
                "msg": f"{e.msg}|{e.lineno}|{e.offset}|{e.end_lineno}|{e.end_offset}|"
                       + (str(text).replace(" ", "") if text is not None else "None")}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": f"{e}|None|None|None|None|None"}




# ---- part lexer

LEX_EDGE = ["", "\n", "\r", "\r\n", "\n\n", " ", "\t", "\f", "\\", "\\\n", "\\\r\n", "\\\n\n", "\\x", "#", "# c",
        "#\n", "  #\n", "a", "a\n", "if x:\n  y\n", "if x:\n\ty\n        z\n", "if x:\n        y\n\tz\n",
        "if x:\n    y\n  z\n", "(", ")", "(]", "[)", "{", "}", "((\n))", "(\n", "'", '"', "'''", '"""',
        "'a", "'a\\", "'a\\\n", "'''a", "'''a\n", "b'é'", "0x", "0xg", "0o8", "0o", "0b2", "0b", "1_", "1__0",
        "0_0", "00", "01", "0777", "1e", "1e+", "1ea", "1if x else y", "1and 2", "1or 2", "1in x", "1is x",
        "1not in x", "0x1for x in y", "0b1or 1", "1jif x else y", "1.2.3", "1..", "...", "..", ".", ".5",
        "$", "?", "!", "`", "!=", "<>", "->", ":=", "**=", "//=", ">>=", "<<=", "@=", "é", "数", "€", "a€",
        "\u00a0", "a\u00a0", "\u200b", "f'", "f'{", "f'{x", "f'{x}", "f'{x!", "f'{x!r", "f'{x:", "f'{x:y",
        "f'}'", "f'{}'", "f'{{'", "f'}}'", "f'{{}}'", "f'{x}}'", "f'{x:{y}}'", "f'{x:{y:{z}}}'",
        "f'{x:{y:{z:{w}}}}'", "f'{a:{b:{c:{d:{e}}}}}'", "f'{(}'", "f'{)}'", "f'{]}'", "f'''{\n}'''",
        "f'''\n{x}\n'''", "f'{x\n}'", "f'''{x:\n}'''", "f'{x:\n}'", "t'{x=}'", "t'''{x=\n}'''",
        "f'\\N{BULLET}'", "f'\\N'", "f'\\{x}'", "rf'\\{x}'", "f'\\'", "f'{x=!r:^3}'", "f'{x=#\n}'",
        "f'''{x #c\n=}'''", "ub''", "bf''", "ft''", "tb''", "ur''", "BR''", "Rb''", "rF''", "fR''", "Tr''",
        "    a\n", "\ta\n", "\f\ta\n", "\\\n    a\n", "   \\\n a\n", "a\\\n", "a\\", "x = 1 \\\n  + 2\n",
        "def f():\n\tpass\n        pass\n",
        "(]\n", "[)\n", "{)\n", "(\n]\n", "[\n}\n", "f'{(]}'\n", "f'{[)}'\n", "f'{{(]}}'\n", "f'{a(]}'\n",
        "f'{)}'\n", "f'{]}'\n", "f\'\'\'{(\n]}\'\'\'\n", "f'{x:{(]}}'\n", "t'{(]}'\n", "f'{(}'\n", "f'{[}'\n",
        "1 <> 2\n", "a<>b\n", "<>\n", "<>=\n", "a <>= b\n", "<<>\n", "<>>\n",
        "é (]\n", "é )\n", "é = 0x\n", "é = 1__0\n", "\'é\' $\n", "é ?\n", "数 = 1e\n", "f'é{(]}'\n",
        "f'{a\n", "f\'\'\'{a\n\n\'\'\'\n", "f\'\'\'{(\n\'\'\'\n", "f\'\'\'{a}{b\n\'\'\'\n", "t\'\'\'{a\n\'\'\'\n",
        "f\'\'\'{\"\\\"#x\"=#c\n}\'\'\'\n", "t\'\'\'{\'\\\'#\'=}\'\'\'\n", "t\'\'\'{x=#c\n}\'\'\'\n",
        "f\'\'\'{x=!r\n}aaa\'\'\'\n", "lazy import a\n", "lazy from a import b\n", "from . lazy import a\n"]
LEX_EDGE.append("def f(a):pass\nf\"{f lambda a=(:'\u00e0'\n)}\"")
LEX_EDGE.append("(" * 201 + ")" * 201)
LEX_EDGE.append("".join(" " * i + "if x:\n" for i in range(102)))
LEX_EDGE.append("f'{" * 151)
LEX_EDGE.append("f'''{x=!r\n}" + "a" * 40 + "'''\n")
LEX_EDGE.append("t'''{x\n!r\n}" + "a" * 40 + "'''\n")


def gen_text(rng):
    r = rng.random()
    if r < 0.3:
        return rng.choice(LEX_EDGE)
    if r < 0.4:
        return mutate(rng.choice(LEX_EDGE), rng)
    if r < 0.6:
        return gen_source(rng)
    if r < 0.9:
        return mutate(rng.choice(CORPUS), rng)
    if r < 0.999:
        path = rng.choice(LIBFILES)
        lines = path.read_text(encoding="utf-8", errors="replace").splitlines(True)
        i = rng.randrange(len(lines))
        return "".join(lines[i:i + rng.choice([1, 2, 5, 20, 60])])
    return rng.choice(LIBFILES).read_text(encoding="utf-8", errors="replace")


COOKIES = ["# coding: latin-1\n", "#coding=utf-8\n", "# -*- coding: ascii -*-\n", "# vim: set fileencoding=utf_8 :\n",
           "  # coding: UTF-8\n", "\f# coding: Latin_1-unix\n", "x = 1 # coding: latin-1\n", "#\n# coding: latin-1\n",
           "\n# coding: latin-1\n", "x\n# coding: latin-1\n", "#\n#\n# coding: latin-1\n", "# coding:\n", "# coding: \n",
           "# coding : latin-1\n", "# encoding: iso-8859-1\n", "# coding: iso_latin_1-x\n", "#coding:utf8\n", "# coding=", "#cod",
           "", "\n", "# nothing\n", "#\r# coding: ascii\n", "#\r\n# coding: ascii\r\n"]


def gen_untok_toks(rng):
    """Hand-built tokens for `Untokenizer.untokenize`: an FSTRING_MIDDLE with a brace that may end
    in a line break (`\r\n` is one break to `splitlines`, Lib/tokenize.py:258), then a token on
    the next line, at a column the brace escaping may or may not have moved the end past."""
    body = rng.choice(["a{", "{", "a}", "}}", "a{b", "ab"]) + rng.choice(["\r\n", "\n", "\r", "", "\x0b"])
    lines = body.splitlines()
    erow = 1 + body.count("\n") + body.replace("\r\n", "\n").count("\r") + body.count("\x0b")
    ecol = 0 if body and body[-1] in "\r\n\x0b" else len(lines[-1]) if lines else 0
    toks = [[token.FSTRING_MIDDLE, [ord(c) for c in body], 1, 0, erow, ecol]]
    if rng.random() < 0.9:
        col = rng.choice([0, 1, 2, ecol, ecol + 1])
        toks.append([token.NAME, [ord("x")], erow, col, erow, col + 1])
    return toks


def gen_case_lex(rng):
    if rng.random() < 0.05:
        return {"mod": "pygrammar", "fn": "lex.untokenize_toks", "toks": gen_untok_toks(rng)}
    r = rng.random()
    if r < 0.1:
        return {"mod": "pygrammar", "fn": "lex.cookie", "src": list(rng.choice(COOKIES).encode())}
    if r < 0.25:
        text = gen_text(rng)
        try:
            text.encode("utf-8")
            list(tokenize.generate_tokens(io.StringIO(text).readline))
        except Exception:
            return None
        if "\0" in text:
            return None
        return {"mod": "pygrammar", "fn": "lex.untokenize", "text": [ord(c) for c in text]}
    text = gen_text(rng)
    if rng.random() < 0.1:
        text = text.replace("\n", rng.choice(["\r\n", "\r", "\n\n", "\n\f", " \n", "\t\n"]))
    try:
        text.encode("utf-8")
    except UnicodeEncodeError:
        return None
    if "\0" in text:
        return None
    return {"mod": "pygrammar", "fn": "lex.tokens", "text": [ord(c) for c in text],
            "extra": rng.random() < 0.7}


def run_python_lex(c):
    if c["fn"] == "lex.cookie":
        try:
            enc = tokenize.detect_encoding(io.BytesIO(bytes(c["src"])).readline)[0]
        except SyntaxError as e:
            enc = e.msg.rsplit(": ", 1)[1]
        return {"ok": [ord(x) for x in enc]}
    if c["fn"] == "lex.untokenize_toks":
        toks = [(t[0], "".join(map(chr, t[1])), (t[2], t[3]), (t[4], t[5]), "") for t in c["toks"]]
        try:
            return {"ok": [ord(x) for x in tokenize.Untokenizer().untokenize(toks)]}
        except (ValueError, IndexError):
            return {"ok": None}
    if c["fn"] == "lex.untokenize":
        text = "".join(map(chr, c["text"]))
        try:
            out = tokenize.untokenize(tokenize.generate_tokens(io.StringIO(text).readline))
            return {"ok": [ord(x) for x in out]}
        except (ValueError, IndexError):
            return {"ok": None}
    text = "".join(map(chr, c["text"]))
    toks = []
    err = None
    try:
        for t in _tokenize.TokenizerIter(io.StringIO(text).readline, extra_tokens=c["extra"]):
            toks.append([t[0], [ord(x) for x in t[1]], t[2][0], t[2][1], t[3][0], t[3][1],
                         [len(t[4]), sum(map(ord, t[4]))]])
    except SyntaxError as e:
        tx = "None" if e.text is None else "[" + ",".join(str(ord(x)) for x in e.text) + "]"
        err = f"{type(e).__name__}|{e.msg}|{e.lineno}|{e.offset}|{tx}"
    except Exception as e:
        err = f"{type(e).__name__}|{e}|None|None|None"
    return {"ok": [toks, err]}




# ---- part tokenize: the pure-Python functions of Lib/tokenize.py (lean/PyLean/PyGrammar/Lexer/TokPy.lean)

class TokStop(StopIteration):
    pass


class TokAttr(AttributeError):
    pass


class TokSyn(SyntaxError):
    pass


TOK_EXC = {"ValueError": ValueError, "StopIteration": StopIteration, "TokStop": TokStop,
           "AttributeError": AttributeError, "TokAttr": TokAttr, "LookupError": LookupError,
           "KeyError": KeyError, "SyntaxError": SyntaxError, "IndentationError": IndentationError,
           "TabError": TabError, "TokSyn": TokSyn, "UnicodeError": UnicodeError,
           "KeyboardInterrupt": KeyboardInterrupt}


def tok_mro(cls):
    return [c.__name__ for c in cls.__mro__ if c is not object]


def tok_exc_spec(rng, pool):
    cls = rng.choice(pool)
    spec = {"mro": tok_mro(TOK_EXC[cls]), "msg": rng.choice(["v", "boom", "", "x y"]),
            "lineno": None, "offset": None, "_cls": cls}
    if issubclass(TOK_EXC[cls], SyntaxError):
        spec["msg"] = rng.choice(["unterminated triple-quoted string literal (detected at line 3)",
                                  "invalid token", "x unterminated triple-quoted string literal",
                                  "unterminated triple-quoted string litera", "m"])
        if rng.random() < 0.8:
            spec["lineno"] = rng.choice([0, 1, 7, -1])
            spec["offset"] = rng.choice([0, 1, 12, -3])
    return spec


def tok_mk_exc(spec):
    cls = TOK_EXC[spec["_cls"]]
    if issubclass(cls, SyntaxError):
        if spec["lineno"] is None:
            return cls(spec["msg"])
        return cls(spec["msg"], ("f", spec["lineno"], spec["offset"], "t"))
    if cls is StopIteration or cls is TokStop:
        return cls()
    return cls(spec["msg"])


def tok_strip(spec):
    return {k: v for k, v in spec.items() if not k.startswith("_")}


def tok_enc_exc(e):
    if isinstance(e, SyntaxError):
        msg, lineno, offset = e.msg, e.lineno, e.offset
    elif isinstance(e, tokenize.TokenError):
        msg, (lineno, offset) = e.args[0], e.args[1]
    else:
        msg = e.args[0] if e.args else ""
        lineno = offset = None
    ctx = type(e.__context__).__name__ if e.__context__ is not None else None
    return ["exc", type(e).__name__, msg, lineno, offset, ctx, e.__suppress_context__]


TOK_OTHER = [(None, "NoneType"), (0, "int"), (7, "int"), (1.5, "float"), (0.0, "float"), ([], "list"),
             ([1], "list")]
COOKIE_NAMES = ["latin-1", "utf-8", "UTF-8", "utf8", "ascii", "rot13", "hex", "foo", "utf-16", "cp1252",
                "Latin_1-unix", "iso_latin_1-x", "UTF_8-unix", "euc-jp", "big5", "base64", "idna", "utf-8-sig",
                "utf_8_sig", "iso-8859-1", "ISO-8859-15", "latin-1-", "iso-latin-1", "koi8-r", "x.y", "zlib",
                "uu", "utf-32", "punycode", "mbcs", "unicode_escape", "raw-unicode-escape", "LATIN-1-xxxxxxxx"]


def tok_cookie_line(rng):
    name = rng.choice(COOKIE_NAMES)
    form = rng.choice(["# coding: {}\n", "#coding={}\n", "# -*- coding: {} -*-\n", "  # vim: set fileencoding={} :\n",
                       "\f# coding:\t{}\r\n", "x = 1 # coding: {}\n", "# coding : {}\n", "#coding:{}", "# coding: \n",
                       "#\tcoding={}\x00\n", "# coding={} \xff\n", "# coding:{}\n# coding: ascii\n",
                       "#codingcoding:{}\n", "# c\x85coding={}\n", "#\ncoding: {}\n", "##coding:{}\n",
                       "# coding=  {}é\n"])
    return form.format(name).encode("latin-1", "replace") if rng.random() < 0.5 else form.format(name).encode("utf-8")


def tok_bytes_line(rng):
    r = rng.random()
    if r < 0.35:
        b = tok_cookie_line(rng)
    elif r < 0.6:
        b = rng.choice([b"", b"\n", b"#\n", b"  \t\f\n", b"\r\n", b"#!/usr/bin/python\n", b"x = 1\n", b"\xff\n",
                        b"\xc3\xa9\n", b"x\x00\n", b"\x00", b"\f", b"#", b" ", b"\r", b"print('\xe9')\n", b"\xed\xa0\x80\n",
                        b"\xef\xbb", b"\xef\xbb\xbf", b"\xef\xbb\xbf\xef\xbb\xbf", b"# \xc3\n", b"\xe2\x82"])
    else:
        b = bytes(rng.choice(b" \t\f#\n\r\x00ac=:-_.\xff\xc3\xa9\x80") for _ in range(rng.randrange(6)))
        if rng.random() < 0.3:
            b = b"# coding" + b
    if rng.random() < 0.25:
        b = b"\xef\xbb\xbf" + b
    return b


def tok_lval(rng):
    r = rng.random()
    if r < 0.8:
        b = tok_bytes_line(rng)
        return {"k": "barr" if rng.random() < 0.2 else "bytes", "v": list(b)}
    if r < 0.9:
        s = rng.choice(["", "x\n", "# coding: latin-1\n", "\n"])
        return {"k": "str", "v": [ord(c) for c in s]}
    i = rng.randrange(len(TOK_OTHER))
    v, tp = TOK_OTHER[i]
    return {"k": "other", "tp": tp, "t": bool(v), "_i": i}


def tok_rl_spec(rng, n):
    outs = []
    for _ in range(n):
        if rng.random() < 0.12:
            outs.append({"raise": tok_exc_spec(rng, ["ValueError", "StopIteration", "TokStop", "AttributeError",
                                                       "KeyError"])})
        else:
            outs.append({"ret": tok_lval(rng)})
    return outs


def tok_lval_obj(lv):
    if lv["k"] == "bytes":
        return bytes(lv["v"])
    if lv["k"] == "barr":
        return bytearray(lv["v"])
    if lv["k"] == "str":
        return "".join(map(chr, lv["v"]))
    return copy.copy(TOK_OTHER[lv["_i"]][0])


def tok_enc_lval(v):
    if type(v) is bytes:
        return {"k": "bytes", "v": list(v)}
    if type(v) is bytearray:
        return {"k": "barr", "v": list(v)}
    if type(v) is str:
        return {"k": "str", "v": [ord(c) for c in v]}
    return {"k": "other", "tp": type(v).__name__, "t": bool(v)}


def tok_fn_spec(rng):
    r = rng.random()
    if r < 0.3:
        return {"k": "noself"}
    if r < 0.45:
        return {"k": "none"}
    if r < 0.75:
        return {"k": "obj", "repr": rng.choice(["'x.py'", "<stdin>", "3", "b'f'"])}
    if r < 0.88:
        return {"k": "raise", "e": tok_exc_spec(rng, ["ValueError", "AttributeError", "TokAttr", "KeyError"])}
    return {"k": "objraise", "e": tok_exc_spec(rng, ["ValueError", "KeyError"])}


class TokReadline:
    """`readline` objects: the outcomes in order, then `b""`; the `name` of `__self__` per spec."""

    def __init__(self, outs):
        self.outs, self.n = outs, 0

    def __call__(self):
        i = self.n
        self.n += 1
        if i >= len(self.outs):
            return b""
        o = self.outs[i]
        if "raise" in o:
            raise tok_mk_exc(o["raise"])
        return tok_lval_obj(o["ret"])


def tok_exc_json(e):
    return {"mro": tok_mro(type(e)), "msg": str(e) if not isinstance(e, StopIteration) else "",
            "lineno": None, "offset": None}


def tok_oracle(c):
    """The codec registry, as CPython has it, on every name and byte string the case can ask."""
    lines = [bytes(o["ret"]["v"]) for o in c["rl"][:2]
             if "ret" in o and o["ret"]["k"] in ("bytes", "barr")]
    cands = []
    for b in lines:
        cands += [b, b[3:]]
    if len(lines) == 2:
        cands += [lines[0] + lines[1], lines[0][3:] + lines[1]]
    names = {"utf-8", "utf-8-sig"}
    for b in cands:
        m = tokenize.cookie_re.match(b)
        if m:
            n = tokenize._get_normal_name(m.group(1).decode())
            names |= {n, n + "-sig"}
    lookup, decode = [], []
    for n in sorted(names):
        try:
            codecs.lookup(n)
            lookup.append([[ord(x) for x in n], None])
        except Exception as e:
            lookup.append([[ord(x) for x in n], tok_exc_json(e)])
        for b in sorted(set(cands)):
            try:
                b.decode(n)
                decode.append([[ord(x) for x in n], list(b), None])
            except Exception as e:
                decode.append([[ord(x) for x in n], list(b), tok_exc_json(e)])
    return lookup, decode


# -- Untokenizer / untokenize (lean/PyLean/PyGrammar/Lexer/TokPyUntok.lean)

UNT_TYPES = [0, 1, 2, 3, 4, 5, 6, 55, 59, 60, 61, 62, 63, 64, 65, 66, 68, 67, 58]
UNT_STRS = ["", "a", "x ", " ", "{", "}", "{{", "}}", "\\N{DASH}", "\\\\N{x}", "\\\\\\N{y}z}", "a{b}c", "N{", "\\{",
            "{x}\n", "a\r\n}", "a\nb{", "\x0c}", "} {", "\x1c{", "é", "\udcff", "\U0001f600", "    ", "\t",
            "utf-8", "ascii", "latin-1", "nope", "'s'", '"t"', "f\"", "t'", "\\", "\n", "\r\n", "{}{}", "\\N{a}{b}",
            "N{a}", "\\N}", "}x{"]
UNT_LINES = ["", "x\n", "x \\\n", "x \t\\\r\n", "a\r\n", "\\", "  \\\\\n", "y\x0c　\\\n", "　", "z \r", " ",
             "q\\\r\n\\", "a b"]
UNT_ENCS = ["utf-8", "ascii", "latin-1", "nope", "utf-16", "utf-8-sig", "cp1252"]


def unt_pos(rng, prev):
    r = rng.random()
    if r < 0.5:
        return [prev[0] + rng.choice([0, 0, 0, 1, 2]), prev[1] + rng.choice([0, 0, 1, 2, 4])]
    if r < 0.7:
        return [prev[0] + rng.choice([-1, 0, 1]), prev[1] + rng.choice([-3, -1, 0, 1])]
    return [rng.choice([0, 1, 2, 3, -1]), rng.choice([0, 1, 2, 4, 8, -2])]


def unt_hand(rng):
    out, prev = [], [1, 0]
    for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 12])):
        n = rng.choice([5] * 12 + [2] * 3 + [0, 1, 3, 4, 6])
        ty = rng.choice(UNT_TYPES)
        s = rng.choice(UNT_STRS)
        if ty == 68 and rng.random() < 0.8:
            s = rng.choice(UNT_ENCS)
        if ty in (60, 63) and rng.random() < 0.5:
            s = "".join(rng.choice("{}N\\ax\n") for _ in range(rng.randrange(7)))
        a = unt_pos(rng, prev)
        b = [a[0] + rng.choice([0, 0, 1]), a[1] + rng.choice([0, 1, 2, 3])] if rng.random() < 0.8 else unt_pos(rng, a)
        prev = b
        out.append({"n": n, "t": ty, "s": s, "a": a, "b": b, "l": rng.choice(UNT_LINES)})
    return out


def unt_real(rng):
    text = gen_text(rng) if rng.random() < 0.6 else rng.choice(LEX_EDGE)
    toks = []
    try:
        for t in tokenize.generate_tokens(io.StringIO(text).readline):
            toks.append(t)
            if len(toks) > 60:
                break
    except Exception:
        pass
    if rng.random() < 0.3:
        toks = [tokenize.TokenInfo(68, rng.choice(UNT_ENCS), (0, 0), (0, 0), "")] + toks
    out = [{"n": 5, "t": t.type, "s": t.string, "a": list(t.start), "b": list(t.end), "l": t.line} for t in toks]
    r = rng.random()
    if r < 0.25 and out:
        for o in out[rng.randrange(len(out)):]:
            o["n"] = 2
    elif r < 0.35 and out:
        i = rng.randrange(len(out))
        out[i] = dict(out[i], **rng.choice(unt_hand(rng) or [{"n": 3}]))
    elif r < 0.45 and out:
        del out[rng.randrange(len(out))]
    return out


def unt_obj(o, kind):
    vals = [o["t"], o["s"], tuple(o["a"]), tuple(o["b"]), o["l"]]
    n = o["n"]
    vals = (vals + ["extra"] * max(0, n - 5))[:n]
    if kind == "info" and n == 5:
        return tokenize.TokenInfo(*vals)
    if kind == "list":
        return list(vals)
    return tuple(vals)


class UntIt:
    def __init__(self, items, fin):
        self.items, self.fin, self.n = items, fin, 0

    def __iter__(self):
        return self

    def __next__(self):
        i = self.n
        self.n += 1
        if i < len(self.items):
            return self.items[i]
        if self.fin is not None:
            raise tok_mk_exc(self.fin)
        raise StopIteration


def unt_exc(e):
    return ["exc", tok_mro(type(e)), [ord(x) for x in str(e)]]


def unt_exc_spec(e):
    return {"mro": tok_mro(type(e)), "msg": str(e), "lineno": None, "offset": None}


def unt_state(ut):
    return [[[ord(x) for x in t] for t in ut.tokens], ut.prev_row, ut.prev_col, ut.prev_type,
            [ord(x) for x in ut.prev_line], None if ut.encoding is None else [ord(x) for x in ut.encoding]]


def unt_set_state(ut, st):
    ut.tokens = ["".join(map(chr, t)) for t in st[0]]
    ut.prev_row, ut.prev_col, ut.prev_type = st[1], st[2], st[3]
    ut.prev_line = "".join(map(chr, st[4]))
    ut.encoding = None if st[5] is None else "".join(map(chr, st[5]))


def unt_rand_state(rng):
    return [[[ord(x) for x in rng.choice(["a", "{", "}", " ", ""])] for _ in range(rng.choice([0, 0, 1, 2]))],
            rng.choice([1, 1, 0, 2, 5]), rng.choice([0, 0, 1, 3, 7]), rng.choice([None, 3, 61, 1, 4]),
            [ord(x) for x in rng.choice(UNT_LINES)], rng.choice([None, None, [ord(x) for x in "ascii"]])]


FMT_EXC = ["ValueError", "AttributeError", "KeyboardInterrupt", "LookupError"]
FMT_VALS = ["", "C", "\x1b[0m", "\x1b[1;31m", "<", ">", "é", "  "]
FMT_SYN = ["comment", "string", "reset", "number", "op", "soft_keyword"]
FMT_TOK = ["whitespace", "error", "position", "delimiter"]
FMT_STRS = ["", "x", "+", "**=", "(", ")", "->", "...", "!=", "'a'", "\n", "é", "\udcff", "~", "a" * 20,
            ":=", "@", "if", "\\"]


def fmt_val(rng, p):
    if rng.random() < p:
        return {"_e": tok_exc_spec(rng, FMT_EXC)}
    return {"s": rng.choice(FMT_VALS)}


def fmt_attrs(rng, names, p):
    return [[n, fmt_val(rng, p)] for n in names]


def fmt_theme(rng):
    if rng.random() < 0.04:
        return {"_e": tok_exc_spec(rng, FMT_EXC)}
    p = rng.choice([0, 0, 0, 0.02, 0.1])
    return {"syn": {"_e": tok_exc_spec(rng, FMT_EXC)} if rng.random() < 0.03 else {"a": fmt_attrs(rng, FMT_SYN, p)},
            "tok": {"_e": tok_exc_spec(rng, FMT_EXC)} if rng.random() < 0.03 else {"a": fmt_attrs(rng, FMT_TOK, p)}}


def fmt_strip(x):
    if isinstance(x, dict):
        return {("e" if k == "_e" else k): (tok_strip(v) if k == "_e" else
                                             [[n, fmt_strip(w)] for n, w in v] if k == "a" else fmt_strip(v))
                for k, v in x.items()}
    if isinstance(x, list):
        return [fmt_strip(v) for v in x]
    if isinstance(x, str):
        return [ord(c) for c in x]
    return x


def gen_case_fmt(rng):
    big = [0, 1, 9, 10, 99, 100, 12345, -1, -12, 10 ** 12]
    items = []
    for _ in range(rng.choice([0, 1, 2, 3, 5])):
        t = rng.choice(list(range(0, 70)) + [55] * 10 + [256, 70, -1, 100, 300])
        pos = [rng.choice(big), rng.choice(big)], [rng.choice(big), rng.choice(big)]
        items.append([t, rng.choice(FMT_STRS), pos[0], pos[1]])
    toks = ({"_e": tok_exc_spec(rng, FMT_EXC)} if rng.random() < 0.04 else
            {"items": items, "fin": tok_exc_spec(rng, FMT_EXC) if rng.random() < 0.1 else None})
    raw = {"gt": [fmt_theme(rng), fmt_theme(rng)], "toks": toks, "color": rng.random() < 0.5,
           "exact": rng.random() < 0.5, "n": len(items) + 2}
    c = {"mod": "pygrammar", "fn": "tok.fmt", "_raw": raw}
    for k, v in raw.items():
        if k == "toks":
            v = ({"e": tok_strip(v["_e"])} if "_e" in v else
                 {"items": [[t, [ord(x) for x in s], a, b] for t, s, a, b in v["items"]],
                  "fin": None if v["fin"] is None else tok_strip(v["fin"])})
        elif k == "gt":
            v = fmt_strip(v)
        c[k] = v
    return c


def fmt_obj(spec):
    vals = dict((n, v) for n, v in spec)

    class O:
        def __getattr__(self, name):
            v = vals[name]
            if "_e" in v:
                raise tok_mk_exc(v["_e"])
            return v["s"]
    return O()


def fmt_mk_theme(spec):
    if "_e" in spec:
        raise tok_mk_exc(spec["_e"])
    syn, tok = spec["syn"], spec["tok"]
    so = None if "_e" in syn else fmt_obj(syn["a"])
    to = None if "_e" in tok else fmt_obj(tok["a"])

    class Th:
        @property
        def syntax(self):
            if so is None:
                raise tok_mk_exc(syn["_e"])
            return so

        @property
        def tokenize(self):
            if to is None:
                raise tok_mk_exc(tok["_e"])
            return to
    return Th()


def run_python_fmt(c):
    import _colorize
    raw = c["_raw"]

    def get_theme(*, force_no_color):
        return fmt_mk_theme(raw["gt"][1 if force_no_color else 0])
    toks = raw["toks"]

    class It:
        def __iter__(self):
            if "_e" in toks:
                raise tok_mk_exc(toks["_e"])
            return self._gen()

        def _gen(self):
            for t, s, a, b in toks["items"]:
                yield tokenize.TokenInfo(t, s, tuple(a), tuple(b), "")
            if toks["fin"] is not None:
                raise tok_mk_exc(toks["fin"])
    saved = _colorize.get_theme
    _colorize.get_theme = get_theme
    out = []
    try:
        g = tokenize._format_tokens(It(), color=raw["color"], exact=raw["exact"])
        for _ in range(raw["n"]):
            try:
                out.append(["y", [ord(x) for x in next(g)]])
            except StopIteration:
                out.append(["stop"])
            except BaseException as e:
                out.append(unt_exc(e))
    finally:
        _colorize.get_theme = saved
    return {"ok": out}


def gen_case_untok(rng):
    r = rng.random()
    if r < 0.1:
        s = rng.choice(UNT_STRS + ["'", '"', "'\"", "\\", "\x00", "\x7f", "\xa0", "​", "\U000e0001"])
        return {"mod": "pygrammar", "fn": "tok.repr", "t": rng.choice(list(range(-2, 72)) + [256, 255, 257, 300]),
                "s": [ord(x) for x in s], "a": unt_pos(rng, [1, 0]), "b": unt_pos(rng, [1, 0]),
                "l": [ord(x) for x in rng.choice(UNT_LINES + ["'", "\"'"])]}
    r = rng.random()
    if r < 0.12:
        s = rng.choice(UNT_STRS)
        if rng.random() < 0.7:
            s = "".join(rng.choice("{}N\\a\n") for _ in range(rng.randrange(10)))
        return {"mod": "pygrammar", "fn": "tok.esc", "s": [ord(x) for x in s]}
    if r < 0.25:
        st = unt_rand_state(rng)
        return {"mod": "pygrammar", "fn": "tok.addws", "st": st, "start": unt_pos(rng, [st[1], st[2]]),
                "bc": rng.random() < 0.3}
    items = unt_hand(rng) if rng.random() < 0.5 else unt_real(rng)
    for o in items:
        o["_k"] = rng.choice(["tuple", "tuple", "info", "list"])
    c = {"mod": "pygrammar", "fn": "tok.untokm" if rng.random() < 0.3 else "tok.untok"}
    if rng.random() < 0.03:
        c["_bad"] = rng.choice([5, None, 1.5])
        try:
            iter(c["_bad"])
        except TypeError as e:
            c["iterr"] = unt_exc_spec(e)
    else:
        c["_items"] = items
        c["items"] = [{k: ([ord(x) for x in v] if k in ("s", "l") else v) for k, v in o.items() if not k.startswith("_")}
                      for o in items]
        fin = tok_exc_spec(rng, ["ValueError", "LookupError", "AttributeError", "KeyboardInterrupt"]) \
            if rng.random() < 0.15 else None
        c["_fin"] = fin
        c["fin"] = None if fin is None else {"mro": fin["mro"], "msg": fin["msg"], "lineno": None, "offset": None}
    if c["fn"] == "tok.untokm":
        c["st"] = unt_rand_state(rng) if rng.random() < 0.3 else [[], 1, 0, None, [], None]
    c["enc"] = []
    return c


def unt_iterable(c):
    if "iterr" in c:
        return c["_bad"], None
    it = UntIt([unt_obj(o, o["_k"]) for o in c["_items"]], c["_fin"])
    return it, it


def run_python_untok(c):
    fn = c["fn"]
    if fn == "tok.repr":
        t = tokenize.TokenInfo(c["t"], "".join(map(chr, c["s"])), tuple(c["a"]), tuple(c["b"]),
                               "".join(map(chr, c["l"])))
        try:
            return {"ok": [ord(x) for x in repr(t)]}
        except Exception as e:
            return {"ok": unt_exc(e)}
    if fn == "tok.esc":
        return {"ok": [ord(x) for x in tokenize.Untokenizer().escape_brackets("".join(map(chr, c["s"])))]}
    if fn == "tok.addws":
        ut = tokenize.Untokenizer()
        unt_set_state(ut, c["st"])
        try:
            (ut.add_backslash_continuation if c["bc"] else ut.add_whitespace)(tuple(c["start"]))
            return {"ok": unt_state(ut)}
        except Exception as e:
            return {"ok": unt_exc(e)}
    obj, it = unt_iterable(c)
    if fn == "tok.untokm":
        ut = tokenize.Untokenizer()
        unt_set_state(ut, c["st"])
        try:
            r = [ord(x) for x in ut.untokenize(obj)]
        except BaseException as e:
            r = unt_exc(e)
        return {"ok": [r, unt_state(ut), 0 if it is None else it.n]}
    try:
        out = tokenize.untokenize(obj)
        r = ["bytes", list(out)] if isinstance(out, bytes) else ["str", [ord(x) for x in out]]
    except BaseException as e:
        r = unt_exc(e)
    return {"ok": [r, 0 if it is None else it.n]}


# -- Untokenizer.compat called directly, over arbitrary token objects (`CTok` in TokPyUntok.lean)

class CompatObj:
    """A token whose `__getitem__` answers an int key and a slice key separately."""

    def __init__(self, i0, hd):
        self.i0, self.hd = i0, hd

    def __getitem__(self, k):
        what = self.i0 if isinstance(k, int) else self.hd
        if isinstance(what, dict):
            raise tok_mk_exc(what)
        return what


CPT_NONSUB = [None, 5, 1.5, object()]


def cpt_read(f):
    try:
        return {"ok": f()}
    except BaseException as e:
        return {"e": unt_exc_spec(e)}


def cpt_head(obj):
    def go():
        a, b = obj[:2]
        return [a, [ord(x) for x in b]]
    return cpt_read(go)


def cpt_tok(rng, hand):
    """A token object and its JSON for the model: a tuple/list/TokenInfo (`UTok.toC`), a
    non-subscriptable object (`nonSubC`), or a `CompatObj` whose reads the model is given."""
    r = rng.random()
    if r < 0.75:
        o = dict(rng.choice(hand)) if hand and rng.random() < 0.7 else {
            "n": 2, "t": rng.choice(UNT_TYPES), "s": rng.choice(UNT_STRS), "a": [1, 0], "b": [1, 0], "l": ""}
        o["n"] = rng.choice([2] * 8 + [5] * 4 + [0, 1, 3])
        kind = rng.choice(["tuple", "tuple", "list", "info"])
        obj = unt_obj(o, kind)
        seq = "list" if isinstance(obj, list) else "tuple"
        return obj, {"k": "seq", "seq": seq, "n": o["n"], "t": o["t"], "s": [ord(x) for x in o["s"]]}
    if r < 0.85:
        obj = rng.choice(CPT_NONSUB)
        return obj, {"k": "nonsub", "tp": type(obj).__name__}
    pool = ["ValueError", "KeyError", "LookupError", "KeyboardInterrupt"]
    i0 = tok_exc_spec(rng, pool) if rng.random() < 0.3 else rng.choice(UNT_TYPES)
    x = rng.random()
    if x < 0.3:
        hd = tok_exc_spec(rng, pool)
    elif x < 0.45:
        hd = tuple([rng.choice(UNT_TYPES), "a", "b"][:rng.choice([0, 1, 3])])
    else:
        hd = (rng.choice(UNT_TYPES), rng.choice(UNT_STRS))
    obj = CompatObj(i0, hd)
    return obj, {"k": "obj", "i0": cpt_read(lambda: obj[0]), "hd": cpt_head(obj)}


def gen_case_compat(rng):
    hand = unt_hand(rng) if rng.random() < 0.5 else unt_real(rng)
    tok, tj = cpt_tok(rng, hand)
    objs, js = [], []
    for _ in range(rng.choice([0, 1, 2, 3, 5, 8, 12])):
        o, j = cpt_tok(rng, hand)
        objs.append(o)
        js.append(j)
    c = {"mod": "pygrammar", "fn": "tok.compat", "tok": tj, "_tok": tok,
         "st": unt_rand_state(rng) if rng.random() < 0.4 else [[], 1, 0, None, [], None]}
    if rng.random() < 0.06:
        c["_bad"] = rng.choice([5, None, 1.5])
        try:
            iter(c["_bad"])
        except TypeError as e:
            c["it"] = {"iterr": unt_exc_spec(e)}
    else:
        fin = tok_exc_spec(rng, ["ValueError", "LookupError", "KeyboardInterrupt"]) if rng.random() < 0.15 else None
        c["_objs"], c["_fin"] = objs, fin
        c["it"] = {"items": js, "fin": None if fin is None else tok_strip(fin)}
    return c


def run_python_compat(c):
    if "_bad" in c:
        obj, it = c["_bad"], None
    else:
        obj = it = UntIt(c["_objs"], c["_fin"])
    ut = tokenize.Untokenizer()
    unt_set_state(ut, c["st"])
    try:
        ut.compat(c["_tok"], obj)
        r = None
    except BaseException as e:
        r = unt_exc(e)
    return {"ok": [r, unt_state(ut), 0 if it is None else it.n]}


def untok_enc_table(c):
    """The `str.encode` answer the model will ask for: run `Untokenizer.untokenize` and encode."""
    if c["fn"] != "tok.untok" or "iterr" in c:
        return []
    obj, it = unt_iterable(c)
    ut = tokenize.Untokenizer()
    try:
        out = ut.untokenize(obj)
    except BaseException:
        return []
    if ut.encoding is None:
        return []
    try:
        res = {"ok": list(out.encode(ut.encoding))}
    except BaseException as e:
        res = {"raise": unt_exc_spec(e)}
    return [[[ord(x) for x in ut.encoding], [ord(x) for x in out], res]]


def gen_case_open(rng):
    c = {"mod": "pygrammar", "fn": "tok.open", "rl": tok_rl_spec(rng, rng.choice([1, 2, 2, 3]))}
    c = tok_finish(c, rng)
    for k in ("bopen", "seek", "wrap", "mode", "close"):
        spec = (tok_exc_spec(rng, ["ValueError", "AttributeError", "KeyboardInterrupt", "LookupError", "TokSyn"])
                if rng.random() < 0.12 else None)
        c["_" + k] = spec
        c[k] = None if spec is None else tok_strip(spec)
    return c


def run_python_open(c):
    rl = TokReadline(c["_rl"])
    f = c["_fname"]
    ev = []
    fname_obj = object()

    def seek(self, *a):
        ev.append(["seek", list(a)])
        if c["_seek"] is not None:
            raise tok_mk_exc(c["_seek"])

    def close(self):
        ev.append(["close"])
        if c["_close"] is not None:
            raise tok_mk_exc(c["_close"])
    attrs = {"readline": lambda self: rl(), "seek": seek, "close": close}
    if f["k"] == "none":
        attrs["name"] = None
    elif f["k"] == "obj":
        text = f["repr"]
        attrs["name"] = type("N", (), {"__repr__": lambda self: text})()
    elif f["k"] in ("raise", "objraise"):
        spec = f["e"]

        def boom(self):
            raise tok_mk_exc(spec)
        attrs["name"] = property(boom) if f["k"] == "raise" else type("N", (), {"__repr__": boom})()
    buf = type("B", (), attrs)()

    def fake_open(filename, mode):
        if filename is not fname_obj or mode != "rb":
            raise AssertionError("open called with the wrong arguments")
        if c["_bopen"] is not None:
            raise tok_mk_exc(c["_bopen"])
        return buf

    class W:
        def __init__(self, buffer, encoding, line_buffering=False):
            ev.append(["wrap", [ord(x) for x in encoding], line_buffering, buffer is buf])
            if c["_wrap"] is not None:
                raise tok_mk_exc(c["_wrap"])

        def __setattr__(self, k, v):
            ev.append(["mode", [ord(x) for x in v]] if k == "mode" else ["attr", k])
            if c["_mode"] is not None:
                raise tok_mk_exc(c["_mode"])
    saved = tokenize._builtin_open, tokenize.TextIOWrapper
    tokenize._builtin_open, tokenize.TextIOWrapper = fake_open, W
    try:
        try:
            t = tokenize.open(fname_obj)
            r = ["ok", type(t) is W]
        except BaseException as e:
            r = tok_enc_exc(e)
    finally:
        tokenize._builtin_open, tokenize.TextIOWrapper = saved
    return {"ok": [r, [["rl", rl.n]] + ev if c["_bopen"] is None else ev]}


def gen_case_tokenize(rng):
    if rng.random() < 0.08:
        return gen_case_open(rng)
    if rng.random() < 0.08:
        return gen_case_fmt(rng)
    if rng.random() < 0.06:
        return gen_case_compat(rng)
    if rng.random() < 0.4:
        c = gen_case_untok(rng)
        c["enc"] = untok_enc_table(c)
        return c
    r = rng.random()
    if r < 0.45:
        c = {"mod": "pygrammar", "fn": "tok.detect", "rl": tok_rl_spec(rng, rng.choice([1, 2, 2, 3]))}
        return tok_finish(c, rng)
    if r < 0.5:
        s = rng.choice(["utf-8", "UTF_8", "utf-8-x", "Latin_1", "latin-1-y", "ISO-8859-1", "iso_latin_1",
                        "iso-latin-1-zzzzzzzzz", "utf-8İ", "İutf-8", "utfK-8", "LATINK",
                        "UTF-8İİİİİİİ", "aaaaaaaaaaaautf-8", "utf-8-", "utf-", "", "İso-8859-1", "ıso-8859-1",
                        "UTF_8_", "latin -1", "utf‑8", "Ｕtf-8", "utf-8\U0001f600", "ǅ", "ΣUTF-8"])
        if rng.random() < 0.4:
            s = "".join(rng.choice("uUtTfF-_8lLaAiInNsSoO19İKK") for _ in range(rng.randrange(14)))
        return {"mod": "pygrammar", "fn": "tok.normal", "s": [ord(x) for x in s]}
    if r < 0.55:
        ty = rng.choice([55, 55, 55, 1, 2, 54, 0, -1, 300, 7])
        s = rng.choice(list(token.EXACT_TOKEN_TYPES) + ["<>", "", "a", "...", "....", "=>", "!==", " +", "(("])
        return {"mod": "pygrammar", "fn": "tok.exact", "type": ty, "s": s}
    if r < 0.6:
        s = rng.choice(["unterminated triple-quoted string literal (detected at line 2)", "unterminated string literal",
                        "x unterminated triple-quoted string literal", "unterminated triple-quoted string litera",
                        "", "EOF", "Unterminated triple-quoted string literal",
                        "unterminated triple-quoted f-string literal (detected at line 1)",
                        "unterminated triple-quoted string literalunterminated triple-quoted string literal"])
        return {"mod": "pygrammar", "fn": "tok.transform", "s": s}
    if r < 0.7:
        items = []
        for _ in range(rng.choice([0, 1, 1, 2, 3, 4])):
            k = rng.choice(["exact", "exact", "exact", "sub", "other"])
            if k == "other":
                items.append({"k": "other", "tp": rng.choice(["int", "bytes", "NoneType", "list"])})
            else:
                items.append({"k": k, "v": [ord(x) for x in rng.choice(["", "a", "\\d+", "é", "€", "\U0001f600", "a|b"])]})
        return {"mod": "pygrammar", "fn": rng.choice(["tok.group", "tok.any", "tok.maybe"]), "items": items}
    if r < 0.71:
        return {"mod": "pygrammar", "fn": "tok.prefixes"}
    if r < 0.76:
        syn_names = ["comment", "string", "reset", "number", "op", "soft_keyword"]
        tok_names = ["whitespace", "error"]
        syn = [[n, rng.randrange(100) if rng.random() < 0.93 else None] for n in syn_names]
        tok = [[n, rng.randrange(100) if rng.random() < 0.93 else None] for n in tok_names]
        return {"mod": "pygrammar", "fn": "tok.colors", "syn": syn, "tok": tok}
    kind = rng.choice(["tokenize", "tokenize", "generate", "cgen"])
    c = {"mod": "pygrammar", "fn": "tok.gen", "kind": kind, "rl": tok_rl_spec(rng, rng.choice([1, 2, 3, 5]))}
    c["N"] = rng.choice([0, 1, 2, 3, 6])
    c["ctor"] = tok_exc_spec(rng, ["ValueError", "SyntaxError", "KeyError"]) if rng.random() < 0.08 else None
    c["end"] = (tok_exc_spec(rng, ["SyntaxError", "SyntaxError", "IndentationError", "TabError", "TokSyn",
                                   "ValueError", "KeyboardInterrupt"]) if rng.random() < 0.6 else None)
    c["steps"] = c["N"] + 3
    c["enc"] = rng.choice([None, [ord(x) for x in "utf-8"], [ord(x) for x in "latin-1"]]) if kind == "cgen" else None
    c["extra"] = rng.random() < 0.5
    return tok_finish(c, rng)


def tok_finish(c, rng):
    """Fill in the filename spec and the codec tables, and split what the model reads (exception
    specs without `_cls`) from what the Python side keeps (keys starting with `_`)."""
    f = tok_fn_spec(rng)
    c["lookup"], c["decode"] = tok_oracle(c)
    c["_rl"] = c["rl"]
    c["rl"] = [{"raise": tok_strip(o["raise"])} if "raise" in o else {"ret": tok_strip(o["ret"])} for o in c["rl"]]
    c["_fname"] = f
    jf = dict(f)
    if "e" in jf:
        jf["e"] = tok_strip(jf["e"])
    c["fname"] = jf
    for k in ("ctor", "end"):
        if c.get(k) is not None:
            c["_" + k] = c[k]
            c[k] = tok_strip(c[k])
    return c


def tok_make_readline(c):
    rl = TokReadline(c["_rl"])
    f = c["_fname"]
    if f["k"] == "noself":
        return rl, (lambda: rl())
    attrs = {"readline": lambda self: rl()}
    if f["k"] == "none":
        attrs["name"] = None
    elif f["k"] == "obj":
        text = f["repr"]
        attrs["name"] = type("N", (), {"__repr__": lambda self: text})()
    elif f["k"] == "raise":
        spec = f["e"]

        def name(self):
            raise tok_mk_exc(spec)
        attrs["name"] = property(name)
    else:
        spec = f["e"]

        def rep(self):
            raise tok_mk_exc(spec)
        attrs["name"] = type("N", (), {"__repr__": rep})()
    return rl, type("H", (), attrs)().readline


class TokFakeTI:
    """Stands in for `_tokenize.TokenizerIter` (`fakeTI` in TokPyDiff.lean)."""
    spec = None
    MISSING = object()

    def __init__(self, source, *, extra_tokens, encoding=MISSING):
        c = TokFakeTI.spec
        if c.get("_ctor") is not None:
            raise tok_mk_exc(c["_ctor"])
        self.src, self.n = source, 0
        self.line = ("?" if encoding is TokFakeTI.MISSING else encoding) + ("1" if extra_tokens else "0")

    def __iter__(self):
        return self

    def __next__(self):
        c = TokFakeTI.spec
        n = self.n
        if n < c["N"]:
            self.n += 1
            try:
                v = self.src()
                if type(v) is bytes:
                    code = [0] + list(v)
                elif type(v) is bytearray:
                    code = [1] + list(v)
                elif type(v) is str:
                    code = [2] + [ord(x) for x in v]
                else:
                    code = [3] + [ord(x) for x in type(v).__name__]
            except BaseException as e:
                code = [4] + [ord(x) for x in type(e).__name__]
            return (1, "".join(map(chr, code)), (n, 0), (n, 0), self.line)
        if c.get("_end") is not None:
            raise tok_mk_exc(c["_end"])
        raise StopIteration


class TokFakeModule:
    TokenizerIter = TokFakeTI


def tok_enc_gout(t):
    return ["y", t.type, [ord(x) for x in t.string], t.start[0], t.start[1], t.end[0], t.end[1],
            [ord(x) for x in t.line]]


TOK_PREFIX_ORDER = ["", "b", "B", "r", "R", "u", "U", "f", "F", "t", "T", "br", "bR", "Br", "BR", "rb", "rB", "Rb",
                    "RB", "fr", "fR", "Fr", "FR", "rf", "rF", "Rf", "RF", "tr", "tR", "Tr", "TR", "rt", "rT", "Rt", "RT"]


def run_python_tokenize(c):
    fn = c["fn"]
    if fn in ("tok.untok", "tok.untokm", "tok.esc", "tok.addws", "tok.repr"):
        return run_python_untok(c)
    if fn == "tok.compat":
        return run_python_compat(c)
    if fn == "tok.open":
        return run_python_open(c)
    if fn == "tok.fmt":
        return run_python_fmt(c)
    if fn == "tok.detect":
        rl, readline = tok_make_readline(c)
        try:
            enc, lines = tokenize.detect_encoding(readline)
            r = [[ord(x) for x in enc], [tok_enc_lval(v) for v in lines]]
        except BaseException as e:
            r = tok_enc_exc(e)
        return {"ok": {"r": r, "n": rl.n}}
    if fn == "tok.normal":
        return {"ok": [ord(x) for x in tokenize._get_normal_name("".join(map(chr, c["s"])))]}
    if fn == "tok.exact":
        return {"ok": tokenize.TokenInfo(c["type"], c["s"], (1, 0), (1, 0), "").exact_type}
    if fn == "tok.transform":
        return {"ok": tokenize._transform_msg(c["s"])}
    if fn in ("tok.group", "tok.any", "tok.maybe"):
        class S(str):
            pass
        others = {"int": 1, "bytes": b"x", "NoneType": None, "list": []}
        items = [others[x["tp"]] if x["k"] == "other" else
                 (S if x["k"] == "sub" else str)("".join(map(chr, x["v"]))) for x in c["items"]]
        f = {"tok.group": tokenize.group, "tok.any": tokenize.any, "tok.maybe": tokenize.maybe}[fn]
        return common.py_result(lambda: [ord(x) for x in f(*items)])
    if fn == "tok.prefixes":
        # a set: the model's list is in `result.add` order, which the set does not keep, so the
        # set is checked against that list as a set, with its size
        got = tokenize._all_string_prefixes()
        if set(TOK_PREFIX_ORDER) != got or len(TOK_PREFIX_ORDER) != len(got):
            return {"ok": sorted(got)}
        return {"ok": [[ord(x) for x in p] for p in TOK_PREFIX_ORDER]}
    if fn == "tok.colors":
        def obj(tab):
            d = dict(tab)

            class O:
                def __getattr__(self, a):
                    if d.get(a) is None:
                        raise AttributeError(a)
                    return d[a]
            return O()
        try:
            r = tokenize._get_token_colors(obj(c["syn"]), obj(c["tok"]))
            return {"ok": [[k, v] for k, v in r.items()]}
        except AttributeError as e:
            return {"ok": tok_enc_exc(e)}
    if fn == "tok.gen":
        rl, readline = tok_make_readline(c)
        TokFakeTI.spec = c
        saved = tokenize._tokenize
        tokenize._tokenize = TokFakeModule
        try:
            if c["kind"] == "tokenize":
                g = tokenize.tokenize(readline)
            elif c["kind"] == "generate":
                g = tokenize.generate_tokens(readline)
            else:
                enc = None if c["enc"] is None else "".join(map(chr, c["enc"]))
                g = tokenize._generate_tokens_from_c_tokenizer(readline, enc, extra_tokens=c["extra"])
            out = []
            for _ in range(c["steps"]):
                try:
                    out.append(tok_enc_gout(next(g)))
                except StopIteration:
                    out.append(["s"])
                except BaseException as e:
                    out.append(tok_enc_exc(e))
        finally:
            tokenize._tokenize = saved
        return {"ok": out}




# ---- part check

FOLD = ["__debug__", "if __debug__: pass", "x = __debug__", "__debug__ = 1", "def f():\n  '''d'''\n",
        "def f[T: __debug__ = __debug__](): pass\n", "class C[*Ts = __debug__]: pass\n",
        "def g[**P = __debug__](): pass\n", "type X[T: __debug__ = __debug__] = __debug__\n",
        "match x:\n  case __debug__.y: pass\n", "match x:\n  case {__debug__.y: 1}: pass\n",
        "match x:\n  case __debug__(a=1): pass\n", "match x:\n  case [__debug__.y, *z] if __debug__: pass\n",
        "def f(a=__debug__, *, b=__debug__): pass\n", "lambda a=__debug__: __debug__\n",
        "def f():\n  '''d'''\n  x\n", "class C:\n  '''d'''\n", "'''d'''", "'''d'''\nx", "'a' '%s' % (x,)",
        "'%s' % (x,)\n", "def f():\n  '%s' % (x,)\n", "'%d' % (x,)", "'%s%s' % (x,y)", "'%%s %r' % (x,)",
        "'%a|%5s|%-5s|%.3s|%5.3s' % (a,b,c,d,e)", "'%s' % (x,y)", "'%s %s' % (x,)", "'a' % ()", "'%' % ()",
        "'%s' % (*x,)", "'%1000s' % (x,)", "'%#s' % (x,)", "'% s' % (x,)", "'%0s' % (x,)", "'%+s' % (x,)",
        "'%.s' % (x,)", "'%123s' % (x,)", "'%12s' % (x,)", "b'%s' % (x,)",
        "match x:\n  case -1: pass\n", "match x:\n  case 1+2j: pass\n", "match x:\n  case -1-2j: pass\n",
        "match x:\n  case -1.5+0j: pass\n", "match x:\n  case -0.0+1j: pass\n", "match x:\n  case 0.0-1j: pass\n",
        "match x:\n  case -0.0-1j: pass\n", "match x:\n  case {-1: y, 1+2j: z}: pass\n",
        "match x:\n  case [-1, (-2 | 3), C(-4, a=-5)] as y: pass\n",
        "match x:\n  case " + "1" + "0" * 400 + "+1j: pass\n", "from __future__ import annotations\nx: __debug__ = 1",
        "from __future__ import annotations\ndef f(a: __debug__) -> __debug__: pass",
        "from __future__ import braces", "from __future__ import nope", "'doc'\nfrom __future__ import nope",
        "x\nfrom __future__ import nope", "from __future__ import division, nope", "from . import nope",
        "from __future__ import *",
        # `%.100s` of the feature name cuts UTF-8 bytes: 51 'é' print as 50, a cut inside a character.
        "from __future__ import " + "\u00e9" * 51, "from __future__ import a" + "\u00e9" * 50,
        "from __future__ import " + "\u4e2d" * 34, "from __future__ import " + "x" * 101,
        "match x:\n  case +1: pass\n", "match x:\n  case +1.5: pass\n", "match x:\n  case +1j: pass\n",
        "match x:\n  case +1+2j: pass\n", "match x:\n  case +1-2j: pass\n", "match x:\n  case +0.0+1j: pass\n",
        "match x:\n  case -0.0+1j: pass\n", "match x:\n  case +0.0-1j: pass\n", "match x:\n  case {+1: y, +1+2j: z}: pass\n",
        "match x:\n  case [+1, (+2 | 3), C(+4, a=+5)] as y: pass\n",
        "{**__debug__ for a in b}\n", "{**a for a in __debug__}\n", "{**a for a in b if __debug__}\n",
        "lazy import a\n", "lazy from a import b\n", "lazy from .a import b as c\n",
        "from __future__ import annotations as b\n", "lazy from a import __debug__\n",
        "try: pass\nexcept A as b: pass\n", "try: pass\nexcept* A as b: pass\n",
        "import a as b\nfrom c import d as e\n", "def f(): pass\nclass C: pass\nasync def g(): pass\n"]


def src_case(rng):
    r = rng.random()
    if r < 0.35:
        s = rng.choice(FOLD)
    elif r < 0.65:
        s = gen_source(rng)
    elif r < 0.99:
        s = rng.choice(CORPUS)
    else:
        path = rng.choice(LIBFILES)
        s = path.read_text(encoding="utf-8", errors="replace")
    try:
        return s, ast.parse(s)
    except Exception:
        return None


FIELDS_NODES = [ast.Pass(lineno=1, col_offset=0, end_lineno=1, end_col_offset=4)]


def all_nodes(t):
    return [n for n in ast.walk(t) if n._fields or n._attributes]


def mk_expr(rng):
    loc = dict(lineno=1, col_offset=0, end_lineno=1, end_col_offset=1)
    return rng.choice([ast.Name("x", ast.Load(), **loc), ast.Name("None", ast.Load(), **loc),
                       ast.Name("x", ast.Store(), **loc), ast.Constant(1, **loc),
                       ast.Constant(None, **loc), ast.Constant(..., **loc), ast.Constant((1, 2), **loc),
                       ast.Tuple([], ast.Load(), **loc), ast.Tuple([], ast.Del(), **loc),
                       ast.List([ast.Name("y", ast.Load(), **loc)], ast.Store(), **loc),
                       ast.Starred(ast.Name("y", ast.Load(), **loc), ast.Load(), **loc),
                       ast.UnaryOp(ast.USub(), ast.Constant(1j, **loc), **loc),
                       ast.UnaryOp(ast.USub(), ast.Constant("s", **loc), **loc),
                       ast.UnaryOp(ast.UAdd(), ast.Constant(1, **loc), **loc),
                       ast.UnaryOp(ast.UAdd(), ast.Constant(1j, **loc), **loc),
                       ast.UnaryOp(ast.UAdd(), ast.Constant("s", **loc), **loc),
                       ast.UnaryOp(ast.Not(), ast.Constant(1, **loc), **loc),
                       ast.UnaryOp(ast.Invert(), ast.Constant(1, **loc), **loc),
                       ast.BinOp(ast.UnaryOp(ast.UAdd(), ast.Constant(1, **loc), **loc), ast.Add(),
                                 ast.Constant(1j, **loc), **loc),
                       ast.BinOp(ast.UnaryOp(ast.Not(), ast.Constant(1, **loc), **loc), ast.Add(),
                                 ast.Constant(1j, **loc), **loc),
                       ast.BinOp(ast.Constant(1, **loc), ast.Add(), ast.Constant(1j, **loc), **loc),
                       ast.BinOp(ast.Constant(1j, **loc), ast.Add(), ast.Constant(1j, **loc), **loc),
                       ast.BinOp(ast.Constant(1, **loc), ast.Mult(), ast.Constant(1j, **loc), **loc),
                       ast.Attribute(ast.Name("y", ast.Load(), **loc), "a", ast.Load(), **loc),
                       ast.JoinedStr([], **loc), ast.TemplateStr([], **loc)])


def mutate_tree(t, rng):
    nodes = all_nodes(t)
    for _ in range(rng.choice([1, 1, 2, 3])):
        if not nodes:
            break
        n = rng.choice(nodes)
        k = rng.random()
        if k < 0.25 and "lineno" in n._attributes:
            a = rng.choice(["lineno", "col_offset", "end_lineno", "end_col_offset"])
            setattr(n, a, rng.choice([-2, -1, 0, 1, 2, 100, getattr(n, a, 1) + 1, getattr(n, a, 1) - 1]))
        elif n._fields:
            f = rng.choice(n._fields)
            v = getattr(n, f, None)
            if isinstance(v, list):
                z = rng.random()
                if z < 0.4:
                    setattr(n, f, [])
                elif z < 0.6 and v:
                    v.pop()
                elif z < 0.8 and v and isinstance(v[0], (ast.expr, ast.stmt)):
                    v[rng.randrange(len(v))] = None
                elif v and isinstance(v[0], ast.expr):
                    v.append(mk_expr(rng))
            elif isinstance(v, ast.expr_context):
                setattr(n, f, rng.choice([ast.Load(), ast.Store(), ast.Del()]))
            elif isinstance(n, ast.DictComp) and f == "value" and rng.random() < 0.5:
                n.value = None
            elif isinstance(v, ast.expr):
                setattr(n, f, mk_expr(rng))
            elif isinstance(v, str):
                setattr(n, f, rng.choice(["None", "True", "False", "_", "x"]))
            elif isinstance(v, int) and not isinstance(v, bool):
                setattr(n, f, rng.choice([-1, 0, 1, 2]))
            elif v is None and f in ("cause", "rest", "name", "guard", "value", "pattern", "msg"):
                if isinstance(n, ast.ExceptHandler) and f == "name":
                    n.name = rng.choice(["None", "True", "False", "_", "x"])
                elif isinstance(n, ast.DictComp) and f == "value":
                    n.value = mk_expr(rng)
            elif v is None and f == "asname":
                n.asname = rng.choice(["None", "True", "False", "_", "x"])
    return t


CRASHES = 0


def survives(tree, mode):
    """Compile a mutated tree in a forked child, since a malformed tree can kill the process."""
    global CRASHES
    pid = os.fork()
    if pid == 0:
        try:
            compile(tree, "x", mode, flags=ast.PyCF_OPTIMIZED_AST)
        except BaseException:
            pass
        os._exit(0)
    _, status = os.waitpid(pid, 0)
    if os.WIFSIGNALED(status):
        CRASHES += 1
        if CRASHES <= 8:
            print("CRASH", os.WTERMSIG(status), ast.dump(tree)[:600], file=sys.stderr)
        return False
    return True


CF_SIMPLE = ["pass", "return", "return 1", "break", "continue", "x = 1", "lambda: 0"]


def cf_block(rng, depth, ind):
    """Random statements nesting try/finally, loops, defs and classes, with exits in them."""
    out = []
    for _ in range(rng.choice([1, 1, 2, 3])):
        k = rng.random()
        pad = " " * ind
        if depth <= 0 or k < 0.35:
            out.append(pad + rng.choice(CF_SIMPLE))
            continue
        kind = rng.choice(["tryf", "tryf", "tryef", "trye", "for", "forelse", "while", "def", "adef",
                           "class", "if", "with", "match", "asyncfor"])
        body = lambda: cf_block(rng, depth - 1, ind + 2)
        if kind == "tryf":
            out += [pad + "try:"] + body() + [pad + "finally:"] + body()
        elif kind == "tryef":
            out += [pad + "try:"] + body() + [pad + "except E:"] + body() + [pad + "else:"] + body() \
                + [pad + "finally:"] + body()
        elif kind == "trye":
            out += [pad + rng.choice(["try:", "try:"])] + body() + [pad + rng.choice(["except E:", "except* E:"])] \
                + body()
        elif kind == "for":
            out += [pad + "for i in y:"] + body()
        elif kind == "asyncfor":
            out += [pad + "async def g():"] + [pad + "  async for i in y:"] + cf_block(rng, depth - 1, ind + 4)
        elif kind == "forelse":
            out += [pad + "for i in y:"] + body() + [pad + "else:"] + body()
        elif kind == "while":
            out += [pad + "while x:"] + body() + ([pad + "else:"] + body() if rng.random() < 0.3 else [])
        elif kind == "def":
            out += [pad + "def f():"] + body()
        elif kind == "adef":
            out += [pad + "async def f():"] + body()
        elif kind == "class":
            out += [pad + "class C:"] + body()
        elif kind == "if":
            out += [pad + "if x:"] + body() + ([pad + "else:"] + body() if rng.random() < 0.5 else [])
        elif kind == "with":
            out += [pad + "with a as b:"] + body()
        else:
            out += [pad + "match x:", pad + "  case 1:"] + cf_block(rng, depth - 1, ind + 4)
    return out


PCT_LIT = ["", "a", "%%", "a%%b", "\u00e9", " ", "%%%%"]
PCT_CONV = ["s", "r", "a", "d", "i", "x", "f", "c", "%", "", "(k)s", "*s", "ls", "hs", "z"]
PCT_FLAGS = ["", "", "-", "+", " ", "#", "0", "-0", "--", "+-#0 "]
PCT_NUM = ["", "", "1", "5", "9", "10", "12", "99", "100", "123", "0", "05", ".", ".0", ".3", ".12", ".99",
           ".100", "*"]
PCT_ITEM = ["x", "1", "-5", "'s'", "None", "1.5", "True", "*y", "(1, 2)", "f()", "[x]"]


def pct_case(rng):
    """A random literal `%`-format applied to a tuple, for the fold of fold_binop."""
    n = rng.choice([0, 1, 1, 2, 3])
    fmt = ""
    for _ in range(n):
        fmt += rng.choice(PCT_LIT) + "%" + rng.choice(PCT_FLAGS) + rng.choice(PCT_NUM) \
            + rng.choice(PCT_NUM[:9] if rng.random() < 0.5 else [""]) + rng.choice(PCT_CONV)
    fmt += rng.choice(PCT_LIT + ["%"] if rng.random() < 0.1 else PCT_LIT)
    k = n + rng.choice([0, 0, 0, 0, 1, -1])
    items = [rng.choice(PCT_ITEM) for _ in range(max(k, 0))]
    tup = "(" + ", ".join(items) + ("," if len(items) == 1 else "") + ")"
    return repr(fmt) + " % " + tup


# A last statement whose `return` warns, made an error by the filter on its line: compile()
# reaches it only if preprocessing got that far, so what comes out is the preprocessor's outcome,
# never a later pass's (symtable, codegen).
CF_SENTINEL = ["def _s():", " try: pass", " finally:", "  return 0"]
# The C stack of the thread compile() runs on in the `rec` cases: 128 KiB. A chain of `+` runs out
# of it between 400 and 500 levels of BinOp on 3.15.2 (measured, with the statement nesting below);
# the parser itself handles the chain without recursion.
CF_STACK = 131072
CF_REC = 700  # the model's depth: Lean fails past 700 enclosing nodes
CF_SMALL = (1, 60)
CF_BIG = (900, 1300)


def cf_case(rng):
    lines = cf_block(rng, rng.choice([1, 2, 3, 4]), 0)
    rec = None
    if rng.random() < 0.35:
        # deep `+` chain replacing one simple statement: far below or far above the stack limit
        simple = [i for i, ln in enumerate(lines) if not ln.rstrip().endswith(":")]
        i = rng.choice(simple)
        pad = lines[i][:len(lines[i]) - len(lines[i].lstrip())]
        n = rng.randint(*(CF_BIG if rng.random() < 0.5 else CF_SMALL))
        lines[i] = pad + "y = x" + "+x" * n
        rec = CF_REC
    sentinel = rec is not None or rng.random() < 0.3
    elines = []
    if sentinel:
        lines = lines + CF_SENTINEL
        elines.append(len(lines))
    exits = [k + 1 for k, ln in enumerate(lines) if ln.lstrip().split(" ")[0] in ("return", "break", "continue")]
    if exits and rng.random() < 0.4:
        elines += rng.sample(exits, rng.choice([1, 1, 2]) if len(exits) > 1 else 1)
    src = "\n".join(lines) + "\n"
    try:
        t = ast.parse(src)
    except SyntaxError:
        return None
    return {"mod": "pygrammar", "fn": "check.cfwarn", "tree": enc(t), "optimize": rng.choice([-1, 0, 1, 2]),
            "wmode": rng.choice(["always", "always", "error"]), "elines": sorted(set(elines)), "rec": rec,
            "src": src}


LIT_REAL = [0, 1, 2, 7, 10**400, 2**1024 - 2**970, 2**1024 - 2**970 - 1, 2**53 + 1, 3 * 2**60 + 1, 0.0, 1.0, 1.5,
            0.1, 1e308, 5e-324, 2.0**53, float("inf")]
LIT_CPLX = [0j, 2j, complex(3, 4), complex(-3, 4), complex(0.0, -0.0), complex(-0.0, 0.0), complex(-0.0, -5.0),
            complex(1e308, 1.0), complex(0.1, 0.2), complex(float("inf"), 1.0), complex(1.0, float("inf"))]


def rloc(rng):
    a = rng.randint(1, 9)
    b = rng.randint(0, 9)
    return dict(lineno=a, col_offset=b, end_lineno=a + rng.randint(0, 2), end_col_offset=b + rng.randint(1, 20))


def lit_value(rng):
    """A value pattern `_PyAST_Validate` accepts, any complex constant included."""
    const = lambda v: ast.Constant(v, **rloc(rng))
    sign = lambda e: ast.UnaryOp(rng.choice([ast.USub, ast.USub, ast.UAdd])(), e, **rloc(rng))
    k = rng.random()
    if k < 0.1:
        return const(rng.choice(LIT_REAL + LIT_CPLX + ["s", b"b"]))
    if k < 0.35:
        return sign(const(rng.choice(LIT_REAL + LIT_CPLX)))
    if k < 0.42:
        return ast.Attribute(ast.Name("__debug__", ast.Load(), **rloc(rng)), "y", ast.Load(), **rloc(rng))
    a, z = rng.choice(LIT_REAL), rng.choice(LIT_CPLX)
    left = const(a)
    if rng.random() < 0.5:
        left = sign(left)
    for x in (a, -a):  # the sign and payload of a NaN are not modelled
        for r in (lambda: x + z, lambda: x - z):
            try:
                v = r()
            except OverflowError:
                continue
            if v != v:
                return left if isinstance(left, ast.UnaryOp) else const(1)
    return ast.BinOp(left, rng.choice([ast.Add, ast.Sub])(), const(z), **rloc(rng))


def lit_pattern(rng, depth):
    k = rng.random()
    if depth <= 0 or k < 0.4:
        return ast.MatchValue(lit_value(rng), **rloc(rng))
    sub = lambda: lit_pattern(rng, depth - 1)
    if k < 0.65:
        n = rng.randint(0, 3)
        return ast.MatchMapping([ast.Constant(rng.choice([None, True, False]), **rloc(rng))
                                 if rng.random() < 0.15 else lit_value(rng) for _ in range(n)],
                                [sub() for _ in range(n)], rng.choice([None, "r"]), **rloc(rng))
    if k < 0.75:
        return ast.MatchSequence([sub() for _ in range(rng.randint(0, 3))] +
                                 ([ast.MatchStar(rng.choice([None, "z"]), **rloc(rng))]
                                  if rng.random() < 0.3 else []), **rloc(rng))
    if k < 0.85:
        n = rng.randint(0, 2)
        cls = ast.Name(rng.choice(["C", "__debug__"]), ast.Load(), **rloc(rng))
        return ast.MatchClass(cls, [sub() for _ in range(rng.randint(0, 2))], ["a", "b"][:n],
                              [sub() for _ in range(n)], **rloc(rng))
    if k < 0.92:
        return ast.MatchAs(sub(), "n", **rloc(rng))
    if k < 0.96:
        return ast.MatchSingleton(rng.choice([None, True, False]), **rloc(rng))
    return ast.MatchOr([sub(), sub()], **rloc(rng))


def lit_case(rng):
    """Hand-built match patterns inside a body with a docstring."""
    dbg = lambda: ast.Name("__debug__", ast.Load(), **rloc(rng))
    doc = lambda: ast.Expr(ast.Constant("d", **rloc(rng)), **rloc(rng))
    m = ast.Match(rng.choice([dbg, lambda: ast.Name("x", ast.Load(), **rloc(rng))])(),
                  [ast.match_case(lit_pattern(rng, 3), rng.choice([None, dbg()]),
                                  [rng.choice([doc, lambda: ast.Pass(**rloc(rng))])()])
                   for _ in range(rng.randint(1, 3))], **rloc(rng))
    body = rng.choice([[], [doc()], [doc(), doc()]]) + [m]
    if rng.random() < 0.5:
        body = [ast.ClassDef("C", [], [], body, [], [], **rloc(rng))]
    t = ast.Module(body, [])
    try:
        compile(t, "x", "exec", flags=ast.PyCF_OPTIMIZED_AST)
    except ValueError:
        return None  # refused by the validator
    return {"mod": "pygrammar", "fn": "check.preprocess", "tree": enc(t), "optimize": rng.choice([-1, 0, 1, 2]),
            "syntax_only": False, "src": ast.dump(t), "_t": t}


NEST_EXPR = ["__debug__", "x", "'%s' % (__debug__,)", "'a%%' % ()", "'%5s|%r' % (x, __debug__)", "[__debug__ for x in y if __debug__]",
             "lambda a=__debug__, *, b, c=__debug__: __debug__", "f(__debug__, *__debug__, k=__debug__)", "{**x, __debug__: 1}",
             "f'{__debug__!r:{__debug__}}'", "t'{__debug__:{x}}'", "x[__debug__:x:__debug__]", "(__debug__ if x else '%s' % (x,))",
             "(y := __debug__)", "__debug__.a", "__debug__ < x < __debug__", "not __debug__", "{**a for a in __debug__}",
             "'%d' % (__debug__,)", "'%s' % (*x,)", "(__debug__ and x)", "{k: __debug__ for k in y}", "(yield __debug__)"]
NEST_LEAF = ["'doc'", "'doc'", "'a' % ()", "'%%' % ()", "'%s' % (x,)", "pass", "x = @", "x: @ = @", "x: @", "del x", "assert @, @",
             "raise @ from @", "@", "x += @", "import a", "global g", "type X[T: @ = @, *U = @, **P = @] = @", "return @", "f(@).a = @"]


def nest_block(rng, depth, ind):
    pad = " " * ind
    e = lambda: rng.choice(NEST_EXPR)
    fill = lambda s: "".join(e() if ch == "@" else ch for ch in s)
    out = []
    for _ in range(rng.choice([1, 2, 2, 3])):
        if depth <= 0 or rng.random() < 0.45:
            out.append(pad + fill(rng.choice(NEST_LEAF)))
            continue
        b = lambda: nest_block(rng, depth - 1, ind + 1)
        k = rng.randrange(9)
        if k <= 1:
            out += [pad + "\x40" + e(), pad + rng.choice(["", "async "]) + "def f[T: " + e() + "](a: " + e() + " = " + e()
                    + ", *p: " + e() + ", b: " + e() + ", c=" + e() + ", **q: " + e() + ") -> " + e() + ":"] + b()
        elif k == 2:
            out += [pad + "\x40" + e(), pad + "class C[T = " + e() + "](" + e() + ", m=" + e() + "):"] + b()
        elif k == 3:
            out += [pad + "for x in " + e() + ":"] + b() + [pad + "else:"] + b()
        elif k == 4:
            out += [pad + "while " + e() + ":"] + b() + [pad + "else:"] + b()
        elif k == 5:
            out += [pad + "try:"] + b() + [pad + rng.choice(["except ", "except* "]) + e() + " as z:"] + b() \
                + [pad + "else:"] + b() + [pad + "finally:"] + b()
        elif k == 6:
            out += [pad + "with " + e() + " as x, " + e() + ":"] + b()
        elif k == 7:
            out += [pad + "if " + e() + ":"] + b() + [pad + "else:"] + b()
        else:
            out += [pad + "match " + e() + ":", pad + " case {-1: [1+2j, *_], +2: C(a=-3)} | (0-0j) as n if " + e() + ":"] \
                + nest_block(rng, depth - 1, ind + 2)
    return out


def nest_case(rng):
    """Nested definitions with docstrings, strings that become first, and `__debug__` in every field."""
    lines = nest_block(rng, rng.choice([1, 2, 3]), 0)
    if rng.random() < 0.3:
        lines = ["from __future__ import annotations"] + lines
    if rng.random() < 0.3:
        lines = ["'doc'"] + lines
    src = "\n".join(lines) + "\n"
    pmode = "exec"
    k = rng.random()
    if k < 0.12:
        pmode, src = "single", "\n".join(nest_block(rng, 0, 0)[:1]) + "\n"
    elif k < 0.16:
        pmode, src = "func_type", "(" + rng.choice(NEST_EXPR[:3]) + ") -> " + rng.choice(NEST_EXPR[:3])
    try:
        t = ast.parse(src, mode=pmode)
    except SyntaxError:
        return None
    return {"mod": "pygrammar", "fn": "check.preprocess", "tree": enc(t), "optimize": rng.choice([-1, 0, 1, 2]),
            "syntax_only": rng.random() < 0.2, "src": src, "pmode": pmode}


def gen_case_check(rng):
    r0 = rng.random()
    if r0 < 0.2:
        return cf_case(rng)
    if r0 >= 0.85:
        return lit_case(rng)
    if r0 >= 0.7:
        return nest_case(rng)
    if r0 < 0.35:
        src = pct_case(rng)
        if rng.random() < 0.3:
            src = "def f():\n  return " + src + "\n"
        try:
            t = ast.parse(src)
        except SyntaxError:
            return None
        return {"mod": "pygrammar", "fn": "check.preprocess", "tree": enc(t), "optimize": rng.choice([-1, 0, 1, 2]),
                "syntax_only": rng.random() < 0.1, "src": src}
    got = src_case(rng)
    if got is None:
        return None
    s, t = got
    if rng.random() < 0.5:
        mode = {ast.Module: "exec"}.get(type(t), "exec")
        t2 = mutate_tree(copy.deepcopy(t), rng) if rng.random() < 0.9 else t
        try:
            tree = enc(t2)
            json.dumps(tree)
        except Exception:
            return None
        if not survives(t2, mode):
            return None
        try:
            compile(t2, "x", mode, flags=ast.PyCF_OPTIMIZED_AST)
        except TypeError as e:
            # raised by obj2ast in Python/Python-ast.c, before the validator runs
            if "required field" in str(e) or "expected some sort of" in str(e) \
                    or "field " in str(e):
                return None
        except Exception:
            pass
        return {"mod": "pygrammar", "fn": "check.validate", "tree": tree, "pytree": None,
                "_t": t2, "_mode": mode}
    o = rng.choice([-1, 0, 1, 2])
    if rng.random() < 0.1:
        # `astfold_mod` on `Expression`
        e = rng.choice(["__debug__", "(__debug__, x)", "'%s' % (__debug__,)", "[__debug__ for x in y]",
                        "lambda a=__debug__: __debug__", "f'{__debug__}'", "x[__debug__:]", "'%s' % (x,)"])
        return {"mod": "pygrammar", "fn": "check.preprocess", "tree": enc(ast.parse(e, mode="eval")),
                "optimize": o, "syntax_only": False, "src": e, "pmode": "eval"}
    return {"mod": "pygrammar", "fn": "check.preprocess", "tree": enc(t), "optimize": o,
            "syntax_only": False, "src": s}


FINALLY_MSG = "in a 'finally' block"


def run_cf(c):
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter(c["wmode"])
        for ln in c["elines"]:
            warnings.filterwarnings("error", category=SyntaxWarning, lineno=ln)
        try:
            compile(c["src"], "<unknown>", "exec", optimize=c["optimize"])
            res = "ok"
        except SyntaxError as e:
            # a SyntaxError of a later pass means preprocessing finished
            res = f"SE|{e.msg}|{e.lineno}|{e.offset}|{e.end_lineno}|{e.end_offset}" \
                if FINALLY_MSG in str(e.msg) else "ok"
        except RecursionError as e:
            res = "RE" if "during compilation" in str(e) else "other RecursionError " + str(e)
    return {"ok": {"warns": [[str(x.message), x.lineno] for x in w
                             if issubclass(x.category, SyntaxWarning) and FINALLY_MSG in str(x.message)],
                   "res": res}}


def run_python_check(c):
    if c["fn"] == "check.cfwarn":
        if c["rec"] is None:
            return run_cf(c)
        out = []
        threading.stack_size(CF_STACK)
        try:
            th = threading.Thread(target=lambda: out.append(run_cf(c)))
            th.start()
            th.join()
        finally:
            threading.stack_size(0)
        return out[0]
    if c["fn"] == "check.validate":
        try:
            compile(c["_t"], "x", c["_mode"], flags=ast.PyCF_OPTIMIZED_AST)
            return {"ok": None}
        except SyntaxError as e:
            # past the validator: the future check of the next stage
            return {"ok": None}
        except (ValueError, TypeError) as e:
            return {"exc": type(e).__name__, "msg": str(e)}
        except RecursionError:
            return {"ok": None}
    try:
        # `syntax_check_only` is set for source compiled with PyCF_ONLY_AST alone
        t = compile(c.get("_t") or c["src"], "<unknown>", c.get("pmode", "exec"),
                    flags=ast.PyCF_ONLY_AST if c["syntax_only"] else ast.PyCF_OPTIMIZED_AST,
                    optimize=c["optimize"])
        return {"ok": enc(t)}
    except SyntaxError as e:
        return {"exc": "SyntaxError",
                "msg": f"{e.msg}|{e.lineno}|{e.offset}|{e.end_lineno}|{e.end_offset}|None"}




# ---- part unparse

sys.setrecursionlimit(5000)

UNP_EDGE = ["lazy import a", "lazy import a.b as c, d", "lazy from a import b", "lazy from . import b",
        "lazy from ..a import b as c", "lazy from a import *", "lazy from a import (b, c)",
        "{**d for d in x}", "{**d for d in x if d}", "{**(a or b) for a in x}", "{**(yield) for a in x}",
        "{**d async for d in x}", "{**(lambda: 0) for a in x}", "{**(a := 1) for a in x}", "{**{**a for a in x} for b in y}",
        r'f"{x:\x7b}"', r'f"{x:\x7d}"', r'f"{x:\x00}"', r'f"{x:\r}"', r'f"{x:\ud800}"', r'u"a" f"{x}"',
        "t'''{\"\\\"#x\" #c\n}'''", "f'''{\"\\\"#x\"=#c\n}'''", "t'''\"\"\"\\'\\'\\'{x\n}'''", "t'{x!r:{y}}'",
        "1e999", "1e999j", "1e308", "1e16", "1e15", "1e-4", "1e-5", "1e22", "1e23", "5e-324", "2.5", "0.1", "1.0",
        "1e100", "123456789012345678.0", "0.0001", "0.00001", "4.35", "2.2250738585072014e-308", "9007199254740993.0",
        "1j", "1.5j", "1e16j", "1e-5j", "0j", "0.0j", "1e999j", "0x" + "f" * 3560, "0x" + "f" * 3600, "'\\ud800'",
        "'\\x00\\x7f\\xa0\\xad\\u200b\\U0001f600'", "b'\\x00\\xff\\'\"'", "b'\"'", "b\"'\"", "'\"'", '"\'"', "'\\'\"'",
        "def f():\n  '''a'''\n", "def f():\n  u'''a'''\n", "def f():\n  ''''''\n", "def f():\n  '\"\"\"'\n",
        "def f():\n  '\\'\\'\\'\"\"\"'\n", "def f():\n  '\"'\n", "def f():\n  \"'\"\n", "def f():\n  '\\n'\n", "def f():\n  '\\\\'\n"]


def gen_case_unparse(rng):
    r = rng.random()
    if r < 0.2:
        s = rng.choice(UNP_EDGE)
    elif r < 0.55:
        s = gen_source(rng)
    elif r < 0.95:
        s = rng.choice(CORPUS)
    else:
        path = rng.choice(LIBFILES)
        s = path.read_text(encoding="utf-8", errors="replace")
    if rng.random() < 0.3:
        return c_case(rng, s)
    mode = rng.choice(["exec", "exec", "exec", "eval", "single"])
    tc = rng.random() < 0.1
    try:
        t = ast.parse(s, mode=mode, type_comments=tc)
        tree = enc(t)
    except (SyntaxError, ValueError, RecursionError):
        return None
    return {"mod": "pygrammar", "fn": "unparse.py", "tree": tree, "_t": t}


def c_case(rng, s):
    """An annotation: `Python/ast_unparse.c` runs under the future import."""
    try:
        t = ast.parse(s, mode="eval")
    except (SyntaxError, ValueError, RecursionError):
        return None
    src = "from __future__ import annotations\nx: (\n" + s + "\n)\n"
    try:
        ns = {}
        exec(compile(src, "x", "exec"), ns)
        ann = ns["__annotations__"]["x"]
        e = ast.parse(src).body[1].annotation
    except (SyntaxError, ValueError, RecursionError, KeyError, MemoryError):
        return None
    return {"mod": "pygrammar", "fn": "unparse.c", "tree": enc(e), "_ann": [ord(x) for x in ann]}


def run_python_unparse(c):
    if c["fn"] == "unparse.c":
        return {"ok": c["_ann"]}
    if c["fn"] == "unparse.py":
        try:
            return {"ok": [ord(x) for x in ast.unparse(c["_t"])]}
        except AssertionError as e:
            return {"exc": "AssertionError", "msg": ""}
        except ValueError as e:
            return {"exc": "ValueError", "msg": str(e)}


# ---- part astlib: the tree helpers of Lib/ast.py on the object heap (lean/PyLean/PyGrammar/AstLib/)
#
# The objects of a case are encoded as a heap: an index per object (by identity), a class table, and
# cells. The answer is canonical: atoms and tuples by value, the other objects by number (an input
# object keeps its index, a new one is numbered in the order a walk of the input cells and then of
# the result meets it), set items sorted by their compact JSON.

import _colorize  # noqa: E402

AL_NAMES = ["lineno", "col_offset", "end_lineno", "end_col_offset", "value", "keys", "values",
            "elts", "func", "id", "args", "keywords", "op", "operand", "left", "right", "body",
            "tag", "ctx", "a", "b", "c", "type_ignores", "name", "targets", "decorator_list"]


def al_bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def al_hex(n):
    return ("-" if n < 0 else "") + format(abs(n), "x")


def al_exn(e):
    return {"mro": [c.__name__ for c in type(e).__mro__ if c is not object], "msg": str(e)}


def al_res(thunk):
    try:
        return {"ok": thunk()}
    except Exception as e:
        return {"err": al_exn(e)}


ATOMS = (type(None), type(Ellipsis), bool, int, float, complex, str, bytes)


def al_atom(o):
    if o is None:
        return ["none"]
    if o is Ellipsis:
        return ["ell"]
    t = type(o)
    if t is bool:
        return ["bool", o]
    if t is int:
        return ["int", al_hex(o)]
    if t is float:
        return ["float", al_bits(o)]
    if t is complex:
        return ["complex", al_bits(o.real), al_bits(o.imag)]
    if t is str:
        return ["str", [ord(c) for c in o]]
    return ["bytes", list(o)]


def al_fq(C):
    """What `%T` prints for an instance of C: its module and qualified name (no module for
    `builtins` and `__main__`)."""
    m = C.__module__
    return C.__qualname__ if m in ("builtins", "__main__") else m + "." + C.__qualname__


# the order the elements of a generated set were added in: id(set) -> (set, [elements])
AL_SETINS = {}


def al_mkset(items):
    """A set built by adding the items in order (each add that raises is skipped); the order of
    the elements actually added is recorded for the heap."""
    s, order = set(), []
    for x in items:
        n = len(s)
        try:
            s.add(x)
        except Exception:
            continue
        if len(s) > n:
            order.append(x)
    AL_SETINS[id(s)] = (s, order)
    return s


def al_mkdict(pairs):
    d = {}
    for k, v in pairs:
        try:
            d[k] = v
        except Exception:
            pass
    return d


class RaisingProp:
    """What a generated property raises: one exception per access kind."""

    def __init__(self, get, set_, del_):
        self.get, self.set, self.del_ = get, set_, del_


class HeapEnc:
    def __init__(self, offset=0, classes=None):
        self.offset = offset
        self.idx = {}
        self.objs = []
        self.cells = []
        self.classes = classes if classes is not None else {"list": [], "idx": {}, "keep": []}

    def cls(self, C):
        tab = self.classes
        if id(C) in tab["idx"]:
            return tab["idx"][id(C)]
        i = len(tab["list"])
        tab["idx"][id(C)] = i
        tab["list"].append(None)
        tab["keep"].append(C)

        def opt(name):
            try:
                v = getattr(C, name)
            except AttributeError:
                return None
            return list(v)
        ft = None
        try:
            ftd = C._field_types
            ft = []
            for k, t in ftd.items():
                if getattr(t, "__origin__", ...) is list:
                    ft.append([k, "list"])
                elif t is ast.expr_context:
                    ft.append([k, "ctx"])
                else:
                    ft.append([k, "other"])
        except AttributeError:
            pass
        names = list(AL_NAMES) + (opt("_fields") or []) + (opt("_attributes") or [])
        ca, props, seen = [], [], set()
        for name in names:
            if name in seen:
                continue
            seen.add(name)
            for k in C.__mro__:
                if name in k.__dict__:
                    v = k.__dict__[name]
                    if isinstance(v, property):
                        rp = v.fget.__rp__
                        props.append([name, {"get": al_exn(rp.get), "set": al_exn(rp.set),
                                             "del": al_exn(rp.del_)}])
                    else:
                        ca.append([name, self.ref(v)])
                    break
        tab["list"][i] = {"name": C.__name__, "mro": [k.__name__ for k in C.__mro__],
                          "fields": opt("_fields"), "attributes": opt("_attributes"), "ft": ft,
                          "ca": ca, "props": props, "eq": self.cmp_spec(C, "__eq__"),
                          "ne": self.cmp_spec(C, "__ne__"), "unhash": C.__hash__ is None,
                          "iter": self.iter_spec(C), "index": self.index_spec(C),
                          "rmul": self.rmul_spec(C), "fq": al_fq(C)}
        return i

    def index_out(self, v):
        if v[0] == "ret":
            return {"k": "ret", "r": self.ref(v[1])}
        return {"k": "raise", "e": al_exn(v[1])}

    def index_spec(self, C):
        for k in C.__mro__:
            if "__index__" in k.__dict__:
                sp = getattr(k.__dict__["__index__"], "_alspec", None)
                if sp is None:
                    return None
                return {"cases": [[self.ref(o), self.index_out(v)] for o, v in sp["cases"]],
                        "dflt": self.index_out(sp["dflt"])}
        return None

    def rmul_out(self, v):
        if v[0] == "str":
            return {"k": "str", "s": [ord(ch) for ch in v[1]]}
        if v[0] == "ni":
            return {"k": "ni"}
        return {"k": "raise", "e": al_exn(v[1])}

    def rmul_spec(self, C):
        # slot_nb_multiply is there when the class defines __mul__ or __rmul__; as the right
        # operand of a str it calls __rmul__ (NotImplemented when there is none)
        if not any("__mul__" in k.__dict__ or "__rmul__" in k.__dict__ for k in C.__mro__[:-1]):
            return None
        for k in C.__mro__:
            if "__rmul__" in k.__dict__:
                sp = k.__dict__["__rmul__"]._alspec
                return {"cases": [[self.ref(o), self.rmul_out(v)] for o, v in sp["cases"]],
                        "dflt": self.rmul_out(sp["dflt"])}
        return {"cases": [], "dflt": {"k": "ni"}}

    def iter_out(self, v):
        items, err = v
        return {"items": [self.ref(x) for x in items], "err": None if err is None else al_exn(err)}

    def iter_spec(self, C):
        for k in C.__mro__:
            if "_aliter" in k.__dict__:
                sp = k.__dict__["_aliter"]
                return {"cases": [[self.ref(o), self.iter_out(v)] for o, v in sp["cases"]],
                        "dflt": self.iter_out(sp["dflt"])}
        return None

    def cmp_out(self, v):
        if v[0] == "ret":
            return {"k": "ret", "r": self.ref(v[1])}
        if v[0] == "ni":
            return {"k": "ni"}
        return {"k": "raise", "e": al_exn(v[1])}

    def cmp_spec(self, C, name):
        # the method the MRO resolves to: a generated one (its table), else object's (null)
        for k in C.__mro__:
            if name in k.__dict__:
                sp = getattr(k.__dict__[name], "_alspec", None)
                if sp is None:
                    return None
                return {"cases": [[self.ref(a), self.ref(b), self.cmp_out(v)] for a, b, v in sp["cases"]],
                        "dflt": self.cmp_out(sp["dflt"])}
        return None

    def ref(self, o):
        if id(o) in self.idx:
            return self.idx[id(o)]
        i = self.offset + len(self.cells)
        self.idx[id(o)] = i
        self.objs.append(o)
        self.cells.append(None)
        self.cells[i - self.offset] = self.cell(o)
        return i

    def cell(self, o):
        t = type(o)
        if t in ATOMS:
            return al_atom(o)
        if t is list:
            return ["list", [self.ref(x) for x in o]]
        if t is tuple:
            return ["tuple", [self.ref(x) for x in o]]
        if t is set:
            return ["set", [self.ref(x) for x in o]]
        if t is dict:
            return ["dict", [[self.ref(k), self.ref(v)] for k, v in o.items()]]
        c = self.cls(t)
        attrs = [[k, self.ref(v)] for k, v in vars(o).items()]
        return ["obj", c, attrs, al_res(lambda: [ord(x) for x in repr(o)]), al_res(lambda: bool(o))]

    def heap(self):
        hashes, setins = [], []
        for i, o in enumerate(self.objs):
            try:
                hashes.append([self.offset + i, al_hex(hash(o))])
            except Exception:
                pass
            if type(o) is set and id(o) in AL_SETINS:
                setins.append([self.offset + i, [self.idx[id(x)] for x in AL_SETINS[id(o)][1]]])
        return {"classes": self.classes["list"], "cells": self.cells, "hashes": hashes, "setins": setins}


class Canon:
    def __init__(self, enc):
        self.enc = enc
        self.n0 = len(enc.cells)
        self.fresh = []
        self.fidx = {}

    def val(self, o):
        t = type(o)
        if t in ATOMS:
            return al_atom(o)
        if t is tuple:
            return ["tuple", [self.val(x) for x in o]]
        if id(o) in self.enc.idx:
            return ["ref", self.enc.idx[id(o)]]
        if id(o) not in self.fidx:
            self.fidx[id(o)] = len(self.fresh)
            self.fresh.append(o)
        return ["ref", self.n0 + self.fidx[id(o)]]

    def body(self, o):
        t = type(o)
        if t is list:
            return ["list", [self.val(x) for x in o]]
        if t is set:
            items = [self.val(x) for x in o]
            return ["set", sorted(items, key=lambda x: json.dumps(x, separators=(",", ":")))]
        if t is dict:
            return ["dict", [[self.val(k), self.val(v)] for k, v in o.items()]]
        if t in ATOMS or t is tuple:
            return self.val(o)
        return ["obj", self.enc.classes["idx"][id(t)], [[k, self.val(v)] for k, v in vars(o).items()]]

    def out(self, res_thunk):
        cells = [self.body(o) for o in self.enc.objs]
        r = res_thunk(self)
        fr, i = [], 0
        while i < len(self.fresh):
            fr.append(self.body(self.fresh[i]))
            i += 1
        return {"res": r, "heap": cells, "fresh": fr}


# -- exceptions and odd objects

class AErr(AttributeError):
    pass


class Boom(Exception):
    pass


def al_mk_exc(rng):
    k = rng.randrange(5)
    if k == 0:
        return AErr("aerr")
    if k == 1:
        return Boom("boom")
    if k == 2:
        return KeyError("k")
    if k == 3:
        return AttributeError("plain")
    return RuntimeError("rt")


class TruthBomb:
    _fields = ()

    def __bool__(self):
        raise Boom("bool")

    def __repr__(self):
        return "TruthBomb()"


class ReprBomb:
    def __repr__(self):
        raise Boom("repr")


class Duck:
    _fields = ("a", "b")
    _attributes = ("lineno", "end_lineno")


# -- user classes with __eq__/__ne__: each answer is a table over (self, other) identities

class ArrBomb:
    """What a numpy array is to `bool()`."""

    def __bool__(self):
        raise ValueError("The truth value of an array with more than one element is ambiguous.")

    def __repr__(self):
        return "ArrBomb()"


def al_cmp_out(v):
    if v[0] == "ret":
        return v[1]
    if v[0] == "ni":
        return NotImplemented
    raise v[1]


def al_cmp_method(spec):
    def m(self, other):
        for a, b, v in spec["cases"]:
            if a is self and b is other:
                return al_cmp_out(v)
        return al_cmp_out(spec["dflt"])
    m._alspec = spec
    return m


def al_rand_out(rng):
    k = rng.randrange(10)
    if k < 6:
        return ("ret", rng.choice([True, True, True, 1, "x", [0], False, 0, "", [], None, ArrBomb(),
                                   ArrBomb(), TruthBomb()]))
    if k < 8:
        return ("ni",)
    return ("raise", al_mk_exc(rng))


def al_eq_family(rng):
    """Classes EqA and EqB(EqA), each with or without its own __eq__/__ne__, and their specs."""
    specs = []

    def ns():
        d = {}
        for name in ("__eq__", "__ne__"):
            if rng.random() < 0.6:
                sp = {"cases": [], "dflt": al_rand_out(rng)}
                specs.append(sp)
                d[name] = al_cmp_method(sp)
        if rng.random() < 0.2 and "__eq__" in d:
            d["__hash__"] = object.__hash__
        return d
    A = type("EqA", (), ns())
    B = type("EqB", (A,), ns())
    return [A, B], specs


def al_hash_family(rng):
    """Classes HA and HB(HA) for dict keys and set elements: each with or without a table __eq__,
    hashing by object.__hash__ or by a small per-instance value (so that hashes collide)."""
    specs = []

    def ns():
        d = {}
        if rng.random() < 0.8:
            sp = {"cases": [], "dflt": al_rand_out(rng)}
            specs.append(sp)
            d["__eq__"] = al_cmp_method(sp)
        if rng.random() < 0.3:
            d["__hash__"] = object.__hash__
        else:
            d["__hash__"] = lambda self: self.__dict__.get("_h", 5)
        return d
    A = type("HA", (), ns())
    B = type("HB", (A,), ns())
    return [A, B], specs


def al_leaf_pool(rng, fam):
    def inst():
        o = rng.choice(fam[0])()
        if rng.random() < 0.8:
            o._h = rng.choice([5, 5, 5, 6, -1, 0, 2**61 + 4])
        return o
    objs = [inst() for _ in range(rng.randrange(1, 5))]
    nan = float("nan")
    return objs, objs + [0, 1, 5, -1, 5.0, True, "a", "b", "a", nan, nan, (1, "a"), (objs[0],), b"a", None]


def al_leaf(rng, pool, depth=0):
    """A dict, set, tuple or list over the pool, built in a recorded order."""
    k = rng.randrange(6 if depth == 0 else 4)
    items = [rng.choice(pool) for _ in range(rng.randrange(0, 5))]
    if k in (0, 4):
        vals = [rng.choice(pool) if depth or rng.random() < 0.7 else al_leaf(rng, pool, 1) for _ in items]
        return al_mkdict(zip(items, vals))
    if k in (1, 5):
        return al_mkset(items)
    if k == 2:
        return tuple(items)
    return list(items)


def al_leaf_other(rng, v, pool):
    """The other side: the same container rebuilt (another insertion order, some items replaced)."""
    def swap(x):
        r = rng.random()
        if r < 0.2:
            return rng.choice(pool)
        if r < 0.5 and type(x).__name__ in ("HA", "HB"):
            # another instance with the same hash: the lookup must call __eq__
            y = rng.choice([type(x), type(x).__mro__[0]] + [c for c in type(x).__mro__ if c.__name__ in ("HA", "HB")])()
            if "_h" in x.__dict__:
                y._h = x._h
            pool.append(y)
            return y
        return x
    if type(v) is dict:
        ps = list(v.items())
        if rng.random() < 0.5:
            rng.shuffle(ps)
        return al_mkdict([(swap(a), swap(b)) for a, b in ps])
    if type(v) is set:
        xs = list(AL_SETINS.get(id(v), (None, list(v)))[1])
        if rng.random() < 0.6:
            rng.shuffle(xs)
        return al_mkset([swap(x) for x in xs])
    if type(v) is tuple:
        return tuple(swap(x) for x in v)
    return [swap(x) for x in v]


def al_eq_inject(rng, t, fam):
    """Put instances of the family (or tuples holding them) into fields and attributes of t."""
    classes, _ = fam
    out = []
    for x in rng.sample(al_nodes(t), min(3, len(al_nodes(t)))):
        names = list(getattr(x, "_fields", ())) + list(getattr(x, "_attributes", ()))
        if not names:
            continue
        name = rng.choice(names)
        o = rng.choice(classes)()
        v = o if rng.random() < 0.8 else rng.choice([(o, 1), (o,), [o]])
        try:
            setattr(x, name, v)
            out.append((x, name, o))
        except Exception:
            pass
    return out


def al_eq_cases(rng, fam, objs, extra):
    """Table entries over pairs of the given objects."""
    _, specs = fam
    for sp in specs:
        for _ in range(rng.randrange(4)):
            if objs:
                sp["cases"].append((rng.choice(objs), rng.choice(objs + extra), al_rand_out(rng)))


def al_iter_class(rng, pool):
    """A user iterable class: each instance yields its items, then stops or raises."""
    def out():
        items = [rng.choice(pool) for _ in range(rng.randrange(4))]
        return (items, al_mk_exc(rng) if rng.random() < 0.4 else None)
    spec = {"cases": [], "dflt": out()}

    def __iter__(self):
        items, err = spec["dflt"]
        for o, v in spec["cases"]:
            if o is self:
                items, err = v
                break

        def g():
            yield from items
            if err is not None:
                raise err
        return g()
    C = type("It", (), {"__iter__": __iter__, "_aliter": spec})

    def mk():
        o = C()
        if rng.random() < 0.5:
            spec["cases"].append((o, out()))
        return o
    return mk


def al_subclass(cls, rng, names):
    name = rng.choice(names)
    rp = RaisingProp(al_mk_exc(rng), al_mk_exc(rng), al_mk_exc(rng))

    def fget(self):
        raise rp.get

    def fset(self, v):
        raise rp.set

    def fdel(self):
        raise rp.del_
    fget.__rp__ = rp
    return type("Sub" + cls.__name__, (cls,), {name: property(fget, fset, fdel)})


AL_SRC = ["x = 1", "f(a, b=2)\n", "def f(x):\n    '''doc\n\tmore\n      x'''\n    return x\n",
          "class C:\n  '  doc  '\n  y: int = 3\n", "async def g():\n    'a'\n    await x\n",
          "'''mod\n\n  doc\n'''\nimport os\n", "if a:\n    b\nelse:\n    c\n", "a.b[c](*d, **e)",
          "x = [1, 2, (3, 4)]\n", "{1: 'a', **b}", "lambda x, *y: x + y", "try:\n  pass\nexcept E as e:\n  raise\n",
          "for i in range(3):\n    print(i)  # type: ignore\n", "x = 'é' + \"日本\" + 'a\\tb'\n",
          "with a as b, c:\n    d\n", "match x:\n    case [1, *r]:\n        pass\n", "del a, b\n",
          "def f():\n    pass\n", "def f():\n    x\n", "def f():\n    1\n", "x = (\n  1 +\n  2\n)\n",
          "\ufeffx = 1\r\ny = 2\rz = 3\n", "a = b = c\n", "global x\n", "f'{x!r:>{w}}'\n",
          "type T[X] = list[X]\n", "x: int\n", "assert x, 'm'\n", "x = -1j + 2 - 3.5\n",
          "def f():\n\t'''\ta\n\t  b\n\n\t'''\n", "class D:\n    '''\n\n    x\n     y\n    '''\n"]


def al_tree(rng):
    r = rng.random()
    if r < 0.45:
        s = rng.choice(AL_SRC)
    elif r < 0.75:
        s = rng.choice(CORPUS)
    else:
        s = gen_source(rng)
    try:
        t = ast.parse(s, type_comments=rng.random() < 0.2)
    except (SyntaxError, ValueError, RecursionError, MemoryError):
        return None
    if sum(1 for _ in ast.walk(t)) > 120:
        return None
    return s, t


def al_kids(x):
    out = []
    for v in vars(x).values():
        if isinstance(v, ast.AST):
            out.append(v)
        elif isinstance(v, list):
            out.extend(i for i in v if isinstance(i, ast.AST))
    return out


def al_nodes(t):
    # by __dict__, so that a raising property does not stop it; each node once
    seen, out, todo = set(), [], [t]
    while todo:
        x = todo.pop(0)
        if id(x) in seen:
            continue
        seen.add(id(x))
        out.append(x)
        todo.extend(al_kids(x))
    return out


def al_rand_val(rng, nodes):
    k = rng.randrange(14)
    if k == 0:
        return None
    if k == 1:
        return rng.choice([0, 1, -1, 2, 5, 2**63, -2**64, 10**4400])
    if k == 2:
        return rng.choice([True, False])
    if k == 3:
        return rng.choice(["", "x", "set", "日"])
    if k == 4:
        return rng.choice([1.5, -0.0, float("inf"), float("nan"), 1e300])
    if k == 5:
        return []
    if k == 6:
        return [rng.choice(nodes), 3, None] if nodes else [1]
    if k == 7:
        return rng.choice(nodes) if nodes else None
    if k == 8:
        return (1, "a")
    if k == 9:
        return b"by"
    if k == 10:
        return 1 + 2j
    if k == 11:
        return ast.Load()
    if k == 12:
        d = Duck()
        d.a = rng.choice(nodes) if nodes else 1
        if rng.random() < 0.5:
            d.b = [1, rng.choice(nodes) if nodes else 2]
        return d
    return TruthBomb() if rng.random() < 0.5 else ReprBomb()


def node0(nodes):
    return nodes[0]


def al_mutate(t, rng, n, ints_only=False):
    nodes = al_nodes(t)
    # values only ever point at leaves, so the graph stays acyclic (walk would not end)
    for _ in range(n):
        try:
            leaves = [x for x in nodes if not al_kids(x) and x is not node0(nodes)]
            node = rng.choice(nodes)
            leaves = [x for x in leaves if x is not node]
            k = rng.randrange(6)
            names = list(getattr(node, "_fields", ())) + list(getattr(node, "_attributes", ()))
            if not names:
                continue
            name = rng.choice(names)
            if k == 0:
                try:
                    delattr(node, name)
                except AttributeError:
                    pass
            elif k == 1 and name in getattr(node, "_attributes", ()):
                setattr(node, name, rng.choice([None, 0, 1, 2, -1, 3, True, 7, 100]) if ints_only
                        else al_rand_val(rng, leaves))
            elif k == 2 and not ints_only:
                setattr(node, name, al_rand_val(rng, leaves))
            elif k == 3:
                try:
                    node.__class__ = al_subclass(type(node), rng, names)
                except TypeError:
                    pass
            elif k == 4 and not ints_only:
                v = getattr(node, name, None)
                if isinstance(v, list):
                    v.insert(rng.randrange(len(v) + 1), al_rand_val(rng, leaves))
            elif k == 5:
                # share a leaf between two parents
                if leaves and name in getattr(node, "_fields", ()):
                    v = getattr(node, name, None)
                    if isinstance(v, ast.AST) and not al_kids(v):
                        setattr(node, name, rng.choice(leaves))
        except Exception:
            pass
    return t


def al_case(fn, enc, args, **kw):
    c = {"mod": "pygrammar", "fn": "astlib." + fn, "heap": enc.heap(), "args": args, "_enc": enc}
    c.update(kw)
    return c


AL_VISIT = ["Name", "Constant", "Load", "Expr", "Call", "BinOp", "Module", "arguments", "FunctionDef",
            "Assign", "Attribute", "Store", "Return", "Pass"]


def al_visitor(rng, enc, nodes, transformer):
    meths, ns = [], {}
    pool = nodes + [None, [], 3, "ab", (1,), ast.Name("q"), [ast.Pass(), 4], b"z", {"k": 1}]
    for cname in rng.sample(AL_VISIT, rng.randrange(5)):
        name = "visit_" + cname
        k = rng.randrange(7)
        if k == 0:
            e = al_mk_exc(rng)

            def fget(self, e=e):
                raise e
            ns[name] = property(fget)
            meths.append([name, {"k": "raises", "e": al_exn(e)}])
        elif k == 1:
            r = rng.choice(pool)
            ns[name] = lambda self, node, r=r: r
            meths.append([name, {"k": "ret", "r": enc.ref(r)}])
        elif k == 2:
            ns[name] = lambda self, node: None
            meths.append([name, {"k": "retnone"}])
        elif k == 3:
            e = al_mk_exc(rng)

            def m(self, node, e=e):
                raise e
            ns[name] = m
            meths.append([name, {"k": "raise", "e": al_exn(e)}])
        elif k == 4:
            ns[name] = lambda self, node: self.generic_visit(node)
            meths.append([name, {"k": "generic"}])
        else:
            r = rng.choice(pool)

            def m2(self, node, r=r):
                self.generic_visit(node)
                return r
            ns[name] = m2
            meths.append([name, {"k": "genericthen", "r": enc.ref(r)}])
    base = ast.NodeTransformer if transformer else ast.NodeVisitor
    V = type("V", (base,), ns)
    return V(), {"meths": meths, "transformer": transformer}


AL_LIT = ["set()", "set()", "{1: 2}", "{(1, 2): 3}", "1", "-1", "+1.5", "-2.5e3", "1+2j", "-1-2j", "3.0-1j", "(1, 2)", "[1, [2, 3]]", "{1, 2, 1.0}",
          "{'a': 1, 'b': [2]}", "{1: 2, 1.0: 3, True: 4}", "set()", "b'x'", "None", "True", "...",
          "'s'", "(1,)", "[]", "{}", "{[1]: 2}", "{(1, [2]): 3}", "{[1]}", "x", "f()", "set(1)", "-x",
          "1 + 2", "1 + -2j", "-1 + 2j", "1j + 1", "+True", "-(1)", "not 1", "{**a}", "a.b", "1 if 2 else 3",
          "set([])", "f(*a)", "(1, x)", "[y]", "{1: x}", "10**400", "1e400 + 1j", "-1e400j", "2**1024",
          "\t 1", "  (1,\n 2)", "1 +", "(-1) + 2j", "0x10 - 1j", "--1", "'a' + 1j", "1 + 'a'",
          "{1: 2, 3}", "[1, 2,]", "((), [], {})", "-0.0 - 0j", "0 - 0j", "\n1", "{1, (2, 3), (2, 3)}",
          "1_000 - 2j", "-1 - -1j", "+1 + 1j", "-(1+2j)", "{0: 1, -0.0: 2, 0j: 3}"]


def gen_case_astlib(rng):
    try:
        return al_gen(rng)
    except Exception:
        # a generated object that cannot be built (a raising property met by deepcopy)
        return None


def al_gen(rng):
    kind = rng.choice(["iter_fields", "iter_child_nodes", "walk", "copy_location", "fix_missing_locations",
                       "increment_lineno", "get_docstring", "get_source_segment", "splitlines", "compare",
                       "visit", "visit", "literal_eval", "literal_eval", "dump", "dump", "parse",
                       "extslice"])
    if kind == "splitlines":
        s = "".join(rng.choice(["a", "\r", "\n", "\r\n", "\f", "\x0b", "\x1c", "\u2028", "é", " "])
                    for _ in range(rng.randrange(8)))
        m = rng.choice([None, None, 0, 1, 2, 3, -1, 10])
        return {"mod": "pygrammar", "fn": "astlib.splitlines", "heap": {"classes": [], "cells": []},
                "args": [], "src": [ord(c) for c in s], "maxlines": m, "_s": s, "_m": m}
    if kind == "extslice":
        enc = HeapEnc()
        T, L = enc.cls(ast.Tuple), enc.cls(ast.Load)
        pool = [1, "a", None, ast.Name("x"), [2], (3,), b"z"]
        mk = al_iter_class(rng, pool)
        dims = rng.choice([[], (), [1, 2], (ast.Name("x"), 3), "ab", "", b"xy", {"k": 1, "j": 2}, 5, None,
                           1.5, TruthBomb(), Duck(), mk(), mk(), [ast.Load()]])
        names = ["lineno", "col_offset", "end_lineno", "end_col_offset", "elts", "ctx", "foo", "lineno"]
        kw = {}
        for _ in range(rng.choice([0, 0, 1, 2, 3, 4])):
            kw[rng.choice(names)] = rng.choice([1, 0, -5, None, "s", 2**70, [1], ast.Name("y"), TruthBomb()])
        dref = enc.ref(dims)
        kwj = [[k, enc.ref(v)] for k, v in kw.items()]
        return al_case("extslice", enc, [dref], kw=kwj, T=T, L=L, _x=(dims, kw))
    if kind == "parse":
        enc = HeapEnc()
        src = rng.choice(["x", b"x", "1 +", 5, None])
        vals = [enc.ref(src), enc.ref(rng.choice(["<unknown>", "f.py"])),
                enc.ref(rng.choice(["exec", "eval"])), enc.ref(rng.choice([False, True, 0, 2, TruthBomb()])),
                enc.ref(rng.choice([None, None, (3, 8), (3,), (2, 7), (3, 10, 1), 10, "x", (3.0, 5), (True, 5),
                                    (float("nan"), 1), ("3", 1), (Duck(), 1), ()])),
                enc.ref(rng.choice([-1, 0, 1, 2, True, False, 1.5, -0.5, "x", None, 1j])),
                enc.ref(rng.choice([None, "m"]))]
        e = al_mk_exc(rng) if rng.random() < 0.2 else None
        return al_case("parse", enc, vals, compile=None if e is None else al_exn(e), _e=e)
    if kind == "literal_eval":
        s = rng.choice(AL_LIT)
        enc = HeapEnc()
        k = rng.random()
        if k < 0.3:
            x = s
            enc.ref(x)
            src = s.lstrip(" \t")
            try:
                t = ast.parse(src, mode="eval")
                sub = HeapEnc(offset=len(enc.cells), classes=enc.classes)
                sub.ref(t)
                p = {"src": [ord(c) for c in src], "cells": sub.cells, "off": len(enc.cells)}
            except Exception as e2:
                p = {"src": [ord(c) for c in src], "err": al_exn(e2)}
            return al_case("literal_eval", enc, [enc.idx[id(x)]], parse=p, _x=x)
        try:
            t = ast.parse(s.lstrip(" \t"), mode="eval")
        except SyntaxError:
            return None
        if rng.random() < 0.4:
            al_mutate(t, rng, rng.randrange(1, 3))
        if rng.random() < 0.25:
            fam = al_eq_family(rng)
            inj = al_eq_inject(rng, t, fam)
            calls = [n for n in al_nodes(t) if isinstance(n, ast.Call)]
            for c2 in calls:
                if isinstance(c2.func, ast.Name) and rng.random() < 0.5:
                    o = rng.choice(fam[0])()
                    c2.func.id = o
                    inj.append((c2.func, "id", o))
                if rng.random() < 0.5:
                    o = rng.choice(fam[0])()
                    setattr(c2, rng.choice(["args", "keywords"]), o)
                    inj.append((c2, "args", o))
            al_eq_cases(rng, fam, [o for _, _, o in inj], [])
        if rng.random() < 0.2:
            seqs = [n for n in al_nodes(t) if isinstance(n, (ast.Tuple, ast.List, ast.Set))]
            if seqs:
                mk = al_iter_class(rng, [ast.Constant(1), ast.Constant("s"), ast.Name("x"), 3,
                                         ast.Constant([1]), ast.Constant(None)])
                rng.choice(seqs).elts = mk()
        x = t if k < 0.5 else t.body
        if isinstance(x, str):  # a mutation put a str there; str inputs are the case above
            return None
        return al_case("literal_eval", enc, [enc.ref(x)], parse=None, _x=x)
    got = al_tree(rng)
    if got is None:
        return None
    s, t = got
    seg = kind == "get_source_segment"
    if rng.random() < 0.6:
        al_mutate(t, rng, rng.randrange(1, 5), ints_only=seg)
    nodes = al_nodes(t)
    enc = HeapEnc()
    if kind in ("iter_fields", "iter_child_nodes", "walk", "fix_missing_locations"):
        if rng.random() < 0.1:
            x = rng.choice([Duck(), 5, [1], TruthBomb()])
        else:
            x = t if rng.random() < 0.5 else rng.choice(nodes)
        return al_case(kind, enc, [enc.ref(x)], _x=x)
    if kind == "copy_location":
        a, b = rng.choice(nodes), rng.choice(nodes + [Duck(), 3])
        return al_case(kind, enc, [enc.ref(a), enc.ref(b)], _x=(a, b))
    if kind == "increment_lineno":
        x = rng.choice([t, rng.choice(nodes)])
        n = rng.choice([1, 1, 0, -3, 2**70, True, 1.5, None, "s", 1j])
        return al_case(kind, enc, [enc.ref(x), enc.ref(n)], _x=(x, n))
    if kind == "get_docstring":
        x = rng.choice([t] + [n for n in nodes if isinstance(n, (ast.FunctionDef, ast.ClassDef,
                                                                 ast.AsyncFunctionDef))]
                       + [rng.choice(nodes)])
        clean = rng.choice([True, False, 0, "", TruthBomb()])
        return al_case(kind, enc, [enc.ref(x), enc.ref(clean)], _x=(x, clean))
    if kind == "get_source_segment":
        x = rng.choice(nodes)
        padded = rng.choice([True, False, 1, TruthBomb()])
        if rng.random() < 0.2:
            s = s.replace("\n", "\r\n") if rng.random() < 0.5 else s + "\n#\u00e9\ud800"
        return al_case(kind, enc, [enc.ref(x), enc.ref(padded)], src=[ord(c) for c in s], _x=(s, x, padded))
    if kind == "compare" and rng.random() < 0.4:
        # dict / set / tuple / list leaves: hash-table lookups with user __eq__ and __hash__
        fam = al_hash_family(rng)
        objs, pool = al_leaf_pool(rng, fam)
        va = al_leaf(rng, pool)
        vb = va if rng.random() < 0.1 else al_leaf_other(rng, va, pool)
        objs = [o for o in pool if type(o).__name__ in ("HA", "HB")]
        al_eq_cases(rng, fam, objs, [0, 5, "a"])
        a, b = ast.Constant(va), ast.Constant(vb)
        if rng.random() < 0.3:
            a, b = ast.Expr(a), ast.Expr(b)
        ca = rng.choice([False, True])
        return al_case(kind, enc, [enc.ref(a), enc.ref(b), enc.ref(ca)], _x=(a, b, ca))
    if kind == "compare":
        a = t
        fam = al_eq_family(rng) if rng.random() < 0.5 else None
        inj = al_eq_inject(rng, a, fam) if fam else []
        memo = {}
        b = copy.deepcopy(t, memo)
        if fam:
            objs = [o for _, _, o in inj] + [memo[id(o)] for _, _, o in inj if id(o) in memo]
            for x, name, o in inj:
                # the other side: a different value of a related or unrelated type
                if id(x) in memo and rng.random() < 0.4:
                    y = memo[id(x)]
                    w = rng.choice([rng.choice(fam[0])(), 3, None, "s", o])
                    objs.append(w)
                    try:
                        setattr(y, name, w)
                    except Exception:
                        pass
            objs = [o for o in objs if type(o) in fam[0]]
            al_eq_cases(rng, fam, objs, [3, None, "s"])
        if rng.random() < 0.6:
            al_mutate(b, rng, rng.randrange(1, 3))
        if rng.random() < 0.3:
            a, b = rng.choice(nodes), rng.choice(al_nodes(b))
        ca = rng.choice([False, True, 0, 1, TruthBomb()])
        return al_case(kind, enc, [enc.ref(a), enc.ref(b), enc.ref(ca)], _x=(a, b, ca))
    if kind == "visit":
        tr = rng.random() < 0.6
        x = t if rng.random() < 0.6 else rng.choice(nodes)
        enc.ref(x)
        v, spec = al_visitor(rng, enc, nodes, tr)
        return al_case(kind, enc, [enc.idx[id(x)]], visitor=spec, _x=(v, x))
    if kind == "dump":
        if rng.random() < 0.3:
            fam = al_eq_family(rng)
            inj = al_eq_inject(rng, t, fam)
            al_eq_cases(rng, fam, [o for _, _, o in inj], [])
            nodes = al_nodes(t)
        x = t if rng.random() < 0.6 else rng.choice(nodes + [5])
        ann = rng.choice([True, False, 0, 1, TruthBomb()])
        incl = rng.choice([False, True, 1, TruthBomb()])
        color = rng.choice([False, False, True, 0])
        ind = rng.choice([None, None, 0, 2, -1, "  ", "\t", "", True, 1.5, [1], 2**70, -2**70, 2**63,
                          -2**63, -2**63 - 1, False, 1j, b"x"])
        if rng.random() < 0.2:
            ind = al_indent_obj(rng)
        se = rng.choice([False, True, 0, TruthBomb()])
        args = [enc.ref(v) for v in (x, ann, incl, color, ind, se)]
        th = _colorize.get_theme(force_color=True).ast
        theme = {k: [ord(c) for c in getattr(th, k)] for k in
                 ("node", "field", "attribute", "string", "number", "keyword", "reset")}
        return al_case(kind, enc, args, theme=theme, warm=rng.random() < 0.5, _x=(x, ann, incl, color, ind, se))
    return None


def al_index_method(sp):
    def __index__(self):
        v = sp["dflt"]
        for o, w in sp["cases"]:
            if o is self:
                v = w
        if v[0] == "ret":
            return v[1]
        raise v[1]
    __index__._alspec = sp
    return __index__


def al_rmul_method(sp):
    def __rmul__(self, other):
        v = sp["dflt"]
        for o, w in sp["cases"]:
            if o is self:
                v = w
        if v[0] == "str":
            return v[1]
        if v[0] == "ni":
            return NotImplemented
        raise v[1]
    __rmul__._alspec = sp
    return __rmul__


def al_indent_obj(rng):
    """An indent object: a class with or without __index__, __rmul__ or only __mul__."""
    d = {}
    if rng.random() < 0.7:
        out = (("ret", rng.choice([0, 1, 2, 3, -1, 2**63, -2**63 - 1, 2**70, True, False, "x", 1.5, None,
                                   Duck()]))
               if rng.random() < 0.8 else ("raise", al_mk_exc(rng)))
        d["__index__"] = al_index_method({"cases": [], "dflt": out})
    k = rng.randrange(4)
    if k == 0:
        r = rng.random()
        out = (("str", rng.choice(["--", "", "\t"])) if r < 0.5 else ("ni",) if r < 0.75
               else ("raise", al_mk_exc(rng)))
        d["__rmul__"] = al_rmul_method({"cases": [], "dflt": out})
    elif k == 1:
        d["__mul__"] = lambda self, other: "zz"
    C = type("Ind", (), d)
    if rng.random() < 0.3:
        C = type("SubInd", (C,), {})
    return C()


def al_compile_stub(e):
    def compile(source, filename, mode, flags, _feature_version=-1, optimize=-1, module=None):
        if e is not None:
            raise e
        return (source, filename, mode, flags, _feature_version, optimize, module)
    return compile


def al_binop_state(f):
    """The opname of the BINARY_OP of `' ' * indent` (Lib/ast.py:225) in f, as quickened."""
    for ins in dis.get_instructions(f, adaptive=True):
        if ins.positions and ins.positions.lineno == 225 and ins.opname.startswith("BINARY_OP"):
            return ins.opname
    return None


def al_dump_fn(warm):
    """A fresh copy of ast.dump (its own quickened bytecode), with the BINARY_OP at :225 left
    generic (cold) or specialized for str * int (warm: BINARY_OP_EXTEND, reached by calls with an
    int indent); None if the state is not reached."""
    d = ast.dump
    f = types.FunctionType(d.__code__.replace(), d.__globals__, d.__name__, d.__defaults__, d.__closure__)
    f.__kwdefaults__ = d.__kwdefaults__
    if warm:
        for _ in range(8):
            if al_binop_state(f) == "BINARY_OP_EXTEND":
                break
            f(ast.Constant(1), indent=2)
        want = "BINARY_OP_EXTEND"
    else:
        want = "BINARY_OP"
    return f if al_binop_state(f) == want else None


def run_python_astlib(c):
    fn = c["fn"][len("astlib."):]
    if fn == "splitlines":
        return {"ok": {"lines": [[ord(x) for x in ln] for ln in ast._splitlines_no_ff(c["_s"], c["_m"])]}}
    enc = c["_enc"]
    cn = Canon(enc)
    x = c.get("_x")
    try:
        if fn == "iter_fields":
            r = list(ast.iter_fields(x))
            return {"ok": cn.out(lambda cn: [[k, cn.val(v)] for k, v in r])}
        if fn == "iter_child_nodes":
            r = list(ast.iter_child_nodes(x))
            return {"ok": cn.out(lambda cn: [cn.val(v) for v in r])}
        if fn == "walk":
            r = list(ast.walk(x))
            return {"ok": cn.out(lambda cn: [cn.val(v) for v in r])}
        if fn == "copy_location":
            r = ast.copy_location(*x)
        elif fn == "fix_missing_locations":
            r = ast.fix_missing_locations(x)
        elif fn == "increment_lineno":
            r = ast.increment_lineno(*x)
        elif fn == "get_docstring":
            r = ast.get_docstring(x[0], clean=x[1])
        elif fn == "get_source_segment":
            r = ast.get_source_segment(x[0], x[1], padded=x[2])
            return {"ok": cn.out(lambda cn: ["none"] if r is None else ["str", [ord(ch) for ch in r]])}
        elif fn == "compare":
            r = ast.compare(x[0], x[1], compare_attributes=x[2])
            return {"ok": cn.out(lambda cn: r)}
        elif fn == "visit":
            r = x[0].visit(x[1])
        elif fn == "literal_eval":
            r = ast.literal_eval(x)
        elif fn == "dump":
            node, ann, incl, color, ind, se = x
            f = al_dump_fn(c["warm"])
            if f is None:
                return {"exc": "HARNESS", "msg": "could not reach the instruction state"}
            r = f(node, ann, incl, color=color, indent=ind, show_empty=se)
            return {"ok": cn.out(lambda cn: [ord(ch) for ch in r])}
        elif fn == "extslice":
            dims, kw = x
            r = ast.ExtSlice(dims, **kw)
        elif fn == "parse":
            ast.compile = al_compile_stub(c["_e"])
            try:
                vals = [enc.objs[i] for i in c["args"]]
                r = ast.parse(vals[0], vals[1], vals[2], type_comments=vals[3], feature_version=vals[4],
                              optimize=vals[5], module=vals[6])
            finally:
                del ast.compile
        return {"ok": cn.out(lambda cn: cn.val(r))}
    except RecursionError:
        return {"exc": "RecursionError", "msg": ""}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}




# ---- part const: validate_constant on hand-built ast.Constant values

import collections as _coll
import functools as _ft
import itertools as _it


class CMyInt(int):
    pass


class CMyStr(str):
    pass


class CMyTuple(tuple):
    pass


class COuter:
    class Inner:
        pass


CDot = type("a.b", (), {})
CDotEnd = type("a.", (), {})
CEmpty = type("", (), {})
CFsSub = type("x.FS", (frozenset,), {})
# Static types whose tp_name has a module prefix; for every other type tp_name is __name__
# (heap types keep the name they were made with, static types here have no dot).
C_STATIC_TP = {_coll.OrderedDict: "collections.OrderedDict", _coll.deque: "collections.deque",
               _coll.defaultdict: "collections.defaultdict", _ft.partial: "functools.partial",
               _it.count: "itertools.count"}
C_HASHABLE = [lambda: None, lambda: ..., lambda: 1, lambda: -2**70, lambda: True, lambda: False,
              lambda: 1.5, lambda: 1j, lambda: "s", lambda: "", lambda: b"b", lambda: CMyInt(1),
              lambda: CMyStr("x"), lambda: object(), lambda: CDot(), lambda: CDotEnd(), lambda: CEmpty(),
              lambda: COuter.Inner(), lambda: int, lambda: _ft.partial(int), lambda: _it.count(),
              lambda: CMyTuple((1,)), lambda: CFsSub({1}), lambda: range(2)]
C_UNHASHABLE = [lambda: [], lambda: [1], lambda: {}, lambda: set(), lambda: bytearray(b"x"),
                lambda: _coll.OrderedDict(), lambda: _coll.deque(), lambda: _coll.defaultdict(int)]


def const_obj(rng, depth, hashable):
    r = rng.random()
    if depth < 4 and r < 0.35:
        n = rng.choice([0, 1, 1, 2, 3, 4])
        if rng.random() < 0.6:
            return tuple(const_obj(rng, depth + 1, hashable) for _ in range(n))
        return frozenset(const_obj(rng, depth + 1, True) for _ in range(n))
    pool = C_HASHABLE if hashable or rng.random() < 0.6 else C_HASHABLE + C_UNHASHABLE * 2
    if rng.random() < 0.6:
        pool = pool[:12]
    return rng.choice(pool)()


def const_enc(o):
    if o is None:
        return {"b": "none", "x": True, "n": "NoneType", "i": []}
    if o is Ellipsis:
        return {"b": "ellipsis", "x": True, "n": "ellipsis", "i": []}
    t = type(o)
    name = C_STATIC_TP.get(t, t.__name__)
    for b, nm in [(bool, "bool"), (int, "int"), (float, "float"), (complex, "complex"), (str, "str"),
                  (bytes, "bytes"), (tuple, "tuple"), (frozenset, "frozenset")]:
        if isinstance(o, b):
            items = [const_enc(x) for x in o] if t is b and nm in ("tuple", "frozenset") else []
            return {"b": nm, "x": t is b, "n": name, "i": items}
    return {"b": "other", "x": False, "n": name, "i": []}


def gen_case_const(rng):
    o = const_obj(rng, 0, False)
    return {"mod": "pygrammar", "fn": "check.const", "obj": const_enc(o), "_o": o}


def run_python_const(c):
    node = ast.Expression(body=ast.Constant(value=c["_o"], lineno=1, col_offset=0, end_lineno=1,
                                            end_col_offset=1))
    try:
        compile(node, "<const>", "eval")
        return {"ok": None}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


# ---- part tree: the validator of Python/ast.c on built trees, Check/Tree/Validate.lean
#
# Trees are built constructor by constructor from Parser/Python.asdl, each field good most of the
# time and faulty with the probability of the case, so most refused trees have several faults and the
# first one is what is compared. A list of patterns, mapping keys, keyword attributes or handlers
# never gets a None (the type invariant of the model). A constant is any object.

VT_NAMES = ["x", "y", "a", "ab", "None ", "none", "", "_a", "é"]
VT_BAD_NAMES = ["None", "True", "False", "_"]
VT_ATTRS = ("lineno", "col_offset", "end_lineno", "end_col_offset")


class VT:
    """A builder with a fault probability; `left` bounds the size of the tree."""

    def __init__(self, rng, p, left=40):
        self.rng, self.p, self.left = rng, p, left

    faults = 0  # how often `bad` said yes; a few of these choices happen to be legal

    def bad(self):
        b = self.rng.random() < self.p
        self.faults += b
        return b

    def loc(self):
        r = self.rng
        # every node has a position, so its faults are made rarer than the others
        if r.random() >= self.p * 0.15:
            a = r.choice([1, 1, 2, 7])
            k = r.random()
            if k < 0.7:
                c = r.randrange(5)
                return dict(lineno=a, col_offset=c, end_lineno=a, end_col_offset=c + r.randrange(4))
            if k < 0.9:
                return dict(lineno=a, col_offset=r.randrange(9), end_lineno=a + 1, end_col_offset=r.randrange(9))
            return dict(lineno=-1, col_offset=-1, end_lineno=-1, end_col_offset=-1)
        v = [-2, -1, 0, 1, 2, 3, 2**31 - 1, -2**31]
        self.faults += 1
        return {a: r.choice(v) for a in VT_ATTRS}

    def ident(self):
        return self.rng.choice(VT_BAD_NAMES if self.bad() else VT_NAMES)

    def opt(self, f, p=0.5):
        return f() if self.rng.random() < p else None

    def seq(self, f, lo=0, none=False):
        r = self.rng
        n = r.choice([0, 1, 1, 2]) if self.bad() else lo + r.choice([0, 0, 1, 1, 2])
        out = [f() for _ in range(n)]
        if none and self.bad():
            out.insert(r.randrange(len(out) + 1), None)
        return out

    def const(self):
        r = self.rng
        if self.bad():
            return const_obj(r, 2, False)
        return r.choice([None, True, False, ..., 1, -3, 1.5, 2j, "s", b"b", (1, "a"), frozenset([1]), ()])

    def exprs(self, lo=0, ctx=ast.Load):
        return self.seq(lambda: self.expr(ctx), lo, True)

    def expr(self, ctx=ast.Load):
        r = self.rng
        self.left -= 1
        if self.bad():
            ctx2 = r.choice([ast.Load, ast.Store, ast.Del])
        else:
            ctx2 = ctx
        E, L = self.expr, self.loc
        if ctx is not ast.Load and not self.bad():
            kinds = ["Name", "Name", "Attribute", "Subscript", "Starred", "List", "Tuple"]
        else:
            kinds = ["Name", "Constant", "BoolOp", "NamedExpr", "BinOp", "UnaryOp", "Lambda", "IfExp", "Dict",
                     "Set", "ListComp", "SetComp", "DictComp", "GeneratorExp", "Await", "Yield", "YieldFrom",
                     "Compare", "Call", "FormattedValue", "Interpolation", "JoinedStr", "TemplateStr",
                     "Attribute", "Subscript", "Starred", "List", "Tuple", "Slice"]
        k = r.choice(kinds)
        if self.left <= 0:
            k = "Name" if ctx is not ast.Load else r.choice(["Name", "Constant"])
        if k == "Name":
            return ast.Name(self.ident(), ctx2(), **L())
        if k == "Constant":
            return ast.Constant(self.const(), r.choice([None, "u"]), **L())
        if k == "BoolOp":
            return ast.BoolOp(r.choice([ast.And, ast.Or])(), self.exprs(2), **L())
        if k == "NamedExpr":
            t = E() if self.bad() else ast.Name(self.ident(), r.choice([ast.Store, ast.Load])(), **L())
            return ast.NamedExpr(t, E(), **L())
        if k == "BinOp":
            return ast.BinOp(E(), r.choice([ast.Add, ast.Mod, ast.Pow])(), E(), **L())
        if k == "UnaryOp":
            return ast.UnaryOp(r.choice([ast.USub, ast.Not])(), E(), **L())
        if k == "Lambda":
            return ast.Lambda(self.arguments(), E(), **L())
        if k == "IfExp":
            return ast.IfExp(E(), E(), E(), **L())
        if k == "Dict":
            ks = self.exprs()
            vs = [E() for _ in ks]
            if ks and r.random() < 0.3:
                ks[r.randrange(len(ks))] = None
            if vs and self.bad():
                vs[r.randrange(len(vs))] = None
            if self.bad():
                vs.append(E())
            return ast.Dict(ks, vs, **L())
        if k == "Set":
            return ast.Set(self.exprs(), **L())
        if k in ("ListComp", "SetComp", "GeneratorExp"):
            return getattr(ast, k)(E(), self.seq(self.comp, 1), **L())
        if k == "DictComp":
            return ast.DictComp(E(), self.opt(E, 0.8), self.seq(self.comp, 1), **L())
        if k == "Await":
            return ast.Await(E(), **L())
        if k == "Yield":
            return ast.Yield(self.opt(E), **L())
        if k == "YieldFrom":
            return ast.YieldFrom(E(), **L())
        if k == "Compare":
            cs = self.exprs(1)
            ops = [ast.Lt() for _ in cs]
            if self.bad():
                ops = ops[1:] if r.random() < 0.5 else ops + [ast.In()]
            return ast.Compare(E(), ops, cs, **L())
        if k == "Call":
            return ast.Call(E(), self.exprs(), self.seq(self.keyword), **L())
        if k == "FormattedValue":
            return ast.FormattedValue(E(), r.choice([-1, 115, 114]), self.opt(E), **L())
        if k == "Interpolation":
            return ast.Interpolation(E(), "x", r.choice([-1, 115]), self.opt(E), **L())
        if k in ("JoinedStr", "TemplateStr"):
            return getattr(ast, k)(self.exprs(), **L())
        if k == "Attribute":
            return ast.Attribute(E(), self.ident(), ctx2(), **L())
        if k == "Subscript":
            return ast.Subscript(E(), E(), ctx2(), **L())
        if k == "Starred":
            return ast.Starred(self.expr(ctx), ctx2(), **L())
        if k in ("List", "Tuple"):
            return getattr(ast, k)(self.exprs(0, ctx), ctx2(), **L())
        return ast.Slice(self.opt(E), self.opt(E), self.opt(E), **L())

    def comp(self):
        return ast.comprehension(self.expr(ast.Store), self.expr(), self.exprs(), self.rng.choice([0, 1]))

    def keyword(self):
        return ast.keyword(self.opt(self.ident), self.expr(), **self.loc())

    def arg(self):
        return ast.arg(self.ident(), self.opt(self.expr, 0.4), **self.loc())

    def arguments(self):
        r = self.rng
        po, a, ko = self.seq(self.arg), self.seq(self.arg), self.seq(self.arg)
        d = [self.expr() for _ in range(r.randint(0, len(po) + len(a)))]
        kd = [self.opt(self.expr) for _ in ko]
        if self.bad():
            d += [self.expr(), self.expr()]
        if d and self.bad():
            d[r.randrange(len(d))] = None
        if self.bad():
            kd = kd[1:] if kd and r.random() < 0.5 else kd + [None]
        return ast.arguments(po, a, self.opt(self.arg), ko, kd, self.opt(self.arg), d)

    def number(self):
        r = self.rng
        v = self.const() if self.bad() else r.choice([1, 2.5, 3j])
        return ast.Constant(v, **self.loc())

    def value(self):
        """The value of a MatchValue, or a mapping key."""
        r = self.rng
        k = r.random()
        if self.bad():
            return self.expr()
        if k < 0.25:
            return ast.Constant(self.const(), **self.loc())
        if k < 0.4:
            return self.number()
        if k < 0.55:
            return self.signed()
        if k < 0.8:
            left = r.choice([self.number, self.signed])()
            op = r.choice([ast.Add, ast.Sub] + [ast.Mult] * self.bad())()
            right = r.choice([self.number, self.number, self.signed] if self.bad() else [self.number])()
            if not self.bad():
                right = ast.Constant(4j, **self.loc())
            return ast.BinOp(left, op, right, **self.loc())
        if k < 0.9:
            return ast.Attribute(self.expr(), self.ident(), ast.Load(), **self.loc())
        return r.choice([ast.JoinedStr, ast.TemplateStr])(self.exprs(), **self.loc())

    def signed(self):
        r = self.rng
        op = r.choice([ast.Not, ast.Invert]) if self.bad() else r.choice([ast.USub, ast.UAdd])
        return ast.UnaryOp(op(), self.expr() if self.bad() else self.number(), **self.loc())

    def pattern(self, star=False):
        r = self.rng
        self.left -= 1
        P, L = self.pattern, self.loc
        cap = lambda: self.opt(self.ident, 0.6)
        kinds = ["MatchValue", "MatchValue", "MatchSingleton", "MatchSequence", "MatchMapping", "MatchClass", "MatchAs",
                 "MatchOr"]
        k = r.choice(kinds)
        if self.left <= 0:
            k = r.choice(["MatchSingleton", "MatchAs", "MatchValue"])
        if (star and r.random() < 0.4) or self.bad():
            return ast.MatchStar(cap(), **L())
        if k == "MatchValue":
            return ast.MatchValue(self.value(), **L())
        if k == "MatchSingleton":
            v = self.const() if self.bad() else r.choice([None, True, False])
            return ast.MatchSingleton(v, **L())
        if k == "MatchSequence":
            return ast.MatchSequence(self.seq(lambda: P(True)), **L())
        if k == "MatchMapping":
            ks = self.seq(self.value)
            ps = [P() for _ in ks]
            if self.bad():
                ps.append(P())
            return ast.MatchMapping(ks, ps, cap(), **L())
        if k == "MatchClass":
            cls = self.expr()
            if not self.bad():
                cls = ast.Name(self.ident(), ast.Load(), **L())
                for _ in range(r.choice([0, 0, 1, 2])):
                    cls = ast.Attribute(cls, self.ident(), ast.Load(), **L())
            attrs = self.seq(self.ident)
            kps = [P() for _ in attrs]
            if self.bad():
                kps.append(P())
            return ast.MatchClass(cls, self.seq(P), attrs, kps, **L())
        if k == "MatchAs":
            p = self.opt(P)
            n = cap() if p is None or self.bad() else self.ident()
            return ast.MatchAs(p, n, **L())
        return ast.MatchOr(self.seq(P, 2), **L())

    def type_param(self):
        r = self.rng
        k = r.randrange(3)
        e = lambda: self.opt(self.expr, 0.4)
        if k == 0:
            return ast.TypeVar(self.ident(), e(), e(), **self.loc())
        return [ast.ParamSpec, ast.TypeVarTuple][k - 1](self.ident(), e(), **self.loc())

    def type_params(self):
        return self.seq(self.type_param, 0, True) if self.rng.random() < 0.4 else []

    def body(self):
        return self.seq(self.stmt, 1, True)

    def stmts(self):
        return self.seq(self.stmt, 0, True)

    def alias(self):
        return ast.alias("*" if self.rng.random() < 0.1 else self.ident(), self.opt(self.ident), **self.loc())

    def item(self):
        return ast.withitem(self.expr(), self.opt(lambda: self.expr(ast.Store)))

    def case(self):
        return ast.match_case(self.pattern(), self.opt(self.expr, 0.3), self.body())

    def handler(self):
        return ast.ExceptHandler(self.opt(self.expr, 0.7), self.opt(self.ident), self.body(), **self.loc())

    def stmt(self):
        r = self.rng
        self.left -= 2
        E, L = self.expr, self.loc
        k = r.choice(["FunctionDef", "AsyncFunctionDef", "ClassDef", "Return", "Delete", "Assign", "TypeAlias",
                      "AugAssign", "AnnAssign", "For", "AsyncFor", "While", "If", "With", "AsyncWith", "Match",
                      "Match", "Match", "Raise", "Try", "TryStar", "Assert", "Import", "ImportFrom", "Global",
                      "Nonlocal", "Expr", "Pass", "Break", "Continue"])
        if self.left <= 0:
            k = r.choice(["Pass", "Expr", "Import", "Global"])
        if k in ("FunctionDef", "AsyncFunctionDef"):
            return getattr(ast, k)(self.ident(), self.arguments(), self.body(), self.exprs(), self.opt(E, 0.3),
                                   None, self.type_params(), **L())
        if k == "ClassDef":
            return ast.ClassDef(self.ident(), self.exprs(), self.seq(self.keyword), self.body(), self.exprs(),
                                self.type_params(), **L())
        if k == "Return":
            return ast.Return(self.opt(E), **L())
        if k == "Delete":
            return ast.Delete(self.exprs(1, ast.Del), **L())
        if k == "Assign":
            return ast.Assign(self.exprs(1, ast.Store), E(), **L())
        if k == "TypeAlias":
            n = E(ast.Store) if self.bad() else ast.Name(self.ident(), ast.Store(), **L())
            return ast.TypeAlias(n, self.type_params(), E(), **L())
        if k == "AugAssign":
            return ast.AugAssign(E(ast.Store), ast.Add(), E(), **L())
        if k == "AnnAssign":
            t = E(ast.Store)
            s = int(isinstance(t, ast.Name))
            return ast.AnnAssign(t, E(), self.opt(E), r.choice([0, 1, -1, 2]) if self.bad() else s, **L())
        if k in ("For", "AsyncFor"):
            return getattr(ast, k)(E(ast.Store), E(), self.body(), self.stmts(), **L())
        if k in ("While", "If"):
            return getattr(ast, k)(E(), self.body(), self.stmts(), **L())
        if k in ("With", "AsyncWith"):
            return getattr(ast, k)(self.seq(self.item, 1), self.body(), **L())
        if k == "Match":
            return ast.Match(E(), self.seq(self.case, 1), **L())
        if k == "Raise":
            e = self.opt(E)
            c = self.opt(E) if e is not None or self.bad() else None
            return ast.Raise(e, c, **L())
        if k in ("Try", "TryStar"):
            hs = self.seq(self.handler, r.choice([0, 1]))
            fb = self.stmts() if hs else self.body()
            oe = self.stmts() if hs or self.bad() else []
            if self.bad():
                fb = []
            return getattr(ast, k)(self.body(), hs, oe, fb, **L())
        if k == "Assert":
            return ast.Assert(E(), self.opt(E), **L())
        if k == "Import":
            return ast.Import(self.seq(self.alias, 1), **L())
        if k == "ImportFrom":
            return ast.ImportFrom(self.opt(self.ident), self.seq(self.alias, 1),
                                  -1 if self.bad() else r.choice([0, 1, None]), **L())
        if k in ("Global", "Nonlocal"):
            return getattr(ast, k)(self.seq(self.ident, 1, True), **L())
        if k == "Expr":
            return ast.Expr(E(), **L())
        return getattr(ast, k)(**L())


def vt_enc(v, typ="node"):
    """`enc` with constants as objects: `a` is the address."""
    if typ == "constant":
        return {"a": id(v), "o": const_enc(v)}
    if v is None:
        return None
    if isinstance(v, list):
        return [vt_enc(x, typ) for x in v]
    if typ == "identifier":
        return {"id": enc_cps(v)}
    if typ == "string":
        return {"s": enc_cps(v)}
    if typ == "int":
        return {"n": v}
    types = getattr(v, "_field_types", {})
    return {"c": type(v).__name__,
            "l": [getattr(v, a) for a in VT_ATTRS] if "lineno" in v._attributes else None,
            "f": [vt_enc(getattr(v, n, None), _base(types.get(n))) for n in v._fields]}


VT_MODE = {ast.Module: "exec", ast.Interactive: "single", ast.Expression: "eval", ast.FunctionType: "func_type"}
VT_STATS = {}
VT_STACK = 131072  # validate_constant passes 1200 nested tuples on it and not 2000 (3.15.2, measured)
VT_LIM = 1500


def vt_compile(t):
    """The outcome of the validator: what runs after it on this path raises SyntaxError only."""
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            compile(t, "x", VT_MODE[type(t)], flags=ast.PyCF_OPTIMIZED_AST)
        return {"ok": None}
    except SyntaxError:
        return {"ok": None}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def vt_small(t):
    out = []
    threading.stack_size(VT_STACK)
    try:
        th = threading.Thread(target=lambda: out.append(vt_compile(t)))
        th.start()
        th.join()
    finally:
        threading.stack_size(0)
    return out[0]


def gen_case_tree(rng):
    r = rng.random()
    if r < 0.05:
        return vt_doc_case(rng)
    b = VT(rng, rng.choice([0, 0.01, 0.03, 0.03, 0.06, 0.1]), rng.choice([6, 15, 40]))
    if r < 0.07:
        n = rng.choice([rng.randint(1, 600), rng.randint(2500, 3500)])
        x = ()
        for _ in range(n):
            x = (x,)
        c = ast.Constant(x, **b.loc())
        t = ast.Expression(c)
        if rng.random() < 0.5:
            t = ast.Module([ast.Match(ast.Name("x", ast.Load(), **b.loc()),
                                      [ast.match_case(ast.MatchValue(c, **b.loc()), None, b.body())], **b.loc())], [])
        elif rng.random() < 0.5:
            t = ast.Module([ast.Assign(b.exprs(1, ast.Store), c, **b.loc())], [])
        c.value = None
        tree = vt_enc(t)
        c.value = x
        js = json.dumps(tree).replace(json.dumps({"a": id(None), "o": const_enc(None)}), json.dumps({"nest": n}), 1) \
            if len([m for m in ast.walk(t) if isinstance(m, ast.Constant) and m is not c and m.value is None]) == 0 else None
        if js is None:
            return None
        got = vt_small(t)
        m = re.match(r"Stack overflow \(used (\d+) kB\) during compilation", got.get("msg", ""))
        return {"mod": "pygrammar", "fn": "check.tree", "tree": json.loads(js), "kb": int(m[1]) if m else None,
                "lim": VT_LIM, "_got": got}
    if r < 0.25:
        # one pattern, or one statement, small and very faulty: the rules of patterns and of bodies
        b = VT(rng, rng.choice([0.05, 0.1, 0.2, 0.3]), rng.choice([2, 5, 9]))
        t = ast.Module([ast.Match(ast.Name("x", ast.Load(), lineno=1, col_offset=0, end_lineno=1, end_col_offset=1),
                                  [ast.match_case(b.pattern(), None, [ast.Pass(**b.loc())])], **b.loc())
                        if rng.random() < 0.6 else b.stmt()], [])
    elif r < 0.5:
        t = ast.Expression(b.expr())
    elif r < 0.53:
        t = ast.FunctionType(b.exprs(), b.expr())
    elif r < 0.56:
        t = ast.Interactive(b.stmts())
    else:
        t = ast.Module(b.stmts() if rng.random() < 0.3 else [b.stmt()], [])
    got = vt_compile(t)
    if "msg" in got and b.faults >= 2:
        VT_STATS["(refused, two or more faults put in)"] = VT_STATS.get("(refused, two or more faults put in)", 0) + 1
    return {"mod": "pygrammar", "fn": "check.tree", "tree": vt_enc(t), "kb": None, "lim": VT_LIM, "_got": got}


def run_python_tree(c):
    if c["fn"] == "check.tree":
        key = re.sub(r"-?\d+", "N", c["_got"].get("msg", "accepted"))
        VT_STATS[key] = VT_STATS.get(key, 0) + 1
    return c["_got"]


def vt_doc_case(rng):
    """Three docstring readers on a body: C through `__doc__` of the compiled module."""
    L = dict(lineno=1, col_offset=0, end_lineno=1, end_col_offset=1)
    vals = ["d", "", b"d", 1, None, CMyStr("m"), ("d",)]
    body = []
    for _ in range(rng.choice([0, 1, 1, 2])):
        k = rng.random()
        v = rng.choice(vals)
        c = ast.Constant(v, **L)
        body.append(ast.Pass(**L) if k < 0.15 else ast.Expr(ast.JoinedStr([c], **L), **L) if k < 0.25 and
                    type(v) is str else ast.Assign([ast.Name("x", ast.Store(), **L)], c, **L) if k < 0.35 else
                    ast.Expr(c, **L))
    # one address per value
    for i, s in enumerate(body):
        for n in ast.walk(s):
            if type(n) is ast.Constant and type(n.value) is str:
                n.value = n.value + str(i) + "."
    t = ast.Module(body, [])
    py = ast.get_docstring(t, clean=False)
    node = _ast_unparse.Unparser().get_raw_docstring(t)
    raw = None if node is None else node.value
    # validate_constant refuses the subclass before any caller of the C function, so the C function is
    # observed on bodies the validator accepts, and NULL is taken for the others
    refused = any(type(n) is ast.Constant and type(n.value) is CMyStr for n in ast.walk(t))
    if refused:
        cdoc = None
        if not (type(body[0]) is ast.Expr and type(body[0].value) is ast.Constant
                and type(body[0].value.value) is CMyStr):
            return None
    else:
        ns = {}
        try:
            exec(compile(t, "x", "exec"), ns)
        except Exception:
            return None
        cdoc = ns.get("__doc__")
    ids = {n.value: id(n.value) for n in ast.walk(t) if type(n) is ast.Constant and isinstance(n.value, str)}
    return {"mod": "pygrammar", "fn": "check.docstring", "body": vt_enc(body),
            "_got": {"ok": [None if x is None else ids[x] for x in (cdoc, py, raw)]}}


PARTS = {"peg": (gen_case_peg, run_python_peg), "lexer": (gen_case_lex, run_python_lex),
         "const": (gen_case_const, run_python_const), "tree": (gen_case_tree, run_python_tree),
         "check": (gen_case_check, run_python_check), "tokenize": (gen_case_tokenize, run_python_tokenize),
         "unparse": (gen_case_unparse, run_python_unparse),
         "astlib": (gen_case_astlib, run_python_astlib)}

if __name__ == "__main__":
    part = "peg"
    if "--part" in sys.argv:
        i = sys.argv.index("--part")
        part = sys.argv[i + 1]
        del sys.argv[i:i + 2]
    orig_dumps = json.dumps

    def dumps(o, *a, **k):
        # keys starting with `_` are Python objects for `run_python`, not for Lean
        if isinstance(o, dict) and any(str(x).startswith("_") for x in o):
            o = {k2: v for k2, v in o.items() if not str(k2).startswith("_")}
        return orig_dumps(o, *a, **k)

    common.json.dumps = dumps
    gen, run = PARTS[part]
    try:
        common.main(gen, run, default_cases=5000)
    finally:
        if part == "tree" and VT_STATS:
            for k, n in sorted(VT_STATS.items(), key=lambda kv: -kv[1]):
                print(f"{n:7d}  {k}")
