"""Difftest of the rules of Grammar/python.gram stated whole in
lean/PyLean/PyGrammar/Peg/Rules/Whole*.lean: for each rule, sentences that reach every
alternative of it, whole and with one part missing, doubled, replaced or exchanged with the next, are
compiled by the running interpreter (`compile(..., PyCF_ONLY_AST)`: its parser, `Parser/parser.c`)
and by the model. The trees with every location, and the errors with message, location and text, are
compared.

Run: python3 difftest/mend_gram_diff.py --cases 40000 --seed 1
"""

import collections
import sys

import common
import pygrammar_diff as pg

# In a sentence `;;` is NEWLINE, `>>>` NEWLINE INDENT and `<<<` DEDENT.
B = ">>> pass ;; <<<"
SENT = {
    "eval": ["E: a", "E: a , b ;; ;;", "E: ( a )"],
    "func_type": ["F: ( a , * b , ** c ) -> d", "F: ( ) -> a ;;", "F: ( * a ) -> b"],
    "statement": ["a ;;", f"if a : {B}", "a ; b ;;"],
    "simple_stmt": ["a = b", "type A = b", "import a", "from a import b", "lazy import a", "a", "return a", "raise a",
                    "pass", "del a", "yield a", "assert a", "break", "continue", "global a", "nonlocal a"],
    "compound_stmt": [f"def f ( ) : {B}", f"@ d ;; def f ( ) : {B}", f"async def f ( ) : {B}", f"if a : {B}",
                      f"class C : {B}", f"@ d ;; class C : {B}", f"with a : {B}", f"async with a : {B}",
                      f"for a in b : {B}", f"async for a in b : {B}", f"try : {B} finally : {B}",
                      f"while a : {B}", f"match a : >>> case b : {B} <<<"],
    "assignment": ["a : b = c", "a : b", "( a ) : b = yield c", "a . b : c", "( a . b ) : c = d", "a [ b ] : c",
                   "a = b = c", "a = yield b", "a , b = c", "a += b", "a . b @= yield c", "a [ b ] //= c , d",
                   "a = b # type: int", "a ** = b", "a + b = c", "[ a , b ] = c", "a = b , * c"],
    "global_stmt": ["global a", "global a , b", "global a , b , c", "global a ; b"],
    "nonlocal_stmt": ["nonlocal a", "nonlocal a , b", "nonlocal a , b , c"],
    "assert_stmt": ["assert a", "assert a , b", "assert a == b , c", "assert ( a , b )"],
    "import_stmt": ["import a", "from a import b", "import a from b", "import ;;", "lazy from a import b"],
    "import_from": ["from a import b", "from . a import b", "from ... a . b import c", "from . import a",
                    "from .. import *", "lazy from . ... a import b", "from a import ( b , c , )"],
    "import_from_targets": ["from a import ( b )", "from a import ( b , c , )", "from a import b , c",
                            "from a import *", "from a import b ,", "from a import ( * )"],
    "import_from_as_names": ["from a import b as c , d", "from a import b , c , d as e"],
    "dotted_as_names": ["import a", "import a . b as c , d", "import a , b . c , d"],
    "block": [f"if a : {B}", "if a : >>> b ;; c ;; <<<", "if a : b", "if a : b ; c ;;", "if a : ;;"],
    "class_def_raw": [f"class C : {B}", f"class C ( ) : {B}", f"class C [ T ] ( a , b = c ) : {B}", "class C : pass"],
    "function_def_raw": [f"def f ( ) : {B}", f"def f [ T ] ( a , b = c ) -> d : {B}", f"async def f ( a ) -> b : {B}",
                         "def f ( ) : # type: ( ) -> int >>> pass ;; <<<", "async def f ( ) : pass"],
    "star_etc": ["def f ( * a ) : pass", "def f ( * a , b , c = d , ** e ) : pass", "def f ( * a : * b ) : pass",
                 "def f ( * , a ) : pass", "def f ( * , a , ** b ) : pass", "def f ( ** a ) : pass",
                 "def f ( * a : b , c ) : pass"],
    "annotation": ["def f ( a : b ) : pass", "def f ( a : b = c , * , d : e ) : pass"],
    "star_annotation": ["def f ( * a : * b ) : pass", "def f ( * a : b ) : pass"],
    "if_stmt": [f"if a : {B}", f"if a : {B} else : {B}", f"if a : {B} elif b : {B}", f"if a := b : {B}"],
    "elif_stmt": [f"if a : {B} elif b : {B} elif c : {B}", f"if a : {B} elif b : {B} else : {B}"],
    "else_block": [f"if a : {B} else : {B}", f"while a : {B} else : {B}", f"for a in b : {B} else : pass"],
    "while_stmt": [f"while a : {B}", f"while a : {B} else : {B}"],
    "for_stmt": [f"for a in b : {B}", f"for a , b in c , d : {B} else : {B}", f"async for a in b : {B}",
                 "for a in b : # type: int >>> pass ;; <<<", f"for * a , b in c : {B}"],
    "with_stmt": [f"with a : {B}", f"with a as b , c : {B}", f"with ( a as b , c , ) : {B}",
                  f"async with a : {B}", f"async with ( a , b as c ) : {B}", "with a : # type: int >>> pass ;; <<<",
                  f"with ( a , b ) : {B}", f"with ( a ) . b : {B}"],
    "with_item": [f"with a as b : {B}", f"with a as ( b , c ) : {B}", f"with a as b . c , d : {B}",
                  f"with ( a as b ) : {B}", f"with a as [ b ] : {B}"],
    "try_stmt": [f"try : {B} finally : {B}", f"try : {B} except : {B}", f"try : {B} except a : {B} except b as c : {B}",
                 f"try : {B} except a : {B} else : {B} finally : {B}", f"try : {B} except * a : {B}",
                 f"try : {B} except * a as b : {B} except * c : {B} else : {B} finally : {B}"],
    "except_block": [f"try : {B} except a : {B}", f"try : {B} except a as b : {B}", f"try : {B} except a , b : {B}",
                     f"try : {B} except : {B}", f"try : {B} except ( a , b ) as c : {B}"],
    "except_star_block": [f"try : {B} except * a : {B}", f"try : {B} except * a as b : {B}",
                          f"try : {B} except * a , b : {B}", f"try : {B} except * ( a , b ) : {B}"],
    "finally_block": [f"try : {B} finally : {B}", "try : pass ;; finally : pass"],
    "match_stmt": [f"match a : >>> case b : {B} <<<", f"match a : >>> case b : {B} case _ : {B} <<<",
                   "match a : >>> case b : pass ;; <<<"],
    "subject_expr": [f"match a , : >>> case b : {B} <<<", f"match * a , b : >>> case c : {B} <<<",
                     f"match a := b : >>> case c : {B} <<<", f"match a , b , : >>> case c : {B} <<<"],
    "case_block": [f"match a : >>> case b if c : {B} <<<", f"match a : >>> case b . c : {B} <<<"],
    "patterns": [f"match a : >>> case b , c : {B} <<<", f"match a : >>> case b , : {B} <<<",
                 f"match a : >>> case * b , 1 : {B} <<<", f"match a : >>> case b as c : {B} <<<"],
    "or_pattern": [f"match a : >>> case 1 | 2 : {B} <<<", f"match a : >>> case 1 | b . c | None as d : {B} <<<",
                   f"match a : >>> case 1 : {B} <<<"],
    "group_pattern": [f"match a : >>> case ( b ) : {B} <<<", f"match a : >>> case ( 1 | 2 ) : {B} <<<"],
    "sequence_pattern": [f"match a : >>> case [ b , * c ] : {B} <<<", f"match a : >>> case ( b , c ) : {B} <<<",
                         f"match a : >>> case [ ] : {B} <<<", f"match a : >>> case ( ) : {B} <<<",
                         f"match a : >>> case ( b , ) : {B} <<<"],
    "expression": ["a if b else c", "a or b", "lambda : a", "a if b else lambda c : d"],
    "if_expression": ["a if b else c", "a if b else c if d else e", "( a if b else c )"],
    "yield_expr": ["yield", "yield a", "yield a , b", "yield from a", "( yield )", "a = yield from b"],
    "star_expressions": ["a", "a ,", "a , b", "* a , b ,", "a , b , c", "* a ,"],
    "named_expression": ["( a := b )", "f ( a )", "[ a := b , c ]", "( a )", "( a := b , c )"],
    "inversion": ["not a", "not not a", "a", "not a == b"],
    "comparison": ["a == b", "a != b", "a <= b < c", "a >= b > c", "a not in b", "a in b", "a is not b", "a is b",
                   "a"],
    "bitwise_or": ["a | b", "a | b | c", "a"],
    "bitwise_xor": ["a ^ b", "a ^ b ^ c", "a"],
    "bitwise_and": ["a & b", "a & b & c", "a"],
    "shift_expr": ["a << b", "a >> b << c", "a"],
    "sum": ["a + b", "a - b + c", "a"],
    "term": ["a * b", "a / b", "a // b", "a % b", "a @ b", "a * b / c // d", "a"],
    "factor": ["+ a", "- a", "~ a", "- + ~ a", "a"],
    "power": ["a ** b", "a ** - b", "a ** b ** c", "a"],
    "await_primary": ["await a", "await a . b ( c )", "await a ** b", "a"],
    "primary": ["a . b", "a ( )", "a ( b , c = d )", "a [ b ]", "a ( b for b in c )", "a . b ( c ) [ d ] . e", "a"],
    "slices": ["a [ b ]", "a [ b , c ]", "a [ b : c , * d , ]", "a [ * b ]", "a [ b , ]"],
    "slice": ["a [ b : c : d ]", "a [ : ]", "a [ b : ]", "a [ : : b ]", "a [ b := c ]", "a [ : b ]"],
    "atom": ["a", "True", "False", "None", "'s' 't'", "1", "( a )", "( a , b )", "( )", "( a for a in b )", "[ a ]",
             "[ a for a in b ]", "{ a : b }", "{ a }", "{ a : b for a in c }", "{ a for a in b }", "...", "( yield a )"],
    "lambdef": ["lambda : a", "lambda a , b = c : d", "lambda * a , ** b : c"],
    "lambda_star_etc": ["lambda * a : b", "lambda * a , b , c = d , ** e : f", "lambda * , a : b", "lambda ** a : b",
                        "lambda * , a , ** b : c"],
    "set": ["{ a }", "{ a , b }", "{ * a , b , }"],
    "star_targets": ["a = b", "a , b = c", "a , = b", "* a , b , = c", "a , b , c = d"],
    "star_target": ["* a , b = c", "a , * b = c", "* a . b , c = d", "[ * a ] = b"],
    "target_with_star_atom": ["a . b = c", "a [ b ] = c", "a . b [ c ] = d", "( a ) = b", "a ( b ) . c = d"],
    "single_target": ["a += b", "( a ) += b", "a . b += c", "( a . b ) += c", "a [ b ] += c", "( ( a ) ) += b"],
    "t_primary": ["a . b . c = d", "a [ b ] . c = d", "a ( b ) [ c ] = d", "a ( b for b in c ) . d = e",
                  "a ( ) . b = c", "( a ) . b = c", "del a . b . c [ d ]"],
    "del_targets": ["del a", "del a , b", "del a , b ,", "del ( a , b )", "del [ a , b , ]"],
    "del_target": ["del a . b", "del a [ b ]", "del a [ b : c ] , d", "del ( a )", "del a . b ( )"],
    "invalid_assignment": ["( a , b ) : c", "[ a ] : b", "a , b : c", "( a ) = b + c = d", "a + b = c",
                           "yield a = b", "a = yield b = c", "a + b += c", "f ( a ) : b", "( a for a in b ) += c"],
    "invalid_ann_assign_target": ["[ a ] : b", "( a , b ) : c", "( ( a , b ) ) : c = d", "( [ a ] ) : b"],
    "invalid_raise_stmt": ["raise from a", "raise a from", "raise a from b"],
    "invalid_assert_stmt": ["assert a = b", "assert a , b = c", "assert a := b", "assert a , b := c"],
    "invalid_import": ["import a . b from c", "import a , b from c", "import", "import ;;"],
}
RULES = sorted(SENT)
EXTRA = "( ) [ ] { } : , = == * ** := -> . ... ; | - not if else for in as from import yield lambda await a 1 's' ;; >>> <<< pass @ + in is async".split()
SEEN = collections.Counter()


def render(toks):
    out, ind, start = "", 0, True
    for t in toks:
        if t in (";;", ">>>", "<<<"):
            if t == ">>>":
                ind += 1
            if t == "<<<":
                ind = max(ind - 1, 0)
            else:
                out, start = out + "\n", True
            continue
        out += " " * (4 * ind) if start else " "
        out, start = out + t, False
    return out


def gen(rng):
    # every rule equally often
    rule = min(rng.sample(RULES, 8), key=lambda r: SEEN[r])
    s = rng.choice(SENT[rule])
    mode = "exec"
    if s[:3] in ("E: ", "F: "):
        mode, s = {"E": "eval", "F": "func_type"}[s[0]], s[3:]
    s = s.replace("# type: int", "#type:_int").replace("# type: ( ) -> int", "#type:_()_->_int")
    toks = s.split()
    k = rng.random()
    if k > 0.1:
        for _ in range(2 if k > 0.9 else 1):
            if not toks:
                break
            i, j = rng.randrange(len(toks)), rng.random()
            if j < 0.5:
                del toks[i]
            elif j < 0.65:
                toks.insert(i, toks[i])
            elif j < 0.8:
                toks[i] = rng.choice(EXTRA)
            elif j < 0.92:
                toks.insert(i, rng.choice(EXTRA))
            else:
                toks[i:i + 2] = toks[i:i + 2][::-1]
    src = render(toks).replace("#type:_int", "# type: int").replace("#type:_()_->_int", "# type: () -> int")
    if rng.random() < 0.9:
        src += "\n"
    c = pg.make_case(src, rng)
    if c is None:
        return None
    if mode != "exec" or rng.random() < 0.9:
        c["mode"] = mode
    if "# type" in src:
        c["type_comments"] = True
    SEEN[rule] += 1
    return c


if __name__ == "__main__":
    try:
        common.main(gen, pg.run_python_peg, default_cases=40000)
    finally:
        print(f"{len(SEEN)} rules, {min(SEEN.values())} to {max(SEEN.values())} cases each", file=sys.stderr)
