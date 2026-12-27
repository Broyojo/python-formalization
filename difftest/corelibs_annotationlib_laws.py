"""Direct tests of the laws of Lib/annotationlib.py that are proven in lean/PyLean/CoreLibs/AnnotLib/Law.lean; corelibs_laws.py runs them. No model is used."""

import annotationlib as al
import ast
import builtins
import types
import warnings

warnings.simplefilter("ignore", SyntaxWarning)

BIN = {"+": "Add", "-": "Sub", "*": "Mult", "@": "MatMult", "/": "Div", "%": "Mod", "<<": "LShift", ">>": "RShift", "|": "BitOr", "^": "BitXor", "&": "BitAnd", "//": "FloorDiv", "**": "Pow"}
UN = ["~", "+", "-"]
CMP = ["<", "<=", ">", ">=", "==", "!="]
OWN = set(dir(al._Stringifier))
NAMES = ["x", "yy", "int", "List", "Ω", "_p", "__class__", "len", "T"]
CONSTS = ["0", "1", "7", "10**0", "1.5", "1e999", "2j", "'a'", "'%s'", "b'%d'", "b''", "''", "True", "False", "None", "...", "'é\\n'", "123456789012345678901234567890"]
CONSTS.remove("10**0")


def gen(rng, d, good, names=NAMES):
    """The text of an expression, in brackets, and whether it is a constant. `good`: of the class Good of the law about STRING."""
    if d == 0 or rng.random() < 0.15:
        return (rng.choice(CONSTS), True) if rng.random() < 0.3 else (rng.choice(names), False)

    def sub(const=True):
        while True:
            t, c = gen(rng, d - 1, good, names)
            if const or not c or not good:
                return t, c

    k = rng.randrange(7)
    if k == 0:
        return f"({sub(False)[0]}).{rng.choice(['a', 'b1', 'ndim', '__name__', 'append'] + ([] if good else ['real', '__class__']))}", False
    if k == 1:
        return f"({sub(False)[0]})[{sub()[0]}]", False
    if k == 2:
        l = [sub()[0] for _ in range(rng.randrange(4))]
        return f"({sub(False)[0]})[({''.join(x + ', ' for x in l)})]", False
    if k == 3:
        l = [f"({sub()[0]})" for _ in range(rng.randrange(3))] + [f"{n}=({sub()[0]})" for n in rng.sample(["k", "sep", "z"], rng.randrange(3))]
        return f"({sub(False)[0]})({', '.join(l)})", False
    if k == 4:
        op = rng.choice(list(BIN))
        l, c = sub()
        while good and op == "%" and c and l.lstrip("b").startswith("'"):
            l, c = sub()
        r = sub(not c)[0]
        if not good and op in ("**", "<<"):  # one side is no int, or the result may be too large to compute
            l, r = rng.choice([(f"({l}).a", r), (l, f"({r}).a")])
        return f"({l}) {op} ({r})", False
    if k == 5:
        return f"{rng.choice(UN)}({sub(False)[0]})", False
    return f"({sub(False)[0]}) {rng.choice(CMP)} ({sub()[0]})", False


def code(text):
    """The function that the compiler makes for the annotation."""
    ns = {}
    exec(f"def f(a: {text}): pass", ns)
    return ns["f"]


def value(f, ns):
    """The value of the annotation when the code runs with these globals, as annotationlib runs it."""
    g = f.__annotate__
    return types.FunctionType(g.__code__, ns, closure=g.__closure__, argdefs=g.__defaults__, kwdefaults=g.__kwdefaults__)(al.Format.VALUE_WITH_FAKE_GLOBALS)["a"]


def law_string(rng):
    """The tree of the value for STRING is the tree of the source; a constant is itself."""
    text, const = gen(rng, rng.randrange(5), True)
    d = al._StringifierDict({}, format=al.Format.STRING)
    v = value(code(text), d)
    want = ast.parse(text, mode="eval").body
    if const:
        assert type(v) is type(want.value) and v == want.value, text
    else:
        assert type(v) is al._Stringifier and v.__stringifier_dict__ is d, text
        n = v.__ast_node__
        n = ast.Name(id=n) if type(n) is str else n
        assert dump(n) == dump(want), text


def dump(n):
    """The tree without the contexts, which annotationlib does not set."""
    for x in ast.walk(n):
        if hasattr(x, "ctx"):
            x.ctx = ast.Load()
    return ast.dump(n)


def law_string_text(rng):
    """Not proved: the text itself parses to the tree of the source. The text of a constant is str of a str and repr of another value."""
    text, const = gen(rng, rng.randrange(5), True)
    got = al.get_annotations(code(text), format=al.Format.STRING)["a"]
    want = ast.parse(text, mode="eval").body
    if const:
        assert got == (want.value if type(want.value) is str else al.type_repr(want.value)), text
    else:
        assert dump(ast.parse(got, mode="eval").body) == dump(want), (text, got)


class Obj:
    """An object whose operations give new objects that tell how they were made, or raise."""

    def __init__(self, key, rate):
        self.key, self.rate = key, rate

    def __eq__(self, o):
        return type(o) is Obj and same(self.key, o.key)

    __hash__ = None

    def __repr__(self):
        return f"O{self.key!r}"


def same(a, b):
    if type(a) is not type(b):
        return False
    if type(a) in (tuple, list):
        return len(a) == len(b) and all(map(same, a, b))
    return a == b or a is b or repr(a) == repr(b)


LOG = []


def op(name):
    def f(self, *args, **kwargs):
        key = (name, self.key, *[a.key if type(a) is Obj else a for a in args], *[(k, v.key if type(v) is Obj else v) for k, v in kwargs.items()])
        LOG.append(key)
        if self.rate and len(repr(key)) % self.rate == 0:
            raise [NameError, ValueError, TypeError][len(repr(key)) % 3](repr(key))
        return Obj(key, self.rate)

    return f


for _n in "getitem call add radd sub rsub mul rmul matmul rmatmul truediv rtruediv mod rmod lshift rlshift rshift rrshift or ror xor rxor and rand floordiv rfloordiv pow rpow invert pos neg lt le gt ge ne getattr".split():
    setattr(Obj, f"__{_n}__", op(_n))


def run(f):
    LOG.clear()
    try:
        r = ("value", f())
    except Exception as e:
        # int * str has one text of its OverflowError in the generic bytecode and another one in the specialized one
        r = ("raises", type(e), "" if type(e) is OverflowError else str(e))
    return r, list(LOG)


def law_forward(rng):
    """With all names defined, the dict of FORWARDREF gives what the names themselves give, exceptions and operations included; a value of VALUE is the value of FORWARDREF of get_annotations. A name that is not defined is no NameError."""
    text, _ = gen(rng, rng.randrange(5), False)
    f = code(text)
    rate = rng.choice([0, 0, 0, 3, 7])
    ns = {n: rng.choice([Obj(n, rate), Obj(n, rate), Obj(n, rate), 3, "s", [1]]) for n in NAMES}
    d = al._StringifierDict({**builtins.__dict__, **ns}, globals=ns, format=al.Format.FORWARDREF)
    a, b = run(lambda: value(f, ns)), run(lambda: value(f, d))
    assert same(a[0], b[0]) and same(a[1], b[1]), (text, a, b)
    f.__globals__.update(ns)
    for g in (lambda: al.get_annotations(f), lambda: f.__annotations__):
        a = run(g)
        if a[0][0] == "value":
            b = run(lambda: al.get_annotations(f, format=al.Format.FORWARDREF))
            assert same(a[0][1]["a"], b[0][1]["a"]), (text, a, b)
    n = rng.choice(["undefined", "Ωmega", "_"])
    r = al.get_annotations(code(n), format=al.Format.FORWARDREF)["a"]
    assert type(r) is al.ForwardRef and r.__forward_arg__ == n


def law_evaluate(rng):
    """If evaluate gives a value for VALUE, it gives the same one for FORWARDREF; and a ForwardRef of one name never raises for FORWARDREF."""
    text, const = gen(rng, rng.randrange(4), False, NAMES + ["undefined"])
    rate = rng.choice([0, 0, 5])
    ns, loc = ({n: Obj(n, rate) for n in NAMES if rng.random() < p} for p in (0.9, 0.2))
    r = al.ForwardRef(text, owner=rng.choice([None, int, code("x")]), module=rng.choice([None, "types"]), is_class=rng.random() < 0.3)
    kw = dict(globals=ns, locals=rng.choice([None, loc]), type_params=rng.choice([None, ()]))
    a = run(lambda: r.evaluate(format=al.Format.VALUE, **kw))
    b = run(lambda: r.evaluate(format=al.Format.FORWARDREF, **kw))
    if a[0][0] == "value":
        assert same(a[0], b[0]) or a[0][1] is b[0][1], (text, a, b)
    if text.isidentifier() and not const:
        assert b[0][0] == "value", (text, b)
        if text == "undefined":
            assert b[0][1] is r and a[0][1] is NameError
