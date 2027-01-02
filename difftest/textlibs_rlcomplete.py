"""Differential test of Lib/rlcompleter.py.

    python3 difftest/textlibs_rlcomplete.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. self, the namespaces, readline, inspect.signature(), warnings.catch_warnings(), eval(), dir(), type(), isinstance(), hasattr(), getattr() and callable() of the module are stand-ins that write down what is asked of them and give or raise something made at random. No text is evaluated. A set that the function makes keeps the order in which the names came.
"""

import sys

import rlcompleter as M

import common
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some
from textlibs_site import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"inspect.signature": .4, "eval": .2, "[]": .4}
BAD = [TypeError, ValueError, KeyboardInterrupt, StopIteration]
NAMES = ("__class__", "__dict__", "__bases__")
K = M.Completer
T.VALUES[type] = lambda x: {"m": x.__name__}


class Self(X):
    """A class, or an instance: what every object has is asked too when the module reads it"""

    def __getattribute__(self, n):
        if n in NAMES and sys._getframe(1).f_code.co_filename == M.__file__:
            give = object.__getattribute__(self, "__dict__")["gives"].get(n)
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, give or X, [AttributeError] if give else None)
        return super().__getattribute__(n)


class Main(Mod):
    """A module whose __dict__ is asked"""

    def __getattribute__(self, n):
        if n == "__dict__" and sys._getframe(1).f_code.co_filename == M.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, space, [AttributeError])
        return super().__getattribute__(n)


class Quiet(X):
    """What catch_warnings() gives"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, None, [RuntimeError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, lambda w: None, [RuntimeError])       # an exception goes on


class Words(dict):
    """A set that keeps the order"""
    __init__ = lambda self, l: self.update(l)
    add = lambda self, x: self.setdefault(x)
    discard = lambda self, x: self.pop(x, None)

    def update(self, l):
        for x in l:
            self.add(x)


for c in (Self, Main, Quiet):
    c.__name__ = c.__qualname__ = "AnObject"


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    L.N_NAMES.clear()
    T.NAMES = ()
    fn = lambda n, give=X, exc=BAD: w.fn(n, give, list(exc))

    def isinstance_(v, c):
        if w.op == "RL.init":
            return w.call("isinstance", (v, c), {}, r_(True, True, False), []) if isinstance(v, X) else isinstance(v, c)
        return w.call("isinstance", (v, c), {}, r_(True, False, False), [TypeError])
    new = {"__main__": Main(w, "__main__"), "builtins": Main(w, "builtins"), "isinstance": isinstance_, "callable": lambda o: w.call("callable", (o,), {}, r_(True, True, False), []) if isinstance(o, X) else callable(o), "readline": NS(insert_text=fn("readline.insert_text", None), redisplay=fn("readline.redisplay", None)),
           "inspect": NS(signature=fn("inspect.signature", lambda w: X(w, {"parameters": r_({}, X, lambda w: known({"a": 1}), lambda w: known({}))}), [ValueError, ValueError, TypeError])), "warnings": NS(catch_warnings=fn("warnings.catch_warnings", Quiet)), "eval": fn("eval", thing, [NameError, SyntaxError, ValueError, KeyboardInterrupt])}
    if w.op in ("RL.attr", "RL.long", "RL.members"):
        new.update(dir=fn("dir", lambda w: known(sorted(w.rng.sample(WORDS, w.rng.randrange(8)))), [TypeError]), hasattr=fn("hasattr", r_(True, True, False), [ValueError]), type=fn("type", X, []), set=Words,
                   getattr=lambda o, n, d: w.call("getattr", (o, n, d), {}, r_(None, 5, "a", X, X, X), [ValueError]), get_class_members=fn("get_class_members", lambda w: known([w.rng.choice(WORDS) for _ in range(w.rng.randrange(5))]), [TypeError]))
    return V.Both(P.out(w), Patch(*[(M, n, v) for n, v in new.items()]))


MEMBERS = M.get_class_members


def made(f):
    """A list that the function has made, and that nobody else has seen before it is given"""
    def run(*a):
        r = f(*a)
        if type(r) is list and id(r) not in C.LAST[0].mine and id(r) not in U.NEW:
            log = C.LAST[0].log         # the last list of get_class_members() is there before the bases are asked for another
            U.NEW[id(r)] = len(log) - (f is MEMBERS and log[-1][0] == "next"), 0, r
        return r
    return run


def complete(o, t, n, there):
    M._readline_available = there
    return K.complete(o, t, n)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "weight": 1, **P.free, "bad": (0, 0, 0, 0, .01), **k})


WORDS = ["ab", "abc", "a", "b", "_b", "_", "__c", "__class__", "__builtins__", "é", "___", "B"]
thing = lambda w: Self(w, {"__dict__": lambda w: X(w, {"get": meth(r_(None, X, 5), [TypeError])})})
value = r_(X, X, X, None, 5)
key = r_("a", "ab", "fin", "finally", "for_", "print", "True", "é", "__builtins__", "im", "import", "")
space = r_(*[lambda w: known({key(w): X(w) if w.rng.random() < .8 else w.rng.choice([None, 5]) for _ in range(w.rng.randrange(5))})] * 4, lambda w: X(w, {"items": meth(lambda w: C.Each(w, lambda w: (key(w), X(w))), BAD)}))
odd = r_(None, 5, b"a", b"", (), ("a",), lambda w: known(["a"]), lambda w: known({}), lambda w: flt(w, 1.5), bytearray(b" "))
postfix = lambda w: X(w, {"namespace": space, "_callable_postfix": meth(r_("a(", "b()", "zz", "a.b", "é("), BAD)})
found = r_(lambda w: known([some(w) for _ in range(w.rng.randrange(4))]), lambda w: known(["a", "b"]), lambda w: L.Holder(w, {}), lambda w: Given(w), lambda w: Given(w), None, ())


class Given(X):
    """Matches that are asked"""
    __getitem__ = lambda self, i: self.w.call("[]", (self, i), {}, X, [IndexError, IndexError, TypeError])


Given.__name__ = Given.__qualname__ = "AnObject"
me = lambda w: X(w, {"use_main_ns": r_(0, 1, 1, X), "attr_matches": meth(found, BAD), "global_matches": meth(found, BAD), "matches": r_(*[lambda w: known(["a", "b", "c"])] * 3, lambda w: Given(w))})
add("RL.init", K.__init__, X, **opt(namespace=r_(None, lambda w: known({}), lambda w: known({"a": 1}), lambda w: known({"a": 1}), X, 0, 5, "", "a", (), lambda w: known([1]), lambda w: known([]))))
typed = most(r_("a", "a.b", "pr", "os.", "", " ", "\t\n", "\u2003", " a"), odd)
state = most(r_(0, 0, 0, 1, 2, 3), r_(-1, -4, True, False, None, "a", lambda w: flt(w, 0.0), lambda w: flt(w, 1.0), 10 ** 30, b"a", (0,)))
add("RL.complete", complete, me, typed, state, r_(True, False), weight=5)
add("RL.post", K._callable_postfix, X, value, most(r_("a", "os.path", ""), odd), weight=2)
begun = most(r_("f", "i", "a", "", "fi", "finally", "_", "pass", "tr", "Tru", "é", "zz", "wh", "c", "m"), odd)
add("RL.global", made(K.global_matches), postfix, begun, weight=4)
text = most(r_("a.b", "a.", "a._", "a.__", "x.a", "a.b.ab", "a.b.c.", "é.é", "a.a b", "a.b(c.", "a1._b", "_.a", "x.ab"), r_("a", "", ".a", "a..b", " a.b", "a .b", "a-b.c", "a.b..c", "1.x", "a.\u0660", odd, X))
add("RL.attr", made(K.attr_matches), postfix, text, weight=6)
add("RL.long", made(K.attr_matches), postfix, type("AnObject" + "\u00e9" * 100, (X,), {}), weight=.3)
add("RL.members", made(M.get_class_members), lambda w: Self(w, {"__bases__": r_((), lambda w: (X(w),), lambda w: (X(w), X(w)), lambda w: C.Each(w, X))}), weight=2)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
