"""Differential test of Lib/hmac.py.

    python3 difftest/textlibs_hmac.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_lzbfiles.py. The modules _hashlib, _hmac and hashlib, warnings.warn() and the digest constructors are stand-ins that write down what is asked of them and give or raise something made at random.
"""

import sys
import warnings

import common
import hashlib
import hmac as H
import textlibs_lzbfiles as L
from textlibs_lzbfiles import C, F, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, meth, most, opt, r_, some

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"isinstance": .1}


class UnsupportedDigestmodError(ValueError):
    pass


class UnknownHashError(ValueError):
    pass


U.ERR += [UnsupportedDigestmodError, UnknownHashError, OverflowError]
OPEN = [UnsupportedDigestmodError] * 3 + [OverflowError, ValueError, TypeError]
HACL = [UnknownHashError] * 3 + [OverflowError, ValueError, TypeError]
BAD = [ValueError, TypeError, AttributeError, KeyboardInterrupt]


class Bytes(X):
    """What digest() gives, if it is no bytes: it has a length, ljust() and translate()."""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 3, 70), [TypeError])


class Size(X):
    """A block size that can be compared and has an __index__()"""
    __index__ = lambda self: self.w.call("__index__", (self,), {}, r_(64, 16, 20, 0), [TypeError])


class Kind(X):
    """The class of self, whose __new__() is called"""
    def __getattribute__(self, n):
        if n == "__new__":
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, meth(X, [TypeError]), [AttributeError])
        return super().__getattribute__(n)


class Me(P.A.Me):
    """self, whose class is asked for"""
    def __getattribute__(self, n):
        if n == "__class__" and sys._getframe(1).f_code.co_filename == H.__file__:
            return object.__getattribute__(self, "w").call("getattr", (self, n), {}, Kind, [AttributeError])
        return super().__getattribute__(n)


class _functype:
    """In the place of the class of the functions of _hashlib"""


class Text(str):
    """A subclass of str"""


for c in (Bytes, Size, Kind, Me):
    c.__name__ = c.__qualname__ = "AnObject"
T.VALUES[Text] = lambda x: U.val(str(x))
bytes_like = lambda w: Bytes(w, {"ljust": meth(lambda w: Bytes(w, {"translate": meth(r_(b"t", X), [TypeError])}), [TypeError])})
number = most(r_(16, 17, 32, 64, 64, 64, 128), r_(15, 0, -1, 1, 65, 200, True, None, "a", b"a", Size, Size, (1,), 2 ** 63, 10 ** 30, lambda w: flt(w, 64.0), lambda w: flt(w, 2.5), lambda w: flt(w, float("nan"))))
title = most(r_(*["sha256", "md5", "sha3_256"] * 5, "shake_128", "SHAKE256"), r_("Shake", "shak", "xshake", "", "é", None, 5, b"shake", X, Text("shake_256")))
told = most(r_(b"d" * 32, b"", b"x" * 130), r_(bytes_like, bytearray(b"ab"), None, "abc", 5, (1, 2), lambda w: known([1]), lambda w: known({1: 2})))
maker = {"name": title, "digest_size": most(r_(32, 16), some), "block_size": number, "update": meth(r_(None, None, X), BAD), "digest": meth(told, BAD), "hexdigest": meth(r_("ab", X), BAD), "copy": meth(lambda w: thing(w), BAD)}
thing = most(lambda w: X(w, maker), most(lambda w: X(w, maker), r_(None, 5, "a")))
cons = lambda w: X(w, {"new": meth(thing, BAD)}, ret=thing)
mod = most(r_("sha256", "md5", "sha256", "shake_128", cons, cons, cons, cons), r_("", None, 5, 0, b"md5", (), (1,), "é", Text("md5"), Text("shake_1"), lambda w: known([1]), lambda w: known({}), lambda w: flt(w, 1.5), True))
key = most(r_(b"k", b"", b"k" * 16, b"k" * 63, b"k" * 64, b"k" * 65, b"k" * 200, bytes(range(256)), bytearray(b"ab"), bytearray(b"z" * 66)), r_("k", None, 5, X, (1,), lambda w: known([1]), True, lambda w: flt(w, 1.0), lambda w: known({})))
msg = r_(None, b"", b"m", b"message", bytearray(b"m"), X, "m", 0)
ME = {"_hmac": lambda w: None if w.rng.random() < (.05 if w.op in ("H.ossl", "H.hacl") else .5) else thing(w), "_inner": thing, "_outer": thing, "block_size": number, "digest_size": most(r_(32), some), "blocksize": most(r_(64, 64, 64, 128), number),
      "_current": meth(thing, BAD), "update": meth(None, BAD), "_HMAC__init": meth(None, BAD), "_init_old": meth(None, BAD), "_init_openssl_hmac": meth(None, OPEN), "_init_builtin_hmac": meth(None, HACL)}


def out(w, has):
    """The patch of the module for the world w, where has says which of _hashlib and _hmac there are"""
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give, exc: w.fn(n, give, list(exc))
    real = isinstance
    ossl = NS(hmac_new=fn("_hashopenssl.hmac_new", thing, OPEN), hmac_digest=fn("_hashopenssl.hmac_digest", r_(b"d", X), OPEN + [OverflowError] * 2), UnsupportedDigestmodError=UnsupportedDigestmodError)
    hacl = NS(new=fn("_hmac.new", thing, HACL), compute_digest=fn("_hmac.compute_digest", r_(b"d", X), HACL + [OverflowError] * 2), UnknownHashError=UnknownHashError)

    def isinstance_(o, c):
        if real(c, tuple) and _functype in c and real(o, X):
            return w.call("isinstance", (o, c), {}, boolish, [])
        return real(o, c)
    callable_ = lambda o: w.call("callable", (o,), {}, r_(True, True, False, boolish), []) if real(o, X) else callable(o)
    return V.Both(P.out(w), Patch(
        (H, "_hashopenssl", ossl if has[0] else None), (H, "_functype", _functype if has[0] else None), (H, "_hmac", hacl if has[1] else None), (H, "isinstance", isinstance_), (H, "callable", callable_),
        (hashlib, "new", fn("hashlib.new", thing, [ValueError, ValueError, TypeError])), (warnings, "warn", fn("warnings.warn", None, [RuntimeWarning, KeyboardInterrupt])),
        *([(H, "HMAC", fn("HMAC", X, [TypeError, ValueError]))] if w.op == "H.new" else []), *([(H, "_compute_digest_fallback", fn("_compute_digest_fallback", r_(b"d", X), BAD))] if w.op.startswith("H.one") else [])))


def add(n, f, *fixed, has=(True, True), mine=True, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w, has)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, 0, .01), "weight": 1, **({"self_": lambda w, gives={}: Me(w, ME)} if mine else P.free), **k})


def same(v):
    """Whether the constructor is v itself"""
    return H._get_digest_constructor(v) is v


def make(v, d=P):
    return H._get_digest_constructor(v)(*[] if d is P else [d])


M = H.HMAC
add("H.shake", H._is_shake_constructor, mod, mine=False, weight=2)
add("H.shakeOf", lambda v: H._is_shake_constructor(H._get_digest_constructor(v)), mod, mine=False, weight=2)
add("H.same", same, mod, mine=False)
add("H.make", make, mod, mine=False, weight=2, **opt(d=most(r_(b"", b"ab"), r_(None, X))))
add("H.size", H._select_blocksize, thing, number, mine=False, weight=2, **opt(stacklevel=r_(3, 2, None)))
add("H.init", M.__init__, key, weight=2, **opt(msg=msg, digestmod=mod))
for a in (0, 1):
    for b in (0, 1):
        add(f"H.priv{a}{b}", M._HMAC__init, key, msg, mod, has=(a, b), weight=.5 + a + b)
        add(f"H.one{a}{b}", H.digest, key, msg, mod, has=(a, b), mine=False, weight=.5 + a + b)
# a key whose class is a subclass of str: the model is told its name
add("H.initText", M.__init__, r_(Text("k"), Text("")), weight=.1, **opt(msg=msg, digestmod=mod))
add("H.wholeText", H._compute_digest_fallback, r_(Text("k"), Text("")), msg, mod, mine=False, weight=.1)
add("H.ossl", M._init_openssl_hmac, key, msg, mod, weight=1.5)
add("H.hacl", M._init_builtin_hmac, key, msg, mod, weight=1.5)
add("H.old", M._init_old, key, msg, mod, weight=8)
add("H.name", M.name.fget)
add("H.update", M.update, msg)
add("H.copy", M.copy, weight=3)
add("H.current", M._current, weight=2)
add("H.digest", M.digest)
add("H.hexdigest", M.hexdigest)
add("H.new", H.new, key, mine=False, **opt(msg=msg, digestmod=mod))
add("H.whole", H._compute_digest_fallback, key, msg, mod, mine=False, weight=8)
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
