"""Case generator for the int/str conversions of Objects/longobject.c and Lib/_pylong.py."""

import contextlib
import ctypes
import io
import _pylong
import sys

from common import py_result

MOD = "longobj"
LIMITS = [0, 0, 640, 641, 1000, 4300, 4300, 4300, 6000, 8999, 9000, 9001, 9030, 9100,
          10000, 20000, 100000]
UNI_DIGITS = [0x660, 0x6f0, 0x966, 0xff10, 0x104a0, 0x1d7ce, 0x1fbf0, 0x11de0]  # 0x11de0 is new in Unicode 17
SPACES_C = [9, 10, 11, 12, 13, 32]
SPACES_U = [0x1c, 0x1d, 0x1e, 0x1f, 0x85, 0xa0, 0x1680, 0x2000, 0x2028, 0x2029, 0x202f, 0x3000]
JUNK = [0, 0, 63, 95, 95, 43, 45, 46, 120, 88, 98, 111, 127, 128, 255, 0xe9, 0x2212, 0xd800]
DIGIT_CHARS = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def hx(i):
    return hex(i)


def rand_int(rng):
    k = rng.random()
    if k < 0.15:
        return rng.choice([0, 1, -1, 2, 9, 10, 99, 100, 10**9 - 1, 10**9, 10**9 + 1, 2**30 - 1,
                           2**30, 2**30 + 1, 2**31, 2**60 - 1, 2**60, 2**63 - 1, 2**63, 2**64 - 1,
                           2**64, sys.maxsize, -2**63, -2**64, 10**18, 10**19, 10**27])
    if k < 0.35:
        return rng.getrandbits(rng.randrange(1, 200)) * rng.choice([1, -1])
    if k < 0.5:
        e = rng.choice([1, 8, 9, 10, 17, 18, 19, 27, 100, 639, 640, 641, 642, 4299, 4300, 4301])
        return (10 ** e + rng.randrange(-2, 3)) * rng.choice([1, -1])
    if k < 0.7:
        bits = rng.choice([30, 60, 90, 720, 2100, 2160, 2190, 2220, 2400, 2430, 14280, 14340,
                           14400, 14430, 14460])
        return ((1 << bits) + rng.randrange(-2, 3)) * rng.choice([1, -1])
    if k < 0.85:
        return rng.getrandbits(rng.randrange(1, 15000)) * rng.choice([1, -1])
    # Around the `_pylong` switch (size_a > 1000).
    if k < 0.97:
        s = rng.choice([999, 1000, 1001, 1002, 1020, 1100, 2000])
        e = rng.choice([-2, -1, 0, 1, 2])
        if rng.random() < 0.5:
            return ((1 << (30 * s)) + e) * rng.choice([1, -1])
        return (rng.getrandbits(30 * s - rng.randrange(0, 29)) | 1) * rng.choice([1, -1])
    if k < 0.995:
        e = rng.choice([8999, 9000, 9001, 9030, 9031, 9100, 10000, 20000, 30000, 100000])
        return (10 ** e + rng.randrange(-1, 2)) * rng.choice([1, -1])
    # Past the `_decimal` switch (bit_length > 450000).
    return ((1 << rng.choice([450000, 450001, 460000])) + rng.randrange(-1, 2)) * rng.choice([1, -1])


def rand_digits(rng, base, n):
    ds = DIGIT_CHARS[:min(base, 36)]
    return "".join(rng.choice(ds) for _ in range(n))


def digit_len(rng):
    k = rng.random()
    if k < 0.75:
        return rng.randrange(0, 45)
    if k < 0.85:
        return rng.choice([638, 639, 640, 641, 642, 999, 1000, 1001])
    if k < 0.97:
        return rng.choice([4299, 4300, 4301, 5000, 5999, 6000, 6001, 6002, 8999, 9000, 9001])
    return rng.choice([2047, 2048, 2049, 4096, 4097, 8193, 10000, 12000, 20000])


def sprinkle(rng, s):
    """Insert underscores, mostly legally."""
    k = rng.random()
    if k < 0.6 or not s:
        return s
    p = rng.choice([0.05, 0.2, 0.5])
    out = []
    for i, c in enumerate(s):
        out.append(c)
        if i + 1 < len(s) and rng.random() < p:
            out.append("_")
    r = "".join(out)
    if k > 0.9:
        i = rng.randrange(0, len(r) + 1)
        r = r[:i] + rng.choice(["_", "__", " ", "\0"]) + r[i:]
    return r


def to_unicode_digits(rng, s):
    if rng.random() < 0.9:
        return s
    z = rng.choice(UNI_DIGITS)
    return "".join(chr(z + ord(c) - 48) if "0" <= c <= "9" and rng.random() < 0.7 else c for c in s)


def rand_space(rng):
    k = rng.random()
    if k < 0.75:
        return ""
    pool = SPACES_C if k < 0.9 else SPACES_C + SPACES_U
    return "".join(chr(rng.choice(pool)) for _ in range(rng.randrange(1, 4)))


def rand_prefix(rng, base):
    k = rng.random()
    if k < 0.6:
        return ""
    return rng.choice(["0x", "0X", "0o", "0O", "0b", "0B", "0x_", "0b_", "0o_", "0_", "00", "0",
                       "0__", "x", "b", "o", "0 x"])


def rand_string(rng, base):
    b = base if base != 0 else rng.choice([2, 8, 10, 10, 16])
    body = rand_digits(rng, b, digit_len(rng))
    if rng.random() < 0.1:
        body = "0" * rng.randrange(1, 8) + body
    if rng.random() < 0.08:
        body = "0" * rng.choice([3, 640, 641, 4300, 4301, 6000, 6001, 7000])
    s = rand_prefix(rng, base) + sprinkle(rng, body)
    s = to_unicode_digits(rng, s)
    sign = rng.choice(["", "", "", "+", "-", "+-", "--", "- "])
    tail = ""
    if rng.random() < 0.05:
        tail = chr(rng.choice(JUNK)) + (rand_digits(rng, b, rng.randrange(0, 3)) if rng.random() < 0.5 else "")
    return rand_space(rng) + sign + s + rand_space(rng) + tail


def rand_base(rng):
    k = rng.random()
    if k < 0.4:
        return 10
    if k < 0.65:
        return 0
    if k < 0.85:
        return rng.choice([2, 4, 8, 16, 32])
    return rng.randrange(2, 37)


def int_case(rng, fn):
    base = rand_base(rng)
    s = rand_string(rng, base)
    lim = rng.choice(LIMITS)
    if fn != "intstr":
        s = "".join(c for c in s if ord(c) < 256 and not 0xd800 <= ord(c) < 0xe000)
    if fn == "intcstr":
        s = s.split("\0")[0]
        s = "".join(c for c in s if ord(c) < 128)
        if rng.random() < 0.1:
            base = rng.choice([-5, -1, 1, 37, 100])
    return {"mod": MOD, "fn": fn, "u": [ord(c) for c in s], "base": base, "lim": lim}


def digit_string(rng, n):
    return [48 + rng.randrange(0, 10) for _ in range(n)]


CDEC = _pylong._decimal is not None


def junk_string(rng):
    pool = [" ", "\t", "\xa0", "\x1c", "\u3000", "+", "-", "_", "0", "1", "9", "a", "\0", "٣"]
    return [ord(c) for c in "".join(rng.choice(pool) for _ in range(rng.randrange(0, 12)))]


def pylong_str_case(rng, fn, u, lim):
    """`int_from_string` / `str_to_int`, with the traps `_unbounded_dec_context` holds."""
    return {"mod": MOD, "fn": fn, "u": u, "lim": lim, "cdec": CDEC,
            "trap_rounded": rng.random() < 0.1, "trap_invalid": rng.random() < 0.9}


def big_str_case(rng):
    """Around the two-million-digit switch to `_dec_str_to_int_inner`."""
    n = rng.choice([1999999, 2000000, 2000001])
    body = [48 + rng.randrange(0, 10) for _ in range(n)]
    if rng.random() < 0.5:
        body[rng.randrange(0, n)] = 95  # one underscore: 2000000 chars, one digit fewer
    if rng.random() < 0.3:
        body += [32, 10]
    fn = rng.choice(["ifs", "s2i"])
    if fn == "s2i":
        body = [32, 45] + body if rng.random() < 0.5 else body
    return pylong_str_case(rng, fn, body, rng.choice([0, 0, 2000000, 2000001]))


def dsi_len(rng):
    """Lengths around the `w.bit_length() >= 46` refusal of :361 and the binary64
    roundings of :354-356."""
    edge = 84732411018726  # smallest length whose w reaches 2**45
    k = rng.random()
    if k < 0.4:
        return edge + rng.randrange(-3, 4)
    if k < 0.6:
        return rng.choice([0, 1, 2, 3, 2**53 - 1, 2**53, 2**53 + 1, 2**60, 2**63 - 1])
    if k < 0.8:
        return rng.randrange(0, 2**63)
    return rng.randrange(edge - 10**6, edge + 10**6)


def dsi_case(rng):
    if not CDEC:
        return None  # _pydecimal computes 1 / D256 to MAX_PREC digits: it does not finish
    if rng.random() < 0.1:
        return {"mod": MOD, "fn": "dsiw", "len": dsi_len(rng)}
    r = rng.random()
    n = (rng.choice([0, 1, 100, 2000, 240824, 240825, 240826, 241000, 245000, 300000])
         if r < 0.03 else rng.randrange(0, 3000))
    u = digit_string(rng, n)
    if n and rng.random() < 0.2:
        z = rng.randrange(0, n + 1)  # leading zeros
        u = [48] * z + u[z:]
    return {"mod": MOD, "fn": "dsi", "u": u, "lim": rng.choice([0, 0, 4300]),
            "guard": rng.choice([8, 8, 8, 3, 2, 1, 0, -1, 100001, 100002]),
            "trap_rounded": rng.random() < 0.2, "trap_invalid": rng.random() < 0.8}


def pylong_extra(rng):
    """The four `_pylong` string functions this file checks most closely."""
    k = rng.random()
    if k < 0.45:
        return dsi_case(rng)
    if k < 0.6:
        return pylong_str_case(rng, "ifs", junk_string(rng), rng.choice([0, 4300]))
    if k < 0.75:
        return pylong_str_case(rng, "s2i", junk_string(rng), rng.choice([0, 4300]))
    if k < 0.985:
        n = rng.choice([0, 1, 2, 640, 641, 2048, 2049, 4300, 4301, 6000, 6001, rng.randrange(0, 13000)])
        u = digit_string(rng, n)
        if rng.random() < 0.3 and n:
            u[rng.randrange(0, n)] = 95
        if rng.random() < 0.3:
            u += [rng.choice([32, 9, 0xa0, 0x3000])] * rng.randrange(1, 3)
        fn = rng.choice(["ifs", "s2i"])
        if fn == "s2i" and rng.random() < 0.5:
            u = [rng.choice([32, 0x3000])] + [rng.choice([43, 45])] + u
        return pylong_str_case(rng, fn, u, rng.choice([0, 0, 640, 2048, 4300, 6000]))
    return big_str_case(rng)


def bz_args(rng):
    """Arguments meeting the docstring of `_div2n1n`."""
    n = rng.choice([1, 2, 3, 30, 100, 3999, 4000, 4001, 4002, 4100, 8000, 8001, 9000, 16000, 16001,
                    32000, rng.randrange(1, 20000)])
    if rng.random() < 0.3:
        b = (1 << n) - 1 - rng.randrange(0, 3 if n > 2 else 1)
    elif rng.random() < 0.3:
        b = (1 << (n - 1)) + rng.randrange(0, 3 if n > 2 else 1)
    else:
        b = rng.getrandbits(n) | (1 << (n - 1))
    if rng.random() < 0.3:
        a = (b << n) - 1 - rng.randrange(0, 5)
    else:
        a = rng.getrandbits(2 * n) % (b << n)
    return max(a, 0), b, n


def pylong_bodies(rng):
    """`compute_powers` with `show` and other bases, `int_to_decimal_string` at low limits, `int_divmod`."""
    k = rng.random()
    if k < 0.35:
        kind = rng.choice(["int", "dec", "exp", "exp"])
        more = rng.choice([0, 1, 2, 3, 5, 10, 30])
        w = rng.choice([0, 1, 2, 3, more, more + 1, 2 * more + 1, rng.randrange(0, 60), rng.randrange(0, 400)])
        c = {"mod": MOD, "fn": "cps", "kind": kind, "w": w, "more": more, "hi": rng.random() < 0.6,
             "show": rng.random() < 0.7}
        if kind == "int":
            c["b"] = rng.choice([0, 1, 2, 5, 10])
        elif kind == "dec":
            c["neg"], c["b"], c["e"] = rng.choice([(False, 2, 0), (False, 256, 0), (False, 390625, -8), (True, 3, 1)])
        else:
            c["t"] = rng.choice([0, 1, 2, 5, 20, w // 2, w, 10 ** 6])
        return c
    if k < 0.6:
        lim = rng.choice([0, 640, 641, 700, 999, 1000, 1001, 4300])
        r = rng.random()
        if r < 0.4:
            d = rng.choice([1, 300, 639, 640, 641, 700, 998, 999, 1000, 1001, 1002, 1280, 1300, 1999, 2000, 2001, 2100])
            v = 10 ** d + rng.choice([-1, 0, 1, 7])
        elif r < 0.75:
            v = rng.getrandbits(rng.randrange(1, 9000))
        elif r < 0.985:
            # Lower pieces with few digits, so that only some pieces pass a low limit.
            v = rng.getrandbits(rng.randrange(1, 4000)) * 10 ** rng.randrange(0, 2000) + rng.getrandbits(rng.randrange(1, 3000))
        else:
            v = (1 << rng.choice([449999, 450000, 450001])) + rng.randrange(-1, 2)
        return {"mod": MOD, "fn": "itdsb", "cdec": CDEC, "lim": lim, "v": hx(v * rng.choice([1, -1]))}
    if k < 0.7:
        w = rng.choice([rng.randrange(0, 5000), rng.getrandbits(rng.randrange(1, 62)), 2 ** 53 + rng.randrange(-3, 4),
                        rng.randrange(1, 2 ** 40) * 93 // 28])
        return {"mod": MOD, "fn": "guess", "w": hx(w)}
    if k < 0.8:
        a = rng.choice([0, 0, 1, (1 << rng.randrange(1, 300)) - rng.randrange(0, 2), rng.getrandbits(rng.randrange(1, 300))])
        return {"mod": MOD, "fn": "i2d", "a": hx(a), "n": rng.randrange(1, 40)}
    a = rng.choice([0, rng.getrandbits(8), rng.getrandbits(rng.choice([64, 3000, 20000]))]) * rng.choice([1, -1])
    b = rng.choice([0, 1, rng.randrange(1, 20), rng.getrandbits(rng.choice([64, 3000, 9000]))]) * rng.choice([1, -1])
    return {"mod": MOD, "fn": "idm", "a": hx(a), "b": hx(b)}


class ExpObj:
    """`base ** n` as its exponent; `*` and `**` raise from the exponent `t` on."""

    def __init__(self, n, t):
        self.n, self.t = n, t

    def make(self, op, n):
        if n >= self.t:
            raise ValueError(f"{op} {n}")
        return ExpObj(n, self.t)

    def __mul__(self, o):
        return self.make("mul", self.n + o.n)

    def __pow__(self, k):
        return self.make("pow", self.n * k)


def run_shown(c):
    kind = c["kind"]
    enc = hx if kind == "int" else (lambda v: v.n)
    base = c["b"] if kind == "int" else ExpObj(1, c.get("t"))
    if kind == "dec":
        base = _pylong.decimal.Decimal((int(c["neg"]), tuple(map(int, str(c["b"]))), c["e"]))

        def enc(v):
            t = v.as_tuple()
            return [t.sign, hx(int("".join(map(str, t.digits)))), t.exponent]
    out = io.StringIO()
    with contextlib.redirect_stdout(out), _pylong.decimal.localcontext(_pylong._unbounded_dec_context):
        r = py_result(lambda: [[k, enc(v)] for k, v in
                               _pylong.compute_powers(c["w"], base, c["more"], need_hi=c["hi"], show=c["show"]).items()])
    return {"ok": [out.getvalue(), r]}


def digit_guess(w):
    """`w` of _pylong.py:207, read off the call of `compute_powers`."""
    real, cdec = _pylong.compute_powers, _pylong._decimal

    def grab(w, *args, **kws):
        raise KeyError(w)

    class N(int):
        def bit_length(self):
            return w

    _pylong.compute_powers, _pylong._decimal = grab, None
    try:
        _pylong.int_to_decimal_string(N(5))
    except KeyError as e:
        return e.args[0]
    finally:
        _pylong.compute_powers, _pylong._decimal = real, cdec


def gen_case(rng):
    if rng.random() < 0.12:
        return pylong_bodies(rng)
    if rng.random() < 0.035:
        return pylong_extra(rng)
    k = rng.random()
    lim = rng.choice(LIMITS)
    if k < 0.22:
        return {"mod": MOD, "fn": "str", "v": hx(rand_int(rng)), "lim": lim}
    if k < 0.27:
        return {"mod": MOD, "fn": "fmtbin", "v": hx(rand_int(rng)), "base": rng.choice([2, 8, 16]),
                "alt": rng.random() < 0.5}
    if k < 0.31:
        return {"mod": MOD, "fn": "fmt", "v": hx(rand_int(rng)), "base": rng.choice([2, 8, 10, 16]),
                "lim": lim}
    if k < 0.37:
        return {"mod": MOD, "fn": "fmtw", "v": hx(rand_int(rng)), "base": rng.choice([2, 8, 10, 16]),
                "alt": rng.random() < 0.5, "lim": lim, "via": rng.choice(["format", "percent", "bytes"])}
    if k < 0.65:
        return int_case(rng, "intstr")
    if k < 0.73:
        return int_case(rng, "intbytes")
    if k < 0.79:
        return int_case(rng, "intcstr")
    if k < 0.83:
        w = rng.choice([0, 1, 2, 3, 7, 8, 9, 100, 1000, 1001, 2048, 2049, 4097, 65536,
                        rng.randrange(0, 3000), rng.randrange(0, 200000)])
        more = rng.choice([0, 1, 2, 10, 100, 1000, 2048])
        hi = rng.random() < 0.5
        if rng.random() < 0.3:
            return {"mod": MOD, "fn": "consumer", "w": w, "more": more, "hi": hi}
        b = rng.choice([2, 3, 5, 7])
        if w > 5000:
            b = rng.choice([2, 5])
        return {"mod": MOD, "fn": "cp", "w": w, "b": b, "more": more, "hi": hi}
    if k < 0.85:
        v = rand_int(rng)
        return {"mod": MOD, "fn": "itd", "v": hx(v)}
    if k < 0.875:
        v = rand_int(rng)
        return {"mod": MOD, "fn": "itds", "v": hx(v), "lim": lim}
    if k < 0.89:
        u = digit_string(rng, rng.choice([1, 10, 639, 2048, 2049, 4096, 4097, 5000, 8193, 12000]))
        fn = rng.choice(["sti", "ifs"])
        if fn == "sti":
            return {"mod": MOD, "fn": fn, "u": u, "lim": 0}
        return pylong_str_case(rng, "ifs", u, 0)
    if k < 0.905:
        return pylong_str_case(rng, rng.choice(["s2i", "ifs"]), junk_string(rng), rng.choice([0, 4300]))
    if k < 0.91:
        return dsi_case(rng)
    if k < 0.9102:
        return big_str_case(rng)

    if k < 0.94:
        a, b, n = bz_args(rng)
        return {"mod": MOD, "fn": "div2", "a": hx(a), "b": hx(b), "n": n}
    if k < 0.95:
        a, b, n = bz_args(rng)
        n2 = n + (n & 1)
        a <<= n & 1
        b <<= n & 1
        half = n2 >> 1
        mask = (1 << half) - 1
        return {"mod": MOD, "fn": "div3", "a12": hx(a >> n2), "a3": hx((a >> half) & mask),
                "b": hx(b), "b1": hx(b >> half), "b2": hx(b & mask), "n": half}
    if k < 0.965:
        a = rng.getrandbits(rng.randrange(1, 3000)) if rng.random() < 0.9 else 0
        return {"mod": MOD, "fn": "i2d", "a": hx(a), "n": rng.randrange(1, 70)}
    if k < 0.98:
        n = rng.randrange(1, 70)
        ds = [rng.getrandbits(n) for _ in range(rng.randrange(0, 30))]
        return {"mod": MOD, "fn": "d2i", "digits": [hx(d) for d in ds], "n": n}
    a = rng.getrandbits(rng.choice([1, 100, 3000, 20000, 50000]))
    b = rng.getrandbits(rng.choice([1, 100, 3000, 10000])) | 1
    return {"mod": MOD, "fn": "dmp", "a": hx(a), "b": hx(b)}


def from_cstring(data, base):
    """`PyLong_FromString` through ctypes; returns the value and bytes consumed."""
    buf = ctypes.create_string_buffer(data)
    end = ctypes.c_void_p(0)
    fn = ctypes.PYFUNCTYPE(ctypes.py_object, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int)(
        ("PyLong_FromString", ctypes.pythonapi))
    start = ctypes.addressof(buf)
    try:
        r = {"ok": hx(fn(start, ctypes.addressof(end), base))}
    except Exception as e:
        r = {"exc": type(e).__name__, "msg": str(e)}
    return r, None if end.value is None else end.value - start


def consumer(w, limit, need_hi):
    """The body of `consumer`, _pylong.py:706-720 (dead code under `if 0`)."""
    seen = set()
    need = set()
    def inner(w):
        if w <= limit:
            return
        if w in seen:
            return
        seen.add(w)
        lo = w >> 1
        hi = w - lo
        need.add(hi if need_hi else lo)
        inner(lo)
        inner(hi)
    inner(w)
    return sorted(need)


def with_traps(c, thunk):
    """Run `thunk` with `_unbounded_dec_context` holding the case's `Rounded` and
    `InvalidOperation` traps, as if the importing thread's context had them."""
    import decimal
    ctx = _pylong._unbounded_dec_context
    old = (ctx.traps[decimal.Rounded], ctx.traps[decimal.InvalidOperation])
    ctx.traps[decimal.Rounded] = c["trap_rounded"]
    ctx.traps[decimal.InvalidOperation] = c["trap_invalid"]
    try:
        return thunk()
    finally:
        ctx.traps[decimal.Rounded], ctx.traps[decimal.InvalidOperation] = old


class _FakeLen(str):
    """A str whose __len__ (called as s.__len__() at :353) reports `n`."""
    def __new__(cls, n):
        o = super().__new__(cls, "")
        o.n = n
        return o

    def __len__(self):
        return self.n


class _W(Exception):
    pass


def dsi_w(n):
    """`w` of _pylong.py:353-363 for a length `n`, read off the first `compute_powers`
    call (:366), or the ValueError of :361-363."""
    real = _pylong.compute_powers
    def grab(w, *a, **k):
        raise _W(w)
    _pylong.compute_powers = grab
    try:
        _pylong._dec_str_to_int_inner(_FakeLen(n))
    except _W as e:
        return e.args[0]
    finally:
        _pylong.compute_powers = real
    raise AssertionError("compute_powers not reached")


def run_python(c):
    fn = c["fn"]
    sys.set_int_max_str_digits(c.get("lim", 0))
    v = int(c["v"], 16) if "v" in c else None
    if fn == "str":
        return py_result(lambda: str(v))
    if fn == "fmtbin":
        spec = {2: "b", 8: "o", 16: "x"}[c["base"]]
        if c["alt"]:
            return py_result(lambda: {2: bin, 8: oct, 16: hex}[c["base"]](v))
        return py_result(lambda: format(v, spec))
    if fn == "fmt":
        spec = {2: bin, 8: oct, 16: hex, 10: repr}[c["base"]]
        return py_result(lambda: spec(v))
    if fn == "fmtw":
        ch = {2: "b", 8: "o", 16: "x", 10: "d"}[c["base"]]
        alt = "#" if c["alt"] else ""
        via = c["via"]
        if via == "format" or (ch == "b"):
            return py_result(lambda: format(v, alt + ch))
        if via == "percent":
            return py_result(lambda: ("%" + alt + ch) % v)
        return py_result(lambda: (("%" + alt + ch).encode() % v).decode())
    if fn == "intstr":
        s = "".join(map(chr, c["u"]))
        return py_result(lambda: hx(int(s, c["base"])))
    if fn == "intbytes":
        s = bytes(c["u"])
        return py_result(lambda: hx(int(s, c["base"])))
    if fn == "intcstr":
        r, consumed = from_cstring(bytes(c["u"]), c["base"])
        return {"ok": [r, consumed]}
    if fn == "cp":
        d = _pylong.compute_powers(c["w"], c["b"], c["more"], need_hi=c["hi"])
        return {"ok": [[k, hx(d[k])] for k in sorted(d)]}
    if fn == "consumer":
        return {"ok": consumer(c["w"], c["more"], c["hi"])}
    if fn == "cps":
        return run_shown(c)
    if fn == "itdsb":
        return py_result(lambda: _pylong.int_to_decimal_string(v))
    if fn == "guess":
        return {"ok": hx(digit_guess(int(c["w"], 16)))}
    if fn == "idm":
        return py_result(lambda: [hx(x) for x in _pylong.int_divmod(int(c["a"], 16), int(c["b"], 16))])
    if fn == "itd":
        sys.set_int_max_str_digits(0)
        def itd():
            t = _pylong.int_to_decimal(v).as_tuple()
            return [t.sign, hx(int("".join(map(str, t.digits)))), t.exponent]
        return py_result(itd)
    if fn == "itds":
        return py_result(lambda: _pylong.int_to_decimal_string(v))
    if fn == "sti":
        s = "".join(map(chr, c["u"]))
        return py_result(lambda: hx(_pylong._str_to_int_inner(s)))
    if fn == "dsi":
        s = "".join(map(chr, c["u"]))
        def dsi():
            before = dict(_pylong._spread)
            r = with_traps(c, lambda: _pylong._dec_str_to_int_inner(s, GUARD=c["guard"]))
            delta = {k: _pylong._spread[k] - before.get(k, 0) for k in _pylong._spread}
            return {"v": hx(r), "spread": [[k, delta[k]] for k in sorted(delta) if delta[k]]}
        return py_result(dsi)
    if fn == "dsiw":
        return py_result(lambda: hx(dsi_w(c["len"])))
    if fn in ("ifs", "s2i"):
        assert c["cdec"] == CDEC
        s = "".join(map(chr, c["u"]))
        f = _pylong.int_from_string if fn == "ifs" else _pylong.str_to_int
        return py_result(lambda: hx(with_traps(c, lambda: f(s))))
    if fn == "div2":
        q, r = _pylong._div2n1n(int(c["a"], 16), int(c["b"], 16), c["n"])
        return {"ok": [hx(q), hx(r)]}
    if fn == "div3":
        q, r = _pylong._div3n2n(*(int(c[k], 16) for k in ("a12", "a3", "b", "b1", "b2")), c["n"])
        return {"ok": [hx(q), hx(r)]}
    if fn == "i2d":
        return {"ok": [hx(d) for d in _pylong._int2digits(int(c["a"], 16), c["n"])]}
    if fn == "d2i":
        return {"ok": hx(_pylong._digits2int([int(d, 16) for d in c["digits"]], c["n"]))}
    if fn == "dmp":
        q, r = _pylong._divmod_pos(int(c["a"], 16), int(c["b"], 16))
        return {"ok": [hx(q), hx(r)]}
    raise ValueError(fn)
