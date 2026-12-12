"""Differential test: Lean model of _pydecimal's sqrt, exp, ln, log10, ** (two and three
arguments, __rpow__, Context.power), _ln_exp_bound, _log10_exp_bound and _power_exact vs the
running CPython.

Usage: python3 difftest/decimal_pow_diff.py [--cases N] [--seed S]

Cases with "impl": "c" run the same call on the C twin `_decimal` and compare it with the
_pydecimal model (set PYTHONPATH to a `_decimal` build when the interpreter lacks one). For
`power`/`pow`/`rpow` the C cases are only those whose result does not come from the
inexact `exp(y*log(x))` path: libmpdec documents its power as "almost always correctly rounded"
and differs there by one unit (recorded as a twin difference, not compared here).
Every case starts from a new `_log10_digits` cache. Each Python call has a time bound
(CASE_SECONDS); a case that exceeds it is reported as a `CaseTimeout` mismatch, never skipped.
"""

import random
import signal
import sys

sys.path.insert(0, __import__("os").path.dirname(__file__))
import common
import decimal_diff as D
from decimal_diff import P, C

INIT_DIGITS = "23025850929940456840179914546843642076011014886"

UNARY = ("sqrt", "exp", "ln", "log10")
CASE_SECONDS = 20


class CaseTimeout(Exception):
    pass


def _on_alarm(signum, frame):
    raise CaseTimeout(f"case exceeded {CASE_SECONDS} s")


def bounded(thunk):
    """`common.py_result(thunk)` with a per-case time bound."""
    old = signal.signal(signal.SIGALRM, _on_alarm)
    signal.alarm(CASE_SECONDS)
    try:
        return common.py_result(thunk)
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)


def gen_coeff(rng):
    k = rng.random()
    if k < 0.03:
        return "1" + "0" * rng.choice([4299, 4300, 4301])
    if k < 0.25:
        return rng.choice(["1", "2", "3", "4", "5", "8", "9", "10", "16", "25", "27", "32", "49",
                           "64", "81", "100", "125", "128", "225", "243", "256", "625", "1024",
                           "3125", "4096", "15625", "65536", "390625", "1000", "10000", "11",
                           "99", "999", "1001", "2401", "6561", "1048576", "9765625"])
    nd = rng.choice([1, 1, 2, 3, 4, 6, 9, 15, 20, 30])
    return str(rng.randrange(1, 10 ** nd))


def gen_val(rng, kind="x"):
    r = rng.random()
    if r < 0.06:
        return ["I", rng.random() < 0.5]
    if r < 0.10:
        return ["N", rng.random() < 0.5, rng.random() < 0.5, rng.choice(["0", "7", "123"])]
    if r < 0.16:
        return ["F", rng.random() < 0.5, "0", rng.choice([0, -3, 4, -1, 7])]
    if r < 0.24:
        # one, written with trailing zeros
        k = rng.choice([0, 0, 1, 2, 5])
        return ["F", rng.random() < 0.2, "1" + "0" * k, -k]
    neg = rng.random() < (0.15 if kind == "x" else 0.35)
    c = gen_coeff(rng)
    if kind == "y":
        e = rng.choice([0, 0, 0, -1, -1, -2, -3, 1, 2, -5, rng.randint(-12, 12), 6, 9, 20, -20])
    else:
        e = rng.choice([0, 0, -1, -2, -3, 1, 2, 3, -6, 6, rng.randint(-40, 40), -30, 30,
                        rng.randint(-1200, 1200), 999, -999, 999999, -999999])
    return ["F", neg, c, e]


def gen_ctx(rng):
    c = D.gen_ctx(rng)
    c["prec"] = rng.choice([1, 2, 3, 5, 9, 9, 16, 28, 30])
    if rng.random() < 0.7:
        c["traps"] = [t for t in c["traps"] if t in ("InvalidOperation", "DivisionByZero", "Overflow")]
    return c


def gen_arg(rng, kind):
    r = rng.random()
    if r < 0.85:
        return ["dec", gen_val(rng, kind)]
    if r < 0.95:
        return ["int", str(rng.choice([0, 1, -1, 2, 3, -2, 10, 100, 7, 10 ** 20]))]
    return rng.choice([["other"], ["tuple", ["i"]], ["other", "r"]])


def exact_power_pair(rng):
    """x, y with x**y often exactly representable (the _power_exact branches)."""
    base = rng.choice([2, 3, 4, 5, 8, 16, 25, 32, 125, 9, 27, 49, 64, 81, 6, 12, 1])
    k = rng.choice([1, 2, 3, 4, 5])
    xc = base ** k
    xe = rng.choice([0, 0, -k, k, -2 * k, 2 * k, -1, 1])
    num = rng.choice([1, 2, 3, 5, 7, 10, 15, 25, 30])
    den = rng.choice([1, 2, 4, 5, 10, 20, 25, 100])
    yv = num * 10 ** 4 // den
    yc, ye = str(yv), -4
    if rng.random() < 0.5:
        yc = yc.rstrip("0") or "0"
        ye = -4 + (len(str(yv)) - len(yc))
    return (["F", False, str(xc), xe], ["F", rng.random() < 0.35, yc, ye])


def gen_case(rng):
    impl = "c" if (C is not None and rng.random() < 0.3) else "py"
    ctx = gen_ctx(rng)
    r = rng.random()
    case = {"mod": "decimal", "fn": "pw", "impl": impl, "ctx": ctx, "m": None}
    if r < 0.40:
        case["op"] = rng.choice(UNARY)
        a = gen_arg(rng, "x")
        if a[0] == "dec" and a[1][0] == "F" and rng.random() < 0.3:
            # near 1, near 0 and huge arguments: the crude branches of exp, the bounds
            a = ["dec", ["F", rng.random() < 0.5, gen_coeff(rng), rng.choice([-40, -31, -30, -29, -10, 8, 9, 10, 11])]]
        case["a"], case["b"] = a, ["dec", ["F", False, "0", 0]]
    elif r < 0.75:
        case["op"] = rng.choice(["power", "power", "pow", "rpow"])
        if rng.random() < 0.45:
            x, y = exact_power_pair(rng)
            case["a"], case["b"] = ["dec", x], ["dec", y]
        else:
            case["a"], case["b"] = gen_arg(rng, "x"), gen_arg(rng, "y")
        if case["op"] in ("pow", "rpow") and case["a"][0] != "dec":
            case["a"] = ["dec", gen_val(rng, "x")]
    elif r < 0.85:
        case["op"] = rng.choice(["power", "pow", "rpow"])
        ints = lambda: ["dec", ["F", rng.random() < 0.3, str(rng.choice([0, 1, 2, 3, 7, 10, 12, 99, 123456789, 10 ** 30 + 7])),
                                rng.choice([0, 0, 0, -1, -2, 1, 2])]]
        case["a"] = ints() if rng.random() < 0.85 else gen_arg(rng, "x")
        case["b"] = ints() if rng.random() < 0.85 else gen_arg(rng, "y")
        case["m"] = ints() if rng.random() < 0.85 else gen_arg(rng, "y")
        if case["op"] in ("pow", "rpow") and case["a"][0] != "dec":
            case["a"] = ["dec", gen_val(rng, "x")]
    else:
        case["impl"] = "py"
        op = rng.choice(["lnb", "l10b", "pex", "pex"])
        case["op"] = op
        if op == "pex":
            x, y = exact_power_pair(rng)
            if rng.random() < 0.3:
                x = ["F", False, gen_coeff(rng), rng.randint(-10, 10)]
            # Working range: x != 1, in any spelling (1, 1.0, 1.00, ...). __pow__ handles 1**y
            # before it calls _power_exact (`if self == _One`, _pydecimal.py:2427-2430); a direct call with
            # x == 1 normalises to xc == 1, xe == 0 and `while xe % 10 == 0` (:2179) never ends.
            # Seed 13 generated 1.00 ** -0.75 and hung; only "1" at exponent 0 was excluded.
            if x[2].rstrip("0") == "1" and x[3] + (len(x[2]) - 1) == 0:
                x[3] += 1
            if y[2] in ("0", "") or set(y[2]) == {"0"}:
                y[2] = "3"
            case["a"], case["b"] = ["dec", x], ["dec", y]
            case["p"] = rng.choice([1, 2, 3, 5, 10, 17, 29, 31])
        else:
            c = gen_coeff(rng)
            e = rng.choice([1 - len(c), -len(c), rng.randint(-40, 40), -len(c) - 1, 2 - len(c)])
            if c.rstrip("0") == "1" and e == 1 - len(c):
                e -= 1
            case["a"], case["b"] = ["dec", ["F", False, c, e]], ["dec", ["F", False, "0", 0]]
    if case["impl"] == "c":
        vals = [case[k][1] for k in ("a", "b", "m") if case.get(k) and case[k][0] == "dec"]
        if not all(D.in_c_limits(v) for v in vals):
            case["impl"] = "py"
        elif any(v[0] == "F" and len(v[2]) > 4300 for v in vals):
            case["impl"] = "py"
        elif any(case[k] == ["other", "r"] for k in ("a", "b", "m") if case.get(k)):
            # _decimal does not format the operand into its TypeError (a known twin difference)
            case["impl"] = "py"
    return case


def exp_tiny_negative(case):
    """exp(x) for -10**(-prec-1) > x < 0 with Emin = 0: _pydecimal rounds 0.99...9 (prec+1 nines)
    through _fix, whose adjusted exponent -1 < Emin flags Subnormal and Underflow on the result 1;
    _decimal does not (bugs/decimal-exp-tiny-subnormal-twin.yaml). Not compared on the C twin."""
    a = case["a"]
    if case["op"] != "exp" or a[0] != "dec" or a[1][0] != "F" or not a[1][1] or set(a[1][2]) == {"0"}:
        return False
    return case["ctx"]["emin"] >= 0 and len(a[1][2]) + a[1][3] - 1 < -case["ctx"]["prec"] - 1


def c_comparable(case):
    """Power cases the C twin is compared on: no inexact exp(y*log(x)) result."""
    if exp_tiny_negative(case):
        return False
    if case["op"] not in ("power", "pow", "rpow") or case["m"] is not None:
        return True
    a, b = case["a"], case["b"]
    if case["op"] == "rpow":
        a, b = b, a
    vals = [v[1] if v[0] == "dec" else ["F", int(v[1]) < 0, str(abs(int(v[1]))), 0] if v[0] == "int" else None
            for v in (a, b)]
    if None in vals:
        return True
    x, y = vals
    if x[0] != "F" or y[0] != "F":
        return True
    if set(x[2]) == {"0"} or set(y[2]) == {"0"}:
        return True
    return False


def run_python(case):
    impl = case["impl"]
    if impl == "c" and not c_comparable(case):
        impl = "py"
    M = P if impl == "py" else C

    def thunk():
        P._log10_digits.__self__.digits = INIT_DIGITS
        ctx = D.make_ctx(M, case["ctx"])
        op = case["op"]
        if op in ("lnb", "l10b", "pex"):
            sys.set_int_max_str_digits(0)
            a = D.build(P, case["a"][1])
            sys.set_int_max_str_digits(4300)
            if op == "lnb":
                return [a._ln_exp_bound(), []]
            if op == "l10b":
                return [a._log10_exp_bound(), []]
            r = a._power_exact(D.build(P, case["b"][1]), case["p"])
            return [None if r is None else D.enc_dec(r), []]
        # building a >4300-digit operand from its tuple goes through int(): lift the limit there
        sys.set_int_max_str_digits(0)
        try:
            a = D.build_arg(M, case["a"])
            b = D.build_arg(M, case["b"])
            m = None if case["m"] is None else D.build_arg(M, case["m"])
        finally:
            sys.set_int_max_str_digits(4300)
        if op in UNARY:
            r = getattr(ctx, op)(a)
        elif op == "power":
            r = ctx.power(a, b, m)
        else:
            with M.localcontext(ctx) as cx:
                r = (a.__pow__(b, m) if op == "pow" else a.__rpow__(b, m))
                ctx = cx
        flags = sorted(s for s in D.SIGNALS if ctx.flags[getattr(M, s)])
        return [D.enc_val(M, r), flags]

    res = bounded(thunk)
    if M is C and "exc" in res and res["msg"].startswith("[<class 'decimal."):
        # _decimal's trap message is the signal list, never the explanation _pydecimal passes:
        # the twins are compared on the exception class, the message against _pydecimal.
        py = run_python(dict(case, impl="py"))
        if py.get("exc") == res["exc"]:
            return py
    return res


def run_case(case):
    return run_python(case)


if __name__ == "__main__":
    sys.set_int_max_str_digits(4300)
    common.main(gen_case, run_case, default_cases=20000)
