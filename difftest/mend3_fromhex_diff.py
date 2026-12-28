"""float.fromhex on str, the bits of the result (the sign of a NaN included) or the exception.

    python3 difftest/mend3_fromhex_diff.py --cases 25000 --seed 1

Digits around the rounding places of normal and subnormal numbers, ties, exponents at the ends of long and of the range of
float, words, and text before, inside and after the number.
"""

import struct

import common
from binary64_diff import hex_string

SPACES = ["", " ", "\t\n", "\x0b\x0c\r ", "\x1c", "\x85", "\u2003"]


def digits(rng, n):
    return "".join(rng.choice("0011788889fFeE" if rng.random() < 0.7 else "0123456789abcdefABCDEF") for _ in range(n))


def tie(rng):
    """A number whose bits end at the rounding place, at a half, or next to it."""
    bits = rng.choice([53, 53, 53, 54, 1, 2, 10, 52])
    m = rng.getrandbits(bits - 1) | 1 << bits - 1
    if rng.random() < 0.3:
        m = (1 << bits) - 1
    low = rng.choice([0, 1, 2, 3, 4, 7, 30])
    tail = rng.choice([0, 1 << low >> 1, (1 << low >> 1) + 1, max((1 << low >> 1) - 1, 0), (1 << low) - 1])
    n = m << low | tail
    top = rng.choice([1, 100, 1023, 1024, 1024, 1025, -1021, -1022, -1030, -1073, -1074, -1075, -1076])
    text, e = f"{n:x}", top - n.bit_length()
    if rng.random() < 0.6:
        k = rng.randint(0, len(text))
        text, e = text[:k] + "." + text[k:], e + 4 * (len(text) - k)
    z = "0" * rng.choice([0, 0, 1, 9])
    return f"{rng.choice(['0x', '0X', ''])}{z}{text}{'0' * rng.choice([0, 0, 3]) if '.' in text else ''}{rng.choice('pP')}{e}"


def number(rng):
    s = rng.choice(["0x", "0X", "", "0x0x"] if rng.random() < 0.1 else ["0x", ""]) + digits(rng, rng.choice([0, 1, 2, 13, 14, 15, 30]))
    if rng.random() < 0.6:
        s += "." + digits(rng, rng.choice([0, 1, 12, 13, 14, 15, 30]))
    if rng.random() < 0.6:
        big = 2**rng.choice([62, 63, 64, 70]) + rng.randint(-3, 3)
        s += rng.choice("pP") + rng.choice(["", "+", "-"]) + str(rng.choice([rng.randint(0, 1200), rng.randint(960, 1100), big]))
    return s


def word(rng):
    s = rng.choice(["inf", "infinity", "nan", "infinit", "infinityx", "nano", "in", "infinf"])
    return "".join(rng.choice([c, c.upper()]) for c in s)


def text(rng):
    r = rng.random()
    s = tie(rng) if r < 0.4 else number(rng) if r < 0.75 else word(rng) if r < 0.85 else hex_string(rng)
    if rng.random() < 0.4:
        s = rng.choice(["-", "+", "-", "+-", "- "]) + s
    if rng.random() < 0.3:
        s = rng.choice(SPACES) + s + rng.choice(SPACES)
    if rng.random() < 0.15:
        s += rng.choice(["x", "p", "p+", ".", "g", "\0", " 1", "_", "\u0661", "\U0001d7ce", "p1.", " \0"])
    return s


def gen(rng):
    return {"mod": "binary64", "fn": "f_fromhex_bits", "b": list(text(rng).encode())}


def run_python(c):
    s = bytes(c["b"]).decode()
    return common.py_result(lambda: struct.unpack("<Q", struct.pack("<d", float.fromhex(s)))[0])


if __name__ == "__main__":
    common.main(gen, run_python)
