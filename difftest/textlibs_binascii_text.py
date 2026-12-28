"""Differential test of the uu, hex and quoted-printable functions of binascii against CPython.

Usage: python3 difftest/textlibs_binascii_text.py [--cases N] [--seed S]

Each case calls the real function with real arguments: bytes, bytearray, memoryview, str, objects without a
buffer or with one that raises, flags whose __bool__ raises, separators of every kind. The model gives the
result of the mirrored body, and for uu and hex also that of the law, which must be the same. For quoted-printable
the grammar and the rows of the laws (BinasciiSpecQp.lean, BinasciiSpecQpEnc.lean) are written out here and
compared with CPython too.
"""

import binascii
import re

import common


class Boom:
    def __init__(self, cls, msg):
        self.x = {"TypeError": TypeError, "ValueError": ValueError, "OverflowError": OverflowError}[cls](msg)

    def __bool__(self):
        raise self.x

    def __index__(self):
        raise self.x

    def __len__(self):
        raise self.x


class BF:
    def __init__(self, x):
        self.x = x

    def __buffer__(self, flags):
        raise {"TypeError": TypeError, "ValueError": ValueError}[self.x[0]](self.x[1])


def long_name(r):
    """A class name of 99, 100, 101 or 300 characters or bytes, ASCII and not: messages keep 100 bytes of it."""
    n = r.choice([99, 100, 101, 300])
    k = r.random()
    if k < 0.4:
        return "".join(r.choice("abcXYZ_") for _ in range(n))
    if k < 0.7:
        return "a" * r.randrange(4) + r.choice(["\u00e9", "\u4e2d", "\U00020000"]) * n
    return "a" * (n - r.randrange(1, 4)) + r.choice(["\u00e9", "\u4e2d", "\U00020000"]) + "b" * r.randrange(3)


def named(base, name):
    return type(name, (base,), {})


class SubStr(str):
    def __len__(self):
        return self.n


class SubBytes(bytes):
    def __len__(self):
        return self.n


def data(d):
    if "b" in d:
        return {"b": bytes, "a": bytearray, "m": lambda x: memoryview(bytes(x))}[d.get("as", "b")](d["b"])
    if "s" in d:
        return "".join(map(chr, d["s"]))
    if "rz" in d:
        return (named(BF, d["rz"][2]) if len(d["rz"]) > 2 else BF)(d["rz"])
    known = {"NoneType": None, "int": 3, "list": [1], "float": 1.5}
    return known[d["nb"]] if d["nb"] in known else named(object, d["nb"])()


def flag(f):
    if isinstance(f, dict):
        return Boom(*f["raise"])
    return f


def sep(s):
    if "s" in s:
        return "".join(map(chr, s["s"]))
    if "b" in s:
        return bytes(s["b"])
    if "len" in s:
        return [0] * s["len"]
    if "sub" in s:
        x = SubStr("".join(map(chr, s["v"]))) if s["sub"] else SubBytes(s["v"])
        x.n = s["n"]
        return x
    if s["raise"][1].startswith("object of type"):
        return {"int": 5, "NoneType": None}[s["raise"][1].split("'")[1]]
    return Boom(*s["raise"])


PIECE = re.compile(rb"=[0-9A-Fa-f]{2}|==|=\n|=\r[^\n]*\n|=\r[^\n]*\Z|=\Z|=|[^=]", re.S)


def qp_decoded(s, header):
    out = b""
    for m in PIECE.finditer(s):
        p = m.group()
        if p[:1] != b"=":
            out += b" " if header and p == b"_" else p
        elif p in (b"=", b"=="):
            out += b"" if p == b"=" and m.end() == len(s) else b"="
        elif p[1:2] not in b"\r\n":
            out += bytes.fromhex(p[1:].decode())
    return out


def qp_items(o, fin, prot, body):
    quotetabs, istext, header = o
    items = []
    for i, c in enumerate(body):
        nx = body[i + 1] if i + 1 < len(body) else fin
        code = b"=%02X" % c
        if (c > 126 or c == 61 or (c < 32 and c not in (9, 10, 13)) or (c == 95 and header)
                or (c in (9, 32) and (quotetabs or nx is None)) or (c in (10, 13) and not istext)
                or (c == 46 and i == 0 and nx in (None, 10, 13, 0))):
            items.append((code, 3, False))
        elif prot and i + 1 == len(body) and (c == 9 or (c == 32 and not header)):
            items.append((code, 1, nx == 10))
        else:
            items.append((b"_" if header and c == 32 else bytes([c]), 1, nx in (None, 10)))
    return items


def qp_rows(items, soft):
    rows, width = [], None
    for text, w, stays in items:
        if rows and (width + w < 76 or stays):
            rows[-1] += text
            width += w
        else:
            rows.append(text)
            width = w
    return soft.join(rows)


def qp_encoded(d, o):
    first = d.find(b"\n")
    eol = b"\r\n" if first > 0 and d[first - 1] == 13 else b"\n"
    if not o[1]:
        return qp_rows(qp_items(o, None, False, d), b"=" + eol)
    out, i = b"", 0
    while (j := d.find(b"\n", i)) >= 0:
        cr = j > i and d[j - 1] == 13
        out += qp_rows(qp_items(o, 13 if cr else 10, True, d[i:j - 1 if cr else j]), b"=" + eol) + eol
        i = j + 1
    return out + qp_rows(qp_items(o, None, False, d[i:]), b"=" + eol)


def gen_data(r, b, text=False):
    k = r.random()
    if k < 0.86:
        return {"b": b, "as": r.choice("bbbam")}
    if k < 0.94:
        s = list(b)
        if not text or r.random() < 0.2:
            s.insert(r.randrange(len(s) + 1), r.choice([128, 255, 0x100, 0x1F600]))
        else:
            s = [c & 127 for c in s]
        return {"s": s}
    if k < 0.97:
        return {"nb": long_name(r) if r.random() < 0.6 else r.choice(["NoneType", "int", "list", "float"])}
    return {"rz": [r.choice(["TypeError", "ValueError"]), "boom"] + ([long_name(r)] if r.random() < 0.6 else [])}


def gen_flag(r):
    return {"raise": [r.choice(["TypeError", "ValueError"]), "flag"]} if r.random() < 0.03 else r.random() < 0.5


def uu_line(r):
    n = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 10, 44, 45, 46, 63])
    m = max((4 * n + 2) // 3 + r.choice([0, 0, 0, 1, 2, -1, -2, -5]), 0)
    chars = [r.randrange(32, 97) for _ in range(m)]
    tail = [r.choice([32, 96, 10, 13]) for _ in range(r.choice([0, 0, 1, 1, 2, 4]))]
    for _ in range(r.choice([0, 0, 0, 1, 2])):
        s = r.choice([chars, tail])
        s.insert(r.randrange(len(s) + 1), r.choice([10, 13, 0, 9, 31, 32, 96, 97, 127, 128, 255, 65]))
    return [r.choice([32 + n, 32 + n, 32 + n, 96 if n == 0 else 32 + n, r.randrange(256)])] + chars + tail


def qp_text(r):
    out = []
    for _ in range(r.choice([0, 1, 2, 3, 5, 8, 12, 20])):
        k = r.random()
        if k < 0.25:
            out += [r.choice([97, 98, 46, 32, 95])] * r.choice([1, 1, 2, 5, 24, 70, 71, 72, 73, 74, 75, 76, 77])
        elif k < 0.45:
            out += r.choice([[10], [13, 10], [13], [32, 10], [9, 10], [32, 13, 10], [13, 13, 10], [9, 13, 10], [10, 10]])
        elif k < 0.6:
            out += r.choice([[46], [46, 10], [10, 46, 13, 10], [46, 0], [32], [9], [95], [61], [32, 32, 10], [126], [127], [33]])
        else:
            out.append(r.choice([r.randrange(256), 61, 200, 65, 48, 57]))
    return out


def qp_code(r):
    out = []
    for _ in range(r.choice([0, 1, 2, 3, 5, 8])):
        out += r.choice([[61], [61, 61], [61, 10], [61, 13], [61, 13, 10], [61, 13, 65, 10], [61, 52, 49], [61, 65, 102], [61, 65],
                         [61, 71, 48], [61, 48, 71], [61, 122, 122], [95], [r.randrange(256)], [10], [13], [97, 98], [48],
                         [61, 255, 48], [61, 64, 48], [61, 47, 48], [61, 58, 48], [61, 96, 48], [61, 103, 48], [61, 48, 96]])
    return out


def gen_case(r):
    op = r.choice(["a2b_uu", "b2a_uu", "b2a_hex", "hexlify", "a2b_hex", "unhexlify", "a2b_qp", "a2b_qp", "b2a_qp", "b2a_qp", "b2a_qp"])
    c = {"mod": "textlibs", "fn": "binascii.law", "op": op}
    if op == "a2b_uu":
        c["d"] = gen_data(r, uu_line(r)[r.random() < 0.03 and 99 or 0:], True)
    elif op == "b2a_uu":
        c["d"] = gen_data(r, [r.choice([0, 255, r.randrange(256)]) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 44, 45, 46, 60, r.randrange(46)]))])
        c["f"] = gen_flag(r)
    elif op in ("b2a_hex", "hexlify"):
        c["d"] = gen_data(r, [r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 8, 13, 15, 16, 17, 33]))])
        c["sep"] = r.choice([None, {"s": [58]}, {"b": [45]}, {"b": [255]}, {"s": [233]}, {"s": [300]}, {"s": []}, {"b": []}, {"s": [58, 58]},
                             {"b": [1, 2]}, {"len": 0}, {"len": 1}, {"len": 2}, {"raise": ["ValueError", "len"]},
                             {"raise": ["TypeError", "object of type 'NoneType' has no len()"]},
                             {"raise": ["TypeError", "object of type 'int' has no len()"]}] + [{"b": [r.randrange(256)]}] * 14
                            + [{"sub": u, "v": [r.choice([0, 58, 255, 300 if u else 7]) for _ in range(r.choice([0, 1, 1, 2]))],
                                "n": r.choice([0, 1, 1, 1, 2])} for u in (True, False)])
        c["group"] = r.choice([1, 1, -1, 2, -2, 3, -3, 4, 5, -5, 0, 13, 16, -16, 2**63 - 1, -2**63, 2**63, -2**63 - 1, {"raise": ["ValueError", "idx"]}])
    elif op in ("a2b_hex", "unhexlify"):
        s = [r.choice(b"0123456789abcdefABCDEF") for _ in range(r.choice([0, 1, 2, 3, 4, 6, 8, 9]))]
        for _ in range(r.choice([0, 0, 1, 2, 3])):
            s.insert(r.randrange(len(s) + 1), r.choice([32, 10, 58, 47, 64, 71, 96, 103, 255, 0, 48]))
        c["d"] = gen_data(r, s, True)
        k = r.random()
        if k < 0.6:
            c["ig"] = {"b": r.choice([[], [32], [32, 10, 58], [48, 58], [255, 0, 103], list(range(256))]), "as": r.choice("bam")}
        elif k < 0.66:
            c["ig"] = r.choice([{"s": [32]}, {"nb": "NoneType"}, {"nb": "int"}, {"nb": long_name(r)}, {"rz": ["ValueError", "ig"]}])
    elif op == "a2b_qp":
        c["d"] = gen_data(r, qp_code(r) if r.random() < 0.8 else qp_text(r), True)
        c["f"] = gen_flag(r)
    else:
        c["d"] = gen_data(r, qp_text(r))
        c["q"], c["t"], c["h"] = gen_flag(r), gen_flag(r) if r.random() < 0.5 else True, gen_flag(r)
    return c


def run_python(c):
    op, d = c["op"], data(c["d"])

    def call():
        f = getattr(binascii, op)
        if op == "a2b_uu":
            x = f(d)
        elif op == "b2a_uu":
            x = f(d, backtick=flag(c["f"]))
        elif op in ("b2a_hex", "hexlify"):
            g = flag(c["group"])
            if c["sep"] is None:
                x = f(d, bytes_per_sep=g)
            else:
                x = f(d, sep(c["sep"]), g)
        elif op in ("a2b_hex", "unhexlify"):
            x = f(d, ignorechars=data(c["ig"])) if "ig" in c else f(d)
        elif op == "a2b_qp":
            x = f(d, flag(c["f"]))
            assert x == qp_decoded(d.encode() if isinstance(d, str) else bytes(d), c["f"]), "grammar"
        else:
            x = f(d, flag(c["q"]), flag(c["t"]), flag(c["h"]))
            assert x == qp_encoded(bytes(d), (c["q"], c["t"], c["h"])), "rows"
        assert type(x) is bytes
        return list(x)
    return common.py_result(call)


if __name__ == "__main__":
    common.main(gen_case, run_python)
