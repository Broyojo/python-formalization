"""Cases of Lib/email on actual values, see corelibs_values.py"""

import io
from email import _policybase, contentmanager, generator, policy
from email.mime import audio, image

from valueslib import Obj, mutate, word

MARKS = [b"FORM", b"AIFF", b"AIFC", b".snd", b"RIFF", b"WAVE", b"fmt ", b"WEBP", b"JFIF", b"Exif", b"\xff\xd8\xff\xdb", b"\x89PNG\r\n\x1a\n", b"GIF87a", b"GIF89a", b"MM", b"II", b"\x01\xda", b"P1\n", b"P4 ", b"P2\t", b"P5\r", b"P3\n", b"P6 ", b"P1", b"\x59\xa6\x6a\x95", b"#define ", b"BM", b"\x76\x2f\x31\x01"]
WHOLE = [b"FORM\0\0\0\x01AIFF", b"FORM\0\0\0\x01AIFC", b"RIFF\0\0\0\x01WAVEfmt ", b"RIFF\0\0\0\x01WEBP", b"\xff\xd8\xff\xe0\0\x10JFIF", b"\xff\xd8\xff\xe1\0\x10Exif"]


def data(marks):
    def gen(rng):
        junk = lambda n: bytes(rng.choice(b"\0\x01 PIMFO\n16\xff") for _ in range(n))
        k = rng.random()
        if k < .4:
            t = rng.choice(marks) + junk(rng.randrange(4))
        elif k < .7:
            t = junk(rng.choice([0, 0, 4, 6, 8, rng.randrange(10)])) + rng.choice(marks) + junk(rng.randrange(4)) + rng.choice(MARKS)
        else:
            t = rng.choice(MARKS + WHOLE) + junk(rng.choice([0, 4, rng.randrange(6)])) + rng.choice(MARKS)
        if rng.random() < .3:
            i = rng.randrange(len(t) + 1)
            t = t[:i] + rng.choice([b"", junk(1)]) + t[i + 1:]
        return (t,)
    return gen


OF = {"_aiff": WHOLE[:2], "_au": [b".snd"], "_wav": WHOLE[2:3], "_jpeg": WHOLE[4:] + [b"\xff\xd8\xff\xdb"], "_png": [MARKS[11]], "_gif": MARKS[12:14], "_tiff": MARKS[14:16], "_rgb": [b"\x01\xda"], "_pbm": [b"P1\n", b"P4 ", b"P1\r"], "_pgm": [b"P2\t", b"P5\r", b"P2 "], "_ppm": [b"P3\n", b"P6 "],
      "_rast": [MARKS[24]], "_xbm": [b"#define "], "_bmp": [b"BM"], "_webp": WHOLE[3:4], "_exr": [MARKS[27]]}
FNS = {n: (data(m), getattr(audio if n in ("_aiff", "_au", "_wav") else image, n)) for n, m in OF.items()}


NAMES = ["Subject", "To", "X-a", "a b", "a:b", "", "A\n", "A\n\n", "A\r\n", "\n", "é", "~", "!", "\x7f", "A ", " A", "a\tb"]
VALUES = ["", " ", " v", "v ", "\tv", "a:b", "é", "\udcff", "\x0b", "\x85", "\u2028", "v w"]
ENDS = ["", "\n", "\r\n", "\r", "\n\r", "\r\r\n", " \n", "\n\n"]


def name(rng):
    n = mutate(rng, rng.choice(NAMES), "aZ0 :;!~\n\r\x1f\x7f\x80", .3)
    return n, repr(n)


def lines(rng):
    first = rng.choice(NAMES) + rng.choice([":", ":", ":", "::", ""]) + rng.choice(VALUES) + rng.choice(ENDS)
    return ([first] * (rng.random() < .97) + [rng.choice([" ", "\t", ""]) + rng.choice(VALUES) + rng.choice(ENDS) for _ in range(rng.choice([0, 0, 1, 2]))],)


def broken(rng):
    return "".join(rng.choice(VALUES + ["\n", "\r", "\r\n", "\n\r", "a"]) for _ in range(rng.randrange(8)))


def fetch(n, v):
    p = policy.EmailPolicy(header_factory=lambda n, v: (n, v))
    r = p.header_fetch_parse(n, v.real if isinstance(v, Obj) else v)
    assert not isinstance(v, Obj) or r is v.real
    return v if isinstance(v, Obj) else r


class Named:
    name = None


def write(nl, before, t):
    g = generator.Generator(io.StringIO(newline=""))
    g._NL = nl
    g.write(before)
    g._write_lines(t)
    return g._fp.getvalue()


FNS |= {
    "validate_header_name": (name, lambda n, _: _policybase.validate_header_name(n)),
    "Compat32.header_source_parse": (lines, _policybase.compat32.header_source_parse),
    "EmailPolicy.header_source_parse": (lines, policy.default.header_source_parse),
    "EmailPolicy.header_fetch_parse": (lambda rng: (rng.choice(NAMES), broken(rng) if rng.random() < .9 else Obj("Named", {"name": rng.choice([None, "To"])}, Named())), fetch),
    "Generator._write_lines": (lambda rng: (rng.choice(["\n", "\r\n", "", "x"]), word(rng, "a\n", 2), broken(rng)), write),
}


NAME = ["A", "B", "object", "A.B", "m", "m.A", "m.B", ""]


def classes(rng):
    """Classes with their names, one above the other; each is (number, module, qualname, name), and the last is object."""
    out = []
    for i in range(rng.randrange(1, 4)):
        out.append((i + 1, rng.choice(["", "m", "m", "n.o"]), rng.choice(NAME), rng.choice(NAME)))
    out.append((0, "builtins", "object", "object"))
    texts = [t for _, m, q, n in out for t in (f"{m}.{q}", q, n)] + ["builtins.object", "zz"]
    keys = list(dict.fromkeys(rng.choice([rng.randrange(5), rng.choice(texts), rng.choice(texts), None]) for _ in range(rng.choice([0, 1, 1, 2, 4]))))
    return [(k, i) for i, k in enumerate(keys)], out


def find(reg, mro):
    made, base = {0: object}, object
    for i, m, q, n in reversed(mro[:-1]):
        made[i] = base = type(n, (base,), {"__module__": m})
        made[i].__qualname__ = q
    c = contentmanager.ContentManager()
    for k, h in reg:
        c.add_set_handler(made.get(k, k) if isinstance(k, int) else k, h)
    obj = made[1]()
    assert [made[x[0]] for x in mro] == list(type(obj).__mro__)
    return c._find_set_handler(None, obj)


FNS |= {
    "ContentManager._find_set_handler": (classes, find),
    "_append_doc": (lambda rng: (word(rng, "a+ \n\n\r", 6), word(rng, "a+ \n\r", 6)), _policybase._append_doc),
}
