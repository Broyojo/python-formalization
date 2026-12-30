"""Differential test of Lib/multiprocessing/shared_memory.py: class ShareableList.

    python3 difftest/textlibs_mpshlist.py --cases 50000 --seed 1

A case is one call of ShareableList(), with a sequence or the name of a block, and calls of the methods of the list that comes out. After each call its outcome and all bytes of the block are compared.
SharedMemory is a stand-in on a bytearray: no shared memory is made. A block that is attached to was written by the class before, or has other bytes; then only the constructor is called.
"""

import collections
import enum
import multiprocessing.shared_memory as M
import struct
import sys

import common
import textlibs_cpprocess as C

SEEN = collections.Counter()


class Text(str):
    pass


class Raw(bytes):
    pass


class Num(int):
    pass


class Real(float):
    pass


class Color(enum.IntEnum):
    RED = 1


class Named(collections.namedtuple("Named", "a b")):
    pass


LONG = [type(n, (), {}) for n in ("L" * 99, "L" * 100, "L" * 101, "L" * 150, "é" * 60, "a" + "é" * 60, "€" * 80, "L" * 250, "a" + "😀" * 60)]
LONG_REAL = [type(n, (float,), {}) for n in ("R" * 150, "R" * 201, "é" * 120)]


class Falsy:
    """An object that counts as false"""
    __bool__ = lambda self: False


class Shm:
    """In place of SharedMemory: what is asked of it is kept."""
    asked, plan = None, None

    def __init__(self, name=None, create=False, size=0):
        assert create or size == 0
        Shm.asked = [C.val(name), size if create else None]
        p = Shm.plan
        if type(p) is not dict:
            raise p
        self.data = bytearray(size + p["more"]) if create else bytearray(p["bytes"])
        self.buf, self.name = memoryview(self.data), p["name"]


M.SharedMemory = Shm
FORMATS = ("q", "d", "xxxxxxx?", "xxxxxx?x")
EXC = [OSError("no space"), FileNotFoundError("gone"), ValueError("é"), KeyboardInterrupt("k")]


def exc(e):
    return ["exc", type(e).__name__, str(e)]


def got(x):
    """A value that comes out; a nan with all its bits"""
    return {"d": [{"m": "float"}, {"i": struct.unpack("Q", struct.pack("d", x))[0]}]} if type(x) is float else C.val(x)


def listed(x):
    """C.val() writes a list as a tuple; here the two are told apart."""
    return {"d": {"d": [C.val(y) for y in x]}} if type(x) is list else C.val(str.__str__(x) if isinstance(x, str) else x)


def plan(e):
    return [type(e).__name__, [c.__name__ for c in type(e).__mro__[1:-3]], str(e)] if type(e) is not KeyboardInterrupt else [type(e).__name__, [], str(e)]


def jval(x):
    for b in (bool, int, float, str, bytes, type(None), tuple):
        if type(x) is b:
            return {"v": C.val(x)}
        if isinstance(x, b):
            return {"v": C.val(tuple(x) if b is tuple else b.__str__(x) if b is str else b.__add__(x, b()) if b is not bytes else bytes(memoryview(x))), "sub": repr(type(x))}
    return {"v": {"o": 1}, "sub": repr(type(x))}


LETTERS = ["a", "b", "\0", "é", "€", "😀", "z", "0", "'", '"', "\n", "\x01"]
LENGTHS = [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 23, 24, 25, 40]


def text(r):
    n = r.choice(LENGTHS)
    c = r.choice([LETTERS, ["a"], ["a", "\0"], ["é"], ["€", "a"], ["x", "y"]])
    s = "".join(r.choice(c) for _ in range(n))
    return s + "\ud800" if r.random() < .03 else s


def item(r):
    k = r.random()
    if k < .3:
        return r.choice([0, 1, -1, 5, 255, 2 ** 31, 2 ** 63 - 1, -2 ** 63, r.randrange(-2 ** 63, 2 ** 63)])
    if k < .4:
        return r.choice([0.0, -0.0, 1.0, 2.5, float("nan"), float("inf"), -float("inf"), 1e300, 5e-324, 2.0 ** 53, r.random()])
    if k < .48:
        return r.random() < .5
    if k < .56:
        return None
    if k < .76:
        return text(r)
    if k < .94:
        return bytes(r.choice([0, 97, 98, 255, 195, 169]) for _ in range(r.choice(LENGTHS)))
    if k < .97:
        return r.choice([2 ** 63, -2 ** 63 - 1, 2 ** 70])
    return r.choice([Text("ab"), Raw(b"ab"), Num(3), Real(1.5), Color.RED, (1, 2), (), Named(1, 2), [1], {}, {1}, object(), bytearray(b"ab"), 1j, int])


def key(r, l):
    """A position; None stands for one where the class reads bytes that are no format of its own."""
    n = l._list_len
    k = r.random()
    p = r.randrange(-n, n) if n and k < .6 else r.choice([0, -1, n, n - 1, -n, -n - 1, n + 1, -2 * n - 1, -2 * n - 2, -2 * n, -3 * n - 5, 2 ** 63, -2 ** 64, 10 ** 30, True, False]) if k < .9 else \
        r.choice([1.0, -1.0, float("nan"), "0", None, (0,), b"0", slice(0, 1), slice(None), [0], {}, object(), r.choice(LONG)(), r.choice(LONG)(), r.choice([Real, *LONG_REAL])(r.choice([0.0, -0.0, 1.0, -1.0, 2.5, float("nan")]))])
    if type(p) in (int, bool) and -2 * n - 1 <= p < -n and l.shm.buf is not None:
        at = l._offset_packing_formats + (p + n + (n if p + n < 0 else 0)) * 8
        t = bytes(l.shm.buf[at:at + 8]).rstrip(b"\0")
        if t and t.decode("latin1") not in FORMATS and not (t[-1:] == b"s" and t[:-1].isdigit()):
            return None, None
    if isinstance(p, float):
        return p, [not p >= 0, type(p).__name__]
    return p, p + 0 if type(p) in (int, bool) else type(p).__name__


def layout(l):
    return [l._list_len, l._allocated_offsets, C.val(l.shm.name)]


def steps(r, l, calls, out):
    def step(name, f, *args):
        calls.append([name, *args])
        try:
            v = f()
        except BaseException as e:
            v = exc(e)
        SEEN[name, v[1] if type(v) is list and v and v[0] == "exc" else "ok"] += 1
        out.extend([v, None if l.shm.buf is None else list(l.shm.buf)])

    def pairs(f):
        return lambda: ["ok", f()]
    for _ in range(r.randrange(1, 9)):
        k = r.random()
        if k < .3:
            p, j = key(r, l)
            if j is not None:
                step("get", pairs(lambda: got(l[p])), j)
        elif k < .6:
            p, j = key(r, l)
            x = item(r)
            if j is not None:
                step("set", pairs(lambda: l.__setitem__(p, x)), j, jval(x))
                if type(p) in (int, bool) and p < -l._list_len:
                    return      # it can have written over the formats
        elif k < .63:
            step("len", pairs(lambda: len(l)))
        elif k < .69:
            step("repr", pairs(lambda: repr(l)), type(l).__name__)
        elif k < .73:
            step("format", pairs(lambda: l.format))
        elif k < .83:
            try:
                x = r.choice([*l]) if r.random() < .7 else item(r)
            except (IndexError, TypeError, ValueError):
                x = item(r)
            x = r.choice([x, x, x, float(x) if type(x) in (int, bool) and abs(x) < 2 ** 64 else x, int(x) if type(x) is float and x == x and abs(x) < 1e18 else x])
            if type(x) not in (int, float, bool, str, bytes, type(None), tuple):
                continue
            if r.random() < .5:
                step("count", pairs(lambda: l.count(x)), C.val(x))
            else:
                step("index", pairs(lambda: l.index(x)), C.val(x))
        elif k < .86:
            p = r.randrange(-l._list_len, l._list_len + 2)
            step("getfmt", pairs(lambda: l._get_packing_format(p)), p)
        elif k < .89:
            p, b = r.randrange(0, l._list_len + (2 if r.random() < .3 or not l._list_len else 0)), r.choice([b"ab\0\0", b"", b"\xc3\xa9\0", b"\xff\0", 5, None, True, b"\0a", "ab", "", "a\0", Text("ab"), bytearray(b"ab\0"), bytearray(b"\xff\0\0"), bytearray(b""), 2.5, (1,), [1], {}])
            step("getback", pairs(lambda: listed(l._get_back_transform(p)(b))), p, listed(b))
        elif k < .91:
            p, t, x = r.randrange(0, l._list_len + 2), r.choice([*FORMATS, "8s", "16s"]), item(r)
            step("setfmt", pairs(lambda: l._set_packing_format_and_transform(p, t, x)), p, t, jval(x))
            return      # the item is not of this format
        elif k < .93:
            x = item(r)
            step("code", lambda: l._extract_recreation_code(x), jval(x))
        elif k < .95:
            step("infos", lambda: [l._format_size_metainfo, l._format_packing_metainfo, l._format_back_transform_codes, l._offset_data_start, l._offset_packing_formats, l._offset_back_transform_codes])
        elif k < .98 and l.shm.buf is not None:
            def again():
                f, a = l.__reduce__()
                Shm.plan = {"bytes": bytes(l.shm.buf), "name": l.shm.name}
                assert f.args == () and [*f.keywords] == ["name"]
                try:
                    m = f(*a)
                except Exception as e:
                    return [exc(e), Shm.asked, [*a], f.func.__name__]
                return [["ok", [m._list_len, m._allocated_offsets]], Shm.asked, [*a], f.func.__name__]
            step("again", again, type(l).__name__)
        elif k > .985:
            l.shm.buf = None
            step("close", lambda: None)


class Ends:
    """A sequence whose first turn ends with an exception"""

    def __init__(self, l, e):
        self.l, self.e = l, e

    def __iter__(self):
        yield from self.l
        raise self.e


class Mine(M.ShareableList):
    pass


def gen_case(r):
    cls = Mine if r.random() < .1 else M.ShareableList
    name = r.choice(["psm_a", "it's", "é"])
    p = {"name": name, "more": r.choice([0, 0, 0, 8, 100]), "bytes": b""}
    left, foreign = [], False
    k = r.random()
    l = [item(r) for _ in range(r.choice([0, 1, 1, 2, 3, 4, 6]))]
    if r.random() < .7:
        l = [x for x in l if type(x) in (int, float, bool, str, bytes, type(None)) and not (type(x) is int and not -2 ** 63 <= x < 2 ** 63) and not (type(x) is str and "\ud800" in x)]
    if k < .7:
        seq, j = l, {"l": [jval(x) for x in l], "once": False}
        t = r.random()
        if t < .1:
            seq = tuple(l)
        elif t < .2:
            seq, j = r.choice([iter(l), (x for x in l), map(lambda x: x, l)]), {**j, "once": True}
        elif t < .25:
            e = r.choice(EXC)
            seq, j = Ends(l, e), {**j, "fin": plan(e)}
        elif t < .3:
            seq = r.choice(["abc", b"ab", range(3), {1: 2, "a": 3}, "", b"", range(0), {}, "é\0"])
            j = {"l": [jval(x) for x in seq], "once": False}
    elif k < .75:
        seq = r.choice([5, 0, 2.5, 0.0, True, False, -1, range, len, object(), Falsy(), Color.RED, Real(1.5), r.choice(LONG)(), r.choice(LONG)(), r.choice(LONG_REAL)(2.0)])
        j = {"single": bool(seq), "name": type(seq).__name__}
    else:
        seq, j = None, None
        if r.random() < .85:
            l = [x for x in l if jval(x).get("sub") is None and type(x) is not tuple]
            Shm.plan = p
            try:
                p["bytes"] = bytes(M.ShareableList(l).shm.buf)
            except (struct.error, UnicodeEncodeError):
                pass
        if not p["bytes"]:
            foreign = True
            p["bytes"] = r.choice([b"", b"\0" * 7, b"\0" * 8, b"\0" * 15, b"\0" * 16, b"\0" * 40, struct.pack("q", -1) + b"\0" * 20, struct.pack("qqqq", 2, 0, -8, 2 ** 40), struct.pack("qqqq", 3, 0, -8, 16), struct.pack("q", 10 ** 6) + b"x" * 56, b"\xff" * 40, struct.pack("qq", 0, 5)])
    kw = {}
    if seq is None and k >= .95:
        kw = r.choice([{}, {"name": None}])
    elif j is None or r.random() < .4:
        kw = {"name": r.choice(["psm_a", "x", "é", ""])}
    if r.random() < .05:
        p = r.choice(EXC)
    Shm.plan, Shm.asked = p, None
    case = {"mod": "textlibs", "fn": "mpshlist.run", "seq": j, "open": {"exc": plan(p)} if type(p) is not dict else {**p, "name": C.val(name), "bytes": list(p["bytes"])}, "calls": []}
    if kw:
        case["name"] = C.val(kw["name"])
    try:
        x = cls(**kw) if seq is None and r.random() < .5 else cls(seq, **kw)
    except BaseException as e:
        SEEN["init", type(e).__name__] += 1
        case["_py"] = [exc(e), Shm.asked]
        return case
    SEEN["init", "ok"] += 1
    case["_py"] = [layout(x), Shm.asked, list(x.shm.buf)]
    case["_py"][0][1] = list(x._allocated_offsets)
    if not foreign:
        steps(r, x, case["calls"], case["_py"])
    return case


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    if "--seen" in sys.argv:
        import atexit
        sys.argv.remove("--seen")
        atexit.register(lambda: print(*(f"{k[0]} {k[1]} {v}" for k, v in sorted(SEEN.items())), sep="\n"))
    common.main(gen_case, run_python)
