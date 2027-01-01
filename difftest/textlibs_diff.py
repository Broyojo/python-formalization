"""Differential test: Lean models of the text and binary format modules vs. the running CPython.

Usage: python3 difftest/textlibs_diff.py [--cases N] [--seed S]
Set TEXTLIBS_ONLY=struct,binascii,... to restrict the areas.

Each area adds a generator and a runner to AREAS. The case's "fn" starts with the
area's name. Bytes and str travel as lists of ints; see the area's docstring.
"""

import collections
import os
import struct
import sys
import warnings
import weakref

import common

# The C-accelerated ElementTree, captured before any area calls import_fresh_module, which
# rebinds xml.etree.ElementTree on the package (so a later plain import gets the Python twin).
import xml.etree.ElementTree as ET_C  # noqa: E402
import _elementtree as _ET_ACCEL  # noqa: E402
assert ET_C.Element is _ET_ACCEL.Element

warnings.simplefilter("ignore")
M = sys.maxsize
AREAS = {}


def area(name, weight):
    def deco(cls):
        AREAS[name] = (cls, weight)
        return cls
    return deco


# ---- struct ----------------------------------------------------------------

class Idx:
    def __init__(self, v):
        self.v = v

    def __index__(self):
        return self.v


def bits_float(b):
    return struct.unpack("<d", b.to_bytes(8, "little"))[0]


def float_bits(x):
    return int.from_bytes(struct.pack("<d", x), "little")


STRUCT_EXCS = {"ValueError": ValueError, "TypeError": TypeError, "OverflowError": OverflowError,
               "ZeroDivisionError": ZeroDivisionError, "OSError": OSError}


def s_res(r, conv=lambda x: x):
    def call(self, *a):
        if "raise" in r:
            raise STRUCT_EXCS[r["raise"][0]](r["raise"][1])
        return conv(r["ok"])
    return call


def struct_obj(v):
    ns = {"__bool__": s_res(v["truth"])}
    if v.get("index") is not None:
        ns["__index__"] = s_res(v["index"])
    if v.get("float") is not None:
        ns["__float__"] = s_res(v["float"], bits_float)
    if v.get("cplx") is not None:
        ns["__complex__"] = s_res(v["cplx"], lambda x: complex(bits_float(x[0]), bits_float(x[1])))
    return type("O", (), ns)()


class RaisingBuffer:
    def __init__(self, x):
        self.x = x

    def __buffer__(self, flags):
        raise STRUCT_EXCS[self.x[0]](self.x[1])


RaisingBuffer.__name__ = RaisingBuffer.__qualname__ = "BF"


def buf_dec(b):
    if "bytes" in b:
        return bytes(b["bytes"])
    if "ba" in b:
        return bytearray(b["ba"])
    if "raises" in b:
        return RaisingBuffer(b["raises"])
    return {"int": 1, "list": [], "NoneType": None}[b["ty"]]


def off_dec(o):
    if "i" in o:
        return o["i"]
    if "idx" in o:
        return type("O", (), {"__index__": s_res(o["idx"])})()
    return {"str": "x", "list": [], "NoneType": None}[o["ty"]]


def sv_dec(a):
    t, v = a["t"], a["v"]
    if t == "i":
        return v
    if t == "idx":
        return Idx(v)
    if t == "b":
        return bytes(v)
    if t == "ba":
        return bytearray(v)
    if t == "f":
        return bits_float(v)
    if t == "c":
        return complex(bits_float(v[0]), bits_float(v[1]))
    if t == "obj":
        return struct_obj(v)
    return "x" if v else ""


def sv_enc(x):
    if isinstance(x, bool):
        return {"t": "B", "v": x}
    if isinstance(x, int):
        return {"t": "i", "v": x}
    if isinstance(x, bytes):
        return {"t": "b", "v": list(x)}
    if isinstance(x, float):
        return {"t": "f", "v": float_bits(x)}
    if isinstance(x, complex):
        return {"t": "c", "v": [float_bits(x.real), float_bits(x.imag)]}
    raise TypeError(type(x))


class RaisingHash:
    def __init__(self, x):
        self.x = x

    def __hash__(self):
        raise STRUCT_EXCS[self.x[0]](self.x[1])


RaisingHash.__name__ = RaisingHash.__qualname__ = "H"


def fmt_dec(f):
    if "hr" in f:
        return RaisingHash(f["hr"])
    if "s" in f:
        return "".join(map(chr, f["s"]))
    if "b" in f:
        return bytes(f["b"])
    return {"int": 3, "float": 1.5, "NoneType": None}.get(f["o"], [])


@area("struct", 6)
class StructArea:
    CODES = list("xbBcspsphHiIlLnNqQ?efdFDP") + ["Zf", "Zd", "Zf", "Zd"]
    INTS = [0, 1, -1, 127, 128, -128, -129, 255, 256, 32767, 32768, -32768, -32769, 65535, 65536,
            2**31 - 1, 2**31, -2**31, -2**31 - 1, 2**32 - 1, 2**32, 2**63 - 1, 2**63, -2**63,
            -2**63 - 1, 2**64 - 1, 2**64, -2**64, 2**100, -2**100]
    FLOATS = [0, 1 << 63, 0x3FF0000000000000, 0xBFF0000000000000, 0x7FF0000000000000,
              0xFFF0000000000000, 0x7FF8000000000000, 0x7FF0000000000001, 0xFFF8000000000123,
              0x7FF0000020000000, 0x7FF4000000000000, 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000,
              0x7FEFFFFFFFFFFFFF, 0x47EFFFFFE0000000, 0x47EFFFFFF0000000, 0x47EFFFFFD0000000,
              0x36A0000000000000, 0x36A0000000000001, 0x3690000000000000, 0x3810000000000000,
              0x380FFFFFFFFFFFFF, 0x40EFFE0000000000, 0x40EFFC0000000000, 0x40EFFDFFFFFFFFFF,
              0x3E70000000000000, 0x3E60000000000000, 0x3E78000000000000, 0x3F10000000000000,
              0x3F0FFC0000000000, 0x3F0FFE0000000000, 0x3FF0040000000000, 0x3FF0060000000000]

    @classmethod
    def fmt(cls, r):
        prefix = r.choice(["", "", "@", "<", ">", "=", "!"])
        parts = []
        for _ in range(r.choice([0, 1, 1, 2, 3, 5])):
            c = r.choice(cls.CODES)
            if prefix and prefix != "@" and c in "nNP" and r.random() < 0.9:
                c = "i"
            n = r.choice(["", "", "", "0", "1", "2", "3", "5", "7", "10"])
            sp = r.choice(["", "", "", " ", "\t", "\n "])
            parts.append(n + c + sp)
        s = prefix + "".join(parts)
        roll = r.random()
        if roll < 0.03:
            s += r.choice(["3", "0", "9" * 20, "z", "\0", "<", "@", "3 i", "\x0b", "!", "1e", "Z", "Zi", "3Z", "ZF", "Z f", "Zfd", "fZ", "2Zd3"])
        elif roll < 0.06:
            s = r.choice(["9223372036854775807x", "9223372036854775808x", "9223372036854775807xb",
                          "b9223372036854775807h", "4611686018427387904h", "4611686018427387903h",
                          "2305843009213693952i", "b2305843009213693951i", "1152921504606846975q",
                          "9223372036854775807sb", "9223372036854775807s9223372036854775807s",
                          "9223372036854775807b9223372036854775807b", "9223372036854775807pp",
                          "9223372036854775808s", "1b9223372036854775806xh", "@b9223372036854775806xq",
                          "=9223372036854775807xh", "<9223372036854775806xh", "bh9223372036854775805x"])
        return {"s": [ord(c) for c in s]} if roll < 0.95 else {"b": [ord(c) for c in s]}

    @classmethod
    def value(cls, r, code):
        code = {"Zf": "F", "Zd": "D"}.get(code, code)
        roll = r.random()
        if roll < 0.08:
            return r.choice([{"t": "o", "v": True}, {"t": "o", "v": False},
                             {"t": "b", "v": [1, 2]}, {"t": "b", "v": [65]}, {"t": "ba", "v": [65]},
                             {"t": "f", "v": 0x3FF8000000000000}, {"t": "i", "v": 5},
                             {"t": "c", "v": [0x3FF0000000000000, 0]}])
        if code in "bBhHiIlLnNqQP?":
            n = r.choice(cls.INTS) + r.choice([0, 0, 0, -1, 1])
            return {"t": "idx" if r.random() < 0.1 else "i", "v": n}
        if code == "c":
            return {"t": "b", "v": [r.randrange(256)]}
        if code in "sp":
            k = r.choice([0, 1, 2, 3, 5, 7, 10, 256, 300])
            return {"t": r.choice(["b", "ba"]), "v": [r.randrange(256) for _ in range(k)]}
        if code in "efFD":
            def fl():
                roll = r.random()
                if roll < 0.75:
                    return r.choice(cls.FLOATS)
                if roll < 0.9:
                    return r.getrandbits(64)
                return (r.randrange(0x3D0, 0x4F0) << 52) + r.getrandbits(52)
            if code in "FD":
                if r.random() < 0.8:
                    return {"t": "c", "v": [fl(), fl()]}
            if r.random() < 0.15:
                return {"t": "i", "v": r.choice([0, 1, -3, 2**70, 10**400, 2**1024, 2**1024 - 2**970,
                                                 2**1024 - 2**970 - 1, 2**53 + 1, -2**53 - 3])}
            return {"t": "f", "v": fl()}
        if code == "f" or code == "d":
            pass
        return {"t": "f", "v": r.choice(cls.FLOATS)}

    @classmethod
    def obj_arg(cls, r, code):
        x = lambda: {"raise": [r.choice(["ValueError", "TypeError", "OverflowError", "ZeroDivisionError"]), "boom"]}
        ok = lambda v: {"ok": v}
        return {"t": "obj", "v": {
            "truth": r.choice([ok(True), ok(False), x()]),
            "index": r.choice([None, ok(r.choice([0, 1, -1, 300, 2**70])), x()]),
            "float": r.choice([None, None, ok(r.choice(cls.FLOATS)), x()]),
            "cplx": r.choice([None, None, ok([r.choice(cls.FLOATS), r.choice(cls.FLOATS)]), x()])}}

    @classmethod
    def args_for(cls, r, fmt):
        try:
            s = struct.Struct(fmt_dec(fmt))
        except Exception:
            return []
        if s.size > 4096:
            return []
        import re
        out = []
        text = s.format.lstrip("@<>=!")
        for num, c in re.findall(r"(\d*)(Z[fd]|[a-zA-Z?])", text):
            n = int(num) if num else 1
            if c == "x":
                continue
            if c in "sp":
                n = 1
            out.extend(cls.value(r, c) for _ in range(n))
        if r.random() < 0.05:
            out = out[:-1] if out and r.random() < 0.5 else out + [{"t": "i", "v": 0}]
        if out and r.random() < 0.25:
            out[r.randrange(len(out))] = cls.obj_arg(r, "")
        return out

    @classmethod
    def buf_for(cls, r, fmt):
        try:
            n = struct.Struct(fmt_dec(fmt)).size
        except Exception:
            n = 4
        if n > 4096:
            n = 16
        m = r.choice([n, n, n, n * 2, n * 3, n + 1, max(n - 1, 0), 0, 7])
        special = [0, 0xFF, 0x7F, 0x80, 0xC0, 0x7C, 1, 2]
        return [r.choice(special) if r.random() < 0.7 else r.randrange(256) for _ in range(m)]

    @classmethod
    def life(cls, r):
        f = lambda: r.choice([{"s": [105]}, {"s": [105]}, {"b": [105]}, {"s": [104]}, {"b": [104]}, {"s": [122]}, {"b": [255]}, {"s": [0xe9]}, {"s": [105, 0, 105]},
                              {"o": "int", "h": True}, {"s": []}])

        def call():
            k = r.random()
            if k < 0.6:
                return {"pos": [f()], "kw": []}
            if k < 0.75:
                return {"pos": [], "kw": [["format", f()]]}
            if k < 0.82:
                return {"pos": [], "kw": []}
            if k < 0.9:
                return {"pos": [f(), f()], "kw": []}
            if k < 0.95:
                return {"pos": [f()], "kw": [["format", f()]]}
            return {"pos": [], "kw": [["fmt", f()]]}
        kind = r.choice(["plain", "plain", "init", "new"])
        return {"mod": "textlibs", "fn": "struct.life", "kind": kind, "newis": kind != "new", "initis": kind != "init", "new": call(),
                "inits": [call() for _ in range(r.choice([0, 0, 1, 2, 3]))]}

    @classmethod
    def gen(cls, r):
        fn = r.choice(["calcsize", "info", "pack", "pack", "pack", "Struct.pack", "unpack", "unpack",
                       "unpack_from", "iter_unpack", "iter_hint", "pack_into", "uninit", "pack_into2", "unpack2",
                       "unpack_from2", "iter2", "iter2", "mod2", "life", "life", "dealloc", "dealloc"])
        if fn == "life":
            return cls.life(r)
        if fn == "dealloc":
            return cls.dealloc_gen(r)
        fmt = cls.fmt(r)
        if r.random() < 0.01:
            fmt = r.choice([{"o": "int", "h": True}, {"o": "list", "h": False}, {"o": "float", "h": True},
                            {"o": "NoneType", "h": True}, {"s": [0xff]}, {"b": [0xff]}, {"s": [0x105, 0x69]},
                            {"o": "H", "hr": ["ValueError", "boom"]}, {"o": "H", "hr": ["TypeError", "boom"]}])
        try:
            if struct.calcsize(fmt_dec(fmt)) > 4096:  # would only test the allocator
                fn = r.choice(["calcsize", "info"])
        except Exception:
            pass
        c = {"mod": "textlibs", "fn": "struct." + fn, "fmt": fmt}
        if fn in ("pack_into2", "unpack2", "unpack_from2", "iter2", "mod2"):
            try:
                n = struct.calcsize(fmt_dec(fmt))
            except Exception:
                n = 0
            if n > 4096:
                c["fn"] = "struct.calcsize"
                return c
            k = r.choice([n, n, n, 2 * n, n + 1, max(n - 1, 0), 0])
            blob = [r.randrange(256) for _ in range(k)]
            bad = r.choice([{"ty": "int"}, {"ty": "list"}, {"raises": ["ValueError", "boom"], "ty": "BF"},
                            {"raises": ["TypeError", "boom"], "ty": "BF"}])
            if fn == "pack_into2":
                c["n"] = r.choice([0, 1, 2, 2, 2, 2, 2, 2])
                c["args"] = cls.args_for(r, fmt)
                c["buf"] = r.choice([{"ba": blob}, {"ba": blob}, {"ba": blob}, {"bytes": blob}, bad])
                c["off"] = r.choice([{"i": 0}, {"i": 0}, {"idx": {"ok": 0}}, {"idx": {"ok": 1}}, {"idx": {"raise": ["ValueError", "boom"]}},
                                     {"idx": {"ok": 2**70}}, {"ty": "str"}, {"i": -1},
                                     {"idx": {"ok": 0}, "reinit": [cc for cc in r.choice(["b", "bb", "2b", "i", "0s"]).encode()]}])
                if c["n"] != 2:
                    c.pop("args")
                    c["args"] = []
                return c
            c["buf"] = r.choice([{"bytes": blob}, {"bytes": blob}, {"ba": blob}, bad])
            if fn == "mod2":
                c["op"] = r.choice(["unpack", "unpack", "unpack_from", "iter", "pack0", "pack_into0", "pack_into1", "pack_into2", "pack_into"])
                c["args"] = cls.args_for(r, fmt)
                c["off"] = r.choice([{"i": 0}, {"idx": {"ok": 0}}, {"idx": {"raise": ["ValueError", "boom"]}}, {"ty": "str"}])
            if fn == "unpack_from2":
                c["off"] = r.choice([{"i": 0}, {"idx": {"ok": 0}}, {"idx": {"ok": 1}}, {"idx": {"raise": ["ValueError", "boom"]}},
                                     {"idx": {"ok": 2**70}}, {"ty": "str"}, {"i": -1}])
            if fn == "iter2":
                # re-init only while the next read stays inside the buffer: anything else is undefined
                idx, size, ops = 0, n, []
                for _ in range(r.choice([1, 2, 3, 5, 8])):
                    roll = r.random()
                    if roll < 0.55:
                        if size and idx < k and (idx + size > k or k % n if n else True):
                            break
                        ops.append("next")
                        idx += size
                    elif roll < 0.8:
                        if size == 0:
                            break
                        ops.append("len")
                    else:
                        g = r.choice(["b", "h", "bb", "i", "0s", "2b"])
                        ops.append({"s": [ord(x) for x in g]})
                        size = struct.calcsize(g)
                c["ops"] = ops
            return c
        if fn in ("pack", "Struct.pack", "pack_into"):
            c["args"] = cls.args_for(r, fmt)
        if fn in ("unpack", "unpack_from", "iter_unpack", "iter_hint", "pack_into"):
            c["buf"] = cls.buf_for(r, fmt)
        if fn == "iter_hint":
            try:
                hint = struct.iter_unpack(fmt_dec(fmt), bytes(c["buf"])).__length_hint__()
            except Exception:
                hint = 0
            c["k"] = min(r.choice([0, 0, 1, 2]), hint)
        if fn == "pack_into" and c["args"] and r.random() < 0.3:
            # the target bytearray itself as an argument: read after the memset (Modules/_struct.c:2340)
            c["args"][r.randrange(len(c["args"]))] = {"t": "alias", "v": None}
        if fn in ("unpack_from", "pack_into"):
            n = len(c["buf"])
            c["off"] = r.choice([0, 0, 1, 2, -1, -2, n, -n, n + 1, -n - 1, n // 2, M, -M, -M - 1, M + 1,
                                 -M - 2, 2**70])
        return c

    @classmethod
    def dealloc_gen(cls, r):
        """s_dealloc (kind s) and unpackiter_dealloc (kind it): weak references to the Struct in
        creation order, and for an iterator the buffer it holds and the state it is freed in."""
        refs = [r.choice(["basic", "cb", "cb", "cbr"]) for _ in range(r.choice([0, 1, 2, 3, 4]))]
        if r.random() < 0.3:
            return {"mod": "textlibs", "fn": "struct.dealloc", "kind": "s", "refs": refs}
        st = r.choice(["live", "live", "next", "exhaust", "mismatch"])
        n = r.choice([1, 2, 3]) if st == "next" else r.choice([0, 1, 2, 3])
        data = [r.randrange(256) for _ in range(2 * n + (1 if st == "mismatch" else 0))]
        return {"mod": "textlibs", "fn": "struct.dealloc", "kind": "it", "refs": refs,
                "keep": r.random() < 0.3, "data": data, "state": st,
                "buf": r.choice(["bytes", "bsub", "py", "py", "pyr", "pyr", "nb", "braise"])}

    @classmethod
    def run_dealloc(cls, c):
        log, errs = [], []

        def hook(u):
            m = "weakref" if u.err_msg.startswith("Exception ignored while calling weakref callback") else u.err_msg
            errs.append([type(u.exc_value).__name__, str(u.exc_value), m])

        def refs_to(o):
            keep = []
            for k, rk in enumerate(c["refs"]):
                if rk == "basic":
                    keep.append(weakref.ref(o))
                else:
                    def cb(w, k=k, rk=rk):
                        log.append([k, w() is None])
                        if rk == "cbr":
                            raise ValueError(str(k))
                    keep.append(weakref.ref(o, cb))
            return keep

        old = sys.unraisablehook
        sys.unraisablehook = hook
        try:
            s = struct.Struct("h")
            keep = refs_to(s)
            if c["kind"] == "s":
                del s
                return {"ok": [log, errs, None]}
            data = bytes(c["data"])
            bk = c["buf"]

            class BS(bytes):
                def __del__(self):
                    log.append(["del"])

            class B:
                def __init__(self, d):
                    self.d = d

                def __buffer__(self, flags):
                    return memoryview(self.d)

                def __release_buffer__(self, mv):
                    log.append(["rel", list(mv.tobytes())])
                    if bk == "pyr":
                        raise ValueError("rel")

                def __del__(self):
                    log.append(["del"])

            class NB:
                def __init__(self, d):
                    self.d = d

                def __buffer__(self, flags):
                    return memoryview(self.d)

                def __del__(self):
                    log.append(["del"])

            class BR:
                def __buffer__(self, flags):
                    raise ValueError("buf")

            def mk():
                if bk == "bytes":
                    return bytes(data)
                if bk == "bsub":
                    return BS(data)
                if bk in ("py", "pyr"):
                    return B(data)
                if bk == "nb":
                    return NB(data)
                return BR()
            exc = None
            if bk == "braise" or c["state"] == "mismatch":
                try:
                    s.iter_unpack(mk())
                except Exception as e:
                    exc = type(e).__name__
                res = [list(log), list(errs), exc]
                s = None
                return {"ok": res}
            it = s.iter_unpack(mk())
            if c["state"] == "next":
                next(it)
            elif c["state"] == "exhaust":
                list(it)
            if not c["keep"]:
                del s
            log.clear()
            errs.clear()
            del it
            res = [list(log), list(errs), exc]
            s = None
            return {"ok": res}
        finally:
            sys.unraisablehook = old

    @classmethod
    def run_life(cls, c):
        class I(struct.Struct):
            def __init__(self, *a, **k):
                super().__init__(*a, **k)

        class N(struct.Struct):
            def __new__(cls, *a, **k):
                return super().__new__(cls, *a, **k)
        ty = {"plain": struct.Struct, "init": I, "new": N}[c["kind"]]

        def fm(x):
            return fmt_dec(x)

        def wlist(w):
            return [[x.category.__name__, str(x.message)] for x in w]

        def show(s):
            try:
                return [s.size, list(s.format.encode())]
            except AttributeError:
                return None

        def do(f):
            with warnings.catch_warnings(record=True) as w:
                warnings.simplefilter("always")
                try:
                    return f(), None, wlist(w)
                except Exception as e:
                    return None, {"exc": type(e).__name__, "msg": str(e)}, wlist(w)

        def args(x):
            return [fm(a) for a in x["pos"]], {k: fm(v) for k, v in x["kw"]}
        a, k = args(c["new"])
        s, e, w = do(lambda: ty(*a, **k))
        if e is not None:
            return {"ok": {"new": e, "w": w, "ops": []}}
        out = []
        first = show(s)
        for x in c["inits"]:
            a, k = args(x)
            _, e, w2 = do(lambda: s.__init__(*a, **k))
            out.append([show(s) if e is None else e, w2])
        return {"ok": {"new": first, "w": w, "ops": out}}

    @classmethod
    def run(cls, c):
        fn = c["fn"][len("struct."):]
        if fn == "pack_into2":
            def body():
                s = struct.Struct(fmt_dec(c["fmt"]))
                b = buf_dec(c["buf"]) if c["n"] else None
                a = [sv_dec(x) for x in c["args"]]
                if c["n"] == 0:
                    s.pack_into()
                elif c["n"] == 1:
                    s.pack_into(b)
                else:
                    o = off_dec(c["off"])
                    if "reinit" in c["off"]:
                        class R:
                            def __index__(self):
                                with warnings.catch_warnings():
                                    warnings.simplefilter("ignore")
                                    s.__init__(bytes(c["off"]["reinit"]).decode())
                                return c["off"]["idx"]["ok"]
                        o = R()
                    s.pack_into(b, o, *a)
                return list(b)
            return common.py_result(body)
        if fn == "mod2":
            def body():
                op = c["op"]
                if op == "pack0":
                    return list(struct.pack())
                if op == "pack_into0":
                    return struct.pack_into()
                f = fmt_dec(c["fmt"])
                if op == "pack_into1":
                    return struct.pack_into(f)
                if op == "pack_into2":
                    return struct.pack_into(f, buf_dec(c["buf"]))
                b = buf_dec(c["buf"])
                if op == "pack_into":
                    struct.pack_into(f, b, off_dec(c["off"]), *[sv_dec(a) for a in c["args"]])
                    return list(b)
                if op == "unpack":
                    return [sv_enc(x) for x in struct.unpack(f, b)]
                if op == "unpack_from":
                    return [sv_enc(x) for x in struct.unpack_from(f, b, off_dec(c["off"]))]
                struct.iter_unpack(f, b)
                return None
            return common.py_result(body)
        if fn == "unpack2":
            return common.py_result(lambda: [sv_enc(x) for x in struct.Struct(fmt_dec(c["fmt"])).unpack(buf_dec(c["buf"]))])
        if fn == "unpack_from2":
            return common.py_result(lambda: [sv_enc(x) for x in struct.Struct(fmt_dec(c["fmt"])).unpack_from(buf_dec(c["buf"]), off_dec(c["off"]))])
        if fn == "iter2":
            def body():
                s = struct.Struct(fmt_dec(c["fmt"]))
                it = s.iter_unpack(buf_dec(c["buf"]))
                out = []
                for op in c["ops"]:
                    if op == "next":
                        try:
                            out.append({"ok": [sv_enc(x) for x in next(it)]})
                        except StopIteration:
                            out.append({"ok": []})
                            out.append(None)
                    elif op == "len":
                        out.append({"ok": it.__length_hint__()})
                    else:
                        with warnings.catch_warnings():
                            warnings.simplefilter("ignore")
                            s.__init__("".join(map(chr, op["s"])))
                return out
            return common.py_result(body)
        if fn == "life":
            return cls.run_life(c)
        if fn == "dealloc":
            return cls.run_dealloc(c)
        if fn == "uninit":
            s = struct.Struct.__new__(struct.Struct)
            return {"ok": {"size": s.size, "pack": common.py_result(lambda: list(s.pack())),
                           "unpack": _none(lambda: s.unpack(b"")),
                           "format": common.py_result(lambda: list(s.format.encode()))}}
        f = fmt_dec(c["fmt"])

        def pack_args():
            return [sv_dec(a) for a in c["args"]]

        def tup(t):
            return [sv_enc(x) for x in t]

        def body():
            if fn == "calcsize":
                return struct.calcsize(f)
            if fn == "info":
                s = struct.Struct(f)
                return {"size": s.size, "len": len(s.unpack(bytes(s.size))) if s.size < 4096 else
                        _item_count(s), "sizeof": s.__sizeof__(), "repr": repr(s)}
            if fn == "pack":
                return list(struct.pack(f, *pack_args()))
            if fn == "Struct.pack":
                return list(struct.Struct(f).pack(*pack_args()))
            if fn == "unpack":
                return tup(struct.unpack(f, bytes(c["buf"])))
            if fn == "unpack_from":
                return tup(struct.unpack_from(f, bytes(c["buf"]), c["off"]))
            if fn == "iter_unpack":
                return [tup(t) for t in struct.iter_unpack(f, bytes(c["buf"]))]
            if fn == "iter_hint":
                it = struct.iter_unpack(f, bytes(c["buf"]))
                for _ in range(c["k"]):
                    next(it)
                return it.__length_hint__()
            if fn == "pack_into":
                b = bytearray(c["buf"])
                struct.pack_into(f, b, c["off"], *[b if a["t"] == "alias" else sv_dec(a) for a in c["args"]])
                return list(b)
            raise KeyError(fn)

        return common.py_result(body)


def _none(f):
    try:
        f()
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}
    return {"ok": None}


def _item_count(s):
    """Item count of a huge-size format without materialising it."""
    import re
    n = 0
    for num, ch in re.findall(r"(\d*)(Z[fd]|[a-zA-Z?])", s.format.lstrip("@<>=!")):
        if ch in "sp":
            n += 1
        elif ch != "x":
            n += int(num) if num else 1
    return n


# ---- binascii and base64 ---------------------------------------------------

import array
import base64
import binascii
import io
import tempfile


def data_dec(d):
    """{"b": [...]} is bytes, {"s": [...]} is a str by code points."""
    if d is None:
        return None
    if "nb" in d:
        return {"int": 1, "list": [], "NoneType": None, "float": 1.5}[d["nb"]]
    if "rz" in d:
        return RaisingBuffer(d["rz"])
    return bytes(d["b"]) if "b" in d else "".join(map(chr, d["s"]))


def flag_dec(f):
    if isinstance(f, bool):
        return f
    return type("O", (), {"__bool__": s_res(f)})()


def int_dec(f):
    if isinstance(f, int):
        return f
    return type("O", (), {"__index__": s_res(f)})()


def bad_data(r):
    return r.choice([{"nb": "int"}, {"nb": "list"}, {"nb": "NoneType"}, {"rz": ["ValueError", "boom"]}, {"rz": ["TypeError", "boom"]},
                     {"s": [97, 98]}, {"s": [233]}, {"b": [97, 98, 99, 100]}])


def file_read(c):
    class F:
        def __init__(self):
            self.d, self.pos, self.i = bytes(c.get("d", [])), 0, 0
            self.lines = list(c.get("lines", []))
            self.written, self.w = [], 0

        def read(self, n):
            st = c["reads"][self.i] if self.i < len(c["reads"]) else None
            self.i += 1
            if st is not None and "raise" in st:
                raise STRUCT_EXCS[st["raise"][0]](st["raise"][1])
            m = n if st is None else min(st["give"], n)
            out = self.d[self.pos:self.pos + m]
            self.pos += len(out)
            return out

        def readline(self):
            if not self.lines:
                return b""
            l = self.lines.pop(0)
            if isinstance(l, dict):
                raise STRUCT_EXCS[l["raise"][0]](l["raise"][1])
            return bytes(l)

        def write(self, b):
            self.written.append(list(b))
            if self.w < len(c["writes"]):
                x = c["writes"][self.w]
                self.w += 1
                if x is not None:
                    raise STRUCT_EXCS[x["raise"][0]](x["raise"][1])

    return F()


def r_hex(c):
    g = int_dec(c["group"])
    sep = c.get("sep")
    if sep is None:
        return lambda x: binascii.hexlify(x, bytes_per_sep=g)
    if "len" in sep:
        o = [0] * sep["len"]
    elif "raise" in sep:
        o = type("O", (), {"__len__": s_res(sep)})()
    else:
        o = data_dec(sep)
    return lambda x: binascii.b2a_hex(x, o, g)


class Codec:
    B64 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    B32 = b"ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"
    B32H = b"0123456789ABCDEFGHIJKLMNOPQRSTUV"
    ODD = [0, 10, 13, 32, 45, 95, 61, 43, 47, 48, 49, 79, 73, 76, 97, 122, 128, 255]

    @staticmethod
    def raw(r):
        return [r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 20, 40]))]

    @classmethod
    def corrupt(cls, r, b, alpha):
        """Valid-looking text with the padding and alphabet edges hit often."""
        b = list(b)
        for _ in range(r.choice([0, 0, 1, 1, 2, 3])):
            i = r.randint(0, len(b))
            op = r.random()
            if op < 0.4:
                b.insert(i, 61)
            elif op < 0.7:
                b.insert(i, r.choice(cls.ODD))
            elif op < 0.85 and b:
                b.pop(min(i, len(b) - 1))
            elif b:
                b[min(i, len(b) - 1)] = r.choice(alpha + bytes(cls.ODD))
        if r.random() < 0.2:
            b += [61] * r.randint(1, 5)
        if r.random() < 0.1:
            b = [61] * r.randint(1, 4) + b
        return b

    @classmethod
    def wrap(cls, r, b):
        b = list(b)
        if r.random() < 0.3 and all(x < 128 for x in b):
            return {"s": b}
        if r.random() < 0.03:
            return {"s": b + [0xe9]}
        return {"b": b}


def alpha_dec(x):
    if x is None:
        return None
    return bytes(x["b"]) if "b" in x else 3


def kw_of(c, names):
    """The optional arguments the case gives: `strict`, `alpha` and `ig` have their own encodings."""
    kw = {}
    for k in names:
        if c.get(k) is None:
            continue
        if k == "alpha":
            kw["alphabet"] = alpha_dec(c[k])
        elif k == "ig":
            kw["ignorechars"] = data_dec(c[k])
        elif k == "strict":
            kw["strict_mode"] = c[k]
        else:
            kw[k] = c[k]
    return kw



def _fresh_binascii():
    """A binascii module with its own state, so its reverse-table cache starts empty."""
    import importlib.util
    spec = importlib.util.find_spec("binascii")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def _cache_gen(r):
    """A sequence of decoder calls through one fresh module's alphabet cache: exact alphabets, bytes
    subclasses with chosen __hash__/__eq__ (reused by object identity), wrong lengths, and corrupted
    entries (reached through gc.get_referents)."""
    url = list(binascii.URLSAFE_BASE64_ALPHABET)
    b64 = list(binascii.BASE64_ALPHABET)
    b32 = list(binascii.BASE32_ALPHABET)
    b32h = list(binascii.BASE32HEX_ALPHABET)
    b85 = list(binascii.BASE85_ALPHABET)
    z85 = list(binascii.Z85_ALPHABET)
    pool = {"b64": [b64, url, b64[::-1]], "b32": [b32, b32h, b32[::-1]], "b85": [b85, z85, b85[::-1]]}
    enc = {"b64": lambda d, a: binascii.b2a_base64(d, alphabet=a, newline=False),
           "b32": lambda d, a: binascii.b2a_base32(d, alphabet=a),
           "b85": lambda d, a: binascii.b2a_base85(d, alphabet=a)}
    subs = {}
    use_subs = r.random() < 0.8
    ops = []
    for _ in range(r.randint(1, 7)):
        f = r.choice(["b64", "b32", "b85"])
        if not use_subs and r.random() < 0.15:
            ops.append({"f": "corrupt", "v": r.choice(pool[f]), "val": r.choice(["int", "short"])})
            continue
        k = r.random()
        if k < 0.15:
            a = None
        elif k < 0.55 or not use_subs:
            a = {"b": r.choice(pool[f] + [pool[f][0][:-1]])}
        else:
            oid = r.randrange(3)
            if oid not in subs:
                h = r.choice([{"of": r.choice(pool[f])}, {"of": r.choice(pool[f])}, {"int": r.randint(1, 1000)},
                              {"raise": 1}])
                subs[oid] = {"sub": oid, "v": r.choice(pool[f] + [pool[f][0][:-1]]), "h": h,
                             "e": r.choice(["t", "t", "f", "v", "r"])}
            a = subs[oid]
        data = bytes(r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 8])))
        try:
            text = list(enc[f](data, bytes(r.choice(pool[f]))))
        except Exception:
            text = []
        op = {"f": f, "d": text, "a": a}
        if f == "b64" and r.random() < 0.5:
            op["strict"] = r.random() < 0.5
        ops.append(op)
    return {"mod": "textlibs", "fn": "binascii.cache", "ops": ops}


def _cache_run(c):
    import gc
    m = _fresh_binascii()
    cache = [x for x in gc.get_referents(m) if type(x) is dict and x is not m.__dict__][0]
    objs = {}

    def mk(a):
        if a is None:
            return None
        if "b" in a:
            return bytes(a["b"])
        oid = a["sub"]
        if oid in objs:
            return objs[oid]
        h, e = a["h"], a["e"]
        ns = {}
        if "of" in h:
            hv = hash(bytes(h["of"]))
            ns["__hash__"] = lambda self, hv=hv: hv
        elif "int" in h:
            hv = h["int"]
            ns["__hash__"] = lambda self, hv=hv: hv
        else:
            def hf(self):
                raise ValueError("hashboom")
            ns["__hash__"] = hf
        if e == "t":
            ns["__eq__"] = lambda self, o: True
        elif e == "f":
            ns["__eq__"] = lambda self, o: False
        elif e == "v":
            ns["__eq__"] = lambda self, o: bytes.__eq__(self, o)
        else:
            def ef(self, o):
                raise ValueError("eqboom")
            ns["__eq__"] = ef
        objs[oid] = type("Alpha%d" % oid, (bytes,), ns)(bytes(a["v"]))
        return objs[oid]

    out = []
    for op in c["ops"]:
        if op["f"] == "corrupt":
            cache[bytes(op["v"])] = 1 if op["val"] == "int" else b"x"
            out.append(None)
            continue
        a = mk(op["a"])
        kw = {} if a is None else {"alphabet": a}
        fn = {"b64": m.a2b_base64, "b32": m.a2b_base32, "b85": m.a2b_base85}[op["f"]]
        if "strict" in op:
            kw["strict_mode"] = op["strict"]
        out.append(common.py_result(lambda: list(fn(bytes(op["d"]), **kw))))
    return {"ok": out}


@area("binascii", 3)
class BinasciiArea(Codec):
    WRAP = [0, 0, 0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 16, 76, 77, 2**64 - 1, 2**64, -1]

    @classmethod
    def perm(cls, r, a):
        a = list(a)
        r.shuffle(a)
        return a

    @classmethod
    def alpha_arg(cls, r, n, base, std=None):
        k = r.random()
        if k < 0.5:
            return None
        if k < 0.65:
            return {"b": list(base)}
        if k < 0.8:
            return {"b": cls.perm(r, base)}
        if k < 0.85:
            a = list(base)
            a[r.randrange(n)] = 61
            return {"b": a}
        if k < 0.9:
            a = list(base)
            a[0] = a[1]
            return {"b": a}
        if k < 0.95:
            return {"b": list(base)[:r.choice([0, 1, n - 1])] + list(base)[:r.choice([0, 0, 2])]}
        return {"ty": "int"}

    @classmethod
    def ig_arg(cls, r):
        return r.choice([None, None, {"b": []}, {"b": [10]}, {"b": [10, 13, 32]}, {"b": [61]}, {"b": [61, 10]}, {"b": [97, 98]}, {"b": [255, 0]}, {"nb": "int"},
                         {"rz": ["ValueError", "boom"]}])

    @classmethod
    def enc(cls, f, d, **kw):
        kw = {k: v for k, v in kw.items() if v is not None}
        try:
            return f(bytes(d), **kw)
        except Exception:
            return b""

    @classmethod
    def new_codec(cls, r, c, fn, d):
        pad_opts = r.random() < 0.5
        if fn == "a2b_base64":
            c.update(strict=r.choice([None, True, False]), padded=r.choice([True, True, False]), canonical=r.random() < 0.3,
                     alpha=cls.alpha_arg(r, 64, cls.B64), ig=cls.ig_arg(r))
            a = alpha_dec(c["alpha"])
            t = cls.enc(binascii.b2a_base64, d, alphabet=a if isinstance(a, bytes) else None, newline=False, padded=r.random() < 0.7,
                        wrapcol=r.choice([0, 0, 4, 8]))
            c["d"] = cls.wrap(r, cls.corrupt(r, t, cls.B64) if r.random() < 0.7 else t)
        elif fn == "b2a_base64":
            c.update(padded=r.random() < 0.7, wrapcol=r.choice(cls.WRAP), newline=r.random() < 0.5, alpha=cls.alpha_arg(r, 64, cls.B64))
            c["d"] = d
            if isinstance(c["alpha"], dict) and "ty" in c["alpha"]:
                c["alpha"] = {"nb": "int"}
        elif fn == "a2b_base32":
            c.update(padded=r.choice([True, True, False]), canonical=r.random() < 0.3, alpha=cls.alpha_arg(r, 32, cls.B32), ig=cls.ig_arg(r))
            a = alpha_dec(c["alpha"])
            t = cls.enc(binascii.b2a_base32, d, alphabet=a if isinstance(a, bytes) else None, padded=r.random() < 0.7, wrapcol=r.choice([0, 0, 8, 16]))
            c["d"] = cls.wrap(r, cls.corrupt(r, t, cls.B32) if r.random() < 0.7 else t)
        elif fn == "b2a_base32":
            c.update(padded=r.random() < 0.7, wrapcol=r.choice(cls.WRAP), alpha=cls.alpha_arg(r, 32, cls.B32))
            c["d"] = d + [r.randrange(256) for _ in range(r.choice([0, 0, 1, 2, 3, 4, 5, 6]))]
            if isinstance(c["alpha"], dict) and "ty" in c["alpha"]:
                c["alpha"] = {"nb": "int"}
        elif fn == "a2b_ascii85":
            c.update(foldspaces=r.random() < 0.5, adobe=r.random() < 0.3, canonical=r.random() < 0.4, ig=cls.ig_arg(r))
            t = cls.enc(binascii.b2a_ascii85, cls.spacey(r, d), foldspaces=c["foldspaces"], adobe=c["adobe"], pad=r.random() < 0.3,
                        wrapcol=r.choice([0, 0, 3, 7]))
            c["d"] = cls.wrap(r, cls.corrupt(r, t, b"!uvzyxs~<> \t\n") if r.random() < 0.6 else list(t))
        elif fn == "b2a_ascii85":
            c.update(foldspaces=r.random() < 0.5, adobe=r.random() < 0.4, pad=r.random() < 0.3, wrapcol=r.choice(cls.WRAP))
            c["d"] = cls.spacey(r, d)
        elif fn == "a2b_base85":
            c.update(canonical=r.random() < 0.4, alpha=cls.alpha_arg(r, 85, base64.binascii.BASE85_ALPHABET), ig=cls.ig_arg(r))
            a = alpha_dec(c["alpha"])
            t = cls.enc(binascii.b2a_base85, d, alphabet=a if isinstance(a, bytes) else None, pad=r.random() < 0.3, wrapcol=r.choice([0, 0, 5, 10]))
            c["d"] = cls.wrap(r, cls.corrupt(r, t, b"~}|0Az ,.") if r.random() < 0.6 else list(t))
            if r.random() < 0.1:
                c["d"] = {"b": r.choice([[126] * 5, [124, 78, 115, 67, 48], [124, 78, 115, 67, 47], [48], [0]])}
        elif fn == "b2a_base85":
            c.update(pad=r.random() < 0.4, wrapcol=r.choice(cls.WRAP), alpha=cls.alpha_arg(r, 85, base64.binascii.BASE85_ALPHABET))
            c["d"] = d
            if isinstance(c["alpha"], dict) and "ty" in c["alpha"]:
                c["alpha"] = {"nb": "int"}
        if fn in ("a2b_base64", "a2b_base32", "a2b_base85", "a2b_ascii85") and r.random() < 0.5:
            a = alpha_dec(c.get("alpha"))
            c["d"] = {"b": cls.edge_text(r, fn, a if isinstance(a, bytes) else None)}
        elif fn == "b2a_ascii85" and r.random() < 0.5:
            c["d"] = cls.sprinkle(r, [r.randrange(256) for _ in range(r.choice(list(range(0, 21))))],
                                  [0, 0, 0, 0, 32, 32, 32, 32], r.choice([0, 4, 8]))
            c["wrapcol"] = r.choice(list(range(0, 13)) + [2**64 - 1, 2**64, -1])
        if fn == "a2b_base85" and r.random() < 0.4:
            a = alpha_dec(c.get("alpha"))
            d85, c["ig"] = cls.b85_positions(r, a if isinstance(a, bytes) else None)
            c["d"] = {"b": d85}

    @staticmethod
    def b85_positions(r, alpha):
        """a2b_base85 input for the positions in its messages: an overflowing group (or a padded last
        group that overflows, like b'|N') at every group index, ignored bytes interleaved anywhere, and a
        bad byte mostly at raw index 2 or more."""
        al = list(alpha) if alpha and len(alpha) == 85 else list(binascii.BASE85_ALPHABET)
        ng = r.randint(0, 5)
        b = [r.choice(al[-3:] if r.random() < 0.3 else al) for _ in range(5 * ng + r.choice([0, 0, 1, 2, 3, 4]))]
        if r.random() < 0.6:
            g = r.randint(0, len(b) // 5)
            hi = r.choice([[al[84]] * 5, [al[82], al[84], al[84], al[84], al[84]], [al[82], al[23]], [al[82], al[23], al[84]],
                           [al[84], al[84]], [al[84]] * 4])
            b[5 * g:5 * g + len(hi)] = hi
        igs = r.choice([[10], [10, 13, 32], [32], [10, 32]])
        for _ in range(r.choice([0, 1, 2, 3, 5, 8])):
            b.insert(r.randint(0, len(b)), r.choice(igs))
        if r.random() < 0.4:
            bad = [x for x in [34, 46, 44, 39, 0, 128, 255, 92] if x not in al and x not in igs]
            lo = min(2, len(b)) if r.random() < 0.85 else 0
            b.insert(r.randint(lo, len(b)), r.choice(bad))
        return b, ({"b": igs} if r.random() < 0.85 else r.choice([None, {"b": []}]))

    @staticmethod
    def sprinkle(r, b, pool, k):
        """Insert up to k bytes of pool at random places, inside groups and pad runs too."""
        b = list(b)
        for _ in range(r.randint(0, k)):
            b.insert(r.randint(0, len(b)), r.choice(pool))
        return b

    @classmethod
    def edge_text(cls, r, fn, alpha):
        """Edge-heavy decoder input: lengths around the group sizes, pads in every position, junk and
        ignored bytes interleaved, groups that overflow 32 bits, 'z'/'y' anywhere, partial Adobe framing."""
        junk = [10, 32, 13, 9, 0, 33, 61, 110, 126, 128, 255, 46]
        if fn in ("a2b_base64", "a2b_base32"):
            g = 4 if fn == "a2b_base64" else 8
            n = r.choice(list(range(0, 2 * g + 5)) + [r.randint(0, 40)])
            al = list(alpha) if alpha and len(alpha) == (64 if g == 4 else 32) else list(cls.B64 if g == 4 else cls.B32)
            hi = al[-3:] if r.random() < 0.5 else al
            b = [r.choice(hi) for _ in range(n)]
            pads = r.choice([0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
            pos = len(b) if r.random() < 0.6 else r.randint(0, len(b))
            b[pos:pos] = [61] * pads
            if r.random() < 0.4:
                b += [r.choice(al)] * r.randint(1, g + 1)
            return cls.sprinkle(r, b, junk, r.choice([0, 0, 1, 2, 3]))
        if fn == "a2b_base85":
            al = list(alpha) if alpha and len(alpha) == 85 else list(binascii.BASE85_ALPHABET)
            n = r.choice(list(range(0, 21)) + [r.randint(0, 40)])
            b = [r.choice(al[-3:] if r.random() < 0.6 else al) for _ in range(n)]
            if r.random() < 0.3:
                k = r.randrange(0, 4) * 5
                b[k:k] = [al[84]] * 5 if r.random() < 0.5 else [al[82], al[84], al[84], al[84], al[84]]
            return cls.sprinkle(r, b, junk, r.choice([0, 0, 1, 2, 3]))
        # a2b_ascii85
        n = r.choice(list(range(0, 21)) + [r.randint(0, 40)])
        hi = [117, 116, 115, 33, 34]
        b = [r.choice(hi) if r.random() < 0.6 else r.randint(33, 117) for _ in range(n)]
        for _ in range(r.choice([0, 0, 1, 2, 3])):
            b.insert(r.randint(0, len(b)), r.choice([122, 121]))
        if r.random() < 0.3:
            k = r.randrange(0, 4) * 5
            b[k:k] = [117] * 5 if r.random() < 0.5 else [115, 56, 87, 45, 33]
        b = cls.sprinkle(r, b, junk + [60, 62, 126], r.choice([0, 0, 1, 2, 3]))
        roll = r.random()
        if roll < 0.25:
            b = [60, 126] + b + [126, 62]
        elif roll < 0.35:
            b = b + [126, 62]
        elif roll < 0.42:
            b = [60, 126] + b + r.choice([[126], [62], [62, 126], [126, 62, 10]])
        elif roll < 0.47:
            b = [60] + b + [126, 62]
        return b

    @staticmethod
    def spacey(r, d):
        if r.random() < 0.4:
            return r.choice([[0, 0, 0, 0], [32, 32, 32, 32], [0, 0, 0, 0, 1], [32, 32, 32, 32, 0, 0], [1, 2, 3], [0], [0, 0], [0, 0, 0]]) + d[:r.choice([0, 4, 8])]
        return d

    @classmethod
    def gen(cls, r):
        d = cls.raw(r)
        fn = r.choice(["a2b_base64", "a2b_base64", "a2b_base64", "b2a_base64", "a2b_hex", "b2a_hex",
                       "a2b_uu", "a2b_uu", "a2b_uu", "b2a_uu", "crc_hqx", "a2b_qp", "a2b_qp", "b2a_qp",
                       "b2a_qp", "b2a_qp", "qp_bound", "qp_bound", "api", "flag", "hex", "hex",
                       "a2b_base64", "b2a_base64", "a2b_base32", "a2b_base32", "b2a_base32", "a2b_ascii85", "a2b_ascii85", "b2a_ascii85",
                       "a2b_base85", "a2b_base85", "b2a_base85", "a2b_hex"])
        if r.random() < 0.06:
            return _cache_gen(r)
        c = {"mod": "textlibs", "fn": "binascii." + fn}
        if fn in ("a2b_base32", "b2a_base32", "a2b_ascii85", "b2a_ascii85", "a2b_base85", "b2a_base85") or \
                (fn in ("a2b_base64", "b2a_base64") and r.random() < 0.7):
            cls.new_codec(r, c, fn, d)
            return c
        if fn == "api":
            c["op"] = r.choice(["b2a_base64", "a2b_base64", "a2b_hex", "a2b_uu", "b2a_uu", "crc_hqx", "a2b_qp", "b2a_qp"])
            c["d"] = bad_data(r)
            return c
        if fn == "flag":
            c["op"] = r.choice(["b2a_base64", "a2b_base64", "b2a_uu", "a2b_qp", "b2a_qp1", "b2a_qp2", "b2a_qp3"])
            c["d"] = {"b": [97, 98, 99, 100]} if r.random() < 0.8 else bad_data(r)
            c["f"] = r.choice([True, False, {"raise": ["ValueError", "boom"]}, {"raise": ["TypeError", "boom"]}])
            return c
        if fn == "hex":
            c["d"] = {"b": d} if r.random() < 0.9 else bad_data(r)
            c["sep"] = r.choice([None, {"s": [58]}, {"b": [58]}, {"s": [97]}, {"s": [233]}, {"s": [0x20ac]}, {"b": [200]}, {"s": []}, {"b": []},
                                 {"s": [58, 59]}, {"b": [58, 59]}, {"len": 1}, {"len": 2}, {"len": 0}, {"raise": ["ValueError", "boom"]}])
            c["group"] = r.choice([0, 1, 2, 3, 4, 5, -1, -2, -3, -4, 7, 100, -100, 2**31 - 1, -2**31, 2**31, -2**31 - 1, 2**70,
                                   {"raise": ["ValueError", "boom"]}])
            return c
        if fn in ("b2a_qp", "qp_bound"):
            c.update(cls.qp_input(r))
            return c
        if fn == "a2b_qp":
            c["header"] = r.random() < 0.3
            t = binascii.b2a_qp(bytes(cls.qp_input(r)["d"]), quotetabs=r.random() < 0.5,
                                istext=r.random() < 0.5)
            pool = b"=_ \t\r\n0aFgZ"
            c["d"] = cls.wrap(r, cls.corrupt(r, t, pool) + r.choice([[], [], [61], [61, 13], [61, 65]]))
            return c
        if fn == "crc_hqx":
            c["d"] = d
            c["crc"] = r.choice([0, 1, 0xffff, 0x10000, 2**32 - 1, 2**32, 2**70 + 5, -1, -2**40, r.getrandbits(16)])
            return c
        if fn == "b2a_uu":
            c["d"] = [r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 44, 45, 46, 60]))]
            c["backtick"] = r.random() < 0.5
            return c
        if fn == "a2b_uu":
            n = min(len(d), 45)
            t = binascii.b2a_uu(bytes(d[:n]), backtick=r.random() < 0.5)
            b = list(t)
            roll = r.random()
            if roll < 0.2:
                b = b[:r.randint(0, len(b))]
            elif roll < 0.5:
                b = cls.corrupt(r, b, bytes(range(32, 97)))
            elif roll < 0.6:
                b = b + [r.choice([32, 96, 10, 13, 65, 0])]
            c["d"] = cls.wrap(r, b)
            return c
        if fn == "a2b_base64":
            c["strict"] = r.random() < 0.5
            t = binascii.b2a_base64(bytes(d), newline=False)
            c["d"] = cls.wrap(r, cls.corrupt(r, t, cls.B64))
        elif fn == "a2b_hex":
            t = binascii.hexlify(bytes(d))
            c["d"] = cls.wrap(r, cls.corrupt(r, t, b"0123456789abcdefABCDEFgG"))
            c["ig"] = cls.ig_arg(r)
        elif fn == "b2a_base64":
            c["d"], c["newline"] = d, r.random() < 0.5
        else:
            c["d"] = d
        return c

    @classmethod
    def qp_input(cls, r):
        n = r.choice([0, 1, 2, 5, 20, 74, 75, 76, 77, 78, 150, 160])
        pool = [97, 98, 32, 9, 10, 13, 61, 95, 46, 0, 127, 200, 126, 33]
        weights = [40, 10, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]
        d = r.choices(pool, weights, k=n)
        if r.random() < 0.3 and n >= 2:
            d[-2:] = r.choice([[32, 10], [9, 10], [32, 13], [13, 10], [10, 10], [46, 10], [46, 0], [46, 13]])
        if r.random() < 0.3 and n > 3:
            i = r.randrange(n - 2)
            d[i:i + 2] = r.choice([[13, 10], [10, 46], [32, 10], [9, 13], [32, 9]])
        return {"d": d, "quotetabs": r.random() < 0.3, "istext": r.random() < 0.7, "header": r.random() < 0.3}

    @classmethod
    def run(cls, c):
        fn = c["fn"].split(".")[1]
        if fn == "cache":
            return _cache_run(c)

        def body():
            if fn == "api":
                x = data_dec(c["d"])
                op = c["op"]
                if op == "crc_hqx":
                    return [binascii.crc_hqx(x, 0)]
                if op == "b2a_qp":
                    return list(binascii.b2a_qp(x))
                return list(getattr(binascii, op)(x))
            if fn == "flag":
                x, f, op = data_dec(c["d"]), flag_dec(c["f"]), c["op"]
                if op == "b2a_base64":
                    return list(binascii.b2a_base64(x, newline=f))
                if op == "a2b_base64":
                    return list(binascii.a2b_base64(x, strict_mode=f))
                if op == "b2a_uu":
                    return list(binascii.b2a_uu(x, backtick=f))
                if op == "a2b_qp":
                    return list(binascii.a2b_qp(x, header=f))
                k = {"b2a_qp1": "quotetabs", "b2a_qp2": "istext", "b2a_qp3": "header"}[op]
                return list(binascii.b2a_qp(x, **{k: f}))
            if fn == "hex":
                x = data_dec(c["d"])
                f = r_hex(c)
                return list(f(x))
            if fn == "qp_bound":
                return True
            if fn == "a2b_uu":
                return list(binascii.a2b_uu(data_dec(c["d"])))
            if fn == "b2a_uu":
                return list(binascii.b2a_uu(bytes(c["d"]), backtick=c["backtick"]))
            if fn == "crc_hqx":
                return [binascii.crc_hqx(bytes(c["d"]), c["crc"])]
            if fn == "a2b_qp":
                return list(binascii.a2b_qp(data_dec(c["d"]), header=c["header"]))
            if fn == "b2a_qp":
                return list(binascii.b2a_qp(bytes(c["d"]), quotetabs=c["quotetabs"], istext=c["istext"],
                                            header=c["header"]))
            if fn == "a2b_base64":
                return list(binascii.a2b_base64(data_dec(c["d"]), **kw_of(c, ["strict", "padded", "alpha", "ig", "canonical"])))
            if fn == "b2a_base64":
                kw = kw_of(c, ["padded", "wrapcol", "newline"])
                if c.get("alpha") is not None:
                    kw["alphabet"] = data_dec(c["alpha"])
                return list(binascii.b2a_base64(bytes(c["d"]), **kw))
            if fn == "a2b_base32":
                return list(binascii.a2b_base32(data_dec(c["d"]), **kw_of(c, ["padded", "alpha", "ig", "canonical"])))
            if fn in ("b2a_base32", "b2a_base85"):
                kw = kw_of(c, ["padded", "wrapcol", "pad"])
                if c.get("alpha") is not None:
                    kw["alphabet"] = data_dec(c["alpha"])
                return list(getattr(binascii, fn)(bytes(c["d"]), **kw))
            if fn == "a2b_ascii85":
                return list(binascii.a2b_ascii85(data_dec(c["d"]), **kw_of(c, ["foldspaces", "adobe", "ig", "canonical"])))
            if fn == "b2a_ascii85":
                return list(binascii.b2a_ascii85(bytes(c["d"]), **kw_of(c, ["foldspaces", "wrapcol", "pad", "adobe"])))
            if fn == "a2b_base85":
                return list(binascii.a2b_base85(data_dec(c["d"]), **kw_of(c, ["alpha", "ig", "canonical"])))
            if fn == "a2b_hex":
                return list(binascii.a2b_hex(data_dec(c["d"]), **kw_of(c, ["ig"])))
            return list(binascii.b2a_hex(bytes(c["d"])))

        return common.py_result(body)


class B64Eff:
    """`base64.eff`: a function of Lib/base64.py on scripted objects (Base64Tape.lean). Every operation on one is logged and
    answered from its script, and may first set a byte of another object's memory. Object 0 is warnings.warn."""
    OPTS = {"_bytes_from_decode_data": "", "_input_type_check": "", "b64encode": "apw", "b64decode": "atpgt",
            "standard_b64encode": "", "standard_b64decode": "", "urlsafe_b64encode": "p", "urlsafe_b64decode": "p",
            "b32encode": "pw", "b32hexencode": "pw", "b32decode": "tmpgt", "b32hexdecode": "tpgt", "b16encode": "w",
            "b16decode": "tg", "a85encode": "twtt", "a85decode": "ttgt", "b85encode": "tw", "b85decode": "gt",
            "z85encode": "tw", "z85decode": "gt", "encodebytes": "", "decodebytes": "", "encode": "f", "decode": "f"}
    KW = {"b64encode": ["altchars", "padded", "wrapcol"],
          "b64decode": ["altchars", "validate", "padded", "ignorechars", "canonical"],
          "urlsafe_b64encode": ["padded"], "urlsafe_b64decode": ["padded"], "b32encode": ["padded", "wrapcol"],
          "b32hexencode": ["padded", "wrapcol"], "b32decode": ["casefold", "map01", "padded", "ignorechars", "canonical"],
          "b32hexdecode": ["casefold", "padded", "ignorechars", "canonical"], "b16encode": ["wrapcol"],
          "b16decode": ["casefold", "ignorechars"], "a85encode": ["foldspaces", "wrapcol", "pad", "adobe"],
          "a85decode": ["foldspaces", "adobe", "ignorechars", "canonical"], "b85encode": ["pad", "wrapcol"],
          "b85decode": ["ignorechars", "canonical"], "z85encode": ["pad", "wrapcol"], "z85decode": ["ignorechars", "canonical"]}
    EXC = {"ValueError": ValueError, "TypeError": TypeError, "OSError": OSError,
           "SubTypeError": type("SubTypeError", (TypeError,), {})}
    NAMES = ["S", "a'b", "q\"'\\", "caf\xe9"]

    @classmethod
    def val(cls, r, objs, kind, mem):
        """An argument: often of the right type, else any value, else an object with the bytes `mem` behind it."""
        x = r.random()
        b = {"b": list(mem)}
        if x < 0.45:
            if kind in "tp":
                return r.choice([True, False, 0, 1, None, {"s": []}, {"b": [0]}])
            if kind == "w":
                return r.choice([0, 1, 2, 3, 4, 5, 8, 9, 76, -1, 2**63, 2**64 - 1, 2**64, True, False])
            if kind == "a":
                return r.choice([None, {"b": [45, 95]}, {"b": [43, 95]}, {"b": [45, 47]}, {"b": [43, 47]}, {"s": [45, 95]}, b])
            if kind == "m":
                return r.choice([None, {"b": [76]}, {"s": [73]}, b])
            return b if kind == "g" or r.random() < 0.6 or any(c > 127 for c in mem) else {"s": list(mem)}
        if x < 0.55:
            return r.choice([None, True, 5, 0, {"s": []}, {"s": [97, 98]}, {"s": [233, 39]}, {"s": [57344, 1]}, {"b": []},
                             {"b": [39, 34, 200]}, {"b": [97, 10, 39]}])
        if len(objs) > 1 and x < 0.6:
            return {"o": r.randrange(1, len(objs))}
        objs.append(cls.array(mem) if x < 0.72 else cls.obj(r, mem))
        return {"o": len(objs) - 1}

    @staticmethod
    def array(mem):
        return {"array": True, "name": [], "claim": "real", "hasBuf": True, "fmt": [66], "ndim": 1, "mem": list(mem), "script": []}

    @classmethod
    def obj(cls, r, mem):
        def vals(op):
            by = lambda: {"b": [r.choice(list(b"AQb-_+/=01a") + [10]) for _ in range(r.choice([0, 1, 2, 4, 8]))]}
            return {"len": lambda: r.choice([2, 2, 2, 0, 1, 3, 57, 58]), "bool": lambda: r.random() < 0.6,
                    "lt": lambda: r.random() < 0.3, "contains": lambda: r.random() < 0.4,
                    "index": lambda: r.choice([0, 1, 4, 5, 8, 76, -1, -2, 2**63, 2**64]),
                    "repr": lambda: {"s": r.choice([[82], [82, 233]])}, "buf": lambda: None, "warn": lambda: None, "write": lambda: None,
                    "neg": lambda: r.choice([-1, -2, 2, 0]), "floordiv": lambda: r.choice([1, 2, 3])}.get(op, by)()
        script = []
        for op in ["encode", "translate", "delete", "upper", "radd", "buf", "len", "repr", "contains", "bool", "lt", "floordiv",
                   "neg", "index", "read", "readline", "write", "iadd", "warn"]:
            l = []
            for _ in range(r.choice([1, 1, 2, 3])):
                a = {"v": vals(op)}
                if r.random() < 0.06:
                    a = {"x": [r.choice(list(cls.EXC) + ["TypeError"]), "boom"]}
                elif op == "encode" and r.random() < 0.2:
                    a = {"x": ["UnicodeEncodeError", "boom"]}
                if r.random() < 0.15:
                    a["poke"] = [r.randrange(1, 4), r.randrange(4), r.choice(list(b"AZaz09+/=-_\n!"))]
                l.append(a)
            script.append([op, l])
        two = len(mem) % 2 == 0 and len(mem) > 0
        fmt, nd = r.choice([([66], 1)] * 4 + [([98], 1), ([99], 1)] + ([([66], 2), ([72], 1), ([98], 2)] if two else []))
        return {"array": False, "name": list(map(ord, r.choice(cls.NAMES))),
                "claim": r.choice(["real"] * 7 + ["str", "bytearray", "bytes"]), "hasBuf": r.random() < 0.85, "fmt": fmt,
                "ndim": nd, "mem": list(mem), "script": script}

    @classmethod
    def file(cls, r, name):
        o = cls.obj(r, [])
        o["claim"], o["hasBuf"] = "real", True
        data = bytes(r.randrange(256) for _ in range(r.choice([0, 1, 56, 57, 58, 114, 150])))
        text = base64.encodebytes(data).splitlines(True)
        def out(b):
            if r.random() < 0.04:
                return {"x": [r.choice(["ValueError", "OSError", "TypeError"]), "boom"]}
            return {"v": r.choice([None, True, 7, {"s": list(b"QUI=")}, {"s": [233]}, {"o": r.choice([2, 3])}]) if r.random() < 0.05 else {"b": list(b)}}
        reads, size = [], r.choice([1, 9, 20, 57, 57, 100])
        while data:
            n = min(size, r.choice([57, 57, 20, 1, 56]))
            reads.append(out(data[:n]))
            data = data[n:]
        if r.random() < 0.3:
            reads.insert(r.randint(0, len(reads)), {"v": {"b": []}})
        lines = [out(Codec.corrupt(r, x, Codec.B64) if r.random() < 0.1 else x) for x in text]
        for l in lines:
            if "v" in l and isinstance(l["v"], dict) and "b" in l["v"]:
                l["v"]["b"] = [c for c in l["v"]["b"] if c < 256]
        o["script"] = [s for s in o["script"] if s[0] not in ("read", "readline", "write")] + [
            ["read", reads + [{"v": {"b": []}}]], ["readline", lines + [{"v": r.choice([None, {"b": []}])}]],
            ["write", [{"v": r.choice([None, 3])} if r.random() < 0.9 else {"x": ["OSError", "full"]} for _ in range(4)]]]
        return o

    @classmethod
    def gen(cls, r):
        name = r.choice(list(cls.OPTS))
        objs = [cls.obj(r, [])]
        objs[0]["script"] = [["warn", [{"v": None} if r.random() < 0.8 else {"x": [r.choice(["ValueError", "OSError"]), "warned"]}]]]
        raw = bytes(r.choice([r.randrange(256), 251, 255, 0, 32]) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 6, 8, 12, 57, 60])))
        if name in ("encode", "decode"):
            objs += [cls.file(r, name), cls.array(raw[:6]), cls.obj(r, raw[:6])]
            args = [{"o": 1}, {"o": r.choice([1, 1, 3])}]
            return {"mod": "textlibs", "fn": "base64.eff", "name": name, "args": args, "objs": objs}
        if "decode" in name:
            enc = {"b32decode": base64.b32encode, "b32hexdecode": base64.b32hexencode, "b16decode": base64.b16encode, "a85decode": base64.a85encode,
                   "b85decode": base64.b85encode, "z85decode": base64.z85encode}.get(name, base64.b64encode)
            t = enc(raw)
            t = r.choice([t, t, t.lower(), t.replace(b"+", b"-").replace(b"/", b"_"), t.rstrip(b"="), t[:4] + b"\n" + t[4:]])
            raw = bytes(x for x in Codec.corrupt(r, t, Codec.B64) if x < 256) if r.random() < 0.4 else t
        args = [cls.val(r, objs, "d", raw)]
        for k in cls.OPTS[name]:
            mem = {"a": [45, 95], "m": [76], "g": r.choice([[], [10], [10, 61], [97, 98, 99], [32, 45]])}.get(k, [])
            args.append("-" if r.random() < 0.35 else cls.val(r, objs, k, mem))
        while len(objs) < 4:
            objs.append(cls.array(raw[:4]))
        for o in objs[1:]:  # an __radd__ may give any object
            for op, l in o["script"]:
                if op == "radd" and r.random() < 0.4:
                    l[0] = {"v": r.choice([None, {"s": [65]}, {"o": r.randrange(1, len(objs))}, True, 7])}
        return {"mod": "textlibs", "fn": "base64.eff", "name": name, "args": args, "objs": objs}

    @staticmethod
    def show(v):
        if isinstance(v, str):
            return "s[" + ",".join(str(ord(x)) for x in v) + "]"
        if type(v) is bytes:
            return "b[" + ",".join(map(str, v)) + "]"
        return repr(v)

    @classmethod
    def run(cls, c):
        log, objs, meta = [], [], c["objs"]

        def dec(v):
            if isinstance(v, dict):
                return "".join(map(chr, v["s"])) if "s" in v else bytes(v["b"]) if "b" in v else objs[v["o"]]
            return v

        def act(i, op, args=""):
            log.append(f"{op}{i}({args})")
            q = scripts[i][op]
            a = q.pop(0) if len(q) > 1 else q[0]
            if "poke" in a:
                o, k, b = a["poke"]
                if k < len(mems[o]):
                    mems[o][k] = b
            if "x" in a:
                if a["x"][0] == "UnicodeEncodeError":
                    raise UnicodeEncodeError("ascii", "x", 0, 1, "boom")
                raise cls.EXC[a["x"][0]](a["x"][1])
            return dec(a["v"])

        def make(i, m):
            mem = mems[i]
            if m["array"]:
                return mem
            d = {}

            def meth(name, op, show=lambda *a: ""):
                d[name] = lambda self, *a, **k: act(i, op, show(*a, **k))
            meth("__len__", "len")
            meth("__bool__", "bool")
            meth("__index__", "index")
            meth("__repr__", "repr")
            meth("__contains__", "contains", str)
            meth("__lt__", "lt", str)
            meth("__floordiv__", "floordiv", str)
            meth("__neg__", "neg")
            meth("__radd__", "radd", lambda a: cls.show(a)[1:])
            meth("__iadd__", "iadd", cls.show)
            meth("encode", "encode", str)
            meth("upper", "upper")
            meth("read", "read", str)
            meth("readline", "readline")
            meth("write", "write", cls.show)

            def translate(self, table, delete=None):
                if table is None:
                    return act(i, "delete", "[" + ",".join(map(str, delete)) + "]")
                return act(i, "translate", "[" + ",".join(f"{j},{b}" for j, b in enumerate(table) if j != b) + "]")
            d["translate"] = translate
            if m["hasBuf"]:
                def buffer(self, flags):
                    act(i, "buf", "full" if flags & 4 else "simple")
                    v, f = memoryview(mem), chr(m["fmt"][0])
                    if m["ndim"] == 2:
                        return v.cast(f, (2, len(mem) // 2))
                    return v if f == "B" else v.cast(f)
                d["__buffer__"] = buffer
            if m["claim"] != "real":
                d["__class__"] = property(lambda self: {"str": str, "bytearray": bytearray, "bytes": bytes}[m["claim"]])
            return type("".join(map(chr, m["name"])), (), d)()

        mems = [bytearray(m["mem"]) for m in meta]
        scripts = [{k: list(v) for k, v in m["script"]} for m in meta]
        objs.extend(make(i, m) for i, m in enumerate(meta))
        ids = {id(o): i for i, o in enumerate(objs)}
        names = cls.KW.get(c["name"], [])
        args = [dec(v) if v != "-" else v for v in c["args"]]

        def body():
            f = getattr(base64, c["name"])
            if c["name"] in ("encode", "decode"):
                return f(*args)
            v = f(args[0], **{k: a for k, a in zip(names, args[1:]) if not (isinstance(a, str) and a == "-")})
            if c["name"] == "_bytes_from_decode_data":
                return f"o{ids[id(v)]}" if id(v) in ids else {"b": list(v)}
            return None if v is None else list(v)

        def warn(text, category, stacklevel=1):
            act(0, "warn", f"{category.__name__},{text},{stacklevel}")

        saved, warnings.warn = warnings.warn, warn
        try:
            res = common.py_result(body)
        finally:
            warnings.warn = saved
        return {"ok": {"r": res, "log": log, "mem": [list(m) for m in mems]}}


@area("base64", 3)
class Base64Area(Codec):
    @classmethod
    def gen(cls, r):
        if r.random() < 0.5:
            return B64Eff.gen(r)
        d = cls.raw(r)
        fn = r.choice(["b64encode", "b64decode", "b64decode", "urlsafe_b64encode", "urlsafe_b64decode", "b32encode",
                       "b32hexencode", "b32decode", "b32decode", "b32decode", "b32hexdecode",
                       "b32hexdecode", "b16encode", "b16decode", "b16decode", "a85encode", "a85decode",
                       "a85decode", "b85encode", "b85decode", "b85decode", "z85encode", "z85decode", "z85decode",
                       "encodebytes", "decodebytes", "encode_file", "encode_file", "decode_file", "decode_file",
                       "standard_b64encode", "standard_b64decode", "input_check", "main_select", "any", "any"])
        c = {"mod": "textlibs", "fn": "base64." + fn}
        raw = bytes(d)
        if r.random() < 0.3:
            d = [r.choice([0, 0, 32, 32, 255]) for _ in range(r.choice([1, 2, 3, 4, 5, 7, 8, 9]))]
            raw = bytes(d)
        ig = r.choice([None, None, {"b": []}, {"b": [10]}, {"b": [10, 32]}, {"b": [61]}, {"b": [97, 98]}])
        if fn == "b64encode":
            c.update(d=d, alt=r.choice([None, None, {"b": [45, 95]}, {"b": [42, 33]}, {"b": [45]}, {"b": []}]), padded=r.random() < 0.7,
                     wrapcol=r.choice([0, 0, 0, 1, 3, 4, 5, 8, 76, -1, 2**64]))
            return c
        if fn == "a85encode":
            c.update(d=d, foldspaces=r.random() < 0.5, pad=r.random() < 0.3, adobe=r.random() < 0.4,
                     wrapcol=r.choice([0, 0, 1, 2, 3, 5, 7, 76, -1, -5]))
            return c
        if fn == "a85decode":
            fold, adobe = r.random() < 0.5, r.random() < 0.4
            t = base64.a85encode(raw, foldspaces=fold, adobe=r.random() < 0.8 if adobe else False,
                                 wrapcol=r.choice([0, 0, 3, 7]))
            b = list(t) if r.random() < 0.4 else cls.corrupt(r, t, b"!uvzyxs~<> \t\n")
            if r.random() < 0.1:
                b = r.choice([[60, 126, 62], [126, 62], [60, 126, 126, 62], [117] * 5, [115, 56, 87, 45, 34], [33]])
            c.update(d=cls.wrap(r, b), foldspaces=fold, adobe=adobe, canonical=r.random() < 0.3,
                     ignore=r.choice([[32, 9, 10, 13, 11], [32, 9, 10, 13, 11], [], [122], [117, 10]]))
            return c
        if fn == "b85encode":
            c.update(d=d, pad=r.random() < 0.4, wrapcol=r.choice([0, 0, 1, 5, 7, 10, -1]))
            return c
        if fn == "z85encode":
            c.update(d=d, pad=r.random() < 0.4, wrapcol=r.choice([0, 0, 1, 5, 7, 10, -1]))
            return c
        if fn == "b85decode":
            b = list(base64.b85encode(raw, pad=r.random() < 0.3))
            b = b if r.random() < 0.4 else cls.corrupt(r, b, b"~}|0Az ,.")
            if r.random() < 0.1:
                b = r.choice([[126] * 5, [124, 78, 115, 67, 48], [124, 78, 115, 67, 47], [48], [0]])
            c["d"] = cls.wrap(r, b)
            c.update(ig=ig, canonical=r.random() < 0.3)
            return c
        if fn == "z85decode":
            b = list(base64.z85encode(raw))
            c["d"] = cls.wrap(r, b if r.random() < 0.4 else cls.corrupt(r, b, b";_`|~#%0 "))
            c.update(ig=ig, canonical=r.random() < 0.3)
            return c
        if fn == "any":
            c["name"] = r.choice(["b64encode", "standard_b64encode", "urlsafe_b64encode", "b32encode", "b32hexencode", "b16encode",
                                  "a85encode", "b85encode", "z85encode", "encodebytes", "decodebytes"])
            c["d"] = bad_data(r)
            return c
        if fn == "encode_file":
            c["d"] = [r.randrange(256) for _ in range(r.choice([0, 1, 10, 56, 57, 58, 113, 114, 115, 200]))]
            c["reads"] = []
            for _ in range(r.choice([0, 0, 1, 2, 4, 8])):
                c["reads"].append(r.choice([{"give": r.choice([0, 1, 2, 10, 56, 57, 100])}, {"give": 3}, {"give": 20},
                                            {"raise": ["ValueError", "boom"]}]))
            c["writes"] = [r.choice([None, None, None, {"raise": ["OSError", "boom"]}]) for _ in range(r.choice([0, 0, 1, 2]))]
            return c
        if fn == "decode_file":
            t = base64.encodebytes(bytes(r.randrange(256) for _ in range(r.choice([0, 3, 57, 60, 120]))))
            lines = [list(x) for x in t.splitlines(True)]
            if r.random() < 0.3 and lines:
                lines[r.randrange(len(lines))] = [33, 61]
            if r.random() < 0.2:
                lines.insert(r.randint(0, len(lines)), {"raise": ["ValueError", "boom"]})
            if r.random() < 0.15:
                lines.insert(r.randint(0, len(lines)), [])
            c["lines"] = lines
            c["writes"] = [r.choice([None, None, {"raise": ["OSError", "boom"]}]) for _ in range(r.choice([0, 0, 1, 2]))]
            return c
        if fn == "encodebytes":
            c["d"] = [r.randrange(256) for _ in range(r.choice([0, 1, 56, 57, 58, 113, 114, 115, 200]))]
            return c
        if fn == "decodebytes":
            t = base64.encodebytes(bytes(r.randrange(256) for _ in range(r.choice([0, 3, 57, 60, 120]))))
            c["d"] = list(t) if r.random() < 0.5 else cls.corrupt(r, t, cls.B64 + b"\n")
            c["d"] = [x if x < 256 else 0 for x in c["d"]]
            return c
        if fn == "standard_b64encode":
            c["d"] = d
            return c
        if fn == "standard_b64decode":
            c["d"] = cls.wrap(r, cls.corrupt(r, base64.b64encode(raw), cls.B64))
            return c
        if fn == "input_check":
            c.update(r.choice([{"kind": "none", "cls": "str"}, {"kind": "none", "cls": "int"},
                               {"kind": "view", "format": "i", "ndim": 1, "cls": "array"},
                               {"kind": "view", "format": "B", "ndim": 2, "cls": "memoryview"},
                               {"kind": "view", "format": "B", "ndim": 1, "cls": "bytes"},
                               {"kind": "view", "format": "b", "ndim": 1, "cls": "memoryview"},
                               {"kind": "view", "format": "c", "ndim": 1, "cls": "memoryview"}]))
            return c
        if fn == "main_select":
            c["flags"] = [r.choice(["-e", "-d", "-u", "-h"]) for _ in range(r.randrange(0, 4))]
            return c
        if fn == "b64decode":
            c["validate"] = r.random() < 0.5
            alt = r.choice([None, None, {"b": [45, 95]}, {"s": [45, 95]}, {"b": [42, 33]}, {"b": [45]}])
            t = base64.b64encode(raw)
            if alt is not None and len(data_dec(alt)) == 2:
                a = data_dec(alt)
                a = a.encode() if isinstance(a, str) else a
                t = base64.b64encode(raw, a)
            c["alt"] = alt
            c["d"] = cls.wrap(r, cls.corrupt(r, t, cls.B64))
            if r.random() < 0.5:
                c.update(validate=r.choice([None, True, False]), padded=r.random() < 0.7, ig=ig, canonical=r.random() < 0.3)
        elif fn == "urlsafe_b64encode":
            c.update(d=d, padded=r.random() < 0.7)
        elif fn == "urlsafe_b64decode":
            c["d"] = cls.wrap(r, cls.corrupt(r, base64.urlsafe_b64encode(raw), cls.B64 + b"-_"))
            c["padded"] = r.random() < 0.3
        elif fn in ("b32encode", "b32hexencode"):
            c.update(d=d, padded=r.random() < 0.7, wrapcol=r.choice([0, 0, 1, 8, 9, 16, -1]))
        elif fn in ("b32decode", "b32hexdecode"):
            hexa = fn == "b32hexdecode"
            t = (base64.b32hexencode if hexa else base64.b32encode)(raw)
            if r.random() < 0.3:
                t = t.lower()
            c["casefold"] = r.random() < 0.5
            alpha = cls.B32H if hexa else cls.B32
            c["d"] = cls.wrap(r, t if r.random() < 0.3 else cls.corrupt(r, t, alpha))
            if not hexa:
                c["map01"] = r.choice([None, None, None, {"b": [76]}, {"s": [73]}, {"b": [76, 76]}])
            c.update(padded=r.random() < 0.7, ig=ig, canonical=r.random() < 0.3)
        elif fn == "b16encode":
            c.update(d=d, wrapcol=r.choice([0, 0, 1, 2, 3, 4, 5, 8, -1, 2**64]))
        elif fn == "b16decode":
            t = base64.b16encode(raw)
            if r.random() < 0.3:
                t = t.lower()
            c["casefold"] = r.random() < 0.5
            c["d"] = cls.wrap(r, t if r.random() < 0.3 else cls.corrupt(r, t, b"0123456789ABCDEFabcdef"))
            c["ig"] = ig
        else:
            c["d"] = d
        return c

    @classmethod
    def run(cls, c):
        if c["fn"] == "base64.eff":
            return B64Eff.run(c)
        fn = c["fn"].split(".")[1]

        def body():
            if fn == "input_check":
                return _type_check_probe(c)
            if fn == "main_select":
                return _main_probe(c["flags"])
            if fn == "any":
                return list(getattr(base64, c["name"])(data_dec(c["d"])))
            if fn in ("encode_file", "decode_file"):
                f = file_read(c)
                try:
                    (base64.encode if fn == "encode_file" else base64.decode)(f, f)
                    res = {"ok": None}
                except Exception as e:
                    res = {"exc": type(e).__name__, "msg": str(e)}
                return {"written": f.written, "res": res}
            f = getattr(base64, fn)
            if fn == "b64encode":
                return list(f(bytes(c["d"]), altchars=data_dec(c.get("alt")), padded=c["padded"], wrapcol=c["wrapcol"]))
            if fn == "urlsafe_b64encode":
                return list(f(bytes(c["d"]), padded=c["padded"]))
            if fn in ("b32encode", "b32hexencode"):
                return list(f(bytes(c["d"]), padded=c["padded"], wrapcol=c["wrapcol"]))
            if fn == "b16encode":
                return list(f(bytes(c["d"]), wrapcol=c["wrapcol"]))
            if fn == "z85encode":
                return list(f(bytes(c["d"]), pad=c["pad"], wrapcol=c["wrapcol"]))
            if fn == "a85encode":
                return list(f(bytes(c["d"]), foldspaces=c["foldspaces"], wrapcol=c["wrapcol"], pad=c["pad"],
                              adobe=c["adobe"]))
            if fn == "a85decode":
                return list(f(data_dec(c["d"]), foldspaces=c["foldspaces"], adobe=c["adobe"],
                              ignorechars=bytes(c["ignore"]), canonical=c["canonical"]))
            if fn == "b85encode":
                return list(f(bytes(c["d"]), pad=c["pad"], wrapcol=c["wrapcol"]))
            if fn in ("b85decode", "z85decode"):
                return list(f(data_dec(c["d"]), **kw_of(c, ["ig", "canonical"])))
            if fn == "standard_b64decode":
                return list(f(data_dec(c["d"])))
            if fn == "decodebytes":
                return list(f(bytes(c["d"])))
            if fn == "b64decode":
                return list(f(data_dec(c["d"]), altchars=data_dec(c.get("alt")), **kw_of(c, ["validate", "padded", "ig", "canonical"])))
            if fn == "urlsafe_b64decode":
                return list(f(data_dec(c["d"]), padded=c["padded"]))
            if fn == "b32decode":
                return list(f(data_dec(c["d"]), casefold=c["casefold"], map01=data_dec(c.get("map01")), **kw_of(c, ["padded", "ig", "canonical"])))
            if fn == "b32hexdecode":
                return list(f(data_dec(c["d"]), casefold=c["casefold"], **kw_of(c, ["padded", "ig", "canonical"])))
            if fn == "b16decode":
                return list(f(data_dec(c["d"]), casefold=c["casefold"], **kw_of(c, ["ig"])))
            return list(f(bytes(c["d"])))

        return common.py_result(body)


def _type_check_probe(c):
    if c["kind"] == "none":
        arg = "x" if c["cls"] == "str" else 3
    elif c["format"] == "i":
        arg = array.array("i", [1])
    elif c["ndim"] == 2:
        arg = memoryview(bytes(4)).cast("B", (2, 2))
    elif c["cls"] == "bytes":
        arg = b"a"
    else:
        arg = memoryview(b"a").cast(c["format"])
    base64._input_type_check(arg)
    return None


def _main_probe(flags):
    """Which function `main` runs, with the two callees replaced by recorders."""
    seen = []
    saved = base64.encode, base64.decode, sys.argv, sys.stdin, sys.stdout
    with tempfile.NamedTemporaryFile() as tf:
        base64.encode = lambda i, o: seen.append("encode")
        base64.decode = lambda i, o: seen.append("decode")
        sys.argv = ["base64"] + flags + [tf.name]
        sys.stdout = io.TextIOWrapper(io.BytesIO())
        try:
            base64.main()
        finally:
            base64.encode, base64.decode, sys.argv, sys.stdin, sys.stdout = saved
    return seen[0] if seen else None


# ---- csv -------------------------------------------------------------------

import csv
import _csv
import json
from mend_operator_diff import class_name
import textlibs_csv_obj as csv_objs
import textlibs_csv_dia as csv_dia


def cps(t):
    return [ord(c) for c in t]


def txt(l):
    return "".join(map(chr, l))


class NotNum:
    def __init__(self, t):
        self.t = t

    def __str__(self):
        return self.t


class CsvCtx:
    reader = None
    writer = None


EXCS = {"ValueError": ValueError, "TypeError": TypeError, "ZeroDivisionError": ZeroDivisionError,
        "AttributeError": AttributeError, "OSError": OSError}


def mk_exc(x):
    return EXCS[x[0]](x[1])


def run_eff(e, ctx):
    try:
        if e["e"] == "advance":
            next(ctx.reader)
        elif e["e"] == "limit":
            csv.field_size_limit(csv_obj(e["n"], ctx))
        else:
            ctx.writer.writerow(csv_obj(e["row"], ctx))
    except Exception:
        pass


class Scripted:
    def __init__(self, steps, ctx):
        self.steps, self.ctx, self.i = steps, ctx, 0

    def __iter__(self):
        return self

    def __next__(self):
        while self.i < len(self.steps):
            st = self.steps[self.i]
            self.i += 1
            if "s" in st:
                return txt(st["s"])
            k = st.get("k")
            if k == "eff":
                run_eff(st["e"], self.ctx)
            elif k == "ret":
                return csv_obj(st["o"], self.ctx)
            elif k == "raise":
                raise mk_exc(st["x"])
            elif k == "stop":
                raise StopIteration
            else:
                return 7
        raise StopIteration


def key_hash(k):
    if k is None:
        return 12345
    if "hash" in k:
        raise mk_exc(k["hash"])
    if "eq" in k:
        return hash("excel")
    return hash(txt(k["k"]))


def key_eq(k, other):
    if k is None:
        return False
    if "eq" in k:
        raise mk_exc(k["eq"])
    return isinstance(other, str) and txt(k["k"]) == other


class Other:
    __module__ = "m"

    def __init__(self, spec, ctx):
        self.__dict__["_spec"], self.__dict__["_ctx"] = spec, ctx

    def __bool__(self):
        t = self._spec["truth"]
        if "raise" in t:
            raise mk_exc(t["raise"])
        return t["ok"]

    def __hash__(self):
        return key_hash(self._spec["key"])

    def __eq__(self, other):
        return key_eq(self._spec["key"], other)

    def __getattr__(self, n):
        for k, v in self._spec["attrs"]:
            if k == n:
                if "raise" in v:
                    raise mk_exc(v["raise"])
                return csv_obj(v["ok"], self._ctx)
        raise AttributeError(n)

    def __str__(self):
        st = self._spec["str"]
        for e in st["effs"]:
            run_eff(e, self._ctx)
        if "raise" in st["res"]:
            raise mk_exc(st["res"]["raise"])
        return txt(st["res"]["ok"])

    def __iter__(self):
        it = self._spec["iter"]
        if "raise" in it:
            raise mk_exc(it["raise"])
        return Scripted(it["ok"], self._ctx)


class OtherNum(Other):
    def __float__(self):
        return 1.0


OtherNum.__qualname__ = OtherNum.__name__ = "Other"
OtherNum.__module__ = "m"


class Sub(str):
    __module__ = "m"

    def __new__(cls, t, key):
        o = super().__new__(cls, t)
        o.key = key
        return o

    def __hash__(self):
        return key_hash(self.key)

    def __eq__(self, other):
        return key_eq(self.key, other)


def _no_call(self):
    raise AssertionError("PyNumber_Check calls nothing")


# str subclasses for which PyNumber_Check holds
NumSub = [type("Sub", (Sub,), {"__module__": "m", n: _no_call}) for n in ("__float__", "__index__", "__int__")]


class WriteFn:
    def __init__(self, calls, ctx):
        self.calls, self.ctx, self.i = calls, ctx, 0

    def __call__(self, line):
        self.ctx.written.append(cps(line))
        if self.i >= len(self.calls):
            return None
        c = self.calls[self.i]
        self.i += 1
        for e in c["effs"]:
            run_eff(e, self.ctx)
        if "raise" in c["res"]:
            raise mk_exc(c["res"]["raise"])
        return csv_obj(c["res"]["ok"], self.ctx)


def csv_obj(j, ctx=None):
    if j is None:
        return None
    if "s" in j:
        return txt(j["s"])
    if "i" in j:
        return j["i"]
    if "big" in j:
        return 10**4400
    if "b" in j:
        return j["b"]
    if "sub" in j:
        return (NumSub[j["num"]] if "num" in j else Sub)(txt(j["sub"]), j["key"])
    if "dsub" in j:
        return mk_dsub(j["dsub"], ctx)
    if "d" in j:
        return csv.get_dialect(txt(j["d"]))
    if "cls" in j:
        return getattr(csv, j["cls"])
    if "func" in j:
        return WriteFn(j["func"], ctx)
    if "spec" in j:
        cls = OtherNum if j["spec"]["num"] else Other
        if "tn" in j["spec"]:
            cls = type(j["spec"]["tn"], (cls,), {"__module__": "m"})
        return cls(j["spec"], ctx)
    if "fl" in j:
        return float(j["fl"])
    return {"list": [], "float": 1.5, "bytes": b"x"}.get(j["o"], [])


def uni_db_of(s):
    """The Unicode database `complex()` consults, for the characters of s."""
    import unicodedata
    sp = sorted({ord(c) for c in s if ord(c) >= 127 and c.isspace()})
    dec = sorted({(ord(c), unicodedata.decimal(c)) for c in s
                  if ord(c) >= 127 and unicodedata.decimal(c, None) is not None})
    return {"sp": sp, "dec": [list(p) for p in dec]}


def in_child(fn):
    """Run fn in a forked child: a segfault is a result here, not the end of the run."""
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        try:
            out = fn()
        except BaseException as e:
            out = {"exc": type(e).__name__, "msg": str(e)}
        os.write(wr, json.dumps(out).encode())
        os._exit(0)
    os.close(wr)
    buf = b""
    while True:
        chunk = os.read(rd, 65536)
        if not chunk:
            break
        buf += chunk
    os.close(rd)
    _, status = os.waitpid(pid, 0)
    if os.WIFSIGNALED(status) or not buf:
        return {"exc": "SegmentationFault", "msg": ""}
    return json.loads(buf)


def enc_ret(x):
    if x is None:
        return None
    if type(x) is str:
        return {"s": cps(x)}
    if type(x) is bool:
        return {"b": x}
    if type(x) is int:
        return {"i": x}
    return {"obj": None}


def csv_kw(c, ctx=None):
    return {k: csv_obj(v, ctx) for k, v in c["args"].items()}


def csv_src(c, ctx=None):
    v = c.get("src")
    if v is None:
        return ()
    return (txt(v),) if isinstance(v, list) else (csv_obj(v, ctx),)


def mk_dsub(spec, ctx):
    """An instance of a `_csv.Dialect` subclass: its class attributes, and what `__init__` does when
    `type_call` runs it again."""
    ns = {"__module__": "m"}

    def raiser(exc):
        def f(self, *a):
            raise mk_exc(exc)
        return f
    for name, res in spec["attrs"]:
        if name.startswith("__reduce"):
            ns[name] = raiser(res["raise"]) if "raise" in res else (lambda self, *a: None)
        elif "raise" in res:
            ns[name] = property(raiser(res["raise"]))
        else:
            ns[name] = csv_obj(res["ok"], ctx)
    init = spec["init"]

    def __init__(self, *a, **k):
        if getattr(self, "_ready", False) and "raise" in init:
            raise mk_exc(init["raise"])
    ns["__init__"] = __init__
    inst = type("DSub", (_csv.Dialect,), ns)(**{k: csv_obj(v, ctx) for k, v in spec["base"]})
    inst._ready = True
    return inst


class Hook:
    """An object whose `__bool__` changes the registry, inside `_call_dialect`."""

    def __init__(self, ops, ctx):
        self.ops, self.ctx = ops, ctx

    def __bool__(self):
        for d in self.ops:
            try:
                n = csv_obj(d["name"], self.ctx)
                if d["op"] == "reg":
                    csv.register_dialect(n, delimiter=";")
                else:
                    csv.unregister_dialect(n)
            except Exception:
                pass
        return True


def enc_dialect(d):
    """The C fields, through `_csv.Dialect`'s own descriptors, whatever a subclass shadows."""
    ch = lambda x: None if x is None else cps(x)
    g = lambda n: getattr(_csv.Dialect, n).__get__(d)
    return {"delimiter": ch(g("delimiter")), "doublequote": bool(g("doublequote")), "escapechar": ch(g("escapechar")),
            "lineterminator": cps(g("lineterminator")), "quotechar": ch(g("quotechar")), "quoting": int(g("quoting")),
            "skipinitialspace": bool(g("skipinitialspace")), "strict": bool(g("strict"))}


def enc_field(x):
    if x is None:
        return None
    if isinstance(x, str):
        return {"s": cps(x)}
    return {"f": float_bits(x)}


def norm_msg(m):
    if m.startswith("could not convert"):
        return "~could not convert string to float: "
    if "unexpected keyword argument" in m:
        return "~this function got an unexpected keyword argument"
    if m.startswith("dict contains fields"):
        return "~dict contains fields not in fieldnames"
    if m.startswith("extrasaction"):
        return "~extrasaction must be 'raise' or 'ignore'"
    if m.startswith("zip("):
        return "~zip() argument must support iteration"
    return m


def norm_exc(e):
    return [type(e).__name__, norm_msg(str(e))]


def spec_obj(r, depth=0):
    """A random object with fallible behaviour; the Lean side builds the same thing."""
    x = lambda: [r.choice(["ValueError", "TypeError", "ZeroDivisionError", "OSError"]), "boom"]
    res = lambda ok, p=0.25: {"raise": x()} if r.random() < p else {"ok": ok}
    attrs = []
    return {"o": "Other", "spec": {
        "truth": res(r.random() < 0.5),
        "key": r.choice([None, None, {"hash": x()}, {"eq": x()}, {"k": cps("excel")}]),
        "attrs": attrs, "num": r.random() < 0.3,
        "str": {"effs": [], "res": res(cps(r.choice(["", "s", "a,b", '"', "12"])))},
        "iter": res([], 0.5)}}


def csv_names(r, j):
    """Class names of 98 to 300 bytes for some of the objects in a case: the messages cut them."""
    if isinstance(j, dict):
        if j.get("o") == "Other" and "spec" in j and r.random() < 0.3:
            j["spec"]["tn"] = class_name(r)
        for v in j.values():
            csv_names(r, v)
    elif isinstance(j, list):
        for v in j:
            csv_names(r, v)


@area("csv", 6)
class CsvArea:
    CHARS = [",", ";", "\t", " ", "|", "x", "'", '"', "\\", "\r", "\n", "=", "\xe9", "€", "\U0001f600"]
    TEXT = 'ab, "\'\\\t|;x1 \r\n'

    @classmethod
    def jchar(cls, r):
        return {"s": cps(r.choice(cls.CHARS))}

    @classmethod
    def args(cls, r, valid):
        a = {}
        if r.random() < 0.6:
            a["delimiter"] = {"s": cps(r.choice([",", ";", "\t", " ", "|", "x"]))}
        if r.random() < 0.5:
            a["quotechar"] = r.choice([None, {"s": cps('"')}, {"s": cps("'")}, {"s": cps("|")}])
        if r.random() < 0.5:
            a["escapechar"] = r.choice([None, {"s": cps("\\")}, {"s": cps("x")}, {"s": cps("|")}])
        if r.random() < 0.5:
            a["doublequote"] = {"b": r.random() < 0.5}
        if r.random() < 0.5:
            a["skipinitialspace"] = {"b": r.random() < 0.5}
        if r.random() < 0.5:
            a["strict"] = {"b": r.random() < 0.5}
        if r.random() < 0.6:
            a["quoting"] = {"i": r.randrange(6)}
        if r.random() < 0.4:
            a["lineterminator"] = {"s": cps(r.choice(["\r\n", "\n", "\r", "|", "", "xy", "\r\r"]))}
        if not valid and r.random() < 0.7:
            k = r.choice(["delimiter", "quotechar", "escapechar", "lineterminator", "quoting", "doublequote"])
            a[k] = r.choice([None, {"s": []}, {"s": cps("ab")}, {"i": 3}, {"i": 7}, {"i": -1}, {"i": 2**40}, {"b": True},
                             {"o": "list", "t": False}, {"o": "float", "t": True}, {"o": "bytes", "t": True},
                             {"s": cps("\r")}, {"s": cps("\n")}, {"s": cps(" ")}, {"s": cps(",")}, {"s": cps('"')}])
        return a

    @classmethod
    def valid_args(cls, r):
        for _ in range(40):
            a = cls.args(r, True)
            try:
                csv.reader([], **csv_kw({"args": a}))
                return a
            except Exception:
                pass
        return {}

    @classmethod
    def text(cls, r, numeric):
        if numeric and r.random() < 0.6:
            return r.choice(["1", "2.5", "-3", "1e5", "0", " 4", "5 ", ".5", "5.", "1_000", "inf", "-Infinity", "nan",
                             "1e400", "1e-400", "0.1", "abc", "", "1__0", "_1", "1_", "+7", "e5", ".", "1e", "1e+2",
                             "9007199254740993", "123456789012345678901234567890", "\U00010d40", "\U000116da", "\U00010d41\U00010d42"])
        pool = cls.TEXT if numeric else cls.TEXT + "\xe9€"
        return "".join(r.choice(pool) for _ in range(r.choice([0, 0, 1, 1, 2, 3, 5, 8])))

    SNIFF = ['a', 'b', '1', ',', ';', '\t', ' ', '"', "'", '\n', '\n', '\r\n', '\r', '|', ':', 'x y', '""', '1.5', ',"', '",', ';"',
             '";', "'\n", "\n'", '\n"', '"\n', ', "', '\xe9', "''", '\\', ', ']

    @classmethod
    def gen_sniff(cls, r):
        if r.random() < 0.3:
            # rows with a common shape, over more than one chunk
            row = "".join(r.choice(cls.SNIFF) for _ in range(r.randint(1, 8))).replace("\n", "").replace("\r", "")
            alt = "".join(r.choice(cls.SNIFF) for _ in range(r.randint(1, 8))).replace("\n", "").replace("\r", "")
            s = "\n".join(r.choice([row, row, row, alt]) for _ in range(r.choice([2, 3, 9, 10, 11, 12, 25])))
        else:
            s = "".join(r.choice(cls.SNIFF) for _ in range(r.randint(0, 16)))
        return {"mod": "textlibs", "fn": "csv.sniff", "s": cps(s),
                "delims": r.choice([None, None, None, cps(",;"), cps(","), cps("\t"), cps("abc"), cps(":|"), cps('"'), []])}

    HH_CELLS = ["1", "1j", "nan", "inf", "1e5", "0x10", " 1 ", "1_0", "-2.5", "j", "-J", "(1+2j)", "( 1 )", "1e400",
                "+1-2j", "infinity", "abc", "", "x", "name", "id", "i", "\u0661", "\xa01", "1\xa0", "1__0", "(1", "a b",
                '"q,1"', '"2"', '""', "e", "12", "123", "\U0001f600", "1e", "-", "+j", "nanj", "1 j", '"ab"', '"x y"', '"1j"']

    @classmethod
    def gen_has_header(cls, r):
        """Samples for Sniffer.has_header: numeric-looking columns, ragged rows, more than 21 rows."""
        width = r.choice([1, 2, 2, 3, 3, 3, 4])
        pool = r.sample(cls.HH_CELLS, r.randint(2, 10))
        def row(w):
            return ",".join(r.choice(pool) for _ in range(w))
        header = r.choice([row(width), ",".join(r.choice(["a", "name", "i", "j", "inf", "1", "xy", "J", "nan", ""])
                                                 for _ in range(width))])
        typed = r.random() < 0.15
        if typed:
            # QUOTE_STRINGS / QUOTE_NOTNULL: float and None cells reach len() and complex()
            pool = ['"ab"', '"cd"', '"xy"', '""', '"1"']
            header = ",".join(r.choice(["1", "", "2.5", '"h"', '"hh"']) for _ in range(width))
        n = r.choice([0, 1, 2, 3, 3, 5, 8, 20, 21, 22, 23, 30])
        rows = [header]
        for _ in range(n):
            w = width if r.random() < 0.8 else r.choice([max(0, width - 1), width + 1, 0])
            rows.append(row(w))
        nl = r.choice(["\n", "\n", "\n", "\r\n", "\r"])
        s = nl.join(rows) + r.choice([nl, nl, ""])
        if r.random() < 0.1:
            s = "".join(r.choice(cls.SNIFF) for _ in range(r.randint(0, 12)))
        c = {"mod": "textlibs", "fn": "csv.has_header", "s": cps(s),
             "limit": r.choice([131072] * 8 + [3, 0]), "db": uni_db_of(s)}
        x = r.random()
        if typed:
            c["sniff"] = {"ok": {"dsub": {"base": [["quoting", {"i": r.choice([4, 5])}]], "attrs": [], "init": {"ok": None}}}}
        elif x < 0.5:
            c["sniff"] = None
        elif x < 0.6:
            c["sniff"] = {"raise": r.choice([["ValueError", "boom"], ["TypeError", "boom"]])}
        else:
            q = {"i": r.choice([0, 1, 2, 3, 4, 5])}
            c["sniff"] = {"ok": r.choice([
                {"cls": "excel"}, {"cls": "unix_dialect"}, {"cls": "excel_tab"}, {"d": cps("excel")}, {"s": cps("excel")},
                {"s": cps("nope")}, None, {"i": 1},
                {"dsub": {"base": [["quoting", q]], "attrs": [], "init": {"ok": None}}},
                {"dsub": {"base": [["quoting", q]], "attrs": [], "init": {"ok": None}}},
                {"dsub": {"base": [["quoting", {"i": 4}]], "attrs": [], "init": {"ok": None}}},
                {"dsub": {"base": [["quoting", {"i": 5}]], "attrs": [], "init": {"ok": None}}},
                {"dsub": {"base": [["quoting", q], ["skipinitialspace", {"b": True}]], "attrs": [], "init": {"ok": None}}},
                {"dsub": {"base": [["strict", {"b": True}]], "attrs": [], "init": {"ok": None}}},
                cls.dsub(r), spec_obj(r)])}
        return c

    @classmethod
    def run_has_header(cls, c):
        spec = c["sniff"]

        def body():
            old = csv.field_size_limit(c["limit"])
            try:
                if spec is None:
                    sn = csv.Sniffer()
                else:
                    class S(csv.Sniffer):
                        def sniff(self, sample, delimiters=None):
                            if "raise" in spec:
                                raise mk_exc(spec["raise"])
                            return csv_obj(spec["ok"], CsvCtx())
                    sn = S()
                return sn.has_header(txt(c["s"]))
            finally:
                csv.field_size_limit(old)
        return common.py_result(body)

    @classmethod
    def dsub(cls, r):
        exc = r.choice([["ValueError", "boom"], ["TypeError", "DSub.__init__() takes 1 positional argument but 2 were given"]])
        base = r.choice([[], [], [["delimiter", {"s": cps(";")}]], [["lineterminator", {"s": cps("\n")}]],
                         [["lineterminator", {"sub": cps("\r"), "key": None}]], [["quotechar", None]], [["quoting", {"i": 1}]]])
        pool = [["delimiter", {"ok": {"s": cps("|")}}], ["delimiter", {"raise": ["ValueError", "boom"]}], ["quotechar", {"ok": None}],
                ["strict", {"ok": {"b": True}}], ["quoting", {"ok": {"i": 3}}], ["lineterminator", {"ok": {"s": cps("\n")}}],
                ["doublequote", {"raise": ["TypeError", "boom"]}], ["delimiter", {"ok": {"i": 1}}], ["__reduce__", {"ok": None}],
                ["__reduce_ex__", {"raise": ["ValueError", "boom"]}]]
        attrs = {}
        for x in r.sample(pool, r.choice([0, 0, 1, 2, 3])):
            attrs[x[0]] = x[1]
        return {"dsub": {"base": base, "attrs": [[k, v] for k, v in attrs.items()],
                         "init": r.choice([{"ok": None}, {"ok": None}, {"raise": exc}])}}

    @classmethod
    def gen_dobj(cls, r):
        names = [{"s": cps("mine")}, {"s": cps("excel")}, {"s": cps("zz")}, {"sub": cps("mine"), "key": None},
                 {"sub": cps("mine"), "key": {"k": cps("mine")}}, {"sub": cps("q"), "key": {"k": cps("excel")}},
                 {"sub": cps("e"), "key": {"eq": ["ValueError", "boom"]}}, {"sub": cps("h"), "key": {"hash": ["ValueError", "boom"]}},
                 {"sub": cps("t"), "key": {"hash": ["TypeError", "boom"]}}]
        k = r.choice(["regseq", "regseq", "pickle", "ltget", "readerd", "writerd", "dialect"])
        c = {"mod": "textlibs", "fn": "csv." + k}
        if k == "regseq":
            ops = []
            for _ in range(r.randint(1, 5)):
                op = r.choice(["register", "register", "get", "unregister"])
                o = {"op": op, "name": r.choice(names)}
                if op == "register":
                    o["during"] = [{"op": r.choice(["reg", "unreg"]), "name": r.choice(names)} for _ in range(r.choice([0, 0, 1, 2]))]
                ops.append(o)
            c["ops"] = ops
        elif k == "pickle":
            c["obj"] = r.choice([cls.dsub(r), cls.dsub(r), {"d": cps("excel")}])
            c["method"] = r.choice(["__reduce__", "__reduce_ex__"])
            if r.random() < 0.5:  # a class name around the 100 bytes of %.100s
                n = r.choice([0, 1, 30, 48, 49, 50, 96, 97, 98, 99, 100, 101, 102, 150])
                c["fn"] = "csv.pickname"
                c["name"] = cps(r.choice(["", "a.", "x" * 90 + ".", "é.b."]) + r.choice("xé€") * r.choice([0, n]) + r.choice(["", "x", "y"]) * n
                                + r.choice(["é", "€", "\U0001f600", "x"]) * r.randint(1, 60))
        elif k == "ltget":
            c["obj"] = cls.dsub(r)
        else:
            c["src"] = r.choice([cls.dsub(r), cls.dsub(r), {"d": cps("excel")}, cps("unix"), None])
            c["args"] = r.choice([{}, {}, cls.args(r, True), {"delimiter": {"s": cps(";")}}])
        return c

    @classmethod
    def gen_span(cls, r):
        """A quoted field over several items, closed or not, and what follows it."""
        a = cls.valid_args(r)
        q = a.get("quotechar", 0)
        q = '"' if q == 0 else "" if q is None else "".join(map(chr, q["s"]))
        t = lambda: "".join(r.choice(cls.TEXT) for _ in range(r.choice([0, 1, 2, 4])))
        inner = lambda: t() if r.random() < 0.15 else t().replace(q, "") if q else t()
        lines = [q + inner()] + [inner() for _ in range(r.choice([0, 0, 1, 2, 3]))]
        if r.random() < 0.75:
            lines.append(inner() + q + r.choice(["", "\n", "\r", "\r\n", "x", ",b\n"]))
            lines += r.choice([[], ["a,b\n"], ["1"]])
        return {"mod": "textlibs", "fn": "csv.reader", "args": a, "src": None, "lines": [{"s": cps(l)} for l in lines],
                "limit": r.choice([131072, 131072, 131072, 5])}

    @classmethod
    def gen(cls, r):
        if os.environ.get("CSV_DIA") == "1" or r.random() < 0.15:
            return csv_dia.gen(r)
        if os.environ.get("CSV_OBJ") == "1" or r.random() < 0.15:
            return csv_objs.gen_dicts(r) if r.random() < 0.4 else csv_objs.gen(r)
        if os.environ.get("CSV_SNIFF") == "1" or r.random() < 0.1:
            c = cls.gen_sniff(r)
            if r.random() < 0.7:  # a guesser on its own, with any `preferred`
                c["fn"], c["m"] = "csv.guess", r.choice(["quote", "delim", "delim"])
                c["pref"] = r.choice([[44, 9, 59, 32, 58], [58, 44], [124, 97, 32], [], [97, 98, 49], [59, 59, 44]])
                c["pref"] = [[p] for p in c["pref"]]
                if r.random() < 0.2:
                    c["pref"].insert(r.randint(0, len(c["pref"])), r.choice([[], [44, 32], [97, 98]]))
            return c
        if os.environ.get("CSV_HH") == "1" or r.random() < 0.1:
            return cls.gen_has_header(r)
        if os.environ.get("CSV_DOBJ") == "1" or r.random() < 0.15:
            return cls.gen_dobj(r)
        if os.environ.get("CSV_SPAN") == "1" or r.random() < 0.05:
            return cls.gen_span(r)
        fn = r.choice(["dialect", "dialect", "reader", "reader", "reader", "reader", "script", "script", "script", "writer",
                       "writer", "writer", "roundtrip", "roundtrip", "field_size_limit", "registry", "get_dialect", "unpack",
                       "dictreader", "dictwriter", "dictwriterows", "writeheader", "extrasaction", "classvalidate"])
        c = {"mod": "textlibs", "fn": "csv." + fn}
        if fn == "dialect":
            c["args"] = r.choice([{}, {}, cls.args(r, False), cls.args(r, True)])
            c["src"] = r.choice([None, None, cps("excel"), cps("unix"), cps("excel-tab"), cps("nope"), {"d": cps("excel")}, {"d": cps("unix")},
                                 {"cls": "excel"}, {"cls": "unix_dialect"}, None, {"i": 1}, spec_obj(r)])
            if c["src"] is None and "None" == r.choice(["None", "x", "x", "x"]):
                c["src"] = {"o": "float", "t": True}
            if r.random() < 0.05:
                c["args"]["bogus"] = {"i": 1}
            if r.random() < 0.05 and c["src"] is not None:
                c["args"]["dialect"] = {"s": cps("excel")}
            if r.random() < 0.15:
                k = r.choice(["doublequote", "skipinitialspace", "strict"])
                c["args"][k] = spec_obj(r)
        elif fn in ("reader", "roundtrip"):
            c["fn"] = "csv.reader"
            a = cls.valid_args(r) if r.random() < 0.9 else cls.args(r, False)
            c["args"], c["src"] = a, r.choice([None, None, None, cps("excel"), cps("unix")])
            q = a.get("quoting", {}).get("i", 0) if isinstance(a.get("quoting"), dict) else 0
            numeric = q in (2, 4)
            if fn == "roundtrip" and r.random() < 0.9:
                d = dict(a)
                try:
                    buf = io.StringIO(newline="")
                    w = csv.writer(buf, *csv_src(c), **csv_kw(c))
                    for _ in range(r.choice([1, 1, 2, 3])):
                        w.writerow([cls.text(r, numeric) for _ in range(r.choice([0, 1, 1, 2, 3]))])
                    text = buf.getvalue()
                except Exception:
                    text = "a,b\r\n"
                lines = text.splitlines(True) if r.random() < 0.8 else [text]
            else:
                lines = []
                for _ in range(r.choice([0, 1, 1, 2, 3])):
                    t = cls.text(r, numeric)
                    if r.random() < 0.7:
                        t += r.choice(["\n", "\r\n", "\r"])
                    lines.append(t)
            c["lines"] = [{"s": cps(l)} for l in lines]
            if r.random() < 0.02:
                c["lines"].insert(r.randint(0, len(c["lines"])), {"o": "int"})
            c["limit"] = r.choice([131072, 131072, 131072, 3, 1, 0, -1])
        elif fn == "script":
            c["fn"] = "csv.reader"
            a = cls.valid_args(r)
            c["args"], c["src"] = a, None
            q = a.get("quoting", {}).get("i", 0)

            def step():
                roll = r.random()
                if roll < 0.5:
                    t = r.choice(['"abc', 'a,b', '"q"', 'x"', '', '1', 'a"b,c', '"a\n', 'b"\n', 'abcd,efgh', '\n'])
                    return {"s": cps(t)}
                if roll < 0.68:
                    return {"k": "eff", "e": {"e": "advance"}}
                if roll < 0.76:
                    return {"k": "eff", "e": {"e": "limit", "n": r.choice([{"i": 2}, {"i": 131072}, {"s": cps("x")}, {"i": 2**70}])}}
                if roll < 0.86:
                    return {"k": "raise", "x": [r.choice(["ValueError", "TypeError", "OSError"]), "boom"]}
                if roll < 0.96:
                    return {"k": "stop"}
                return {"o": "int"} if r.random() < 0.3 else {"k": "ret", "o": spec_obj(r)}

            c["lines"] = [step() for _ in range(r.choice([1, 2, 3, 4, 6, 8]))]
            c["limit"] = r.choice([131072, 131072, 3])
        elif fn == "writer":
            a = cls.valid_args(r) if r.random() < 0.9 else cls.args(r, False)
            c["args"], c["src"] = a, None

            def eff(depth):
                return {"e": "row", "row": row_obj(depth + 1)}

            def field(depth):
                roll = r.random()
                if roll < 0.55:
                    return {"s": cps(cls.text(r, False))}
                if roll < 0.68:
                    return None
                if roll < 0.73:
                    x = r.choice([0.0, -0.0, 1.5, -2.25, 1e300, 1e16, 5e-324, 0.1, float("inf"), float("-inf"), float("nan"), r.uniform(-9, 9)])
                    return {"fl": repr(x)}
                if roll < 0.8:
                    return r.choice([{"i": 0}, {"i": -5}, {"i": 123}, {"i": 10 ** 40}, {"big": 1}, {"b": True}, {"b": False}])
                if roll < 0.85:
                    s = {"sub": cps(cls.text(r, False)), "key": None}
                    if r.random() < .5:
                        s["num"] = r.randrange(3)
                    return s
                o = spec_obj(r)
                if r.random() < 0.3 and depth < 1:
                    o["spec"]["str"]["effs"] = [eff(depth)]
                return o

            def row_obj(depth):
                roll = r.random()
                n = r.choice([0, 1, 1, 2, 3, 4])
                if roll < 0.5:
                    return {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "attrs": [], "num": False,
                                                   "str": {"effs": [], "res": {"ok": []}},
                                                   "iter": {"ok": [{"k": "ret", "o": field(depth)} for _ in range(n)]}}}
                steps = []
                for _ in range(n + 1):
                    k = r.random()
                    if k < 0.65:
                        steps.append({"k": "ret", "o": field(depth)})
                    elif k < 0.75 and depth < 1:
                        steps.append({"k": "eff", "e": eff(depth)})
                    elif k < 0.85:
                        steps.append({"k": "raise", "x": [r.choice(["ValueError", "OSError"]), "boom"]})
                    else:
                        steps.append({"k": "stop"})
                res = {"raise": [r.choice(["TypeError", "ValueError"]), "boom"]} if r.random() < 0.1 else {"ok": steps}
                return {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "attrs": [], "num": False,
                                               "str": {"effs": [], "res": {"ok": []}}, "iter": res}}

            calls = []
            for _ in range(r.choice([0, 1, 2])):
                res = r.choice([{"ok": None}, {"ok": {"i": 42}}, {"ok": {"s": cps("x")}}, {"raise": ["OSError", "boom"]}, {"ok": {"b": False}}])
                calls.append({"effs": [eff(0)] if r.random() < 0.2 else [], "res": res})
            c["file"] = {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "num": False, "str": {"effs": [], "res": {"ok": []}},
                                                "iter": {"ok": []}, "attrs": [["write", {"ok": {"func": calls}}]]}}
            if r.random() < 0.05:
                c["file"] = r.choice([{"i": 1}, {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "num": False,
                                                                       "str": {"effs": [], "res": {"ok": []}}, "iter": {"ok": []},
                                                                       "attrs": r.choice([[["write", {"raise": ["OSError", "boom"]}]],
                                                                                          [["write", {"ok": {"i": 1}}]], []])}}])
            ops = []
            for _ in range(r.choice([1, 1, 2, 3])):
                if r.random() < 0.7:
                    ops.append(["row", row_obj(0) if r.random() < 0.95 else r.choice([{"i": 1}, None, {"s": cps("ab")}])])
                else:
                    rows = [{"k": "ret", "o": row_obj(0)} for _ in range(r.choice([0, 1, 2, 3]))]
                    if r.random() < 0.3:
                        rows.append({"k": "raise", "x": ["ValueError", "boom"]})
                    if r.random() < 0.2:
                        rows.insert(0, {"k": "eff", "e": eff(0)})
                    ops.append(["rows", {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "attrs": [], "num": False,
                                                                "str": {"effs": [], "res": {"ok": []}}, "iter": {"ok": rows}}}])
            c["ops"] = ops
        elif fn == "field_size_limit":
            c["cur"] = 131072
            c["new"] = r.choice([{"i": 5}, {"i": 0}, {"i": -1}, {"i": 2**70}, {"o": "float", "t": True}, {"b": True}, None])
            if c["new"] is None:
                del c["new"]
        elif fn == "registry":
            c["op"] = r.choice(["register", "unregister"])
            c["name"] = r.choice([{"s": cps("mine")}, {"s": cps("excel")}, {"s": cps("nope")}, {"s": cps("unix")}, {"i": 1}, None,
                                  {"sub": cps("mine"), "key": r.choice([None, {"k": cps("excel")}, {"hash": ["ValueError", "boom"]},
                                                                        {"hash": ["TypeError", "boom"]}, {"eq": ["TypeError", "boom"]}])},
                                  spec_obj(r), {"o": "list", "t": False}])
            c["args"] = cls.args(r, r.random() < 0.8)
            c["src"] = r.choice([None, None, {"d": cps("excel")}, cps("unix"), cps("nope")])
        elif fn == "get_dialect":
            c["name"] = r.choice([{"s": cps("excel")}, {"s": cps("excel-tab")}, {"s": cps("unix")}, {"s": cps("nope")}, {"i": 1}, None,
                                  {"o": "list", "t": False}, spec_obj(r),
                                  {"sub": cps("zz"), "key": r.choice([None, {"k": cps("unix")}, {"hash": ["TypeError", "boom"]}])}])
        elif fn == "unpack":
            c["f"] = r.choice(["reader", "writer", "register_dialect"])
            c["pos"] = [r.choice([{"i": 1}, {"s": cps("a")}, None, {"s": cps("excel")}]) for _ in range(r.choice([0, 0, 1, 2, 3, 4]))]
        elif fn == "classvalidate":
            attrs = []
            for k, v in [("delimiter", {"s": cps(",")}), ("quotechar", {"s": cps('"')}), ("quoting", {"i": 0}), ("doublequote", {"b": True})]:
                roll = r.random()
                if roll < 0.5:
                    attrs.append([k, {"ok": v}])
                elif roll < 0.7:
                    attrs.append([k, {"ok": r.choice([{"s": cps("ab")}, {"i": 9}, None, {"s": cps("\n")}])}])
                elif roll < 0.85:
                    attrs.append([k, {"raise": ["ZeroDivisionError", "boom"]}])
            c["obj"] = {"o": "Other", "spec": {"truth": {"ok": True}, "key": None, "num": False, "str": {"effs": [], "res": {"ok": []}},
                                               "iter": {"ok": []}, "attrs": attrs}}
        elif fn == "dictreader":
            c["lines"] = [{"s": cps(r.choice(["a,b\r\n", "1,2,3\n", "\n", "x\r\n", ",\n", "", "a,a\n", "p,q,r,s\n"]))}
                          for _ in range(r.choice([0, 1, 2, 3, 4]))]
            c["names"] = r.choice([None, None, [cps("k"), cps("v")], [cps("k")], [], [cps("k"), cps("k")]])
            c["restkey"] = r.choice([None, None, cps("rest"), cps("k")])
        elif fn == "dictwriter":
            c["names"] = r.choice([[cps("a"), cps("b")], [cps("b")], []])
            c["raises"] = r.random() < 0.5
            c["row"] = [[cps(k), {"s": cps(v)}] for k, v in
                        r.choice([[("a", "1")], [("a", "1"), ("b", "x,y")], [("c", "3")], [], [("a", "1"), ("c", "3")]])]
        elif fn == "dictwriterows":
            c["names"] = r.choice([[cps("a"), cps("b")], [cps("b")], []])
            c["raises"] = r.random() < 0.5
            c["rows"] = [[[cps(k), {"s": cps(v)}] for k, v in
                          r.choice([[("a", "1")], [("a", "1"), ("b", "x,y")], [("c", "3")], [], [("a", "1"), ("c", "3")]])]
                         for _ in range(r.choice([0, 1, 2, 3]))]
        elif fn == "writeheader":
            c["names"] = r.choice([[cps("a"), cps("b")], [cps("x,y")], [], [cps("a"), cps("a")]])
        else:
            c["s"] = cps(r.choice(["raise", "RAISE", "ignore", "Ignore", "other", ""]))
        if c["fn"] in ("csv.reader", "csv.writer"):
            csv_names(r, c)
        return c

    @classmethod
    def run(cls, c):
        fn = c["fn"].split(".")[1]
        if fn == "dia":
            return csv_dia.run(c)
        if fn == "obj":
            return csv_objs.run(c)
        if fn == "dicts":
            return csv_objs.run_dicts(c)
        if fn in ("reader", "writer"):
            return in_child(lambda: cls.run_io(c, fn))
        if fn == "sniff":
            def sniff_body():
                ds = c["delims"]
                d = csv.Sniffer().sniff(txt(c["s"]), None if ds is None else txt(ds))
                return {"d": cps(d.delimiter), "q": cps(d.quotechar), "dq": bool(d.doublequote),
                        "skip": bool(d.skipinitialspace)}
            return common.py_result(sniff_body)
        if fn == "guess":
            def guess():
                sn, ds = csv.Sniffer(), None if c["delims"] is None else txt(c["delims"])
                if c["m"] == "quote":
                    q, dq, d, k = sn._guess_quote_and_delimiter(txt(c["s"]), ds)
                    return [cps(q), dq, None if d is None else cps(d), k]
                sn.preferred = [txt(p) for p in c["pref"]]
                d, k = sn._guess_delimiter(txt(c["s"]), ds)
                return [cps(d), k]
            res = common.py_result(guess)
            if "ok" in res:  # False == 0
                res["ok"][-1] = csv_objs.Exact(res["ok"][-1])
            return res
        if fn == "has_header":
            return cls.run_has_header(c)
        if fn == "regseq":
            return cls.run_regseq(c)

        def body():
            ctx = CsvCtx()
            if fn == "pickle":
                getattr(csv_obj(c["obj"], ctx), c["method"])(*([2] if c["method"] == "__reduce_ex__" else []))
                return None
            if fn == "pickname":
                o = type(txt(c["name"]), (_csv.Dialect,), {})()
                getattr(o, c["method"])(*([2] if c["method"] == "__reduce_ex__" else []))
                return None
            if fn == "ltget":
                x = csv_obj(c["obj"], ctx).lineterminator
                return [cps(x), isinstance(x, Sub)]
            if fn == "readerd":
                return enc_dialect(csv.reader([], *csv_src(c, ctx), **csv_kw(c, ctx)).dialect)
            if fn == "writerd":
                return enc_dialect(csv.writer(io.StringIO(), *csv_src(c, ctx), **csv_kw(c, ctx)).dialect)
            if fn == "dialect":
                src = csv_src(c, ctx)
                d = _csv.Dialect(*src, **csv_kw(c, ctx))
                return {"d": enc_dialect(d), "same": bool(src) and d is src[0] or (bool(src) and isinstance(src[0], str) and d is csv.get_dialect(src[0]))}
            if fn == "field_size_limit":
                old = csv.field_size_limit()
                try:
                    if "new" in c:
                        was = csv.field_size_limit(csv_obj(c["new"]))
                        return [was, csv.field_size_limit()]
                    return [old, old]
                finally:
                    csv.field_size_limit(old)
            if fn == "registry":
                saved = {n: csv.get_dialect(n) for n in csv.list_dialects()}
                try:
                    name = csv_obj(c["name"], ctx)
                    if c["op"] == "register":
                        csv.register_dialect(name, *csv_src(c, ctx), **csv_kw(c, ctx))
                    else:
                        csv.unregister_dialect(name)
                    return [cps(n) for n in csv.list_dialects()]
                finally:
                    for n in list(csv.list_dialects()):
                        csv.unregister_dialect(n)
                    for n, d in saved.items():
                        csv.register_dialect(n, d)
            if fn == "get_dialect":
                return enc_dialect(csv.get_dialect(csv_obj(c["name"], ctx)))
            if fn == "unpack":
                pos = [csv_obj(x, ctx) for x in c["pos"]]
                saved = list(csv.list_dialects())
                if c["f"] == "reader":
                    csv.reader(*pos)
                    return None
                if c["f"] == "writer":
                    csv.writer(*pos)
                    return None
                try:
                    csv.register_dialect(*pos)
                    return [cps(n) for n in csv.list_dialects()]
                finally:
                    for n in list(csv.list_dialects()):
                        if n not in saved:
                            csv.unregister_dialect(n)
            if fn == "dictreader":
                names = None if c["names"] is None else [txt(n) for n in c["names"]]
                rk = None if c["restkey"] is None else txt(c["restkey"])
                sentinel = object()
                rd = csv.DictReader(Scripted(c["lines"], ctx), fieldnames=names, restkey=rk, restval=sentinel)
                ctx.reader = rd.reader
                rows, exc = [], None
                try:
                    for d in rd:
                        row = []
                        for k, v in d.items():
                            jk = enc_field(k)
                            if v is sentinel:
                                row.append([jk, {"restval": None}])
                            elif k == rk and isinstance(v, list):
                                row.append([jk, {"rest": [enc_field(x) for x in v]}])
                            else:
                                row.append([jk, enc_field(v)])
                        rows.append(row)
                except Exception as e:
                    exc = norm_exc(e)
                return {"rows": rows, "exc": exc, "n": rd.line_num}
            if fn in ("dictwriter", "dictwriterows", "writeheader"):
                ctx.written = []
                f = type("F", (), {"write": WriteFn([], ctx)})()
                names = [txt(n) for n in c["names"]]
                w = csv.DictWriter(f, names, extrasaction="raise" if c.get("raises", True) else "ignore")
                try:
                    if fn == "dictwriter":
                        r = {"ok": enc_ret(w.writerow({txt(k): csv_obj(v, ctx) for k, v in c["row"]}))}
                    elif fn == "dictwriterows":
                        r = {"ok": enc_ret(w.writerows([{txt(k): csv_obj(v, ctx) for k, v in row} for row in c["rows"]]))}
                    else:
                        r = {"ok": enc_ret(w.writeheader())}
                except Exception as e:
                    r = {"exc": type(e).__name__, "msg": norm_msg(str(e))}
                return {"res": r, "written": ctx.written}
            if fn == "classvalidate":
                obj = csv_obj(c["obj"], ctx)
                try:
                    _csv.Dialect(obj)
                except TypeError as e:
                    raise csv.Error(str(e)) from None
                return None
            csv.DictWriter(io.StringIO(), ["a"], extrasaction=txt(c["s"]))
            return txt(c["s"]).lower() == "raise"

        res = common.py_result(body)
        if "exc" in res:
            res["msg"] = norm_msg(res["msg"])
        return res

    @classmethod
    def run_regseq(cls, c):
        ctx = CsvCtx()
        saved = {n: csv.get_dialect(n) for n in csv.list_dialects()}

        def one(o):
            name = csv_obj(o["name"], ctx)
            if o["op"] == "register":
                kw = {"delimiter": ";"}
                if o["during"]:
                    kw["doublequote"] = Hook(o["during"], ctx)
                csv.register_dialect(name, **kw)
                return None
            if o["op"] == "get":
                return cps(csv.get_dialect(name).delimiter)
            csv.unregister_dialect(name)
            return None
        try:
            out = [common.py_result(lambda o=o: one(o)) for o in c["ops"]]
            keys = csv.list_dialects()
            res = {"out": out, "keys": [cps(n) for n in keys], "sub": [isinstance(n, Sub) for n in keys]}
        finally:
            for n in list(csv.list_dialects()):
                csv.unregister_dialect(n)
            for n, d in saved.items():
                csv.register_dialect(n, d)
        return {"ok": res}

    @classmethod
    def run_io(cls, c, fn):
        ctx = CsvCtx()
        ctx.written = []
        if fn == "reader":
            rd = csv.reader(Scripted(c["lines"], ctx), *csv_src(c), **csv_kw(c, ctx))
            ctx.reader = rd
            csv.field_size_limit(c["limit"])
            rows, exc = [], None
            try:
                for row in rd:
                    rows.append([enc_field(x) for x in row])
            except Exception as e:
                exc = norm_exc(e)
            return {"ok": {"rows": rows, "exc": exc, "n": rd.line_num, "limit": csv.field_size_limit()}}
        wr = csv.writer(csv_obj(c["file"], ctx), *csv_src(c), **csv_kw(c, ctx))
        ctx.writer = wr
        out = []
        for k, o in c["ops"]:
            try:
                x = (wr.writerow if k == "row" else wr.writerows)(csv_obj(o, ctx))
                out.append({"ok": enc_ret(x)})
            except Exception as e:
                out.append({"exc": type(e).__name__, "msg": norm_msg(str(e))})
        return {"ok": {"res": out, "written": ctx.written}}


# ---- re --------------------------------------------------------------------

import re
import _sre
import json
from re import _parser as sre_parse
import textlibs_re_parser as re_parser


def re_item(op, av):
    n = str(op)
    if n == "LITERAL":
        return ["l", av]
    if n == "RANGE":
        return ["r", av[0], av[1]]
    if n == "CATEGORY":
        return ["c", str(av)]
    return ["n"]


def re_nodes(seq):
    return [re_node(op, av) for op, av in seq]


def re_node(op, av):
    n = str(op)
    if n == "LITERAL":
        return ["lit", av]
    if n == "NOT_LITERAL":
        return ["nlit", av]
    if n == "ANY":
        return ["any"]
    if n == "IN":
        return ["in", [re_item(o, a) for o, a in av]]
    if n == "AT":
        return ["at", str(av)]
    if n == "GROUPREF":
        return ["gref", av]
    if n == "GROUPREF_EXISTS":
        return ["gex", av[0], re_nodes(av[1]), None if av[2] is None else re_nodes(av[2])]
    if n == "BRANCH":
        return ["br", [re_nodes(x) for x in av[1]]]
    if n == "SUBPATTERN":
        return ["sub", av[0], av[1], av[2], re_nodes(av[3])]
    if n in ("MAX_REPEAT", "MIN_REPEAT", "POSSESSIVE_REPEAT"):
        return ["rep", n, int(av[0]), int(av[1]), re_nodes(av[2])]
    if n == "ATOMIC_GROUP":
        return ["atom", re_nodes(av)]
    if n == "ASSERT":
        return ["as", av[0], re_nodes(av[1])]
    if n == "ASSERT_NOT":
        return ["nas", av[0], re_nodes(av[1])]
    if n == "FAILURE":
        return ["fail"]
    raise TypeError(n)


def re_src(c):
    if c["text"]:
        return "".join(map(chr, c["pat"]))
    return bytes(c["pat"])


def _sre_parse(pat):
    from re import _parser
    return _parser.parse(pat, 0)


def _sre_code(p):
    from re import _compiler
    return _compiler._code(p, 0)


# re.comp: `_compiler._compile(code, data, flags)` on a parsed tree, with nodes the parser never
# makes spliced in (SUCCESS, a top-level CATEGORY, unsupported opcodes), a random `code` prefix and
# random flags. Each lookbehind body carries its `getwidth()` (the model's callback `W`). The
# result is `code` as `_compile` left it, and the exception if one left.
_COMP_OTHER = ["RANGE", "NEGATE", "MARK", "JUMP", "CHARSET", "BIGCHARSET", "INFO", "IN_IGNORE", "REPEAT",
               "REPEAT_ONE", "MIN_REPEAT_ONE", "MAX_UNTIL", "LITERAL_IGNORE", "RANGE_UNI_IGNORE", "GROUPREF_IGNORE"]


def comp_enc(data, r, inj):
    out = []
    for op, av in data:
        if r is not None and r.random() < inj:
            out.append(r.choice([["succ"], ["cat", r.randrange(18)], ["cat", r.randrange(8)],
                                 ["other", r.choice(_COMP_OTHER)]]))
        out.append(comp_enc1(op, av, r, inj))
    if r is not None and r.random() < inj / 2:
        out.append(r.choice([["succ"], ["cat", r.randrange(18)], ["other", r.choice(_COMP_OTHER)]]))
    return out


def comp_enc1(op, av, r, inj):
    n = str(op)
    if n in ("LITERAL", "NOT_LITERAL"):
        return ["lit", n == "NOT_LITERAL", int(av)]
    if n == "IN":
        return ["in", [re_item(o, a) for o, a in av]]
    if n == "ANY":
        return ["any"]
    if n in ("MAX_REPEAT", "MIN_REPEAT", "POSSESSIVE_REPEAT"):
        return ["rep", n, int(av[0]), int(av[1]), comp_enc(av[2], r, inj)]
    if n == "SUBPATTERN":
        return ["sub", av[0], av[1], av[2], comp_enc(av[3], r, inj)]
    if n == "ATOMIC_GROUP":
        return ["atom", comp_enc(av, r, inj)]
    if n == "FAILURE":
        return ["fail"]
    if n in ("ASSERT", "ASSERT_NOT"):
        return ["as", n == "ASSERT_NOT", av[0], comp_enc(av[1], r, inj)]
    if n == "AT":
        return ["at", int(av)]
    if n == "BRANCH":
        return ["br", [comp_enc(x, r, inj) for x in av[1]]]
    if n == "GROUPREF":
        return ["gref", av]
    if n == "GROUPREF_EXISTS":
        return ["gex", av[0], comp_enc(av[1], r, inj), None if av[2] is None else comp_enc(av[2], r, inj)]
    raise TypeError(n)


def comp_dec(nodes, state):
    from re import _constants as K
    sp = lambda l: sre_parse.SubPattern(state, comp_dec(l, state))
    out = []
    for nd in nodes:
        k = nd[0]
        if k == "lit":
            out.append((K.NOT_LITERAL if nd[1] else K.LITERAL, nd[2]))
        elif k == "in":
            items = []
            for it in nd[1]:
                if it[0] == "l":
                    items.append((K.LITERAL, it[1]))
                elif it[0] == "r":
                    items.append((K.RANGE, (it[1], it[2])))
                elif it[0] == "c":
                    items.append((K.CATEGORY, getattr(K, it[1])))
                else:
                    items.append((K.NEGATE, None))
            out.append((K.IN, items))
        elif k == "any":
            out.append((K.ANY, None))
        elif k == "rep":
            out.append((getattr(K, nd[1]), (nd[2], nd[3], sp(nd[4]))))
        elif k == "sub":
            out.append((K.SUBPATTERN, (nd[1], nd[2], nd[3], sp(nd[4]))))
        elif k == "atom":
            out.append((K.ATOMIC_GROUP, sp(nd[1])))
        elif k == "succ":
            out.append((K.SUCCESS, None))
        elif k == "fail":
            out.append((K.FAILURE, None))
        elif k == "as":
            out.append((K.ASSERT_NOT if nd[1] else K.ASSERT, (nd[2], sp(nd[3]))))
        elif k == "at":
            out.append((K.AT, K.ATCODES[nd[1]]))
        elif k == "br":
            out.append((K.BRANCH, (None, [sp(a) for a in nd[1]])))
        elif k == "cat":
            out.append((K.CATEGORY, K.CHCODES[nd[1]]))
        elif k == "gref":
            out.append((K.GROUPREF, nd[1]))
        elif k == "gex":
            out.append((K.GROUPREF_EXISTS, (nd[1], sp(nd[2]), None if nd[3] is None else sp(nd[3]))))
        elif k == "other":
            out.append((getattr(K, nd[1]), None))
    return out


def comp_widths(nodes, state, acc):
    """Every lookbehind body with its `getwidth()`, as the model's `W` reads it."""
    for nd in nodes:
        k = nd[0]
        kids = []
        if k in ("rep", "sub"):
            kids = [nd[4]]
        elif k == "atom":
            kids = [nd[1]]
        elif k == "as":
            kids = [nd[3]]
            try:
                w = {"ok": list(sre_parse.SubPattern(state, comp_dec(nd[3], state)).getwidth())}
            except Exception as e:
                w = {"exc": type(e).__name__, "msg": str(e)}
            acc.append([nd[3], w])
        elif k == "br":
            kids = nd[1]
        elif k == "gex":
            kids = [nd[2]] + ([] if nd[3] is None else [nd[3]])
        for kid in kids:
            comp_widths(kid, state, acc)
    return acc


def comp_state(gw):
    st = sre_parse.State()
    st.groupwidths = [None if w is None else tuple(w) for w in gw]
    return st


# re.pfx: `_compiler._get_charset_prefix(p, flags)` and `_compiler._get_literal_prefix(p, flags)`
# compared directly on a tree in the re.parse encoding (`re_nodes`): parsed patterns under every flag
# combination, and hand-built trees with shapes the parser rarely or never makes (empty BRANCH
# alternatives, IN sets with ranges past U+FFFF or reversed, groups adding and deleting any flags).
def pfx_dec(nodes, state):
    from re import _constants as K
    sp = lambda l: sre_parse.SubPattern(state, pfx_dec(l, state))
    out = []
    for nd in nodes:
        k = nd[0]
        if k == "lit":
            out.append((K.LITERAL, nd[1]))
        elif k == "nlit":
            out.append((K.NOT_LITERAL, nd[1]))
        elif k == "any":
            out.append((K.ANY, None))
        elif k == "in":
            items = []
            for it in nd[1]:
                if it[0] == "l":
                    items.append((K.LITERAL, it[1]))
                elif it[0] == "r":
                    items.append((K.RANGE, (it[1], it[2])))
                elif it[0] == "c":
                    items.append((K.CATEGORY, getattr(K, it[1])))
                else:
                    items.append((K.NEGATE, None))
            out.append((K.IN, items))
        elif k == "at":
            out.append((K.AT, getattr(K, nd[1])))
        elif k == "gref":
            out.append((K.GROUPREF, nd[1]))
        elif k == "gex":
            out.append((K.GROUPREF_EXISTS, (nd[1], sp(nd[2]), None if nd[3] is None else sp(nd[3]))))
        elif k == "br":
            out.append((K.BRANCH, (None, [sp(a) for a in nd[1]])))
        elif k == "sub":
            out.append((K.SUBPATTERN, (nd[1], nd[2], nd[3], sp(nd[4]))))
        elif k == "rep":
            out.append((getattr(K, nd[1]), (nd[2], nd[3], sp(nd[4]))))
        elif k == "atom":
            out.append((K.ATOMIC_GROUP, sp(nd[1])))
        elif k == "as":
            out.append((K.ASSERT, (nd[1], sp(nd[2]))))
        elif k == "nas":
            out.append((K.ASSERT_NOT, (nd[1], sp(nd[2]))))
        elif k == "fail":
            out.append((K.FAILURE, None))
        else:
            raise TypeError(k)
    return out


_PFX_CHARS = [0x30, 0x31, 0x5f, 0x20, 0x2d, 0x41, 0x61, 0x6b, 0x4b, 0x73, 0x53, 0x69, 0x49, 0x7a, 0xe9, 0xc9, 0xdf, 0xb5,
              0xd7, 0x17f, 0x131, 0x130, 0x212a, 0x3c3, 0x3c2, 0x1c5, 0x4e2d, 0x20ac, 0xff21, 0xffff, 0x10000,
              0x10400, 0x10428, 0x1f600, 0x10ffff]
_PFX_FLAGS = [0, 2, 4, 6, 8, 16, 32, 34, 256, 258, 260, 36, 38, 290, 2 | 64, 128, 2 | 32 | 256]
_PFX_CATS = ["CATEGORY_DIGIT", "CATEGORY_NOT_DIGIT", "CATEGORY_SPACE", "CATEGORY_NOT_SPACE", "CATEGORY_WORD",
             "CATEGORY_NOT_WORD"]
_PFX_ATS = ["AT_BEGINNING", "AT_BEGINNING_STRING", "AT_BOUNDARY", "AT_NON_BOUNDARY", "AT_END", "AT_END_STRING"]


def pfx_item(r):
    roll = r.random()
    if roll < 0.4:
        return ["l", r.choice(_PFX_CHARS)]
    if roll < 0.75:
        a = r.choice([0x30, 0x41, 0x61, 0x5b, 0xc0, 0x370, 0x4e00, 0xa7c0, 0xfff0, 0xffff, 0x10000, 0x10400])
        b = a + r.choice([-1, 0, 1, 2, 5, 25, 26, 100, 300] + ([16, 20] if a >= 0xfff0 else []))
        return ["r", a, max(0, min(b, 0x10ffff))]
    if roll < 0.95:
        return ["c", r.choice(_PFX_CATS)]
    return ["n"]


def pfx_tree(r, d):
    out = []
    for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4])):
        roll = r.random()
        if roll < 0.35 or d <= 0:
            out.append(["lit", r.choice(_PFX_CHARS)])
        elif roll < 0.5:
            out.append(["sub", r.choice([None, None, 1, 2, 7]), r.choice(_PFX_FLAGS), r.choice([0, 0, 0, 2, 4, 32, 256, 6]),
                        pfx_tree(r, d - 1)])
        elif roll < 0.62:
            out.append(["br", [pfx_tree(r, d - 1) for _ in range(r.choice([1, 2, 2, 3, 4]))]])
        elif roll < 0.77:
            items = [pfx_item(r) for _ in range(r.choice([0, 1, 1, 2, 3, 5]))]
            if r.random() < 0.15:
                items.insert(0, ["n"])
            out.append(["in", items])
        else:
            out.append(r.choice([["nlit", r.choice(_PFX_CHARS)], ["any"], ["at", r.choice(_PFX_ATS)], ["gref", 1],
                                 ["gex", 1, pfx_tree(r, d - 1), r.choice([None, pfx_tree(r, d - 1)])],
                                 ["rep", r.choice(["MAX_REPEAT", "MIN_REPEAT", "POSSESSIVE_REPEAT"]), r.choice([0, 1, 2]),
                                  r.choice([1, 3, 4294967295]), pfx_tree(r, d - 1)],
                                 ["atom", pfx_tree(r, d - 1)], ["as", r.choice([1, -1]), pfx_tree(r, d - 1)],
                                 ["nas", r.choice([1, -1]), pfx_tree(r, d - 1)], ["fail"]]))
    return out


class ReParts:
    """re.parts: the helpers of `Lib/re/_compiler.py`, each called by itself. RE_PARTS=1 makes every `re` case one of these."""
    INTS = [0, 1, 2, 4, 32, 36, 256, 260, 288, 292, 294, 511, 2**16, 2**32 - 1, 2**64, -1, -2, -33, -292, -293, -2**63, -2**70]
    CPS = [0, 1, 0x41, 0x4b, 0x53, 0x5a, 0x61, 0x6b, 0x73, 0x7a, 0xb5, 0xe9, 0xfe, 0xff, 0x100, 0x101, 0x130, 0x131, 0x17f, 0x3bc,
           0x1000, 0x212a, 0xd7ff, 0xfb05, 0xfffe, 0xffff, 0x10000, 0x10001, 0x10400, 0x10428, 0x10ffff]
    OTHER = ["ANY", "FAILURE", "SUCCESS", "IN", "BRANCH", "SUBPATTERN", "NOT_LITERAL", "GROUPREF", "AT", "MAX_REPEAT"]

    @classmethod
    def ints(cls, r):
        return r.choice(cls.INTS) if r.random() < 0.6 else r.randrange(-2**r.choice([4, 9, 20, 40, 70]), 2**r.choice([4, 9, 20, 40, 70]))

    @classmethod
    def cp(cls, r):
        return r.choice(cls.CPS) if r.random() < 0.7 else r.randrange(r.choice([128, 256, 512, 0x3000, 0x10000, 0x110000]))

    @classmethod
    def words(cls, r, n=6):
        return [r.choice([0, 1, 16, 255, 2**31, 2**32 - 1, r.randrange(2**32)]) for _ in range(r.randrange(n))]

    @classmethod
    def item(cls, r, bad):
        from re import _constants as K
        roll = r.random()
        if roll < 0.35:
            return ["l", cls.cp(r)]
        if roll < 0.65:
            a = cls.cp(r)
            return [r.choice(["r", "r", "r", "u"]), a, max(0, min(0x10ffff, a + r.choice([-3, -1, 0, 1, 2, 5, 26, 60, 300])))]
        if roll < 0.7:
            return ["n"]
        if roll < 0.75:
            return [r.choice("sb"), cls.words(r)]
        if bad and roll < 0.79:
            k = getattr(K, r.choice(cls.OTHER))
            return ["o", int(k), str(k)]
        if bad and roll < 0.88:
            k = r.choice(K.CHCODES)
            return ["c", int(k), str(k)]
        if bad and roll < 0.9:
            k = getattr(K, r.choice(cls.OTHER))
            return ["c", int(k), str(k)]
        k = getattr(K, r.choice(_PFX_CATS))
        return ["c", int(k), str(k)]

    @classmethod
    def case_fns(cls, r):
        roll = r.random()
        if roll < 0.3:
            return None
        if roll < 0.45:
            return "ascii"
        if roll < 0.7:
            return "unicode"
        near = lambda: cls.cp(r)
        return {"low": [list(p) for p in {near(): near() for _ in range(r.randrange(8))}.items()],
                "cased": [near() for _ in range(r.choice([0, 0, 2, 12]))],
                "fixes": [[k, *v] for k, v in {near(): [near() for _ in range(r.randrange(4))] for _ in range(r.choice([0, 3, 10]))}.items()]}

    @classmethod
    def gen(cls, r):
        kind = r.choice(["combine", "bitmap", "codes", "charset", "optimize", "optimize", "optimize", "simple", "info", "info", "info"])
        c = {"mod": "textlibs", "fn": "re.parts", "kind": kind}
        if kind == "combine":
            c.update(f=cls.ints(r), a=cls.ints(r), d=cls.ints(r), t=292 if r.random() < 0.6 else cls.ints(r))
        elif kind == "bitmap":
            cb = r.choice([32, 32, 32, 8, 1, 2, 5, 33, 64, 0, -1, -32, r.randrange(1, 40)])
            n = r.choice([0, 1, 31, 32, 33, 63, 64, 65, 96, 256, abs(cb) * r.randrange(5), abs(cb) * 2 + 1, r.randrange(100)])
            c.update(bits=[r.choice([0, 0, 1, 1, 2, 255]) for _ in range(n)], cb=cb, ba=r.random() < 0.7)
        elif kind == "codes":
            n = r.choice([0, 1, 2, 3, 4, 5, 8, 12, 256, 4 * r.randrange(20), r.randrange(80)])
            c.update(b=[r.choice([0, 1, 127, 128, 255, r.randrange(256)]) for _ in range(n)])
        elif kind == "charset":
            bad = r.random() < 0.6
            c.update(items=[cls.item(r, bad) for _ in range(r.choice([0, 1, 1, 2, 3, 6]))], code=cls.words(r),
                     flags=r.choice([0, 2, 4, 32, 36, 38, 256, r.randrange(1024)]))
        elif kind == "optimize":
            items = [cls.item(r, False) for _ in range(r.choice([0, 1, 1, 2, 3, 4, 8, 14]))]
            if r.random() < 0.15:                # spread characters: BIGCHARSET with repeated chunks
                items += [["l", 256 * r.randrange(256) + r.choice([0, 1, 7])] for _ in range(r.randrange(3, 40))]
            c.update(items=items, case=cls.case_fns(r))
        elif kind == "simple":
            tree = pfx_tree(r, 2)[:r.choice([1, 1, 1, 9])]
            if r.random() < 0.3:
                tree = [r.choice([["lit", 97], ["nlit", 97], ["any"], ["in", [["n"]]]])]
            for _ in range(r.choice([0, 0, 1, 2, 3])):
                tree = [["sub", r.choice([None, None, None, 1]), 0, 0, tree]]
            c.update(tree=tree)
        else:
            M = 2**32 - 1
            tree = pfx_tree(r, r.choice([1, 2, 3]))
            if r.random() < 0.4:
                tree = [["lit", r.choice([97, 97, 98, 0x4e2d])] for _ in range(r.randrange(1, 9))]
                if r.random() < 0.5:
                    i = r.randrange(len(tree))
                    tree[i:] = [["sub", r.choice([None, 1]), 0, 0, tree[i:]]]
            elif r.random() < 0.5:
                tree = [["in", [["n"]] * r.choice([0, 0, 1]) + [i for i in (cls.item(r, False) for _ in range(r.randrange(1, 6)))
                                                                if i[0] in "lr"]]] + tree[:1]
                if r.random() < 0.15:
                    tree = [["in", r.choice([[["c", "CATEGORY_SPACE"], ["c", "CATEGORY_NOT_SPACE"]], [["n"]], [],
                                             [["r", 0, 0x10ffff]], [["n"], ["c", "CATEGORY_WORD"], ["c", "CATEGORY_NOT_WORD"]]])]]
            c.update(tree=tree, flags=r.choice(_PFX_FLAGS + [0, 0, 0, 32, 32]), code=cls.words(r),
                     lo=r.choice([0, 1, 1, 2, 3, 5, M - 1, M, M + 1, 2**64]), hi=r.choice([0, 1, 5, M - 1, M, M + 1, 2**64]))
        return c

    @staticmethod
    def items(l):
        from re import _constants as K
        out = []
        for it in l:
            k = it[0]
            if k == "c":
                out.append((K.CATEGORY, getattr(K, it[2])))
            elif k == "o":
                out.append((getattr(K, it[2]), None))
            elif k == "n":
                out.append((K.NEGATE, None))
            elif k == "l":
                out.append((K.LITERAL, it[1]))
            elif k in "ru":
                out.append((K.RANGE if k == "r" else K.RANGE_UNI_IGNORE, (it[1], it[2])))
            else:
                out.append((K.CHARSET if k == "s" else K.BIGCHARSET, list(it[1])))
        return out

    @staticmethod
    def enc(l):
        out = []
        for op, av in l:
            n = str(op)
            if n in ("LITERAL", "CHARSET", "BIGCHARSET"):
                out.append([{"LITERAL": "l", "CHARSET": "s", "BIGCHARSET": "b"}[n], av if n == "LITERAL" else [int(x) for x in av]])
            elif n in ("RANGE", "RANGE_UNI_IGNORE"):
                out.append(["r" if n == "RANGE" else "u", av[0], av[1]])
            elif n == "CATEGORY":
                out.append(["c", int(av), str(av)])
            elif n == "NEGATE":
                out.append(["n"])
            else:
                raise TypeError(n)
        return out

    @classmethod
    def run(cls, c):
        import _sre
        from re import _compiler as C
        kind = c["kind"]

        def left(f, code):
            code = list(code)
            try:
                res = f(code)
                assert res is None
                e = None
            except Exception as x:
                e = [type(x).__name__, str(x)]
            return [[int(x) for x in code], e]

        def body():
            if kind == "combine":
                if c["t"] == 292:
                    return int(C._combine_flags(c["f"], c["a"], c["d"]))
                return C._combine_flags(c["f"], c["a"], c["d"], c["t"])
            if kind == "bitmap":
                b = bytearray(c["bits"]) if c["ba"] else bytes(c["bits"])
                return C._mk_bitmap(b) if c["cb"] == 32 else C._mk_bitmap(b, c["cb"])
            if kind == "codes":
                return C._bytes_to_codes(bytes(c["b"]))
            if kind == "charset":
                return left(lambda code: C._compile_charset(cls.items(c["items"]), c["flags"], code), c["code"])
            if kind == "optimize":
                k = c["case"]
                if k is None:
                    args = ()
                elif k == "ascii":
                    args = (_sre.ascii_iscased, _sre.ascii_tolower)
                elif k == "unicode":
                    args = (_sre.unicode_iscased, _sre.unicode_tolower, C._EXTRA_CASES)
                else:
                    low, cased = dict(map(tuple, k["low"])), set(k["cased"])
                    fixes = {p[0]: tuple(p[1:]) for p in k["fixes"]}
                    args = (lambda x: x in cased, lambda x: low.get(x, x), fixes or None)
                out, h = C._optimize_charset(cls.items(c["items"]), *args)
                return [cls.enc(out), h]
            st = sre_parse.State()
            p = sre_parse.SubPattern(st, pfx_dec(c["tree"], st))
            if kind == "simple":
                return C._simple(p)
            p.getwidth = lambda: (c["lo"], c["hi"])
            return left(lambda code: C._compile_info(code, p, c["flags"]), c["code"])
        return common.py_result(body)


@area("re", 8)
class ReArea:
    ATOMS = ["a", "b", "c", "x", "1", "_", " ", "-", ".", "^", "$", r"\d", r"\w", r"\s", r"\D", r"\W", r"\S", r"\b",
             r"\B", r"\A", r"\Z", r"\z", r"\n", r"\t", r"\\", r"\x41", r"\101", r"\0", r"\07", r"\377", r"\400",
             r"A", r"\U00000041", r"\U00110000", r"\q", r"\_", r"\.", r"\8", r"\1", r"\2", r"\12", r"\123", "é"]
    SETS = ["[a]", "[^a]", "[ab]", "[^ab]", "[a-c]", "[a-c0]", "[]a]", "[^]a]", "[a-]", "[-a]", "[\\d]", "[^\\s]", "[\\w-]",
            "[\\d-a]", "[a-\\d]", "[c-a]", "[", "[a", "[a-", "[\\", "[\\x4]", "[\\400]", "[\\8]", "[\\q]", "[\\b]",
            "[\\x41-\\x43]", "[a-a]", "[aa]", "[--a]", "[[a]", "[a&&b]"]
    QUANT = ["*", "+", "?", "*?", "+?", "??", "*+", "++", "?+", "{2}", "{1,3}", "{,3}", "{2,}", "{,}", "{}", "{a}", "{1",
             "{1,", "{3,1}", "{0}", "{0,0}", "{1,3}?", "{1,3}+", "{4294967295}", "{4294967294}", "{4294967296}", "**",
             "*?+", "{" + "9" * 5000 + "}", "{1," + "9" * 4400 + "}", "{" + "9" * 4300 + "}"]
    FLAGS = ["(?i)", "(?m)", "(?s)", "(?x)", "(?a)", "(?L)", "(?u)", "(?i:", "(?-i:", "(?i-s:", "(?a:", "(?-a:", "(?L:",
             "(?u:", "(?ia:", "(?iz)", "(?-z:", "(?i-:", "(?-:", "(?-i)", "(?i-i:", "(?1)", "(?i", "(?-", "(?i-", "(?i-s"]

    @classmethod
    def gen_pat(cls, r, depth=0):
        out = []
        for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4])):
            roll = r.random()
            if roll < 0.32:
                out.append(r.choice(cls.ATOMS))
            elif roll < 0.42:
                out.append(r.choice(cls.SETS))
            elif roll < 0.52:
                out.append(r.choice(cls.QUANT))
            elif roll < 0.57:
                out.append(r.choice(cls.FLAGS))
            elif roll < 0.62:
                out.append("|")
            elif depth < 3:
                inner = cls.gen_pat(r, depth + 1)
                n = r.choice(["g", "g", "g", "nc", "name", "ref", "la", "nla", "lb", "nlb", "atomic", "cond", "condname",
                              "comment", "open", "close", "badext"])
                out.append({"g": f"({inner})", "nc": f"(?:{inner})", "name": f"(?P<n{r.randrange(3)}>{inner})",
                            "ref": r.choice(["(?P=n0)", "(?P=n1)", "(?P=)", "(?P=1a)", "(?P<>a)", "(?P<1a>a)", "(?P<a", "(?P"]),
                            "la": f"(?={inner})", "nla": f"(?!{inner})", "lb": f"(?<={inner})", "nlb": f"(?<!{inner})",
                            "atomic": f"(?>{inner})",
                            "cond": f"(?({r.choice('0123')}){inner}|{cls.gen_pat(r, depth + 1)})",
                            "condname": f"(?(n{r.randrange(2)}){inner})",
                            "comment": r.choice(["(?#x)", "(?#", "(?#)"]), "open": "(", "close": ")",
                            "badext": r.choice(["(?", "(?P>a)", "(?<a)", "(?<", "(?Z)", "(?P", "(?(", "(?()", "(?(a", "(?(1)a|b|c)"])}[n])
        return "".join(out)

    CHARS = ["a", "b", "k", "s", "i", "K", "S", "I", "z", "0", "9", "_", " ", "-", "é", "É", "ſ", "K", "ı", "İ", "µ", "Μ", "ß",
             "σ", "ς", "Σ", "中", "€", "\U00010400", "\U00010428", "ǅ"]

    @classmethod
    def cset(cls, r):
        parts = []
        for _ in range(r.choice([1, 1, 2, 3, 4, 6, 20])):
            roll = r.random()
            if roll < 0.45:
                parts.append(r.choice(cls.CHARS))
            elif roll < 0.75:
                a = r.choice([0x30, 0x41, 0x61, 0xc0, 0x100, 0x370, 0x400, 0x4e00, 0xa7c0, 0xfb00, 0xff00, 0xffe0, 0x10400, 0x16ea0, 0x1f600])
                # only ranges that start near the top of the BMP may cross it: one starting low
                # costs 65536 table lookups and reaches no other branch
                b = a + r.choice([0, 1, 2, 5, 25, 26, 100, 300] + ([70000] if a >= 0xff00 else []))
                parts.append(chr(a) + "-" + chr(min(b, 0x10ffff)))
            else:
                parts.append(r.choice(["\\d", "\\D", "\\s", "\\S", "\\w", "\\W"]))
        return "[" + r.choice(["", "", "", "^"]) + "".join(parts) + "]"

    @classmethod
    def compile_pat(cls, r):
        def atom():
            roll = r.random()
            if roll < 0.35:
                return r.choice(cls.CHARS)
            if roll < 0.7:
                return cls.cset(r)
            if roll < 0.8:
                return r.choice([".", "\\d", "\\w", "\\s", "\\b", "\\B", "^", "$", "\\A", "\\Z"])
            return "(" + r.choice(["", "?:", "?i:", "?a:", "?P<x>", "?>", "?-i:", "?s:", "?m:"]).replace("?P<x>", "?P<x%d>" % r.randrange(10**6)) + atom() + atom() + ")"

        def item():
            a = atom()
            if a[0] in "^$\\" and len(a) < 3 or a in ("^", "$"):
                return a
            return a + r.choice(["", "", "", "*", "+", "?", "*?", "+?", "*+", "{2,3}", "{2}?", "{1,4}+"])

        n = r.choice([0, 1, 1, 2, 3, 5])
        body = "".join(item() for _ in range(n))
        roll = r.random()
        if roll < 0.15:
            return body + "|" + "".join(item() for _ in range(2))
        if roll < 0.25:
            return "(?=" + body + ")" + item()
        if roll < 0.35:
            return "(?<=" + r.choice(cls.CHARS) + cls.cset(r) + ")" + body
        if roll < 0.42:
            return "(?<!" + r.choice(cls.CHARS) + "*)" + body
        if roll < 0.5:
            return "ab|ac|" + item()
        if roll < 0.6:
            return r.choice(["abcabd", "(ab)c", "(a)(b)c", "(?:ab)c", "(?i)ab", "ab(?i:c)d", "1(2)3", "aa", "aba", "abab",
                             # a long group and deep nesting: the prefix searches have no depth limit
                             "(" + "ab" * 50 + ")", "(?:x" + "y" * 80 + ")", "(" * 70 + "[ab]" + ")" * 70,
                             "(" * 70 + "c" + ")" * 70, "(?s:(?m:" + "q" * 70 + "))"]) + body
        return body

    @classmethod
    def gen(cls, r):
        if os.environ.get("RE_PARTS") == "1" or r.random() < 0.08:
            return ReParts.gen(r)
        if os.environ.get("RE_PSR") == "1" or r.random() < 0.15:
            return re_parser.gen(r, re_nodes)
        if os.environ.get("RE_VALIDATE") == "1":
            return cls.gen_validate(r)
        if os.environ.get("RE_SRE") == "1" or r.random() < 0.06:
            return ReSre.gen(r)
        pat = cls.gen_pat(r)
        if r.random() < 0.05:
            pat += "\n" + cls.gen_pat(r)
        if r.random() < 0.1:
            pat = "(?x) " + pat.replace("a", " a # c\n")
        if r.random() < 0.35:
            # groups first, so backreferences and conditionals parse
            refs = [r"\1", r"\2", "(?P=n0)", "(?(1)x|y)", "(?(n0)x)", "(?(2)x)", "(?(n0)|y)", r"(?<=\1)", r"(?<=(?P=n0))",
                    "(?(1)x|y|z)", "(?<=(a)\\1)", "(?(3)x)", r"[\1]", "(?(1)(?(2)x|y)|z)"]
            pat = ("(?P<n0>" + r.choice(["a", "ab", "a|bc", "a*", "(?:a)"]) + ")(" + r.choice(["b", "", "b?"]) + ")"
                   + cls.gen_pat(r, 2) + r.choice(refs) + r.choice(cls.QUANT[:8] + ["", "", ""]))
        text = r.random() < 0.8
        flags = r.choice([0, 0, 0, 0, 0, 2, 8, 16, 64, 256] + ([32, 4, 256 | 32, 4 | 256] if r.random() < 0.3 else [0]))
        if not text:
            pat = pat.replace("é", "\xe9")
        c = {"mod": "textlibs", "fn": "re.parse", "pat": [ord(x) for x in pat], "text": text, "flags": flags}
        if os.environ.get("RE_DIS") == "1":
            return cls.gen_dis(r)
        if os.environ.get("RE_PFX") == "1" or r.random() < 0.05:
            return cls.gen_pfx(r)
        if os.environ.get("RE_COMP") == "1" or r.random() < 0.08:
            return cls.gen_comp(r)
        if os.environ.get("RE_MOD") == "1" or r.random() < 0.12:
            return ReMod.gen_tpl(r) if r.random() < 0.25 else ReMod.gen_mod(r)
        if os.environ.get("RE_SEM") == "1" or r.random() < 0.1:
            return cls.gen_sem(r)
        if os.environ.get("RE_EXEC") == "1" or r.random() < 0.5:
            return cls.gen_exec(r)
        if r.random() < 0.45:
            c["fn"] = "re.code"
            # charsets, case folding and literal prefixes
            if r.random() < 0.6:
                pat = cls.compile_pat(r)
                c["pat"] = [ord(x) for x in pat]
                c["text"] = text = all(ord(x) < 256 for x in pat) is False or r.random() < 0.85
                c["flags"] = r.choice([0, 2, 2, 2, 8, 16, 256, 2 | 256, 2 | 8] + ([4, 2 | 4] if not text else []))
        elif r.random() < 0.4:
            c["fn"] = "re.template"
            c["repl"] = [ord(x) for x in "".join(r.choice(
                ["a", "\\1", "\\2", "\\0", "\\07", "\\123", "\\400", "\\g<1>", "\\g<0>", "\\g<n0>", "\\g<zz>", "\\g<", "\\g", "\\g<>",
                 "\\g<1", "\\g<1a>", "\\8", "\\12", "\\n", "\\\\", "\\q", "\\_", "\\.", "\\g<" + "9" * 5000 + ">",
                 "\\g<2147483647>", "\\g<99>"]) for _ in range(r.choice([0, 1, 2, 3])))]
        return c

    COMP_EXTRA = [r"(?<=a|bc)", r"(?<!a*)x", r"(?<=(?:a{65536}){65536})", r"(?<=(?:a{65536}){65536,65537})",
                  r"(?<!(?:a{65535}){65537})x", r"(?<=ab)(?<!c)", r"(?=a|bc)", r"(a)(?(1)b|cd)", r"(a)(?(1)b)",
                  r"(a)(?(1)|c)", r"(a)?(?(1)(?<=a|bc))", r"(?>a|bc)+", r"(?:ab)*+", r"(?:a|b)++", r"a{2,5}?",
                  r"(?:ab){1,3}", r"(?:a(?:b|c))*", r"(a)\1", r"(?i)(a)\1", r"(?P<n>a)(?P=n)", r"(?:(?:a)|(?:b))",
                  r"[^\W\d]", r"[\s\S]", r"[^\s\S]x", r"(?:)", r"a|", r"|a", r"(?<=a(?=b))", r"\b\B^$\A\Z",
                  r"(?m)^a$", r"(?s).", r"(?x) a b", r"(?i:k)(?-i:k)", r"(?a:\w)(?u:\b)", r"(?<=(a)\1)",
                  r"((((a))))", r"(?:(?:(?:a|b)c)?d)+?", r"x(?<=(?:ab|cd))", "ſ|K|ß|ﬅ|ς", "(?i)ſ|K|ß|ﬅ|ς|İ|ı"]

    PFX_EXTRA = ["ab", "(?i)ab", "(?i)1b", "(?a)(?i)1b", "ab|cd|ef", "(?a)(?i)1x|2y", "(?ai)1x|by", "a|", "|a", "ab|",
                 "[a-c\\d]", "(?ai)[1-3\\d]", "(?ai)[0-9a]", "(?i)[\U00010000-\U00010002]", "(?i)[\uffff-\U00010000]",
                 "(?:(?a:\\w))", "(?i:(1a))", "x*", "(?ui:k)", "(?ui:1)", "ab(c)d", "(?:ab)(c)x*", "((a)b)c", "x(?:(a)b)",
                 "(?i:a)bc", "a(?i:1b)c", "", "(?:(?:(1)2)3)4", "1(?:2(3))4", "(?i)1(?-i:a)2", "(?i:1)(?-i:a)b", "(?L)1",
                 "(?iL)1a", "1(?iL:2)3", "(?:1|2)x", "(?:12|34)", "(?i)ſ|K|ß", "1(?=2)", "(1)\\1", "[^1]", "[1]2",
                 "(?s:(?m:" + "q" * 30 + "))", "(" * 20 + "c" + ")" * 20, "(?x) 1 2 3"]

    @classmethod
    def gen_pfx(cls, r):
        if r.random() < 0.5:
            for _ in range(30):
                roll = r.random()
                if roll < 0.3:
                    pat = cls.compile_pat(r)
                elif roll < 0.55:
                    pat = cls.gen_pat(r)
                elif roll < 0.85:
                    pat = r.choice(cls.PFX_EXTRA)
                else:
                    pat = r.choice(cls.PFX_EXTRA) + r.choice(cls.PFX_EXTRA)
                text = r.random() < 0.75 or any(ord(x) > 255 for x in pat)
                flags0 = r.choice([0, 0, 2, 8, 16, 2 | 8, 64, 256, 2 | 256] + ([4, 2 | 4] if not text else [32, 2 | 32]))
                try:
                    p = sre_parse.parse(pat if text else pat.encode("latin-1"), flags0)
                    break
                except Exception:
                    continue
            else:
                p, flags0 = sre_parse.parse("a", 0), 0
            tree = re_nodes(p.data)
            flags = p.state.flags | flags0
        else:
            tree = pfx_tree(r, r.choice([1, 2, 3]))
            flags = r.choice(_PFX_FLAGS)
        if r.random() < 0.3:
            for b in (2, 4, 8, 16, 32, 64, 256):
                if r.random() < 0.25:
                    flags ^= b
        return {"mod": "textlibs", "fn": "re.pfx", "tree": tree, "flags": flags}

    @classmethod
    def run_pfx(cls, c):
        from re import _compiler

        def body():
            st = sre_parse.State()
            p = sre_parse.SubPattern(st, pfx_dec(c["tree"], st))
            cp = _compiler._get_charset_prefix(p, c["flags"])
            pfx, skip, got = _compiler._get_literal_prefix(p, c["flags"])
            return {"cp": None if cp is None else [re_item(o, a) for o, a in cp],
                    "lp": [[int(x) for x in pfx], skip, got]}
        return common.py_result(body)

    # re.dis: `_compiler.dis(code)` on `_code(parse(p, flags), flags)` (every opcode kind), on mutated
    # copies (truncated, words replaced by boundary values, inserted or dropped) and on short random
    # lists. The result is everything written to stdout, as code points, and the exception if one
    # ended it. A list whose run writes more than DIS_CAP characters (a loop on a negative skip, a huge
    # BIGCHARSET count) is not emitted.
    DIS_CAP = 20000
    DIS_EXTRA = ["abc", "abc|abd", "(?i)abc", "a[bc]d", "[a-z0-9_]x", "[^a-z]", "[\\w\\-]", "[ab\\d]", "[\\s\\S]",
                 "[Ā-Đ̀Ѐ-Ѕ一]", "[^ĀȀ̀ЀԀ؀܀]",
                 "(?i)[Ѐ-А]", "(?i)[a-zĀ]", "(?i)k", "(?i)ı", "(?i)[^k]", "x*?y", "(?:ab)*+",
                 "a{2,5}?", "(?:ab){1,3}", "(?:a|bc)+", "(?>a|bc)", "(a)(?(1)b|cd)", "(a)(?(1)b)", "(?<=ab)c",
                 "(?<!a)b", "(?=a|bc)", "(?!x)", "(a)\\1", "(?i)(a)\\1", "\\b\\B^$\\A\\Z", "(?m)^a$", "(?s).", ".",
                 "\\d\\D\\s\\S\\w\\W", "(?a)\\w\\b", "(?u)\\b", "a|b|c", "a|", "|a", "(?:)", "((a)b)c",
                 "(?P<x>a)(?P=x)", "a++b", "[^\\W\\d]", "\\x00\\x7f\\xff", "'\"", "\\\\", "€\U0001f600",
                 "\ud800", "(?x) a b", "x{4294967294}", "x{3,}", "(?:a*)*", "a" * 30, "(?i)ſ|K|ß"]
    DIS_BYTES = [b"abc", b"(?L)a", b"(?Li)a", b"(?Li)[a-c]", b"(?Li)\\w", b"(?L)\\b", b"(?Li)(a)\\1", b"[\\x00-\\xff]",
                 b"(?i)ab", b"\\xe9", b"(?L)[^a]"]
    DIS_WORDS = [0, 1, 2, 3, 7, 9, 10, 12, 13, 14, 15, 24, 25, 27, 42, 43, 44, -1, -2, -43, -44, 0x7f, 0x10ffff,
                 0x110000, 0xd800, 2 ** 31, 2 ** 32 - 1, 2 ** 32, 2 ** 63 - 1, 2 ** 63, -2 ** 63, -2 ** 63 - 1,
                 2 ** 64, 10 ** 4300 - 1, 10 ** 4300, -10 ** 4300, 10 ** 5000, 5, 6, 8]

    @staticmethod
    def dis_run(code, cap):
        import io
        from re import _compiler

        class Capped(io.StringIO):
            def write(self, s):
                if self.tell() + len(s) > cap:
                    raise OverflowError("dis-cap")
                return super().write(s)
        out = Capped()
        old = sys.stdout
        sys.stdout = out
        try:
            _compiler.dis(code)
            exc = None
        except OverflowError as e:
            if str(e) == "dis-cap":
                return None
            exc = [type(e).__name__, str(e)]
        except Exception as e:
            exc = [type(e).__name__, str(e)]
        finally:
            sys.stdout = old
        return {"out": [ord(x) for x in out.getvalue()], "exc": exc}

    @classmethod
    def gen_dis(cls, r):
        from re import _compiler
        code = None
        for _ in range(30):
            roll = r.random()
            if roll < 0.15:
                pat = r.choice(cls.DIS_BYTES)
                flags = r.choice([0, 0, 2, 4, 2 | 4])
            else:
                pat = (cls.compile_pat(r) if roll < 0.45 else cls.gen_pat(r) if roll < 0.6 else
                       r.choice(cls.DIS_EXTRA) + (r.choice(cls.DIS_EXTRA) if r.random() < 0.3 else ""))
                flags = r.choice([0, 0, 0, 2, 8, 16, 64, 256, 2 | 256, 32, 2 | 32])
            try:
                code = [int(x) for x in _compiler._code(sre_parse.parse(pat, flags), flags)]
                break
            except Exception:
                continue
        if code is None:
            code = [17, 0, 1]
        roll = r.random()
        if roll < 0.12:
            code = [r.choice(cls.DIS_WORDS) if r.random() < 0.3 else r.randrange(45) for _ in range(r.randrange(8))]
        elif roll < 0.17:
            # a `to` at or before its own line: JUMP or GROUPREF_EXISTS with a skip <= 0 between simple opcodes
            jump = [15, r.choice([-1, -2, -3, 0])] if r.random() < 0.6 else [12, r.randrange(3), r.choice([-1, -2, 0])]
            code = ([r.choice([0, 1, 2, 3, 21]) for _ in range(r.randrange(4))] + jump +
                    [r.choice([0, 1, 2, 3, 21]) for _ in range(r.randrange(3))])
        elif roll < 0.5:
            for _ in range(r.choice([1, 1, 2, 3])):
                k = r.random()
                p = r.randrange(len(code) + 1)
                if k < 0.3:
                    code = code[:p]
                elif k < 0.75 and p < len(code):
                    code[p] = r.choice(cls.DIS_WORDS)
                elif k < 0.9:
                    code.insert(p, r.choice(cls.DIS_WORDS))
                elif p < len(code):
                    del code[p]
        if cls.dis_run(code, cls.DIS_CAP) is None:
            return None
        enc = [x if abs(x) < 2 ** 200 else {"h": ("-" if x < 0 else "") + format(abs(x), "x")} for x in code]
        return {"mod": "textlibs", "fn": "re.dis", "code": enc}

    @classmethod
    def run_dis(cls, c):
        code = [x if isinstance(x, int) else (-1 if x["h"].startswith("-") else 1) * int(x["h"].lstrip("-"), 16)
                for x in c["code"]]
        return common.py_result(lambda: cls.dis_run(code, 10 ** 9))

    @classmethod
    def gen_comp(cls, r):
        for _ in range(30):
            roll = r.random()
            if roll < 0.4:
                pat = cls.compile_pat(r)
            elif roll < 0.7:
                pat = cls.gen_pat(r)
            elif roll < 0.85:
                pat = r.choice(cls.COMP_EXTRA)
            else:
                pat = r.choice(cls.COMP_EXTRA) + cls.compile_pat(r)
            text = r.random() < 0.75 or any(ord(x) > 255 for x in pat)
            flags0 = r.choice([0, 0, 2, 8, 16, 2 | 8, 64, 256, 2 | 256] + ([4, 2 | 4] if not text else [32, 2 | 32]))
            try:
                src = pat if text else pat.encode("latin-1")
                p = sre_parse.parse(src, flags0)
                break
            except Exception:
                continue
        else:
            p, flags0 = sre_parse.parse("a", 0), 0
        flags = p.state.flags | flags0
        if r.random() < 0.3:
            for b in (2, 4, 8, 16, 32, 256):
                if r.random() < 0.25:
                    flags ^= b
        gw = [None if w is None else list(w) for w in p.state.groupwidths]
        inj = r.choice([0, 0, 0.05, 0.15, 0.4])
        tree = comp_enc(p.data, r, inj)
        st = comp_state(gw)
        return {"mod": "textlibs", "fn": "re.comp", "tree": tree, "flags": flags, "gw": gw,
                "prefix": r.choice([[], [], [7], [1, 2, 3], [0] * 5]),
                "widths": comp_widths(tree, st, [])}

    @classmethod
    def run_comp(cls, c):
        from re import _compiler

        def body():
            st = comp_state(c["gw"])
            data = comp_dec(c["tree"], st)
            code = list(c["prefix"])
            try:
                _compiler._compile(code, data, c["flags"])
            except Exception as e:
                return {"code": [int(x) for x in code], "exc": [type(e).__name__, str(e)]}
            return {"code": [int(x) for x in code], "exc": None}
        return common.py_result(body)

    SEM_ATOMS = ["a", "b", "c", "a", "b", "A", "s", "k", ".", "[ab]", "[^a]", "[a-c]", "\\w", "\\W", "\\d", "\\s", "\\b",
                 "\\B", "^", "$", "\\A", "\\Z", ""]

    @classmethod
    def gen_tree(cls, r, d, st):
        """A pattern as text. st is [groups opened, groups closed]: a conditional or a backreference
        names a closed group, since one that tests its own open group is a recorded refutation."""
        c = r.random()
        if d <= 0 or c < 0.3:
            return r.choice(cls.SEM_ATOMS)
        if c < 0.45:
            return cls.gen_tree(r, d - 1, st) + cls.gen_tree(r, d - 1, st)
        if c < 0.58:
            return "(?:" + cls.gen_tree(r, d - 1, st) + "|" + cls.gen_tree(r, d - 1, st) + ")"
        if c < 0.73:
            st[0] += 1
            g = st[0]
            inner = cls.gen_tree(r, d - 1, st)
            st[1].append(g)
            return "(" + inner + ")"
        if c < 0.88:
            q = r.choice(["*", "+", "?", "{2}", "{1,2}", "{0,2}", "{2,3}", "{2,}"]) + r.choice(["", "", "?", "+"])
            return "(?:" + cls.gen_tree(r, d - 1, st) + ")" + q
        if c < 0.91:
            return "(?>" + cls.gen_tree(r, d - 1, st) + ")"
        if c < 0.94:
            return r.choice(["(?=", "(?!"]) + cls.gen_tree(r, d - 1, st) + ")"
        if c < 0.96:
            st[0] += 2
            st[1].extend([st[0] - 1])
            st[1].append(st[0])
            body = r.choice(["(a)()", "(.)()", "(a)()b", "(a|b)()", "(?:(a)|b)()"])
            return r.choice(["(?<=", "(?<!"]) + body + ")"
        if st[1]:
            g = r.choice(st[1])
            if r.random() < 0.5:
                return "\\%d" % g
            return "(?(%d)%s|%s)" % (g, cls.gen_tree(r, d - 1, st), cls.gen_tree(r, d - 1, st))
        return "b"

    @classmethod
    def gen_sem(cls, r):
        flags = r.choice([0, 0, 0, 2, 2, 8, 16, 256, 2 | 256, 2 | 16])
        while True:
            pat = cls.gen_tree(r, r.choice([2, 3, 3, 4]), [0, []])
            try:
                re.compile(pat, flags)
                break
            except Exception:
                continue
        alpha = "aabbcAskK _\n\xe9\xc9\u017f\u212a"
        subj = "".join(r.choice(alpha) for _ in range(r.randint(0, 6)))
        return {"mod": "textlibs", "fn": "re.sem", "pat": [ord(x) for x in pat], "flags": flags,
                "s": [ord(x) for x in subj], "full": r.random() < 0.4}

    @classmethod
    def run_sem(cls, c):
        pat = "".join(map(chr, c["pat"]))
        subj = "".join(map(chr, c["s"]))

        def body():
            m = (re.fullmatch if c["full"] else re.match)(pat, subj, c["flags"])
            if m is None:
                return None
            gs = [None if m.span(i) == (-1, -1) else list(m.span(i)) for i in range(1, m.re.groups + 1)]
            return {"stop": m.end(), "groups": gs, "last": m.lastindex}
        return common.py_result(body)

    @classmethod
    def gen_validate(cls, r):
        pat = cls.compile_pat(r) if r.random() < 0.7 else cls.gen_pat(r)
        try:
            p = _sre_parse(pat)
            code = _sre_code(p)
            groups = p.state.groups - 1
        except Exception:
            code, groups = [1], 0
        code = list(code)
        for _ in range(r.choice([0, 1, 1, 2, 3])):
            i = r.randrange(len(code))
            k = r.random()
            if k < 0.1 and len(code) > 1:
                del code[i]
            elif k < 0.2:
                code.insert(i, r.choice([0, 1, 2, 3, 4, 5, 6, 15, 17, 21]))
            else:
                code[i] = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29,
                                    30, 42, 43, code[i] + 1, code[i] - 1 if code[i] else 0, code[i] + 2, len(code), 2**29, 2**32 - 1])
        if r.random() < 0.1:
            code = code[:r.randrange(len(code) + 1)]
        # OobReach (ReSreValidate.lean): the validator's walk reaches, every earlier check passing, an
        # IN with a skip below 2 (code[skip-2], sre.c:2008) or an INFO with a skip below 6, flags
        # PREFIX or PREFIX|LITERAL and an overlap table running past the array (sre.c:2052-2055); the
        # validator then reads outside the array, which is undefined behaviour, not an outcome to
        # compare. Every other code is compared, including code with those shapes the walk never reaches.
        groups = r.choice([groups, groups, groups, 0, groups + 1, -1])
        if cls.oob_reach(code, groups):
            code = [1]
        return {"mod": "textlibs", "fn": "re.validate", "text": True, "pat": [], "flags": 0, "code": code,
                "groups": groups}

    @staticmethod
    def oob_reach(code, groups):
        """OobReach of ReSreValidate.lean, computed by walking the code as _validate_outer and
        _validate_inner do (sre.c:1843-2252): True when a read outside the array is reached."""
        if any(w < 0 or w >= 2**32 for w in code):
            return False  # OverflowError before the validator runs (sre.c:1654-1666)

        class Fail(Exception):
            pass

        class Oob(Exception):
            pass

        n, M = len(code), 2**32

        def rd(i):
            if i < 0 or i >= n:
                raise Oob
            return code[i]

        def uptr(x):
            return x + 2**64 if x < 0 else x

        def get(pos, end):
            if pos >= end:
                raise Fail
            return rd(pos)

        def skip_adj(pos, end, adj):
            s = get(pos, end)
            if (s - adj) % M > uptr(end - pos):
                raise Fail
            return s

        def charset(pos, end):
            while pos < end:
                op = get(pos, end)
                if op == 21:  # NEGATE
                    pos += 1
                elif op == 16:  # LITERAL
                    get(pos + 1, end)
                    pos += 2
                elif op in (22, 42):  # RANGE, RANGE_UNI_IGNORE
                    get(pos + 1, end)
                    get(pos + 2, end)
                    pos += 3
                elif op == 9:  # CHARSET
                    if 8 > uptr(end - (pos + 1)):
                        raise Fail
                    pos += 9
                elif op == 10:  # BIGCHARSET
                    arg = get(pos + 1, end)
                    if 64 > uptr(end - (pos + 2)):
                        raise Fail
                    for i in range(256):
                        if (rd(pos + 2 + i // 4) >> (8 * (i % 4))) & 255 >= arg:
                            raise Fail
                    off = (arg * 8) % M
                    if off > uptr(end - (pos + 66)):
                        raise Fail
                    pos += 66 + off
                elif op == 8:  # CATEGORY
                    if get(pos + 1, end) > 17:
                        raise Fail
                    pos += 2
                else:
                    raise Fail

        def inner(pos, end):
            if pos > end:
                raise Fail
            while pos < end:
                op = get(pos, end)
                pos += 1
                if op == 17:  # MARK
                    if get(pos, end) >= 2 * groups:
                        raise Fail
                    pos += 1
                elif op in (16, 20, 32, 33, 40, 41, 36, 37):  # LITERAL kinds
                    get(pos, end)
                    pos += 1
                elif op in (0, 1, 2, 3):  # FAILURE, SUCCESS, ANY, ANY_ALL
                    pass
                elif op == 6:  # AT
                    if get(pos, end) > 11:
                        raise Fail
                    pos += 1
                elif op in (13, 31, 39, 35):  # IN kinds
                    skip = skip_adj(pos, end, 0)
                    pos += 1
                    charset(pos, pos + skip - 2)
                    if rd(pos + (skip - 2) % M) != 0:
                        raise Fail
                    pos += (skip - 1) % M
                elif op == 14:  # INFO
                    skip = skip_adj(pos, end, 0)
                    pos += 1
                    newcode = pos + skip - 1
                    flags = get(pos, end)
                    get(pos + 1, end)
                    get(pos + 2, end)
                    pos += 3
                    if flags & (M - 1 - 7) or (flags & 1 and flags & 4) or (flags & 2 and not flags & 1):
                        raise Fail
                    if flags & 1:
                        plen = get(pos, end)
                        get(pos + 1, end)
                        pos += 2
                        if plen > uptr(newcode - pos):
                            raise Fail
                        pos += plen
                        if plen > uptr(newcode - pos):
                            raise Fail
                        for i in range(plen):
                            if rd(pos + i) >= plen:
                                raise Fail
                        pos += plen
                    if flags & 4:
                        charset(pos, newcode - 1)
                        if rd(newcode - 1) != 0:
                            raise Fail
                        pos = newcode
                    elif pos != newcode:
                        raise Fail
                elif op == 7:  # BRANCH
                    target = None
                    while True:
                        skip = skip_adj(pos, end, 0)
                        pos += 1
                        if skip == 0:
                            break
                        if inner(pos, pos + skip - 3):
                            raise Fail
                        pos += (skip - 3) % M
                        if get(pos, end) != 15:
                            raise Fail
                        pos += 1
                        skip = skip_adj(pos, end, 0)
                        pos += 1
                        if target is None:
                            target = pos + skip - 1
                        elif pos + skip - 1 != target:
                            raise Fail
                    if pos != target:
                        raise Fail
                elif op in (24, 26, 29, 23, 28):  # REPEAT_ONE kinds, REPEAT kinds
                    adj = 4 if op in (24, 26, 29) else 3
                    skip = skip_adj(pos, end, 0)
                    mn = get(pos + 1, end)
                    mx = get(pos + 2, end)
                    pos += 3
                    if mn > mx or mx > M - 1:
                        raise Fail
                    if inner(pos, pos + skip - adj):
                        raise Fail
                    pos += (skip - adj) % M
                    op2 = get(pos, end)
                    pos += 1
                    if op in (24, 26, 29, 28):
                        if op2 != 1:
                            raise Fail
                    elif op2 not in (18, 19):
                        raise Fail
                elif op == 27:  # ATOMIC_GROUP
                    skip = skip_adj(pos, end, 0)
                    pos += 1
                    if inner(pos, pos + skip - 2):
                        raise Fail
                    pos += (skip - 2) % M
                    if get(pos, end) != 1:
                        raise Fail
                    pos += 1
                elif op in (11, 30, 38, 34):  # GROUPREF kinds
                    if get(pos, end) >= groups:
                        raise Fail
                    pos += 1
                elif op == 12:  # GROUPREF_EXISTS
                    if get(pos, end) >= groups:
                        raise Fail
                    pos += 1
                    skip = skip_adj(pos, end, 1)
                    rc = inner(pos + 1, pos + skip - 1)
                    if rc == 1:
                        pos += (skip - 2) % M
                        skip = skip_adj(pos, end, 0)
                        pos += 1
                        rc = inner(pos, pos + skip - 1)
                    if rc:
                        raise Fail
                    pos += (skip - 1) % M
                elif op in (4, 5):  # ASSERT, ASSERT_NOT
                    skip = skip_adj(pos, end, 0)
                    get(pos + 1, end)
                    pos += 1
                    if inner(pos + 1, pos + skip - 2):
                        raise Fail
                    pos += (skip - 2) % M
                    if get(pos, end) != 1:
                        raise Fail
                    pos += 1
                elif op == 15:  # JUMP
                    if pos + 1 != end:
                        raise Fail
                    return 1
                else:
                    raise Fail
            return 0

        try:
            if groups < 0 or groups > (2**31 - 1) // 2 or n == 0 or code[n - 1] != 1:
                raise Fail
            inner(0, n - 1)
        except Fail:
            return False
        except Oob:
            return True
        return False

    @classmethod
    def run_validate(cls, c):
        rd, wr = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(rd)
            try:
                _sre.compile(None, 0, c["code"], c["groups"], {}, ())
                out = {"ok": True}
            except Exception as e:
                out = {"exc": type(e).__name__, "msg": str(e)}
            os.write(wr, json.dumps(out).encode())
            os._exit(0)
        os.close(wr)
        buf = b""
        while True:
            chunk = os.read(rd, 4096)
            if not chunk:
                break
            buf += chunk
        os.close(rd)
        _, status = os.waitpid(pid, 0)
        if os.WIFSIGNALED(status) or not buf:
            return {"exc": "SegmentationFault", "msg": ""}
        return json.loads(buf)

    @classmethod
    def gen_scanner(cls, r):
        pool = ["a", "b+", "[a-c]", r"\\w+", r"\\d", r"\\s", "é", "(?i)a", "(?x) a b", "(a)", "(a)(b)", "x|y", "", "a*", r"(a)\\1", "(?i:b)", "."]
        n = r.choice([0, 1, 2, 3])
        phrases = [r.choice(pool).replace("\\\\", "\\") for _ in range(n)]
        flags = r.choice([0, 0, 2, 8, 16, 256, 32])
        s = "".join(r.choice("abcxyAB é1 ٣") for _ in range(r.choice([0, 1, 2, 3, 5, 8])))
        return {"mod": "textlibs", "fn": "re.scanner", "text": True, "pat": [], "phrases": [[ord(x) for x in ph] for ph in phrases],
                "flags": flags, "s": [ord(x) for x in s]}

    @classmethod
    def run_scanner(cls, c):
        phrases = ["".join(map(chr, ph)) for ph in c["phrases"]]
        lex = [(ph, None if i % 3 == 2 else i) for i, ph in enumerate(phrases)]

        def body():
            r, rest = re.Scanner(lex, c["flags"]).scan("".join(map(chr, c["s"])))
            return [r, [ord(x) for x in rest]]

        return common.py_result(body)

    @classmethod
    def gen_exec(cls, r):
        k = r.random()
        if k < 0.04:
            return cls.gen_validate(r)
        if k < 0.08:
            return cls.gen_scanner(r)
        if k < 0.10:
            s = "".join(r.choice("ab.*()[]{}?+-|^$\\&~# \t\n\r\x0b\x0c/é_%") for _ in range(r.choice([0, 1, 3, 8])))
            return {"mod": "textlibs", "fn": "re.escape", "text": True, "pat": [], "flags": 0, "s": [ord(x) for x in s]}
        if k < 0.12:
            f = r.choice(["sub", "subn", "split"])
            c = {"mod": "textlibs", "fn": "re.args", "text": True, "pat": [], "flags": 0, "f": f,
                 "args": [r.choice([0, 1, 2]) for _ in range(r.choice([0, 0, 1, 1, 2, 3, 4]))]}
            if r.random() < 0.3:
                c["kw1"] = r.choice([0, 1, 2])
            if r.random() < 0.3:
                c["kw2"] = r.choice([0, 2])
            return c
        for _ in range(50):
            pat = cls.compile_pat(r) if r.random() < 0.8 else cls.gen_pat(r)
            flags = r.choice([0, 0, 0, 2, 2, 8, 16, 256, 2 | 256, 2 | 8])
            if r.random() < 0.2:
                pat = r.choice(["(a)|b", "(a)|(b)", "(a|b)*", "(a|(b))+", "((a)|b)*c", "(a*)*", "(a*)+", "(?:(a)|b)*", "(a)?b",
                                "(a)*?b", "(?P<x>a)(?P=x)", "(a)\\1", "(a*)\\1", "(?:(a)|(b))+\\1", "(a)(?(1)b|c)",
                                "(?:(a)|b)(?(1)c|d)", "(?=(a))a", "(?!(a))b", "(?<=(a))b", "(?>a+)a", "a*+a", "(?>(a)|b)+",
                                "(?:a|ab)+?c", "(a|ab)(c|bcd)", "\\bfoo\\b", "(?m)^a$", "a$", "^", "$", "\\Z", "", "(?:)", "()",
                                "()*", "(a|)*", "(|a)+", "(?:a?)*", "(?:a?)*?b", "(?:(a)?)*", "(a?)+?b", "(?i)aB", "[a-c]+", "a{2,3}",
                                "(ab){2}", "(a){0}", "(a){0}b", "a{0}", "(?:a|b){2,}?", "(?:ab)*+a", "(a)++", "(a|b)*+b"])
            try:
                re.compile(pat, flags)
                break
            except Exception:
                continue
        else:
            pat, flags = "a", 0
        chars = [ch for ch in pat if ch not in "()[]{}?*+|^$.\\-:=!<>"] or ["a"]
        alpha = (chars + ["a", "b", "c", "\n", " ", "A", "é"]) if r.random() < 0.8 else ["a", "b"]
        subj = "".join(r.choice(alpha) for _ in range(r.choice([0, 1, 2, 3, 4, 5, 6, 8])))
        mode = r.choice(["match", "fullmatch", "search", "search", "findall", "finditer", "scanmatch", "split", "sub", "subcall",
                         "subcall", "expand", "groups", "matchop", "matchop", "prepr", "peq"])
        n = len(subj)
        text = True
        if r.random() < 0.15 and all(ord(x) < 128 for x in pat) and flags & 32 == 0:
            try:
                re.compile(pat.encode(), flags & ~256)
                text, flags = False, flags & ~256
            except Exception:
                pass
        if not text:
            subj = "".join(ch for ch in subj if ord(ch) < 256)
        c = {"mod": "textlibs", "fn": "re.exec", "pat": [ord(x) for x in pat], "text": text, "flags": flags, "mode": mode,
             "s": [ord(x) for x in subj], "pos": 0, "endpos": 2**63 - 1, "count": 0,
             "stext": text if (r.random() < 0.96 or any(ord(x) > 255 for x in subj)) else not text}
        if mode == "matchop":
            c["op"] = r.choice(["group", "group", "getitem", "start", "end", "span", "regs", "repr"])
            pool = [0, 1, 2, 3, -1, 10**30, -10**30, [120], [97], [121], {}]
            c["gs"] = [r.choice(pool) for _ in range(r.choice([0, 1, 1, 1, 2, 3]))]
            if c["op"] not in ("group",) and not c["gs"]:
                c["gs"] = [0]
        if mode == "peq":
            q = r.choice([pat, pat, pat + "a", ""])
            c["pat2"] = [ord(x) for x in q]
            c["flags2"] = r.choice([flags, flags, flags ^ 2])
        if r.random() < 0.25:
            c["pos"] = r.choice([0, 1, 2, n, n + 1, -1, -(2**62)])
            c["endpos"] = r.choice([0, 1, 2, n, n + 1, -1, 2**62, n - 1])
        if mode in ("split", "sub", "subcall"):
            c["count"] = r.choice([0, 0, 0, 1, 2, -1])
        if mode == "subcall":
            c["script"] = [r.choice([[97], [], [120, 121], None, None, {"other": "int"}, {"other": "float"}, {"raise": "boom"}])
                           for _ in range(r.randint(0, 6))]
        if mode in ("sub", "expand"):
            c["repl"] = [ord(x) for x in r.choice(["", "x", "\\g<0>", "[\\g<0>]", "\\1", "\\g<1>", "a\\1b", "\\n", "\\\\", "\\2"])]
        return c

    @classmethod
    def run_exec(cls, c):
        src, flags, mode = re_src(c), c["flags"], c["mode"]
        s = "".join(map(chr, c["s"]))
        if not c["stext"]:
            s = bytes(c["s"])
        pos, endpos = c["pos"], c["endpos"]

        def unval(x):
            return x if isinstance(x, list) else None

        def enc_m(m):
            if m is None:
                return None
            spans = []
            for g in range(m.re.groups + 1):
                sp = m.span(g)
                spans.append(None if sp == (-1, -1) else list(sp))
            return {"spans": spans, "lastindex": m.lastindex}

        def val(x):
            if x is None:
                return None
            return list(x) if isinstance(x, bytes) else [ord(ch) for ch in x]

        def item(x):
            return [val(y) for y in x] if isinstance(x, tuple) else val(x)

        def body():
            p = re.compile(src, flags)
            if mode == "prepr":
                return [ord(ch) for ch in repr(p)]
            if mode == "peq":
                q = re.compile(type(src)().join([]) if False else (("".join(map(chr, c["pat2"])) if c["text"] else bytes(c["pat2"]))), c["flags2"])
                return [p == q, hash(p) == hash(q)]
            if mode in ("match", "fullmatch", "search"):
                return enc_m(getattr(p, mode)(s, pos, endpos))
            if mode == "findall":
                return [item(x) for x in p.findall(s, pos, endpos)]
            if mode == "finditer":
                return [enc_m(m) for m in p.finditer(s, pos, endpos)]
            if mode == "scanmatch":
                sc = p.scanner(s, pos, endpos)
                return [enc_m(m) for m in iter(sc.match, None)]
            if mode == "split":
                return [val(x) for x in p.split(s, c["count"])]
            repl = "".join(map(chr, c.get("repl", [])))
            if not c["text"]:
                repl = bytes(c.get("repl", []))
            if mode == "sub":
                r, n = p.subn(repl, s, c["count"])
                return [val(r), n]
            if mode == "subcall":
                calls = [0]

                def f(m):
                    i = calls[0]
                    calls[0] += 1
                    x = c["script"][i] if i < len(c["script"]) else []
                    if isinstance(x, dict) and "raise" in x:
                        raise ValueError(x["raise"])
                    if isinstance(x, dict):
                        return {"int": 5, "float": 1.5}[x["other"]]
                    if x is None:
                        return None
                    return bytes(x) if isinstance(s, (bytes, bytearray)) else "".join(map(chr, x))
                r, n = p.subn(f, s, c["count"])
                return [val(r), n]
            m = p.search(s, pos, endpos)
            if m is None:
                return None
            if mode == "matchop":
                gs = [("".join(map(chr, g)) if isinstance(g, list) else ([] if isinstance(g, dict) else g)) for g in c["gs"]]
                op = c["op"]
                if op == "group":
                    x = m.group(*gs)
                    return [val(y) for y in x] if isinstance(x, tuple) else val(x)
                if op == "getitem":
                    return val(m[gs[0]])
                if op == "start":
                    return m.start(gs[0])
                if op == "end":
                    return m.end(gs[0])
                if op == "span":
                    return list(m.span(gs[0]))
                if op == "regs":
                    return [list(x) for x in m.regs]
                return [ord(ch) for ch in repr(m)]
            if mode == "expand":
                return val(m.expand(repl))
            return {"groups": [val(x) for x in m.groups()],
                    "gd": [[[ord(ch) for ch in k], val(v)] for k, v in m.groupdict().items()],
                    "lastgroup": None if m.lastgroup is None else [ord(ch) for ch in m.lastgroup]}

        return common.py_result(body)

    @classmethod
    def run_args(cls, c):
        first = "maxsplit" if c["f"] == "split" else "count"
        kw = {}
        if "kw1" in c:
            kw[first] = c["kw1"]
        if "kw2" in c:
            kw["flags"] = c["kw2"]
        seen = []

        class P:
            pass

        def body():
            import warnings
            real = re._compile

            class Rec:
                def sub(self, repl, string, count):
                    seen.append(count)

                def subn(self, repl, string, count):
                    seen.append(count)

                def split(self, string, maxsplit):
                    seen.append(maxsplit)

            def fake(pattern, flags):
                seen.append(int(flags))
                return Rec()

            re._compile = fake
            try:
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore")
                    if c["f"] == "split":
                        re.split("a", "b", *c["args"], **kw)
                    else:
                        getattr(re, c["f"])("a", "b", "c", *c["args"], **kw)
            finally:
                re._compile = real
            return [seen[1], seen[0]]

        return common.py_result(body)

    @classmethod
    def run(cls, c):
        if c["fn"] in ("re.psr", "re.ptpl", "re.unit", "re.width", "re.sp"):
            return re_parser.run(c, re_nodes)
        if c["fn"] == "re.parts":
            return ReParts.run(c)
        if c["fn"] == "re.sre":
            return ReSre.run(c)
        if c["fn"] == "re.dis":
            return cls.run_dis(c)
        if c["fn"] == "re.mod":
            return ReMod.run_mod(c)
        if c["fn"] == "re.tpl":
            return ReMod.run_tpl(c)
        if c["fn"] == "re.sem":
            return cls.run_sem(c)
        if c["fn"] == "re.exec":
            return cls.run_exec(c)
        if c["fn"] == "re.validate":
            return cls.run_validate(c)
        if c["fn"] == "re.scanner":
            return cls.run_scanner(c)
        if c["fn"] == "re.args":
            return cls.run_args(c)
        if c["fn"] == "re.comp":
            return cls.run_comp(c)
        if c["fn"] == "re.pfx":
            return cls.run_pfx(c)
        if c["fn"] == "re.escape":
            s = "".join(map(chr, c["s"]))
            return {"ok": [ord(x) for x in re.escape(s)]}
        src = re_src(c)

        def body():
            if c["fn"] == "re.code":
                return [int(x) for x in re._compiler._code(sre_parse.parse(src, c["flags"]), c["flags"])]
            if c["fn"] == "re.parse":
                p = sre_parse.parse(src, c["flags"])
                return {"p": re_nodes(p), "flags": p.state.flags, "groups": p.state.groups,
                        "width": list(p.getwidth()), "gd": [[[ord(x) for x in k], v] for k, v in p.state.groupdict.items()]}
            p = sre_parse.parse(src, c["flags"])

            class P:
                groups = p.state.groups - 1
                groupindex = p.state.groupdict
            repl = "".join(map(chr, c["repl"]))
            if not c["text"]:
                if max(c["repl"], default=0) > 255:
                    return None
                repl = bytes(c["repl"])
            res = sre_parse.parse_template(repl, P)
            return [{"g": x} if isinstance(x, int) else (x if isinstance(x, list) else
                    (list(x) if isinstance(x, bytes) else [ord(ch) for ch in x])) for x in res]

        res = common.py_result(body)
        return res

    @staticmethod
    def norm(lean_exc_msg):
        return lean_exc_msg



# ---- re module level: _compile's caches, the public functions, purge, escape, _compile_template ----
# re.mod: `_compiler.compile` and `Pattern` are replaced by recording fakes, so each public function
# runs its real body against _compile's real caches and the call it forwards is observed.

# ---- re.sre: the Modules/_sre/sre.c layer (TextLibs/ReSre.lean, ReSreObj.lean) -----------------
#
# Each case compiles its pattern the way re._compiler.compile does but calls _sre.compile itself,
# so the Lean side gets the same code words, groups, groupindex and indexgroup; the Lean engine
# model is the oracle. Objects travel as {"t": kind, "d": [code points or bytes]}; an integer
# argument is {"i": v}, {"idx": v} (an object whose __index__ returns v), {"raise": msg} (its
# __index__ raises ValueError(msg)), {"badret": "float"} (it returns 1.5) or {"noidx": "float"}
# (the float 1.5). Result identity ("subject", "repl", "ret:k") is reported only for two or more
# characters: shorter str and bytes objects are shared singletons.

class _SreBadHash:
    def __hash__(self):
        raise ValueError("h")


class _SreStr(str):
    pass


class _SreBytes(bytes):
    pass


_SreStr.__name__ = "S"
_SreStr.__qualname__ = "S"
_SreBytes.__name__ = "B"
_SreBytes.__qualname__ = "B"


class I:
    def __init__(self, spec):
        self.spec = spec

    def __index__(self):
        s = self.spec
        if "raise" in s:
            raise ValueError(s["raise"])
        if "badret" in s:
            return 1.5
        return s["idx"]


def _sre_iarg(a):
    if "i" in a:
        return a["i"]
    if "noidx" in a:
        return 1.5
    return I(a)


class _SreAct:
    """What a scripted object does to the subject or to groupindex before it answers (ReSreMatchDiff.lean, Act)."""
    log, subj, gi = [], None, None

    @classmethod
    def act(cls, a):
        if a is None:
            return
        s = cls.subj
        if "cut" in a:
            if isinstance(s, bytearray):
                del s[a["cut"]:]
            elif isinstance(s, _SreBF):
                s.data = s.data[:a["cut"]]
        elif "name" in a:
            cls.gi.setdefault(a["name"], 0)
        elif isinstance(s, memoryview):
            s.release()


class _SreBF:
    """A subject with a Python-level buffer; `buf` scripts the requests that a method makes."""
    def __init__(self, data):
        self.data, self.buf = bytes(data), []

    def __buffer__(self, flags):
        _SreAct.log.append("buf")
        a = self.buf.pop(0) if self.buf else None
        if a == "raise":
            raise KeyError("no buffer")
        _SreAct.act(a)
        return memoryview(self.data)

    def __release_buffer__(self, view):
        _SreAct.log.append("release")


_SreBF.__name__ = _SreBF.__qualname__ = "BF"


class _SreIdx(I):
    def __index__(self):
        _SreAct.log.append("index")
        _SreAct.act(self.spec.get("act"))
        return super().__index__()


_SreIdx.__name__ = _SreIdx.__qualname__ = "I"


class _SreLike:
    def __init__(self, spec, k):
        self.spec, self.k = spec, k

    def __hash__(self):
        _SreAct.log.append("hash")
        _SreAct.act(self.spec.get("act"))
        if "hraise" in self.spec:
            raise ValueError(self.spec["hraise"])
        return hash(self.k)

    def __eq__(self, other):
        return other == self.k


_SRE_LOCS = {}


def _sre_locale(name):
    """Set LC_CTYPE to the C locale, C.UTF-8 or an ISO-8859-1 locale built with localedef; its ctype.h tables."""
    import ctypes
    import locale
    if name not in _SRE_LOCS:
        path = "C" if name == "C" else "C.UTF-8"
        old = os.environ.pop("LOCPATH", None)
        if name == "latin1":
            import atexit
            import shutil
            import subprocess
            import tempfile
            d = tempfile.mkdtemp(prefix="sre_loc_")
            atexit.register(shutil.rmtree, d, True)
            subprocess.run(["localedef", "-c", "-i", "en_US", "-f", "ISO-8859-1", os.path.join(d, "lat")], capture_output=True)
            os.environ["LOCPATH"], path = d, "lat"
        locale.setlocale(locale.LC_CTYPE, path)
        if old:
            os.environ["LOCPATH"] = old
        c = ctypes.CDLL(None)
        _SRE_LOCS[name] = path, {"alnum": [c.isalnum(i) for i in range(256)], "lower": [c.tolower(i) for i in range(256)],
                                 "upper": [c.toupper(i) for i in range(256)]}
    elif name == "latin1" or "LOCPATH" not in os.environ:
        locale.setlocale(locale.LC_CTYPE, _SRE_LOCS[name][0])
    else:
        d = os.environ.pop("LOCPATH")
        locale.setlocale(locale.LC_CTYPE, _SRE_LOCS[name][0])
        os.environ["LOCPATH"] = d
    return _SRE_LOCS[name][1]


class ReSre:
    LIVE = ("start", "end", "span", "group", "group", "getitem", "groups", "groupdict", "groupdict")

    @staticmethod
    def gen_act(r):
        return r.choice([None, None, {"cut": r.choice([0, 1, 2, 3])}, {"free": 1}, {"name": r.choice(["x", "zz", "q"])}])

    @classmethod
    def gen_live(cls, r, c):
        """The match methods on scripted arguments, subjects and groupindex dicts."""
        def key():
            k = {"key": r.choice([{"s": [ord(x) for x in r.choice(["x", "y", "z", "n", "zz", "q", ""])]}, {"s": [120]}, {"f": 1}])}
            roll = r.random()
            if r.random() < 0.55:
                return r.choice([{"i": 0}, {"i": 1}, {"i": 2}, {"idx": 1, "act": cls.gen_act(r)}, {"key": {"s": [120]}}, {"key": {"s": [121]}},
                                 {"like": {"s": [120]}, "act": cls.gen_act(r)}])
            if roll < 0.35:
                return {"i": r.choice([0, 1, 1, 2, 2, 3, 4, -1, -2, 2**63 - 1, 2**63, -2**63 - 1, 10**30])}
            if roll < 0.55:
                return dict(r.choice([{"idx": r.choice([0, 1, 2, 3, -1, 2**63, 10**30])}, {"idx": 1}, {"raise": "k"},
                                      {"badret": "float"}]), act=cls.gen_act(r))
            if roll < 0.8:
                return k
            return r.choice([{"like": k["key"], "act": cls.gen_act(r)}, {"unh": 1}, {"hraise": "h", "act": cls.gen_act(r)}])

        c["meth"] = m = r.choice(cls.LIVE)
        n = r.choice([0, 1, 1, 2, 2, 3, 4]) if m == "group" else r.choice([0, 1, 1, 1, 1]) if m in ("start", "end", "span") else 1
        c["args"] = [key() for _ in range(n)] if m not in ("groups", "groupdict") else []
        gi = [[{"s": k}, v] for k, v in c["p"]["gi"]]
        if r.random() < 0.35:
            gi = []
            for k in r.sample([{"s": [120]}, {"s": [121]}, {"s": [122, 122]}, {"i": 0}, {"i": 1}, {"i": 7}, {"f": 1}],
                              r.choice([0, 1, 2, 3, 4])):
                gi.append([k, r.choice([0, 0, 1, 1, 1, 2, 2, 3, -1, 2**63, -2**64, "x", None])])
        c["lgi"] = gi
        c["buf"] = [r.choice(["raise", None, None, None, {"cut": r.choice([0, 1, 2])}]) for _ in range(r.choice([0, 0, 1, 3, 6]))]
        c["dnone"] = r.random() < 0.3
        c["dkw"] = r.random() < 0.5
        return c

    @classmethod
    def run_live(cls, c):
        spec = c["pspec"]
        src = spec["s"] if spec["text"] else spec["s"].encode("latin-1")
        gi = {}
        for k, v in c["lgi"]:
            gi["".join(map(chr, k["s"])) if "s" in k else k.get("i", 1.5)] = v
        pat = _sre.compile(src, c["p"]["flags"], c["p"]["code"], c["p"]["groups"], gi, ())
        subj = cls.mk_obj(c["s"])
        m = pat.search(subj)
        if m is None:
            return {"ok": "nomatch"}
        _SreAct.log, _SreAct.subj, _SreAct.gi = [], subj, gi
        if isinstance(subj, _SreBF):
            subj.buf = list(c["buf"])

        def dkey(k):
            return "".join(map(chr, k["s"])) if "s" in k else 1.5

        def mk(a):
            if "key" in a:
                return dkey(a["key"])
            if "like" in a:
                return _SreLike(a, dkey(a["like"]))
            if "unh" in a:
                return []
            if "hraise" in a:
                return _SreLike(a, None)
            return a["i"] if "i" in a else _SreIdx(a)

        dflt = object()
        args = [mk(a) for a in c["args"]]
        meth = c["meth"]
        if meth in ("groups", "groupdict") and not c["dnone"]:
            args, kw = ([], {"default": dflt}) if c["dkw"] else ([dflt], {})
        else:
            kw = {}

        def enc(v):
            return None if v is None else {"d": True} if v is dflt else cls.enc_val(v, subj)

        def ekey(k):
            return {"s": [ord(x) for x in k]} if isinstance(k, str) else {"i": k} if isinstance(k, int) else {"f": True}
        try:
            v = m[args[0]] if meth == "getitem" else getattr(m, meth)(*args, **kw)
        except Exception as e:
            return {"exc": "; ".join([type(e).__name__] + _SreAct.log), "msg": str(e)}
        if meth in ("start", "end"):
            v = v if type(v) is int else "bad"
        elif meth == "span":
            v = list(v) if type(v) is tuple else "bad"
        elif meth == "groups":
            v = [enc(x) for x in v] if type(v) is tuple else "bad"
        elif meth == "groupdict":
            v = [[ekey(k), enc(x)] for k, x in v.items()] if type(v) is dict else "bad"
        else:
            v = {"t": [enc(x) for x in v]} if isinstance(v, tuple) else enc(v)
        return {"ok": [v, _SreAct.log]}

    @classmethod
    def gen_cat(cls, r):
        """One character against CATEGORY or LITERAL_LOC_IGNORE, under three locales."""
        c = {"mod": "textlibs", "fn": "re.sre", "op": r.choice(["cat", "loc"]), "lname": r.choice(["C", "utf8", "latin1", "latin1"])}
        c["loc"] = _sre_locale(c["lname"])
        _sre_locale("utf8")
        pool = lambda: r.choice([r.randrange(128), r.randrange(256), r.randrange(256), r.randrange(0x3000), r.randrange(0x110000),
                                 r.choice([9, 10, 13, 28, 31, 32, 48, 57, 58, 64, 65, 90, 95, 96, 97, 122, 123, 133, 160, 255, 256,
                                           0x660, 0x1680, 0x2028, 0x2029, 0x3000, 0xb2, 0xbd, 0x4e00])])
        c["code"] = r.randrange(18) if c["op"] == "cat" else pool()
        chs = [pool() for _ in range(12)]
        if c["op"] == "loc" and c["code"] < 256:
            chs += [c["loc"]["lower"][c["code"]], c["loc"]["upper"][c["code"]], c["code"], c["code"] ^ 32]
        c["chs"] = chs
        return c

    @classmethod
    def run_cat(cls, c):
        _sre_locale(c["lname"])
        K = re._constants
        code = [K.IN, 4, K.CATEGORY, c["code"], K.FAILURE] if c["op"] == "cat" else [K.LITERAL_LOC_IGNORE, c["code"]]
        p = _sre.compile(None, 0, [int(x) for x in code + [K.SUCCESS]], 0, {}, ())
        try:
            return {"ok": [p.match(chr(x)) is not None for x in c["chs"]]}
        finally:
            _sre_locale("utf8")

    STR_PATS = ["a", "ab", "", "(a)", "(a)(b)?", "(a)|(b)", "(?P<x>a)(?P<y>b)?", "(?P<n>a*)", "a*", "x*", "b|",
                "(a)?b", "\\w+", "(?P<w>\\w)+", ".", "(?i)é", "((a)|b)+", "(?:a|)+?", "^", "$", "\\b", "(a*)*",
                "(?P<a1>a)|(?P<b1>b)", "(x)(y)(z)", "é+", "[^a]", "(?:)", "()", "a|b|c", "(?P<x>a)(?P<y>b)(?P<z>c)?"]
    BYTES_PATS = ["a", "ab", "", "(a)", "(a)|(b)", "(?P<x>a)(?P<y>b)?", "a*", "\\w+", ".", "(a)?b", "\\xe9", "(?:)"]
    CH = ["a", "b", "x", "y", "z", "é", "€", "\U0001F600", " ", "_", "A", "c"]
    REPLS = ["", "x", "xy", "\\g<0>", "[\\g<0>]", "\\1", "\\g<1>", "a\\1b", "\\n", "\\\\", "\\2", "\\g<x>", "\\g<99>",
             "\\g<nope>", "\\q", "\\g<", "\\0", "\\101", "ab\\g<0>cd", "\\g<0>\\g<0>", "é\\g<0>", "\\g<2>xy"]

    @classmethod
    def subj_text(cls, r, alpha):
        return "".join(r.choice(alpha) for _ in range(r.choice([0, 0, 1, 2, 3, 4, 6, 9])))

    @classmethod
    def gen_obj(cls, r, text, s=None, allow_bad=True):
        if s is None:
            s = cls.subj_text(r, cls.CH if text else ["a", "b", "x", "\xe9", " "])
        roll = r.random()
        if allow_bad and roll < 0.08:
            return {"t": r.choice(["int", "none", "list", "float", "mvnc", "mvrel"])}
        if roll < 0.2:
            text = not text
        if text:
            return {"t": r.choice(["str", "str", "str", "strsub"]), "d": [ord(x) for x in s]}
        return {"t": r.choice(["bytes", "bytes", "bytessub", "bytearray", "mv", "mvw", "array"]),
                "d": [ord(x) % 256 for x in s]}

    @classmethod
    def gen_iarg(cls, r, n):
        roll = r.random()
        pool = [0, 1, 2, n, n + 1, n - 1, -1, -2, -(n + 1), M, -M, -M - 1, 2**63, -2**63, 2**63 - 1, 2**64, -2**64,
                -2**63 - 1, 10**30]
        if roll < 0.75:
            return {"i": r.choice(pool)}
        if roll < 0.85:
            return {"idx": r.choice(pool)}
        if roll < 0.92:
            return {"raise": r.choice(["p", "q"])}
        if roll < 0.96:
            return {"badret": "float"}
        return {"noidx": "float"}

    @classmethod
    def gen_key(cls, r):
        roll = r.random()
        if roll < 0.45:
            return {"i": r.choice([0, 1, 2, 3, 4, -1, -2, 2**31, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, 10**30,
                                   -10**30])}
        if roll < 0.5:
            return {"bool": r.choice([0, 1])}
        if roll < 0.6:
            return r.choice([{"idx": r.choice([0, 1, 2, -1, 2**63, 10**30])}, {"raise": "k"}, {"badret": "float"}])
        if roll < 0.85:
            return {"name": [ord(x) for x in r.choice(["x", "y", "z", "n", "w", "a1", "b1", "q", ""])]}
        return r.choice([{"unh": 1}, {"hraise": "h"}, {"oth": 1}])

    @staticmethod
    def mk_key(k):
        if "bool" in k:
            return bool(k["bool"])
        if "name" in k:
            return "".join(map(chr, k["name"]))
        if "unh" in k:
            return []
        if "hraise" in k:
            return _SreBadHash()
        if "oth" in k:
            return 1.5
        return _sre_iarg(k)

    @classmethod
    def gen_pat(cls, r):
        text = r.random() < 0.75
        src = r.choice(cls.STR_PATS if text else cls.BYTES_PATS)
        flags = r.choice([0, 0, 0, 2, 8, 16, 256] if text else [0, 0, 2, 8])
        if r.random() < 0.08:
            # a pattern object of None, a bytearray, or a str/bytes subclass
            return {"src": r.choice([None, "ba", "S"]), "s": src, "text": text, "flags": flags}
        return {"src": "x", "s": src, "text": text, "flags": flags}

    @classmethod
    def gen(cls, r):
        op = r.choice(["match", "prefixmatch", "fullmatch", "search", "search", "findall", "findall", "finditer",
                       "scanner", "split", "split", "sub", "sub", "subn", "subn", "expand", "expand", "tpl", "repr",
                       "hash", "eq", "groupindex", "compile", "mget", "mget", "uni", "getitem", "getitem", "getitem",
                       "reprf", "reprf"] + ["live"] * 12 + ["cat"] * 3)
        if os.environ.get("RE_SRE_OP"):
            op = r.choice(os.environ["RE_SRE_OP"].split(","))
        if op == "cat":
            return cls.gen_cat(r)
        c = {"mod": "textlibs", "fn": "re.sre", "op": op, "p": cls.gen_pat(r)}
        if op == "live":
            c["p"]["src"] = "x"
            if r.random() < 0.7:
                c["p"]["s"] = r.choice(["(?P<x>a)(?P<y>b)?", "(?P<x>a)(?P<y>b)?", "(?P<y>a)|(?P<x>b)", "(?P<x>a)(?P<n>b*)(?P<zz>c)?", "(a)(b)?"])
        text = c["p"]["text"] if c["p"]["src"] is not None else r.random() < 0.6
        s = cls.subj_text(r, cls.CH if text else ["a", "b", "x", "\xe9", "c"])
        c["s"] = cls.gen_obj(r, text, s)
        n = len(s)
        if op in ("match", "prefixmatch", "fullmatch", "search", "findall", "finditer", "scanner"):
            if r.random() < 0.6:
                c["pos"] = cls.gen_iarg(r, n)
                if r.random() < 0.7:
                    c["endpos"] = cls.gen_iarg(r, n)
            elif r.random() < 0.2:
                c["endpos"] = cls.gen_iarg(r, n)
            c["n"] = r.randint(1, 8)
            c["ops"] = [r.choice("ms") for _ in range(r.randint(0, 6))]
        if op == "split" and r.random() < 0.7:
            c["maxsplit"] = cls.gen_iarg(r, n) if r.random() < 0.3 else {"i": r.choice([0, 1, 2, -1, M])}
        if op in ("sub", "subn"):
            c["wmv"] = False
            if r.random() < 0.7:
                c["count"] = cls.gen_iarg(r, n) if r.random() < 0.3 else {"i": r.choice([0, 1, 2, -1])}
            if r.random() < 0.3:
                script = [r.choice([None, "obj", "obj", {"raise": "boom"}]) for _ in range(r.randint(0, 5))]
                c["script"] = [cls.gen_obj(r, text, r.choice(["", "q", "qq", "é1"])) if x == "obj" else x
                               for x in script]
            else:
                c["repl"] = cls.gen_obj(r, text, r.choice(cls.REPLS))
                c["wmv"] = c["repl"]["t"] == "mvw"
        if op == "expand":
            c["tpl"] = cls.gen_obj(r, text, r.choice(cls.REPLS))
            c["wmv"] = c["tpl"]["t"] == "mvw"
        if op == "tpl":
            items = []
            for i in range(r.choice([0, 1, 1, 2, 3, 3, 4, 5, 7, 11, 25])):
                if i % 2 == 0:
                    items.append(r.choice([{"t": "str", "d": []}, {"t": "str", "d": [97]}, {"t": "bytes", "d": []},
                                           {"t": "bytes", "d": [97, 98]}, {"t": "int"}, {"t": "bytearray", "d": []},
                                           {"t": "strsub", "d": []}, {"t": "bytessub", "d": []}]))
                else:
                    items.append(r.choice([{"int": r.choice([0, 1, 5, -1, 2**63, 2**63 - 1, -2**63, -2**63 - 1])},
                                           {"t": "str", "d": [49]}, {"t": "none"}]))
            c["items"] = items
        if op == "eq":
            c["cmp"] = r.choice(["eq", "eq", "ne", "ne", "lt", "ge"])
            roll = r.random()
            if roll < 0.2:
                c["q"] = None
            elif roll < 0.35:
                c["q"] = "same"
            else:
                q = dict(c["p"])
                if r.random() < 0.5:
                    q = cls.gen_pat(r)
                elif r.random() < 0.5:
                    q["flags"] = q["flags"] ^ r.choice([2, 8])
                c["q"] = q
        if op == "compile":
            c["c"] = cls.gen_compile(r)
        if op == "getitem":
            c["key"] = cls.gen_key(r)
        if op == "live":
            for _ in range(20):
                s = cls.subj_text(r, "aabbxyzc")
                if re.search(c["p"]["s"], s, c["p"]["flags"]) is not None if text else True:
                    break
            c["s"] = {"t": r.choice(["str", "str", "strsub"] if text else ["bytes", "bytessub", "bytearray", "bytearray", "bf", "bf", "bf", "mvw", "mvw"]),
                      "d": [ord(x) for x in s]}
        if op == "reprf":
            c["obj"] = r.choice([None, {"t": "str", "d": [97]}, {"t": "bytes", "d": [97]},
                                 {"t": "str", "d": [r.choice([97, 39, 10, 233, 0x20ac]) for _ in range(r.choice([0, 1, 5, 199, 200, 201, 260]))]},
                                 {"t": "bytes", "d": [r.randrange(256) for _ in range(r.choice([0, 3, 197, 198, 199, 250]))]},
                                 {"t": "bytearray", "d": [98]}, {"t": "strsub", "d": [97]}])
            bits = [2, 4, 8, 16, 32, 64, 128, 256, 1, 512, 2**30, 2**31]
            fl = 0
            for b in bits:
                if r.random() < 0.3:
                    fl |= b
            c["flags"] = r.choice([fl, fl, fl, fl - 2**32 if fl >= 2**31 else fl, -1, -2**31, 2**31 - 1, 0, 32, 32 | 4,
                                   32 | 256, 34])
        # the Lean side runs first, so everything it needs is computed here
        pspec = c["p"]
        c["pspec"] = pspec
        pat, c["p"], _ = cls.mk_pat(pspec)
        if op == "live":
            return cls.gen_live(r, c)
        if op == "hash":
            try:
                c["hp"] = hash(pat.pattern)
            except TypeError:
                c["op"] = "repr"
            c["hb"] = hash(struct.pack("<%dI" % len(c["p"]["code"]), *c["p"]["code"]))
        if op == "eq":
            q = c["q"]
            if q is None:
                c["peq"] = False
            elif q == "same":
                c["qspec"], c["q"], c["same"], c["peq"] = "same", c["p"], True, True
            else:
                other, c["q"], _ = cls.mk_pat(q)
                c["qspec"], c["same"] = q, False
                c["peq"] = bool(pat.pattern == other.pattern)
        if op == "uni":
            c["f"] = r.choice(["uic", "uil", "aic", "ail"])
            v = r.choice([0, 65, 97, 0xc9, 0x130, 0x131, 0x17f, 0x212a, 0x10400, 0x10ffff, 0x110000, -1, 2**31 - 1,
                          -2**31, 2**31, -2**31 - 1, 0x1e9e, 0xdf, 0x1c5, r.randrange(0x110000), r.randrange(0x110000)])
            c["a"] = r.choice([{"i": v}, {"i": v}, {"i": v}, {"idx": v}, {"raise": "u"}, {"noidx": "float"}])
        return c

    @classmethod
    def gen_compile(cls, r):
        src = r.choice(cls.STR_PATS)
        try:
            p = _sre_parse(src)
            code = list(_sre_code(p))
            groups = p.state.groups - 1
            gi = dict(p.state.groupdict)
        except Exception:
            code, groups, gi = [1], 0, {}
        if r.random() < 0.3:
            i = r.randrange(len(code))
            code[i] = r.choice([-1, 2**32, 2**64, 2**64 - 1, 2**32 - 1, "x", code[i] + 1])
        # a skip below these bounds makes the validator read outside the array (see re.validate)
        if any(isinstance(w, int) and ((w in (13, 31, 35, 39) and isinstance(nx, int) and nx < 2)
                                       or (w == 14 and isinstance(nx, int) and nx < 5))
               for w, nx in zip(code, code[1:] + [None])):
            code = [1]
        return {"pattern": r.choice([{"t": "str", "d": [ord(x) for x in src]}, None, {"t": "bytes", "d": [97]},
                                     {"t": "int"}, {"t": "bytearray", "d": [98]}, {"t": "mvrel"}, {"t": "strsub", "d": [97]}]),
                "flags": r.choice([{"i": 0}, {"i": 32}, {"i": 2**31}, {"i": -1}, {"i": -2**31 - 1}, {"idx": 2},
                                   {"raise": "f"}, {"noidx": "float"}]),
                "code": code if r.random() < 0.95 else r.choice(["tuple", "NoneType"]),
                "groups": r.choice([{"i": groups}, {"i": groups}, {"i": groups + 1}, {"i": -1}, {"i": 2**63},
                                    {"i": 2**30 - 1}, {"i": 2**30}, {"raise": "g"}]),
                "gi": [[[ord(x) for x in k], v] for k, v in gi.items()] if r.random() < 0.95 else "list",
                "ig": r.choice([[None] * (groups + 1), [], [[120]], "list"])}

    @staticmethod
    def mk_obj(o):
        t = o["t"]
        d = o.get("d", [])
        if t == "str":
            return "".join(map(chr, d))
        if t == "strsub":
            return _SreStr("".join(map(chr, d)))
        if t == "bytes":
            return bytes(d)
        if t == "bytessub":
            return _SreBytes(bytes(d))
        if t == "bytearray":
            return bytearray(d)
        if t == "mv":
            return memoryview(bytes(d))
        if t == "mvw":
            return memoryview(bytearray(d))
        if t == "array":
            return array.array("B", d)
        if t == "bf":
            return _SreBF(bytes(d))
        if t == "mvnc":
            return memoryview(b"abcd")[::2]
        if t == "mvrel":
            m = memoryview(b"ab")
            m.release()
            return m
        return {"int": 5, "none": None, "list": [], "float": 1.5}[t]

    @classmethod
    def mk_pat(cls, pj):
        src = pj["s"] if pj["text"] else pj["s"].encode("latin-1")
        p = sre_parse.parse(src, pj["flags"])
        code = list(re._compiler._code(p, pj["flags"]))
        gi = dict(p.state.groupdict)
        ig = [None] * p.state.groups
        for k, i in gi.items():
            ig[i] = k
        kind = pj["src"]
        if kind == "x":
            obj = src
        elif kind is None:
            obj = None
        elif kind == "ba":
            obj = bytearray(src.encode("latin-1") if pj["text"] else src)
        else:
            obj = _SreStr(src) if pj["text"] else _SreBytes(src)
        pat = _sre.compile(obj, pj["flags"] | p.state.flags, code, p.state.groups - 1, gi, tuple(ig))

        def enc_obj(o):
            if o is None:
                return None
            if isinstance(o, str):
                return {"t": "str" if type(o) is str else "strsub", "d": [ord(x) for x in o]}
            if type(o) is bytearray:
                return {"t": "bytearray", "d": list(o)}
            return {"t": "bytes" if type(o) is bytes else "bytessub", "d": list(o)}
        enc = {"src": enc_obj(obj), "code": code, "groups": p.state.groups - 1, "flags": pj["flags"] | p.state.flags,
               "gi": [[[ord(x) for x in k], v] for k, v in gi.items()],
               "ig": [None if x is None else [ord(y) for y in x] for x in ig]}
        return pat, enc, gi

    @staticmethod
    def enc_val(v, subj, repl=None, rets=()):
        if isinstance(v, (str, bytes)):
            d = [ord(x) for x in v] if isinstance(v, str) else list(v)
            ident = "x"
            if len(d) >= 2:
                if v is subj:
                    ident = "subject"
                elif repl is not None and v is repl:
                    ident = "repl"
                else:
                    for k, x in enumerate(rets):
                        if v is x:
                            ident = f"ret:{k}"
                            break
            return {"s": d, "b": isinstance(v, bytes), "id": ident}
        return {"o": type(v).__name__}

    @staticmethod
    def enc_m(m):
        lg = m.lastgroup
        return {"regs": [list(x) for x in m.regs], "pos": m.pos, "endpos": m.endpos, "li": m.lastindex,
                "lg": None if lg is None else [ord(x) for x in lg]}

    @classmethod
    def run(cls, c):
        op = c["op"]
        if op == "uni":
            f = {"uic": _sre.unicode_iscased, "uil": _sre.unicode_tolower, "aic": _sre.ascii_iscased,
                 "ail": _sre.ascii_tolower}[c["f"]]
            return common.py_result(lambda: f(_sre_iarg(c["a"])))
        if op == "compile":
            return cls.run_compile(c)
        if op in ("cat", "loc"):
            return cls.run_cat(c)
        if op == "live":
            return cls.run_live(c)
        pat, enc, gi = cls.mk_pat(c["pspec"])
        subj = cls.mk_obj(c["s"])

        def pe(name):
            if "pos" in c:
                return getattr(pat, name)(subj, *[_sre_iarg(c[k]) for k in ("pos", "endpos") if k in c])
            if "endpos" in c:
                return getattr(pat, name)(subj, endpos=_sre_iarg(c["endpos"]))
            return getattr(pat, name)(subj)

        if op in ("match", "prefixmatch", "fullmatch", "search"):
            return common.py_result(lambda: None if (m := pe(op)) is None else cls.enc_m(m))
        if op == "findall":
            return common.py_result(lambda: [{"t": [cls.enc_val(x, subj) for x in v]} if isinstance(v, tuple)
                                             else cls.enc_val(v, subj) for v in pe("findall")])
        if op == "finditer":
            try:
                it = pe("finditer")
            except Exception as e:
                return {"exc": type(e).__name__, "msg": str(e)}
            out = []
            for _ in range(c["n"]):
                try:
                    out.append({"ok": cls.enc_m(next(it))})
                except StopIteration:
                    out.append({"exc": "StopIteration", "msg": ""})
                except Exception as e:
                    out.append({"exc": type(e).__name__, "msg": str(e)})
            return {"ok": out}
        if op == "scanner":
            try:
                sc = pe("scanner")
            except Exception as e:
                return {"exc": type(e).__name__, "msg": str(e)}
            # only a bytearray shows the export; the other buffers are reported as the model has them
            held = not isinstance(subj, str)
            if isinstance(subj, bytearray):
                try:
                    subj.append(0)
                    subj.pop()
                    held = False
                except BufferError:
                    held = True
            res = []
            for o in c["ops"]:
                f = sc.search if o == "s" else sc.match
                res.append(common.py_result(lambda: None if (m := f()) is None else cls.enc_m(m)))
            return {"ok": {"held": held, "r": res}}
        if op == "split":
            args = [] if "maxsplit" not in c else [_sre_iarg(c["maxsplit"])]
            return common.py_result(lambda: [None if v is None else cls.enc_val(v, subj) for v in pat.split(subj, *args)])
        if op in ("sub", "subn"):
            args = [] if "count" not in c else [_sre_iarg(c["count"])]
            rets = []
            if "script" in c:
                script = c["script"]
                made = [None if (x is None or "raise" in x) else cls.mk_obj(x) for x in script]

                def repl(m):
                    k = len(rets)
                    x = script[k] if k < len(script) else None
                    rets.append(made[k] if k < len(script) else None)
                    if x is not None and "raise" in x:
                        raise ValueError(x["raise"])
                    return rets[-1]
            else:
                repl = cls.mk_obj(c["repl"])

            def body():
                if op == "sub":
                    return [cls.enc_val(pat.sub(repl, subj, *args), subj, repl, rets), None]
                v, n = pat.subn(repl, subj, *args)
                return [cls.enc_val(v, subj, repl, rets), n]
            r = common.py_result(body)
            if isinstance(subj, bytearray):
                # the state released the export
                subj.append(0)
                subj.pop()
            return r
        if op == "expand":
            t = cls.mk_obj(c["tpl"])
            return common.py_result(lambda: None if (m := pat.search(subj)) is None else cls.enc_val(m.expand(t), subj))
        if op == "tpl":
            items = [x["int"] if "int" in x else cls.mk_obj(x) for x in c["items"]]
            return common.py_result(lambda: _sre.template(pat, items) and None)
        if op == "repr":
            return common.py_result(lambda: [ord(x) for x in repr(pat)])
        if op == "hash":
            return common.py_result(lambda: hash(pat))
        if op == "eq":
            q = c.get("qspec")
            other = 5 if q is None else pat if q == "same" else cls.mk_pat(q)[0]

            def cmp():
                v = getattr(pat, "__" + c["cmp"] + "__")(other)
                return "NotImplemented" if v is NotImplemented else v
            return common.py_result(cmp)
        if op == "groupindex":
            g = pat.groupindex
            items = [[[ord(x) for x in k], v] for k, v in g.items()]
            gi["zz_live"] = 99
            live = "zz_live" in g
            del gi["zz_live"]
            return {"ok": {"kind": type(g).__name__, "items": items, "live": live}}
        if op == "getitem":
            k = cls.mk_key(c["key"])

            def gt():
                m = pat.search(subj)
                if m is None:
                    return "nomatch"
                v = m[k]
                return None if v is None else cls.enc_val(v, subj)
            return common.py_result(gt)
        if op == "reprf":
            o = c["obj"]
            obj = None if o is None else cls.mk_obj(o)
            return common.py_result(lambda: [ord(x) for x in repr(_sre.compile(obj, c["flags"], [1], 0, {}, ()))])
        if op == "mget":
            def mg():
                m = pat.search(subj)
                if m is None:
                    return None
                r1 = m.regs
                r2 = m.regs
                return {"m": cls.enc_m(m), "regs": [list(x) for x in r1], "same": r1 is r2,
                        "repr": [ord(x) for x in repr(m)]}
            return common.py_result(mg)
        raise ValueError(op)

    @classmethod
    def run_compile(cls, c):
        cj = c["c"]
        rd, wr = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(rd)
            try:
                pattern = None if cj["pattern"] is None else cls.mk_obj(cj["pattern"])
                code = cj["code"]
                code = {"tuple": (), "NoneType": None}[code] if isinstance(code, str) else code
                gi = {"".join(map(chr, k)): v for k, v in cj["gi"]} if isinstance(cj["gi"], list) else []
                ig = (tuple(None if x is None else "".join(map(chr, x)) for x in cj["ig"])
                      if isinstance(cj["ig"], list) else [])
                p = _sre.compile(pattern, _sre_iarg(cj["flags"]), code, _sre_iarg(cj["groups"]), gi, ig)
                out = {"ok": {"isbytes": -1 if p.pattern is None else (0 if isinstance(p.pattern, str) else 1),
                              "flags": p.flags, "groups": p.groups,
                              "gi": type(p.groupindex).__name__ == "mappingproxy"}}
            except Exception as e:
                out = {"exc": type(e).__name__, "msg": str(e)}
            os.write(wr, json.dumps(out).encode())
            os._exit(0)
        os.close(wr)
        buf = b""
        while True:
            chunk = os.read(rd, 4096)
            if not chunk:
                break
            buf += chunk
        os.close(rd)
        _, status = os.waitpid(pid, 0)
        if os.WIFSIGNALED(status) or not buf:
            return {"exc": "SegmentationFault", "msg": ""}
        return json.loads(buf)



class ReMod:
    FNS = ["prefixmatch", "match", "fullmatch", "search", "findall", "finditer", "compile", "sub", "subn",
           "split", "purge", "escape"]

    @staticmethod
    def gval(r, for_flags=False):
        k = r.random()
        if for_flags:
            if k < 0.45:
                return {"i": r.choice([0, 0, 0, 1, 2, 128, 130, -1, -128, 256, 2**64, -2**64 + 128])}
            if k < 0.6:
                return {"rf": r.choice([0, 2, 8, 128, 2 | 128, 256])}
            if k < 0.7:
                return {"zs": 1}
            if k < 0.9:
                return {"fo": r.randrange(ReMod.NFO)}
            return r.choice([{"u": 1}, {"h": 1}, {"hk": 1}, {"o": 1}, {"s": [97], "c": "str"}])
        if k < 0.4:
            return {"s": r.choice([[97], [98], [97, 33], [], [99, 99], [80]]), "c": r.choice(["str", "str", "str", "S"])}
        if k < 0.6:
            return {"b": r.choice([[97], [98], [97, 33], []]), "c": r.choice(["bytes", "bytes", "B"])}
        if k < 0.75:
            return {"p": r.randrange(3)}
        if k < 0.8:
            return {"i": r.choice([0, 1, 5])}
        if k < 0.85:
            return {"zs": 1}
        return r.choice([{"u": 1}, {"h": 1}, {"hk": 1}, {"o": 1}, {"ba": [97, 46]}, {"mv": [40, 255]},
                         {"s": [97, 46, 32, 233, 0, 11, 35, 126, 38, 95, 10, 12, 13, 9, 92], "c": "str"}])

    @classmethod
    def gen_mod(cls, r):
        c = cls.gen_evict(r) if r.random() < 0.3 else cls.gen_mod1(r)
        c["kh"] = cls.key_hashes(c)
        return c

    @classmethod
    def gen_evict(cls, r):
        # keys of one hash under small caches: evictions leave DKIX_DUMMY slots that later keys reuse,
        # so the probe order of the hash's entries is not their insertion order
        n = r.choice([3, 4, 5, 6])
        hv = r.choice([0, 5, -2, 12345, 2**40 + 7])
        fos = [{"e": r.choice([{"i": 0}, {"c": 1}, {"c": 2}, {"c": 3}]), "t": "F",
                "a": r.choice("FFFFFFTE"), "h": None, "hv": hv, "q": r.choice("NNNNEKV")} for _ in range(n)]
        ops = []
        for _ in range(r.randint(3, 14)):
            k = r.random()
            if k < 0.75:
                pat = {"s": [97], "c": "str"}
            elif k < 0.85:
                pat = {"s": [98], "c": r.choice(["str", "S"])}
            elif k < 0.9:
                pat = {"b": [97], "c": "bytes"}
            else:
                pat = {"s": [97], "c": "str"}
            fl = {"fo": r.randrange(n)} if r.random() < 0.85 else r.choice([{"i": 0}, {"i": 2}, {"zs": 1}])
            f = r.choice(["compile", "compile", "compile", "search"])
            if f == "compile":
                ops.append({"f": "compile", "args": [pat, fl], "kws": []})
            else:
                ops.append({"f": "search", "args": [pat, {"s": [97], "c": "str"}, fl], "kws": []})
            if r.random() < 0.03:
                ops.append({"f": "purge", "args": [], "kws": []})
        return {"mod": "textlibs", "fn": "re.mod", "max1": r.choice([1, 2, 3, 4, 512]),
                "max2": r.choice([1, 2, 3, 4, 256]), "warn": "ignore", "fos": fos, "ops": ops}

    @staticmethod
    def code_of(l):
        acc = 1
        for x in l:
            acc = acc * 1114113 + x + 1
        return acc

    @classmethod
    def key_hashes(cls, c):
        # the real hash((type(pattern), pattern, flags)) of every key the case can store, computed in
        # this process (type hashes and str hashes are per process), for the model's probe sequences
        fos = [cls.FO(d, i) for i, d in enumerate(c.get("fos", []))]
        descs = []
        for op in c["ops"]:
            descs += op["args"] + [v for _, v in op["kws"]]
        pats, flags = [], [{"i": 0}]
        for d in descs:
            if not isinstance(d, dict):
                continue
            if "s" in d or "b" in d:
                pats.append(d)
            if "i" in d or "rf" in d or "zs" in d or "fo" in d or "s" in d or "b" in d or "mv" in d:
                flags.append(d)
        out, seen = [], set()
        for pd in pats:
            for fd in flags:
                try:
                    P = cls.mk(pd, [], fos)
                    F = cls.mk(fd, [], fos)
                    if isinstance(F, re.RegexFlag):
                        F = F.value
                    th = hash((type(P), P, F))
                    # the model's hash(flags): the value for an int or FO, a stand-in for a str, bytes
                    # or memoryview flags object (`flagsView` in ReModDiff.lean)
                    if "s" in fd or "b" in fd or "mv" in fd:
                        fh = 2**62 + (2 * cls.code_of(fd["s"]) if "s" in fd else
                                      2 * cls.code_of(fd["b"]) + 1 if "b" in fd else 1)
                    else:
                        fh = hash(F)
                except Exception:
                    continue
                row = (type(P).__name__, isinstance(P, bytes), tuple(P) if isinstance(P, bytes) else
                       tuple(ord(x) for x in P), fh, th)
                if row not in seen:
                    seen.add(row)
                    out.append([row[0], row[1], list(row[2]), fh, th])
        return out

    @classmethod
    def gen_mod1(cls, r):
        ops = []
        focus = r.random() < 0.3
        for _ in range(r.choice([1, 2, 3, 4, 6, 8])):
            f = r.choice(cls.FNS + ["compile", "compile", "prefixmatch", "sub", "escape"])
            names = {"sub": ["pattern", "repl", "string", "count", "flags"],
                     "subn": ["pattern", "repl", "string", "count", "flags"],
                     "split": ["pattern", "string", "maxsplit", "flags"],
                     "compile": ["pattern", "flags"], "purge": [], "escape": ["pattern"]}.get(
                         f, ["pattern", "string", "flags"])
            if r.random() < 0.85:
                npos = len(names) - r.choice([0, 0, 1, 1, 2]) if names else 0
                npos = max(0, min(npos, len(names)))
                if f in ("sub", "subn", "split") and r.random() < 0.6:
                    npos = len(names) - 2
            else:
                npos = r.choice([0, 1, 2, 3, 4, 5, 6])
            args = []
            for i in range(npos):
                nm = names[i] if i < len(names) else "x"
                args.append(cls.gval(r, nm in ("flags", "count", "maxsplit") and r.random() < 0.8))
            kws = []
            for nm in names[npos:]:
                if r.random() < 0.5:
                    kws.append([nm, cls.gval(r, nm in ("flags", "count", "maxsplit") and r.random() < 0.8)])
            if r.random() < 0.1:
                kws.append([r.choice(["flag", "x", "pattern", "count", "string"]), {"i": 0}])
            if f in ("sub", "subn", "split") and r.random() < 0.2:
                # a keyword beside a full set of positional arguments: "multiple values for 'flags'"
                kws.append([r.choice(["flags", "flags", "maxsplit", "count"]), cls.gval(r, True)])
            if r.random() < 0.3:
                r.shuffle(kws)
            ops.append({"f": f, "args": args, "kws": kws})
            if focus:
                # one pattern under many flags values: hash matches reach the flags' __eq__
                ops.append({"f": "compile", "args": [{"s": [97], "c": "str"}, r.choice(
                    [{"i": 0}, {"i": 2}, {"i": 128}, {"fo": 0}, {"fo": 1}, {"fo": 2}, {"zs": 1}, {"rf": 2}])],
                    "kws": []})
        fos = [{"e": r.choice([{"i": 0}, {"i": 2}, {"i": 128}, {"c": 1}, {"c": 2}]),
                "t": r.choice("TFE"), "a": r.choice("TFFFFE"),
                "h": r.choice([None, None, None, None, "TypeError", "ValueError", "KeyError"]),
                "hv": r.choice([0, 0, 2, 128, 5, -2, 7]), "q": r.choice("NNNEK")} for _ in range(cls.NFO)]
        return {"mod": "textlibs", "fn": "re.mod", "max1": r.choice([0, 1, 2, 3, 512]),
                "max2": r.choice([0, 1, 2, 256]), "warn": r.choice(["ignore", "error", "show", "purge"]),
                "fos": fos, "ops": ops}

    NFO = 3

    @staticmethod
    def mk(v, pats, fos=()):
        if "s" in v:
            t = "".join(map(chr, v["s"]))
            return ReMod.S(t) if v["c"] == "S" else t
        if "b" in v:
            return ReMod.B(bytes(v["b"])) if v["c"] == "B" else bytes(v["b"])
        if "p" in v:
            return pats[v["p"]]
        if "i" in v:
            return v["i"]
        if "rf" in v:
            return re.RegexFlag(v["rf"])
        if "zs" in v:
            return re._zero_sentinel
        if "u" in v:
            return [1]
        if "h" in v:
            return ReMod.H()
        if "hk" in v:
            return ReMod.HK()
        if "o" in v:
            return ReMod.O()
        if "ba" in v:
            return bytearray(v["ba"])
        if "mv" in v:
            return memoryview(bytes(v["mv"]))
        if "fo" in v:
            return fos[v["fo"]]
        raise ValueError(v)

    class S(str):
        pass

    class B(bytes):
        pass

    class H:
        def __hash__(self):
            raise ValueError("boom")

    class HK:
        def __hash__(self):
            raise KeyError("boomk")

    class O:
        pass

    class FO:
        def __init__(self, d, i):
            self.d = d
            self.i = i

        def _ek(self):
            e = self.d["e"]
            return ("i", e["i"]) if "i" in e else ("c", e["c"])

        def __eq__(self, other):
            q = self.d["q"]
            if q == "E":
                raise RuntimeError("eq")
            if q == "K":
                raise KeyError("eqk")
            if q == "V":
                raise ValueError("eqv")
            if isinstance(other, ReMod.FO):
                return self._ek() == other._ek()
            if isinstance(other, int):
                return self._ek() == ("i", int(other))
            return NotImplemented

        def __hash__(self):
            h = self.d["h"]
            if h == "TypeError":
                raise TypeError("fo hash")
            if h == "ValueError":
                raise ValueError("fo hash")
            if h == "KeyError":
                raise KeyError("fo hash")
            return self.d["hv"]

        def __bool__(self):
            t = self.d["t"]
            if t == "E":
                raise RuntimeError("bool")
            return t == "T"

        def __and__(self, other):
            a = self.d["a"]
            if a == "E":
                raise RuntimeError("and")
            return a == "T"

    @staticmethod
    def enc(x):
        if x is re._zero_sentinel:
            return "zs"
        if isinstance(x, ReMod.FakePat):
            return {"p": x.id}
        if isinstance(x, ReMod.S):
            return {"s": [ord(c) for c in x], "c": "S"}
        if isinstance(x, str):
            return {"s": [ord(c) for c in x], "c": "str"}
        if isinstance(x, ReMod.B):
            return {"b": list(x), "c": "B"}
        if isinstance(x, bytes):
            return {"b": list(x), "c": "bytes"}
        if isinstance(x, re.RegexFlag):
            return {"rf": x.value}
        if isinstance(x, int):
            return {"i": x}
        if isinstance(x, list):
            return {"u": 1}
        if isinstance(x, ReMod.H):
            return {"h": 1}
        if isinstance(x, ReMod.HK):
            return {"hk": 1}
        if isinstance(x, ReMod.O):
            return {"o": 1}
        if isinstance(x, bytearray):
            return {"ba": list(x)}
        if isinstance(x, memoryview):
            return {"mv": list(x)}
        if isinstance(x, ReMod.FO):
            return {"fo": x.i}
        return "?"

    class FakePat:
        def __init__(self, i):
            self.id = i

        def __getattr__(self, name):
            def meth(*a):
                if a and isinstance(a[0], str) and a[0] == "a!":
                    raise RuntimeError("meth")
                if name in ("sub", "subn") and a and isinstance(a[0], str) and a[0] == "P":
                    re.purge()
                return [self.id, name, [ReMod.enc(x) for x in a]]
            return meth

    @classmethod
    def run_mod(cls, c):
        counter = [0]

        def fake_compile(pattern, flags=0):
            if (ord("!") in pattern) if isinstance(pattern, bytes) else ("!" in pattern):
                raise re.PatternError("bad")
            p = cls.FakePat(counter[0])
            counter[0] += 1
            return p

        pats = [cls.FakePat(1000 + k) for k in range(3)]
        fos = [cls.FO(d, i) for i, d in enumerate(c.get("fos", []))]
        here = cls.run_mod.__code__.co_filename
        refile = re.__file__

        def where(fn):
            return "caller" if fn == here else "re" if fn == refile else "other"

        def show_raise(message, category, filename, lineno, file=None, line=None):
            raise RuntimeError(f"W {category.__name__} {where(filename)} {message}")

        def show_purge(message, category, filename, lineno, file=None, line=None):
            re.purge()
        saved = (re.Pattern, re._compiler.compile, re._MAXCACHE, re._MAXCACHE2)
        re._cache.clear()
        re._cache2.clear()
        re.Pattern, re._compiler.compile = cls.FakePat, fake_compile
        re._MAXCACHE, re._MAXCACHE2 = c["max1"], c["max2"]
        out = []
        try:
            with warnings.catch_warnings():
                mode = c["warn"]
                warnings.simplefilter(mode if mode in ("ignore", "error") else "always")
                if mode == "show":
                    warnings.showwarning = show_raise
                elif mode == "purge":
                    warnings.showwarning = show_purge
                for op in c["ops"]:
                    args = [cls.mk(v, pats, fos) for v in op["args"]]
                    kws = {k: cls.mk(v, pats, fos) for k, v in op["kws"]}
                    if len(kws) < len(op["kws"]):
                        out.append({"skip": 1})
                        continue
                    try:
                        res = getattr(re, op["f"])(*args, **kws)
                        if op["f"] == "compile":
                            res = {"pat": res.id}
                        elif op["f"] == "escape":
                            res = cls.enc(res)
                        out.append({"ok": res})
                    except Exception as e:
                        m = str(e)
                        i = m.find(". Did you mean '")
                        out.append({"exc": type(e).__name__, "msg": m[:i] if i >= 0 else m})

            def ck(d):
                res = []
                for (t, pat, fl), v in d.items():
                    res.append([t.__name__, isinstance(pat, bytes),
                                [ord(x) for x in pat] if isinstance(pat, str) else list(pat),
                                {"o": fl.i} if isinstance(fl, cls.FO) else {"i": int(fl)}, v.id])
                return res
            return {"ok": [out, ck(re._cache), ck(re._cache2), counter[0]]}
        finally:
            re.Pattern, re._compiler.compile, re._MAXCACHE, re._MAXCACHE2 = saved
            re._cache.clear()
            re._cache2.clear()

    POOL = [("a", 0), ("a", 0), ("(a)", 0), ("(a)", 2), ("(?P<x>a)(b)", 0), ("a", 32), (b"(a)", 0), (b"a", 0)]

    @classmethod
    def gen_tpl(cls, r):
        ops = []
        for _ in range(r.choice([1, 2, 3, 5, 8])):
            k = r.random()
            if k < 0.12:
                ops.append(["purge"])
            elif k < 0.25:
                ops.append(["pk", r.randrange(len(cls.POOL) + 1)])
            else:
                rk = r.random()
                if rk < 0.4:
                    repl = {"s": [ord(x) for x in r.choice(["x", r"\1", r"\g<x>", r"\2", "", r"a\nb", "\\", r"\g<0>-\1"])]}
                    if r.random() < 0.3:
                        repl["S"] = 1  # a str subclass: the same lru key (typed=False)
                elif rk < 0.75:
                    repl = {"b": list(r.choice([b"x", rb"\1", rb"\g<x>", b"", rb"\0"]))}
                else:
                    repl = r.choice([{"u": 1}, {"o": 1}])
                ops.append(["t", r.randrange(len(cls.POOL)), repl])
        return {"mod": "textlibs", "fn": "re.tpl", "ops": ops,
                "pool": [{"t": isinstance(p, str), "s": [ord(x) for x in p] if isinstance(p, str) else list(p),
                          "f": f} for p, f in cls.POOL]}

    @classmethod
    def run_tpl(cls, c):
        pats = [re._compiler.compile("".join(map(chr, d["s"])) if d["t"] else bytes(d["s"]), d["f"])
                for d in c["pool"]]
        re._compile_template.cache_clear()
        ids = {}
        keep = []
        out = []
        for op in c["ops"]:
            try:
                if op[0] == "purge":
                    out.append({"ok": re.purge()})
                elif op[0] == "pk":
                    p = pats[op[1]] if op[1] < len(pats) else 5
                    g, (a, b) = re._pickle(p)
                    out.append({"ok": [g is re._compile, None if a is None else
                                       ([ord(x) for x in a] if isinstance(a, str) else list(a)), b]})
                else:
                    v = op[2]
                    repl = ((cls.S if "S" in v else str)("".join(map(chr, v["s"]))) if "s" in v
                            else bytes(v["b"]) if "b" in v
                            else [1] if "u" in v else cls.O())
                    t = re._compile_template(pats[op[1]], repl)
                    keep.append(t)
                    if id(t) not in ids:
                        ids[id(t)] = len(ids)
                    out.append({"ok": ids[id(t)]})
            except Exception as e:
                m = str(e)
                out.append({"exc": type(e).__name__, "msg": m})
        ci = re._compile_template.cache_info()
        re._compile_template.cache_clear()
        return {"ok": [out, [ci.hits, ci.misses, ci.currsize]]}


# ---- driver ----------------------------------------------------------------

@area("path", 16)
class PathArea:
    PARTS = ["a", "b", ".", "..", "/", "//", "///", "\\", "\\\\", "C:", "c:", ":", "\\\\?\\", "\\\\?\\UNC\\", "\\\\h\\s", "//h/s", "UNC",
             "x.y", ".z", "..w", "...", " ", "\xe9", "\x00", ""]

    @classmethod
    def val(cls, r):
        t = "".join(r.choice(cls.PARTS) for _ in range(r.choice([0, 1, 1, 2, 3, 3, 4, 5, 6, 8])))
        return {"b": list(t.encode("latin-1"))} if r.random() < 0.2 else {"s": cps(t)}

    @classmethod
    def arg(cls, r):
        x = r.random()
        if x < 0.82:
            return cls.val(r)
        if x < 0.92:
            return {"pl": cls.val(r)}
        if x < 0.95:
            return {"pl": {"raise": r.choice([["ValueError", "boom"], ["TypeError", "boom"], ["AttributeError", "boom"]])}}
        if x < 0.97:
            return {"pl": {"bad": "int"}}
        return {"o": r.choice(["int", "NoneType"])}

    NT_PARTS = PARTS + ["CON", "nul", "com1", "LPT\xb9", "conin$", "aux.txt", "con .x", " .", ". ", "~", "~u", "$a", "${a}", "%a%",
                        "%%", "$$", "$", "%", "'", "{", "}", "${", "a:b", "*", "\x1f", "\u0131", "\u0130", "\ud800", "\udcff",
                        "\xff", "-", "_x", "$USERNAME", "%HOMEPATH%", "${A-b}", "u"]
    ENV_KEYS = ["USERPROFILE", "HOMEPATH", "HOMEDRIVE", "USERNAME", "a", "A", "A-b", "x_1", "", "\xe9", "\udcff", "\u0131"]
    ENV_VALS = ["", "u", "v", "C:", "c:", "C:\\Users\\u", "\\Users\\u", "\\\\h\\s\\u", "/home/u", "\xe9", "\udcff", "x$y", "D:x\\"]

    @staticmethod
    def enc_b(t):
        try:
            return list(t.encode("latin-1"))
        except UnicodeEncodeError:
            return list(t.encode("utf-8", "surrogatepass"))

    @classmethod
    def nt_val(cls, r):
        n = r.choice([0, 1, 1, 2, 3, 3, 4, 5, 6, 8])
        t = "".join(r.choice(cls.NT_PARTS) for _ in range(n))
        return {"b": cls.enc_b(t)} if r.random() < 0.25 else {"s": cps(t)}

    @classmethod
    def nt_arg(cls, r):
        x = r.random()
        if x < 0.85:
            return cls.nt_val(r)
        if x < 0.93:
            return {"pl": cls.nt_val(r)}
        if x < 0.96:
            return {"pl": {"raise": r.choice([["ValueError", "boom"], ["TypeError", "boom"]])}}
        if x < 0.98:
            return {"pl": {"bad": "int"}}
        return {"o": r.choice(["int", "NoneType"])}

    @classmethod
    def nt_os(cls, r, c):
        env = {}
        for _ in range(r.choice([0, 1, 2, 3, 4, 5, 6])):
            k = r.choice(cls.ENV_KEYS)
            v = r.choice(cls.ENV_VALS) if r.random() < 0.8 else "".join(r.choice(cls.NT_PARTS) for _ in range(r.randint(0, 3)))
            kb = cls.enc_b(k) if r.random() < 0.5 else list(k.encode("utf-8", "surrogateescape"))
            env[bytes(kb)] = bytes(cls.enc_b(v))
        c["env"] = [[list(k), list(v)] for k, v in env.items()]
        if r.random() < 0.05:
            c["cwd"] = {"raise": ["FileNotFoundError", "[Errno 2] No such file or directory"]}
        else:
            c["cwd"] = list(r.choice([b"/home/u", b"/", b"/a/b/c", b"/h/\xff", b"C:\\x", b"//h/s", b"/home/u/"]))

    @classmethod
    def nt_gen(cls, r):
        f = r.choice(["nbothseps", "nisabs", "nsplit", "nbasename", "ndirname", "nnormcase", "nabspath", "nismount", "nismount",
                      "nisreserved", "nisreserved", "nisreservedname", "nexpanduser", "nexpanduser", "nexpandvars", "nexpandvars",
                      "nexpandvars", "nrelpath", "nrelpath", "nrelpath", "ncommonpath", "ncommonpath", "ncommonpath"])
        c = {"mod": "textlibs", "fn": "path." + f}
        if f == "nisreservedname":
            c["args"] = []
            c["name"] = cps("".join(r.choice(cls.NT_PARTS) for _ in range(r.choice([0, 1, 1, 2, 3]))))
        elif f == "nrelpath":
            a = cls.nt_arg(r)
            k = r.random()
            if k < 0.3:
                c["args"] = [a]
            elif k < 0.4:
                c["args"] = [a]
                c["snone"] = True
            else:
                b = cls.nt_arg(r)
                if r.random() < 0.85 and ("s" in a or "b" in a) and ("s" in b or "b" in b):
                    v = b["s"] if "s" in b else cps(bytes(b["b"]).decode("latin-1"))
                    b = {"b": cls.enc_b(txt(v))} if "b" in a else {"s": v}
                c["args"] = [a, b]
        elif f == "ncommonpath":
            k = r.choice([0, 1, 1, 2, 2, 2, 3, 3, 4])
            isb = r.random() < 0.25
            items = []
            for _ in range(k):
                a = cls.nt_arg(r) if r.random() < 0.15 else cls.nt_val(r)
                if r.random() < 0.9 and ("s" in a or "b" in a):
                    v = a["s"] if "s" in a else cps(bytes(a["b"]).decode("latin-1"))
                    a = {"b": cls.enc_b(txt(v))} if isb else {"s": v}
                items.append(a)
            if r.random() < 0.5:
                pre = r.choice(["C:\\a", "c:/A", "\\\\h\\s", "//H/S/", "\\a", "a", "", "C:", "\u0130:\\a"])
                items = [({"b": cls.enc_b(pre) + x["b"]} if "b" in x else {"s": cps(pre) + x["s"]}) if ("s" in x or "b" in x) else x
                         for x in items]
            c["args"] = items
            x = r.random()
            if x < 0.05 and not items:
                c["stop"] = ["TypeError", "'int' object is not iterable"]
            elif x < 0.1:
                c["stop"] = ["ValueError", "gen"]
        else:
            c["args"] = [cls.nt_arg(r)]
        if f in ("nabspath", "nismount", "nexpanduser", "nexpandvars", "nrelpath"):
            cls.nt_os(r, c)
        return c

    # ---- posixpath rows past join/split/splitext (PathPxModel.lean) ----
    PX_PARTS = ["a", "b", "l", "m", "c", ".", "..", "/", "//", "", "\xe9", "\x00", "~", "~u", "~r", "~\xe9", "$a", "${a}", "${a",
                "$", "{", "}", "$$", "x.y", "\udcff", "\ud800", "$HOME", "${HOME}", "-", "_x", "$A1", "${}", "$\xe9"]
    PX_NAMES = ["a", "b", "c", "l", "m", "\xe9", "\udcff"]
    PX_ENV_KEYS = ["HOME", "a", "A1", "x_1", "", "\xe9", "\udcff", "_x"]
    PX_ENV_VALS = ["", "/home/u", "/", "//", "/home/u/", "u", "x$y", "\xe9", "\udcff", "/h//"]
    PX_TARGETS = ["a", "/a", "../a", "l", "a/b", "/a/b/", "/", "", "./c", "m/../a", "b/l", "/l", "..", "c/", "\xe9", "a/l",
                  "/m", "m", "/a/c"]

    @staticmethod
    def fsb(t):
        return list(t.encode("utf-8", "surrogateescape"))

    @classmethod
    def px_val(cls, r, parts=None):
        n = r.choice([0, 1, 1, 2, 3, 3, 4, 5, 6, 8])
        t = "".join(r.choice(parts or cls.PX_PARTS) for _ in range(n))
        return {"b": cls.enc_b(t)} if r.random() < 0.25 else {"s": cps(t)}

    @classmethod
    def px_fsval(cls, r):
        comps = [r.choice(cls.PX_NAMES + [".", "..", ""]) for _ in range(r.choice([0, 1, 1, 2, 2, 3, 4]))]
        t = "/".join(comps)
        if r.random() < 0.7:
            t = "/" + t
        if r.random() < 0.2:
            t = t + "/"
        if r.random() < 0.03:
            t = t + "\x00"
        if r.random() < 0.03:
            t = t + "\ud800"
        if r.random() < 0.25:
            try:
                return {"b": cls.fsb(t)}
            except UnicodeEncodeError:
                return {"s": cps(t)}
        return {"s": cps(t)}

    @classmethod
    def px_arg(cls, r, mk):
        x = r.random()
        if x < 0.85:
            return mk(r)
        if x < 0.93:
            return {"pl": mk(r)}
        if x < 0.96:
            return {"pl": {"raise": r.choice([["ValueError", "boom"], ["TypeError", "boom"], ["OSError", "boom"]])}}
        if x < 0.98:
            return {"pl": {"bad": "int"}}
        return {"o": r.choice(["int", "NoneType"])}

    @classmethod
    def px_os(cls, r, c):
        env = {}
        for _ in range(r.choice([0, 1, 2, 3, 4, 5])):
            k = r.choice(cls.PX_ENV_KEYS)
            v = r.choice(cls.PX_ENV_VALS) if r.random() < 0.8 else "".join(r.choice(cls.PX_PARTS) for _ in range(r.randint(0, 3)))
            env[bytes(cls.fsb(k))] = bytes(cls.fsb(v.replace("\ud800", "")))
        c["env"] = [[list(k), list(v)] for k, v in env.items()]
        if r.random() < 0.05:
            c["cwd"] = {"raise": ["FileNotFoundError", "[Errno 2] No such file or directory"]}
        else:
            c["cwd"] = list(r.choice([b"/", b"/a", b"/a/b", b"/l", b"/h/\xff", b"/a/", b"x", b"", b"/m/c"]))
        c["uid"] = r.choice([0, 1000, 5])
        c["pwuid"] = [[u, list(d)] for u, d in [(0, b"/root"), (1000, b"/home/u/"), (5, b"/")] if r.random() < 0.6]
        c["pwnam"] = [[list(n), list(d)] for n, d in [(b"u", b"/home/u"), (b"r", b"/"), (b"\xc3\xa9", b"/home/\xc3\xa9/"),
                                                      (b"\xff", b"//x"), (b"", b"/e")] if r.random() < 0.6]
        # The file system: lstat and readlink of each path, by its bytes.
        lst, rl = {}, {}

        def st(mode):
            return [mode, r.choice([1, 1, 1, 2]), r.choice([1, 2, 3, 4, 5, 6])]
        root = st(0o40755)
        lst[b"/"] = root
        lst[b"/.."] = root if r.random() < 0.9 else st(0o40755)

        def add(prefix, depth, pst):
            for n in cls.PX_NAMES:
                if r.random() >= (0.55 if depth == 0 else 0.3):
                    continue
                p = prefix + b"/" + n.encode("utf-8", "surrogateescape")
                k = r.random()
                if k < 0.45:
                    s = st(0o40755)
                    lst[p] = s
                    lst[p + b"/.."] = pst if r.random() < 0.85 else st(0o40755)
                    if depth < 2:
                        add(p, depth + 1, s)
                elif k < 0.65:
                    lst[p] = st(0o100644)
                elif k < 0.95:
                    lst[p] = st(0o120777)
                    rl[p] = list(r.choice(cls.PX_TARGETS).encode("utf-8")) if r.random() < 0.92 else r.choice([13, 2])
                else:
                    lst[p] = r.choice([13, 20, 40, 36])
        add(b"", 0, root)
        c["lstat"] = [[list(k), v] for k, v in lst.items()]
        c["readlink"] = [[list(k), v] for k, v in rl.items()]

    PX_STRICT = ["F", "F", "F", "T", "T", "AM", "AM", "ABL", "ABL", "Z", "O", "raise"]

    @classmethod
    def px_gen(cls, r):
        f = r.choice(["pgetsep", "pnormcase", "pisabs", "psplitdrive", "pbasename", "pdirname", "pismount", "pismount",
                      "pexpanduser", "pexpanduser", "pexpandvars", "pexpandvars", "pabspath", "pabspath", "prealpath",
                      "prealpath", "prealpath", "prealpath", "prelpath", "prelpath", "pcommonpath", "pcommonpath"])
        c = {"mod": "textlibs", "fn": "path." + f}
        if f in ("prealpath", "pismount", "pabspath"):
            c["args"] = [cls.px_arg(r, cls.px_fsval)]
            if f == "prealpath":
                c["strict"] = r.choice(cls.PX_STRICT)
        elif f == "prelpath":
            a = cls.px_arg(r, cls.px_fsval)
            k = r.random()
            if k < 0.3:
                c["args"] = [a]
            elif k < 0.4:
                c["args"] = [a]
                c["snone"] = True
            else:
                b = cls.px_arg(r, cls.px_fsval)
                if r.random() < 0.85 and ("s" in a or "b" in a) and ("s" in b or "b" in b):
                    v = b["s"] if "s" in b else cps(bytes(b["b"]).decode("utf-8", "surrogateescape"))
                    try:
                        b = {"b": cls.fsb(txt(v))} if "b" in a else {"s": v}
                    except UnicodeEncodeError:
                        pass
                c["args"] = [a, b]
        elif f == "pcommonpath":
            k = r.choice([0, 1, 1, 2, 2, 2, 3, 3, 4])
            isb = r.random() < 0.25
            items = []
            for _ in range(k):
                a = cls.px_arg(r, cls.px_fsval) if r.random() < 0.15 else cls.px_fsval(r)
                if r.random() < 0.9 and ("s" in a or "b" in a):
                    v = a["s"] if "s" in a else cps(bytes(a["b"]).decode("utf-8", "surrogateescape"))
                    try:
                        a = {"b": cls.fsb(txt(v))} if isb else {"s": v}
                    except UnicodeEncodeError:
                        pass
                items.append(a)
            c["args"] = items
            x = r.random()
            if x < 0.05 and not items:
                c["stop"] = ["TypeError", "'int' object is not iterable"]
            elif x < 0.1:
                c["stop"] = ["ValueError", "gen"]
        else:
            c["args"] = [cls.px_arg(r, cls.px_val)]
        if f in ("pismount", "pexpanduser", "pexpandvars", "pabspath", "prealpath", "prelpath"):
            cls.px_os(r, c)
        return c

    PX_FNS = ("pgetsep", "pnormcase", "psplitdrive", "pismount", "pexpanduser", "pexpandvars", "pabspath", "prealpath",
              "prelpath", "pcommonpath")

    @staticmethod
    def px_conv(fn, p):
        """path_converter of os.lstat/os.readlink (Modules/posixmodule.c:1398-1597), without the system call."""
        if not isinstance(p, (str, bytes)):
            f = getattr(type(p), "__fspath__", None)
            if f is None:
                raise TypeError(f"{fn}: path should be string, bytes or os.PathLike, not {type(p).__name__}")
            q = f(p)
            if not isinstance(q, (str, bytes)):
                raise TypeError(f"expected {type(p).__name__}.__fspath__() to return str or bytes, not {type(q).__name__}")
            p = q
        b = p if isinstance(p, bytes) else p.encode(sys.getfilesystemencoding(), "surrogateescape")
        if b"\x00" in b:
            raise ValueError(f"{fn}: embedded null character in path")
        return p, b

    @classmethod
    def px_run(cls, c):
        import posixpath
        import pwd
        import types
        f = c["fn"].split(".")[1]
        args = [cls.obj(j) for j in c["args"]]
        saved = (os.environ, os.environb, os.getcwd, os.getcwdb, os.lstat, os.readlink, os.getuid, pwd.getpwuid, pwd.getpwnam)

        def body():
            if warnings:
                warnings.simplefilter("ignore")
            if f == "pgetsep":
                return cls.enc(posixpath._get_sep(args[0]))
            if "env" in c:
                data = {bytes(k): bytes(v) for k, v in c["env"]}
                e0, e1 = saved[0], saved[1]
                os.environ = os._Environ(data, e0.encodekey, e0.decodekey, e0.encodevalue, e0.decodevalue)
                os.environb = os._Environ(data, e1.encodekey, e1.decodekey, e1.encodevalue, e1.decodevalue)
                cwd = c["cwd"]

                def getcwdb():
                    if isinstance(cwd, dict):
                        raise FileNotFoundError(2, "No such file or directory")
                    return bytes(cwd)
                os.getcwdb = getcwdb
                os.getcwd = lambda: getcwdb().decode(sys.getfilesystemencoding(), "surrogateescape")
                lst = {bytes(k): v for k, v in c["lstat"]}
                rl = {bytes(k): v for k, v in c["readlink"]}

                def lstat(p):
                    p, b = cls.px_conv("lstat", p)
                    v = lst.get(b, 2)
                    if isinstance(v, int):
                        raise OSError(v, os.strerror(v), p)
                    return types.SimpleNamespace(st_mode=v[0], st_dev=v[1], st_ino=v[2])

                def readlink(p):
                    p, b = cls.px_conv("readlink", p)
                    v = rl.get(b, 22)
                    if isinstance(v, int):
                        raise OSError(v, os.strerror(v), p)
                    return bytes(v) if isinstance(p, bytes) else bytes(v).decode(sys.getfilesystemencoding(), "surrogateescape")
                os.lstat = lstat
                os.readlink = readlink
                os.getuid = lambda: c["uid"]
                pu = {u: bytes(d) for u, d in c["pwuid"]}
                pn = {bytes(n): bytes(d) for n, d in c["pwnam"]}

                def getpwuid(u):
                    if u not in pu:
                        raise KeyError(f"getpwuid(): uid not found: {u}")
                    return types.SimpleNamespace(pw_dir=os.fsdecode(pu[u]))

                def getpwnam(n):
                    b = n.encode(sys.getfilesystemencoding(), "surrogateescape")
                    if b"\x00" in b:
                        raise ValueError("embedded null byte")
                    if b not in pn:
                        raise KeyError(f"getpwnam(): name not found: {n!r}")
                    return types.SimpleNamespace(pw_dir=os.fsdecode(pn[b]))
                pwd.getpwuid = getpwuid
                pwd.getpwnam = getpwnam
            if f == "prealpath":
                s = c["strict"]
                if s == "raise":
                    class SB:
                        def __bool__(self):
                            raise ValueError("sb")
                    sv = SB()
                else:
                    sv = {"F": False, "T": True, "AM": posixpath.ALLOW_MISSING, "ABL": posixpath.ALL_BUT_LAST, "Z": 0, "O": 1}[s]
                return cls.enc(posixpath.realpath(args[0], strict=sv))
            if f == "prelpath":
                return cls.enc(posixpath.relpath(*(args + ([None] if c.get("snone") else []))))
            if f == "pcommonpath":
                stop = c.get("stop")
                if stop and stop[0] == "TypeError":
                    return cls.enc(posixpath.commonpath(1))

                def g():
                    yield from args
                    if stop:
                        raise mk_exc(stop)
                return cls.enc(posixpath.commonpath(g()))
            return cls.enc(getattr(posixpath, f[1:])(*args))
        try:
            return common.py_result(body)
        finally:
            (os.environ, os.environb, os.getcwd, os.getcwdb, os.lstat, os.readlink, os.getuid, pwd.getpwuid,
             pwd.getpwnam) = saved

    @classmethod
    def gen(cls, r):
        x = r.random()
        if x < 0.35:
            return cls.nt_gen(r)
        if x < 0.7:
            return cls.px_gen(r)
        f = r.choice(["pisabs", "psplit", "psplitext", "pbasename", "pdirname", "pjoin", "pjoin", "psplitroot", "pnormpath", "pnormpath",
                      "nisabs", "nsplit", "nsplitext", "nsplitroot", "njoin", "njoin", "njoin", "nnormpath", "nnormpath"])
        c = {"mod": "textlibs", "fn": "path." + f}
        if f in ("pjoin", "njoin"):
            k = r.choice([1, 2, 2, 2, 3, 4])
            if r.random() < 0.8:
                c["args"] = [cls.val(r) if r.random() < 0.9 else cls.arg(r) for _ in range(k)]
                if r.random() < 0.9:
                    b = "b" in c["args"][0]
                    c["args"] = [({"b": a.get("b", a.get("s"))} if b else {"s": a.get("b", a.get("s"))}) if ("b" in a or "s" in a) else a for a in c["args"]]
            else:
                c["args"] = [cls.arg(r) for _ in range(k)]
        elif f in ("pnormpath", "psplitroot"):
            c["args"] = [cls.val(r)]
        else:
            c["args"] = [cls.arg(r)]
        return c

    @staticmethod
    def obj(j):
        class PL:
            def __init__(self, v):
                self.v = v

            def __fspath__(self):
                v = self.v
                if "raise" in v:
                    raise mk_exc(v["raise"])
                if "bad" in v:
                    return 5
                return bytes(v["b"]) if "b" in v else txt(v["s"])
        PL.__qualname__ = "PL"
        if "pl" in j:
            return PL(j["pl"])
        if "o" in j:
            return {"int": 1, "NoneType": None}[j["o"]]
        return bytes(j["b"]) if "b" in j else txt(j["s"])

    @staticmethod
    def enc(x):
        if isinstance(x, tuple):
            return [PathArea.enc(y) for y in x]
        if isinstance(x, bool):
            return x
        return [isinstance(x, bytes), list(x) if isinstance(x, bytes) else cps(x)]

    NT_FNS = ("nbothseps", "nbasename", "ndirname", "nnormcase", "nabspath", "nismount", "nisreserved", "nisreservedname",
              "nexpanduser", "nexpandvars", "nrelpath", "ncommonpath")

    @classmethod
    def nt_run(cls, c):
        import ntpath
        f = c["fn"].split(".")[1]
        args = [cls.obj(j) for j in c["args"]]
        saved = (os.environ, os.environb, os.getcwd, os.getcwdb)

        def body():
            if warnings:
                warnings.simplefilter("ignore")
            if f == "nbothseps":
                return cls.enc(ntpath._get_bothseps(args[0]))
            if f == "nisreservedname":
                return ntpath._isreservedname(txt(c["name"]))
            if "env" in c:
                data = {bytes(k): bytes(v) for k, v in c["env"]}
                e0, e1 = saved[0], saved[1]
                os.environ = os._Environ(data, e0.encodekey, e0.decodekey, e0.encodevalue, e0.decodevalue)
                os.environb = os._Environ(data, e1.encodekey, e1.decodekey, e1.encodevalue, e1.decodevalue)
                cwd = c["cwd"]

                def getcwdb():
                    if isinstance(cwd, dict):
                        raise FileNotFoundError(2, "No such file or directory")
                    return bytes(cwd)
                os.getcwdb = getcwdb
                os.getcwd = lambda: getcwdb().decode(sys.getfilesystemencoding(), "surrogateescape")
            if f == "nrelpath":
                return cls.enc(ntpath.relpath(*(args + ([None] if c.get("snone") else []))))
            if f == "ncommonpath":
                stop = c.get("stop")
                if stop and stop[0] == "TypeError":
                    return cls.enc(ntpath.commonpath(1))

                def g():
                    yield from args
                    if stop:
                        raise mk_exc(stop)
                return cls.enc(ntpath.commonpath(g()))
            return cls.enc(getattr(ntpath, f[1:])(*args))
        try:
            return common.py_result(body)
        finally:
            os.environ, os.environb, os.getcwd, os.getcwdb = saved

    @classmethod
    def run(cls, c):
        import ntpath
        import posixpath
        f = c["fn"].split(".")[1]
        if f in cls.NT_FNS:
            return cls.nt_run(c)
        if f in cls.PX_FNS:
            return cls.px_run(c)
        mod = posixpath if f[0] == "p" else ntpath
        args = [cls.obj(j) for j in c["args"]]

        def body():
            if warnings:
                warnings.simplefilter("ignore")
            r = getattr(mod, f[1:])(*args)
            if f == "pnormpath":
                return [cls.enc(r), cls.enc(r)]
            return cls.enc(r)
        return common.py_result(body)


class ShlexStream:
    """A stream for shlex: read(1) and readline() of a text, the call numbered `fail` raising."""

    def __init__(self, d):
        self.d = d
        self.inner = io.StringIO(txt(d["s"]))
        self.n = d.get("fail")
        self.close_fail = d.get("close", False)

    def tick(self):
        if self.n is not None:
            if self.n == 0:
                raise ValueError("boom")
            self.n -= 1

    def read(self, k):
        self.tick()
        return self.inner.read(k)

    def readline(self):
        self.tick()
        return self.inner.readline()

    def close(self):
        if self.close_fail:
            raise ValueError("closefail")

    def __str__(self):
        if self.d.get("strerr"):
            raise ValueError("streamstrfail")
        if "name" in self.d:
            return txt(self.d["name"])
        return "<ShlexStream>"

    def rest(self):
        return self.inner.getvalue()[self.inner.tell():]


SHLEX_SIO = re.compile(r"<_io\.StringIO object at 0x[0-9a-f]+>")


def shlex_rest(s):
    """What is left to read in an instream (a StringIO or a ShlexStream)."""
    if isinstance(s, ShlexStream):
        return cps(s.rest())
    if s.closed:
        return "closed"
    return cps(s.getvalue()[s.tell():])


def shlex_debug(d):
    if "int" in d:
        return d["int"]
    if "half" in d:
        return d["half"] / 2
    if "str" in d:
        return txt(d["str"])
    return None


class ShlexInfile:
    def __init__(self, d):
        self.d = d

    def __str__(self):
        if "obj" in self.d:
            return txt(self.d["obj"])
        raise ValueError("strfail")


class LN:
    def __init__(self, d):
        self.d = d

    def __int__(self):
        if "iv" in self.d:
            return self.d["iv"]
        if "ivp10" in self.d:
            return 10 ** self.d["ivp10"]
        e = self.d["iverr"]
        raise {"TypeError": TypeError, "ValueError": ValueError}[e[0]](e[1])


class LO:
    pass


def shlex_infile(d):
    if d is None:
        return None
    if isinstance(d, list):
        return txt(d)
    return ShlexInfile(d)


def shlex_lineno(d):
    if d is None or isinstance(d, int):
        return d
    if "p10" in d:
        return -(10 ** d["p10"]) if d.get("neg") else 10 ** d["p10"]
    if "float" in d:
        return float(d["float"])
    if d["tn"] == "LN":
        return LN(d)
    if d["tn"] == "str":
        return "3"
    return LO()


@area("shlex", 6)
class ShlexArea:
    PARTS = ["a", "b", " ", "  ", "'", '"', "\\", "#", "\n", "\t", "\r", "$", "\xe9", "(", ")", ";", "&", "|", "<", ">", "=", "*", "~", "-", ".",
             "/", "''", '""', "\\'", '\\"', "\\\\", "\u0100", "ab c"]

    @classmethod
    def text(cls, r, n=12):
        return "".join(r.choice(cls.PARTS) for _ in range(r.randint(0, n)))

    @classmethod
    def gen(cls, r):
        f = r.choice(["split", "split", "lex", "lex", "lex", "quote", "join", "obj", "obj", "obj"])
        c = {"mod": "textlibs", "fn": "shlex." + f}
        if f == "obj":
            return cls.gen_obj(r, c)
        if f == "split":
            c.update(comments=r.random() < 0.3, posix=r.random() < 0.7)
            x = r.random()
            if x < 0.05:
                c["s"] = None
            elif x < 0.2:
                c["stream"] = cls.stream(r)
            else:
                c["s"] = cps(cls.text(r))
        elif f == "lex":
            c.update(s=cps(cls.text(r)), posix=r.random() < 0.6, wsplit=r.random() < 0.4)
            if r.random() < 0.4:
                c["punct"] = cps(r.choice(["();<>|&", "();", "|", "<>"]))
            if r.random() < 0.2:
                c["commenters"] = cps(r.choice(["", "#;", "a"]))
            if r.random() < 0.15:
                c["quotes"] = cps(r.choice(["'", '"', "'a"]))
            if r.random() < 0.15:
                c["escape"] = cps(r.choice(["", "^", "\\^"]))
            if r.random() < 0.2:
                c["fail"] = r.randint(0, 10)
        elif f == "quote":
            if r.random() < 0.8:
                c["s"] = cps(cls.text(r, 5))
            elif r.random() < 0.3:
                c["raise"] = True
            else:
                c["truth"] = r.random() < 0.5
        else:
            c["args"] = [cps(cls.text(r, 4)) if r.random() < 0.85 else
                         r.choice([{"truth": False}, {"truth": True}, {"raise": True}]) for _ in range(r.randint(0, 4))]
            if r.random() < 0.1:
                c["stop"] = True
        return c

    @classmethod
    def stream(cls, r, n=12):
        d = {"s": cps(cls.text(r, n))}
        if r.random() < 0.15:
            d["fail"] = r.randint(0, 12)
        if r.random() < 0.15:
            d["close"] = True
        x = r.random()
        if x < 0.1:
            d["strerr"] = True
        elif x < 0.5:
            d["name"] = cps(r.choice(["S", "", "str\xe9am"]))
        return d

    DEBUGS = [{"int": 0}, {"int": 1}, {"int": 2}, {"int": 3}, {"int": 4}, {"int": -1}, {"int": 2 ** 70},
              {"half": 1}, {"half": 3}, {"half": 5}, {"half": -3}, {"str": cps("x")}, {"str": []}, {"none": True}]
    DBG_TEXT = ["a b", "ab 'c d", "a\n'b", "a#c\nd", "'x\\", "\"a\\", "a;b", "(a)|b", "a  b\t", "'q'r", "a\\ b"]

    NAMES = ["inc", "a/inc", "/abs/f", "f", '"f"', '"a/inc"', '"', '"f', "nofile", "dir/", "", "x y"]
    LINENOS = [None, None, 0, 7, -3, 2 ** 70, True, {"p10": 4300}, {"p10": 4299}, {"p10": 4300, "neg": True},
               {"tn": "LN", "iv": 5}, {"tn": "LN", "ivp10": 4301}, {"tn": "LN", "iverr": ["TypeError", "x"]},
               {"tn": "LN", "iverr": ["ValueError", "intfail"]}, {"tn": "str"}, {"tn": "LO"},
               {"tn": "float", "float": "2.5", "iv": 2}, {"tn": "float", "float": "-1.5", "iv": -1},
               {"tn": "float", "float": "1e20", "iv": 10 ** 20},
               {"tn": "float", "float": "inf", "iverr": ["OverflowError", "cannot convert float infinity to integer"]},
               {"tn": "float", "float": "nan", "iverr": ["ValueError", "cannot convert float NaN to integer"]}]

    @classmethod
    def name(cls, r):
        return cps(r.choice(cls.NAMES))

    @classmethod
    def gen_obj(cls, r, c):
        k = r.random()
        init = {"in": "str" if k < 0.5 else ("stream" if k < 0.85 else "none"), "posix": r.random() < 0.5}
        if init["in"] == "str":
            init["s"] = cps(cls.text(r) if r.random() < 0.7 else r.choice(cls.DBG_TEXT))
        elif init["in"] == "stream":
            init.update(cls.stream(r))
        init["punct"] = r.choice([False, False, True, None, [], cps("();"), cps("|&"), cps("a")])
        x = r.random()
        init["infile"] = (None if x < 0.3 else cps(r.choice(["/d/f.txt", "d/f", "f", "", "/", "//x/", "a//b/c"])) if x < 0.85
                          else ({"obj": cps("O")} if x < 0.95 else {"objerr": True}))
        files = [[cps(n), cps(cls.text(r, 5))] for n in ["inc", "/d/inc", "d/inc", "/abs/f", "f", "/d/f", "a/inc", "/d/a/inc", "", "/d/",
                                                          "a//b/inc", "//x/inc", "/inc"]
                 if r.random() < 0.5]
        c.update(init=init, stdin=cps(cls.text(r)), files=files, hook=r.choice(["default", "default", "none", "raise", "inc"]),
                 source=r.choice([None, None, cps("source"), cps("a"), cps("inc")]), wsplit=r.random() < 0.3)
        words = ["source", "inc", "a", "f", '"f"', "/abs/f", "a/inc", "'q'"]
        if c["source"] is not None and r.random() < 0.7 and init["in"] == "str":
            init["s"] = cps(" ".join(r.choice(words + [cls.text(r, 3)]) for _ in range(r.randint(1, 6))))
        if r.random() < 0.5:
            c["debug"] = r.choice(cls.DEBUGS)
        if r.random() < 0.1:
            c["commenters"] = cps(r.choice(["", "#;", "a"]))
        if r.random() < 0.1:
            c["quotes"] = cps(r.choice(["'", '"', "'a"]))
        if r.random() < 0.1:
            c["escape"] = cps(r.choice(["", "^", "\\^"]))
        ops = []
        for _ in range(r.randint(1, 8)):
            o = r.choice(["get", "get", "get", "next", "next", "push", "psrc", "pop", "hook", "lead", "lead", "print", "state", "state",
                          "dbg", "setln"])
            if o == "push":
                ops.append([o, cps(r.choice(["", "t", "source", "a b", "\xe9'\n"]))])
            elif o == "psrc":
                sa = {"str": cps(cls.text(r, 6))} if r.random() < 0.6 else cls.stream(r, 6)
                ops.append([o, sa, r.choice([None, cps("/d/g"), cps("g"), cps(""), {"obj": cps("P")}, {"objerr": True}])])
            elif o == "dbg":
                ops.append([o, r.choice(cls.DEBUGS)])
            elif o == "setln":
                ops.append([o, r.choice([0, 5, {"p10": 4300}, {"p10": 4299}])])
            elif o == "hook":
                ops.append([o, r.choice([None, cls.name(r), cls.name(r)])])
            elif o == "lead":
                ops.append([o, r.choice([None, None, cps("f"), cps(""), {"obj": cps("O")}, {"objerr": True}]), r.choice(cls.LINENOS)])
            else:
                ops.append([o])
        c["ops"] = ops
        c["size"] = len(str(c))
        return c

    @classmethod
    def run_obj(cls, c):
        import contextlib
        import shlex
        files = {txt(n): txt(t) for n, t in c["files"]}

        def fake_open(name, mode="r"):
            if name in files:
                return io.StringIO(files[name])
            raise FileNotFoundError("nofile " + name)
        mode = c["hook"]

        class Lx(shlex.shlex):
            if mode == "none":
                def sourcehook(self, newfile):
                    return None
            elif mode == "raise":
                def sourcehook(self, newfile):
                    raise ValueError("hookfail")
            elif mode == "inc":
                def sourcehook(self, newfile):
                    return ("inc", "p q") if newfile == "inc" else None
        ini = c["init"]
        if ini["in"] == "none":
            inst = None
        elif ini["in"] == "str":
            inst = txt(ini["s"])
        else:
            inst = ShlexStream(ini)
        pc = ini["punct"]
        pc = txt(pc) if isinstance(pc, list) else pc
        old_stdin = sys.stdin
        sys.stdin = io.StringIO(txt(c["stdin"]))
        shlex.open = fake_open
        out = []
        buf = io.StringIO()

        def lnenc(n):
            return [n % 1000003, n.bit_length()]

        def state(lx):
            inf = lx.infile
            return [None if inf is None else (cps(inf) if isinstance(inf, str) else "obj"), lnenc(lx.lineno),
                    None if lx.state is None else cps(lx.state), cps(lx.token), len(lx.filestack),
                    [cps(t) for t in lx.pushback]]
        try:
            lx = Lx(inst, shlex_infile(ini["infile"]), posix=ini["posix"], punctuation_chars=pc)
            if c["source"] is not None:
                lx.source = txt(c["source"])
            lx.whitespace_split = c["wsplit"]
            if "debug" in c:
                lx.debug = shlex_debug(c["debug"])
            for k in ("commenters", "quotes", "escape"):
                if k in c:
                    setattr(lx, k, txt(c[k]))

            def tok(t):
                return None if t is None else cps(t)
            for op in c["ops"]:
                k = op[0]
                try:
                    with contextlib.redirect_stdout(buf):
                        v = cls.run_op(lx, op, tok, state)
                    out.append({"ok": v})
                except Exception as e:
                    out.append({"exc": type(e).__name__, "msg": str(e)})
                    break
            final = [state(lx), [ord(x) for x in lx._pushback_chars] if lx.punctuation_chars else None,
                     shlex_rest(lx.instream)]
        finally:
            sys.stdin = old_stdin
            del shlex.open
        return {"ok": {"ops": out, "final": final, "stdout": cps(SHLEX_SIO.sub("<_io.StringIO object>", buf.getvalue()))}}

    @classmethod
    def run_op(cls, lx, op, tok, state):
        import shlex
        k = op[0]
        if k == "print":
            shlex._print_tokens(lx)
            return None
        if k == "dbg":
            lx.debug = shlex_debug(op[1])
            return None
        if k == "setln":
            lx.lineno = op[1] if isinstance(op[1], int) else 10 ** op[1]["p10"]
            return None
        if k == "get":
            return tok(lx.get_token())
        if k == "next":
            return tok(next(lx))
        if k == "push":
            lx.push_token(txt(op[1]))
            return None
        if k == "psrc":
            sa = op[1]
            lx.push_source(txt(sa["str"]) if "str" in sa else ShlexStream(sa), shlex_infile(op[2]))
            return None
        if k == "pop":
            lx.pop_source()
            return None
        if k == "hook":
            res = lx.sourcehook(None if op[1] is None else txt(op[1]))
            return None if res is None else [cps(res[0]), cps(res[1] if isinstance(res[1], str) else res[1].getvalue())]
        if k == "lead":
            return cps(lx.error_leader(shlex_infile(op[1]), shlex_lineno(op[2])))
        return state(lx)

    @classmethod
    def run(cls, c):
        import shlex
        f = c["fn"].split(".")[1]

        if f == "obj":
            return cls.run_obj(c)

        def body():
            if f == "split":
                if "stream" in c:
                    arg = ShlexStream(c["stream"])
                else:
                    arg = None if c["s"] is None else txt(c["s"])
                return [None if x is None else cps(x) for x in shlex.split(arg, comments=c["comments"], posix=c["posix"])]
            if f == "lex":
                inner = io.StringIO(txt(c["s"]))

                class S:
                    n = c.get("fail")

                    def tick(self):
                        if S.n is not None:
                            if S.n == 0:
                                raise ValueError("boom")
                            S.n -= 1

                    def read(self, k):
                        self.tick()
                        return inner.read(k)

                    def readline(self):
                        self.tick()
                        return inner.readline()
                pc = txt(c["punct"]) if "punct" in c else False
                lx = shlex.shlex(S(), posix=c["posix"], punctuation_chars=pc)
                lx.whitespace_split = c["wsplit"]
                for k in ("commenters", "quotes", "escape"):
                    if k in c:
                        setattr(lx, k, txt(c[k]))
                return [cps(x) for x in lx]
            if f == "quote":
                if "s" in c:
                    return cps(shlex.quote(txt(c["s"])))

                class Obj:
                    def __bool__(self):
                        if "raise" in c:
                            raise ValueError("boom")
                        return c["truth"]
                return cps(shlex.quote(Obj()))
            class Obj:
                def __init__(self, d):
                    self.d = d

                def __bool__(self):
                    if "raise" in self.d:
                        raise ValueError("boom")
                    return self.d["truth"]

            def items():
                for a in c["args"]:
                    yield txt(a) if isinstance(a, list) else Obj(a)
                if c.get("stop"):
                    raise ValueError("iterfail")
            return cps(shlex.join(items()))
        return common.py_result(body)


@area("textwrap", 5)
class TextwrapArea:
    CHUNKS = ["a", "bb", "ccc", "dddd", "eeeeeeee", "aaaaaaaaaaaaaaaaaa", " ", "  ", "\t", "\u00a0", "-", "--", "ab-", "a-b-c", "--a", "a--b-cc-dd-eee",
              "", "\u3000", "\xe9\xe9", ".", "x y", "-----"]

    @classmethod
    def gen_chunks0(cls, r):
        c = {"mod": "textlibs", "fn": "textwrap.chunks", "chunks": [cps(r.choice(cls.CHUNKS)) for _ in range(r.randint(0, 12))],
             "width": r.choice([-1, 0, 1, 2, 3, 4, 5, 6, 8, 10, 20]), "initial": cps(r.choice(["", "", "", ">", "> ", "    ", "      "])),
             "subsequent": cps(r.choice(["", "", "", "  ", ">>>", "       "])), "drop": r.random() < 0.7, "blw": r.random() < 0.7,
             "boh": r.random() < 0.7, "ph": cps(r.choice([" [...]", "...", " ", "", "   x"]))}
        if r.random() < 0.4:
            c["max"] = r.choice([-1, 0, 1, 2, 3, 5])
        return c

    PIECES = ["a", "bb", "goof", "ball", "goof-ball", "ab-cd-ef", "a-b-c", "x-", "-y", "--", "---", "a--b", "ab--", "--cd", "foo.",
              "Bar", "e.g.", 'end!"', "why?'", "ok.", "A.", "1.", "\u00e9t\u00e9", "\u00b2-\u00b2", "1-2", "_-_", "can't", "x&y",
              "\u2014", "aaaaaaaaaaaaa", "hyphen-ated-word", "ab-c", "a.--b", "?--x", "!--1"]
    SPACES = [" ", "  ", "\t", "\n", "\r", "\r\n", "\x0b", "\x0c", "\u00a0", "\u2009", "\u3000", " \t ", "\x1c", "\x85",
              "\u2028", "\n\n", "\t\t"]
    EXH = "a1-  .!'\"_\u00e9\u00b2\t"

    LONGW = ["alpha", "be", "gamma-delta", "x", "word", "seventy", "eighty", "a.", "Done!", "--", "tab\tbed"]

    @classmethod
    def text(cls, r):
        k = r.random()
        if k < 0.1:
            # long enough that the default width (70) shows
            return " ".join(r.choice(cls.LONGW) for _ in range(r.randint(10, 40)))
        if k < 0.3:
            return "".join(r.choice(cls.EXH) for _ in range(r.randint(0, 9)))
        out = []
        for _ in range(r.randint(0, 10)):
            out.append(r.choice(cls.PIECES) if r.random() < 0.6 else r.choice(cls.SPACES))
        return "".join(out)

    @classmethod
    def kws(cls, r, width=True):
        kw = []
        if width and r.random() < 0.9:
            kw.append(["width", r.choice([-1, 0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 20, 70])])
        opts = [("initial_indent", lambda: cps(r.choice(["", "", "> ", "    ", "\t", "x" * 9]))),
                ("subsequent_indent", lambda: cps(r.choice(["", "", "  ", ">>>", "x" * 9]))),
                ("expand_tabs", lambda: r.random() < 0.7), ("replace_whitespace", lambda: r.random() < 0.7),
                ("fix_sentence_endings", lambda: r.random() < 0.5), ("break_long_words", lambda: r.random() < 0.7),
                ("drop_whitespace", lambda: r.random() < 0.7),
                ("break_on_hyphens", lambda: r.choice([{"t": True, "is": True}, {"t": False, "is": False}, {"t": True, "is": False}])),
                ("tabsize", lambda: r.choice([-2, 0, 1, 2, 3, 4, 8, 100, 2**31, -2**31, -2**31 - 1])),
                ("max_lines", lambda: r.choice([None, -1, 0, 1, 2, 3])),
                ("placeholder", lambda: cps(r.choice([" [...]", "...", " ", "", "   x", "\t~"])))]
        for name, f in opts:
            if r.random() < 0.35:
                kw.append([name, f()])
        if r.random() < 0.03:
            kw.append([r.choice(["widht", "foo", "bad key", "maxlines", "self", "text"]), 1])
        r.shuffle(kw)
        return kw

    BAD_KEYS = ["self", "self", "foo", "widht", "text", "bad key", "maxlines", "Width", "tab_size"]

    @classmethod
    def gen_init(cls, r):
        """TextWrapper(*pos, **kws): self= and unknown keys anywhere in the dict, keywords that rebind a
        positional argument, too many positional arguments, keyword-only arguments counted."""
        kw = cls.kws(r)
        for name in set(r.sample(cls.BAD_KEYS, r.choice([0, 1, 1, 1, 2, 3]))):
            kw.insert(r.randint(0, len(kw)), [name, r.choice([1, 0, None])])
        pos = cls.pos(r) if r.random() < 0.5 else []
        if pos and r.random() < 0.3:
            kw = [x for x in kw if x[0] not in cls.PARAMS[:len(pos)]]
        return {"mod": "textlibs", "fn": "textwrap.init", "kws": kw, "pos": pos}

    @classmethod
    def gen(cls, r):
        if r.random() < 0.08:
            return cls.gen_init(r)
        k = r.random()
        if k < 0.15:
            return cls.gen_chunks(r)
        if k < 0.6:
            op = r.choice(["munge", "split", "split", "split_chunks", "fix", "wrap", "wrap", "fill"])
            c = {"mod": "textlibs", "fn": "textwrap.tw", "op": op, "kws": cls.kws(r), "text": cps(cls.text(r))}
            if r.random() < 0.3:
                c["pos"] = cls.pos(r)
                if r.random() < 0.6:
                    # mostly keywords that do not collide, so the positional values are seen
                    names = cls.PARAMS[:len(c["pos"])]
                    c["kws"] = [x for x in c["kws"] if x[0] not in names]
            if op == "fix":
                c["chunks"] = [cps(r.choice(cls.PIECES + [" ", " ", "  ", "a.", "b!", 'c."', "x?'", "Q.", "\t"])) for _ in range(r.randint(0, 8))]
            return c
        if k < 0.65:
            return cls.gen_hlw(r)
        if k < 0.8:
            op = r.choice(["wrap", "fill", "shorten"])
            kw = [x for x in cls.kws(r, width=op != "shorten" and r.random() < 0.3)
                  if not (op == "shorten" and x[0] == "max_lines" and r.random() < 0.8)]
            text = cps(cls.text(r))
            w = r.choice([-1, 0, 1, 2, 3, 5, 6, 8, 11, 12, 20, 70, 80])
            if op == "shorten":
                pos = [{"s": text}, {"i": w}]
            else:
                k2 = r.random()
                pos = [{"s": text}] + ([] if k2 < 0.35 else [{"i": w}] if k2 < 0.95 else [{"i": w}, {"s": cps("> ")}])
            if r.random() < 0.25:
                pos, kw = cls.rebind(r, pos, kw, w)
            return {"mod": "textlibs", "fn": "textwrap.mod", "op": op, "kws": kw, "pos": pos}
        if k < 0.9:
            c = {"mod": "textlibs", "fn": "textwrap.dedent"}
            if r.random() < 0.08:
                q = r.choice(["bytes", "NoneType", "Odd"])
                e = {"bytes": "TypeError", "NoneType": "AttributeError"}.get(q) or r.choice(list(cls.EXCS))
                c["other"] = {"q": q, "e": e, "mro": [x.__name__ for x in cls.EXCS[e].__mro__]}
            else:
                ls = [r.choice(["", " ", "  ", "\t", " \t", "\t ", "    ", "\x0c", "\u00a0"]) + r.choice(["", "a", "b", "  x", "\u00a0", "\x0c"])
                      for _ in range(r.randint(0, 5))]
                c["text"] = cps("\n".join(ls) + r.choice(["", "\n", "\r"]))
            if r.random() < 0.2:
                # the call's binding: "T" is the argument above, 1 an int
                bpos = ["T"] if r.random() < 0.6 else []
                bkws = []
                if not bpos and r.random() < 0.7:
                    bkws.append(["text", "T"])
                if r.random() < 0.3:
                    bpos += [1] * r.randint(1, 2)
                if r.random() < 0.3:
                    n = r.choice(["foo", "txt", "text"])
                    if n not in [x[0] for x in bkws]:
                        bkws.append([n, 1])
                r.shuffle(bkws)
                c["bind"] = {"pos": bpos, "kws": bkws}
            return c
        outs = [{"raise": 1} if r.random() < 0.1 else r.random() < 0.5 for _ in range(r.randint(0, 8))]
        t = "".join(r.choice(["a", " ", "\n", "\r\n", "\r", "\x0b", "\x0c", "\x1c", "\x85", "\u2028", "  \n", "\t"])
                    for _ in range(r.randint(0, 8)))
        c = {"mod": "textlibs", "fn": "textwrap.indent", "text": cps(t), "prefix": cps(r.choice(["", "> ", "\t"])),
             "pred": r.choice(["none", "strip", "seq"]), "outs": outs}
        if r.random() < 0.25:
            # the call's binding: "T", "P", "Q" are text, prefix and predicate, 4 an int
            full, names = ["T", "P", "Q"], ["text", "prefix", "predicate"]
            npos = r.choice([0, 1, 2, 2, 3])
            bpos = full[:npos]
            bkws = [[n, t] for t, n in zip(full[npos:], names[npos:]) if r.random() < 0.7]
            if npos == 3 and r.random() < 0.4:
                bpos.append(4)
            if r.random() < 0.3:
                i = r.randrange(3)
                if names[i] not in [x[0] for x in bkws]:
                    bkws.append([names[i], full[i]])
            if r.random() < 0.2:
                bkws.append([r.choice(["bogus", "prefx"]), 4])
            r.shuffle(bkws)
            c["bind"] = {"pos": bpos, "kws": bkws}
        return c

    @classmethod
    def rebind(cls, r, pos, kw, w):
        """Pass text and width by keyword, drop or add positional arguments, or repeat width."""
        names = [x[0] for x in kw]
        v = r.random()
        if v < 0.4:
            text = pos[0]["s"]
            wv = pos[1] if len(pos) > 1 else None
            if r.random() < 0.8:
                pos = []
                kw = [x for x in kw if x[0] != "text"]
                if wv is not None and "i" in wv and "width" not in names and r.random() < 0.7:
                    kw.insert(r.randint(0, len(kw)), ["width", wv["i"]])
            if "text" not in [x[0] for x in kw] and r.random() < 0.85:
                kw.insert(r.randint(0, len(kw)), ["text", text])
        elif v < 0.6:
            pos = pos[:r.randint(0, len(pos) - 1)]
            if not pos:
                kw = [x for x in kw if x[0] != "text"]
        elif v < 0.8:
            pos = pos[:1] + [{"i": w}] + pos[2:]
            pos = pos + [r.choice([{"i": 3}, {"s": cps("x")}]) for _ in range(r.randint(1, 2))]
        elif "width" not in names:
            kw.insert(r.randint(0, len(kw)), ["width", r.choice([3, 8])])
        return pos, kw

    PARAMS = ["width", "initial_indent", "subsequent_indent", "expand_tabs", "replace_whitespace",
              "fix_sentence_endings", "break_long_words", "drop_whitespace", "break_on_hyphens", "tabsize"]

    class TESub(TypeError):
        pass

    class AESub(AttributeError):
        pass

    class Both(KeyError, TypeError):
        pass

    EXCS = {"TypeError": TypeError, "AttributeError": AttributeError, "ValueError": ValueError,
            "LookupError": LookupError, "TESub": TESub, "AESub": AESub, "Both": Both, "UnicodeError": UnicodeError}

    @classmethod
    def pos(cls, r):
        n = r.choice([1, 1, 2, 3, 4, 6, 9, 10, 10, 11, 12])
        out = []
        for i in range(n):
            if i in (0, 9):
                out.append({"i": r.choice([-1, 0, 1, 3, 5, 8, 12, 70])})
            elif i in (1, 2):
                out.append({"s": cps(r.choice(["", "* ", "  ", ">>"]))})
            else:
                v = r.choice([True, False, 0, 1, 2, "", "x"])
                out.append({"f": {"t": v, "is": v}} if isinstance(v, bool) else {"i": v} if isinstance(v, int) else {"s": cps(v)})
        return out

    @staticmethod
    def posobj(pos):
        return [p["i"] if "i" in p else txt(p["s"]) if "s" in p else p["f"]["is"] for p in pos]

    HLW = ["goof-ball-xy", "--abc", "a-b", "----", "x--y-z", "abcdefgh", "-a-", "", "ab-", "a-", "-", "\u00e9-\u00e9\u00e9"]

    @classmethod
    def gen_hlw(cls, r):
        return {"mod": "textlibs", "fn": "textwrap.hlw",
                "rc": [cps(r.choice(cls.HLW)) for _ in range(r.choice([0, 0, 1, 1, 1, 2, 3]))],
                "cur": [cps(r.choice(["ab", " ", "x-"])) for _ in range(r.choice([0, 0, 1, 2]))],
                "n": r.choice([0, 0, 1, 2, 3, 5, 9]), "width": r.choice([-1, 0, 1, 2, 3, 4, 5, 6, 8, 12]),
                "blw": r.random() < 0.7, "boh": r.random() < 0.7}

    @staticmethod
    def kwobj(kws):
        d = {}
        for n, v in kws:
            if n in ("initial_indent", "subsequent_indent", "placeholder") or (n == "text" and isinstance(v, list)):
                v = txt(v)
            elif n == "break_on_hyphens":
                v = True if v["is"] else (1 if v["t"] else 0)
            d[n] = v
        return d

    @classmethod
    def run(cls, c):
        if c["fn"] == "textwrap.chunks":
            return cls.run_chunks(c)
        import textwrap
        fn = c["fn"]
        if fn == "textwrap.init":
            def init():
                w = textwrap.TextWrapper(*cls.posobj(c["pos"]), **cls.kwobj(c["kws"]))
                return [w.width, cps(w.initial_indent), cps(w.subsequent_indent), bool(w.expand_tabs),
                        bool(w.replace_whitespace), bool(w.fix_sentence_endings), bool(w.break_long_words),
                        bool(w.drop_whitespace), bool(w.break_on_hyphens), w.break_on_hyphens is True, w.tabsize,
                        w.max_lines, cps(w.placeholder)]
            return common.py_result(init)
        if fn == "textwrap.dedent":
            if "other" in c:
                o = c["other"]
                exc = cls.EXCS[o["e"]]

                def split(self, sep):
                    raise exc("boom")
                obj = type(o["q"], (), {"split": split})() if o["q"] == "Odd" else (b"a" if o["q"] == "bytes" else None)
            else:
                obj = txt(c["text"])
            if "bind" in c:
                tok = lambda t: obj if t == "T" else t
                bp = [tok(t) for t in c["bind"]["pos"]]
                bk = {n: tok(t) for n, t in c["bind"]["kws"]}
                return common.py_result(lambda: cps(textwrap.dedent(*bp, **bk)))
            if "other" in c:
                return common.py_result(lambda: textwrap.dedent(obj))
            return common.py_result(lambda: cps(textwrap.dedent(obj)))
        if fn == "textwrap.hlw":
            def hl():
                w = textwrap.TextWrapper(width=c["width"], break_long_words=c["blw"], break_on_hyphens=c["boh"])
                rc = [txt(x) for x in reversed(c["rc"])]
                cur = [txt(x) for x in c["cur"]]
                assert w._handle_long_word(rc, cur, c["n"], c["width"]) is None
                return [[cps(x) for x in reversed(rc)], [cps(x) for x in cur]]
            return common.py_result(hl)
        if fn == "textwrap.indent":
            outs = c["outs"]
            n = [0]
            if c["pred"] == "none":
                pred = None
            elif c["pred"] == "strip":
                def pred(line):
                    return line.strip()
            else:
                def pred(line):
                    i = n[0]
                    n[0] += 1
                    o = outs[i] if i < len(outs) else True
                    if isinstance(o, dict):
                        raise ValueError("boom")
                    return o
            if "bind" in c:
                vals = {"T": txt(c["text"]), "P": txt(c["prefix"]), "Q": pred}
                tok = lambda t: vals.get(t, t)
                bp = [tok(t) for t in c["bind"]["pos"]]
                bk = {n: tok(t) for n, t in c["bind"]["kws"]}
                return common.py_result(lambda: cps(textwrap.indent(*bp, **bk)))
            return common.py_result(lambda: cps(textwrap.indent(txt(c["text"]), txt(c["prefix"]), pred)))
        # Only a pass through _handle_long_word can leave the chunks as they were, so counting those
        # calls is an exact hang test.
        if "text" in c:
            tlen = len(c["text"])
        else:
            tlen = max([len(p["s"]) for p in c["pos"] if "s" in p] +
                       [len(v) for n, v in c["kws"] if n == "text" and isinstance(v, list)] + [0])
        calls = [10 * (tlen * 8 + 100) + 100]
        orig = textwrap.TextWrapper._handle_long_word

        class Hang(BaseException):
            pass

        def hlw(self, *a):
            calls[0] -= 1
            if calls[0] < 0:
                raise Hang
            return orig(self, *a)
        kw = cls.kwobj(c["kws"])
        text = txt(c["text"]) if "text" in c else None
        enc = lambda r: [cps(x) for x in r] if isinstance(r, list) else cps(r)

        def body():
            if fn == "textwrap.mod":
                f = {"wrap": textwrap.wrap, "fill": textwrap.fill, "shorten": textwrap.shorten}[c["op"]]
                return enc(f(*cls.posobj(c["pos"]), **kw))
            w = textwrap.TextWrapper(*cls.posobj(c.get("pos", [])), **kw)
            op = c["op"]
            if op == "munge":
                return cps(w._munge_whitespace(text))
            if op == "split":
                return enc(w._split(text))
            if op == "split_chunks":
                return enc(w._split_chunks(text))
            if op == "fix":
                ch = [txt(x) for x in c["chunks"]]
                w._fix_sentence_endings(ch)
                return enc(ch)
            return enc(getattr(w, op)(text))
        textwrap.TextWrapper._handle_long_word = hlw
        try:
            r = common.py_result(body)
        except Hang:
            r = {"ok": "hang"}
        finally:
            textwrap.TextWrapper._handle_long_word = orig
        return r

    @classmethod
    def gen_chunks(cls, r):
        return cls.gen_chunks0(r)

    @classmethod
    def run_chunks(cls, c):
        import textwrap

        def body():
            kw = dict(width=c["width"], initial_indent=txt(c["initial"]), subsequent_indent=txt(c["subsequent"]),
                      drop_whitespace=c["drop"], break_long_words=c["blw"], break_on_hyphens=c["boh"], placeholder=txt(c["ph"]),
                      max_lines=c.get("max"))
            chunks = [txt(x) for x in c["chunks"]]
            # Only a pass through _handle_long_word can leave the chunks as they were, so counting
            # those calls is an exact hang test. The bound is far above any terminating run.
            calls = [10 * (sum(map(len, chunks)) + len(chunks)) + 100]

            class Hang(Exception):
                pass

            class W(textwrap.TextWrapper):
                def _handle_long_word(self, *a):
                    calls[0] -= 1
                    if calls[0] < 0:
                        raise Hang
                    return super()._handle_long_word(*a)
            try:
                return [cps(x) for x in W(**kw)._wrap_chunks(chunks)]
            except Hang:
                return "hang"
        return common.py_result(body)


class QuopriAny:
    """`quopri.any`: a function of Lib/quopri.py on scripted objects (QuopriTape.lean), with binascii and without. Object 1 is
    `input` and object 2 `output`."""
    BY = [32, 9, 13, 10, 61, 46, 95, 97, 65, 48, 57, 70, 71, 102, 103, 0, 255, 126, 127]
    CLAIM = {"str": str, "bytearray": bytearray, "bytes": bytes}

    @classmethod
    def piece(cls, r, n=None):
        n = r.choice([0, 1, 1, 1, 2, 3, 5]) if n is None else n
        return {"b": [r.choice(cls.BY) for _ in range(n)]}

    @classmethod
    def odd(cls, r):
        return r.choice([None, True, False, 7, 0, 300, -1, {"s": []}, {"s": [97, 10]}, {"s": [61, 52]}, {"s": [233]}] +
                        [{"o": r.randrange(3, 7)} for _ in range(9)])

    @classmethod
    def script(cls, r, claim):
        flag = lambda: r.choice([True, False, True, False, 0, 1, None, {"b": []}, {"b": [1]}, {"o": r.randrange(3, 7)}])
        item = lambda: cls.odd(r) if r.random() < 0.35 else cls.piece(r, r.choice([0, 1, 1, 1, 1, 1, 2]))
        vals = {"getitem": item, "eq": flag, "ne": flag, "ge": flag, "le": flag, "bool": lambda: r.random() < 0.6,
                "len": lambda: r.choice([0, 1, 1, 1, 1, 2, 3, 4, 6]), "buf": lambda: None,
                "index": lambda: r.choice(cls.BY + [256, -1, 2**63, 2**64]), "iter": lambda: {"o": r.choice(cls.scripted)},
                "next": lambda: cls.odd(r) if r.random() < 0.3 else r.choice(cls.BY),
                "radd": lambda: cls.odd(r) if r.random() < 0.5 else cls.piece(r),
                "add": lambda: cls.odd(r) if r.random() < 0.5 else cls.piece(r),
                "read": item, "readline": item, "attr": lambda: None, "write": lambda: r.choice([None, 5])}
        out = []
        for op, f in vals.items():
            l = []
            for _ in range(r.choice([1, 1, 2, 3, 4])):
                a = {"v": f()}
                if r.random() < 0.04:
                    a = {"x": [r.choice(["ValueError", "TypeError", "OSError", "SubTypeError"]), "boom"]}
                if r.random() < 0.08:
                    a["poke"] = [r.randrange(3, 7), r.randrange(4), r.choice(cls.BY)]
                l.append(a)
            if op == "next":
                l.append({"x": ["StopIteration", ""]})
            out.append([op, l])
        return out

    @classmethod
    def obj(cls, r, claim=None):
        claim = claim or r.choice(["real", "bytes", "bytes", "str"])
        return {"array": False, "name": list(map(ord, r.choice(["S", "Odd"]))), "claim": claim, "hasBuf": r.random() < 0.8,
                "fmt": [66], "ndim": 1, "mem": cls.piece(r)["b"], "script": cls.script(r, claim)}

    @classmethod
    def file(cls, r):
        o = cls.obj(r, "real")
        data = QuopriArea.data(r)
        lines = QuopriArea.nlsplit(data)
        def out(b):
            x = r.random()
            if x < 0.04:
                return {"x": [r.choice(["ValueError", "OSError", "TypeError"]), "boom"]}
            return {"v": cls.odd(r) if x < 0.2 else {"b": list(b)}}
        o["script"] = [s for s in o["script"] if s[0] not in ("read", "readline", "write", "attr")] + [
            ["read", [out(data)]], ["readline", [out(l) for l in lines] + [{"v": r.choice([{"b": []}, {"b": []}, None, 0, False, {"s": []}])}]],
            ["attr", [{"v": None} if r.random() < 0.95 else {"x": ["AttributeError", "write"]} for _ in range(3)]],
            ["write", [{"v": r.choice([None, 3])} if r.random() < 0.9 else {"x": ["OSError", "full"]} for _ in range(3)]]]
        return o

    @classmethod
    def gen(cls, r):
        name = r.choice(["needsquoting", "quote", "ishex", "unhex", "encodestring", "decodestring"] + ["encode", "decode"] * 4)
        kinds = [r.random() < 0.75 for _ in range(4)]
        kinds[0] = True
        cls.scripted = [i + 3 for i, k in enumerate(kinds) if k]
        objs = [cls.obj(r, "real"), cls.file(r), cls.file(r)]
        helper = name in ("needsquoting", "quote", "ishex", "unhex")
        for k in kinds:
            objs.append(cls.obj(r, "bytes" if helper and r.random() < 0.8 else None) if k else B64Eff.array(cls.piece(r)["b"]))
        flag = lambda: r.choice([True, False, True, False, None, 0, 1, {"s": [97]}, {"b": []}] + [{"o": r.randrange(3, 7)}] * 3)
        some = lambda: {"o": r.choice(cls.scripted)} if r.random() < 0.4 else cls.odd(r) if r.random() < 0.4 else cls.piece(r)
        opt = lambda: "-" if r.random() < 0.25 else flag()
        data = lambda: cls.odd(r) if r.random() < 0.4 else {"b": list(QuopriArea.data(r))}
        args = {"needsquoting": lambda: [some(), flag(), flag()], "quote": lambda: [some()], "ishex": lambda: [some()],
                "unhex": lambda: [{"b": [r.choice(list(b"0459afAFgG/:")) for _ in range(r.randint(0, 20))]} if r.random() < 0.4 else some()],
                "encodestring": lambda: [data(), opt(), opt()], "decodestring": lambda: [data(), opt()],
                "encode": lambda: [flag(), opt()], "decode": lambda: [opt()]}[name]()
        return {"mod": "textlibs", "fn": "quopri.any", "name": name, "args": args, "objs": objs,
                "accel": r.random() < 0.3}

    @classmethod
    def run(cls, c):
        import quopri
        log, objs, meta = [], [], c["objs"]

        def dec(v):
            if isinstance(v, dict):
                return "".join(map(chr, v["s"])) if "s" in v else bytes(v["b"]) if "b" in v else objs[v["o"]]
            return v

        def show(v):
            if type(v) is bytearray:
                return "a[" + ",".join(map(str, v)) + "]"
            if hasattr(type(v), "_num"):
                return f"o{type(v)._num}"
            return B64Eff.show(v)

        def act(i, op, args=""):
            log.append(f"{op}{i}({args})")
            q = scripts[i][op]
            a = q.pop(0) if len(q) > 1 else q[0]
            if "poke" in a:
                o, k, b = a["poke"]
                if k < len(mems[o]):
                    mems[o][k] = b
            if "x" in a:
                raise {"StopIteration": StopIteration, "AttributeError": AttributeError, **B64Eff.EXC}[a["x"][0]](*a["x"][1:])
            return dec(a["v"])

        def make(i, m):
            mem = mems[i]
            if m["array"]:
                return mem
            d = {"_num": i}

            def meth(name, op, sh=lambda *a: ""):
                d[name] = lambda self, *a: act(i, op, sh(*a))
            nums = lambda b: "[" + ",".join(map(str, b)) + "]"
            for op in ("eq", "ne", "ge", "le"):
                meth(f"__{op}__", op, nums)
            for op in ("bool", "len", "index", "iter", "next"):
                meth(f"__{op}__", op)
            meth("__getitem__", "getitem", lambda s: f"{s.start}:{s.stop}")
            meth("__radd__", "radd", show)
            meth("__add__", "add", show)
            meth("read", "read")
            meth("readline", "readline")

            def attr(self):
                act(i, "attr", "write")
                return lambda b: act(i, "write", show(b))
            d["write"] = property(attr)
            if m["hasBuf"]:
                def buffer(self, flags):
                    act(i, "buf", "full" if flags & 4 else "simple")
                    return memoryview(mem)
                d["__buffer__"] = buffer
            if m["claim"] != "real":
                d["__class__"] = property(lambda self: cls.CLAIM[m["claim"]])
            return type("".join(map(chr, m["name"])), (), d)()

        mems = [bytearray(m["mem"]) for m in meta]
        scripts = [{k: list(v) for k, v in m["script"]} for m in meta]
        objs.extend(make(i, m) for i, m in enumerate(meta))
        name = c["name"]
        args = [dec(v) if v != "-" else v for v in c["args"]]
        if name in ("encode", "decode"):
            args = objs[1:3] + args
        kw = {}
        while args and type(args[-1]) is str and args[-1] == "-":
            args.pop()
        if any(type(a) is str and a == "-" for a in args):
            kw = {"header": args.pop()}
            args = args[:1]

        def body():
            v = getattr(quopri, name)(*args, **kw)
            return show(v) if name in ("needsquoting", "ishex") else v if name == "unhex" or v is None else list(v)
        saved = quopri.a2b_qp, quopri.b2a_qp
        if not c["accel"]:
            quopri.a2b_qp = quopri.b2a_qp = None
        try:
            res = common.py_result(body)
        finally:
            quopri.a2b_qp, quopri.b2a_qp = saved
        return {"ok": {"r": res, "log": log, "mem": [list(m) for m in mems]}}


@area("quopri", 4)
class QuopriArea:
    A = [b" ", b"\t", b"\r", b"\n", b"=", b".", b"_", b"a", b"\x00", b"\xff", b"\r\n", b"=\n", b"=41", b"=4", b"=g", b"~", b"\x7f", b"=ab", b"=AB", b"= \n"]

    @classmethod
    def data(cls, r):
        k = r.random()
        if k < 0.25:
            return b"a" * r.choice([1, 70, 73, 74, 75, 76, 77, 78, 150, 151, 152, 153]) + b"".join(r.choice(cls.A) for _ in range(r.randint(0, 3)))
        if k < 0.4:
            return bytes(r.randrange(256) for _ in range(r.randint(0, 100)))
        return b"".join(r.choice(cls.A) for _ in range(r.randint(0, 12)))

    @classmethod
    def gen(cls, r):
        if os.environ.get("QUOPRI_ANY") == "1" or r.random() < 0.5:
            return QuopriAny.gen(r)
        fn = r.choice(["encodestring", "decodestring", "py_encodestring", "py_decodestring", "encode_c", "decode_c", "encode_py", "decode_py",
                       "helpers", "law_encode_py", "law_decode_py", "law_encodestring", "law_decodestring"])
        c = {"mod": "textlibs", "fn": "quopri." + fn, "q": r.random() < 0.5, "h": r.random() < 0.5}
        d = cls.data(r)
        boom = {"raise": ["ValueError", "boom"]}
        if fn == "helpers":
            c["c"] = r.randrange(256)
        elif fn.endswith("string"):
            c["d"] = list(d)
        elif fn.endswith("_c"):
            c["rd"] = boom if r.random() < 0.15 else list(d)
            c["writes"] = [r.choice([None, None, {"raise": ["OSError", "boom"]}]) for _ in range(r.choice([0, 0, 1]))]
        else:
            lines = [list(x) for x in d.splitlines(True) if b"\r" not in x[:-1]] if r.random() < 0.5 else [list(x) for x in cls.nlsplit(d)]
            if r.random() < 0.2:
                lines.insert(r.randint(0, len(lines)), boom)
            if r.random() < 0.1:
                lines.insert(r.randint(0, len(lines)), [])
            c["lines"] = lines
            c["writes"] = [r.choice([None, None, {"raise": ["OSError", "boom"]}]) for _ in range(r.choice([0, 0, 1, 2, 3]))]
        return c

    @staticmethod
    def nlsplit(d):
        return [x for x in __import__("re").findall(b"[^\n]*\n|[^\n]+", d)]

    @classmethod
    def run(cls, c):
        import quopri
        fn = c["fn"].split(".")[1]
        if fn == "any":
            return QuopriAny.run(c)
        fn = {"law_encodestring": "py_encodestring", "law_decodestring": "py_decodestring"}.get(fn, fn.removeprefix("law_"))

        class F:
            def __init__(self):
                self.written, self.i, self.w = [], 0, list(c.get("writes", []))

            def read(self):
                if isinstance(c["rd"], dict):
                    raise ValueError("boom")
                return bytes(c["rd"])

            def readline(self):
                if self.i >= len(c["lines"]):
                    return b""
                x = c["lines"][self.i]
                self.i += 1
                if isinstance(x, dict):
                    raise ValueError("boom")
                return bytes(x)

            def write(self, b):
                self.written.append(list(b))
                if self.w:
                    if self.w.pop(0) is not None:
                        raise OSError("boom")

        def body():
            saved = quopri.a2b_qp, quopri.b2a_qp
            if fn.endswith("_py") or fn.startswith("py_"):
                quopri.a2b_qp = quopri.b2a_qp = None
            try:
                if fn == "helpers":
                    b = bytes([c["c"]])
                    x = quopri.ishex(b)
                    return [1 if quopri.needsquoting(b, c["q"], c["h"]) else 0, 1 if x else 0] + list(quopri.quote(b)) + \
                        ([quopri.unhex(b + b)] if x else [])
                if fn in ("encodestring", "py_encodestring"):
                    return list(quopri.encodestring(bytes(c["d"]), c["q"], c["h"]))
                if fn in ("decodestring", "py_decodestring"):
                    return list(quopri.decodestring(bytes(c["d"]), c["h"]))
                f = F()
                try:
                    if fn.startswith("encode"):
                        quopri.encode(f, f, c["q"], c["h"])
                    else:
                        quopri.decode(f, f, c["h"])
                    res = {"ok": None}
                except Exception as e:
                    res = {"exc": type(e).__name__, "msg": str(e)}
                return {"written": f.written, "res": res}
            finally:
                quopri.a2b_qp, quopri.b2a_qp = saved
        return common.py_result(body)


@area("html", 4)
class HtmlArea:
    NAMES = ["amp", "amp;", "lt;", "gt", "quot;", "notin;", "notit;", "not", "no", "n", "nsubE;", "AElig", "AElig;", "AEligx", "CounterClockwiseContourIntegral;",
             "CounterClockwiseContourIntegra", "xx", "x;", ";", "a" * 31, "a" * 32, "a" * 33, "a" * 32 + ";", "amp" + "b" * 29 + ";", "amp" + "b" * 30 + ";"]
    NUMS = [0, 1, 8, 9, 10, 11, 12, 13, 14, 31, 32, 38, 60, 126, 127, 128, 129, 0x8d, 0x9b, 0x9f, 0xa0, 0xd7ff, 0xd800, 0xdfff, 0xe000, 0xfdcf, 0xfdd0, 0xfdef, 0xfdf0,
            0xfffd, 0xfffe, 0xffff, 0x10000, 0x1fffe, 0x10fffd, 0x10fffe, 0x10ffff, 0x110000, 2**32, 2**64, 10**40]

    @classmethod
    def piece(cls, r):
        k = r.random()
        if k < 0.3:
            return "&" + r.choice(cls.NAMES) + r.choice(["", "", ";", " ", "x", "&"])
        if k < 0.55:
            n = r.choice(cls.NUMS)
            return "&#" + str(n) + r.choice(["", ";", ";;", "x"])
        if k < 0.75:
            n = r.choice(cls.NUMS)
            return "&#" + r.choice("xX") + r.choice(["%x", "%X"]) % n + r.choice(["", ";", "g"])
        if k < 0.8:
            return "&#" + r.choice(["0", "1", "9"]) * r.choice([4299, 4300, 4301, 5000]) + r.choice(["", ";"])
        if k < 0.83:
            return "&#x" + r.choice(["0", "1", "f"]) * 5000
        return r.choice(["&", "&&", "&#", "&#;", "&#x", "&#x;", "&#X;", "&#xg", "& ", "&;", "<", ">", '"', "\'", "a", " ", "\t", "\n", "\f", "\u0660", "&\u0660;",
                         "\xe9", "&\xe9", "&#\u0661;", "\ud800", "#", ";"])

    @classmethod
    def gen(cls, r):
        fn = r.choice(["escape", "unescape", "unescape", "unescape"])
        c = {"mod": "textlibs", "fn": "html." + fn, "s": cps("".join(cls.piece(r) for _ in range(r.randint(0, 5))))}
        if fn == "escape":
            c["quote"] = r.random() < 0.5
        return c

    @classmethod
    def run(cls, c):
        import html

        def body():
            s = txt(c["s"])
            if c["fn"] == "html.escape":
                return cps(html.escape(s, c["quote"]))
            return cps(html.unescape(s))
        return common.py_result(body)



# Codecs for make_file (difflib): a search function answering the pfx-* names, mirrored by
# DifflibDiff.djlookOf. Each encoder/decoder may raise or return a wrong type.
HTML_PFX_CODECS = ["pfx-tag", "pfx-echo", "pfx-empty", "pfx-decerr", "pfx-ba", "pfx-other", "pfx-notpair",
                   "pfx-eraise", "pfx-dother", "pfx-dnot", "pfx-search", "pfx-nontext"]
_HTML_CODECS_DONE = []


def html_register_codecs():
    if _HTML_CODECS_DONE:
        return
    import codecs

    def draise(m, errors="strict"):
        raise ValueError("d")

    def eraise(t, errors="strict"):
        raise ValueError("e")

    table = {
        "pfx_tag": (lambda t, errors="strict": (b"A" if errors == "xmlcharrefreplace" else b"B", len(t)),
                    lambda m, errors="strict": (bytes(m).decode("latin-1") + "!", len(m))),
        "pfx_echo": (lambda t, errors="strict": (t.encode("utf-32-le", "surrogatepass"), len(t)),
                     lambda m, errors="strict": (bytes(m).decode("utf-32-le", "surrogatepass"), len(m))),
        "pfx_empty": (lambda t, errors="strict": (b"", len(t)), draise),
        "pfx_decerr": (lambda t, errors="strict": (b"A", len(t)), draise),
        "pfx_ba": (lambda t, errors="strict": (bytearray(b"A"), len(t)), lambda m, errors="strict": ("ok", 1)),
        "pfx_other": (lambda t, errors="strict": ("x", 1), lambda m, errors="strict": ("", 0)),
        "pfx_notpair": (lambda t, errors="strict": b"A", lambda m, errors="strict": ("", 0)),
        "pfx_eraise": (eraise, lambda m, errors="strict": ("", 0)),
        "pfx_dother": (lambda t, errors="strict": (b"A", 1), lambda m, errors="strict": (5, 1)),
        "pfx_dnot": (lambda t, errors="strict": (b"A", 1), lambda m, errors="strict": "x"),
    }

    def search(name):
        n = name.replace("-", "_").lower()
        if n == "pfx_search":
            raise ValueError("s")
        if n == "pfx_nontext":
            return codecs.CodecInfo(lambda t, e="strict": (b"", 0), lambda m, e="strict": ("", 0),
                                    name=n, _is_text_encoding=False)
        if n in table:
            e, d = table[n]
            return codecs.CodecInfo(e, d, name=n)
        return None
    codecs.register(search)
    _HTML_CODECS_DONE.append(True)


@area("difflib", 8)

class DifflibArea:
    @staticmethod
    def seq(r):
        k = r.random()
        if k < 0.1:
            # long enough for the popular test
            n = r.choice([199, 200, 201, 250, 300, 400])
            return [r.choice([1, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, r.randrange(300)]) for _ in range(n)]
        m = r.choice([2, 3, 4, 8])
        return [r.randrange(m) for _ in range(r.randint(0, 14))]

    @classmethod
    def gen_ops(cls, r, a, b, seq):
        ops = []
        for _ in range(r.randint(1, 6)):
            k = r.random()
            if k < 0.25:
                ops.append({"op": "opcodes"})
            elif k < 0.4:
                ops.append({"op": "blocks"})
            elif k < 0.55:
                ops.append({"op": "grouped", "n": r.choice([0, 1, 2, 3])})
            elif k < 0.7:
                ops.append({"op": r.choice(["ratio", "quick", "real"])})
            elif k < 0.87:
                la, lb = len(a), len(b)
                x = sorted([r.randint(0, la), r.randint(0, la)])
                y = sorted([r.randint(0, lb), r.randint(0, lb)])
                ops.append({"op": "longest", "alo": x[0], "ahi": x[1], "blo": y[0], "bhi": y[1]})
            elif k < 0.93:
                ops.append({"op": "seqs", "x": seq(), "y": seq(), "same": r.random() < 0.3, "same2": r.random() < 0.3})
            else:
                ops.append({"op": r.choice(["seq1", "seq2"]), "x": seq(), "same": r.random() < 0.3})
        return ops

    class Seq:
        """What the matcher uses of a sequence, and nothing else."""

        def __init__(self, l):
            self.l = list(l)

        def __len__(self):
            return len(self.l)

        def __iter__(self):
            return iter(self.l)

        def __getitem__(self, i):
            if i >= len(self.l):
                raise IndexError("no such place")
            return self.l[i]

    SEQS = {"list index out of range": list, "tuple index out of range": tuple, "deque index out of range": collections.deque,
            "no such place": Seq}

    @classmethod
    def gen_obj(cls, r):
        """Objects of a class of ours: equal objects that are not identical, hash collisions, a __hash__ (with ValueError,
        TypeError or a subclass of it) or __eq__ that raises, and the same object in several places; lists, sets and
        frozensets among them; sequences of several types."""
        kinds = r.choice(["lawful", "lawful", "collide", "hashraise", "hashraise", "eqraise", "unlawful", "nan"])
        n = r.randint(1, 8)
        elems = []
        for i in range(n):
            v = r.randrange(5)
            if kinds == "collide":
                h = r.choice([1, 2, 9])
            elif kinds == "unlawful":
                h = r.randrange(6)
            else:
                h = v % 3 + 1 if r.random() < 0.5 else v + 8
            if kinds != "unlawful":
                h = v + 8 if kinds != "collide" else h
            e = {"v": v, "h": h, "bad": []}
            elems.append(e)
        if kinds == "collide":
            for e in elems:
                e["h"] = e["v"] % 2 + 1
        if kinds == "hashraise":
            for _ in range(r.randint(1, 2)):
                elems[r.randrange(n)].update(h=None, k=r.choice(["V", "T", "T", "S", "list", "set", "setT", "setS", "setS", "setV"]))
            if r.random() < 0.5:
                elems[r.randrange(n)].update(h=None, k="fs")
        if kinds == "nan":  # equal to nothing, not to itself either
            for _ in range(r.randint(1, 3)):
                elems[r.randrange(n)]["nan"] = True
        if kinds == "eqraise":
            for _ in range(r.randint(1, 3)):
                e = elems[r.randrange(n)]
                e["bad"].append(r.randrange(n))
                if r.random() < 0.5:
                    e["h"] = 1
                    elems[r.randrange(n)]["h"] = 1

        def seq():
            return [r.randrange(n) for _ in range(r.randint(0, 9))]
        a, b = seq(), seq()
        if r.random() < 0.3:
            b = list(a)
        if r.random() < 0.05:
            b = [r.randrange(n) for _ in range(r.choice([199, 200, 201, 300]))]
        if kinds == "hashraise" and r.random() < 0.7:  # so that the failure comes in a later call, on a used matcher
            b = [i for i in b if elems[i]["h"] is not None or elems[i]["k"] == "fs"]
        ops = cls.gen_ops(r, a, b, seq)
        if kinds == "hashraise":
            x = seq()
            ops[r.randint(0, len(ops)):0] = [{"op": "seqs", "x": [r.choice([i, r.randrange(n)]) for i in x], "y": x, "same": False, "same2": False},
                                            {"op": "find", "alo": "-", "ahi": r.choice(["-", 1, 2]), "blo": "-", "bhi": "-"}]
        for _ in range(r.randint(0, 5)):
            hi = lambda l: r.choice(["-", None, r.randint(0, len(l)), len(l) + 1])
            ops.insert(r.randint(0, len(ops)), r.choice([
                {"op": "find", "alo": r.choice(["-", 0, 1]), "ahi": hi(a), "blo": r.choice(["-", 0, 1]), "bhi": hi(b)},
                {"op": "float", "f": r.choice(["ratio", "quick_ratio", "real_quick_ratio"])},
                {"op": "next", "n": r.choice(["-", 0, 1, 2]), "k": r.randint(0, 4)}, {"op": "caches"}]))
        ends = [r.choice(list(cls.SEQS)), r.choice(list(cls.SEQS))]
        held = [a, b]
        for o in ops:  # there is one empty tuple, so an empty one after an empty one is the same object
            for side, x, same in {"seqs": [(0, "x", "same"), (1, "y", "same2")], "seq1": [(0, "x", "same")],
                                  "seq2": [(1, "x", "same")]}.get(o["op"], []):
                if ends[side].startswith("tuple") and not o[x] and not held[side]:
                    o[same] = True
                if not o[same]:
                    held[side] = o[x]
        return {"mod": "textlibs", "fn": "difflib.obj", "elems": elems, "a": a, "b": b, "auto": r.random() < 0.6,
                "ends": ends,
                "hasjunk": r.random() < 0.3, "junk": [r.randrange(5) for _ in range(r.randint(0, 2))],
                "boom": [r.randrange(n)] if r.random() < 0.2 else [], "ops": ops}

    @classmethod
    def gen_gen(cls, r):
        """unified_diff, context_diff and _check_types on objects whose __bool__, __format__, __radd__, __repr__ and [0] log and
        may raise, one next() at a time (DifflibGenDiff.lean)."""
        cps = lambda t: [ord(ch) for ch in t]
        wild = r.random() < 0.5
        bad = lambda v: None if wild and r.random() < 0.06 else v
        objs = []

        def obj(text, isstr=True):
            ty = "S" if isstr else r.choice(["N", "N", "H"])
            objs.append({"s": cps(text) if isstr else None, "ty": ty, "b": bad(r.random() < 0.7 if wild else bool(text)),
                         "f": bad(cps(r.choice([text, "<f>"]) if wild else text)), "add": bad(cps(r.choice([text, "<r>"]) if wild else text)),
                         "r": bad(r.choice(["R", "R2", "'x'"])), "h": ty != "H"})
            return len(objs) - 1
        lines = [obj(t) for t in r.sample(["a\n", "b\n", "c\n", "d\n", "", "e", "a\n"], r.randint(1, 6))]
        if wild:
            lines += [obj("", False) for _ in range(r.randint(0, 2))]
        a = [r.choice(lines) for _ in range(r.randint(0, 14))]
        b = list(a)
        for _ in range(r.randint(0, 3)):
            i = r.randint(0, len(b))
            b[i:i + r.randint(0, 2)] = [r.choice(lines) for _ in range(r.randint(0, 2))]

        def lst(l):
            if wild and r.random() < 0.06:
                return obj(r.choice(["", "xy"]))
            return {"l": l, "b": bad(r.random() < 0.8 if wild else bool(l)),
                    "first": r.choice([None, r.choice(lines)]) if wild and r.random() < 0.08 else "-"}

        def arg(*ts):
            if r.random() < 0.3:
                return "-"
            return obj(r.choice(ts), not (wild and r.random() < 0.05))
        c = {"mod": "textlibs", "fn": "difflib.gen", "f": r.choice(["unified", "unified", "context", "context", "check"]), "a": lst(a), "b": lst(b),
             "ff": arg("", "x.py"), "tf": arg("", "y.py"), "fd": arg("", "2026"), "td": arg("", "2027"), "lt": arg("\n", "", "\r\n"),
             "n": r.choice(["-", 0, 1, 2, 3]), "color": "-" if r.random() < 0.4 else obj("c", r.random() < 0.5), "can": bad(r.random() < 0.6),
             "t1": [cps(t) for t in ("<h>", "<k>", "<c>", "<->", "<+>", "</>")], "t0": [cps(r.choice(["", "", t])) for t in "hkcrat"],
             "k": r.choice([0, 1, 2, 3, 8, 60]), "args": [obj("z", r.random() < 0.8) for _ in range(r.randint(0, 3))]}
        c["objs"] = objs
        return c

    @classmethod
    def run_gen(cls, c):
        import difflib
        import types
        log = []
        txt = lambda l: "".join(map(chr, l))

        def ask(what, v):
            log.append(what)
            if v is None:
                raise ValueError(what)
            return v

        class Base:
            def __bool__(self):
                return ask(f"bool {self.i}", self.d["b"])

            def __format__(self, spec):
                return txt(ask(f"format {self.i}", self.d["f"]))

            def __repr__(self):
                return ask(f"repr {self.i}", self.d["r"])

            def __radd__(self, p):
                return p + txt(ask(f"radd {self.i} {p}", self.d["add"]))

        class S(Base, str):
            pass

        class N(Base):
            pass

        class H(Base):
            __hash__ = None
            __qualname__ = "H"
        objs = []
        for i, d in enumerate(c["objs"]):
            o = S(txt(d["s"])) if d["ty"] == "S" else {"N": N, "H": H}[d["ty"]]()
            o.i, o.d = i, d
            objs.append(o)

        class L(list):
            def __bool__(self):
                return ask(f"bool {self.name}", self.d["b"])

            def __getitem__(self, k):
                if sys._getframe(1).f_code.co_name != "_check_types":
                    return list.__getitem__(self, k)
                f = self.d["first"]
                return list.__getitem__(self, [ask(f"item {self.name}", True), k][1]) if f == "-" else objs[ask(f"item {self.name}", f)]

        def lst(name):
            if isinstance(c[name], int):
                return objs[c[name]]
            l = L(objs[i] for i in c[name]["l"])
            l.name, l.d = name, c[name]
            return l

        def theme(force_color=False, force_no_color=False):
            log.append("theme true" if force_color else "theme false")
            assert force_color != force_no_color
            t = [txt(x) for x in c["t1" if force_color else "t0"]]
            return types.SimpleNamespace(difflib=types.SimpleNamespace(**dict(zip(["header", "hunk", "context", "removed", "added", "reset"], t))))
        exc = lambda e: ["exc", {"exc": type(e).__name__, "msg": str(e)}]

        def body():
            a, b = lst("a"), lst("b")
            if c["f"] == "check":
                try:
                    difflib._check_types(a, b, *[objs[i] for i in c["args"]])
                except Exception as e:
                    return [exc(e), list(log)]
                return [None, list(log)]
            kw = {k: objs[c[j]] for k, j in (("fromfile", "ff"), ("tofile", "tf"), ("fromfiledate", "fd"), ("tofiledate", "td"),
                                             ("lineterm", "lt")) if c[j] != "-"}
            if c["n"] != "-":
                kw["n"] = c["n"]
            if c["f"] == "unified" and c["color"] != "-":
                kw["color"] = objs[c["color"]]
            g = (difflib.unified_diff if c["f"] == "unified" else difflib.context_diff)(a, b, **kw)
            out = []
            for _ in range(c["k"]):
                try:
                    v = [ord(ch) for ch in next(g)]
                except StopIteration:
                    v = None
                except Exception as e:
                    v = exc(e)
                out.append([v, len(log)])
            return [out, list(log)]
        saved = difflib.can_colorize, difflib.get_theme
        difflib.can_colorize, difflib.get_theme = lambda: ask("can", c["can"]), theme
        try:
            return common.py_result(body)
        finally:
            difflib.can_colorize, difflib.get_theme = saved

    @classmethod
    def gen_differ(cls, r):
        """The methods of Differ, ndiff, restore and IS_LINE_JUNK on objects that log and raise (DifflibDifferDiff.lean)."""
        cps = lambda t: [ord(ch) for ch in t]
        f = r.choice(["dump", "plain", "helper", "qformat", "junk", "compare", "compare", "ndiff", "restore", "restore"])
        c = {"mod": "textlibs", "fn": "difflib.differ", "f": f, "k": r.choice([0, 1, 2, 3, 8, 40])}
        bad = lambda v: None if r.random() < 0.04 else v
        if f == "qformat":
            text = lambda chars: cps("".join(r.choice(chars) for _ in range(r.randint(0, 7))))
            return c | {"args": [text(" \t\n\u2003ab"), text(" \t\n\u2003ab"), text("  ^-+\t\n"), text("  ^-+\t")]}
        if f == "junk":
            t = cps(r.choice(["", " ", "#", " # \n", "##", "a", "\t\u2003#\n", "# a", "\x1f", "'#'"]))
            return c | {"line": r.choice([["str", t], ["str", t], ["bytes", t], ["int"], ["obj", bad(t)], ["obj", "bytes"], ["obj", "N" * 120]]),
                        "pat": r.choice(["-", "none", None, "None", 0, 1, "obj"])}
        if f == "restore":
            line = lambda: cps(r.choice(["- ", "+ ", "? ", "  ", " -", "-", "", " ", "--", "xy"]) + r.choice(["", "a\n", "- b"]))
            items = []
            for _ in range(r.randint(0, 6)):
                q = r.random()
                items.append(["str", line()] if q < 0.8 else r.choice([
                    ["bytes", cps("- a")], ["int"], ["raise"], ["obj", bad(line()[:2]), bad(line())], ["obj", "None", line()]]))
            return c | {"items": items, "iter": r.random() < 0.95, "repr": r.random() < 0.8,
                        "which": r.choice([1, 2, 1, 2, 0, 3, -1, "1", " 2 ", "x", 1.9, 2.5, 0.5, True, False, "+1",
                                           ["int", 1], ["int", 2], ["int", 7], ["KeyError"], ["ValueError"]])}
        lines = []
        for t in r.sample(["a", "b", "c", "d", "", "e", "a"], r.randint(1, 6)):
            lines.append({"s": cps(t), "str": bad(cps(r.choice([t, t, "<s>"]))), "h": r.random() < 0.98, "j": bad(r.random() < 0.2)})
        a = [r.randrange(len(lines)) for _ in range(r.randint(0, 9))]
        b = list(a)
        for _ in range(r.randint(0, 3)):
            i = r.randint(0, len(b))
            b[i:i + r.randint(0, 2)] = [r.randrange(len(lines)) for _ in range(r.randint(0, 2))]
        c |= {"lines": lines, "a": a, "b": b, "lj": r.choice(["-", None, "f"]), "cj": r.choice(["-", None, "f"]), "bad": r.random() < 0.05}
        if f == "ndiff" and r.random() < 0.02:
            c["b"] = [r.choice([0, 0, r.randrange(len(lines))]) for _ in range(205)]
        if f in ("dump", "plain", "helper"):
            c["tag"] = cps(r.choice(["-", "+", " ", "", "xy"]))
            for x in "ab":
                n = len(c[x])
                c[x + "r"] = [r.randint(0, n), r.randint(0, n + (r.random() < 0.15))]
        return c

    @classmethod
    def run_differ(cls, c):
        import difflib
        log = []
        txt = lambda l: "".join(map(chr, l))

        def ask(what, v, exc=ValueError):
            log.append(what)
            if v is None:
                raise exc(what)
            return v
        exc = lambda e: ["exc", {"exc": type(e).__name__, "msg": "" if isinstance(e, AssertionError) else str(e)}]
        f = c["f"]

        def drive(g):
            out = []
            for _ in range(c["k"]):
                try:
                    v = [ord(ch) for ch in next(g)]
                except StopIteration:
                    v = None
                except Exception as e:
                    v = exc(e)
                out.append([v, len(log)])
            return [out, list(log)]

        class S(str):
            def __str__(self):
                r = ask(f"str {self.i}", self.d["str"])
                return txt(r)

            def __eq__(self, o):
                return str.__eq__(self, o)

            def __hash__(self):
                if not self.d["h"]:
                    raise ValueError("hash")
                return 0

        class D(difflib.Differ):
            def _fancy_replace(self, a, alo, ahi, b, blo, bhi):
                log.append(f"fancy {alo} {ahi} {blo} {bhi}")
                cj = self.charjunk
                yield "none" if cj is None else "".join("01"[bool(cj(ch))] for ch in " \tx\n")
                if c["bad"]:
                    ask("fancy", None)
                yield "F"

        class Named:
            pass

        def other(name):
            return b"" if name == "bytes" else type(name, (), {})()

        def junk():
            kind = c["line"]
            if kind[0] == "obj":
                line = Named()
                line.strip = lambda: ask("strip", None if kind[1] is None else txt(kind[1]) if isinstance(kind[1], list) else other(kind[1]))
            else:
                line = {"str": lambda: txt(kind[1]), "bytes": lambda: txt(kind[1]).encode("utf-8"), "int": lambda: 5}[kind[0]]()
            p = c["pat"]
            pats = {"None": None, 0: 0, 1: 1, "obj": object()}
            args = [] if p == "-" else [None] if p == "none" else [
                lambda x: ask("pat", None) if p is None else [ask("pat", True), pats[p]][1]]
            try:
                r = difflib.IS_LINE_JUNK(line, *args)
                assert type(r) is bool
            except Exception as e:
                r = exc(e)
            return [r, list(log)]

        def restore():
            w = spec = c["which"]
            if isinstance(w, list):
                class W:
                    def __int__(self):
                        return ask("int", spec[1] if spec[0] == "int" else None, {"KeyError": KeyError}.get(spec[0], ValueError))

                    def __repr__(self):
                        return ask("repr", "R" if c["repr"] else None)
                w = W()

            class Obj:
                def __init__(self, d):
                    self.d = d

                def __getitem__(self, k):
                    assert k in (slice(None, 2), slice(2, None))
                    v = ask("cut" if k.start is None else "tail", self.d[1 if k.start is None else 2])
                    return None if v == "None" else txt(v)

            class It:
                def __iter__(self):
                    ask("iter", c["iter"] or None)
                    return gen()

            def gen():
                for d in c["items"]:
                    log.append("next")
                    if d[0] == "raise":
                        raise ValueError("next")
                    yield {"str": lambda: txt(d[1]), "bytes": lambda: txt(d[1]).encode(), "int": lambda: 5, "obj": lambda: Obj(d)}[d[0]]()
                log.append("next")
            return drive(difflib.restore(It(), w))

        def body():
            if f == "junk":
                return junk()
            if f == "restore":
                return restore()
            if f == "qformat":
                return drive(difflib.Differ()._qformat(*map(txt, c["args"])))
            lines = []
            for i, d in enumerate(c["lines"]):
                x = S(txt(d["s"]))
                x.i, x.d = i, d
                lines.append(x)
            a, b = [lines[i] for i in c["a"]], [lines[i] for i in c["b"]]
            lj = {"f": lambda x: ask(f"junk {x.i}", x.d["j"])}
            cj = {"f": lambda ch: ch == "x"}
            if f == "compare":
                return drive(D(lj.get(c["lj"]), cj.get(c["cj"])).compare(a, b))
            if f == "ndiff":
                kw = {k: m.get(c[j]) for k, j, m in (("linejunk", "lj", lj), ("charjunk", "cj", cj)) if c[j] != "-"}
                return drive(difflib.ndiff(a, b, **kw))
            d = difflib.Differ()
            if f == "dump":
                return drive(d._dump(txt(c["tag"]), a, *c["ar"]))
            return drive((d._plain_replace if f == "plain" else d._fancy_helper)(a, *c["ar"], b, *c["br"]))
        saved = difflib.Differ
        try:
            if f == "ndiff":
                difflib.Differ = D
            return common.py_result(body)
        finally:
            difflib.Differ = saved

    @classmethod
    def gen_fancy(cls, r):
        """_fancy_replace, compare and ndiff on str lines, similar ones among them, with filters that keep a log, raise at one
        call and change their answers (DifflibFancy.lean)."""
        words = ["", "a", " ", "abcdefgh", "one two three\n", "\tabc\tdef \n", "aaaaaaaa", "abab abab", "x\u2003y z\n", "  if x:\n", "0123456789" * 3]
        texts = []
        for _ in range(r.randint(1, 3)):
            base = r.choice(words)
            texts.append(base)
            for _ in range(r.randint(0, 5)):
                t = list(r.choice(texts))
                for _ in range(r.choice([0, 1, 1, 2, 3])):
                    i = r.randint(0, len(t))
                    t[i:i + r.randint(0, 2)] = r.choice(["", "x", " ", "\t", "ab", "q"])
                texts.append("".join(t))
        if r.random() < 0.05:
            texts = [t * r.randint(1, 40) for t in texts]
        # A str of one character is one object, so equal ones get one number; so do some of the others.
        num = {}
        ids = [num.setdefault(t, i) if len(t) < 2 or r.random() < 0.3 else i for i, t in enumerate(texts)]
        pick = lambda n: [r.choice(ids) for _ in range(n)]
        size = lambda: r.choice([0, 1, 1, 2, 3, 5, 8, r.randint(9, 30)])
        a = pick(size())
        b = pick(size())
        if r.random() < 0.4:
            b = [r.choice(ids) if r.random() < 0.6 else x for x in a]
            i = r.randint(0, len(b))
            b[i:i] = pick(r.choice([0, 0, 1, 3, 12]))
        filt = lambda yes: r.choice(["-", None, None]) if r.random() < 0.4 else {
            "yes": yes, "boom": r.randint(0, 60) if r.random() < 0.25 else None, "flip": r.choice([0, 0, 0, 1, 2, 3, 7])}
        f = r.choice(["fancy", "fancy", "fancy", "compare", "ndiff"])
        c = {"mod": "textlibs", "fn": "difflib.fancy", "f": f, "k": r.choice([0, 1, 2, 5, 80, 80]), "lines": [[ord(ch) for ch in t] for t in texts],
             "a": a, "b": b, "cj": filt([ord(ch) for ch in r.choice(["", " \t", " \t", "a", "abx \n"])]),
             "lj": filt(pick(r.randint(0, 2)))}
        if f == "fancy":
            over = lambda n: n + (r.randint(1, 12) if r.random() < 0.06 else 0)
            lo = lambda n: r.choice([0, 0, 0, r.randint(0, n)])
            hi = lambda n: r.choice([n, n, n, r.randint(0, n)])
            c["r"] = [lo(len(a)), over(hi(len(a))), lo(len(b)), over(hi(len(b)))]
        return c

    @classmethod
    def run_fancy(cls, c):
        import difflib
        log = []
        exc = lambda e: ["exc", {"exc": type(e).__name__, "msg": str(e)}]

        def filt(name, key, d):
            def f(x):
                n = len(log)
                log.append(f"{name} {key(x)}")
                if n == d["boom"]:
                    raise ValueError(f"{name} {n}")
                return (key(x) in d["yes"]) != (d["flip"] != 0 and n % d["flip"] == 0)
            return f

        def body():
            lines = ["".join(map(chr, t)) for t in c["lines"]]
            number = {}
            for i, x in enumerate(lines):
                number.setdefault(id(x), i)
            a, b = [lines[i] for i in c["a"]], [lines[i] for i in c["b"]]
            kw = {}
            for k, j, key in (("linejunk", "lj", lambda x: number[id(x)]), ("charjunk", "cj", ord)):
                if c[j] != "-":
                    kw[k] = None if c[j] is None else filt("line" if j == "lj" else "char", key, c[j])
            if c["f"] == "ndiff":
                g = difflib.ndiff(a, b, **kw)
            else:
                d = difflib.Differ(**kw)
                x = c.get("r")
                g = d._fancy_replace(a, x[0], x[1], b, x[2], x[3]) if x else d.compare(a, b)
            out = []
            for _ in range(c["k"]):
                try:
                    v = [ord(ch) for ch in next(g)]
                except StopIteration:
                    v = None
                except Exception as e:
                    v = exc(e)
                out.append([v, len(log)])
            return [out, list(log)]
        return common.py_result(body)

    @classmethod
    def gen_matcher(cls, r):
        """SequenceMatcher objects set up, reused and dumped: every attribute after __init__ (arguments left out, None) and
        after each set_seq1, set_seq2 and set_seqs, with the caches filled in between and the log of isjunk."""
        c = cls.gen_obj(r)
        ne = len(c["elems"])
        pool = [[]] + [[r.randrange(ne) for _ in range(r.randint(0, 9))] for _ in range(r.randint(1, 4))]
        if r.random() < 0.2:
            pool.append([min(r.randrange(ne), r.randrange(ne)) for _ in range(r.choice([198, 199, 200, 201, 299, 300]))])
        if r.random() < 0.2:  # counts at the popular test: n // 100 + 1 is 3
            c["elems"] = [{"v": i, "h": i, "bad": []} for i in range(70)]
            l = [i for i in range(67) for _ in range(3)][:r.choice([194, 195, 196, 197])] + [68] * r.choice([2, 3, 4])
            r.shuffle(l)
            pool.append(l)

        def seq():
            return None if r.random() < 0.08 else r.randrange(1, len(pool))
        dash = lambda x: "-" if r.random() < 0.15 else x
        init = {"isjunk": dash(r.random() < 0.6), "a": dash(seq()), "b": dash(seq()), "auto": dash(r.random() < 0.7)}
        ops = []
        for _ in range(r.randint(1, 6)):
            k = r.choice(["fill", "fill", "seq1", "seq2", "seqs"])
            ops.append({"op": k, "x": seq(), "y": seq()})
        return {"mod": "textlibs", "fn": "difflib.matcher", "elems": c["elems"], "pool": pool, "init": init, "ops": ops,
                "junk": c["junk"], "boom": r.randrange(4) if r.random() < 0.2 else None}

    @classmethod
    def run_matcher(cls, c):
        import difflib
        els = cls.elements(c["elems"])
        pool = [""] + [(list, tuple, cls.Seq)[k % 3](els[i] for i in l) for k, l in enumerate(c["pool"][1:])]
        log, d = [], c["init"]

        def junk(x):
            log.append(cls.ix(x))
            if len(log) - 1 == c["boom"]:
                raise ValueError("boom")
            return cls.val(x) in c["junk"]

        s = difflib.SequenceMatcher.__new__(difflib.SequenceMatcher)
        seq = lambda i: None if i is None else pool[i]
        kw = {}
        if d["isjunk"] != "-":
            kw["isjunk"] = junk if d["isjunk"] else None
        for k in ("a", "b"):
            if d[k] != "-":
                kw[k] = seq(d[k])
        if d["auto"] != "-":
            kw["autojunk"] = d["auto"]

        def where(x):
            return None if x is None else next(i for i, p in enumerate(pool) if p is x)

        def dump():
            v = vars(s)
            get = lambda k, f: "unset" if k not in v else None if v[k] is None else f(v[k])
            items = lambda m: [[cls.ix(k), n if isinstance(n, int) else list(n)] for k, n in m.items()]
            keys = lambda m: sorted(map(cls.ix, m))
            rows = lambda m: [list(t) for t in m]
            return [where(s.a), where(s.b), get("b2j", items), get("bjunk", keys), get("bpopular", keys),
                    get("matching_blocks", rows), get("opcodes", rows), get("fullbcount", items), s.autojunk, list(log)]

        def fill():
            if s.a is None or s.b is None or "bpopular" not in vars(s) or "fullbcount" not in vars(s):
                return
            for f in (s.get_opcodes, s.get_matching_blocks, s.quick_ratio):
                try:
                    f()
                except Exception:
                    pass

        def call(f):
            return [common.py_result(f), dump()]
        out = [call(lambda: s.__init__(**kw))]
        for o in c["ops"]:
            f = {"fill": fill, "seq1": lambda: s.set_seq1(seq(o["x"])), "seq2": lambda: s.set_seq2(seq(o["x"])),
                 "seqs": lambda: s.set_seqs(seq(o["x"]), seq(o["y"]))}[o["op"]]
            out.append(call(f))
        return {"ok": out}

    @classmethod
    def gen_close(cls, r):
        """get_close_matches over element objects (as gen_obj) and possibility objects: list subclasses
        with a key, whose __eq__/__lt__/__gt__ may raise, repeated in the list; equal keys and equal
        ratios, so ties reach the possibilities' comparisons; int or float n and cutoff edges."""
        base = cls.gen_obj(r)
        elems = base["elems"]
        ne = len(elems)

        def seq():
            return [r.randrange(ne) for _ in range(r.randint(0, 6))]
        word = seq()
        np_ = r.randint(0, 7)
        poss = []
        boom = r.random() < 0.3
        for _ in range(np_):
            e = seq() if r.random() < 0.6 or not word else list(word)
            if word and r.random() < 0.3:
                e = list(word[:-1]) if r.random() < 0.5 else list(word) + [r.randrange(ne)]
            poss.append({"e": e, "k": r.randrange(3), "eqb": boom and r.random() < 0.2,
                         "ltb": boom and r.random() < 0.2, "gtb": boom and r.random() < 0.2})
        ps = []
        if np_:
            for _ in range(r.randint(0, 9)):
                ps.append(r.randrange(np_))
                if ps and r.random() < 0.2:
                    ps.append(ps[-1])
        x = r.random()
        if x < 0.8:
            cut = {"f": float_bits(r.choice([0.0, 0.0, -0.0, 0.1, 0.3, 0.5, 0.5, 0.6, 2 / 3, 0.75, 1.0, -0.1, 1.5,
                                             float("nan"), float("inf"), 5e-324]))}
        else:
            cut = {"i": cls.int_spec(r, [0, 0, 1, 1, 2, -1, True, False])}
            if cut["i"] is True or cut["i"] is False:
                cut["i"] = int(cut["i"])
        n = cls.int_spec(r, [1, 1, 2, 2, 3, 3, 4, 10, 0, -1, 2 ** 63])
        return {"mod": "textlibs", "fn": "difflib.close", "elems": elems, "poss": poss, "ps": ps,
                "w": "" if r.random() < 0.08 else word, "n": n, "cut": cut}

    @classmethod
    def run_close(cls, c):
        import difflib

        els = cls.elements(c["elems"])

        class P(list):
            def __init__(self, i, d):
                super().__init__(els[j] for j in d["e"])
                self.i, self.d = i, d

            def __eq__(self, o):
                if self.d["eqb"]:
                    raise ValueError(f"peq {self.i} {o.i}")
                return self.d["k"] == o.d["k"]

            def __lt__(self, o):
                if self.d["ltb"]:
                    raise ValueError(f"plt {self.i} {o.i}")
                return self.d["k"] < o.d["k"]

            def __gt__(self, o):
                if self.d["gtb"]:
                    raise ValueError(f"pgt {self.i} {o.i}")
                return self.d["k"] > o.d["k"]

            __hash__ = None

        pt = [P(i, d) for i, d in enumerate(c["poss"])]
        ps = [pt[i] for i in c["ps"]]
        word = "" if c["w"] == "" else [els[i] for i in c["w"]]
        cut = bits_float(c["cut"]["f"]) if "f" in c["cut"] else cls.int_of(c["cut"]["i"])

        def body():
            res = difflib.get_close_matches(word, ps, cls.int_of(c["n"]), cut)
            return [x.i for x in res]
        return common.py_result(body)

    @staticmethod
    def ix(x):
        """The number of an element. A list, set or frozenset is looked up by its identity."""
        return x.i if hasattr(x, "i") else DifflibArea.PLAIN[id(x)][0]

    PLAIN = {}

    @classmethod
    def elements(cls, specs):
        cls.PLAIN = plain = {}
        ix = cls.ix

        class Sub(TypeError):
            pass

        class El:
            __slots__ = ("i", "v", "h", "bad", "k", "nan")

            def __init__(self, i, d):
                self.i, self.v, self.h, self.bad, self.k, self.nan = i, d["v"], d["h"], d["bad"], d.get("k"), d.get("nan", False)

            def __hash__(self):
                if self.h is None:
                    raise {"T": TypeError, "S": Sub}.get(self.k, ValueError)(f"hash {self.i}")
                return self.h

            def __eq__(self, o):
                if ix(o) in self.bad:
                    raise ValueError(f"eq {self.i} {ix(o)}")
                return self.v == cls.val(o) and not self.nan
        El.__module__, El.__qualname__ = "mod", "Out.El"

        def set_class(name, exc):
            def hash_(self):
                raise exc(f"hash {ix(self)}")
            t = type(name, (set,), {"__hash__": hash_, "__module__": "mod"})
            t.__qualname__ = "Out." + name
            return t
        SetT, SetS, SetV = set_class("setT", TypeError), set_class("setS", Sub), set_class("setV", ValueError)

        def make(i, d):
            t = {"list": list, "set": set, "fs": frozenset, "setT": SetT, "setS": SetS, "setV": SetV}.get(d.get("k"))
            if t is None:
                return El(i, d)
            x = t([d["v"]])
            plain[id(x)] = (i, d["v"], x)
            return x
        return [make(i, d) for i, d in enumerate(specs)]

    @classmethod
    def val(cls, x):
        return x.v if hasattr(x, "i") else cls.PLAIN[id(x)][1]

    @classmethod
    def run_obj(cls, c):
        import difflib
        els = cls.elements(c["elems"])

        def junk(x):
            if cls.ix(x) in c["boom"]:
                raise ValueError("boom")
            return cls.val(x) in c["junk"]

        def conv(l, side):
            return cls.SEQS[c["ends"][side]](els[i] for i in l)

        def body():
            s = difflib.SequenceMatcher(junk if c["hasjunk"] else None, conv(c["a"], 0), conv(c["b"], 1), c["auto"])
            out = []
            for o in c["ops"]:
                try:
                    out.append(cls.op(s, o, conv))
                except Exception as e:
                    out.append(["exc", {"exc": type(e).__name__, "msg": str(e)}])
            return out
        return common.py_result(body)

    @classmethod
    def op(cls, s, o, conv):
        k = o["op"]
        if k == "blocks":
            return [list(t) for t in s.get_matching_blocks()]
        if k == "opcodes":
            return [list(t) for t in s.get_opcodes()]
        if k == "grouped":
            return [[list(t) for t in g] for g in s.get_grouped_opcodes(o["n"])]
        if k in ("ratio", "quick", "real"):
            f = {"ratio": s.ratio, "quick": s.quick_ratio, "real": s.real_quick_ratio}[k]()
            length = len(s.a) + len(s.b)
            if length == 0:
                return [0, 0] if f == 1.0 else ["bad", f]
            m = round(f * length / 2)
            return [m, length] if 2.0 * m / length == f else ["bad", f]
        if k == "longest":
            return list(s.find_longest_match(o["alo"], o["ahi"], o["blo"], o["bhi"]))
        if k == "find":  # "-" is an argument left out; a position past the end is an IndexError
            return list(s.find_longest_match(**{x: o[x] for x in ("alo", "ahi", "blo", "bhi") if o[x] != "-"}))
        if k == "float":
            return struct.unpack("<Q", struct.pack("<d", getattr(s, o["f"])()))[0]
        if k == "next":
            g = s.get_grouped_opcodes(*([] if o["n"] == "-" else [o["n"]]))
            out = []
            for _ in range(o["k"]):
                try:
                    out.append([list(t) for t in next(g)])
                except StopIteration:
                    out.append(None)
                except Exception as e:
                    out.append(["exc", {"exc": type(e).__name__, "msg": str(e)}])
            return out
        if k == "caches":
            rows = lambda m: None if m is None else [list(t) for t in m]
            return [rows(s.matching_blocks), rows(s.opcodes), None if s.fullbcount is None else [[cls.ix(x), n] for x, n in s.fullbcount.items()]]
        if k == "seqs":
            s.set_seqs(s.a if o["same"] else conv(o["x"], 0), s.b if o["same2"] else conv(o["y"], 1))
            return None
        f = s.set_seq1 if k == "seq1" else s.set_seq2
        cur = s.a if k == "seq1" else s.b
        f(cur if o["same"] else conv(o["x"], int(k == "seq2")))
        return None

    LINES = ["a\n", "b\n", "abc\n", "abd\n", "  x\n", "\n", "#\n", " # \n", "hello world\n", "hello wurld\n", "abcdefghij\n",
             "abcdefghix\n", "\tab\n", "ab \n", "one two three\n", "one tree three\n", "x", "", "- y\n", "? z\n", "+ q\n", "  w\n"]
    OBJS = [1, b"x", None, [1]]

    @classmethod
    def txt(cls, r):
        return r.choice(cls.LINES)

    @classmethod
    def strs(cls, r, m=8):
        return [[ord(c) for c in cls.txt(r)] for _ in range(r.randint(0, m))]

    @classmethod
    def gen_text(cls, r):
        k = r.choice(["unified", "unified", "context", "context", "ndiff", "ndiff", "ndiff", "restore", "range", "junk", "keepws", "close"])
        c = {"mod": "textlibs", "fn": "difflib.text", "op": k}

        def seq():
            base = cls.strs(r)
            if r.random() < 0.3:
                # close to another sequence, so the matcher finds something
                base = [[ord(ch) for ch in cls.LINES[i % 6]] for i in range(r.randint(0, 12))]
            return base

        def edited(a):
            b = list(a)
            for _ in range(r.randint(0, 3)):
                if b:
                    i = r.randrange(len(b))
                    b[i] = [ord(ch) for ch in cls.txt(r)]
            if r.random() < 0.3:
                b.insert(r.randint(0, len(b)), [ord(ch) for ch in cls.txt(r)])
            return b

        if k in ("unified", "context"):
            a = seq()
            b = edited(a) if r.random() < 0.6 else seq()
            bad = r.random() < 0.2

            def wrap(l):
                x = list(l)
                if bad and r.random() < 0.7:
                    x.insert(r.randint(0, len(x)), {"o": r.randrange(4)})
                if r.random() < 0.03:
                    return {"str": [97, 10]}
                return x

            def text(v):
                if r.random() < 0.03:
                    return {"bad": 1}
                return [ord(ch) for ch in v]
            c.update({"a": wrap(a), "b": wrap(b), "f": text(r.choice(["", "x.py"])), "t": text(r.choice(["", "y.py"])),
                      "fd": text(r.choice(["", "2026"])), "td": text(r.choice(["", "2027"])), "n": r.choice([0, 1, 2, 3, 3, 5]),
                      "lt": text(r.choice(["\n", "", "\r\n"]))})
        elif k == "ndiff":
            a = seq()
            b = edited(a) if r.random() < 0.7 else seq()
            lj, cj = None, "default"
            if r.random() < 0.3:
                lj = {"junk": cls.strs(r, 2), "boom": cls.strs(r, 1) if r.random() < 0.3 else []}
            x = r.random()
            if x < 0.2:
                cj = None
            elif x < 0.4:
                cj = {"junk": [32], "boom": [r.choice([97, 98, 104, 120])] if r.random() < 0.5 else []}
            c.update({"a": a, "b": b, "lj": lj, "cj": cj})
        elif k == "restore":
            c.update({"d": cls.strs(r), "which": r.choice([1, 2, 2, 1, 0, 3, -1])})
        elif k == "range":
            s = r.randint(0, 5)
            c.update({"s": s, "e": s + r.choice([0, 0, 1, 1, 2, 3, 10])})
        elif k == "junk":
            c["s"] = [ord(ch) for ch in r.choice(cls.LINES + [" \t", "##", "#x", "\u00a0#\u2003"])]
        elif k == "keepws":
            c.update({"s": [ord(ch) for ch in cls.txt(r)], "tags": [r.choice([32, 94, 45, 43]) for _ in range(r.randint(0, 12))]})
        else:
            import struct
            cut = r.choice([0.0, 0.3, 0.5, 0.6, 0.75, 0.8, 1.0, -0.1, 1.5, float("nan")])
            c.update({"w": [ord(ch) for ch in cls.txt(r)], "ps": cls.strs(r, 6), "n": r.choice([1, 2, 3, 10, 0, -1]),
                      "cut": struct.unpack(">Q", struct.pack(">d", cut))[0]})
        return c

    @classmethod
    def run_text(cls, c):
        import difflib
        import struct

        def s(l):
            return "".join(map(chr, l))

        def lines(a):
            if isinstance(a, dict):
                return s(a["str"])
            return [cls.OBJS[x["o"]] if isinstance(x, dict) else s(x) for x in a]

        def text(v):
            return b"x" if isinstance(v, dict) else s(v)

        def nats(l):
            return [[ord(ch) for ch in x] for x in l]

        def drain(g):
            out = []
            try:
                for x in g:
                    out.append(x)
            except Exception as e:
                return out, ["exc", {"exc": type(e).__name__, "msg": str(e)}]
            return out, None

        k = c["op"]

        def body():
            if k in ("unified", "context"):
                f = difflib.unified_diff if k == "unified" else difflib.context_diff
                g = f(lines(c["a"]), lines(c["b"]), text(c["f"]), text(c["t"]), text(c["fd"]), text(c["td"]), c["n"], text(c["lt"]))
                if k == "unified":
                    return nats(list(g))
                out, e = drain(g)
                return [nats(out), e]
            if k == "ndiff":
                def lj(x):
                    if [ord(ch) for ch in x] in c["lj"]["boom"]:
                        raise ValueError("boom")
                    return [ord(ch) for ch in x] in c["lj"]["junk"]

                def cj(x):
                    if ord(x) in c["cj"]["boom"]:
                        raise ValueError("boom")
                    return ord(x) in c["cj"]["junk"]
                cjf = None if c["cj"] is None else difflib.IS_CHARACTER_JUNK if isinstance(c["cj"], str) else cj
                a, b = [s(x) for x in c["a"]], [s(x) for x in c["b"]]
                out, e = drain(difflib.ndiff(a, b, lj if c["lj"] is not None else None, cjf))
                r1 = r2 = []
                if e is None:
                    r1, r2 = list(difflib.restore(out, 1)), list(difflib.restore(out, 2))
                return [[nats(out), e], {"ok": nats(r1)}, {"ok": nats(r2)}]
            if k == "restore":
                return nats(list(difflib.restore([s(x) for x in c["d"]], c["which"])))
            if k == "range":
                return nats([difflib._format_range_unified(c["s"], c["e"]), difflib._format_range_context(c["s"], c["e"])])
            if k == "junk":
                x = s(c["s"])
                return [difflib.IS_LINE_JUNK(x), [difflib.IS_CHARACTER_JUNK(ch) for ch in x]]
            if k == "keepws":
                return nats([difflib._keep_original_ws(s(c["s"]), s(c["tags"]))])
            cut = struct.unpack(">d", struct.pack(">Q", c["cut"]))[0]
            return nats(difflib.get_close_matches(s(c["w"]), [s(x) for x in c["ps"]], c["n"], cut))
        return common.py_result(body)


    # ---- _calculate_ratio, IS_CHARACTER_JUNK with any ws, the range formatters on ints, _mdiff, HtmlDiff
    # (DifflibHtml.lean). Ints past the str limit travel as {"p10": k, "add": a, "neg": b}.

    HLINES = ["a\n", "b\n", "abc\n", "abd\n", "\tab\n", "a\tb\n", "  x\n", "\n", "", "x", "hello world\n",
              "hello wurld\n", "one two three\n", "one tree three\n", "abcdefghijklmnop\n", "abcdefghijkXmnop\n",
              "a\x00b\n", "\x01\x01\x01\x01\x01\x01\x00", "<b>&amp;</b>\n", "café\n", "été\n",
              "\ud800x\n", "中文\n", "tab\t\tend\t\n", "x\r\n", " \x1c\n", "\x00+y\n", "\x01z\n",
              "  # c\n", "abcdefghijklmnopqrstuvwxyz0123456789\n"]

    @staticmethod
    def int_spec(r, small):
        if r.random() < 0.08:
            return {"p10": r.choice([18, 19, 300, 307, 308, 309, 400, 4299, 4300, 4301]), "add": r.choice([0, 1, -1, 7]),
                    "neg": r.random() < 0.4}
        return r.choice(small)

    @staticmethod
    def int_of(v):
        if isinstance(v, dict):
            x = 10 ** v["p10"] + v["add"]
            return -x if v["neg"] else x
        return v

    @classmethod
    def gen_misc(cls, r):
        k = r.choice(["ratio", "charjunk", "rangeI"])
        c = {"mod": "textlibs", "fn": "difflib.text", "op": k}
        if k == "ratio":
            c.update({"m": cls.int_spec(r, [0, 1, 2, 3, 5, 7, -1, 2**53, 2**53 + 1, 2**60 + 3, -5]),
                      "l": cls.int_spec(r, [0, 0, 1, 2, 3, 7, 10, -3, 2**53 + 1, 2**61 - 1])})
        elif k == "charjunk":
            x = r.random()
            if x < 0.1:
                c["ch"] = r.choice(["int", "NoneType", "bytes"])
            elif x < 0.2:  # a class around the 100-byte cut of %.100s, some characters straddling it
                ch1 = r.choice(["A", "\xe9", "\u20ac", "\U0001d538"])
                c["ch"] = r.choice(["", "A" * 99, "A" * 98, "A" * 97]) + ch1 * r.choice([1, 2, 24, 25, 26, 33, 34, 49, 50, 51, 100, 101])
            else:
                c["ch"] = [ord(ch) for ch in r.choice(["", " ", "\t", " \t", "\t ", "x", "\n", "  ", "a b", "　"])]
            y = r.random()
            if y < 0.4:
                pass
            elif y < 0.7:
                c["ws"] = [ord(ch) for ch in r.choice(["", " ", "ab", " \t\n", "xyz", "　"])]
            else:
                c["ws"] = {"list": [[ord(ch) for ch in w] for w in r.choice([[], [" "], ["x", "\t"], ["a b"]])]}
                if r.random() < 0.3:
                    c["ws"]["boom"] = 1
        else:
            small = [0, 1, 2, 3, 5, 10, -1, -2, 99]
            c.update({"s": cls.int_spec(r, small), "e": cls.int_spec(r, small)})
        return c

    @classmethod
    def run_misc(cls, c):
        import difflib
        import struct

        def s(l):
            return "".join(map(chr, l))

        def nats(x):
            return [ord(ch) for ch in x]

        k = c["op"]

        def body():
            if k == "ratio":
                x = difflib._calculate_ratio(cls.int_of(c["m"]), cls.int_of(c["l"]))
                return struct.unpack("<Q", struct.pack("<d", x))[0]
            if k == "charjunk":
                ch = c["ch"]
                if isinstance(ch, str):
                    ch = {"int": 5, "NoneType": None, "bytes": b"x"}[ch] if ch in ("int", "NoneType", "bytes") \
                        else type(ch, (), {})()
                else:
                    ch = s(ch)
                if "ws" not in c:
                    return difflib.IS_CHARACTER_JUNK(ch)
                ws = c["ws"]
                if isinstance(ws, list):
                    return difflib.IS_CHARACTER_JUNK(ch, s(ws))
                mem = [s(w) for w in ws["list"]]

                class Box:
                    def __contains__(self, x):
                        if "boom" in ws:
                            raise ValueError("boom")
                        return x in mem
                return difflib.IS_CHARACTER_JUNK(ch, Box())
            a, b = cls.int_of(c["s"]), cls.int_of(c["e"])
            out = []
            for f in (difflib._format_range_unified, difflib._format_range_context):
                try:
                    out.append({"ok": nats(f(a, b))})
                except Exception as e:
                    out.append({"exc": type(e).__name__, "msg": str(e)})
            return out
        return common.py_result(body)

    @classmethod
    def gen_html(cls, r):
        def ln():
            return [ord(ch) for ch in r.choice(cls.HLINES)]

        def lines(m=7):
            return [ln() for _ in range(r.randint(0, m))]

        def edited(a):
            b = [list(x) for x in a]
            for _ in range(r.randint(0, 3)):
                k = r.random()
                if b and k < 0.5:
                    b[r.randrange(len(b))] = ln()
                elif b and k < 0.7:
                    del b[r.randrange(len(b))]
                else:
                    b.insert(r.randint(0, len(b)), ln())
            return b

        def pair():
            a = lines()
            return a, (edited(a) if r.random() < 0.75 else lines())

        def lnj():
            k = r.random()
            if k < 0.6:
                return {"i": r.choice([0, 1, 2, 7, 10, 123, -1])}
            if k < 0.9:
                return {"s": r.choice([[], [62]])}
            return None

        def txt():
            base = [ord(ch) for ch in r.choice(["abcdefghij", "ab", "", "x y  z", "a<b>&c", "tab\there", "é" * 5,
                                                "abcdefghijklmnopqrstuvwxyz", "trail \t\x1f"])]
            k = r.random()
            if k < 0.3:
                return [0, r.choice([43, 45, 94])] + base + [1]
            if k < 0.45:
                return base[:2] + [0, 94] + base[2:5] + [1] + base[5:]
            if k < 0.5:
                return [1] * r.randint(0, 6) + [0]
            if k < 0.55:
                return base + [0]
            return base

        def side():
            if r.random() < 0.07:
                return None
            return [lnj(), txt()]

        def item():
            if r.random() < 0.12:
                return [None, None, None]
            return [side(), side(), r.choice([True, False, True])]

        def jf():
            x = r.random()
            if x < 0.6:
                return "default"
            if x < 0.8:
                return None
            return {"junk": [32], "boom": [r.choice([97, 98, 104, 120])] if r.random() < 0.3 else []}

        lj = None
        if r.random() < 0.2:
            lj = {"junk": [ln() for _ in range(2)], "boom": [ln()] if r.random() < 0.2 else []}
        init = {"tabsize": r.choice([8, 8, 8, 4, 1, 0, -2, 3]) if r.random() < 0.95 else r.choice(["float", 2**31, -2**31 - 1, "N" * r.choice([197, 198, 199, 200, 201, 250]) + r.choice(["", "\u00e9", "\u20ac", "\U0001f600"]) + "x"]),
                "wc": r.choice([None, None, None, 5, 10, 3, 1, 0, -1, 20, 2]), "lj": lj, "cj": jf()}
        ops = []
        for _ in range(r.randint(1, 4)):
            k = r.random()
            if k < 0.45:
                a, b = pair()
                op = {"op": "table" if k < 0.33 else "file", "a": a, "b": b,
                      "fd": [ord(ch) for ch in r.choice(["", "", "from.txt", "f\tx"])],
                      "td": [ord(ch) for ch in r.choice(["", "", "to.txt"])],
                      "ctx": r.random() < 0.4, "nl": r.choice([5, 5, 0, 1, 2, -1, -3, 3])}
                if r.random() < 0.1:
                    op["nl"] = {"f": float_bits(r.choice([0.0, 1.0, 2.5, -1.5, float("inf"), float("nan"), 7.0]))}
                elif r.random() < 0.03:
                    op["nl"] = r.choice([2**63 - 1, 2**63, -2**63 - 2, 2**60, 2**60 - 1, -2**70])
                if k >= 0.33:
                    op["cs"] = [ord(ch) for ch in r.choice(
                        ["utf-8", "utf-8", "ascii", "latin-1", "utf-16", "nope", "rot13", "base64"] + HTML_PFX_CODECS
                        + ["a\x00b", "\udc80x", "x\udc80\udc81y", "\x00\udc80"])]
                    op["we"] = r.random() < 0.5
                ops.append(op)
            elif k < 0.57:
                ops.append({"op": "fmt", "side": r.choice([0, 1, 1, 0, 2, -1, -3]), "flag": r.choice([True, False, None]),
                            "ln": lnj(), "text": txt()})
            elif k < 0.69:
                ops.append({"op": "split", "ln": lnj(), "text": txt()})
            elif k < 0.77:
                n = r.randint(0, 9)
                ops.append({"op": "conv",
                            "fl": [None if r.random() < 0.2 else [ord(ch) for ch in "f%d" % i] for i in range(n)],
                            "tl": [None if r.random() < 0.2 else [ord(ch) for ch in "t%d" % i] for i in range(n)],
                            "gl": [r.choice([True, False, False, None]) for _ in range(n)],
                            "ctx": r.random() < 0.5,
                            "nl": r.choice([5, 0, 1, 2, -1, -3, -20, -2**63 + 3, -2**63 - 5, -2**70])
                            if r.random() < 0.8 else {"f": float_bits(r.choice(
                                [0.0, -0.0, 0.5, 1.0, 2.5, 3.0, 9.5, -1.5, float("inf"), float("-inf"),
                                 float("nan"), 1e300, 5e-324, float(r.randint(0, 9))]))}})
            elif k < 0.86:
                ops.append({"op": "collect", "items": [item() for _ in range(r.randint(0, 5))], "boom": r.random() < 0.15})
            elif k < 0.94:
                ops.append({"op": "wrap", "items": [item() for _ in range(r.randint(0, 5))], "boom": r.random() < 0.15})
            elif k < 0.97:
                a, b = pair()
                ops.append({"op": "tabs", "a": a, "b": b})
            else:
                ops.append({"op": "prefix"})
        return {"mod": "textlibs", "fn": "difflib.html", "dp": cls.int_spec(r, [0, 0, 1, 5, 41, -3]), "init": init, "ops": ops}

    @staticmethod
    def side_j(v):
        def nats(x):
            return [ord(ch) for ch in x]
        if v is None:
            return None
        l = v[0]
        lj = {"i": l} if isinstance(l, int) else ({"s": nats(l)} if isinstance(l, str) else None)
        return [lj, nats(v[1])]

    @classmethod
    def item_j(cls, v):
        return [cls.side_j(v[0]), cls.side_j(v[1]), v[2]]

    @staticmethod
    def fns(c):
        import difflib

        def lj(x):
            if [ord(ch) for ch in x] in c["lj"]["boom"]:
                raise ValueError("boom")
            return [ord(ch) for ch in x] in c["lj"]["junk"]

        def cj(x):
            if ord(x) in c["cj"]["boom"]:
                raise ValueError("boom")
            return ord(x) in c["cj"]["junk"]
        cjf = None if c["cj"] is None else difflib.IS_CHARACTER_JUNK if isinstance(c["cj"], str) else cj
        return (lj if c["lj"] is not None else None), cjf

    @classmethod
    def run_html(cls, c):
        import difflib

        def s(l):
            return "".join(map(chr, l))

        def nats(x):
            return [ord(ch) for ch in x]

        def lnv(j):
            return None if j is None else j["i"] if "i" in j else s(j["s"])

        def sidev(j):
            return None if j is None else (lnv(j[0]), s(j[1]))

        def exc(e):
            return ["exc", {"exc": type(e).__name__, "msg": str(e)}]

        def items(o):
            for it in o["items"]:
                yield (sidev(it[0]), sidev(it[1]), it[2])
            if o["boom"]:
                raise ValueError("boom")

        def opt(x):
            return None if x is None else nats(x)

        def op(h, o):
            k = o["op"]
            if k in ("table", "file"):
                a, b = [s(x) for x in o["a"]], [s(x) for x in o["b"]]
                nl = bits_float(o["nl"]["f"]) if isinstance(o["nl"], dict) else o["nl"]
                if k == "table":
                    return nats(h.make_table(a, b, s(o["fd"]), s(o["td"]), context=o["ctx"], numlines=nl))
                html_register_codecs()
                with warnings.catch_warnings():
                    warnings.simplefilter("error" if o["we"] else "ignore")
                    return nats(h.make_file(a, b, s(o["fd"]), s(o["td"]), context=o["ctx"], numlines=nl,
                                            charset=s(o["cs"])))
            if k == "fmt":
                return nats(h._format_line(o["side"], o["flag"], lnv(o["ln"]), s(o["text"])))
            if k == "split":
                d = []
                e = None
                try:
                    h._split_line(d, lnv(o["ln"]), s(o["text"]))
                except Exception as ex:
                    e = exc(ex)
                    if isinstance(ex, RecursionError):
                        # the entries appended before the recursion limit are out of scope: the model keeps the first
                        d = d[:1]
                return [[cls.side_j(x) for x in d], e]
            if k == "conv":
                fl = [None if x is None else s(x) for x in o["fl"]]
                tl = [None if x is None else s(x) for x in o["tl"]]
                nl = bits_float(o["nl"]["f"]) if isinstance(o["nl"], dict) else o["nl"]
                r = h._convert_flags(fl, tl, list(o["gl"]), o["ctx"], nl)
                return [[opt(x) for x in r[0]], [opt(x) for x in r[1]], list(r[2]), [nats(x) for x in r[3]],
                        [nats(x) for x in r[4]]]
            if k == "collect":
                r = h._collect_lines(items(o))
                return [[opt(x) for x in r[0]], [opt(x) for x in r[1]], list(r[2])]
            if k == "wrap":
                out = []
                try:
                    for x in h._line_wrapper(items(o)):
                        out.append(cls.item_j(x))
                except Exception as ex:
                    return [out, exc(ex)]
                return [out, None]
            if k == "tabs":
                r = h._tab_newline_replace([s(x) for x in o["a"]], [s(x) for x in o["b"]])
                return [[nats(x) for x in r[0]], [nats(x) for x in r[1]]]
            h._make_prefix()
            return None

        def body():
            init = c["init"]
            ts = init["tabsize"]
            ts = 2.5 if ts == "float" else type(ts, (), {})() if isinstance(ts, str) else ts
            lj, cjf = cls.fns(init)
            dp0 = cls.int_of(c["dp"])
            difflib.HtmlDiff._default_prefix = dp0
            h = difflib.HtmlDiff(tabsize=ts, wrapcolumn=init["wc"], linejunk=lj, charjunk=cjf)
            out = []
            for o in c["ops"]:
                try:
                    res = op(h, o)
                except Exception as e:
                    res = exc(e)
                dp = difflib.HtmlDiff._default_prefix
                if isinstance(c["dp"], dict):
                    # past the str limit: the offset from the start, so it travels in JSON
                    dp = {"d": dp - dp0}
                st = [dp, [nats(h._prefix[0]), nats(h._prefix[1])] if hasattr(h, "_prefix") else None]
                out.append([res, st])
            return out
        return common.py_result(body)

    @classmethod
    def gen_mdiff(cls, r):
        c = cls.gen_html(r)
        a = [[ord(ch) for ch in r.choice(cls.HLINES)] for _ in range(r.randint(0, 8))]
        b = [list(x) for x in a]
        for _ in range(r.randint(0, 4)):
            k = r.random()
            if b and k < 0.5:
                b[r.randrange(len(b))] = [ord(ch) for ch in r.choice(cls.HLINES)]
            elif b and k < 0.7:
                del b[r.randrange(len(b))]
            else:
                b.insert(r.randint(0, len(b)), [ord(ch) for ch in r.choice(cls.HLINES)])
        if r.random() < 0.2:
            b = [[ord(ch) for ch in r.choice(cls.HLINES)] for _ in range(r.randint(0, 8))]
        if r.random() < 0.15:
            a = [[ord(ch) for ch in "line%d\n" % (i % 7)] for i in range(r.randint(10, 30))]
            b = [list(x) for x in a]
            for _ in range(r.randint(1, 4)):
                b[r.randrange(len(b))] = [ord(ch) for ch in r.choice(cls.HLINES)]
        return {"mod": "textlibs", "fn": "difflib.mdiff", "a": a, "b": b,
                "ctx": r.choice([None, None, 0, 1, 2, 5, -1, -2]) if r.random() < 0.97 else
                r.choice([2**63 - 2, 2**63 - 1, -2**63 - 1, -2**63 - 2, 2**60 - 1, 2**64]),
                "lj": c["init"]["lj"], "cj": c["init"]["cj"]}

    @classmethod
    def run_mdiff(cls, c):
        import difflib

        def s(l):
            return "".join(map(chr, l))

        def body():
            lj, cjf = cls.fns(c)
            out = []
            try:
                for x in difflib._mdiff([s(x) for x in c["a"]], [s(x) for x in c["b"]], c["ctx"], linejunk=lj, charjunk=cjf):
                    out.append(cls.item_j(x))
            except Exception as e:
                return [out, ["exc", {"exc": type(e).__name__, "msg": str(e)}]]
            return [out, None]
        return common.py_result(body)

    # ---- diff_bytes over bytes, bytearray, str and a table of user classes (fallible decode, encode
    # and repr); dfunc yields the decoded a, b, the five named arguments, n when asked, then extra lines
    @classmethod
    def gen_bytes(cls, r):
        def byt():
            k = r.random()
            if k < 0.4:
                return [r.randrange(128) for _ in range(r.randint(0, 4))]
            if k < 0.8:
                return [r.choice([0, 10, 97, 127, 128, 129, 200, 255]) for _ in range(r.randint(0, 4))]
            return [r.randrange(256) for _ in range(r.randint(0, 6))]

        def strv():
            return [r.choice([0, 39, 34, 92, 97, 127, 128, 233, 0xdc7f, 0xdc80, 0xdcab, 0xdcff, 0xdd00, 0xd800])
                    for _ in range(r.randint(0, 4))]

        nu = r.randint(0, 5)

        def obj(p_user=0.15, p_str=0.05):
            k = r.random()
            if nu and k < p_user:
                return {"u": r.randrange(nu)}
            if k < p_user + p_str:
                return {"s": strv()}
            return {"b": byt(), "ba": r.random() < 0.2}

        def meth():
            k = r.random()
            if k < 0.3:
                return None
            if k < 0.65:
                return {"ret": obj(0.2, 0.5)}
            return {"raise": r.choice(["ValueError", "MyAttr", "AttributeError", "StopIteration"]),
                    "msg": "m%d" % r.randrange(3)}

        users = []
        for _ in range(nu):
            users.append({"ty": r.choice(["D", "E", "Bad"]),
                          "repr": None if r.random() < 0.15 else [ord(ch) for ch in "U%d'" % r.randrange(9)],
                          "dec": meth(), "enc": meth()})

        def gen_side():
            return {"items": [obj() for _ in range(r.randint(0, 4))],
                    "end": r.choice(["ok"] * 8 + ["boom", "noniter", "iterstop"])}

        def line():
            k = r.random()
            if nu and k < 0.25:
                return {"u": r.randrange(nu)}
            if k < 0.75:
                return {"s": [r.choice([0, 97, 127, 128, 233, 0xdc7f, 0xdc80, 0xdcab, 0xdcff, 0xdd00, 0xd800,
                                        0x10000, 0x1f600]) for _ in range(r.randint(0, 5))]}
            if k < 0.9:
                return {"s": [r.randrange(128) for _ in range(r.randint(0, 4))]}
            return {"b": byt(), "ba": r.random() < 0.5}

        return {"mod": "textlibs", "fn": "difflib.bytes", "users": users, "a": gen_side(), "b": gen_side(),
                "named": [obj(0.1, 0.06) for _ in range(5)], "n": obj(0.3, 0.3),
                "yn": r.random() < 0.2, "dcall": r.choice(["ok"] * 18 + ["raise", "stop"]),
                "extra": [line() for _ in range(r.randint(0, 3))], "dboom": r.random() < 0.1}

    @classmethod
    def run_bytes(cls, c):
        import difflib

        class MyAttr(AttributeError):
            pass

        excs = {"ValueError": ValueError, "MyAttr": MyAttr, "AttributeError": AttributeError,
                "StopIteration": StopIteration}
        objs = []

        def obj(x):
            if "u" in x:
                return objs[x["u"]]
            if "s" in x:
                return "".join(map(chr, x["s"]))
            return bytearray(x["b"]) if x["ba"] else bytes(x["b"])

        def method(m):
            def f(self, *args):
                assert args == ("ascii", "surrogateescape")
                if "ret" in m:
                    return obj(m["ret"])
                raise excs[m["raise"]](*([] if m["raise"] == "StopIteration" else [m["msg"]]))
            return f

        for k, u in enumerate(c["users"]):
            ns = {"_k": k}
            rep = u["repr"]
            if rep is None:
                def __repr__(self):
                    raise ValueError("repr boom")
            else:
                def __repr__(self, s="".join(map(chr, rep))):
                    return s
            ns["__repr__"] = __repr__
            if u["dec"] is not None:
                ns["decode"] = method(u["dec"])
            if u["enc"] is not None:
                ns["encode"] = method(u["enc"])
            objs.append(type(u["ty"], (), ns)())

        class IterStop:
            def __iter__(self):
                raise StopIteration

        def side(s):
            if s["end"] == "noniter":
                return 5
            if s["end"] == "iterstop":
                return IterStop()
            items = [obj(x) for x in s["items"]]
            if s["end"] == "boom":
                def it():
                    yield from items
                    raise ValueError("iter boom")
                return it()
            return items

        def dfunc(a, b, f, t, fd, td, n, lt):
            if c["dcall"] == "raise":
                raise ValueError("dfunc call")
            if c["dcall"] == "stop":
                raise StopIteration

            def it():
                yield from a
                yield from b
                yield from (f, t, fd, td, lt)
                if c["yn"]:
                    yield n
                for x in c["extra"]:
                    yield obj(x)
                if c["dboom"]:
                    raise ValueError("dfunc boom")
            return it()

        def desc(x):
            if type(x) is bytes:
                return {"b": list(x)}
            if type(x) is bytearray:
                return {"ba": list(x)}
            if type(x) is str:
                return {"s": [ord(ch) for ch in x]}
            return {"u": x._k}

        def body():
            out = []
            nm = [obj(x) for x in c["named"]]
            try:
                for x in difflib.diff_bytes(dfunc, side(c["a"]), side(c["b"]), nm[0], nm[1], nm[2], nm[3],
                                            obj(c["n"]), nm[4]):
                    out.append(desc(x))
            except Exception as e:
                return [out, ["exc", {"exc": type(e).__name__, "msg": str(e)}]]
            return [out, None]
        return common.py_result(body)

    @classmethod
    def gen(cls, r):
        x = r.random()
        if x < 0.06:
            return cls.gen_bytes(r)
        if x < 0.2:
            return cls.gen_text(r)
        if x < 0.27:
            return cls.gen_misc(r)
        if x < 0.45:
            return cls.gen_html(r)
        if x < 0.57:
            return cls.gen_mdiff(r)
        if x < 0.65:
            return cls.gen_obj(r)
        if x < 0.72:
            return cls.gen_matcher(r)
        if x < 0.77:
            return cls.gen_gen(r)
        if x < 0.80:
            return cls.gen_differ(r)
        if x < 0.83:
            return cls.gen_fancy(r)
        if x < 0.85:
            return cls.gen_close(r)
        a, b = cls.seq(r), cls.seq(r)
        if r.random() < 0.3:
            b = list(a)
            for _ in range(r.randint(0, 3)):
                if b:
                    b[r.randrange(len(b))] = r.randrange(9)
        ops = []
        for _ in range(r.randint(1, 6)):
            k = r.random()
            if k < 0.2:
                ops.append({"op": "opcodes"})
            elif k < 0.35:
                ops.append({"op": "blocks"})
            elif k < 0.6:
                ops.append({"op": "grouped", "n": r.choice([0, 1, 2, 3, 3, 5])})
            elif k < 0.67:
                ops.append({"op": r.choice(["ratio", "quick", "real"])})
            elif k < 0.87:
                la, lb = len(a), len(b)
                x = sorted([r.randint(0, la), r.randint(0, la)])
                y = sorted([r.randint(0, lb), r.randint(0, lb)])
                if r.random() < 0.1:
                    x[1] += r.choice([1, 5])
                if r.random() < 0.1:
                    y[1] += r.choice([1, 5])
                ops.append({"op": "longest", "alo": x[0], "ahi": x[1], "blo": y[0], "bhi": y[1]})
            elif k < 0.93:
                ops.append({"op": "seqs", "x": cls.seq(r), "y": cls.seq(r), "same": r.random() < 0.3, "same2": r.random() < 0.3})
            else:
                w = r.choice(["seq1", "seq2"])
                ops.append({"op": w, "x": cls.seq(r), "same": r.random() < 0.3})
        return {"mod": "textlibs", "fn": "difflib.seq", "a": a, "b": b, "auto": r.random() < 0.6, "hasjunk": r.random() < 0.3,
                "junk": [r.randrange(9) for _ in range(r.randint(0, 2))], "boom": [r.randrange(9)] if r.random() < 0.1 else [], "ops": ops}

    @classmethod
    def run(cls, c):
        import difflib
        if c["fn"] == "difflib.matcher":
            return cls.run_matcher(c)
        if c["fn"] == "difflib.gen":
            return cls.run_gen(c)
        if c["fn"] == "difflib.differ":
            return cls.run_differ(c)
        if c["fn"] == "difflib.fancy":
            return cls.run_fancy(c)
        if c["fn"] == "difflib.obj":
            return cls.run_obj(c)
        if c["fn"] == "difflib.close":
            return cls.run_close(c)
        if c["fn"] == "difflib.text":
            if c["op"] in ("ratio", "charjunk", "rangeI"):
                return cls.run_misc(c)
            return cls.run_text(c)
        if c["fn"] == "difflib.html":
            return cls.run_html(c)
        if c["fn"] == "difflib.mdiff":
            return cls.run_mdiff(c)
        if c["fn"] == "difflib.bytes":
            return cls.run_bytes(c)

        def junk(x):
            if x in c["boom"]:
                raise ValueError("boom")
            return x in c["junk"]

        def body():
            s = difflib.SequenceMatcher(junk if c["hasjunk"] else None, list(c["a"]), list(c["b"]), c["auto"])
            out = []
            for o in c["ops"]:
                try:
                    out.append(cls.op(s, o, lambda l, side: list(l)))
                except Exception as e:
                    out.append(["exc", {"exc": type(e).__name__, "msg": str(e)}])
            return out
        return common.py_result(body)


@area("etree", 4)
class EtreeArea:
    """Element children as a sequence, C accelerator vs pure-Python twin (EtreeModel.lean)."""
    VALS = [None, 0, 1, 2, -1, -2, 3, 4, 5, 7, 8, 9, 10, -8, -9, -10, 100, -100,
            2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64]
    STEPS = [None, 1, 1, 1, 2, 3, -1, -1, -2, -3, 0, 5, -7, 2**63, -2**63, 2**63 - 1]

    @classmethod
    def gen(cls, r):
        f = r.choice(["get", "set", "set", "set", "del", "append", "insert", "extend", "remove", "remove"])
        if f == "remove":
            kids = list(range(r.randint(0, 6)))
            return {"mod": "textlibs", "fn": "etree.remove", "impl": r.choice(["c", "py"]), "kids": kids,
                    "x": r.choice(kids + [99, 99]),
                    "script": [[r.choice(["t", "f", "f", "f", "raiseV", "raiseK"]), r.choice([0, 0, 1, 2, 3, 4])]
                               for _ in range(r.randint(0, 6))]}
        c = {"mod": "textlibs", "fn": "etree." + f, "impl": r.choice(["c", "py"]),
             "kids": list(range(r.randint(0, 9)))}
        if f in ("append", "insert", "extend"):
            c["obj"] = r.choice([60, 61, 1000])
            if f == "insert":
                c["idx"] = r.choice(cls.VALS[1:])
            if f == "extend":
                xs = [60 + i for i in range(r.randint(0, 5))]
                if xs and r.random() < 0.15:
                    xs[r.randrange(len(xs))] = 1000
                c["arg"] = {"kind": r.choice(["seq", "seq", "iter", "noniter"]), "xs": xs,
                            "raise": r.random() < 0.3, "eff": r.choice([0, 0, 1, 2, 3])}
            return c
        if r.random() < 0.3:
            c["idx"] = r.choice(cls.VALS[1:])
            if f == "set":
                c["obj"] = r.choice([60, 61, 1000])
        else:
            c["slice"] = [r.choice(cls.VALS), r.choice(cls.VALS), r.choice(cls.STEPS)]
            if f == "set":
                xs = [60 + i for i in range(r.randint(0, 5))]
                if xs and r.random() < 0.1:
                    xs[r.randrange(len(xs))] = 1000
                c["arg"] = {"kind": r.choice(["seq", "seq", "iter", "noniter"]), "xs": xs,
                            "raise": r.random() < 0.2, "eff": r.choice([0, 0, 1, 2, 3])}
        return c

    @classmethod
    def run_remove(cls, c, mod):
        script, calls = c["script"], [0]

        class E(mod.Element):
            def __eq__(self, other):
                k = calls[0]
                calls[0] += 1
                res, eff = script[k] if k < len(script) else ["f", 0]
                if eff == 1:
                    parent.append(E("e%d" % (50 + k)))
                elif eff == 2 and len(parent):
                    del parent[0]
                elif eff == 3:
                    parent.insert(0, E("e%d" % (50 + k)))
                elif eff == 4:
                    parent[:] = []
                if res == "raiseV":
                    raise ValueError("eq")
                if res == "raiseK":
                    raise KeyError("eq")
                return res == "t"
            __hash__ = object.__hash__

        parent = mod.Element("r")
        kids = [E("e%d" % n) for n in c["kids"]]
        parent.extend(kids)
        x = kids[c["x"]] if c["x"] < len(kids) else E("e%d" % c["x"])
        out = common.py_result(lambda: (parent.remove(x), None)[1])
        if "exc" in out and out["exc"] == "ValueError" and " not in " in out["msg"]:
            out["msg"] = "~%R not in %R" if c["impl"] == "c" else "~%r not in %r"
        return {"ok": {"kids": [int(k.tag[1:]) for k in parent], "out": out}}

    @classmethod
    def run(cls, c):
        if not hasattr(cls, "pymod"):
            # import_fresh_module rebinds xml.etree.ElementTree on the package, so take the
            # C-accelerated module first and keep both.
            from test.support import import_helper
            cls.cmod = ET_C
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                cls.pymod = import_helper.import_fresh_module("xml.etree.ElementTree", blocked=["_elementtree"])
            assert cls.cmod.Element is not cls.pymod.Element and cls.cmod.Element.__module__ == "xml.etree.ElementTree"
            import _elementtree
            assert cls.cmod.Element is _elementtree.Element
        mod = cls.cmod if c["impl"] == "c" else cls.pymod
        if c["fn"] == "etree.remove":
            return cls.run_remove(c, mod)
        e = mod.Element("r")
        e.extend([mod.Element("e%d" % n) for n in c["kids"]])

        def num(k):
            return int(k.tag[1:])

        def mk(n):
            return mod.Element("e%d" % n) if n < 1000 else n

        key = c["idx"] if "idx" in c else slice(*c["slice"]) if "slice" in c else None
        f = c["fn"].split(".")[1]
        if f == "get":
            return common.py_result(lambda: [num(k) for k in e[key]] if isinstance(key, slice) else num(e[key]))

        def arg():
            a = c["arg"]
            items = [mk(n) for n in a["xs"]]
            if a["kind"] == "seq":
                return items
            if a["kind"] == "noniter":
                return 1000

            def g():
                eff = a["eff"]
                if eff == 1:
                    e.clear()
                elif eff == 2:
                    e.append(mod.Element("e50"))
                elif eff == 3 and len(e):
                    del e[-1]
                yield from items
                if a["raise"]:
                    raise ValueError("boom")
            return g()

        def body():
            if f == "append":
                e.append(mk(c["obj"]))
            elif f == "insert":
                e.insert(c["idx"], mk(c["obj"]))
            elif f == "extend":
                e.extend(arg())
            elif f == "del":
                del e[key]
            elif "idx" in c:
                e[key] = mk(c["obj"])
            else:
                e[key] = arg()
        out = common.py_result(lambda: (body(), None)[1])
        return {"ok": {"kids": [num(k) for k in e], "out": out}}


@area("etreepath", 5)
class EtreePathArea:
    """ElementPath compile and the C find fast path (EtreePath.lean)."""
    PARTS = ["a", "b", "/", "//", ".", "..", "*", "[", "]", "@", "=", "!=", "(", ")", "()", "::", ":", "'v'", '"w"',
             " ", "1", "-1", "0", "2", "last", "-", "{ns}", "{*}", "{}", "{", "}", "!", "x:y", "'", '"', "\t", "{x}b",
             "a", "b", "/", "*", "[", "]", "@k", "text()", "١", "é", "　", "-2"]
    TAGS = ["a", "b", "{ns}a", "{x}b", "", "a:b", "c d", "{ns}b", "{x}a"]
    NS = [None, [], [["x", "ns"]], [["", "ns"]], [["x", "ns"], ["", "d"]], [["a", "u"]]]

    @classmethod
    def tree(cls, r, n=[0], depth=0):
        n[0] += 1
        return {"tag": cps(r.choice(cls.TAGS)), "text": cps("t%d" % n[0]) if r.random() < 0.8 else None,
                "kids": [cls.tree(r, n, depth + 1) for _ in range(r.randint(0, 3 if depth < 2 else 0))]}

    # etreepath.x*: element graphs with identity (EtreeXPath.lean). Tags "fn0"/"fn1" are Comment/PI.
    XTAGS = ["a", "a", "b", "b", "{ns}a", "{u}b", "{ns}b", "{d}a", "a.b", "x:y", "", "c d", "{*}a", "*", "..",
             "a/b", "{}a", "}a", "{ns}", "fn0", "fn1", "c", "/a", "{d}1"]
    XSTEPS = ["a", "a", "b", "*", "*", ".", "..", "{*}a", "{*}*", "{}*", "{ns}*", "{}a", "c", "{ns}a", "{*}b"]
    XSTEPS_ODD = ["p:a", "p:b", "q:a", "x:y", "a.b", "}*", "{*}", "{d}a", "{ns}", "{u}*", "{d}1"]
    XPREDS = ["[@k]", "[@k='v']", "[@k!='v']", '[@m="w"]', "[@{ns}k]", "[a]", "[b]", "[a='v']", "[a!='v']",
              "[.='v']", "[.!='v']", "[.='']", "[.!='']", "[.='vw']", "[1]", "[2]", "[3]", "[last()]",
              "[last()-1]", "[a!='']", "[c]", "[{*}a]", "[ 1 ]", "[last( )]", "[{ns}a]", "[@k='']",
              "[a.b]", "[a.b='v']", "[a.b!='v']", "[{}a]", "[{*}b!='']", "[a.b][1]"]
    XPREDS_ODD = ["[@p:k]", "[0]", "[-1]", "[last()-0]", "[last()+1]", "[foo()]", "[last()-x]", "[last( )-1]",
                  "[a/b]", "[@k=v]", "[]", "[1", "[a='v'", "[p:a]", "[*]", "[1_0]", "[٢]", "[x='v']", "[a[1]]",
                  "[@k][1]", "[.]", "[" + "9" * 4301 + "]", "[last()-" + "1" * 4301 + "]"]
    XNS = [None, [], [["p", "ns"]], [["p", "ns"], ["", "d"]], [["", "ns"]], [["q", "u}("]], [["p", ""]],
           [["", ""]], [["q", "u"], ["p", "ns"]]]
    XTEXT = [None, None, "", "v", "w", "vw", " "]
    XCHARS = list("ab*./[]@='\"()!:{}- 1\t") + ["last", "p:", "{ns}", "{*}", "//"]

    @classmethod
    def xtree(cls, r):
        n = r.randint(1, 11)
        kids = [[] for _ in range(n)]
        for i in range(1, n):
            kids[r.randrange(i)].append(i)
        for _ in range(r.choice([0, 0, 0, 1, 2])):
            if n >= 2:
                q = r.randrange(1, n)
                kids[r.randrange(q)].append(q)

        def tag():
            t = r.choice(["a", "a", "b"]) if r.random() < 0.55 else r.choice(cls.XTAGS)
            return {"fn": int(t[2])} if t in ("fn0", "fn1") else cps(t)
        nodes = []
        for i in range(n):
            attrib = []
            for k in r.sample(["k", "m", "{ns}k"], r.randint(0, 2)):
                attrib.append([cps(k), cps(r.choice(["v", "w", ""]))])
            t, tl = r.choice(cls.XTEXT), r.choice(cls.XTEXT)
            nodes.append({"tag": tag(), "text": None if t is None else cps(t),
                          "tail": None if tl is None else cps(tl), "attrib": attrib, "kids": kids[i]})
        return nodes

    @classmethod
    def xwalk(cls, r, nodes):
        """A path along real child links, so that steps match."""
        i, steps = 0, []
        for _ in range(r.randint(1, 3)):
            if not nodes[i]["kids"]:
                break
            i = r.choice(nodes[i]["kids"])
            t = nodes[i]["tag"]
            t = "*" if isinstance(t, dict) else txt(t)
            if not t or any(ch in t for ch in "/[]()@!=:. \t") or r.random() < 0.2:
                t = "*"
            elif r.random() < 0.1 and "}" in t:
                t = "{*}" + t.split("}", 1)[1]
            for _ in range(r.choice([0, 0, 1, 1, 2])):
                t += r.choice(cls.XPREDS if r.random() < 0.9 else cls.XPREDS_ODD)
            steps.append(t)
        p = "/".join(steps) or "."
        if r.random() < 0.25:
            p = r.choice([".//", "./", "*/../"]) + p
        if r.random() < 0.15:
            p += r.choice(["/..", "/.", "/", "//*", "/*[1]", "/..[1]"])
        return p

    @classmethod
    def xpath(cls, r, nodes=None):
        if nodes is not None and r.random() < 0.55:
            return cls.xwalk(r, nodes)
        if r.random() < 0.15:
            return "".join(r.choice(cls.XCHARS) for _ in range(r.randint(0, 8)))
        steps = []
        for _ in range(r.randint(1, 3)):
            s = r.choice(cls.XSTEPS if r.random() < 0.85 else cls.XSTEPS_ODD)
            for _ in range(r.choice([0, 0, 1, 1, 2])):
                s += r.choice(cls.XPREDS if r.random() < 0.85 else cls.XPREDS_ODD)
            steps.append(s)
        p = steps[0]
        for s in steps[1:]:
            p += r.choice(["/", "/", "//"]) + s
        p = r.choice(["", "", "./", ".//", ".//", "/"]) + p if r.random() < 0.4 else p
        if r.random() < 0.08:
            p += "/"
        return p

    @classmethod
    def xns(cls, r):
        ns = r.choice(cls.XNS)
        return None if ns is None else [[cps(k), cps(v)] for k, v in ns]

    @classmethod
    def xgen(cls, r):
        f = r.choice(["xfindall", "xfindall", "xfind", "xfindtext", "xiter", "xiter", "xcache", "xpreptag"])
        c = {"mod": "textlibs", "fn": "etreepath." + f}
        if f == "xcache":
            pool = [(cls.xpath(r), cls.xns(r)) for _ in range(r.choice([3, 30, 90, 150, 260]))]
            c["calls"] = [{"path": cps(p), "ns": ns} for p, ns in (r.choice(pool) for _ in range(r.randint(1, 420)))]
            return c
        c["nodes"] = cls.xtree(r)
        if f == "xpreptag":
            c["tag"] = cps(r.choice(["{*}*", "{}*", "{*}a", "{*}", "{ns}*", "}*", "*", "a", "{*}b", "{u}*", "",
                                     "{*}}a", "a}*", "{*}a}*", "{", "{}", "{}a"]))
            return c
        c["path"] = cps(cls.xpath(r, c["nodes"]))
        c["impl"] = r.choice(["c", "py"])
        c["ns"] = cls.xns(r) if r.random() < 0.5 else None
        # _cache before the call: the >100 clear against the call's own and its nested inserts
        c["pre"] = r.choice([0, 0, 0, 0, 0, 50, 99, 100, 100, 101, 101, 102, 140])
        if f == "xfindtext":
            c["dflt"] = r.choice([None, cps("D")])
        if f == "xiter":
            c["one"] = r.random() < 0.4
        return c

    @classmethod
    def xrun(cls, c):
        from xml.etree import ElementPath as EP
        f = c["fn"].split(".")[-1]
        EP._cache.clear()

        def nsd(ns):
            return None if ns is None else {txt(k): txt(v) for k, v in ns}

        def exc(e):
            return [type(e).__name__, str(e)]
        if f == "xcache":
            res = []
            dummy = cls.cmod.Element("r")
            for call in c["calls"]:
                try:
                    it = EP.iterfind(dummy, txt(call["path"]), nsd(call["ns"]))
                    res.append("none" if it is None else "gen")
                except Exception as e:
                    res.append(exc(e))
            keys = [[cps(k[0]), [[cps(a), cps(b)] for a, b in k[1:]]] for k in EP._cache]
            return {"ok": {"res": res, "keys": keys}}
        mod = cls.cmod if c.get("impl", "c") == "c" else cls.pymod
        fns = [mod.Comment, mod.PI]
        elems = []
        for nd in c["nodes"]:
            t = nd["tag"]
            e = mod.Element(fns[t["fn"]] if isinstance(t, dict) else txt(t))
            e.text = None if nd["text"] is None else txt(nd["text"])
            e.tail = None if nd["tail"] is None else txt(nd["tail"])
            for k, v in nd["attrib"]:
                e.set(txt(k), txt(v))
            elems.append(e)
        for nd, e in zip(c["nodes"], elems):
            for k in nd["kids"]:
                e.append(elems[k])
        ids = {id(e): i for i, e in enumerate(elems)}
        root = elems[0]

        def drain(it):
            out = []
            try:
                for x in it:
                    out.append(ids[id(x)])
            except Exception as e:
                return {"ids": out, "exc": exc(e)}
            return {"ids": out, "exc": None}
        if f == "xpreptag":
            try:
                sel = EP._prepare_tag(txt(c["tag"]))
            except Exception as e:
                return {"exc": type(e).__name__, "msg": str(e)}
            return {"ok": drain(sel(None, iter(list(root))))}
        path, ns = txt(c["path"]), nsd(c["ns"])
        EP._cache.clear()
        dummy = cls.cmod.Element("r")
        for i in range(c.get("pre", 0)):
            EP.iterfind(dummy, "zz%d" % i)

        def keys():
            return [[cps(k[0]), [[cps(a), cps(b)] for a, b in k[1:]]] for k in EP._cache]
        if f == "xfindall":
            res = common.py_result(lambda: [ids[id(x)] for x in EP.findall(root, path, ns)])
            return {"ok": {"res": res, "keys": keys()}}
        if f == "xfind":
            res = common.py_result(lambda: (lambda x: None if x is None else ids[id(x)])(EP.find(root, path, ns)))
            return {"ok": {"res": res, "keys": keys()}}
        if f == "xfindtext":
            d = None if c["dflt"] is None else txt(c["dflt"])
            res = common.py_result(lambda: (lambda x: None if x is None else cps(x))(EP.findtext(root, path, d, ns)))
            return {"ok": {"res": res, "keys": keys()}}
        try:
            it = EP.iterfind(root, path, ns)
        except Exception as e:
            return {"ok": {"res": {"exc": type(e).__name__, "msg": str(e)}, "keys": keys()}}
        if it is None:
            return {"ok": {"res": {"ok": {"none": True}}, "keys": keys()}}
        if c.get("one"):
            try:
                x = next(it, None)
            except Exception as e:
                return {"ok": {"res": {"ok": {"ids": [], "exc": exc(e)}}, "keys": keys()}}
            return {"ok": {"res": {"ok": {"ids": [] if x is None else [ids[id(x)]], "exc": None}}, "keys": keys()}}
        res = {"ok": drain(it)}
        return {"ok": {"res": res, "keys": keys()}}

    @classmethod
    def gen(cls, r):
        if r.random() < 0.8:
            return cls.xgen(r)
        f = r.choice(["iterfind", "findall", "findall", "find", "findtext"])
        path = "".join(r.choice(cls.PARTS) for _ in range(r.randint(0, 5)))
        if r.random() < 0.25:
            path = r.choice(cls.TAGS + ["a", "b", "x:y", "{*}a", "{ns}*", "{*}*", "{}*", "{}a", ".//{*}a", "a/", ""])
        c = {"mod": "textlibs", "fn": "etreepath." + f, "impl": r.choice(["c", "py"]), "path": cps(path)}
        ns = r.choice(cls.NS)
        c["ns"] = None if ns is None else [[cps(k), cps(v)] for k, v in ns]
        if f != "iterfind":
            c["tree"] = cls.tree(r, [0])
            if f == "findtext":
                c["dflt"] = r.choice([None, cps("D")])
        return c

    @staticmethod
    def enc_sel(f):
        import inspect
        q = f.__qualname__
        owner, name = q.split(".<locals>.")[0], q.split(".")[-1]
        out = {}
        for k, v in inspect.getclosurevars(f).nonlocals.items():
            if isinstance(v, str):
                out[k] = cps(v)
            elif isinstance(v, int) and not isinstance(v, bool):
                out[k] = v
            elif callable(v) and "<locals>" in getattr(v, "__qualname__", ""):
                out[k] = EtreePathArea.enc_sel(v)
        return [owner, name, out]

    @classmethod
    def compile(cls, path, ns):
        """iterfind's own outcome, and whether its selectors include ones the model does not run."""
        from xml.etree import ElementPath as EP
        EP._cache.clear()
        nsd = None if ns is None else dict(ns)
        try:
            it = EP.iterfind(cls.cmod.Element("r"), path, nsd)
        except Exception as e:
            return {"exc": type(e).__name__, "msg": str(e)}, False
        if it is None:
            return {"ok": {"none": True}}, False
        p = path + "*" if path[-1:] == "/" else path
        key = (p,) + (tuple(sorted(nsd.items())) if nsd else ())
        sels = [cls.enc_sel(s) for s in EP._cache[key]]
        unmodelled = any(s[0] in ("prepare_parent", "prepare_predicate") for s in sels)
        return {"ok": {"sels": sels}}, unmodelled

    @classmethod
    def build(cls, mod, d):
        e = mod.Element(txt(d["tag"]))
        e.text = None if d["text"] is None else txt(d["text"])
        for k in d["kids"]:
            e.append(cls.build(mod, k))
        return e

    @classmethod
    def run(cls, c):
        from xml.etree import ElementPath as EP
        if not hasattr(cls, "pymod"):
            from test.support import import_helper
            cls.cmod = ET_C
            with warnings.catch_warnings():
                warnings.simplefilter("ignore")
                cls.pymod = import_helper.import_fresh_module("xml.etree.ElementTree", blocked=["_elementtree"])
        if c["fn"].startswith("etreepath.x"):
            return cls.xrun(c)
        path, ns = txt(c["path"]), c["ns"]
        nsd = None if ns is None else {txt(k): txt(v) for k, v in ns}
        nsl = None if ns is None else [(txt(k), txt(v)) for k, v in ns]
        compiled, unmodelled = cls.compile(path, nsl)
        f = c["fn"].split(".")[-1]
        if f == "iterfind":
            return compiled
        mod = cls.cmod if c["impl"] == "c" else cls.pymod
        root = cls.build(mod, c["tree"])
        used = [False]
        saved = {n: getattr(EP, n) for n in ("find", "findall", "findtext")}

        def wrap(fn):
            def w(*a, **k):
                used[0] = True
                return fn(*a, **k)
            return w
        for n, fn in saved.items():
            setattr(EP, n, wrap(fn))
        EP._cache.clear()
        try:
            def enc(e):
                return [cps(e.tag), None if e.text is None else cps(e.text)]
            if f == "findall":
                res = common.py_result(lambda: [enc(x) for x in root.findall(path, nsd)])
            elif f == "find":
                res = common.py_result(lambda: (lambda x: None if x is None else enc(x))(root.find(path, nsd)))
            else:
                d = None if c.get("dflt") is None else txt(c["dflt"])
                res = common.py_result(lambda: (lambda x: None if x is None else cps(x))(root.findtext(path, d, nsd)))
        finally:
            for n, fn in saved.items():
                setattr(EP, n, fn)
        if used[0] and unmodelled:
            return {"ok": {"skip": True}}
        return res


@area("etreeattrib", 3)
class EtreeAttribArea:
    """The C Element's attrib slot through init, the setter, __setstate__ and the dict methods."""
    OTHERS = {"tuple": (), "int": 5, "NoneType": None, "list": [], "str": "abc"}

    @classmethod
    def aobj(cls, r):
        k = r.choice(["dict", "dict", "frozen", "other"])
        if k == "other":
            return {"kind": "other", "type": r.choice(list(cls.OTHERS))}
        return {"kind": k, "items": [[cps(a), cps(b)] for a, b in r.sample([("a", "1"), ("b", "2"), ("c", "")], r.randint(0, 3))]}

    @classmethod
    def gen(cls, r):
        ops = []
        for _ in range(r.randint(1, 6)):
            o = r.choice(["setattr", "getattr", "get", "set", "items", "keys", "setstate", "setstate"])
            d = {"op": o}
            if o == "setattr":
                d["v"] = cls.aobj(r)
            elif o in ("get", "set"):
                d["k"] = cps(r.choice(["a", "b", "z"]))
                if o == "set":
                    d["v"] = cps(r.choice(["9", ""]))
                elif r.random() < 0.5:
                    d["d"] = cps("D")
            elif o == "setstate":
                d["tag"] = r.random() < 0.9
                d["extra"] = r.random() < 0.1
                if r.random() < 0.7:
                    d["attrib"] = cls.aobj(r)
                if r.random() < 0.5:
                    d["children"] = r.choice(["ok", "ok", "notlist", "bad"])
            ops.append(d)
        return {"mod": "textlibs", "fn": "etreeattrib.run", "init": cls.aobj(r) if r.random() < 0.6 else None, "ops": ops}

    @classmethod
    def obj(cls, a):
        if a["kind"] == "other":
            return cls.OTHERS[a["type"]]
        items = {txt(k): txt(v) for k, v in a["items"]}
        return items if a["kind"] == "dict" else frozendict(items)

    @classmethod
    def run(cls, c):
        ET = ET_C
        try:
            e = ET.Element("r") if c["init"] is None else ET.Element("r", cls.obj(c["init"]))
        except Exception as ex:
            return {"exc": type(ex).__name__, "msg": str(ex)}

        def enc_a(a):
            if isinstance(a, frozendict):
                return ["frozendict", [[cps(k), cps(v)] for k, v in a.items()]]
            if type(a) is dict:
                return ["dict", [[cps(k), cps(v)] for k, v in a.items()]]
            return [type(a).__name__]

        def one(d):
            o = d["op"]
            if o == "setattr":
                e.attrib = cls.obj(d["v"])
            elif o == "getattr":
                return enc_a(e.attrib)
            elif o == "get":
                v = e.get(txt(d["k"]), txt(d["d"]) if "d" in d else None)
                return None if v is None else cps(v)
            elif o == "set":
                e.set(txt(d["k"]), txt(d["v"]))
            elif o == "items":
                return [[cps(k), cps(v)] for k, v in e.items()]
            elif o == "keys":
                return [cps(k) for k in e.keys()]
            else:
                st = {}
                if d["tag"]:
                    st["tag"] = "x"
                if "attrib" in d:
                    st["attrib"] = cls.obj(d["attrib"])
                if "children" in d:
                    st["_children"] = {"ok": [ET.Element("k")], "notlist": 5, "bad": [ET.Element("k"), 5]}[d["children"]]
                if d["extra"]:
                    st["zz"] = 1
                e.__setstate__(st)
            return None
        out = []
        for d in c["ops"]:
            res = common.py_result(lambda d=d: one(d))
            if "exc" in res:  # messages the model renders as ~ placeholders
                if res["exc"] == "SystemError" and "bad argument to internal function" in res["msg"]:
                    res["msg"] = "~Objects/dictobject.c: bad argument to internal function"
                elif "keyword argument" in res["msg"]:
                    res["msg"] = "~invalid keyword argument"
                elif res["msg"].startswith("expected an Element"):
                    res["msg"] = "~expected an Element"
            out.append(res)
        return {"ok": out}


@area("etreecopy", 2)
class EtreeCopyArea:
    """copy.copy of an Element in both twins, then set on the copy or the original (EtreeCopy.lean)."""

    @classmethod
    def gen(cls, r):
        return {"mod": "textlibs", "fn": "etreecopy.run", "impl": r.choice(["c", "py"]), "sub": r.random() < 0.3,
                "attrib": [[cps(a), cps(b)] for a, b in r.sample([("a", "1"), ("b", "2")], r.randint(0, 2))],
                "k": cps(r.choice(["a", "z"])), "v": cps(r.choice(["9", ""])), "oncopy": r.random() < 0.6}

    @classmethod
    def run(cls, c):
        import copy
        EtreeArea.run({"impl": "c", "fn": "etree.get", "kids": [], "idx": 0})  # loads both modules
        mod = EtreeArea.cmod if c["impl"] == "c" else EtreeArea.pymod

        class Sub(mod.Element):
            pass
        e = (Sub if c["sub"] else mod.Element)("r", {txt(a): txt(b) for a, b in c["attrib"]})
        cp = copy.copy(e)
        (cp if c["oncopy"] else e).set(txt(c["k"]), txt(c["v"]))
        enc = lambda x: [[cps(a), cps(b)] for a, b in x.attrib.items()]
        return {"ok": {"orig": enc(e), "copy": enc(cp), "sub": type(cp) is Sub}}


# ---- urllib.parse ------------------------------------------------------------

import ipaddress
import unicodedata
import urllib.parse as UP
import builtins as _url_builtins  # noqa: E402
import collections as _url_coll  # noqa: E402
import types as _url_types  # noqa: E402


class RecWarn(Exception):
    """Raised by the recording `warnings.warn` stand-in of the url.qslobj cases."""

# Non-ASCII characters whose NFKC forms do not interact with their neighbours.
URL_NONASCII = "é℀＠／？＃：ｆÅ¼İßΣ․å中"
URL_CHARS = ":/?#[]@%;=&+ .-_~aAvVxXfF019\t\n\r\x00\x1f" + URL_NONASCII
URL_HOSTS = ["::1", "fe80::1%eth0", "1.2.3.4", "v1.x", "V1F.a", "vg.x", "v1.", "::ffff:1.2.3.4",
             "abc", "", "1::2::3", "2001:db8::1", "::", "Ex.COM", "a℀b", "h＠x"]
URL_SCHEMES = ["http", "HTTP", "https", "x", "a+b", "1a", "mailto", "file", "sip", "tel", "svn+ssh", "", "ftp", "Ab-1.c"]


def arg_enc(x):
    if x is None:
        return None
    if isinstance(x, str):
        return {"s": cps(x)}
    if isinstance(x, bytearray):
        return {"ba": list(x)}
    return {"b": list(x)}


def arg_dec(a):
    if a is None:
        return None
    if "s" in a:
        return txt(a["s"])
    if "b" in a:
        return bytes(a["b"])
    return bytearray(a["ba"])


def res_enc(r):
    return {"f": [None if x is None else (list(x) if isinstance(x, (bytes, bytearray)) else cps(x)) for x in r],
            "b": isinstance(r, (UP.SplitResultBytes, UP.ParseResultBytes, UP.DefragResultBytes)),
            "k": getattr(r, "_keep_empty", None)}


def url_oracles(strs):
    """NFKC of each non-ASCII character, and every candidate host that ip_address accepts."""
    nf = {}
    for s in strs:
        if isinstance(s, str):
            for ch in s:
                if ord(ch) >= 128:
                    nf[ord(ch)] = cps(unicodedata.normalize("NFKC", ch))
    ip = []
    seen = set()
    for s in strs:
        if not isinstance(s, str):
            try:
                s = s.decode("ascii")
            except Exception:
                continue
        s = s.lstrip(UP._WHATWG_C0_CONTROL_OR_SPACE)
        for b in "\t\r\n":
            s = s.replace(b, "")
        starts = [0] + [i + 1 for i, c in enumerate(s) if c in "[@/"]
        ends = [len(s)] + [j for j, c in enumerate(s) if c in "]:/?#@["]
        for i in starts:
            for j in ends:
                if j >= i and (i, j, s) not in seen:
                    seen.add((i, j, s))
                    h = s[i:j]
                    try:
                        a = ipaddress.ip_address(h)
                    except ValueError:
                        continue
                    ip.append([cps(h), isinstance(a, ipaddress.IPv4Address)])
    return {"nfkc": [[k, v] for k, v in nf.items()], "ip": ip}


def nfkc_ok(strs):
    for s in strs:
        if isinstance(s, str) and unicodedata.normalize("NFKC", s) != "".join(
                unicodedata.normalize("NFKC", c) for c in s):
            return False
    return True


class QMap:
    def __init__(self, items):
        self._items = items

    def items(self):
        return self._items


class QObj:
    def __init__(self, text, items=None):
        self.text = text
        self.its = items

    def __str__(self):
        return self.text


class QSeqObj(QObj):
    def __len__(self):
        return len(self.its)

    def __iter__(self):
        return iter(self.its)


def qv_dec(j):
    if "s" in j:
        return txt(j["s"])
    if "b" in j:
        return bytes(j["b"])
    if "items" in j:
        return QSeqObj(txt(j["o"]), [qv_dec(e) for e in j["items"]])
    return QObj(txt(j["o"]))


def url_split_out(res):
    """The attributes of a split or parse result, `geturl()` and `encode`/`decode('ascii')`."""
    def b_or_s(x):
        return None if x is None else list(x) if isinstance(x, bytes) else cps(x)
    out = {"res": res_enc(res), "user": b_or_s(res.username), "pw": b_or_s(res.password)}
    h = common.py_result(lambda: res.hostname)
    if "ok" in h and h["ok"] is not None:
        h["ok"] = b_or_s(h["ok"])
    out["host"] = h
    out["port"] = common.py_result(lambda: res.port)
    if out["port"].get("msg", "").startswith("Port could not be cast"):  # repr: a ~ message in the model
        out["port"]["msg"] = "~Port could not be cast to integer value"
    gu = common.py_result(res.geturl)
    if "ok" in gu:
        gu["ok"] = arg_enc(gu["ok"])
    out["geturl"] = gu
    tr = common.py_result(lambda: res.decode("ascii") if out["res"]["b"] else res.encode("ascii"))
    if "ok" in tr:
        tr["ok"] = res_enc(tr["ok"])
    out["trans"] = tr
    return out


@area("url", 10)
class UrlArea:
    """urllib.parse (UrlModel.lean). Arguments travel as null / {"s"} / {"b"} / {"ba"}."""

    @staticmethod
    def rstr(r, n, chars=URL_CHARS):
        return "".join(r.choice(chars) for _ in range(r.randint(0, n)))

    @classmethod
    def host(cls, r):
        k = r.random()
        if k < 0.3:
            return "[" + r.choice(URL_HOSTS) + "]" + r.choice(["", ":80", ":", "x", ":8a", ":" + "9" * r.randint(1, 6),
                                                               ":" + "0" * r.choice([4300, 4301])])
        if k < 0.5:
            return r.choice(URL_HOSTS) + r.choice(["", ":80", ":", ":x", ":65536", ":0080"])
        return cls.rstr(r, 6)

    @classmethod
    def url(cls, r):
        k = r.random()
        if k < 0.25:
            return cls.rstr(r, 14)
        parts = []
        if r.random() < 0.15:
            parts.append(r.choice([" ", "\x00", "\t", "\x1f "]))
        if r.random() < 0.7:
            parts.append(r.choice(URL_SCHEMES) + r.choice([":", ":", "", "\t:"]))
        if r.random() < 0.65:
            ui = ""
            if r.random() < 0.3:
                ui = r.choice(["u", "u:p", "[a]", "u:p[s]", "", "u@v", "℀"]) + "@"
            parts.append(r.choice(["//", "//", "/", "///", "/\t/"]) + ui + cls.host(r))
        parts.append(r.choice(["", "/", "/a", "/a/b;p", ";x", "a:b", "/./..", "/a/../b/.", "//x", "/%41"]))
        if r.random() < 0.4:
            parts.append("?" + cls.rstr(r, 4))
        if r.random() < 0.4:
            parts.append("#" + cls.rstr(r, 4))
        return "".join(parts)

    @classmethod
    def wrap(cls, r, s, allow_none=True):
        k = r.random()
        if allow_none and k < 0.05:
            return None
        if k < 0.75 or not s.isascii():
            return {"s": cps(s)}
        if k < 0.93:
            return {"b": list(s.encode())}
        return {"ba": list(s.encode())}

    @classmethod
    def gen(cls, r):
        fn = r.choice(["split", "split", "parse", "parse", "defrag", "unsplit", "unparse", "join", "join",
                       "quote", "quote_plus", "qfb", "unquote", "unquote_plus", "uqtb", "qsl", "qs",
                       "encode", "encode", "geturl", "helpers", "rt_qsl", "netloc", "rcodec", "splitparams",
                       "replace", "getstate", "quoter", "objs", "qslobj", "qslobj"])
        c = {"mod": "textlibs", "fn": "url." + fn}
        if fn in ("split", "parse", "defrag"):
            u = cls.url(r)
            ua = cls.wrap(r, u)
            sch = None
            if fn != "defrag" and r.random() < 0.3:
                s = r.choice(["http", "", "HTTP", " x ", "1a", "a\tb"])
                sch = {"s": cps(s)} if r.random() < 0.6 or ua is None or "s" in ua else {"b": list(s.encode())}
                if r.random() < 0.1:
                    sch = {"b": list(s.encode())}
            strs = [arg_dec(ua), arg_dec(sch)]
            if not nfkc_ok([x for x in strs if x is not None]):
                return None
            c.update(url=ua, scheme=sch, frag=r.random() < 0.85, man=r.random() < 0.5,
                     **url_oracles([x for x in strs if x is not None]))
        elif fn == "join":
            b, u = cls.url(r), cls.url(r)
            if r.random() < 0.3:
                b = r.choice(["http://a/b/c/d;p?q", "http://a/b/", "http:/a", "x:y", "", "//h/p", "http://a",
                              "http://h/p?q#f", "http://a/b//c/", "http://a/b/c/d", "http://a/b", "http://a/b//"])
            if r.random() < 0.3:
                u = r.choice(["g", "./g", "../g", "../..", "..", ".", "g/", "/g", "//g", "?y", "#s", "", "../../../g",
                              "g;x", "./", "/./g", "g/../h", "http:g", "https:g", "//h/./x",
                              "g//h", "/g//h", "#g", "d", "../x//y/./", "a//..", "?y#z", "g///", "./..//"])
            if not nfkc_ok([b, u]):
                return None
            ba, ua = cls.wrap(r, b), cls.wrap(r, u)
            if r.random() < 0.05:
                ua = {"b": []}
            c.update(base=ba, url=ua, frag=r.random() < 0.85,
                     **url_oracles([x for x in (arg_dec(ba), arg_dec(ua)) if x is not None]))
        elif fn in ("unsplit", "unparse"):
            n = 5 if fn == "unsplit" else 6
            if r.random() < 0.05:
                n += r.choice([-1, 1])
            pool = ["", "", "http", "x", "h", "/p", "p", "//p", "q", "a:b", "f", "Ab"]
            isb = r.random() < 0.2
            parts = []
            for _ in range(n):
                k = r.random()
                if k < 0.2:
                    parts.append(None)
                elif k < 0.25:
                    parts.append({"b": []} if r.random() < 0.7 else {"ba": []})
                else:
                    s = r.choice(pool)
                    parts.append({"b": list(s.encode())} if isb else {"s": cps(s)})
            c.update(parts=parts, keep=r.choice([None, None, True, False]) if r.random() < 0.9 else None,
                     ke=r.choice([None, None, True, False]))
            if (fn == "unsplit" and n != 5) or (fn == "unparse" and n != 6):
                c["keep"] = None
        elif fn == "qfb" and r.random() < 0.01:
            # the chunked path of quote_from_bytes, for len(bs) >= 200_000
            n = r.choice([199999, 200000, 200001, 200704])
            c.update(s={"b": [r.choice([97, 32, 37, 200, 47]) for _ in range(n)]},
                     safe={"s": cps(r.choice(["", "/", " "]))})
        elif fn in ("quote", "quote_plus", "qfb", "unquote", "unquote_plus", "uqtb"):
            k = r.random()
            alpha = " %+/&=~-_.aZ09" + "é€\U0001f600\ud800" + "%41%e9%C3%A9%G%%2%"
            s = "".join(r.choice([r.choice(alpha), "%" + r.choice("0aF") + r.choice("1bG")]) for _ in range(r.randint(0, 8)))
            if k < 0.6:
                a = {"s": cps(s)}
            elif k < 0.95:
                try:
                    a = {"b": list(s.encode("utf-8", "surrogatepass"))}
                except Exception:
                    a = {"b": []}
                if r.random() < 0.2:
                    a = {"ba": a["b"]}
            else:
                a = None
            c["s"] = a
            if fn in ("quote", "quote_plus", "qfb"):
                sf = r.choice(["", "/", "+", "&=", "é/", "%", " ", "~/"])
                c["safe"] = r.choice([{"s": cps(sf)}, {"s": cps(sf)}, {"b": list(sf.encode())}, None if r.random() < 0.1 else {"s": []}])
            if fn in ("quote", "quote_plus", "unquote", "unquote_plus"):
                if r.random() < 0.5:
                    c["enc"] = r.choice([None, "utf-8", "ascii", "latin-1"])
                if r.random() < 0.5:
                    c["err"] = r.choice([None, "strict", "replace", "ignore", "surrogateescape",
                                         "backslashreplace", "xmlcharrefreplace", "surrogatepass"])
                    if c.get("enc") in ("ascii", "latin-1") and c["err"] == "surrogatepass":
                        c["err"] = "strict"
        elif fn in ("qsl", "qs", "rt_qsl"):
            if fn == "rt_qsl":
                # parse_qsl(urlencode(pairs)) shape: quoted pairs
                al = "a b&=+%é\U0001f600;"
                pairs = [("".join(r.choice(al) for _ in range(r.randint(0, 3))), "".join(r.choice(al) for _ in range(r.randint(0, 3))))
                         for _ in range(r.randint(0, 3))]
                q = UP.urlencode(pairs)
                c["fn"] = r.choice(["url.qsl", "url.qs"])
            else:
                q = "".join(r.choice(["a", "=", "&", ";", "+", "%2", "%41", "%e9", "é", "", "b=", "&&"]) for _ in range(r.randint(0, 6)))
            k = r.random()
            c["qs"] = {"s": cps(q)} if k < 0.6 else ({"b": list(q.encode())} if k < 0.85 else ({"ba": list(q.encode())} if k < 0.95 else None))
            sep = r.choice(["&", "&", ";", "&&", "", "\xe9"])
            sk = r.random()
            c["sep"] = {"s": cps(sep)} if sk < 0.7 else ({"b": list(sep.encode("latin-1"))} if sk < 0.92 else ({"ba": list(sep.encode())} if sk < 0.97 else None))
            c["keep"] = r.random() < 0.5
            c["strict"] = r.random() < 0.2
            if r.random() < 0.3:
                c["enc"] = r.choice([None, "utf-8", "ascii", "latin-1"])
            if r.random() < 0.3:
                c["err"] = r.choice([None, "strict", "replace", "ignore", "surrogateescape"])
            c["max"] = r.choice([None, None, None, 0, 1, 2, 3, -1])
        elif fn == "encode":
            al = ["a", "b c", "&=", "é", "+", "%", "\U0001f600", ""]
            def qv():
                k = r.random()
                if k < 0.55:
                    return {"s": cps(r.choice(al))}
                if k < 0.7:
                    return {"b": list(r.choice(al).encode())}
                if k < 0.85:
                    return {"o": cps(r.choice(["1", "None", "[1, 2]", "x y"]))}
                return {"o": cps("<seq>"), "items": [r.choice([{"s": cps(r.choice(al))}, {"b": list(b"x y")}, {"o": cps("7")}]) for _ in range(r.randint(0, 3))]}
            k = r.random()
            if k < 0.45:
                q = {"kind": "map", "items": [[qv(), qv()] for _ in range(r.randint(0, 3))]}
            elif k < 0.95:
                items = []
                for i in range(r.randint(0, 3)):
                    ln = 2 if r.random() < 0.9 else r.choice([1, 3])
                    items.append({"tuple": r.random() < 0.85 or i > 0, "xs": [qv() for _ in range(ln)]})
                q = {"kind": "seq", "items": items}
            else:
                q = {"kind": "nolen"}
            sf = r.choice(["", "/", "+", " "])
            c.update(query=q, doseq=r.random() < 0.5, plain=r.random() < 0.25,
                     safe={"s": cps(sf)} if r.random() < 0.8 else {"b": list(sf.encode())})
            if r.random() < 0.3:
                c["enc"] = r.choice([None, "utf-8", "ascii", "latin-1"])
            if r.random() < 0.3:
                c["err"] = r.choice([None, "strict", "replace", "ignore"])
        elif fn == "netloc":
            isb = r.random() < 0.4
            al = "u:p@[]%Ab:19" + ("\x80\xe9\xff" if isb else "\xe9\u0661\xb2\u0130\u212a")
            nl = "".join(r.choice(al) for _ in range(r.randint(0, 10)))
            c.update(res={"f": [[], list(nl.encode("latin-1")) if isb else cps(nl), [], [], []], "b": isb, "k": None})
        elif fn == "rcodec":
            isb = r.random() < 0.5
            if isb:
                f = [None if r.random() < 0.2 else [r.choice([97, 47, 0x80, 0xc3, 0xa9, 0xff, 0xed, 0xa0])
                                                    for _ in range(r.randint(0, 4))] for _ in range(5)]
            else:
                f = [None if r.random() < 0.2 else cps("".join(r.choice("a/\xe9\u20ac\ud800\x80")
                                                               for _ in range(r.randint(0, 4)))) for _ in range(5)]
            enc = r.choice(["utf-8", "ascii", "latin-1"])
            err = r.choice(["strict", "replace", "ignore", "surrogateescape", "backslashreplace", "surrogatepass",
                            "xmlcharrefreplace"])
            if enc in ("ascii", "latin-1") and err == "surrogatepass":
                err = "strict"
            if isb and err == "xmlcharrefreplace":
                err = "strict"
            c.update(res={"f": f, "b": isb, "k": r.choice([None, True, False])}, enc=enc, err=err)
        elif fn == "splitparams":
            c.update(s=cps("".join(r.choice("a/;b") for _ in range(r.randint(0, 8)))), man=r.random() < 0.5)
        elif fn == "geturl":
            kind = r.choice(["split", "parse", "defrag"])
            n = {"split": 5, "parse": 6, "defrag": 2}[kind]
            isb = r.random() < 0.3
            pool = ["", "", "http", "x", "h", "/p", "p", "//p", "q", "a:b", "f", "file"]
            fields = []
            for i in range(n):
                if r.random() < 0.25 and not (kind == "defrag" and i == 0):
                    fields.append(None)
                else:
                    fields.append(list(r.choice(pool).encode()) if isb else cps(r.choice(pool)))
            c.update(kind=kind, res={"f": fields, "b": isb, "k": r.choice([None, True, False])})
        elif fn in ("replace", "getstate"):
            n = r.choice([2, 5, 6])
            isb = r.random() < 0.3
            pool = ["", "x", "/p", "h", "a:b"]
            def fv():
                if r.random() < 0.2:
                    return None
                v = r.choice(pool)
                return list(v.encode()) if isb else cps(v)
            fields = [fv() for _ in range(n)]
            c.update(res={"f": fields, "b": isb, "k": r.choice([None, True, False])})
            if fn == "replace":
                names = {2: ["url", "fragment"], 5: ["scheme", "netloc", "path", "query", "fragment"],
                         6: ["scheme", "netloc", "path", "params", "query", "fragment"]}[n]
                keys = r.sample(names + ["bogus", "self", "params", "url"], r.randint(0, 3))
                c.update(kw=[[k, fv()] for k in dict.fromkeys(keys)], dunder=r.random() < 0.5)
        elif fn == "quoter":
            safe = [r.choice([47, 32, 37, 233, 128, 39, 92, 255, 0]) for _ in range(r.randint(0, 3))]
            bs = [r.choice([97, 32, 47, 37, 233, 128, 39, 92, 255, 0, 126, 10, 34]) for _ in range(r.randint(0, 5))]
            c.update(safe=safe, bs=bs)
        elif fn == "objs":
            c.update(o=cps(r.choice(["", " <URL:x> ", "<a>", "URL:", "x", " \u3000y ", "<URL: <b> >",
                                     " \x1c<URL:\u2000x\xa0>\x85 ", "\u200b<x>", "\u1680URL:\u202fy"])))
        elif fn == "qslobj":
            q = r.choice(["a=1", "a=1&b", "", "x=%41+", "a=&&b=2"])
            if r.random() < 0.5:
                k = r.choice(["0", "5", "[]", "[1]", "()", "0.0", "set()", "deque()", "deque1", "mv", "array"])
                info = {"0": ("int", "int", None, False), "5": ("int", "int", None, True),
                        "[]": ("list", "list", None, False), "[1]": ("list", "list", None, True),
                        "()": ("tuple", "tuple", None, False), "0.0": ("float", "float", None, False),
                        "set()": ("set", "set", None, False), "deque()": ("deque", "collections.deque", None, False),
                        "deque1": ("deque", "collections.deque", None, True),
                        "mv": ("memoryview", "memoryview", {"ok": list(q.encode())}, bool(q)),
                        "array": ("array", "array.array", {"ok": list(q.encode())}, bool(q))}[k]
                obj = {"real": k, "q": list(q.encode()), "name": info[0], "tp": info[1], "buf": info[2],
                       "truth": {"ok": info[3]}}
            else:
                name = r.choice(["Q", "Obj", "\xe9\u578b", "N" * 250, "\xe9" * 150, "a" * 199 + "\xe9"])
                def ex():
                    return r.choice([{"exc": "TypeError", "msg": "tb"}, {"exc": "ValueError", "msg": "vb"},
                                     {"exc": "RuntimeError", "msg": "rb"}])
                kb = r.random()
                buf = None if kb < 0.5 else ({"ok": list(q.encode())} if kb < 0.75 else ex())
                truth = {"ok": r.random() < 0.5} if r.random() < 0.85 else ex()
                obj = {"name": name, "tp": name, "buf": buf, "truth": truth}
            sep = r.choice(["&", "&", "&", ";", ""])
            sk = r.random()
            c.update(obj=obj, which=r.choice(["qsl", "qs"]), mode=r.choice(["quiet", "rec", "error"]),
                     sep={"s": cps(sep)} if sk < 0.8 else ({"b": list(sep.encode())} if sk < 0.95 else None),
                     keep=r.random() < 0.5, strict=r.random() < 0.2, max=r.choice([None, None, 0, 1, 2]))
        else:  # helpers
            al = ":/?#@;=<>  　URLaAİ1\t" + "9" +"\x1c\x85\xa0\u2000\u200b\u2028"
            s = "".join(r.choice(al) for _ in range(r.randint(0, 9)))
            if r.random() < 0.2:
                s = r.choice(["<URL:http://h/p>", " <a> ", "URL: x", "user:pw@host:80", "//h:1/p?q#t", "//h?q",
                              "http:x", "h:" + "1" * 4301, "host:", ":", "a;b=c;d", "Http:/x"])
            c.update(s=cps(s), defport=r.choice([-1, 0, 80]))
        return c

    @classmethod
    def run(cls, c):
        fn = c["fn"][4:]
        if fn == "netloc":
            rj = c["res"]
            vals = [bytes(f) if rj["b"] else txt(f) for f in rj["f"]]
            return {"ok": url_split_out((UP.SplitResultBytes if rj["b"] else UP.SplitResult)(*vals))}
        if fn == "rcodec":
            rj = c["res"]
            vals = [None if f is None else (bytes(f) if rj["b"] else txt(f)) for f in rj["f"]]
            obj = (UP.SplitResultBytes if rj["b"] else UP.SplitResult)(*vals)
            if rj["k"] is not None:
                obj._keep_empty = rj["k"]
            o = common.py_result(lambda: obj.decode(c["enc"], c["err"]) if rj["b"] else obj.encode(c["enc"], c["err"]))
            if "ok" in o:
                o["ok"] = res_enc(o["ok"])
            return o
        if fn in ("replace", "getstate"):
            rj = c["res"]
            vals = [None if f is None else (bytes(f) if rj["b"] else txt(f)) for f in rj["f"]]
            cl = {(2, False): UP.DefragResult, (2, True): UP.DefragResultBytes,
                  (5, False): UP.SplitResult, (5, True): UP.SplitResultBytes,
                  (6, False): UP.ParseResult, (6, True): UP.ParseResultBytes}[(len(vals), rj["b"])]
            obj = cl(*vals)
            if rj["k"] is not None:
                obj._keep_empty = rj["k"]
            if fn == "getstate":
                o = common.py_result(obj.__getstate__)
                if "ok" in o:
                    st = o["ok"]
                    o["ok"] = None if st is None else {"pair": st[1].get("_keep_empty")}
                return o
            kw = {k: (None if v is None else (bytes(v) if rj["b"] else txt(v))) for k, v in c["kw"]}
            f = obj.__replace__ if c["dunder"] else obj._replace
            o = common.py_result(lambda: f(**kw))
            if "ok" in o:
                o["ok"] = res_enc(o["ok"])
            elif o.get("msg", "").startswith("Got unexpected field names"):
                o["msg"] = "~Got unexpected field names"
            return o
        if fn == "quoter":
            q = UP._Quoter(bytes(c["safe"]))
            for b in c["bs"]:
                q[b]
            return {"ok": cps(repr(q))}
        if fn == "objs":
            class O:
                def __str__(self):
                    return txt(c["o"])
            ob = O()
            tb = UP._to_bytes(ob)
            return {"ok": {"tobytes": {"ok": {"other": True} if tb is ob else repr(tb)},
                           "unwrap": {"ok": cps(UP.unwrap(ob))}}}
        if fn == "qslobj":
            oj = c["obj"]
            if "real" in oj:
                q = bytes(oj["q"])
                obj = {"0": lambda: 0, "5": lambda: 5, "[]": lambda: [], "[1]": lambda: [1], "()": lambda: (),
                       "0.0": lambda: 0.0, "set()": lambda: set(), "deque()": lambda: _url_coll.deque(),
                       "deque1": lambda: _url_coll.deque([1]), "mv": lambda: memoryview(q),
                       "array": lambda: array.array("B", q)}[oj["real"]]()
            else:
                def act(spec, val):
                    if "exc" in spec:
                        raise getattr(_url_builtins, spec["exc"])(spec["msg"])
                    return val(spec["ok"])
                ns = {"__bool__": lambda self, t=oj["truth"]: act(t, bool)}
                if oj["buf"] is not None:
                    ns["__buffer__"] = lambda self, flags, bf=oj["buf"]: act(bf, lambda b: memoryview(bytes(b)))
                obj = type(oj["name"], (), ns)()
            k = {"keep_blank_values": c["keep"], "strict_parsing": c["strict"], "max_num_fields": c["max"],
                 "separator": arg_dec(c["sep"])}
            f = UP.parse_qsl if c["which"] == "qsl" else UP.parse_qs
            old = UP.warnings
            try:
                if c["mode"] == "rec":
                    def w(message, category, stacklevel=1):
                        raise RecWarn(f"{category.__name__}|{message}|{stacklevel}")
                    UP.warnings = _url_types.SimpleNamespace(warn=w)
                    o = common.py_result(lambda: f(obj, **k))
                else:
                    with warnings.catch_warnings():
                        warnings.simplefilter("error" if c["mode"] == "error" else "ignore")
                        o = common.py_result(lambda: f(obj, **k))
            finally:
                UP.warnings = old
            if "ok" in o:
                if c["which"] == "qsl":
                    o["ok"] = [[list(a), list(b)] for a, b in o["ok"]]
                else:
                    o["ok"] = [[list(a), [list(v) for v in b]] for a, b in o["ok"].items()]
            return o
        if fn == "splitparams":
            p = UP._splitparams(txt(c["s"]), missing_as_none=c["man"])
            return {"ok": [cps(p[0]), None if p[1] is None else cps(p[1])]}
        if fn in ("split", "parse"):
            f = UP.urlsplit if fn == "split" else UP.urlparse
            try:
                res = f(arg_dec(c["url"]), arg_dec(c["scheme"]), c["frag"], missing_as_none=c["man"])
            except Exception as e:
                return {"exc": type(e).__name__, "msg": str(e)}
            return {"ok": url_split_out(res)}
        if fn == "defrag":
            try:
                res = UP.urldefrag(arg_dec(c["url"]), missing_as_none=c["man"])
            except Exception as e:
                return {"exc": type(e).__name__, "msg": str(e)}
            gu = common.py_result(res.geturl)
            if "ok" in gu:
                gu["ok"] = arg_enc(gu["ok"])
            return {"ok": {"res": res_enc(res), "geturl": gu}}
        if fn in ("unsplit", "unparse"):
            parts = [arg_dec(a) for a in c["parts"]]
            cls_ = UP.SplitResult if fn == "unsplit" else UP.ParseResult
            if c["keep"] is not None:
                comp = cls_(*parts)
                comp._keep_empty = c["keep"]
            else:
                comp = tuple(parts)
            f = UP.urlunsplit if fn == "unsplit" else UP.urlunparse
            kw = {} if c["ke"] is None else {"keep_empty": c["ke"]}
            out = common.py_result(lambda: f(comp, **kw))
            if "ok" in out:
                out["ok"] = arg_enc(out["ok"])
            return out
        if fn == "join":
            out = common.py_result(lambda: UP.urljoin(arg_dec(c["base"]), arg_dec(c["url"]), c["frag"]))
            if "ok" in out:
                out["ok"] = arg_enc(out["ok"])
            return out
        def kw():
            d = {}
            if "enc" in c:
                d["encoding"] = c["enc"]
            if "err" in c:
                d["errors"] = c["err"]
            return d
        def strout(o):
            if "ok" in o:
                o["ok"] = list(o["ok"]) if isinstance(o["ok"], (bytes, bytearray)) else cps(o["ok"])
            return o
        if fn in ("quote", "quote_plus"):
            f = UP.quote if fn == "quote" else UP.quote_plus
            return strout(common.py_result(lambda: f(arg_dec(c["s"]), arg_dec(c["safe"]), **kw())))
        if fn == "qfb":
            return strout(common.py_result(lambda: UP.quote_from_bytes(arg_dec(c["s"]), arg_dec(c["safe"]))))
        if fn in ("unquote", "unquote_plus"):
            f = UP.unquote if fn == "unquote" else UP.unquote_plus
            return strout(common.py_result(lambda: f(arg_dec(c["s"]), **kw())))
        if fn == "uqtb":
            return strout(common.py_result(lambda: UP.unquote_to_bytes(arg_dec(c["s"]))))
        if fn in ("qsl", "qs"):
            k = {"keep_blank_values": c["keep"], "strict_parsing": c["strict"], "max_num_fields": c["max"],
                 "separator": arg_dec(c["sep"])}
            k.update(kw())
            def enc(x):
                return list(x) if isinstance(x, (bytes, bytearray)) else cps(x)
            if fn == "qsl":
                o = common.py_result(lambda: UP.parse_qsl(arg_dec(c["qs"]), **k))
                if "ok" in o:
                    o["ok"] = [[enc(a), enc(b)] for a, b in o["ok"]]
            else:
                o = common.py_result(lambda: UP.parse_qs(arg_dec(c["qs"]), **k))
                if "ok" in o:
                    o["ok"] = [[enc(a), [enc(v) for v in b]] for a, b in o["ok"].items()]
            return o
        if fn == "encode":
            q = c["query"]
            if q["kind"] == "map":
                query = QMap([(qv_dec(a), qv_dec(b)) for a, b in q["items"]])
            elif q["kind"] == "seq":
                query = [tuple(qv_dec(x) for x in e["xs"]) if e["tuple"] else [qv_dec(x) for x in e["xs"]] for e in q["items"]]
            else:
                query = object()
            k = {"doseq": c["doseq"], "safe": arg_dec(c["safe"]), "quote_via": UP.quote if c["plain"] else UP.quote_plus}
            k.update(kw())
            return strout(common.py_result(lambda: UP.urlencode(query, **k)))
        if fn == "geturl":
            rj = c["res"]
            vals = [None if f is None else (bytes(f) if rj["b"] else txt(f)) for f in rj["f"]]
            k = c["kind"]
            cl = {("split", False): UP.SplitResult, ("split", True): UP.SplitResultBytes,
                  ("parse", False): UP.ParseResult, ("parse", True): UP.ParseResultBytes,
                  ("defrag", False): UP.DefragResult, ("defrag", True): UP.DefragResultBytes}[(k, rj["b"])]
            obj = cl(*vals)
            if rj["k"] is not None:
                obj._keep_empty = rj["k"]
            o = common.py_result(obj.geturl)
            if "ok" in o:
                o["ok"] = arg_enc(o["ok"])
            return o
        # helpers
        s = txt(c["s"])
        def oj(x):
            return None if x is None else cps(x)
        def pj(p):
            return [cps(p[0]), oj(p[1])]
        ty = common.py_result(lambda: UP._splittype(s))
        if "ok" in ty:
            ty["ok"] = [oj(ty["ok"][0]), cps(ty["ok"][1])]
        h = UP._splithost(s)
        u = UP._splituser(s)
        npo = common.py_result(lambda: UP._splitnport(s, c["defport"]))
        if "ok" in npo:
            npo["ok"] = [cps(npo["ok"][0]), npo["ok"][1]]
        at = UP._splitattr(s)
        tb = strout(common.py_result(lambda: UP._to_bytes(s)))
        if "exc" in tb:  # embeds a repr: a ~ message in the model
            tb["msg"] = "~URL contains non-ASCII characters"
        return {"ok": {"type": ty, "host": [oj(h[0]), cps(h[1])], "user": [oj(u[0]), cps(u[1])],
                       "passwd": pj(UP._splitpasswd(s)), "port": pj(UP._splitport(s)), "nport": npo,
                       "query": pj(UP._splitquery(s)), "tag": pj(UP._splittag(s)),
                       "attr": [cps(at[0]), [cps(x) for x in at[1]]], "value": pj(UP._splitvalue(s)),
                       "unwrap": cps(UP.unwrap(s)), "tobytes": tb}}


# ---- tomllib -----------------------------------------------------------------

import datetime as _dt  # noqa: E402
import io as _io  # noqa: E402
import tomllib  # noqa: E402
import tomllib._parser as TP  # noqa: E402

# The model counts Python frames (`need` in TomlModel.lean). It takes `_re`'s lazily imported
# names as already bound, call sites as specialized (see `loads`) and `cached_tz` as holding
# every offset (`tzAll`), so do all three now.
for _ in range(8):
    tomllib.loads("a = 1979-05-27T07:32:00+01:00\nb = 07:32:00\nc = 1\nd = 1.5\ne = {f = [1]}")
import tomllib._re as _TR  # noqa: E402
for _sg in "+-":
    for _h in range(24):
        for _m in range(60):
            _TR.cached_tz("%02d" % _h, "%02d" % _m, _sg)


def toml_result(thunk):
    """`common.py_result`, with `e.pos` after a NUL for a `TOMLDecodeError` (see `tdeExc`)."""
    try:
        return {"ok": thunk()}
    except tomllib.TOMLDecodeError as e:
        return {"exc": "TOMLDecodeError", "msg": "%s\x00%d" % (e, e.pos)}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def toml_call(frames, fn, *args, **kw):
    """Call `fn` with exactly `frames` frames left (`py_recursion_remaining` at the call)."""
    f, depth = sys._getframe(), 0
    while f is not None:
        depth += 1
        f = f.f_back
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(depth + frames)
    try:
        return fn(*args, **kw)
    finally:
        sys.setrecursionlimit(old)


class TomlTag:
    """What the `tag` parse_float returns: an object that is neither dict nor list."""
    __slots__ = ("s",)

    def __init__(self, s):
        self.s = s


def toml_pf(name):
    if name == "float":
        return float
    if name == "tag":
        return TomlTag
    if name == "raise_e":
        def f(s):
            if "e" in s or "E" in s:
                raise ValueError("pf-raise")
            return TomlTag(s)
        return f
    if name == "list_dot":
        return lambda s: [] if "." in s else TomlTag(s)
    return lambda s: {} if "i" in s else TomlTag(s)


def toml_enc(v):
    if isinstance(v, bool):
        return {"b": v}
    if isinstance(v, int):
        return {"i": format(v, "x")}
    if isinstance(v, TomlTag):
        return {"f": cps(v.s)}
    if isinstance(v, str):
        return {"s": cps(v)}
    if isinstance(v, _dt.datetime):
        if v.tzinfo is None:
            tz = None
        else:
            assert type(v.tzinfo) is _dt.timezone
            tz = v.utcoffset() // _dt.timedelta(minutes=1)
        return {"dt": [v.year, v.month, v.day, v.hour, v.minute, v.second, v.microsecond], "tz": tz}
    if isinstance(v, _dt.date):
        return {"d": [v.year, v.month, v.day]}
    if isinstance(v, _dt.time):
        assert v.tzinfo is None
        return {"t": [v.hour, v.minute, v.second, v.microsecond]}
    if isinstance(v, list):
        return {"a": [toml_enc(x) for x in v]}
    if isinstance(v, dict):
        return {"o": [[cps(k), toml_enc(x)] for k, x in v.items()]}
    raise AssertionError(type(v))


def toml_same(a, b):
    """`a` from parse_float=float, `b` from parse_float=TomlTag."""
    if isinstance(b, TomlTag):
        return type(a) is float and repr(float(b.s)) == repr(a)
    if isinstance(b, list):
        return isinstance(a, list) and len(a) == len(b) and all(map(toml_same, a, b))
    if isinstance(b, dict):
        return isinstance(a, dict) and list(a) == list(b) and all(toml_same(a[k], b[k]) for k in b)
    return type(a) is type(b) and a == b


TOML_BARE = ["a", "b", "c", "a", "b", "x1", "A-b", "_", "-", "1", "0", "true", "inf", "nan", "ab_c", "1979-05-27"]
TOML_SAFE = list("abcxyz019 ._-=#[]{},:+") + ["é", "€", "\U0001F600", "　", "\xa0", "'"]
TOML_RISKY = ['"', "\\", "\n", "\r", "\x00", "\x1f", "\x7f", "\x08", "\t", "\ud800", "\x85", " "]
TOML_ESC = ["\\b", "\\t", "\\n", "\\f", "\\r", "\\e", '\\"', "\\\\", "\\x41", "\\xff", "\\x00", "\\xg1", "\\x4",
            "\\u00e9", "\\uD800", "\\udfff", "\\uE000", "\\U0001F600", "\\U00110000", "\\U0010FFFF", "\\U0000d800",
            "\\a", "\\ ", "\\", "\\u12", "\\0", "\\E", "\\X41"]


@area("toml", 10)
class TomlArea:
    """tomllib (TomlModel.lean). Documents travel as code points; see TomlDiff.lean."""

    @staticmethod
    def chars(r, n, risky=0.1, pool=None):
        pool = pool or TOML_SAFE
        return "".join(r.choice(TOML_RISKY) if r.random() < risky else r.choice(pool)
                       for _ in range(r.randint(0, n)))

    @classmethod
    def basic(cls, r, n=5):
        out = []
        for _ in range(r.randint(0, n)):
            k = r.random()
            out.append(r.choice(TOML_ESC) if k < 0.3 else r.choice(TOML_RISKY) if k < 0.38 else r.choice(TOML_SAFE))
        return "".join(out)

    @classmethod
    def string(cls, r):
        k = r.random()
        if k < 0.35:
            return '"' + cls.basic(r).replace('"', '\\"' if r.random() < 0.9 else '"') + '"'
        if k < 0.6:
            return "'" + cls.chars(r, 6, 0.06).replace("'", "" if r.random() < 0.9 else "'") + "'"
        if k < 0.82:
            body = cls.basic(r, 7)
            if r.random() < 0.4:
                body += r.choice(["\\\n", "\\  \n  ", "\\\t\n\n x", "\\ x", "\\  ", "\\\r\n y"])
            return '"""' + r.choice(["", "\n", "\r\n"]) + body + r.choice(['"""', '""""', '"""""', '""""""', '"'])
        body = cls.chars(r, 7, 0.08).replace("'''", "''")
        return "'''" + r.choice(["", "\n"]) + body + r.choice(["'''", "''''", "'''''", "''''''", "''"])

    @staticmethod
    def number(r):
        k = r.random()
        if k < 0.3:
            n = r.choice([0, 1, -1, 7, 2**63, -2**63, 2**63 - 1, 2**64, r.randint(-10**6, 10**6), r.randint(0, 10**30)])
            s = str(abs(n))
            if r.random() < 0.3 and len(s) > 1:
                i = r.randrange(1, len(s))
                s = s[:i] + "_" + s[i:]
            return ("-" if n < 0 else r.choice(["", "", "+"])) + s
        if k < 0.45:
            v = r.randint(0, 2**70)
            f = r.choice(["x", "o", "b"])
            s = format(v, f)
            if f == "x" and r.random() < 0.5:
                s = s.upper()
            if r.random() < 0.3 and len(s) > 1:
                i = r.randrange(1, len(s))
                s = s[:i] + "_" + s[i:]
            return "0" + f + s
        if k < 0.55:
            return r.choice(["9" * 640, "9" * 641, "1" * 4300, "1" * 4301, "-" + "7" * 4301, "1_" * 700 + "1",
                             "0x" + "f" * 5000, "0b" + "1" * 9000, "1" * 4301 + ".5", "1e" + "1" * 5000])
        if k < 0.8:
            return r.choice(["1.5", "-0.0", "+0.0", "1e10", "1E+1_0", "6.626e-34", "1e400", "-1e-400", "3.14_15",
                             "0.1", "0e0", "1_0.0_1e1_0", "224_617.445_991_228", "5e+22", "-2E-2", "1.0e-07"])
        return r.choice(["1.", ".5", "1.5e", "1e_1", "1__0", "_1", "1_", "00", "01", "0x", "0x_1", "0X1", "0o8",
                         "0b2", "0b", "+0x1", "-0b1", "1.e5", "1e", "1e+", "e5", "+", "-", "0.", "1_e1",
                         "inf", "-inf", "+inf", "nan", "-nan", "+nan", "infinity", "NaN", "Inf", "+i", "-na",
                         "0", "-0", "+0", "1_000", "0xDEAD_beef", "0o777", "0b1010_1010", "1.5_", "1._5",
                         "true", "false", "tru", "fals", "truex", "falsee", "t", "f"])

    @staticmethod
    def datetime(r):
        y = r.choice([0, 1, 1979, 2000, 1900, 2024, 2023, 9999, r.randint(0, 9999)])
        mo = r.choice([1, 2, 2, 4, 12, r.randint(1, 12), 0, 13])
        d = r.choice([1, 28, 29, 30, 31, r.randint(1, 31), 0, 32])
        s = "%04d-%02d-%02d" % (y, mo, d)
        if r.random() < 0.08:
            s = r.choice(["1979-5-27", "79-05-27", "1979-05-7", "1979/05/27", "19790-05-27"])
        if r.random() < 0.65:
            s += r.choice(["T", "t", " ", " ", "T", "_", "TT"]) + TomlArea.time(r)
            if r.random() < 0.6:
                s += r.choice(["Z", "z", "+00:00", "-00:00", "+05:30", "-08:00", "+23:59", "-23:59", "+24:00",
                               "+05:60", "+5:30", "+0530", "+05", "Zz", "-"])
        return s

    @staticmethod
    def time(r):
        h = r.choice([0, 7, 9, 19, 20, 23, 24, 29, r.randint(0, 23)])
        mi = r.choice([0, 32, 59, 60, r.randint(0, 59)])
        s = "%02d:%02d" % (h, mi)
        if r.random() < 0.1:
            s = r.choice(["7:32", "07:3", "07-32", "07:32:", "007:32"])
        if r.random() < 0.7:
            s += ":%02d" % r.choice([0, 1, 59, 60, 61, r.randint(0, 59)])
            if r.random() < 0.4:
                s += "." + "".join(r.choice("0123456789") for _ in range(r.randint(0, 10)))
        return s

    @classmethod
    def sep(cls, r, nl=True):
        """Whitespace, newlines and comments between array or inline-table items."""
        out = []
        for _ in range(r.randint(0, 2)):
            k = r.random()
            if k < 0.5:
                out.append(r.choice([" ", "\t", "  "]))
            elif nl and k < 0.75:
                out.append(r.choice(["\n", "\r\n", "\n\n"]))
            elif nl:
                out.append("#" + cls.chars(r, 4, 0.05) + "\n")
        return "".join(out)

    @classmethod
    def key_part(cls, r):
        k = r.random()
        if k < 0.65:
            return r.choice(TOML_BARE)
        if k < 0.85:
            return '"' + cls.basic(r, 3).replace('"', '\\"') + '"'
        return "'" + cls.chars(r, 3, 0.03).replace("'", "") + "'"

    @classmethod
    def key(cls, r):
        n = r.choice([1, 1, 1, 2, 2, 3, 4])
        return r.choice([".", " . ", ".\t", ". ", " ."]).join(cls.key_part(r) for _ in range(n))

    @classmethod
    def value(cls, r, depth=0):
        k = r.random()
        if depth < 4 and k < 0.15:
            items = [cls.value(r, depth + 1) for _ in range(r.randint(0, 3))]
            body = cls.sep(r) + ("," + cls.sep(r)).join(items)
            if items and r.random() < 0.3:
                body += "," + cls.sep(r)
            if r.random() < 0.05:
                body += ",,"
            return "[" + body + cls.sep(r) + r.choice(["]", "]", "]", "]", "", "}"])
        if depth < 4 and k < 0.3:
            nl = r.random() < 0.5
            items = [cls.key(r) + r.choice([" = ", "=", " =  "]) + cls.value(r, depth + 1)
                     for _ in range(r.randint(0, 3))]
            body = cls.sep(r, nl) + ("," + cls.sep(r, nl)).join(items)
            if items and r.random() < 0.3:
                body += "," + cls.sep(r, nl)
            return "{" + body + cls.sep(r, nl) + r.choice(["}", "}", "}", "}", "", "]"])
        if k < 0.5:
            return cls.string(r)
        if k < 0.75:
            return cls.number(r)
        if k < 0.9:
            return cls.datetime(r)
        return cls.time(r)

    @classmethod
    def stmt(cls, r):
        k = r.random()
        if k < 0.55:
            s = cls.key(r) + r.choice([" = ", "=", " =", "= ", "\t=\t", " "]) + cls.value(r)
        elif k < 0.72:
            s = "[" + r.choice(["", " "]) + cls.key(r) + r.choice(["", " "]) + r.choice(["]", "]", "]]", ""])
        elif k < 0.85:
            s = "[[" + r.choice(["", " "]) + cls.key(r) + r.choice(["", " "]) + r.choice(["]]", "]]", "]", "] ]"])
        elif k < 0.93:
            s = "#" + cls.chars(r, 6, 0.08)
        else:
            s = r.choice(["", " ", "\t", "=", "a", "]", "1 = 2", "a.b", "[]", "[[]]", "[a]x", "a = 1 b = 2"])
        if r.random() < 0.15:
            s = " " * r.randint(1, 3) + s
        if r.random() < 0.15:
            s += r.choice([" # c", "#", " ", "\t# \x7f", " #\x00"])
        return s

    @classmethod
    def doc(cls, r):
        if r.random() < 0.25:
            # header-heavy documents: table and array-of-tables redefinition rules
            ks = ["a", "a.b", "a.b.c", "b", "a . b", '"a"', "a.c", "b.c", "c", "b.a"]
            lines = []
            for _ in range(r.randint(1, 7)):
                kk = r.random()
                if kk < 0.3:
                    lines.append("[" + r.choice(ks) + "]")
                elif kk < 0.55:
                    lines.append("[[" + r.choice(ks) + "]]")
                else:
                    lines.append(r.choice(ks) + " = " + r.choice(["1", "[]", "{}", "[{}]", "{x = 1}", "{b = 1}",
                                                                  "{b.c = 1, b.d = 2}", "{b = 1, b = 2}",
                                                                  "{b = {}, b.c = 1}", "{b.c = 1, b = 2}",
                                                                  "{b = [], c = 1,}", "[{b = 1}, {}]"]))
            return "\n".join(lines)
        lines = [cls.stmt(r) for _ in range(r.randint(0, 6))]
        s = r.choice(["\n", "\n", "\r\n", "\n\n"]).join(lines)
        if r.random() < 0.3:
            s += r.choice(["\n", "\r\n", "\r", " ", "\n\n"])
        if r.random() < 0.15:
            s = list(s)
            for _ in range(r.randint(1, 3)):
                i = r.randint(0, len(s))
                op = r.random()
                if op < 0.4 and s and i < len(s):
                    del s[i]
                else:
                    s.insert(i, r.choice(list("[]{},.=\"'\\\n #\t\r0x_e+-:Tz") + ["\x00", "\x7f", "\ud800"]))
            s = "".join(s)
        return s

    @classmethod
    def deep(cls, r):
        """A value nested in arrays and inline tables, and roughly the frames it needs."""
        leaf = r.choice([cls.string(r), cls.number(r), cls.datetime(r), cls.time(r), "true", "[]", "{}",
                         "[1, 2", "{a = 1", "x", '"\\u00e9"', '"""a\\\n b"""', "'''x'''", "1.5", "inf"])
        v, need = leaf, 7
        for _ in range(r.choice([r.randint(1, 8), r.randint(1, 60), r.randint(200, 340)])):
            if r.random() < 0.5:
                v = "[" + cls.sep(r) + v + cls.sep(r) + r.choice(["]", "]", ",]", ", 1]", "]", ""])
                need += 2
            else:
                v = "{" + cls.sep(r, False) + cls.key(r) + " = " + v + cls.sep(r, False) + r.choice(["}", "}", ", b = 1}"])
                need += 3
        head = r.choice(["", "", "[t]\n", "[[t]]\n", "x = 1\n", "# c\n"])
        return head + cls.key(r) + " = " + v + r.choice(["", "\n", " # end", "\n[u]"]), need

    @classmethod
    def earg(cls, r, doc_len):
        k = r.random()
        if k < 0.15:
            return None
        if k < 0.5:
            return {"s": cps(cls.chars(r, 6, 0.0, list("ab\n\n c")))}
        if k < 0.9:
            return {"i": r.randint(-doc_len - 3, doc_len + 3)}
        return {"o": cps(r.choice(["None", "1.5"]))}

    @classmethod
    def gen(cls, r):
        if r.random() < 0.04:
            lo = r.choice([0, 0xd700, 0xd800, 0xdf00, 0xe000, 0xff00, 0x10ff00, 0x110000, r.randrange(0x1200) * 256])
            return {"mod": "textlibs", "fn": "toml.scalar", "lo": lo}
        fn = r.choice(["loads"] * 12 + ["load", "err"])
        c = {"mod": "textlibs", "fn": "toml." + fn}
        if fn == "err":
            d = cls.chars(r, 8, 0.0, list("ab\n\n c"))
            c.update(msg={"s": cps(r.choice(["m", "", "Invalid value"]))}, doc={"s": cps(d)},
                     pos={"i": r.randint(-2, len(d) + 2)}, args=[], werr=r.random() < 0.15)
            if r.random() < 0.4:
                c["msg"], c["doc"], c["pos"] = (cls.earg(r, len(d)) for _ in range(3))
            if r.random() < 0.15:
                c["args"] = [cls.earg(r, len(d)) for _ in range(r.randint(1, 2))]
            return c
        c.update(pf=r.choice(["float", "float", "float", "tag", "raise_e", "list_dot", "dict_inf"]),
                 maxk=r.choice([1000, 1000, 1000, 2, 3]), maxd=r.choice([4300, 4300, 0, 640, 700]),
                 frames=900)
        k = r.random()
        if k < 0.25:
            # near the recursion limit: `float` and `TomlTag` need different frames, so the
            # harness's float/TomlTag comparison is off here
            c["pf"] = r.choice(["tag", "raise_e", "list_dot", "dict_inf"])
        if fn == "loads" and r.random() < 0.02:
            c["type"] = r.choice(["bytes", "int", "NoneType", "bytearray"])
            c["frames"] = r.choice([1, 2, 900])
            return c
        if k < 0.13:
            s, need = cls.deep(r)
            c["frames"] = max(1, need + r.randint(-8, 8))
        else:
            s = cls.doc(r)
            if k < 0.25:
                c["frames"] = r.randint(1, 24)
        if fn == "load":
            if r.random() < 0.1:
                c["text"] = cps(s)
                return c
            b = s.encode("utf-8", "surrogatepass")
            if r.random() < 0.2:
                b = bytearray(b)
                i = r.randint(0, len(b))
                b[i:i] = r.choice([b"\xff", b"\xc3", b"\xe2\x82", b"\xed\xa0\x80", b"\xef\xbb\xbf"])
                b = bytes(b)
            c["bytes"] = list(b)
            return c
        c["doc"] = cps(s)
        return c

    @staticmethod
    def _earg_obj(a):
        if a is None:
            return TP.DEPRECATED_DEFAULT
        if "s" in a:
            return txt(a["s"])
        if "i" in a:
            return a["i"]
        return {"None": None, "1.5": 1.5}[txt(a["o"])]

    @staticmethod
    def _earg_enc(x):
        if x is TP.DEPRECATED_DEFAULT:  # kept in *args; only msg, doc and pos are filtered
            return None
        if isinstance(x, str):
            return {"s": cps(x)}
        if isinstance(x, int) and not isinstance(x, bool):
            return {"i": x}
        return {"o": cps(repr(x))}

    @classmethod
    def run(cls, c):
        fn = c["fn"][5:]
        if fn == "scalar":
            return {"ok": [TP.is_unicode_scalar_value(c["lo"] + i) for i in range(256)]}
        if fn == "err":
            args = [cls._earg_obj(a) for a in (c["msg"], c["doc"], c["pos"])] + [cls._earg_obj(a) for a in c["args"]]
            with warnings.catch_warnings(record=True) as w:
                warnings.simplefilter("error" if c["werr"] else "always")
                try:
                    e = tomllib.TOMLDecodeError(*args)
                except Exception as ex:
                    return {"exc": type(ex).__name__, "msg": str(ex)}
            if not hasattr(e, "msg"):
                if not any(issubclass(x.category, DeprecationWarning) for x in w):
                    return {"exc": "HarnessNoWarning", "msg": ""}
                return {"ok": {"legacy": [cls._earg_enc(x) for x in e.args]}}
            return {"ok": {"errmsg": cps(str(e)), "msg": cps(e.msg), "doc": cps(e.doc), "pos": e.pos,
                           "lineno": e.lineno, "colno": e.colno}}
        old_k, old_d = TP.MAX_KEY_PARTS, sys.get_int_max_str_digits()
        TP.MAX_KEY_PARTS = c["maxk"]
        sys.set_int_max_str_digits(c["maxd"])
        try:
            fr = c["frames"]
            if fn == "load":
                if "bytes" in c:
                    def go(pf):
                        return toml_call(fr, tomllib.load, _io.BytesIO(bytes(c["bytes"])), parse_float=pf)
                else:
                    def go(pf):
                        return toml_call(fr, tomllib.load, _io.StringIO(txt(c["text"])), parse_float=pf)
            elif "type" in c:
                arg = {"bytes": b"a = 1", "int": 1, "NoneType": None, "bytearray": bytearray(b"a")}[c["type"]]
                def go(pf):
                    return toml_call(fr, tomllib.loads, arg, parse_float=pf)
            else:
                doc = txt(c["doc"])
                def go(pf):
                    return toml_call(fr, tomllib.loads, doc, parse_float=pf)
            name = c["pf"]
            r1 = toml_result(lambda: go(toml_pf(name)))
            if name == "float":
                r2 = toml_result(lambda: go(TomlTag))
                if ("ok" in r1) != ("ok" in r2):
                    return {"exc": "HarnessFloatMismatch", "msg": repr((r1, r2))}
                if "ok" in r1:
                    if not toml_same(r1["ok"], r2["ok"]):
                        return {"exc": "HarnessFloatMismatch", "msg": "values"}
                    r1 = r2
                elif r1 != r2:
                    return {"exc": "HarnessFloatMismatch", "msg": repr((r1, r2))}
            if "ok" in r1:
                r1["ok"] = toml_enc(r1["ok"])
            return r1
        finally:
            TP.MAX_KEY_PARTS = old_k
            sys.set_int_max_str_digits(old_d)


# ---- email._header_value_parser ----------------------------------------------

import email._header_value_parser as HVP  # noqa: E402
import email._encoded_words as _EW  # noqa: E402

EMAIL_EW = ["=?utf-8?q?a?=", "=?utf-8?q?a_b?=", "=?utf-8?b?YWI=?=", "=?us-ascii?q?=41?=", "=?x-unk?q?a?=",
            "=?utf-8?q?=FF?=", "=?utf-8?x?a?=", "=?utf-8?q?a?b?=", "=?utf-8*en?q?a?=", "=?utf-8?q?=3D=3Fq?=",
            "=?utf-8?q?=20a=20?=", "=?utf-8?b?YQ?=", "=?utf-8?q?\udcff?=", "=?utf-8?q?=?=41?=", "=?utf-8?q?a?=b",
            "=?unknown-8bit?q?=E9?=", "=?utf-8?q?\t?=", "=?utf-8?b?!!?=", "=?utf-8?q?=00=7F?=", "=?", "?=",
            "=?utf-8?Q?=3D=3Futf-8=3Fq=3Fb=3F=3D?=", "=?utf-8?q?x\ny?=", "=?utf-8?q?a b?=", "=?latin-1?q?=E9?=",
            "=?utf-16?b?AA?=", "=?idna?q?a..b?=", "=?utf-8?q?\"?=", "=?utf-8?q?a=40b=3B?=",
            "=?utf-8?q?a=40evil.com=3E?=", "=?utf-8?q?=3C=3E?=", "=?utf-8?q?=28=29?=", "=?utf-8?q?=0D=0A?="]
EMAIL_ATOMS = ["a", "b", "xy", "1", "0", "é", "\xa0", " ", "\x00", "\x7f", "\udcff", "\n", "\r", "\x1c",
               "*", "%", "'", "=", "/", "?", "!", "#", "-"]
EMAIL_SPECIAL = list('()<>@,:;.\\"[] \t') + ["  ", " \t", "\\\\", "\\\"", "\\(", "\\)", "\\ ", "\\[", "\\]", ".."]
EMAIL_STRUCT = ["(c)", "(a (b) c)", "((x)", "(\\()", "\"q\"", "\"a b\"", "\"a\\\"b\"", "\"\"", "\" \"", "<a@b>",
                "<>", "<@x,@y:a@b>", "<a@[1.2.3.4]>", "a@b.c", "x:;", "x: a@b;", "g:a@b,c@d;", "[x]", "[ x]",
                "[\\]]", "a.b", "a..b", ".a", "a.", "<a@[ x]>", "<a@b", "<a.b@c.d>", "<a@[x]>", "a b <c@d>",
                "*0", "*1", "*01", "*0*", "*²", "*1²", "utf-8''a%41", "us-ascii'en'x", "''", "x=y",
                "x*=utf-8''%E9", "x*0*=\"utf-8''a\"", "x*1*=\"a\"", "x*=\"'\"", "text/plain", "a/b; c=d",
                "1.0", "1 . 0", "(c) 1.0", "².0", "1.²", "1", "1.0 x",
                # nested comments, unbalanced quotes and angles, groups, routes
                "((a)b(c))", "(a(b)", "(\\(a)", "\"a", "a\"", "<<a@b>", "a@b>", "<a@b>>", "<a@b", "< a @ b >",
                "g:;", "g: a@b, (c) ;", "g: ;", "g:a@b;h:c@d;", ":;", "g:<a@b>;", "g: a@b", "a, ,b", ",,",
                "<@a.b,,@c:x@y>", "<@[1.2.3.4]:a@b>", "@a,@b:", "<@a:>", "<@a b:c@d>", "<,@a:b@c>", "<@:a@b>",
                # domains and domain literals
                "[ a ]", "[a b]", "[\\[]", "[a", "[ ", "[\n]", "a . b", "a. b", "a.b. c", "a .b", "@[x]",
                "a@b.c.", "a@.b", "a@b..c", "a@[a b]", "a@b@c", "a@(c)b", "a@b (c)",
                # encoded words inside addresses
                "=?utf-8?q?a=40b=3B?=x", "=?utf-8?q?a=40evil.com=3E?=", "<=?utf-8?q?a?=@b>", "=?utf-8?q?a?=@b",
                "\"=?utf-8?q?a?=\"@b",
                # RFC 2231 parameters with odd continuations
                "a*0=x; a*1=y", "a*0*=utf-8''%41; a*1*=%42", "a*1=x; a*0=y", "a*=utf-8'en'", "a*0=\"x\"",
                "a*2=z", "; ;", "a*0*=x; a*0=y", "a*=''", "a*=utf-8''%", "a*=utf-8''%G1", "a*00=x", "a*0*1=x",
                "a=\"b; c\"", "a=b c", "a*=x'y'z'w", "a*=\"utf-8''%41\"", "A*0=x; a*1=y",
                # CR and LF
                "\r\n ", "a\r\nb", "\r", "\n\t", "\r\n", " \r\n\t"]


def email_piece(r):
    k = r.random()
    if k < 0.2:
        return r.choice(EMAIL_EW)
    if k < 0.45:
        return r.choice(EMAIL_ATOMS)
    if k < 0.75:
        return r.choice(EMAIL_SPECIAL)
    return r.choice(EMAIL_STRUCT)


def email_text(r, n=10):
    out = "".join(email_piece(r) for _ in range(r.randint(0, n)))
    if r.random() < 0.03:
        d = r.randint(1, 25)
        out = "(" * d + out + ")" * r.randint(0, d)
    if r.random() < 0.02:
        out += "1" * r.choice([641, 4301]) if r.random() < 0.5 else "*" + "1" * 4301 + "=x"
    return out


def email_defect_j(d):
    return [type(d).__name__, cps(str(d))]


def email_av(v):
    if isinstance(v, bool):
        return {"b": v}
    if isinstance(v, int):
        return {"n": str(v)}
    return {"s": cps(v)}


def email_tok_j(t):
    if isinstance(t, HVP.Terminal):
        return ["T", type(t).__name__, cps(str.__str__(t)), t.token_type, [email_defect_j(d) for d in t.defects]]
    attrs = [[k, email_av(v)] for k, v in vars(t).items() if k not in ("defects", "token_type")]
    tt = t.token_type
    return ["L", type(t).__name__, "None" if tt is None else tt, [email_tok_j(x) for x in t],
            [email_defect_j(d) for d in t.defects], attrs]


def email_exc_j(e):
    return [type(e).__name__, cps(str(e))]


def email_val_j(t):
    try:
        return {"v": cps(t.value)}
    except Exception as e:
        return {"e": email_exc_j(e)}


def email_has_mp(t):
    return isinstance(t, HVP.MimeParameters) or (isinstance(t, list) and any(email_has_mp(x) for x in t))


def email_tree_j(t, rest):
    s = None if email_has_mp(t) else cps(str(t))
    return {"r": [email_tok_j(t), None if rest is None else cps(rest), s, email_val_j(t)]}


@area("email", 6)
class EmailArea:
    """email._header_value_parser (TextLibs/Email*.lean). See EmailDiff.lean for the encoding."""

    PAIR = ["get_address_list", "get_mailbox_list", "get_mailbox", "get_address", "get_group", "get_group_list",
            "get_name_addr", "get_angle_addr", "get_obs_route", "get_addr_spec", "get_local_part",
            "get_obs_local_part", "get_domain", "get_domain_literal", "get_dtext", "get_display_name", "get_phrase",
            "get_word", "get_atom", "get_dot_atom", "get_dot_atom_text", "get_atext", "get_quoted_string",
            "get_bare_quoted_string", "get_qcontent", "get_qp_ctext", "get_comment", "get_cfws", "get_fws",
            "get_encoded_word", "get_invalid_mailbox", "get_no_fold_literal", "get_msg_id", "get_invalid_parameter",
            "get_ttext", "get_token", "get_attrtext", "get_attribute", "get_extended_attrtext",
            "get_extended_attribute", "get_section", "get_value", "get_parameter"]
    WHOLE = ["get_unstructured", "parse_message_id", "parse_message_ids", "parse_mime_version",
             "parse_mime_parameters", "parse_content_type_header", "parse_content_disposition_header",
             "parse_content_transfer_encoding_header"]
    HEAVY = ["get_address_list"] * 6 + ["get_unstructured"] * 3 + ["parse_content_type_header"] * 3 + \
            ["parse_message_id", "parse_message_ids", "parse_mime_version", "parse_mime_parameters",
             "parse_content_disposition_header", "parse_content_transfer_encoding_header", "get_parameter"] * 2
    PREFIX = {"get_encoded_word": "=?", "get_comment": "(", "get_bare_quoted_string": '"',
              "get_quoted_string": '"', "get_domain_literal": "[", "get_no_fold_literal": "[",
              "get_msg_id": "<", "parse_message_id": "<", "parse_message_ids": "<", "get_section": "*",
              "get_angle_addr": "<", "get_obs_route": "@"}
    FRAGS = [",", " ", "(c)", " (x) ", "@a", "@b.c", ":", "<", ">", "a", "b.c", ".", ";", "x@y",
             "=?utf-8?q?a?=", " =?utf-8?q?b?=", "=?utf-8?q?c=40d?=", '"q"', "\\", "[1]", "\t", ")"]

    @staticmethod
    def call(fn, v, endc):
        f = getattr(HVP, fn)
        if fn in ("get_invalid_mailbox", "_get_ptext_to_endchars"):
            return f(v, txt(endc))
        return f(v)

    @classmethod
    def gen(cls, r):
        fn = r.choice(cls.PAIR + cls.WHOLE + cls.HEAVY + ["_get_ptext_to_endchars"])
        v = email_text(r, r.choice([3, 6, 10, 16]))
        if r.random() < 0.3:
            v = cls.PREFIX.get(fn, "") + v
        elif r.random() < 0.35:
            # grammar-shaped values: obs-routes with commas and CFWS, phrases with CFWS after a
            # period and adjacent encoded words, mailbox lists with empty and invalid elements
            v = "".join(r.choice(cls.FRAGS) for _ in range(r.randint(1, 9)))
        c = {"mod": "textlibs", "fn": "email." + fn, "v": cps(v), "maxd": 4300}
        if fn == "get_invalid_mailbox":
            c["endc"] = cps(r.choice([",;", ","]))
        if fn == "_get_ptext_to_endchars":
            c["endc"] = cps(r.choice(["()", '"', "[]"]))
        table = {}
        orig = _EW.decode

        def rec(s):
            try:
                out = orig(s)
            except (ValueError, KeyError):
                table.setdefault(s, {"caught": 0})
                raise
            except Exception as e:
                table.setdefault(s, {"raise": [type(e).__name__, cps(str(e))]})
                raise
            text, charset, lang, defects = out
            table.setdefault(s, {"ok": [cps(text), cps(charset), cps(lang), [email_defect_j(d) for d in defects]]})
            return out
        _EW.decode = rec
        try:
            try:
                cls.call(fn, v, c.get("endc", []))
            except Exception:
                pass
        finally:
            _EW.decode = orig
        c["dec"] = [[cps(k), o] for k, o in table.items()]
        return c

    @classmethod
    def run(cls, c):
        fn = c["fn"][6:]
        v = txt(c["v"])
        try:
            res = cls.call(fn, v, c.get("endc", []))
        except Exception as e:
            return {"ok": {"err": email_exc_j(e)}}
        if fn == "_get_ptext_to_endchars":
            return {"ok": {"p": [cps(res[0]), cps(res[1]), res[2]]}}
        if fn in cls.WHOLE:
            return {"ok": email_tree_j(res, None)}
        t, rest = res
        out = email_tree_j(t, rest)
        if fn == "get_display_name":
            try:
                out["dn"] = {"v": cps(t.display_name)}
            except Exception as e:
                out["dn"] = {"e": email_exc_j(e)}
        return {"ok": out}


import codecs as _codecs  # noqa: E402
import urllib.parse as _uparse  # noqa: E402

EMP_NAMES = ["a", "b", "A", " a", "a ", "x-y"]
EMP_SECS = ["", "", "*0", "*1", "*2", "*00", "*3", "*0", "*1"]
EMP_CS = ["utf-8", "us-ascii", "latin-1", "utf-16", "utf-7", "idna", "nosuch", "unicode_escape", "ascii",
          "", "UTF-8", "punycode", "utf-32", "\udcff", "base64", "rot13", "iso-2022-jp"]
EMP_VALS = ["x", "%41", "%C3%A9", "%FF", "%4", "%%", "%zz", "%c3", "é", "\udcff", "\udcff%41", "a b", "%5C",
            "%2BA", "a", "%00", "", "%E9", "abc"]


def emp_value(r):
    k = r.random()
    if k < 0.3:
        return "".join(r.choice(EMP_VALS) for _ in range(r.randint(0, 3)))
    if k < 0.5:
        return '"' + "".join(r.choice(EMP_VALS + ["\\\"", " "]) for _ in range(r.randint(0, 3))) + '"'
    if k < 0.8:
        lang = r.choice(["", "", "en"])
        return r.choice(EMP_CS) + "'" + lang + "'" + "".join(r.choice(EMP_VALS) for _ in range(r.randint(0, 3)))
    lang = r.choice(["", "en"])
    return '"' + r.choice(EMP_CS) + "'" + lang + "'" + "".join(r.choice(EMP_VALS) for _ in range(r.randint(0, 2))) + '"'


def emp_param(r):
    if r.random() < 0.08:
        return r.choice(["", " ", "(c)", "x", "@", "a*", "a*0*", "=x", "a=\"b", "a=b c"])
    ext = "*" if r.random() < 0.5 else ""
    return r.choice(EMP_NAMES) + r.choice(EMP_SECS) + ext + "=" + emp_value(r)


@area("emailmp", 3)
class EmailMpArea:
    """MimeParameters.params / __str__ and ParameterizedHeaderValue.params over
    parse_mime_parameters(v) (TextLibs/EmailParams.lean). `codec` tabulates, for each
    (charset, bytes) the parser asked codecs.lookup + bytes.decode(charset, 'surrogateescape')
    about, what that did."""

    @staticmethod
    def gen(r):
        n = r.randint(1, 5)
        v = r.choice(["; ", ";", " ; "]).join(emp_param(r) for _ in range(n))
        c = {"mod": "textlibs", "fn": "emailmp.params", "v": cps(v), "maxd": 4300}
        table, codec = {}, {}
        orig, olookup, ou2b = _EW.decode, _codecs.lookup, _uparse.unquote_to_bytes
        last = [None]

        def rec(s):
            try:
                out = orig(s)
            except (ValueError, KeyError):
                table.setdefault(s, {"caught": 0})
                raise
            except Exception as e:
                table.setdefault(s, {"raise": [type(e).__name__, cps(str(e))]})
                raise
            text, charset, lang, defects = out
            table.setdefault(s, {"ok": [cps(text), cps(charset), cps(lang), [email_defect_j(d) for d in defects]]})
            return out

        def u2b(x):
            b = ou2b(x)
            last[0] = b
            return b

        def lk(cs):
            if last[0] is not None:
                codec.setdefault((cs, last[0]), None)
            return olookup(cs)
        _EW.decode, _codecs.lookup, _uparse.unquote_to_bytes = rec, lk, u2b
        try:
            for f in (lambda: list(HVP.parse_mime_parameters(v).params),
                      lambda: list(HVP.parse_content_type_header("text/plain;" + v).params)):
                try:
                    f()
                except Exception:
                    pass
        finally:
            _EW.decode, _codecs.lookup, _uparse.unquote_to_bytes = orig, olookup, ou2b
        rows = []
        for (cs, b) in codec:
            try:
                _codecs.lookup(cs)
                o = {"ok": cps(b.decode(cs, "surrogateescape"))}
            except (LookupError, UnicodeEncodeError):
                o = {"caught": 0}
            except Exception as e:
                o = {"raise": [type(e).__name__, cps(str(e))]}
            rows.append([cps(cs), list(b), o])
        c["dec"] = [[cps(k), o] for k, o in table.items()]
        c["codec"] = rows
        return c

    @staticmethod
    def run(c):
        v = txt(c["v"])
        try:
            mp = HVP.parse_mime_parameters(v)
        except Exception as e:
            return {"ok": {"err": email_exc_j(e)}}
        out, err = [], None
        try:
            for name, val in mp.params:
                out.append([cps(name), cps(val)])
        except Exception as e:
            err = email_exc_j(e)
        try:
            s = {"v": cps(str(HVP.parse_mime_parameters(v)))}
        except Exception as e:
            s = {"e": email_exc_j(e)}
        hp, herr = [], None
        try:
            for name, val in HVP.parse_content_type_header("text/plain;" + v).params:
                hp.append([cps(name), cps(val)])
        except Exception as e:
            herr = email_exc_j(e)
        return {"ok": {"p": [out, err, email_tok_j(mp), s, hp, herr]}}



EACC_FNS = ["get_address_list", "get_address_list", "get_address_list", "get_mailbox", "get_mailbox_list",
            "get_address", "get_group", "get_name_addr", "get_angle_addr", "get_addr_spec", "get_local_part",
            "get_obs_local_part", "get_domain", "get_domain_literal", "get_quoted_string", "get_cfws",
            "get_phrase", "get_display_name", "get_obs_route", "get_parameter", "get_unstructured",
            "parse_message_id", "parse_message_ids", "parse_mime_parameters", "parse_content_type_header"]
EACC_TYS = ["cfws", "comment", "dot", "atext", "quoted-string", "mailbox", "vtext", "ptext", "None",
            "encoded-word", "invalid-mailbox"]
EACC_ATTRS = ["display_name", "local_part", "domain", "route", "addr_spec", "mailboxes", "all_mailboxes",
              "addresses", "content", "quoted_value", "ip", "section_number", "message_ids", "domains"]
EACC_FRAGS = ['"', '""', '"."', '"a b"', '" "', ".", "..", "(c)", " ", "@", "a", "b.c", "<", ">", ",", ":", ";",
              "\\", "[1.2.3.4]", "[ a ]", "@r:", "=?utf-8?q?a?=", " =?utf-8?q?b?=", "x y", "*2=", "=x", "<a@b>"]


def eacc_val(v):
    if v is None:
        return None
    if isinstance(v, bool):
        return {"b": v}
    if isinstance(v, int):
        return {"n": str(v)}
    if isinstance(v, str):
        return {"s": cps(str.__str__(v))}
    return {"l": [eacc_val(x) if (x is None or not isinstance(x, (list, HVP.Terminal))) else {"t": cps(repr(x))}
                  for x in v]}


def eacc_res(f):
    try:
        return {"v": eacc_val(f())}
    except Exception as e:
        return {"e": email_exc_j(e)}


def eacc_pre(t):
    yield t
    if isinstance(t, list):
        for x in t:
            yield from eacc_pre(x)


def eacc_node(x):
    import copy as _copy
    import email.policy as _pol
    out = {"ad": [email_defect_j(d) for d in x.all_defects],
           "cm": eacc_res(lambda: x.comments),
           "ct": [x.contains_token_type(ty) for ty in EACC_TYS] + [x.contains_token_type(*EACC_TYS[:4])],
           "val": eacc_res(lambda: x.value),
           "acc": [eacc_res(lambda a=a: getattr(x, a)) for a in EACC_ATTRS],
           "rp": cps(repr(x))}
    if isinstance(x, HVP.Terminal):
        import io as _io
        import contextlib as _cl
        f = _io.StringIO()
        with _cl.redirect_stdout(f):
            x.pprint()
        out["tpp"] = cps(f.getvalue())
        r = x.startswith_fws()
        out["sw"] = {"b": r} if isinstance(r, bool) else {"s": cps(str.__str__(r))}
        c = _copy.copy(x)
        out["cp"] = [type(c).__name__, cps(str.__str__(c)), c.token_type, [email_defect_j(d) for d in c.defects]]
        out["pp"] = cps(x._pp()[0])
    if isinstance(x, HVP.MsgID):
        out["fold"] = eacc_res(lambda: x.fold(policy=_pol.default))
    return out


@area("emailacc", 3)
class EmailAccArea:
    """The token accessors over the trees the parsers build (TextLibs/EmailAccess*.lean): for every
    token (preorder) all_defects, comments, contains_token_type, value and the address/quoting/
    parameter accessors; for terminals startswith_fws, copy.copy and _pp; MsgID.fold; for the root
    repr, ppstr and pprint's output."""

    @staticmethod
    def gen(r):
        fn = r.choice(EACC_FNS)
        if r.random() < 0.5:
            v = "".join(r.choice(EACC_FRAGS) for _ in range(r.randint(1, 8)))
        else:
            v = email_text(r, r.choice([3, 6, 10]))
        if r.random() < 0.3:
            v = EmailArea.PREFIX.get(fn, "") + v
        c = {"mod": "textlibs", "fn": "emailacc." + fn, "v": cps(v), "maxd": 4300,
             "ind": cps(r.choice(["", "", " ", "    ", ">", "\t", "ab"])), "rk": r.choice([-1, -1, 0, 1, 2, 3, 5])}
        table = {}
        orig = _EW.decode

        def rec(s):
            try:
                out = orig(s)
            except (ValueError, KeyError):
                table.setdefault(s, {"caught": 0})
                raise
            except Exception as e:
                table.setdefault(s, {"raise": [type(e).__name__, cps(str(e))]})
                raise
            text, charset, lang, defects = out
            table.setdefault(s, {"ok": [cps(text), cps(charset), cps(lang), [email_defect_j(d) for d in defects]]})
            return out
        _EW.decode = rec
        try:
            try:
                EmailArea.call(fn, v, [])
            except Exception:
                pass
        finally:
            _EW.decode = orig
        c["dec"] = [[cps(k), o] for k, o in table.items()]
        return c

    @staticmethod
    def run(c):
        import io as _io
        import contextlib as _cl
        fn = c["fn"][9:]
        v = txt(c["v"])
        try:
            res = EmailArea.call(fn, v, [])
        except Exception as e:
            return {"ok": {"err": email_exc_j(e)}}
        t = res if fn in EmailArea.WHOLE else res[0]
        f = _io.StringIO()
        with _cl.redirect_stdout(f):
            t.pprint()
        ind, rk = txt(c["ind"]), c["rk"]
        fi = _io.StringIO()
        with _cl.redirect_stdout(fi):
            t.pprint(ind)

        def gen():
            for i, x in enumerate(t):
                if i == rk:
                    raise ValueError("boom")
                yield x
            if rk == len(t):
                raise ValueError("boom")
        try:
            u = HVP.TokenList(gen())
            init = {"v": [cps(repr(u)), [email_defect_j(d) for d in u.defects]]}
        except Exception as e:
            init = {"e": email_exc_j(e)}
        return {"ok": {"repr": cps(repr(t)), "pp": cps(f.getvalue()),
                       "psi": cps(t.ppstr(ind)), "ppi": cps(fi.getvalue()), "init": init,
                       "nodes": [eacc_node(x) for x in eacc_pre(t)]}}

def email_frame_depth():
    f, d = sys._getframe(1), 0
    while f is not None:
        d += 1
        f = f.f_back
    return d


def email_comment_body(r, depth):
    out = []
    for _ in range(r.randint(0, 4)):
        k = r.random()
        if k < 0.3 and depth < 12:
            out.append("(" + email_comment_body(r, depth + 1) + ")")
        else:
            out.append(r.choice(["a", " ", "\t", "\\(", "\\)", "\\\\", "\x00", "\x7f", "\udcff", "xy", "\xa0", "\\ "]))
    return "".join(out)


@area("emailfr", 2)
class EmailFramesArea:
    """get_comment, Comment.__str__ and Comment.content with `r` frames left (EmailFrames.lean)."""

    @classmethod
    def gen(cls, r):
        k = r.random()
        if k < 0.15:
            m = r.randint(1, 300)
            v = "(" * m + ")" * r.randint(m - 1, m)
            fr = r.randint(max(1, m - 5), 2 * m + 5)
        else:
            v = "(" + email_comment_body(r, 0) + r.choice([")", ")", ")", "", ")x"])
            if r.random() < 0.05:
                v = r.choice(["", "x", " (a)"]) + v
            fr = r.randint(1, 30)
        return {"mod": "textlibs", "fn": "emailfr.get_comment", "v": cps(v), "r": fr}

    @classmethod
    def run(cls, c):
        v, fr = txt(c["v"]), c["r"]
        old = sys.getrecursionlimit()

        def go():
            d = email_frame_depth()
            sys.setrecursionlimit(d + fr)
            try:
                try:
                    res = HVP.get_comment(v)
                except Exception as e:
                    return ("err", e)
                t, rest = res
                try:
                    s = str(t)
                    so = None
                except RecursionError as e:
                    so = {"e": email_exc_j(e)}
                try:
                    cont = t.content
                    co = None
                except RecursionError as e:
                    co = {"e": email_exc_j(e)}
                return ("ok", t, rest, so or {"v": cps(s)}, co or {"v": cps(cont)})
            finally:
                sys.setrecursionlimit(old)
        out = go()
        if out[0] == "err":
            return {"ok": {"err": email_exc_j(out[1])}}
        _, t, rest, s, cont = out
        return {"ok": {"t": email_tok_j(t), "rest": cps(rest), "s": s, "c": cont}}


import email.policy as _EPOL  # noqa: E402
import signal as _signal  # noqa: E402

EMAIL_FOLD_PARSERS = {
    "get_unstructured": HVP.get_unstructured,
    "get_address_list": lambda v: HVP.get_address_list(v)[0],
    "parse_message_id": HVP.parse_message_id,
    "parse_message_ids": HVP.parse_message_ids,
    "parse_mime_version": HVP.parse_mime_version,
    "parse_content_transfer_encoding_header": HVP.parse_content_transfer_encoding_header,
    "parse_content_type_header": HVP.parse_content_type_header,
    "parse_content_disposition_header": HVP.parse_content_disposition_header,
}
EMAIL_FOLD_NAMES = ["Subject", "To", "Cc", "From", "Message-ID", "References", "MIME-Version",
                    "Content-Type", "X", "X-A-Rather-Long-Header-Name-For-Folding"]
EMAIL_FOLD_WORDS = ["a", "bob", "x" * 20, "y" * 70, "z" * 100, "Bøb", "café", "日本",
                    "\U0001F600", "\udcff", "\udcffx", "\x00", "\n", "\r", "\r\n", "=?utf-8?q?b=0A?=",
                    "=?utf-8?q?a?=", "=?utf-8?b?w7g=?=", "=?unknown-8bit?q?=FF?=", "\"q s\"", "\"a\\\"b\"",
                    "(c)", "(a (b))", "(", "<a@b>", "a@b", "x@y.z", ",", ", ", ";", ":", "\t", " ", "  ",
                    "a@=?utf-8?q?b=0A?=", "=?utf-8?q?x?= =?utf-8?q?y?=", "\"=?utf-8?q?a?= b\"@c", "<a@[1.2]>",
                    "g: a@b;", "1.0", "base64", "text/plain", "attachment", "<id@host>", " ", "\x85",
                    "=?utf-8?q?_?=", "\"   =?utf-8?q?_?=" + " " * 80 + "\"@c",
                    "\"" + "a" * 80 + " =?utf-8?q?x?= b\"@c", "(=?utf-8?q?a?= " + "c" * 80 + ")",
                    "<(\xe9) a@b>", "B\xf8b <a@b>", "x\ud800 y"]
# Pieces of a quoted string (or comment) built whole by the generator: encoded words inside
# quotes reach _refold_with_ew's bare-quoted-string and comment branches (:3023-3041).
EMAIL_FOLD_QPIECES = ["a", "x" * 30, "y" * 80, " ", " " * 40, "\t", "=?utf-8?q?_?=", "=?utf-8?q?a?=",
                      "=?utf-8?q?a_b?=", "=?utf-8?b?w7g=?=", "\\\"", "\\\\", "\xe9", "\udcff", "(", ")", ","]


# Last lines and text pieces for direct _fold_as_ew calls.
EMAIL_FEW_LINES = ["", " ", "\t", "Subject:", "Subject: ", "Subject: x", "To: a,", "a  \t",
                   "=?utf-8?q?a?=", "x =?utf-8?q?=C3=A9?=", "x =?utf-8?q?=C3=A9?= ", "=?utf-8?b?w7g=?=",
                   "Subject: =?utf-8?q?a_b?=", "=?unknown-8bit?q?=FF?=", "x =?utf-8?q?a?=b", "y" * 77,
                   "y" * 78, "y" * 66, "=?utf-8?q?bad"]
EMAIL_FEW_PIECES = ["", " ", "\t", "a", "b c", "x" * 20, "y" * 70, "\xe9", "\xe9" * 30, "\u65e5\u672c",
                    "\U0001F600", "\udcff", "\ud800", " \xe9 ", "  a", "a  ", "=?utf-8?q?a?=", "?=", "_",
                    "\x00", "\n"]


# Parameters for direct _fold_mime_parameters calls (:3143-3216) and mime-parameter values for
# direct _refold_with_ew calls (:2923-2927).
EMAIL_FMP_NAMES = ["a", "name", "filename", "title", "n" * 20, "n" * 60, "n" * 61, "n" * 62, "n" * 63,
                   "n" * 70, "n" * 76, "n" * 80]
EMAIL_FMP_VALUES = ["", "x", "b c", "v" * 40, "v" * 70, "v" * 100, "\xe9", "\xe9" * 30, "\u65e5\u672c" * 10,
                    "\U0001F600" * 5, "\udcff", "\udcff" * 20, "a\udcffb", "\ud800", "x\ud800\udcff",
                    "a\"b\\c", "%;= ~._-", "x\u2003", "a b " * 15]
EMAIL_FMP_LINES = ["", "Content-Type: text/plain", "x;", "x; ", "x;\u2003", "x ;", "a" * 70, "a" * 76 + ";",
                   "a" * 77, "Content-Disposition: attachment"]
EMAIL_MP_VALUES = ["; a=b", "; name=\"" + "v" * 80 + "\"", "; title*=utf-8''%C3%A9" + "%C3%A9" * 30,
                   "; a*0=x; a*1=y", "; title*=us-ascii'en'This%20is%20%2A%2A%2Afun%2A%2A%2A",
                   "; filename=\"caf\xe9.txt\"", "; " + "n" * 80 + "=v", "; " + "n" * 80 + "=\"\"",
                   "; a=\"\"", "; a*=unknown-8bit''%FF%FE", "; a*=idna''x", "; a=b; c=d; e=" + "f" * 60,
                   "; charset=us-ascii", "; x", ";"]


class _MpParams:
    """A part whose params generator yields the given pairs, then raises if asked."""

    def __init__(self, pairs, err):
        self.pairs, self.err = pairs, err

    @property
    def params(self):
        yield from self.pairs
        if self.err:
            raise ValueError(self.err)


def _mp_gen_j(node):
    pairs, err = [], None
    try:
        for n, v in node.params:
            pairs.append([cps(n), cps(v)])
    except Exception as e:
        err = email_exc_j(e)
    return [cps("".join(str(x) for x in node)), pairs, err]


class _FoldHang(Exception):
    pass


def _fold_alarm(*a):
    raise _FoldHang()


@area("emailfold", 4)
class EmailFoldArea:
    """BaseHeader.fold of a parse tree (_refold_parse_tree and below; TextLibs/EmailFold.lean)."""

    @staticmethod
    def policy(c):
        return _EPOL.default.clone(max_line_length=c["mll"] or None, utf8=c["utf8"],
                                   linesep=txt(c["ls"]))

    @staticmethod
    def header(name, tree):
        h = HVP.Header([HVP.HeaderLabel([HVP.ValueTerminal(name, 'header-name'),
                                         HVP.ValueTerminal(':', 'header-sep')])])
        if tree:
            h.append(HVP.CFWSList([HVP.WhiteSpaceTerminal(' ', 'fws')]))
        h.append(tree)
        return h

    @classmethod
    def fold_as_ew(cls, c):
        lines = [txt(l) for l in c["lines"]]
        old = _signal.signal(_signal.SIGALRM, _fold_alarm)
        _signal.setitimer(_signal.ITIMER_REAL, cls.LIMIT)
        try:
            try:
                r = HVP._fold_as_ew(txt(c["te"]), lines, c["maxlen"], c["lew"], c["comb"],
                                    txt(c["cs"]), c["lwe"])
                return {"r": [[cps(l) for l in lines], r]}
            except _FoldHang:
                return {"hang": True}
            except MemoryError:
                return {"hang": True}
            except Exception as e:
                return {"err": email_exc_j(e)}
        finally:
            _signal.setitimer(_signal.ITIMER_REAL, 0)
            _signal.signal(_signal.SIGALRM, old)

    @classmethod
    def gen_fold_as_ew(cls, r):
        """A direct _fold_as_ew call (:3065-3141): every arm of its prelude (combine with the
        previous encoded word, the last_word_is_ew whitespace move, a leading blank, on a full
        line or not), the trailing blank, the max_line_length check and the chunk loop."""
        last = r.choice(EMAIL_FEW_LINES)
        if r.random() < 0.3:
            last = last + r.choice(["x", " ", "\t", "a b "]) * r.randint(0, 40)
        lines = [r.choice(["", "To: a", "x "]) for _ in range(r.randint(0, 2))] + [last]
        maxlen = r.choice([1, 5, 12, 13, 14, 15, 16, 18, 20, 21, 22, 25, 30, 40, 78, 78, 100,
                           len(last), len(last), len(last) + 1, len(last) + 13, len(last) + 20])
        pos = [i for i in range(len(last)) if last.startswith("=?", i)]
        lew = r.choice([None, None, r.randint(0, len(last) + 2)] + pos * 3)
        te = "".join(r.choice(EMAIL_FEW_PIECES) for _ in range(r.randint(0, 4)))
        return {"lines": [cps(l) for l in lines], "maxlen": maxlen, "lew": lew,
                "comb": r.random() < 0.6, "cs": cps(r.choice(["us-ascii", "utf-8", "unknown-8bit"])),
                "lwe": r.random() < 0.4, "te": cps(te)}

    @classmethod
    def timed(cls, f):
        old = _signal.signal(_signal.SIGALRM, _fold_alarm)
        _signal.setitimer(_signal.ITIMER_REAL, cls.LIMIT)
        try:
            try:
                return f()
            except _FoldHang:
                return {"hang": True}
            except MemoryError:
                return {"hang": True}
            except Exception as e:
                return {"err": email_exc_j(e)}
        finally:
            _signal.setitimer(_signal.ITIMER_REAL, 0)
            _signal.signal(_signal.SIGALRM, old)

    @classmethod
    def fold_mime(cls, c):
        lines = [txt(l) for l in c["lines"]]

        def f():
            HVP._fold_mime_parameters(_MpParams([(txt(n), txt(v)) for n, v in c["ps"]], c["perr"]),
                                      lines, c["maxlen"], txt(c["enc"]))
            return {"r": [cps(l) for l in lines]}
        return cls.timed(f)

    @classmethod
    def refold_with_mp(cls, c):
        pol = cls.policy(c)
        parts = (list(HVP.get_unstructured(txt(c["pre"]))) + [HVP.parse_mime_parameters(txt(c["v"]))] +
                 list(HVP.get_unstructured(txt(c["post"]))))
        if "params" not in c:
            c["params"] = [_mp_gen_j(parts[i]) for i in range(len(parts)) if isinstance(parts[i], HVP.MimeParameters)]
        lines = [txt(l) for l in c["lines"]]
        maxlen = pol.max_line_length or sys.maxsize

        def f():
            HVP._refold_with_ew(parts, lines, maxlen, 'utf-8' if pol.utf8 else 'us-ascii', policy=pol)
            return {"r": [cps(l) for l in lines]}
        return cls.timed(f)

    @classmethod
    def gen_fold_mime(cls, r):
        """A direct _fold_mime_parameters call: the ';' rule, plain and RFC 2231 values, the two
        one-line arms, the sections loop with its maxlen fallback, surrogates, gh-138223."""
        ps = [[cps(r.choice(EMAIL_FMP_NAMES)), cps(r.choice(EMAIL_FMP_VALUES))] for _ in range(r.randint(0, 3))]
        lines = [r.choice(["", "To: a"]) for _ in range(r.randint(0, 1))] + [r.choice(EMAIL_FMP_LINES)]
        return {"ps": ps, "perr": r.choice([None] * 5 + ["boom"]), "lines": [cps(l) for l in lines],
                "maxlen": r.choice([1, 5, 10, 15, 16, 17, 18, 19, 20, 22, 25, 30, 40, 50, 60, 78, 78, 78, 100,
                                    sys.maxsize]),
                "enc": cps(r.choice(["us-ascii", "utf-8"]))}

    @classmethod
    def gen_refold_mp(cls, r):
        """A direct _refold_with_ew call on parts holding a mime-parameters node (:2923-2927)."""
        return {"pre": cps(r.choice(["", "text/plain", "x \xe9", "\xe9", "a" * 70, "attachment "])),
                "v": cps(r.choice(EMAIL_MP_VALUES)), "post": cps(r.choice(["", "", " x", " \xe9", " =?utf-8?q?a?="])),
                "lines": [cps(r.choice(["", "Content-Type: ", "x =?utf-8?q?a?=", "a" * 75]))]}

    @classmethod
    def refold_tree(cls, c):
        """A direct _refold_with_ew or _refold_without_ew call (w) on the elements of a parse tree,
        after the given lines: reaches the own-line arm's startswith_fws sides on token lists
        (:2884-2895, :3013-3021) and part.fold's exceptions at :2957 on any line position."""
        pol = cls.policy(c)
        tree = EMAIL_FOLD_PARSERS[c["pfn"]](txt(c["v"]))
        if email_has_mp(tree):
            return None
        parts = list(tree)
        lines = [txt(l) for l in c["lines"]]
        maxlen = pol.max_line_length or sys.maxsize
        enc = 'utf-8' if pol.utf8 else 'us-ascii'

        def f():
            if c["w"]:
                HVP._refold_with_ew(parts, lines, maxlen, enc, policy=pol)
            else:
                HVP._refold_without_ew(parts, lines, maxlen, enc, policy=pol)
            return {"r": [cps(l) for l in lines]}
        return cls.timed(f)

    LIMIT = 0.25

    @classmethod
    def fold(cls, c):
        r = cls.fold_once(c)
        if isinstance(r, dict) and "hang" in r:
            # The limit is wall-clock time, so a pause of this process looks like a hang of the fold.
            # Ask again from the start in the same process, with more time: a hang comes again.
            import gc
            was, cls.LIMIT = gc.isenabled(), 2
            gc.disable()
            try:
                r = cls.fold_once(c)
                if "hang" not in r:
                    print("emailfold: stopped by the clock, then an answer:", c["fn"], file=sys.stderr)
            finally:
                cls.LIMIT = 0.25
                if was:
                    gc.enable()
        return r

    @classmethod
    def fold_once(cls, c):
        if c["fn"] == "emailfold._refold_tree":
            return cls.refold_tree(c)
        if c["fn"] == "emailfold._fold_as_ew":
            return cls.fold_as_ew(c)
        if c["fn"] == "emailfold._fold_mime_parameters":
            return cls.fold_mime(c)
        if c["fn"] == "emailfold._refold_with_ew":
            return cls.refold_with_mp(c)
        tree = EMAIL_FOLD_PARSERS[c["fn"][10:]](txt(c["v"]))
        if email_has_mp(tree):
            return None
        h = cls.header(txt(c["name"]), tree)
        old = _signal.signal(_signal.SIGALRM, _fold_alarm)
        _signal.setitimer(_signal.ITIMER_REAL, cls.LIMIT)
        try:
            try:
                return {"f": cps(h.fold(policy=cls.policy(c)))}
            except _FoldHang:
                return {"hang": True}
            except MemoryError:
                return {"hang": True}
            except Exception as e:
                return {"err": email_exc_j(e)}
        finally:
            _signal.setitimer(_signal.ITIMER_REAL, 0)
            _signal.signal(_signal.SIGALRM, old)

    @classmethod
    def gen(cls, r):
        while True:
            fn = r.choice(list(EMAIL_FOLD_PARSERS) + ["get_unstructured", "get_address_list"] * 3)
            x = r.random()
            y = r.random()
            if y < 0.12:
                fn = "_fold_mime_parameters"
                c = cls.gen_fold_mime(r)
                v = ""
            elif y < 0.24:
                fn = "_refold_with_ew"
                c = cls.gen_refold_mp(r)
                v = ""
            elif x < 0.3:
                fn = "_fold_as_ew"
                c = cls.gen_fold_as_ew(r)
                v = ""
            elif x < 0.4:
                # A comment inside a display name, too long for the line: :3034-3041.
                fn = "get_address_list"
                v = ("B" + r.choice(["", "ob", " x"]) + " (" +
                     " ".join(r.choice(["c", "cc", "c" * 12, "\\(", "\xe9"]) for _ in range(r.randint(1, 12))) +
                     r.choice(["", " "]) + ") <a@b>" + r.choice(["", ", d@e"]))
            elif x < 0.55:
                o, c_ = r.choice([('"', '"'), ('(', ')')])
                q = "".join(r.choice(EMAIL_FOLD_QPIECES) for _ in range(r.randint(1, 8)))
                if o == '(':
                    q = q.replace("(", "").replace(")", "")
                v = (r.choice(["", "Bob ", "B\xf8b ", "a@b "]) + o + q + c_ +
                     r.choice(["@c", " <a@b>", "", "@c, d@e", " x"]))
            elif x < 0.8:
                v = "".join(r.choice(EMAIL_FOLD_WORDS) + r.choice(["", " ", ",", ", ", " "])
                            for _ in range(r.randint(1, 8)))
            else:
                v = email_text(r, r.choice([3, 6, 10, 16]))
            if fn in ("_fold_as_ew", "_fold_mime_parameters"):
                c.update({"mod": "textlibs", "fn": "emailfold." + fn, "maxd": 4300})
            elif fn == "_refold_with_ew":
                c.update({"mod": "textlibs", "fn": "emailfold." + fn, "maxd": 4300,
                          "mll": r.choice([0, 78, 78, 30, 40, 60, 100]), "utf8": r.random() < 0.3,
                          "ls": cps(r.choice(["\n", "\r\n"]))})
            else:
                c = {"mod": "textlibs", "fn": "emailfold." + fn, "v": cps(v), "maxd": 4300,
                     "name": cps(r.choice(EMAIL_FOLD_NAMES)),
                     "mll": r.choice([0, 78, 78, 78, 10, 12, 13, 14, 15, 16, 18, 20, 22, 25, 30, 40, 60, 100]),
                     "utf8": r.random() < 0.3, "ls": cps(r.choice(["\n", "\r\n", "\r\n", "\r"]))}
                if r.random() < 0.25:
                    # A direct refold of the tree's elements after other text (EmailFoldSpec,
                    # EmailFoldWith): without_ew on any tree, with_ew from any line position.
                    last = r.choice(EMAIL_FEW_LINES + ["", "", "x" * r.randint(1, 30), "To: a,"])
                    c.update({"fn": "emailfold._refold_tree", "pfn": fn, "w": r.random() < 0.5,
                              "lines": [cps(l) for l in [r.choice(["", "To: a"])] * r.randint(0, 1) + [last]],
                              "mll": r.choice([0, 78, 10, 12, 13, 16, 20, 25, 30, 40, 60])})
            table = {}
            orig = _EW.decode

            def rec(s):
                try:
                    out = orig(s)
                except (ValueError, KeyError):
                    table.setdefault(s, {"caught": 0})
                    raise
                except Exception as e:
                    table.setdefault(s, {"raise": [type(e).__name__, cps(str(e))]})
                    raise
                text, charset, lang, defects = out
                table.setdefault(s, {"ok": [cps(text), cps(charset), cps(lang),
                                            [email_defect_j(d) for d in defects]]})
                return out
            _EW.decode = rec
            try:
                try:
                    out = cls.fold(c)
                except Exception:
                    out = None
            finally:
                _EW.decode = orig
            if out is None:
                continue
            c["dec"] = [[cps(k), o] for k, o in table.items()]
            return c

    @classmethod
    def run(cls, c):
        return {"ok": cls.fold(c)}


# ---- plist -----------------------------------------------------------------

import datetime as _pl_dt  # noqa: E402
import plistlib  # noqa: E402

PL_EPOCH = _pl_dt.datetime(2001, 1, 1)
PL_US = _pl_dt.timedelta(microseconds=1)
PL_FMT = {"none": None, "xml": plistlib.FMT_XML, "binary": plistlib.FMT_BINARY, "[]": [],
          "'xml'": "xml", "3": 3, "1.5": 1.5}
PL_DT_MIN = -(730485 * 86400 * 10**6)
PL_DT_MAX = 2921574 * 86400 * 10**6 - 1
PL_OTHER = {"set()": set, "1j": lambda: 1j, "Ellipsis": lambda: Ellipsis}


def pl_depth():
    f, d = sys._getframe(1), 0
    while f is not None:
        d += 1
        f = f.f_back
    return d


def pl_enc(o):
    memo = {}

    def go(o):
        if isinstance(o, (list, dict)):
            if id(o) in memo:
                return {"R": memo[id(o)]}
            n = memo[id(o)] = len(memo)
            if isinstance(o, list):
                return {"L": n, "v": [go(x) for x in o]}
            d = {"D": n, "v": [[go(k), go(v)] for k, v in o.items()]}
            if type(o) is not dict:
                d["T"] = type(o).__name__
            return d
        if o is None:
            return {"n": 0}
        if isinstance(o, bool):
            return {"b": o}
        if isinstance(o, int):
            return {"i": hex(o)}
        if isinstance(o, float):
            return {"f": float_bits(o)}
        if isinstance(o, _pl_dt.datetime):
            return {"t": (o.replace(tzinfo=None) - PL_EPOCH) // PL_US, "a": o.tzinfo is not None}
        if isinstance(o, bytes):
            return {"y": list(o)}
        if isinstance(o, str):
            return {"s": cps(o)}
        if isinstance(o, plistlib.UID):
            return {"u": o.data}
        raise TypeError(type(o))
    old = sys.getrecursionlimit()
    sys.setrecursionlimit(100000)
    try:
        return go(o)
    finally:
        sys.setrecursionlimit(old)


def pl_build(h):
    objs = [None] * len(h)
    for i, c in enumerate(h):
        if "b" in c:
            objs[i] = c["b"]
        elif "i" in c:
            objs[i] = c["i"]
        elif "f" in c:
            objs[i] = bits_float(c["f"])
        elif "s" in c:
            objs[i] = txt(c["s"])
        elif "y" in c:
            objs[i] = bytes(c["y"])
        elif "ba" in c:
            objs[i] = bytearray(c["ba"])
        elif "t" in c:
            tz = None if c.get("o") is None else _pl_dt.timezone(_pl_dt.timedelta(microseconds=c["o"]))
            objs[i] = (PL_EPOCH + _pl_dt.timedelta(microseconds=c["t"])).replace(tzinfo=tz)
        elif "u" in c:
            u = plistlib.UID(0)
            u.data = c["u"]
            objs[i] = u
        elif "l" in c:
            objs[i] = []
        elif "d" in c:
            objs[i] = {}
        elif "x" in c:
            objs[i] = PL_OTHER[c["x"]]()
    for i, c in enumerate(h):
        if "tu" in c:
            objs[i] = tuple(objs[j] for j in c["tu"])
        elif "fd" in c:
            objs[i] = frozendict((objs[k], objs[v]) for k, v in c["fd"])
    for i, c in enumerate(h):
        if "l" in c:
            objs[i].extend(objs[j] for j in c["l"])
        elif "d" in c:
            for k, v in c["d"]:
                objs[i][objs[k]] = objs[v]
    return objs


def pl_with_frames(r, thunk):
    """Run `thunk()` called with `r` frames left (its own frame included)."""
    def go():
        d = pl_depth()
        old = sys.getrecursionlimit()
        sys.setrecursionlimit(d + r + 1)  # the lambda thunk is one more frame
        try:
            return ("ok", thunk())
        except Exception as e:
            return ("exc", e)
        finally:
            sys.setrecursionlimit(old)
    return go()


PL_INTS = [0, 1, 2, 14, 15, 16, 127, 128, 255, 256, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 1, 2**32,
           2**53, 2**63 - 1, 2**63, 2**64 - 1, 2**64, 2**65, -1, -2, -128, -129, -2**31, -2**63,
           -2**63 - 1, -2**64]
PL_UIDS = [0, 1, 255, 256, 2**16 - 1, 2**16, 2**32 - 1, 2**32, 2**63, 2**64 - 1, 2**64, -1]
PL_STRS = ["", "a", "abc", "\xe9", "€", "\U0001f600", "a\U0001f600b", "\ud800", "x\udc00",
           "a" * 14, "b" * 15, "c" * 16, "\xe9" * 15, "<&>", "key", "k2", "Z", "\x00", "\x7f"]
PL_FLOATS = [0, 0x8000000000000000, 0x3ff0000000000000, 0x7ff0000000000000, 0xfff0000000000000,
             0x7ff8000000000000, 0x7ff0000000000001, 0xfff8000000000123, 1, 0x000fffffffffffff,
             0x7fefffffffffffff, 0x3fe0000000000000]


def pl_date_double(r):
    k = r.random()
    if k < 0.2:
        return float(r.randint(-63113904000, 252423993599))
    if k < 0.4:
        return r.randint(-10**10, 10**10) + r.choice([0.5e-6, 1.5e-6, 0.4999999e-6, 0.5000001e-6, 1e-7,
                                                       -0.5e-6, 2.5e-6, r.random(), -r.random()])
    if k < 0.5:
        return r.uniform(-1e11, 1e11)
    if k < 0.62:
        return r.choice([PL_DT_MIN, PL_DT_MAX, PL_DT_MIN - 1, PL_DT_MAX + 1, PL_DT_MIN - 86400 * 10**6,
                         -86400 * 10**6, 31 * 86400 * 10**6, 30 * 86400 * 10**6]) / 1e6 + r.choice([0, 1e-6, -1e-6, 0.5, -0.5])
    if k < 0.75:
        return r.choice([float("nan"), float("inf"), -float("inf"), 0.0, -0.0, 5e-324, -5e-324, 1e300,
                         -1e300, 2.0**53, 1e16, 1e14, -1e14, 86399999999999.0 * 1000, 0.5e-6, 1.5e-6,
                         -2.5e-6, 1e-6, 3e-7, 7e-7])
    return bits_float(r.getrandbits(64))


def pl_scalar(r):
    k = r.random()
    if k < 0.04:
        return {"n": 0}
    if k < 0.1:
        return {"b": r.random() < 0.5}
    if k < 0.3:
        return {"i": r.choice(PL_INTS) if r.random() < 0.7 else r.randint(-2**70, 2**70)}
    if k < 0.42:
        return {"f": r.choice(PL_FLOATS) if r.random() < 0.6 else r.getrandbits(64)}
    if k < 0.6:
        s = r.choice(PL_STRS) if r.random() < 0.7 else "".join(
            chr(r.choice([97, 0xe9, 0x20ac, 0x1f600, 0xd800, 0xdfff, 0x7f, 0x41])) for _ in range(r.randint(0, 20)))
        return {"s": cps(s)}
    if k < 0.7:
        n = r.choice([0, 1, 3, 14, 15, 16, 255, 256]) if r.random() < 0.8 else r.randint(0, 40)
        return {"y" if r.random() < 0.7 else "ba": [r.randrange(256) for _ in range(n)]}
    if k < 0.85:
        us = r.choice([0, 1, -1, 10**6, PL_DT_MIN, PL_DT_MAX, 500000, 1234567, -86400 * 10**6]) \
            if r.random() < 0.5 else r.randint(PL_DT_MIN, PL_DT_MAX)
        off = None if r.random() < 0.6 else r.choice([0, 3600 * 10**6, -3600 * 10**6, 1,
                                                       86400 * 10**6 - 1, -(86400 * 10**6 - 1)])
        return {"t": us, "o": off}
    if k < 0.95:
        return {"u": r.choice(PL_UIDS)}
    x = r.choice(list(PL_OTHER))
    return {"x": x, "ty": repr(type(PL_OTHER[x]()))}


def pl_heap(r):
    n = r.randint(1, 10) if r.random() < 0.85 else r.randint(10, 40)
    h = []
    pool = [pl_scalar(r) for _ in range(r.randint(1, 4))]
    for i in range(n):
        k = r.random()
        if k < 0.5 and i > 0 or k < 0.15:
            kind = r.choice(["l", "l", "d", "tu", "fd"])
            m = r.randint(0, 5)
            if kind in ("l", "d"):
                refs = [r.randrange(n) for _ in range(m)]
            else:
                refs = [r.randrange(i) for _ in range(m)] if i > 0 else []
                refs = [j for j in refs if "l" not in h[j] and "d" not in h[j] or True]
            if kind in ("l", "tu"):
                h.append({kind: refs})
            else:
                h.append({kind: refs})
        else:
            h.append(dict(r.choice(pool)) if r.random() < 0.3 else pl_scalar(r))
    # dict items: distinct str keys (new cells) or distinct int / None keys
    extra = []
    for i, c in enumerate(h):
        for kind in ("d", "fd"):
            if kind in c:
                refs = c[kind]
                items, used = [], set()
                for v in refs:
                    if r.random() < 0.85 or kind == "fd":
                        s = r.choice(PL_STRS[:7] + ["k" + str(r.randrange(30))])
                        if ("s", s) in used:
                            continue
                        used.add(("s", s))
                        extra.append({"s": cps(s)})
                    else:
                        kk = r.choice([None, 0, 1, 7, 2**70])
                        if ("o", kk) in used:
                            continue
                        used.add(("o", kk))
                        extra.append({"n": 0} if kk is None else {"i": kk})
                    items.append([len(h) + len(extra) - 1, v])
                c[kind] = items
    h += extra
    # tuples / frozendicts may only hold hashable-free-of-order children: make sure
    # their children were built before them (lower index) or are mutable containers
    for i, c in enumerate(h):
        if "tu" in c:
            c["tu"] = [j for j in c["tu"] if j < i]
        if "fd" in c:
            c["fd"] = [[k, v] for k, v in c["fd"] if v < i]
    root = 0 if r.random() < 0.6 else r.randrange(len(h))
    return h, root


def pl_deep(r, depth, kind="l"):
    h = []
    for i in range(depth):
        if kind == "l":
            h.append({"l": [i + 1]})
        else:
            h.append({"d": [[depth + 1 + i, i + 1]]})
    h.append(pl_scalar(r))
    if kind != "l":
        h += [{"s": cps("k")} for _ in range(depth)]
    return h, 0


def pl_dumps_case(r, fn="plist.dumps"):
    k = r.random()
    if k < 0.08:
        depth = r.randint(1, 60)
        h, root = pl_deep(r, depth, r.choice(["l", "d"]))
        fr = r.randint(max(1, depth - 3), 2 * depth + 12)
    else:
        h, root = pl_heap(r)
        fr = r.randint(1, 14) if r.random() < 0.1 else 400
    fmt = "binary" if fn == "plist.rt" or r.random() < 0.95 else r.choice(["none", "'xml'", "3", "[]"])
    aware = r.random() < 0.3
    if aware:
        # a naive datetime would go through local time: keep those within 1970..2037
        for c in h:
            if "t" in c and c.get("o") is None:
                c["t"] = r.randint(-31 * 365 * 86400 * 10**6, 36 * 365 * 86400 * 10**6)
    c = {"mod": "textlibs", "fn": fn, "h": h, "root": root, "fmt": fmt, "sort": r.random() < 0.7,
         "skip": r.random() < 0.3, "aware": aware, "r": fr}
    if fn == "plist.rt":
        c["r2"] = fr if r.random() < 0.3 else 400
    return c


def pl_size_field(r, L, n):
    """The size part of a token (low nibble L, or 0xF and an int object)."""
    if n < 15 and r.random() < 0.8:
        return n, b""
    m = r.choice([0, 1, 2, 3]) if r.random() < 0.9 else r.randrange(4)
    for mm in range(4):
        if n < 1 << (8 << mm):
            break
    m = max(m, mm) if r.random() < 0.8 else m
    marker = 0x10 | m if r.random() < 0.85 else r.randrange(256)
    w = 1 << (marker & 3)
    return 0xF, bytes([marker]) + (n % (1 << (8 * w))).to_bytes(w, "big")


def pl_obj(r, nrefs, ref_size):
    k = r.random()
    rb = lambda n: bytes(r.randrange(256) for _ in range(n))
    def ref():
        x = r.randrange(nrefs) if r.random() < 0.93 else r.choice([nrefs, nrefs + 1, 2**(8 * max(ref_size, 1)) - 1])
        return (x % (1 << (8 * ref_size))).to_bytes(ref_size, "big") if ref_size else b""
    if k < 0.06:
        return bytes([r.choice([0x00, 0x08, 0x09, 0x0f, 0x01, 0x0a, 0x0e])])
    if k < 0.2:
        L = r.choice([0, 1, 2, 3, 4]) if r.random() < 0.85 else r.randrange(16)
        n = 1 << L
        return bytes([0x10 | L]) + rb(n if r.random() < 0.9 else r.randrange(n + 1))
    if k < 0.26:
        t = r.choice([0x22, 0x23, 0x20, 0x21, 0x2f])
        return bytes([t]) + (r.choice([b"\x7f\x80\x00\x01", b"\x7f\xc0\x00\x05", b"\xff\x80\x00\x00", b"\x00\x00\x00\x01"]) if t == 0x22 and r.random() < 0.3 else rb(4 if t == 0x22 else 8))
    if k < 0.36:
        t = 0x33 if r.random() < 0.9 else r.choice([0x30, 0x34])
        return bytes([t]) + struct.pack(">d", pl_date_double(r))
    if k < 0.46:
        n = r.choice([0, 1, 5, 14, 15, 16, 300]) if r.random() < 0.8 else r.randrange(40)
        L, ext = pl_size_field(r, 0, n)
        return bytes([0x40 | L]) + ext + rb(n)
    if k < 0.56:
        n = r.choice([0, 1, 3, 14, 15, 16]) if r.random() < 0.8 else r.randrange(40)
        L, ext = pl_size_field(r, 0, n)
        body = bytes(r.choice([0x61, 0x41, 0x7f, 0x00, 0x80, 0xff]) if r.random() < 0.1 else r.randrange(0x20, 0x7f) for _ in range(n))
        return bytes([0x50 | L]) + ext + body
    if k < 0.64:
        n = r.choice([0, 1, 2, 3, 15, 16]) if r.random() < 0.8 else r.randrange(20)
        L, ext = pl_size_field(r, 0, n)
        units = []
        for _ in range(n):
            u = r.choice([0x61, 0xe9, 0x20ac, 0xd83d, 0xde00, 0xdbff, 0xdc00, 0xfeff, 0xfffe])
            units.append(u)
        return bytes([0x60 | L]) + ext + b"".join(u.to_bytes(2, "big") for u in units)
    if k < 0.7:
        L = r.choice([0, 1, 3, 7]) if r.random() < 0.7 else r.randrange(16)
        return bytes([0x80 | L]) + rb(1 + L if r.random() < 0.95 else r.randrange(2 + L))
    if k < 0.85:
        n = r.choice([0, 1, 2, 3]) if r.random() < 0.85 else r.choice([14, 15, 16])
        L, ext = pl_size_field(r, 0, n)
        return bytes([0xA0 | L]) + ext + b"".join(ref() for _ in range(n))
    if k < 0.97:
        n = r.choice([0, 1, 2, 3]) if r.random() < 0.9 else r.choice([15, 16])
        L, ext = pl_size_field(r, 0, n)
        return bytes([0xD0 | L]) + ext + b"".join(ref() for _ in range(2 * n))
    return bytes([r.choice([0x70, 0x90, 0xB0, 0xC0, 0xE0, 0xF0, 0x7f, 0x24, 0x35])]) + rb(r.randrange(4))


def pl_file(r):
    """A binary plist built from random objects, its trailer fields chosen or mutated."""
    nobj = r.randint(1, 8) if r.random() < 0.9 else r.randint(9, 30)
    ref_size = r.choice([1, 1, 1, 2, 4, 8]) if r.random() < 0.85 else r.choice([0, 3, 5, 9])
    objs = [pl_obj(r, nobj, ref_size) for _ in range(nobj)]
    head = b"bplist00" if r.random() < 0.95 else bytes(r.randrange(256) for _ in range(8))
    offsets, body = [], b""
    for o in objs:
        offsets.append(8 + len(body))
        body += o
    tbl = 8 + len(body)
    offset_size = r.choice([1, 2, 4, 8]) if r.random() < 0.85 else r.choice([0, 3, 5, 9, 16])
    if offset_size == 1 and tbl > 255:
        offset_size = 2
    if r.random() < 0.05:
        offsets[r.randrange(nobj)] = r.choice([tbl, tbl + 40, 2**63, 2**64 - 1, 0])
    table = b"".join((x % (1 << (8 * offset_size))).to_bytes(offset_size, "big") for x in offsets) if offset_size else b""
    num, top = nobj, 0 if r.random() < 0.8 else r.randrange(nobj)
    if r.random() < 0.05:
        num = r.choice([0, nobj + 1, nobj - 1, 2**64 - 1, 2**40])
    if r.random() < 0.04:
        top = r.choice([nobj, 2**64 - 1])
    if r.random() < 0.04:
        tbl = r.choice([0, tbl + 1, tbl - 1, 2**63, 2**64 - 1, 2**63 - 1])
    pad = bytes(6) if r.random() < 0.95 else bytes(r.randrange(256) for _ in range(6))
    trailer = pad + bytes([offset_size % 256, ref_size % 256]) + struct.pack(">QQQ", num % 2**64, top % 2**64, tbl % 2**64)
    data = head + body + table + trailer
    k = r.random()
    if k < 0.04:
        data = data[:r.randrange(len(data) + 1)]
    elif k < 0.08:
        i = r.randrange(len(data))
        data = data[:i] + bytes([r.randrange(256)]) + data[i + 1:]
    elif k < 0.1:
        data = data + bytes(r.randrange(256) for _ in range(r.randint(1, 5)))
    return data


def pl_deep_file(r):
    """N nested arrays (or dicts) ending in a short string, as test_plistlib.test_deep_nesting."""
    n = r.randint(1, 80)
    kind = r.random()
    chunks = []
    for i in range(n):
        if kind < 0.6:
            chunks.append(b"\xa1" + (i + 1).to_bytes(2, "big"))
        elif kind < 0.8:
            chunks.append(b"\xd1" + (n + 1).to_bytes(2, "big") + (i + 1).to_bytes(2, "big"))
        else:
            chunks.append(b"\xa1" + (i if r.random() < 0.1 else i + 1).to_bytes(2, "big"))
    chunks.append(b"\x54seed")
    chunks.append(b"\x51k")
    offsets, body = [], b""
    for o in chunks:
        offsets.append(8 + len(body))
        body += o
    tbl = 8 + len(body)
    table = b"".join(x.to_bytes(4, "big") for x in offsets)
    trailer = bytes(6) + bytes([4, 2]) + struct.pack(">QQQ", len(chunks), 0, tbl)
    return b"bplist00" + body + table + trailer, n


def pl_loads_case(r):
    k = r.random()
    fr = 400
    if k < 0.25:
        h, root = pl_heap(r)
        objs = pl_build(h)
        try:
            data = plistlib.dumps(objs[root], fmt=plistlib.FMT_BINARY, skipkeys=True)
        except Exception:
            data = b"bplist00" + bytes(32)
        if r.random() < 0.3:
            i = r.randrange(len(data))
            data = data[:i] + bytes([r.randrange(256)]) + data[i + 1:]
    elif k < 0.85:
        data = pl_file(r)
    elif k < 0.93:
        data, n = pl_deep_file(r)
        fr = r.randint(max(1, n - 5), 2 * n + 15)
    else:
        data = r.choice([b"", b"bplist00", b"bplist00" + bytes(31), bytes(32), b"bplist0",
                         bytes(r.randrange(256) for _ in range(r.randint(0, 50)))])
        if data[:5] == b"<?xml" or data[:6] == b"<plist":
            data = b"x" + data
    if r.random() < 0.08:
        fr = r.randint(1, 12)
    fmt = "none" if r.random() < 0.7 else r.choice(["binary"] * 8 + ["'xml'", "3", "[]"])
    if fmt == "none" and plistlib._is_fmt_xml(data[:32]):
        fmt = "binary"
    c = {"mod": "textlibs", "fn": "plist.loads", "fmt": fmt, "aware": r.random() < 0.3, "r": fr}
    if r.random() < 0.05:
        s = "".join(map(chr, data))
        if r.random() < 0.3:
            s += "\udc80"
        c["s"] = cps(s)
        if fmt == "none" and plistlib._is_fmt_xml(s.encode("utf-8", "surrogatepass")[:32]):
            c["fmt"] = "binary"
    else:
        c["b"] = list(data)
    return c


def pl_detect_case(r):
    pfx = r.choice([b"<?xml", b"<plist", b"<?xm", b"<pli", b"bplist00", b"bplist0", b""])
    bom = r.choice([b"", b"", b"\xef\xbb\xbf", b"\xfe\xff", b"\xff\xfe", b"\xef\xbb", b"\xfe"])
    enc = r.choice(["ascii", "utf-16-be", "utf-16-le"])
    body = pfx.decode("ascii").encode(enc)
    if r.random() < 0.2 and body:
        body = body[:r.randrange(len(body))]
    data = bom + body + bytes(r.randrange(256) for _ in range(r.randint(0, 6)))
    return {"mod": "textlibs", "fn": "plist.detect", "b": list(data[:32])}


# ---- plist leaf functions (PlistLeaf.lean): UID, base64, _escape, dates, _dict_items ----------

import copy as _pl_copy  # noqa: E402
import time as _pl_time  # noqa: E402

PLX_EXC = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError,
           "RuntimeError": RuntimeError, "OSError": OSError}


def plx_raise(spec):
    raise PLX_EXC[spec[0]](spec[1])


class PlxObj:
    """A data object for UID: its repr, hash and == are configured ("r", "h", "e")."""

    def __init__(self, k, spec, pool):
        self.k, self.spec, self.pool = k, spec, pool

    def __repr__(self):
        r = self.spec["r"]
        return plx_raise(r["exc"]) if "exc" in r else r["ok"]

    def __hash__(self):
        h = self.spec["h"]
        return plx_raise(h["exc"]) if "exc" in h else h["ok"]

    def __str__(self):
        return "str() is not repr()"

    def __eq__(self, other):
        e = self.spec["e"]
        return plx_raise(e["exc"]) if "exc" in e else plx_data(e["ok"], self.pool)


def plx_data(d, pool):
    if "i" in d:
        return int(d["i"], 16)
    if "b" in d:
        return d["b"]
    return pool[d["o"]]


def plx_enc(x, pool):
    if isinstance(x, bool):
        return {"b": x}
    if isinstance(x, int):
        return {"i": hex(x)}
    for k, o in enumerate(pool):
        if x is o:
            return {"o": k}
    raise TypeError(type(x))


PLX_INTS = [0, 1, 2, -1, -2, 2**64 - 1, 2**64, 2**64 + 1, 2**63, 2**61 - 1, 2**61 - 2, 2**61, 2**62,
            -(2**61 - 1), -(2**61), -(2**61) + 1, 10**4299, 10**4300, -10**4300, 2**200, -2**200]


def plx_rint(r):
    return r.choice(PLX_INTS) if r.random() < 0.6 else r.randint(-2**70, 2**70)


def plx_res(r, ok):
    if r.random() < 0.2:
        return {"exc": [r.choice(list(PLX_EXC)), "boom" + str(r.randrange(5))]}
    return {"ok": ok}


def plx_pool(r):
    pool = []
    for _ in range(r.randint(1, 3)):
        pool.append({"r": plx_res(r, r.choice(["o", "<x>", "'s'", ""])),
                     "h": plx_res(r, r.choice([0, 1, 5, -5, 2**40])),
                     "e": None})
    for c in pool:
        c["e"] = plx_res(r, r.choice([{"b": True}, {"b": False}, {"i": "0x3"}, {"o": r.randrange(len(pool))}]))
    return pool


def plx_rdata(r, n):
    k = r.random()
    if k < 0.55:
        return {"i": hex(plx_rint(r))}
    if k < 0.75:
        return {"b": r.random() < 0.5}
    return {"o": r.randrange(n)}


def plx_uid_case(r):
    pool = plx_pool(r)
    op = r.choice(["init", "repr", "reduce", "eq", "hash"])
    c = {"mod": "textlibs", "fn": "plist.uid", "op": op, "pool": pool, "d": plx_rdata(r, len(pool)),
         "cls": r.choice(["UID", "UID", "MyUID", "U2"])}
    if op == "eq":
        c["other"] = plx_rdata(r, len(pool)) if r.random() < 0.8 else None
    return c


def plx_uid_run(c):
    pool = []
    for k, spec in enumerate(c["pool"]):
        pool.append(PlxObj(k, spec, pool))
    cls = plistlib.UID if c["cls"] == "UID" else type(c["cls"], (plistlib.UID,), {})
    d = plx_data(c["d"], pool)
    op = c["op"]
    if op == "init":
        return common.py_result(lambda: plx_enc(cls(d).data, pool))
    u = cls(0)
    u.data = d
    if op == "repr":
        return common.py_result(lambda: repr(u))
    if op == "hash":
        return common.py_result(lambda: u.__hash__())
    if op == "eq":
        if c["other"] is None:
            other = "notuid"
        else:
            other = plistlib.UID(0)
            other.data = plx_data(c["other"], pool)

        def eq():
            res = u.__eq__(other)
            return "NI" if res is NotImplemented else plx_enc(res, pool)
        return common.py_result(eq)
    # reduce, then rebuild the way copy.copy does

    def rebuild():
        f, args = u.__reduce__()
        assert f is cls and len(args) == 1 and args[0] is d
        v = _pl_copy.copy(u)
        assert type(v) is cls
        return plx_enc(v.data, pool)
    return common.py_result(rebuild)


def plx_b64_case(r):
    k = r.random()
    if r.random() < 0.5:
        if k < 0.8:
            s = {"y": [r.randrange(256) for _ in range(r.choice([0, 1, 2, 3, 4, 56, 57, 58, 100, r.randint(0, 300)]))]}
        elif k < 0.9:
            s = {"s": [97, 98]}
        else:
            s = {"x": "int"}
        w = r.choice([-1, -2**64, 0, 1, 2, 3, 4, 5, 7, 8, 16, 75, 76, 77, 79, 80, 2**64 - 1, 2**64, 2**70,
                      r.randint(0, 200)])
        return {"mod": "textlibs", "fn": "plist.b64e", "s": s, "w": w}
    alpha = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    if k < 0.4:
        raw = bytes(r.randrange(256) for _ in range(r.randint(0, 60)))
        t = plistlib._encode_base64(raw, r.choice([0, 4, 16, 76])).decode()
    else:
        t = "".join(r.choice(alpha + "=\n \t\r\xe9€\ud800!") for _ in range(r.randint(0, 30)))
    if r.random() < 0.5:
        try:
            s = {"y": list(t.encode("utf-8"))}
        except UnicodeEncodeError:
            s = {"s": cps(t)}
    elif r.random() < 0.95:
        s = {"s": cps(t)}
    else:
        s = {"x": "int"}
    return {"mod": "textlibs", "fn": "plist.b64d", "s": s}


def plx_b64_arg(s):
    if "y" in s:
        return bytes(s["y"])
    if "s" in s:
        return txt(s["s"])
    return 5


def plx_esc_case(r):
    pool = [0, 1, 8, 9, 10, 11, 12, 13, 14, 31, 32, 38, 60, 62, 97, 0x7f, 0xe9, 0x20ac, 0xd800, 0x1f600, 59]
    t = [r.choice(pool) if r.random() < 0.5 else r.choice([10, 13, 38, 60, 62, 97, 98]) for _ in range(r.randint(0, 25))]
    if r.random() < 0.4:
        t = [c for c in t if c >= 32 or c in (9, 10, 13)]
    return {"mod": "textlibs", "fn": "plist.esc", "t": t}


def plx_dfs_case(r):
    def two_d():
        return "%02d" % r.choice([0, 1, 9, 10, 12, 13, 23, 24, 28, 29, 30, 31, 32, 59, 60, 99, r.randrange(100)])
    y = "%04d" % r.choice([0, 1, 1900, 1999, 2000, 2001, 2004, 2100, 9999, r.randrange(10000)])
    parts = [y]
    for sep in "--T::"[:r.randint(0, 5)]:
        parts.append(sep + two_d())
    s = "".join(parts) + ("Z" if r.random() < 0.85 else r.choice(["", "z", "+00:00", "Q"]))
    if r.random() < 0.3:
        s += r.choice(["", "junk", "Z", "\n", ".5"])
    if r.random() < 0.15:
        i = r.randrange(len(s) + 1)
        s = s[:i] + r.choice(["1", "-", "T", ":", "٢", "x", "", "Z"]) + s[i + 1:]
    if r.random() < 0.1:
        s = r.choice(["x", " ", "\n", "0", "+"]) + s
    return {"mod": "textlibs", "fn": "plist.dfs", "s": cps(s), "aware": r.random() < 0.5}


def plx_dts_case(r):
    us = r.choice([0, 1, -1, 999999, 10**6, PL_DT_MIN, PL_DT_MAX, -86400 * 10**6, 500000]) \
        if r.random() < 0.3 else r.randint(PL_DT_MIN, PL_DT_MAX)
    off = None if r.random() < 0.4 else r.choice([0, 3600 * 10**6, -3600 * 10**6, 1, -1,
                                                   86400 * 10**6 - 1, -(86400 * 10**6 - 1),
                                                   r.randint(-(86400 * 10**6 - 1), 86400 * 10**6 - 1)])
    aware = r.random() < 0.5
    if off is None and aware:
        # the driver converts local time as UTC's identity, which the probes of local_to_seconds
        # (one day either side) break near datetime.min/max: keep naive aware cases inside
        us = min(max(us, PL_DT_MIN + 2 * 86400 * 10**6), PL_DT_MAX - 2 * 86400 * 10**6)
    return {"mod": "textlibs", "fn": "plist.dts", "t": us, "o": off, "aware": aware}


def plx_dict_case(r):
    h = []
    n = r.randint(0, 8)
    items = []
    used = set()
    for _ in range(n):
        if r.random() < 0.8:
            s = r.choice(["", "a", "b", "B", "aa", "ab", "\xe9", "\U0001f600", "\ud800", "a\x00", "k" + str(r.randrange(20))])
            if ("s", s) in used:
                continue
            used.add(("s", s))
            h.append({"s": cps(s)})
        else:
            v = r.choice([0, 1, 5, 2**70, None])
            if ("o", v) in used:
                continue
            used.add(("o", v))
            h.append({"n": 0} if v is None else {"i": v})
        h.append({"l": []})
        items.append([len(h) - 2, len(h) - 1])
    h.append({"d" if r.random() < 0.7 else "fd": items})
    return {"mod": "textlibs", "fn": "plist.dict", "h": h, "root": len(h) - 1,
            "sort": r.random() < 0.7, "skip": r.random() < 0.5}


def plx_dict_run(c):
    objs = pl_build(c["h"])
    d = objs[c["root"]]

    def go():
        out = []
        for k, v in plistlib._dict_items(d, c["sort"], c["skip"]):
            ki = next(i for i, o in enumerate(objs) if o is k)
            vi = next(i for i, o in enumerate(objs) if o is v)
            out.append([ki, vi])
        return out
    return common.py_result(go)


def plx_leaf_case(r):
    k = r.random()
    if k < 0.25:
        return plx_uid_case(r)
    if k < 0.4:
        return plx_b64_case(r)
    if k < 0.55:
        return plx_esc_case(r)
    if k < 0.75:
        return plx_dfs_case(r)
    if k < 0.9:
        return plx_dts_case(r)
    return plx_dict_case(r)


def plx_leaf_run(c):
    fn = c["fn"]
    if fn == "plist.uid":
        return plx_uid_run(c)
    if fn == "plist.b64e":
        return common.py_result(lambda: list(plistlib._encode_base64(plx_b64_arg(c["s"]), c["w"])))
    if fn == "plist.b64d":
        return common.py_result(lambda: list(plistlib._decode_base64(plx_b64_arg(c["s"]))))
    if fn == "plist.esc":
        return common.py_result(lambda: cps(plistlib._escape(txt(c["t"]))))
    if fn == "plist.dfs":
        return common.py_result(lambda: pl_enc(plistlib._date_from_string(txt(c["s"]), c["aware"])))
    if fn == "plist.dts":
        assert _pl_time.timezone == 0 and _pl_time.daylight == 0, "plist.dts needs TZ=UTC"
        tz = None if c["o"] is None else _pl_dt.timezone(_pl_dt.timedelta(microseconds=c["o"]))
        d = (PL_EPOCH + _pl_dt.timedelta(microseconds=c["t"])).replace(tzinfo=tz)
        return common.py_result(lambda: cps(plistlib._date_to_string(d, c["aware"])))
    if fn == "plist.dict":
        return plx_dict_run(c)
    if fn == "plist.dw":
        return plx_dw_run(c)
    if fn == "plist.xw":
        assert _pl_time.timezone == 0 and _pl_time.daylight == 0, "plist.xw needs TZ=UTC"
        return plx_xw_run(c)
    return None


# ---- plistlib XML writer (PlistXmlWrite.lean) --------------------------------

class PlxFile:
    """A file whose write() records each call and raises ValueError('boom') at call `fail`."""

    def __init__(self, fail):
        self.fail, self.out = fail, []

    def write(self, x):
        if len(self.out) == self.fail:
            raise ValueError("boom")
        # no Python-level calls here: write runs with the frames the writer left it
        self.out.append({"b": list(x)} if isinstance(x, bytes) else {"s": list(map(ord, x))})


def plx_wres(f, k, v):
    if k == "exc":
        return {"ok": [f.out, {"exc": type(v).__name__, "msg": str(v)}]}
    return {"ok": [f.out, None]}


def plx_xw_case(r):
    c = pl_dumps_case(r)
    c["fn"] = "plist.xw"
    del c["fmt"]
    c["hdr"] = r.random() < 0.8
    c["lvl"] = r.choice([0, 0, 0, 1, 2, -1, 5, 12])
    c["fail"] = -1 if r.random() < 0.7 else r.randint(0, 12)
    if r.random() < 0.15:
        c["r"] = r.randint(1, 12)
    return c


PLX_ELEMS = ["a", "dict", "Dict", "key", "\xe9", "\ud800", "", "x y"]
PLX_TEXTS = ["", "a", "<&>", "a\r\nb", "\r", "\x01", "\x0b", "\t\n", "\xe9", "\ud800", "]]>"]


def plx_dw_case(r):
    ops = []
    for _ in range(r.randint(0, 8)):
        k = r.random()
        e = r.choice(PLX_ELEMS)
        if k < 0.3:
            ops.append(["b", cps(e)])
        elif k < 0.55:
            ops.append(["e", cps(e)])
        elif k < 0.8:
            v = None if r.random() < 0.3 else cps(r.choice(PLX_TEXTS))
            ops.append(["s", cps(e), v])
        else:
            line = r.choice(PLX_TEXTS + ["x"])
            ops.append(["w", cps(line), r.random() < 0.5])
    ind = r.choice(["\t", "  ", "", "\t \t"])
    return {"mod": "textlibs", "fn": "plist.dw", "lvl": r.choice([0, 0, 1, 2, -1, 3]),
            "ind": cps(ind), "indb": r.random() < 0.4, "ops": ops,
            "fail": -1 if r.random() < 0.7 else r.randint(0, 10),
            "r": 400 if r.random() < 0.8 else r.randint(1, 6)}


def plx_dw_run(c):
    f = PlxFile(c["fail"])
    ind = txt(c["ind"])
    ind = ind.encode() if c["indb"] else ind

    # constructed outside pl_with_frames: the frames an instantiation takes are the
    # interpreter's (specialized CALL_ALLOC_AND_ENTER_INIT), not plistlib's
    w = plistlib._DumbXMLWriter(f, c["lvl"], ind)

    def go():
        for op in c["ops"]:
            if op[0] == "b":
                w.begin_element(txt(op[1]))
            elif op[0] == "e":
                w.end_element(txt(op[1]))
            elif op[0] == "s":
                w.simple_element(txt(op[1]), None if op[2] is None else txt(op[2]))
            else:
                line = txt(op[1])
                w.writeln(line if op[2] else line.encode("utf-8", "surrogatepass"))
    k, v = pl_with_frames(c["r"], lambda: go())
    return plx_wres(f, k, v)


def plx_xw_run(c):
    objs = pl_build(c["h"])
    root = objs[c["root"]]
    f = PlxFile(c["fail"])
    try:
        w = plistlib._PlistWriter(f, c["lvl"], b"\t", c["hdr"], c["sort"], c["skip"], c["aware"])
    except Exception as e:
        return plx_wres(f, "exc", e)
    k, v = pl_with_frames(c["r"], lambda: w.write(root))
    return plx_wres(f, k, v)


# ---- plist XML reader (PlistXmlRead.lean): _PlistParser over the events expat delivers ----

import collections as _plr_coll  # noqa: E402
import functools as _plr_ft  # noqa: E402
from io import BytesIO as _plr_BytesIO  # noqa: E402
from xml.parsers.expat import ParserCreate as _plr_ParserCreate  # noqa: E402

PLR_DT = {"dict": dict, "odict": _plr_coll.OrderedDict, "list": list, "other": object,
          "raise": _plr_ft.partial(int, "x")}
PLR_TEXT = {
    "integer": ["0", "1", "-1", "12", "0x1F", "0X1f", "0x", "0xg", " 7", "7 ", "1_000", "+5", "-0x10",
                "x0x1", "0b101", "1.5", "", "9" * 30, "9" * 4301, "١٢", "0x" + "f" * 20],
    "real": ["0", "1.5", "-0.0", "1e5", "1e400", "-1e400", "nan", "-inf", "Infinity", "", "x", " 2.5 ",
             "1_0.5", "0x1p3", "4.9e-324", "١.5"],
    "data": ["", "AAEC", "AAE=", "YQ==", "Y", "!!", "YW Jj", "YQ", "YQ===", "€", "AA\nEC", "Y\tQ=="],
    "date": ["2001-01-01T00:00:00Z", "2024-02-29T12:34:56Z", "2001", "2001-02", "2001-13",
             "1999-12-31T23:59:60Z", "0000-01-01T00:00:00Z", "2023-02-29T00:00:00Z", "9999-12-31T23:59:59Z",
             "2001-01-01T24:00:00Z", "x", "", "2001-01-01T00:00:00", "1969-07-20T20:17:40Z"],
    "string": ["", "a", "x y", "€", "&", "<b>", "line\nbreak", "\U0001f600", "  "],
    "key": ["", "", "a", "b", "key", "a", "€", " "],
}
PLR_LEAF = ["key", "string", "integer", "real", "true", "false", "data", "date", "foo", "key", "string"]


def plr_esc(t):
    return t.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def plr_text(r, name):
    t = r.choice(PLR_TEXT.get(name, PLR_TEXT["string"]))
    if r.random() < 0.05:
        return "<![CDATA[" + t.replace("]]>", "") + "]]>"
    return plr_esc(t)


def plr_leaf(r, name=None):
    name = name or r.choice(PLR_LEAF)
    if r.random() < 0.1:
        return "<%s/>" % name
    return "<%s>%s</%s>" % (name, plr_text(r, name), name)


def plr_node(r, depth):
    if depth > 3 or r.random() < 0.5:
        return plr_leaf(r)
    name = r.choice(["dict", "dict", "array", "array", "plist", "foo"])
    sep = r.choice(["", "\n", "\n\t", " "])
    kids = []
    for _ in range(r.choice([0, 1, 1, 2, 3, 4])):
        if name == "dict" and r.random() < 0.85:
            k = r.random()
            if k < 0.85:
                kids.append(plr_leaf(r, "key"))
            elif k < 0.92:
                kids.append(plr_leaf(r, "key"))
                kids.append(plr_leaf(r, "key"))
            if r.random() < 0.92:
                kids.append(plr_node(r, depth + 1))
        else:
            kids.append(plr_node(r, depth + 1))
    if not kids and r.random() < 0.3:
        return "<%s/>" % name
    return "<%s>" % name + sep + sep.join(kids) + sep + "</%s>" % name


def plr_doc(r):
    head = r.choice(['<?xml version="1.0" encoding="UTF-8"?>\n', "", '<?xml version="1.0"?>'])
    k = r.random()
    if k < 0.06:
        head += '<!DOCTYPE plist [<!ENTITY e "x">]>\n'
    elif k < 0.08:
        head += '<!DOCTYPE plist [<!ENTITY e SYSTEM "f">]>\n'
    elif k < 0.4:
        head += ('<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
                 '"http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n')
    sep = r.choice(["", "\n"])
    body = sep.join(plr_node(r, 0) for _ in range(r.choice([0, 1, 1, 1, 1, 2, 3])))
    if r.random() < 0.85:
        doc = head + '<plist version="1.0">' + sep + body + sep + "</plist>\n"
    else:
        doc = head + (body if body.startswith("<") and r.random() < 0.7 else "<x>" + body + "</x>")
    if r.random() < 0.04:
        doc = doc[:r.randrange(len(doc) + 1)]
    if r.random() < 0.04 and doc:
        i = r.randrange(len(doc))
        doc = doc[:i] + r.choice("<>&/x\n") + doc[i + 1:]
    if r.random() < 0.03 and "<plist" in doc:
        doc = doc.replace("<plist", "<plist>&e;<q", 1).replace("</plist>", "</q></plist>", 1)
    return doc.encode("utf-8")


def plr_events(data):
    p = _plr_ParserCreate()
    evs = []
    p.StartElementHandler = lambda n, a: evs.append(["s", cps(n), p.CurrentLineNumber])
    p.EndElementHandler = lambda n: evs.append(["e", cps(n), p.CurrentLineNumber])
    p.CharacterDataHandler = lambda d: evs.append(["c", cps(d), p.CurrentLineNumber])
    p.EntityDeclHandler = lambda *a: evs.append(["n", p.CurrentLineNumber])
    try:
        p.ParseFile(_plr_BytesIO(data))
        fin = None
    except Exception as e:
        fin = {"exc": type(e).__name__, "msg": str(e)}
    return evs, fin


def plr_case(r):
    data = plr_doc(r)
    evs, fin = plr_events(data)
    dt = r.choice(["dict"] * 6 + ["odict", "list", "other", "raise"])
    fr = 400 if r.random() < 0.9 else r.randint(1, 8)
    return {"mod": "textlibs", "fn": "plist.xr", "data": list(data), "evs": evs, "fin": fin, "dt": dt,
            "aware": r.random() < 0.3, "r": fr}


def plr_enc(o):
    n = [0]

    def go(o):
        if isinstance(o, (dict, list)) or type(o) is object:
            i = n[0]
            n[0] += 1
            if isinstance(o, dict):
                return {"D": i, "v": [[{"s": cps(k)}, go(v)] for k, v in o.items()]}
            if isinstance(o, list):
                return {"L": i, "v": [go(x) for x in o]}
            return {"O": i}
        if o is None:
            return {"n": 0}
        if isinstance(o, bool):
            return {"b": o}
        if isinstance(o, int):
            return {"i": hex(o)}
        if isinstance(o, float):
            return {"f": float_bits(o)}
        if isinstance(o, _pl_dt.datetime):
            return {"t": (o.replace(tzinfo=None) - PL_EPOCH) // PL_US, "a": o.tzinfo is not None}
        if isinstance(o, bytes):
            return {"y": list(o)}
        if isinstance(o, str):
            return {"s": cps(o)}
        raise TypeError(type(o))
    return go(o)


def plr_run(c):
    data = bytes(c["data"])
    # constructed outside pl_with_frames, as the writer cases do
    p = plistlib._PlistParser(PLR_DT[c["dt"]], c["aware"])
    k, v = pl_with_frames(c["r"], lambda: p.parse(_plr_BytesIO(data)))
    if k == "exc":
        return {"exc": type(v).__name__, "msg": str(v)}
    return {"ok": plr_enc(v)}


# ---- plistlib on file objects (PlistBinFile.lean, PlistFileIO.lean, PlistFileDiff.lean) ----

class PlbFile:
    """write() records each call and raises ValueError('boom'), struct.error('boom') or
    UnicodeEncodeError('ascii', 'x', 0, 1, 'boom') (by `wexc`) when `wfail` calls are recorded (when
    `wrec`, it records that call before raising); tell() returns `base` plus the length written
    so far and raises OSError(29) at tell call `tfail`."""

    def __init__(self, base, wfail, tfail, wexc="ValueError", wrec=False):
        self.base, self.wfail, self.tfail, self.out, self.n, self.nt = base, wfail, tfail, [], 0, 0
        self.wexc, self.wrec = wexc, wrec

    def write(self, x):
        if len(self.out) == self.wfail:
            if self.wrec:
                self.out.append({"b": list(x)} if isinstance(x, (bytes, bytearray)) else {"s": list(map(ord, x))})
                self.n += len(x)
            # made inline (C constructors): a helper would be a Python frame under the frame limit
            if self.wexc == "error":
                raise struct.error("boom")
            if self.wexc == "UnicodeEncodeError":
                raise UnicodeEncodeError("ascii", "x", 0, 1, "boom")
            raise ValueError("boom")
        self.out.append({"b": list(x)} if isinstance(x, (bytes, bytearray)) else {"s": list(map(ord, x))})
        self.n += len(x)

    def tell(self):
        if self.nt == self.tfail:
            raise OSError(29, "Illegal seek")
        self.nt += 1
        return self.base + self.n


# _is_fmt_xml encodes its prefixes with these codecs; the first lookup of a codec runs Python
# code (encodings.search_function), which under a small frame limit raises RecursionError once
for _pl_enc in ("ascii", "utf-8", "utf-16-be", "utf-16-le"):
    "x".encode(_pl_enc)


class PllFile:
    """read(n)/seek(pos) over a buffer, logged; call number `rfail` (a read) raises OSError(5),
    call number `sfail` (a seek) OSError(29)."""

    def __init__(self, data, pos, rfail, sfail):
        self.data, self.pos, self.rfail, self.sfail, self.log = data, pos, rfail, sfail, []

    def read(self, n):
        if len(self.log) == self.rfail:
            raise OSError(5, "Input/output error")
        b = self.data[self.pos:self.pos + n]
        self.pos += len(b)
        self.log.append(["read", n])
        return b

    def seek(self, p):
        if len(self.log) == self.sfail:
            raise OSError(29, "Illegal seek")
        self.pos = p
        self.log.append(["seek", p])


def _pll_parse_xml(self, fp):
    fp.log.append(["pxml", fp.pos])
    return [fp.log, bool(self._aware_datetime), PL_DT_IDS.get(id(self._dict_type), "?")]


def _pll_parse_bin(self, fp):
    fp.log.append(["pbin", fp.pos])
    return [fp.log, bool(self._aware_datime), PL_DT_IDS.get(id(self._dict_type), "?")]


# ---- dict_type for the plist.bp and plist.load cases (PlistFileDiff.lean harnessD) ----

import collections as _pl_coll  # noqa: E402

PL_DT = {"log": [], "nnew": 0, "nset": 0, "made": 0, "T": dict, "nfail": -1, "nexc": "",
         "sfail": -1, "sexc": ""}
PL_DT_EXC = {"TypeError": TypeError, "KeyError": KeyError, "ValueError": ValueError}


class LogDict(dict):
    """A dict whose Python __setitem__ counts its calls, raises at call `sfail`, else logs
    ["set", len(self)] and stores."""

    def __setitem__(self, k, v):
        n = PL_DT["nset"]
        PL_DT["nset"] += 1
        if n == PL_DT["sfail"]:
            raise PL_DT_EXC[PL_DT["sexc"]]("si")
        PL_DT["log"].append(["set", len(self)])
        super().__setitem__(k, v)


def pl_dt_factory():
    """dict_type as a Python function: counts its calls, raises at call `nfail`, else logs
    ["new", k] (k objects made so far) and returns T()."""
    k = PL_DT["nnew"]
    PL_DT["nnew"] += 1
    if k == PL_DT["nfail"]:
        raise PL_DT_EXC[PL_DT["nexc"]]("dt")
    PL_DT["log"].append(["new", PL_DT["made"]])
    PL_DT["made"] += 1
    return PL_DT["T"]()


PL_DT_TYPES = {"dict": dict, "OrderedDict": _pl_coll.OrderedDict, "LogDict": LogDict, "list": list}
PL_DT_NAMED = {"dict": dict, "OrderedDict": _pl_coll.OrderedDict, "list": list, "fn": pl_dt_factory}


# looked up by C calls only: the patched parse must push no frame of its own
PL_DT_IDS = {id(v): k for k, v in PL_DT_NAMED.items()}


def pl_dt_setup(c):
    """Reset the state and return the dict_type of case `c` (`dict` when it has no "dt")."""
    dt = c.get("dt", {"T": "dict", "f": False, "nfail": -1, "nexc": "", "sfail": -1, "sexc": ""})
    PL_DT.update(log=[], nnew=0, nset=0, made=0, T=PL_DT_TYPES[dt["T"]], nfail=dt["nfail"],
                 nexc=dt["nexc"], sfail=dt["sfail"], sexc=dt["sexc"])
    return pl_dt_factory if dt["f"] else PL_DT["T"]


def pl_dt_cfg(r):
    T = r.choice(["dict", "OrderedDict", "LogDict", "LogDict", "LogDict", "list"])
    f = r.random() < 0.5
    exc = ["TypeError", "KeyError", "ValueError"]
    return {"T": T, "f": f, "nfail": r.choice([-1, -1, 0, 1, 2, 3]) if f else -1, "nexc": r.choice(exc),
            "sfail": r.choice([-1, -1, 0, 1, 2, 4]) if T == "LogDict" else -1, "sexc": r.choice(exc)}


def pl_rand_tree(r, depth=0):
    """A random nest of dicts (str keys) and lists with a few leaves, for dict-rich files."""
    k = r.random()
    if depth > 3 or k < 0.3:
        return r.choice([0, 1, -1, 2**40, "a", "k", "", b"x", 1.5, True,
                         plistlib.UID(3)])
    if k < 0.75:
        return {r.choice(["a", "b", "c", "key", ""]): pl_rand_tree(r, depth + 1)
                for _ in range(r.randint(0, 3))}
    return [pl_rand_tree(r, depth + 1) for _ in range(r.randint(0, 3))]


def pl_fres(f, k, v):
    if k == "exc":
        return {"ok": [None, {"exc": type(v).__name__, "msg": str(v)}]}
    return {"ok": [f.out, None]}


def pl_dict_file(r):
    """A small object table aimed at _read_object's dict branch (:629-639): dicts whose key and
    value refs point at dicts (themselves included: a cycle ends at the cache, :634), lists,
    strings, ints, an unknown token, a ref past the table, or a dict whose ref lists run past the
    end of the file (dict_type must not be called before both lists are read)."""
    n = r.randint(1, 6)

    def ref():
        return n if r.random() < 0.03 else r.randrange(n)
    objs = []
    for _ in range(n):
        k = r.random()
        if k < 0.5:
            m = r.choice([0, 1, 1, 2, 3])
            objs.append(bytes([0xD0 | m]) + bytes(ref() for _ in range(2 * m)))
        elif k < 0.6:
            m = r.choice([0, 1, 2])
            objs.append(bytes([0xA0 | m]) + bytes(ref() for _ in range(m)))
        elif k < 0.75:
            objs.append(b"\x51" + r.choice([b"a", b"b", b"k"]))
        elif k < 0.82:
            objs.append(bytes([0x10, r.randrange(4)]))
        elif k < 0.9:
            objs.append(bytes([r.choice([0x70, 0x90, 0xC0])]))
        else:
            objs.append(bytes([0xDF, 0x10, r.choice([200, 255])]))
    offsets, body = [], b""
    for o in objs:
        offsets.append(8 + len(body))
        body += o
    tbl = 8 + len(body)
    top = 0 if r.random() < 0.8 else r.randrange(n)
    trailer = bytes(6) + bytes([1, 1]) + struct.pack(">QQQ", n, top, tbl)
    return b"bplist00" + body + bytes(offsets) + trailer


def pl_io_case(r):
    k = r.random()
    if k < 0.3:
        c = pl_dumps_case(r)
        c["fn"] = "plist.dump"
        c["fmt"] = r.choice(["binary"] * 6 + ["xml"] * 3 + ["none", "'xml'", "3", "[]"])
    elif k < 0.6:
        c = pl_dumps_case(r)
        c["fn"] = "plist.bw"
        del c["fmt"]
        c["aw"] = None if r.random() < 0.3 else c["aware"]
        if c["aw"] is None:
            c["aware"] = False
    elif k < 0.75:
        c = pl_loads_case(r)
        if "s" in c:
            c["b"] = list(txt(c.pop("s")).encode("utf-8", "surrogatepass"))
        c["fn"] = "plist.bp"
        c["aw"] = None if r.random() < 0.3 else c["aware"]
        if r.random() < 0.6:
            c["dt"] = pl_dt_cfg(r)
            k2 = r.random()
            if k2 < 0.4:
                c["b"] = list(plistlib.dumps(pl_rand_tree(r), fmt=plistlib.FMT_BINARY))
                c["r"] = 400 if r.random() < 0.85 else r.randint(1, 14)
            elif k2 < 0.8:
                c["b"] = list(pl_dict_file(r))
                c["r"] = 400 if r.random() < 0.9 else r.randint(1, 14)
                if r.random() < 0.6:
                    c["dt"].update(f=True, nfail=r.choice([-1, 0, 1, 2, 3]))
        return c
    else:
        data = r.choice([pl_file(r), pl_file(r), b"<?xml version", b"<plist>", b"\xef\xbb\xbf<plist",
                         b"bplist00", b"", bytes(r.randrange(256) for _ in range(r.randint(0, 40)))])
        if r.random() < 0.3:
            data = bytes(r.randrange(256) for _ in range(r.randint(0, 12))) + data
        pos = 0 if r.random() < 0.6 else r.randint(0, len(data) + 3)
        fmt = r.choice(["none"] * 6 + ["xml", "binary", "'xml'", "3", "[]"])
        return {"mod": "textlibs", "fn": "plist.load", "b": list(data), "pos": pos, "fmt": fmt,
                "aware": r.random() < 0.5, "rfail": -1 if r.random() < 0.7 else r.randint(0, 2),
                "sfail": -1 if r.random() < 0.7 else r.randint(0, 2),
                "r": 400 if r.random() < 0.8 else r.randint(1, 5),
                "dtn": r.choice(["dict", "dict", "OrderedDict", "list", "fn"])}
    c["base"] = 0 if r.random() < 0.6 else r.choice([1, 7, 255, 256, 65536, 2**32, 2**64 - 40, 2**64])
    c["wfail"] = -1 if r.random() < 0.7 else r.randint(0, 12)
    c["wexc"] = r.choice(["ValueError", "error", "UnicodeEncodeError"])
    c["wrec"] = r.random() < 0.5
    if c["fn"] == "plist.bw" and r.random() < 0.25:
        # the two try blocks of _write_object (:787-791, :821-827): a negative int and a str,
        # with the file's write raising at one of the first few calls
        neg = r.choice([-1, -2, -255, -2**31, -2**63, -2**63 - 1, -2**64, -r.randrange(1, 2**63)])
        st = r.choice([[97], [97, 98, 99], list(range(97, 97 + 15)), [233], [8364, 97], [0x1F600], []])
        c["h"], c["root"] = [{"l": [1, 2]}, {"i": neg}, {"s": st}], 0
        c["wfail"] = r.randint(0, 6)
    c["tfail"] = -1 if r.random() < 0.8 else r.randint(0, 12)
    if r.random() < 0.15:
        c["r"] = r.randint(1, 14)
    return c


def pl_io_run(c):
    fn = c["fn"]
    if fn == "plist.load":
        f = PllFile(bytes(c["b"]), c["pos"], c["rfail"], c["sfail"])
        old = plistlib._PlistParser.parse, plistlib._BinaryPlistParser.parse
        plistlib._PlistParser.parse, plistlib._BinaryPlistParser.parse = _pll_parse_xml, _pll_parse_bin
        try:
            k, v = pl_with_frames(c["r"], lambda: plistlib.load(f, fmt=PL_FMT[c["fmt"]],
                                                                 dict_type=PL_DT_NAMED[c.get("dtn", "dict")],
                                                                 aware_datetime=c["aware"]))
        finally:
            plistlib._PlistParser.parse, plistlib._BinaryPlistParser.parse = old
        if k == "exc":
            return {"ok": [None, {"exc": type(v).__name__, "msg": str(v)}]}
        return {"ok": v}
    if fn == "plist.bp":
        # made outside pl_with_frames, as the writer cases do
        dt = pl_dt_setup(c)
        p = plistlib._BinaryPlistParser(dt) if c["aw"] is None else \
            plistlib._BinaryPlistParser(dt, c["aw"])
        k, v = pl_with_frames(c["r"], lambda: p.parse(io.BytesIO(bytes(c["b"]))))
        if k == "exc":
            return {"exc": type(v).__name__, "msg": str(v)}
        return {"ok": {"v": pl_enc(v), "log": PL_DT["log"]}}
    if fn in ("plist.dump", "plist.xw"):
        assert _pl_time.timezone == 0 and _pl_time.daylight == 0, "plist.dump needs TZ=UTC"
    objs = pl_build(c["h"])
    root = objs[c["root"]]
    f = PlbFile(c["base"], c["wfail"], c["tfail"], c.get("wexc", "ValueError"), c.get("wrec", False))
    if fn == "plist.dump":
        k, v = pl_with_frames(c["r"], lambda: plistlib.dump(
            root, f, fmt=PL_FMT[c["fmt"]], sort_keys=c["sort"], skipkeys=c["skip"],
            aware_datetime=c["aware"]))
        return pl_fres(f, k, v)
    w = plistlib._BinaryPlistWriter(f, c["sort"], c["skip"]) if c["aw"] is None else \
        plistlib._BinaryPlistWriter(f, c["sort"], c["skip"], c["aw"])
    k, v = pl_with_frames(c["r"], lambda: w.write(root))
    return pl_fres(f, k, v)


PLX_KINDS = os.environ.get("PLIST_KINDS", "")


@area("plist", 8)
class PlistArea:
    """plistlib's binary reader and writer and format detection (PlistModel.lean, PlistWrite.lean)."""

    @classmethod
    def gen(cls, r):
        if PLX_KINDS == "leaf" or (not PLX_KINDS and r.random() < 0.3):
            return plx_leaf_case(r)
        if PLX_KINDS == "detect":
            return pl_detect_case(r)
        if PLX_KINDS == "xr" or (not PLX_KINDS and r.random() < 0.2):
            return plr_case(r)
        if PLX_KINDS == "io" or (not PLX_KINDS and r.random() < 0.25):
            return pl_io_case(r)
        if PLX_KINDS == "xw" or (not PLX_KINDS and r.random() < 0.2):
            return plx_dw_case(r) if r.random() < 0.4 else plx_xw_case(r)
        k = r.random()
        if k < 0.5:
            return pl_loads_case(r)
        if k < 0.75:
            return pl_dumps_case(r)
        if k < 0.95:
            return pl_dumps_case(r, "plist.rt")
        return pl_detect_case(r)

    @classmethod
    def run(cls, c):
        fn = c["fn"]
        if fn == "plist.xr":
            return plr_run(c)
        if fn in ("plist.dump", "plist.bw", "plist.bp", "plist.load"):
            return pl_io_run(c)
        res = plx_leaf_run(c)
        if res is not None:
            return res
        if fn == "plist.detect":
            b = bytes(c["b"])
            return {"ok": [plistlib._is_fmt_xml(b), plistlib._is_fmt_binary(b)]}
        if fn == "plist.loads":
            arg = bytes(c["b"]) if "b" in c else txt(c["s"])
            fmt = PL_FMT[c["fmt"]]
            k, v = pl_with_frames(c["r"], lambda: plistlib.loads(arg, fmt=fmt, aware_datetime=c["aware"]))
            if k == "exc":
                return {"exc": type(v).__name__, "msg": str(v)}
            return {"ok": pl_enc(v)}
        objs = pl_build(c["h"])
        root = objs[c["root"]]
        fmt = PL_FMT[c["fmt"]]
        k, v = pl_with_frames(c["r"], lambda: plistlib.dumps(
            root, fmt=fmt, sort_keys=c["sort"], skipkeys=c["skip"], aware_datetime=c["aware"]))
        if fn == "plist.dumps":
            if k == "exc":
                return {"exc": type(v).__name__, "msg": str(v)}
            return {"ok": list(v)}
        if k == "exc":
            return {"ok": {"wexc": type(v).__name__}}
        k, v = pl_with_frames(c["r2"], lambda: plistlib.loads(v, aware_datetime=c["aware"]))
        if k == "exc":
            return {"ok": {"exc": type(v).__name__, "msg": str(v)}}
        return {"ok": {"ok": pl_enc(v)}}


# ---- queue.SimpleQueue.get on a queue holding one item -----------------------

import math  # noqa: E402
import queue  # noqa: E402
from fractions import Fraction  # noqa: E402

assert queue.SimpleQueue.__module__ == "_queue"


@area("sq", 3)
class SqArea:
    """`get(block, timeout)` of the C SimpleQueue (`sq.get_c`) and of `_PySimpleQueue` (`sq.get_py`).

    "k" is the kind of timeout: none, int, float (given by its exact ratio), frac (a Fraction),
    inf (float('inf')) or nan (float('nan')); "n" and "d" are the ratio as decimal strings. Only
    plain int, float and Fraction objects are generated: the model does not cover subclasses or
    objects with their own __index__, __float__ or __lt__.
    """
    B = 2 ** 63
    NEAR = [1, 2, 100, 255, 256, 257, 511, 512, 513, 1023, 1024, 1025, 2047, 2048, 2049, 4096, 10 ** 6]
    FLOATS = [9223372036.854775, 9223372036.854776, -9223372036.854776, -9223372036.854777, 5e-324, -5e-324,
              -0.0, 0.0, 1e-9, -1e-9, 1e-10, -1e-10, 0.5, 1e300, -1e300, 1.7976931348623157e308]

    @classmethod
    def gen(cls, r):
        c = {"mod": "textlibs", "fn": r.choice(["sq.get_c", "sq.get_py"]), "block": r.random() < 0.85,
             "k": "none", "n": "0", "d": "1"}
        k = r.random()
        if k < 0.04:
            return c
        if k < 0.07:
            c["k"] = r.choice(["inf", "nan"])
            return c
        if k < 0.22:
            n = r.choice([0, 1, -1, 2, 9223372036, 9223372037, -9223372036, -9223372037, cls.B, -cls.B, 10 ** 30,
                          -10 ** 30, r.randrange(-10 ** 11, 10 ** 11), r.randrange(-50, 50)])
            c.update(k="int", n=str(n))
            return c
        if k < 0.45:  # a Fraction of nanoseconds next to the ends of PyTime_t
            off = r.choice([0, 1, -1]) * r.choice(cls.NEAR) if r.random() < 0.8 else r.randrange(-5000, 5000)
            n = (cls.B - 1 + off) if r.random() < 0.7 else -(cls.B + off)
            c.update(k="frac", n=str(n), d=str(10 ** 9))
            return c
        if k < 0.62:  # around 0 and -1 ns
            n = r.choice([-1, 1, -2, 2, -3, 0, -999999999, -1000000001, -(10 ** 9), r.randrange(-3 * 10 ** 9, 10)])
            d = r.choice([10 ** 9, 10 ** 10, 10 ** 9 + 1, 10 ** 9 - 1, 3 * 10 ** 9, 2 ** 30, 7, 10 ** 18, 1])
            c.update(k="frac", n=str(n), d=str(d))
            return c
        if k < 0.85:
            f = r.choice([r.uniform(-10, 10), r.uniform(-2e-9, 2e-9), r.uniform(9.2233e9, 9.2234e9),
                          r.uniform(-9.2234e9, -9.2233e9), r.uniform(-1e300, 1e300), r.choice(cls.FLOATS)])
            a, b = f.as_integer_ratio()
            c.update(k="float", n=str(a), d=str(b))
            return c
        c.update(k="frac", n=str(r.randrange(-10 ** 22, 10 ** 22)), d=str(r.randrange(1, 10 ** 13)))
        return c

    @classmethod
    def run(cls, c):
        k, n, d = c["k"], int(c["n"]), int(c["d"])
        t = {"none": None, "int": n, "inf": math.inf, "nan": math.nan}.get(k, k)
        if k == "float":
            t = n / d
            assert Fraction(t) == Fraction(n, d)
        elif k == "frac":
            t = Fraction(n, d)
        q = (queue.SimpleQueue if c["fn"] == "sq.get_c" else queue._PySimpleQueue)()
        q.put(7)
        return common.py_result(lambda: q.get(block=c["block"], timeout=t))


# ---- fnmatch ---------------------------------------------------------------

@area("fnmatch", 6)
class FnmatchArea:
    """Lib/fnmatch.py. translate, _translate and _join_translated_parts run as they are; for
    fnmatchcase, fnmatch, filter and filterfalse, fnmatch's `re` is a fake whose compile and match
    are fixed functions of their arguments (the model's callbacks `cp` and `mt`, FnmatchDiff.lean),
    with the lru_cache cleared around each case."""
    PARTS = ["*", "**", "***", "?", "[", "]", "!", "-", "\\", "^", "&", "&&", "~~", "||", "|", "~", "a", "b", "c", "z", "A", "0",
             "9", ".", "(", ")", " ", "\n", "\xe9", "Ā", "[!", "[]", "[!]", "[a-z]", "[z-a]", "[!b-a", "-]", "[^", "[[", ":]",
             "\x00", "{", "$", "#", "+", "--", "a-", "-a", "b-a", "[]-", "[!]-", "]]"]
    NAME_PARTS = ["a", "b", "c", "z", "-", "]", "[", "^", "\\", ".", "\n", "\xe9", "!", "*", "?", "&", "", "ab", "Ā"]

    @classmethod
    def pat_text(cls, r, latin=False):
        t = "".join(r.choice(cls.PARTS) for _ in range(r.choice([0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 8, 10])))
        return t.encode("latin-1", "replace").decode("latin-1") if latin else t

    @classmethod
    def name_text(cls, r):
        return "".join(r.choice(cls.NAME_PARTS) for _ in range(r.choice([0, 1, 1, 2, 3, 4, 6])))

    @classmethod
    def pv(cls, r, t):
        if r.random() < 0.2:
            return {"b": list(t.encode("latin-1", "replace"))}
        return {"s": cps(t)}

    @classmethod
    def arg(cls, r, pat):
        x = r.random()
        t = cls.pat_text(r) if pat else cls.name_text(r)
        if x < 0.84:
            return cls.pv(r, t)
        if x < 0.92:
            return {"pl": cls.pv(r, t)}
        if x < 0.95:
            return {"pl": {"raise": r.choice([["ValueError", "boom"], ["TypeError", "boom"]])}}
        if x < 0.97:
            return {"pl": {"bad": "int"}}
        return {"o": r.choice(["int", "NoneType"])}

    @classmethod
    def gen(cls, r):
        f = r.choice(["translate"] * 5 + ["tparts", "join", "fnmatchcase", "fnmatchcase", "fnmatch", "fnmatch", "filter",
                                         "filterfalse"])
        c = {"mod": "textlibs", "fn": "fnmatch." + f}
        if f == "translate":
            x = r.random()
            if x < 0.9:
                c["pat"] = {"s": cps(cls.pat_text(r))}
            elif x < 0.96:
                c["pat"] = {"b": list(cls.pat_text(r).encode("latin-1", "replace"))[:r.choice([0, 0, 1, 3])]}
            else:
                c["pat"] = {"o": r.choice(["int", "NoneType"])}
        elif f == "tparts":
            c.update(pat=cps(cls.pat_text(r)), star=cps(r.choice(["*", "", ".*", "\xe9x"])), qm=cps(r.choice([".", "", "[^/]"])))
        elif f == "join":
            parts = [cps(r.choice(["a", "", ".", "\\*", "(?>", "[x]", "\xe9"])) for _ in range(r.randint(0, 7))]
            si = sorted(r.sample(range(len(parts)), r.randint(0, len(parts))))
            c.update(parts=parts, si=si)
        elif f == "fnmatchcase":
            x = r.random()
            if x < 0.6:
                c["pat"] = {"s": cps(cls.pat_text(r))}
            elif x < 0.85:
                c["pat"] = {"b": list(cls.pat_text(r, True).encode("latin-1"))}
            elif x < 0.9:
                c["pat"] = {"pl": {"s": cps("a")}}
            else:
                c["pat"] = {"o": r.choice(["int", "NoneType", "list"])}
            c["name"] = cls.arg(r, False)
        elif f == "fnmatch":
            c.update(name=cls.arg(r, False), pat=cls.arg(r, True))
        else:
            c["pat"] = cls.arg(r, True)
            if r.random() < 0.05:
                c["names"] = {"o": "int"}
            else:
                c["names"] = {"xs": [cls.arg(r, False) for _ in range(r.randint(0, 5))]}
                if r.random() < 0.15:
                    c["names"]["stop"] = r.choice([["ValueError", "iboom"], ["TypeError", "iboom"]])
        return c

    class FakeRe:
        @staticmethod
        def compile(res):
            k = list(res) if isinstance(res, bytes) else cps(res)
            if sum(k) % 7 == 0:
                raise ValueError("cboom")
            return FnmatchArea.FakePat(isinstance(res, bytes), k)

    class FakePat:
        def __init__(self, b, k):
            self.b, self.k = b, k

        def match(self, name):
            if isinstance(name, str):
                nb, w = False, cps(name)
            elif isinstance(name, bytes):
                nb, w = True, list(name)
            else:
                raise TypeError(f"expected string or bytes-like object, got '{type(name).__name__}'")
            if nb != self.b:
                raise TypeError("cannot use a bytes pattern on a string-like object" if self.b else
                                "cannot use a string pattern on a bytes-like object")
            if 33 in w:
                raise ValueError("mboom")
            return self if (sum(self.k) + sum(w)) % 3 == 0 else None

    @classmethod
    def run(cls, c):
        import fnmatch
        f = c["fn"].split(".")[1]

        def body():
            if f == "translate":
                p = c["pat"]
                o = txt(p["s"]) if "s" in p else bytes(p["b"]) if "b" in p else {"int": 1, "NoneType": None}[p["o"]]
                return cps(fnmatch.translate(o))
            if f == "tparts":
                parts, si = fnmatch._translate(txt(c["pat"]), txt(c["star"]), txt(c["qm"]))
                return [[cps(x) for x in parts], si]
            if f == "join":
                return cps(fnmatch._join_translated_parts([txt(x) for x in c["parts"]], c["si"]))
            if f == "fnmatchcase":
                p = c["pat"]
                o = [] if p.get("o") == "list" else PathArea.obj(p)
                return fnmatch.fnmatchcase(PathArea.obj(c["name"]), o)
            if f == "fnmatch":
                return fnmatch.fnmatch(PathArea.obj(c["name"]), PathArea.obj(c["pat"]))
            nm = c["names"]
            if "o" in nm:
                names = 1
                objs = []
            else:
                objs = [PathArea.obj(j) for j in nm["xs"]]

                def gen():
                    yield from objs
                    if "stop" in nm:
                        raise mk_exc(nm["stop"])
                names = gen()
            res = getattr(fnmatch, f)(names, PathArea.obj(c["pat"]))
            return [nm["xs"][next(i for i, o in enumerate(objs) if o is x)] for x in res]

        saved = fnmatch.re
        fnmatch.re = cls.FakeRe
        fnmatch._compile_pattern.cache_clear()
        try:
            return common.py_result(body)
        finally:
            fnmatch.re = saved
            fnmatch._compile_pattern.cache_clear()



# ---- glob ------------------------------------------------------------------

import posixpath as _glob_posixpath  # noqa: E402
import types as _glob_types  # noqa: E402


def _glob_fresh(modname):
    """A private copy of a stdlib module, whose globals (os, sys, re) the area can rebind."""
    import fnmatch
    origin = os.path.join(os.path.dirname(fnmatch.__file__), modname + ".py")
    m = _glob_types.ModuleType(modname + "_glob_area")
    m.__file__ = origin
    with open(origin) as f:
        exec(compile(f.read(), origin, "exec"), m.__dict__)
    return m


def _glob_conv(fn, p):
    b = p.encode("utf-8", "surrogateescape") if isinstance(p, str) else p
    if b"\0" in b:
        raise ValueError(f"{fn}: embedded null character in path")
    return b


def _glob_fd(n):
    if n > 2 ** 31 - 1:
        raise OverflowError("fd is greater than maximum")
    if n < -2 ** 31:
        raise OverflowError("fd is less than minimum")
    return n


def _glob_dirfd(d):
    if d is None:
        return None
    d = _glob_fd(d)
    return None if d == -100 else d


@area("glob", 10)
class GlobArea:
    """Lib/glob.py, run from a private copy of the module whose `os` is a fake: each system call
    answers from the case's tables (lstat/stat by (dir fd, path bytes), open by (dir fd, path),
    close by fd, scandir by path bytes, fd scandir by fd; anything else ENOENT, EBADF for an fd scan,
    success for close), after the path and fd conversions of Modules/posixmodule.c (UTF-8 with
    surrogateescape, the embedded-NUL ValueError, the fd range OverflowErrors, AT_FDCWD = -100).
    os.path.lexists and os.path.isdir are a private copy of genericpath on the same fake;
    os.path.split/join are posixpath's. `sys.audit` is a fake that raises for the events listed.
    fnmatch's re is FnmatchArea's fake (the model's cp and mt). Pure functions run on the real
    module; _compile_pattern runs with a fake re.compile."""
    NAMES = [b"a", b"b", b"ab", b".h", b".a", b"x*", "\xe9".encode(), b"\xff", b"q", b"[a]", b"c", b"d", b"e",
             b"!"]
    SEGS = ["*", "**", "?", "a", "b", ".a", ".h", ".*", "[ab]", "[!a]", "*a", "?b", "x*", "x[*]", "", ".", "..",
            "\xe9", "\udcff", "q", "[a]", "!", "c", "a*", "**x", "[b-a!]"]
    G = None
    GP = None

    @classmethod
    def mods(cls):
        if cls.G is None:
            cls.G = _glob_fresh("glob")
            cls.GP = _glob_fresh("genericpath")
        return cls.G, cls.GP

    @staticmethod
    def pv(x):
        return {"b": list(x)} if isinstance(x, bytes) else {"s": cps(x)}

    @staticmethod
    def unpv(j):
        return bytes(j["b"]) if "b" in j else txt(j["s"])

    # -- the fake file system --
    @classmethod
    def gen_fs(cls, r, prefix, dk, dir_fd):
        lst, st, op, sc, fsc, cl = [], [], [], [], [], []
        nfd = [10]
        DIR, REG, LNK = 0o40755, 0o100644, 0o120777

        def ans(kind):
            if kind == "d" or kind == "l":
                return (DIR if kind == "d" else LNK, DIR)
            if kind == "f":
                return (REG, REG)
            if kind == "b":
                return (LNK, None)
            return (None, None)

        def listing(path_full, depth):
            if r.random() < 0.06:
                return {"e": r.choice([13, 20, 2])}
            names = r.sample(cls.NAMES, r.randint(0, 4))
            ents = []
            for nm in names:
                kind = r.choice("ddffflbe") if depth < 3 else r.choice("fffbe")
                full = (path_full + b"/" + nm) if path_full else nm
                lm, sm = ans(kind)
                if r.random() < 0.9:
                    lst.append([dk, list(full), {"m": lm} if lm is not None else {"e": r.choice([2, 13])}])
                if r.random() < 0.9:
                    st.append([dk, list(full), {"m": sm} if sm is not None else {"e": r.choice([2, 13, 40])}])
                isdir = kind in "dl"
                if kind == "e" or r.random() < 0.04:
                    isdir = {"e": r.choice([13, 5])}
                ents.append([list(nm), isdir])
                if kind in "dl":
                    sub = listing(full, depth + 1)
                    sc.append([list(full), sub])
                    if r.random() < 0.92:
                        fd = nfd[0]
                        nfd[0] += 1
                        op.append([dk, list(full), {"fd": fd}])
                        fsc.append([fd, sub])
                        if r.random() < 0.1:
                            cl.append([fd, r.choice([9, 5])])
                    else:
                        op.append([dk, list(full), {"e": r.choice([13, 20])}])
            stop = r.choice([5, 13]) if r.random() < 0.06 else None
            return {"ents": ents, "stop": stop}

        root = listing(prefix, 0)
        sc.append([list(prefix if prefix else b"."), root])
        if prefix:
            lst.append([dk, list(prefix), {"m": DIR}])
            st.append([dk, list(prefix), {"m": DIR}])
            fd = nfd[0]
            nfd[0] += 1
            op.append([dk, list(prefix), {"fd": fd}])
            fsc.append([fd, root])
        if dir_fd is not None and -2 ** 31 <= dir_fd < 2 ** 31:
            fsc.append([dir_fd, root])
        return {"lstat": lst, "stat": st, "open": op, "scan": sc, "fdscan": fsc, "close": cl}

    @classmethod
    def pattern(cls, r, isb):
        n = r.choice([1, 1, 2, 2, 3, 4])
        p = "/".join(r.choice(cls.SEGS) for _ in range(n))
        if r.random() < 0.05:
            p = "/" + p
        if r.random() < 0.04:
            p += r.choice(["\x00", "\ud800", "/\x00/*"])
        return p.encode("utf-8", "surrogatepass") if isb else p

    @classmethod
    def gen_walk(cls, r, c):
        isb = r.random() < 0.25
        pat = cls.pattern(r, isb)
        rk = r.random()
        root, prefix = None, b""
        if rk < 0.25:
            root, prefix = ({"b": list(b"R")} if isb else {"s": cps("R")}), b"R"
        elif rk < 0.3:
            root, prefix = ({"s": cps("R")} if isb else {"b": list(b"R")}), b"R"
        elif rk < 0.34:
            root, prefix = {"pl": {"s": cps("R")}}, b"R"
        elif rk < 0.36:
            root = {"pl": {"raise": ["ValueError", "boom"]}}
        elif rk < 0.38:
            root = {"o": "int"}
        elif rk < 0.42:
            root = {"b": []} if r.random() < 0.5 else {"s": []}
        elif rk < 0.44:
            root, prefix = {"pl": {"b": list(b"R")}}, b"R"
        dir_fd = None if r.random() < 0.7 else r.choice([5, 5, 5, 5, 5, -100, 2 ** 31, -2 ** 31 - 1])
        dkey = None if dir_fd in (None, -100) else dir_fd
        fs = cls.gen_fs(r, prefix, dkey, dir_fd)
        paths = [bytes(p) for _, p, _ in fs["lstat"]]
        if prefix:
            paths = [p[len(prefix) + 1:] for p in paths if p.startswith(prefix + b"/")]
        if paths and r.random() < 0.6:
            segs = r.choice(paths).split(b"/")
            out = []
            for sg in segs:
                k = r.random()
                if k < 0.3:
                    out.append(b"*")
                elif k < 0.38:
                    out.append(b"?" + sg[1:])
                elif k < 0.46:
                    out.append(b"**")
                elif k < 0.5:
                    out.append(b"[" + sg[:1] + b"]" + sg[1:])
                elif k < 0.54:
                    out.append(b".*")
                else:
                    out.append(sg)
            if r.random() < 0.15:
                out.append(r.choice([b"", b"*", b"**"]))
            pb = b"/".join(out)
            pat = pb if isb else pb.decode("utf-8", "surrogateescape")
        c.update(pat=cls.pv(pat), root=root, dir_fd=dir_fd, rec=r.random() < 0.6, incl=r.random() < 0.3,
                 fs=fs, aud=[e for e in ["glob.glob", "glob.glob/2"] if r.random() < (0.3 if c["fn"] == "glob.iglob_aud" else 0.02)])
        return c

    @classmethod
    def seps(cls, r):
        k = r.random()
        if k < 0.3:
            return {"none": r.choice(["None", "''", "()", "[]"])}
        if k < 0.5:
            chars = r.sample(["/", "\\", ".", "a", "-", "]", "^", "|", "\n"], r.randint(1, 3))
            return {"xs": [cps(x) for x in chars], "as": "str"}
        xs = [r.choice(["/", "\\", ".", "a", "-", "]", "^", "", "XY", "aa", "/:"]) for _ in range(r.randint(1, 3))]
        return {"xs": [cps(x) for x in xs], "as": r.choice(["list", "tuple"])}

    @staticmethod
    def seps_obj(j, hashable=False):
        if "none" in j:
            return {"None": None, "''": "", "()": (), "[]": () if hashable else []}[j["none"]]
        xs = [txt(x) for x in j["xs"]]
        if j["as"] == "str":
            return "".join(xs)
        return tuple(xs) if (j["as"] == "tuple" or hashable) else xs

    @classmethod
    def gen_obj(cls, r):
        k = r.random()
        t = "/".join(r.choice(cls.SEGS) for _ in range(r.randint(0, 3)))
        if k < 0.6:
            return {"s": cps(t)}
        if k < 0.85:
            return {"b": list(t.encode("utf-8", "surrogatepass"))}
        if k < 0.93:
            return {"ba": list(r.choice([b"**", b"*", b"a"]))}
        return {"o": r.choice(["int", "NoneType"])}

    @staticmethod
    def obj(j):
        if "ba" in j:
            return bytearray(j["ba"])
        if "o" in j:
            return {"int": 1, "NoneType": None}[j["o"]]
        return bytes(j["b"]) if "b" in j else txt(j["s"])

    @classmethod
    def gen(cls, r):
        f = r.choice(["has_magic", "ishidden", "isrecursive", "escape", "translate", "translate", "translate", "compile",
                      "join", "glob", "glob", "glob", "iglob", "iglob", "iglob_aud", "iterdir", "rlistdir", "glob0", "glob1", "glob2",
                      "lexists", "isdir", "select", "select", "select", "select", "gcompile", "sscandir"])
        c = {"mod": "textlibs", "fn": "glob." + f}
        if f in ("select", "gcompile", "sscandir"):
            return cls.gen_sel(r, c, f)
        if f in ("has_magic", "isrecursive"):
            c["x"] = cls.gen_obj(r)
        elif f == "ishidden":
            c["x"] = cls.pv(r.choice(["", ".", ".a", "a", "\xe9", b"", b".", b"a", b".x"]))
        elif f == "escape":
            c["x"] = FnmatchArea.arg(r, True)
        elif f in ("translate", "compile"):
            x = r.random()
            segs = [r.choice(cls.SEGS + ["[/]", "a\\b", "|", "\n"]) for _ in range(r.randint(0, 4))]
            t = r.choice(["/", "/", "\\", ".", "XY", "-", ""]).join(segs)
            if f == "compile" or x < 0.9:
                c["pat"] = {"s": cps(t)}
            elif x < 0.95:
                c["pat"] = {"b": list(t.encode("utf-8", "surrogatepass"))}
            else:
                c["pat"] = cls.gen_obj(r)
            c.update(rec=r.random() < 0.5, incl=r.random() < 0.5, seps=cls.seps(r))
            if f == "compile":
                c["cs"] = r.random() < 0.5
        elif f == "join":
            isb = r.random() < 0.3
            d = r.choice(["", "a", "a/", "/", "/b", "b//", "\xe9"])
            b = r.choice(["", "a", "a/", "/", "/b", "b//", "\xe9"])
            c["d"] = cls.pv(d.encode() if isb else d)
            c["b"] = cls.pv(b.encode() if (isb if r.random() < 0.9 else not isb) else b)
        else:
            cls.gen_walk(r, c)
            if f in ("iterdir", "rlistdir", "glob0", "glob1", "glob2", "lexists", "isdir"):
                isb = "b" in c["pat"]
                pre = "R" if c["root"] in ({"s": cps("R")}, {"b": list(b"R")}, {"pl": {"s": cps("R")}}) else ""
                d = r.choice(["", pre, pre + "/a" if pre else "a", pre + "/a/b" if pre else "a/b", "a\x00", "\ud800",
                              "x*", "q"])
                if isb:
                    d = d.encode("utf-8", "surrogatepass")
                dirs = [bytes(p) for p, _ in c["fs"]["scan"]] * 3 + [bytes(p) for _, p, _ in c["fs"]["lstat"]]
                names = []
                if r.random() < 0.7:
                    d = r.choice(dirs)
                    lst = dict((bytes(p), a) for p, a in c["fs"]["scan"]).get(d, {})
                    names = [bytes(e[0]) for e in lst.get("ents", [])]
                    if d == b".":
                        d = b""
                    if not isb:
                        d = d.decode("utf-8", "surrogateescape")
                c["d"] = cls.pv(d)
                c["dironly"] = r.random() < 0.4
                b = r.choice(["*", "a", "", ".*", "**", "x*", "?", ".h", "[ab]"])
                if f == "glob2" and r.random() < 0.8:
                    b = "**"
                if f == "glob0" and names and r.random() < 0.6:
                    b = r.choice(names).decode("utf-8", "surrogateescape")
                c["b"] = cls.pv(b.encode("utf-8", "surrogateescape") if isb else b)
        return c

    SEL_SEGS = ["*", "*", "**", "**", "?", "a", "b", ".a", "[ab]", "*a", "", ".", "..", "x*", "\xe9", "ab", "a?",
                "[!a]*", "\udcff"]
    SEL_NAMES = [b"a", b"b", b"ab", b".a", b"x*", "\xe9".encode(), b"\xff", b"aa", b"c"]

    @staticmethod
    def join_pf(b, nm):
        return b + (b"/" if b and not b.endswith(b"/") else b"") + nm

    @classmethod
    def gen_sfs(cls, r, root):
        """A tree for the selector cases: scandir by path bytes (with and without a trailing '/'),
        lstat by path bytes; entries are [name, is_dir(), is_dir(follow_symlinks=False)]."""
        lst, sc = [], []
        DIR, REG, LNK = 0o40755, 0o100644, 0o120777

        def listing(b, depth):
            if r.random() < 0.05:
                return {"e": r.choice([13, 20, 2])}
            ents = []
            for nm in r.sample(cls.SEL_NAMES, r.randint(0, 4)):
                kind = r.choice("dddffl") if depth < 3 else r.choice("ffl")
                full = cls.join_pf(b, nm)
                isd = kind == "d" or (kind == "l" and r.random() < 0.5)
                isdnf = kind == "d"
                if r.random() < 0.05:
                    isd = {"e": r.choice([13, 5, 2])}
                if r.random() < 0.05:
                    isdnf = {"e": r.choice([13, 5])}
                ents.append([list(nm), isd, isdnf])
                if r.random() < 0.9:
                    lst.append([None, list(full), {"m": DIR if kind == "d" else (LNK if kind == "l" else REG)}])
                if kind == "d" or (kind == "l" and isd is True):
                    if r.random() < 0.9:
                        lst.append([None, list(full + b"/"), {"m": DIR}])
                    sub = listing(full, depth + 1)
                    sc.append([list(full), sub])
                    sc.append([list(full + b"/"), sub if r.random() < 0.95 else {"e": 13}])
            stop = r.choice([5, 13]) if r.random() < 0.04 else None
            return {"ents": ents, "stop": stop}

        rb = root.encode("utf-8", "surrogateescape") if isinstance(root, str) else root
        top = listing(rb, 0)
        if rb:
            sc.append([list(rb), top])
            lst.append([None, list(rb), {"m": DIR}])
        if rb.endswith(b"/") and len(rb) > 1:
            sc.append([list(rb[:-1]), top])
        return {"lstat": lst, "stat": [], "open": [], "scan": sc, "fdscan": [], "close": []}

    @classmethod
    def gen_sel(cls, r, c, f):
        isb = r.random() < 0.08
        root = r.choice(["R/", "R/", "./", "/R/", "R", ""])
        if r.random() < 0.03:
            root = r.choice(["R\x00/", "\ud800/"])
        rootv = root.encode("utf-8", "surrogatepass") if isb else root
        fs = cls.gen_sfs(r, root.encode("utf-8", "surrogatepass") if "\x00" not in root and "\ud800" not in root else b"R/")
        n = r.choice([1, 1, 2, 2, 3, 4])
        parts = [r.choice(cls.SEL_SEGS) for _ in range(n)]
        if r.random() < 0.3:
            # parts taken from the tree
            names = [bytes(p) for _, p, _ in fs["lstat"]]
            if names:
                pth = r.choice(names).decode("utf-8", "surrogateescape")
                parts = [x for x in pth.split("/") if x] or parts
                parts = [x if r.random() < 0.6 else r.choice(["*", "**", "?" + x[1:], "[" + x[:1] + "]" + x[1:]])
                         for x in parts]
        sep = "/" if r.random() < 0.95 else r.choice(["\\", "", "//"])
        c.update(fs=fs, parts=[cps(x) for x in parts], sep=cps(sep), cs=r.random() < 0.7, ped=r.random() < 0.2,
                 recur=r.choice(["no", "yes", "nosym", "nosym"]), root=cls.pv(rootv), ex=r.random() < 0.15,
                 alt=None if r.random() < 0.6 else cps(r.choice(["\\", "", ":", "ab"])))
        if f == "sscandir":
            paths = [bytes(p) for p, _ in fs["scan"]]
            pb = r.choice(paths) if paths and r.random() < 0.85 else b"nope/"
            c["root"] = cls.pv(pb if isb else pb.decode("utf-8", "surrogateescape"))
        return c

    @staticmethod
    def sel_match(regex, s, pos=None):
        if isinstance(s, bytes):
            raise TypeError("cannot use a string pattern on a bytes-like object")
        k = sum(cps(regex)) + sum(cps(s)) + 3 * (pos or 0)
        if k % 13 == 0:
            raise ValueError("mboom")
        return None if k % 4 == 0 else True

    class FakeSelRe:
        def __getattr__(self, k):
            return getattr(re, k)

        @staticmethod
        def compile(regex, flags=0):
            if sum(cps(regex)) % 29 == 0:
                raise ValueError("cboom")
            k = regex + ("I" if flags & re.IGNORECASE else "")
            return _glob_types.SimpleNamespace(match=lambda s, *pos: GlobArea.sel_match(k, s, *pos))

    @classmethod
    def run_sel(cls, c, f, G, GP):
        fo = cls.FakeOs(c["fs"], GP)
        G.os, GP.os = fo, fo
        rec = {"no": False, "yes": True, "nosym": G._no_recurse_symlinks}[c["recur"]]
        SG = G._StringGlobber
        saved = SG.__dict__["lexists"]
        SG.lexists = staticmethod(GP.lexists)
        G._compile_pattern.cache_clear()
        try:
            root = cls.unpv(c["root"])
            if f == "sscandir":
                return [[cls.pv(n), cls.pv(p)] for _e, n, p in SG.scandir(root)]
            if f == "gcompile":
                G.re = cls.FakeCompileRe()
                g = SG(txt(c["sep"]), c["cs"], c["ped"], rec)
                alt = None if c["alt"] is None else txt(c["alt"])
                return g.compile(txt(c["parts"][0]) if c["parts"] else "", alt)
            G.re = cls.FakeSelRe()
            g = SG(txt(c["sep"]), c["cs"], c["ped"], rec)
            parts = [txt(x) for x in c["parts"]]
            sel = g.selector(parts[::-1])
            return cls.run_gen(sel(root, c["ex"]))
        finally:
            SG.lexists = saved
            G.re = re
            G._compile_pattern.cache_clear()

    class FakeOs:
        curdir = "."
        fspath = staticmethod(os.fspath)
        fsencode = staticmethod(os.fsencode)

        def __init__(self, fs, gp):
            self.t = {}
            for k in ("lstat", "stat", "open"):
                self.t[k] = {(d, bytes(p)): a for d, p, a in fs[k]}
            self.scan = {bytes(p): a for p, a in fs["scan"]}
            self.fdscan = {fd: a for fd, a in fs["fdscan"]}
            self.cl = {fd: e for fd, e in fs["close"]}
            self.path = _glob_types.SimpleNamespace(split=_glob_posixpath.split, join=_glob_posixpath.join,
                                                    lexists=gp.lexists, isdir=gp.isdir, sep="/", altsep=None)

        def _st(self, k, path, dir_fd):
            b = _glob_conv(k, path)
            d = _glob_dirfd(dir_fd)
            a = self.t[k].get((d, b), {"e": 2})
            if "e" in a:
                raise OSError(a["e"], "x")
            return _glob_types.SimpleNamespace(st_mode=a["m"])

        def lstat(self, path, *, dir_fd=None):
            return self._st("lstat", path, dir_fd)

        def stat(self, path, *, dir_fd=None):
            return self._st("stat", path, dir_fd)

        def open(self, path, flags, mode=0o777, *, dir_fd=None):
            b = _glob_conv("open", path)
            d = _glob_dirfd(dir_fd)
            a = self.t["open"].get((d, b), {"e": 2})
            if "e" in a:
                raise OSError(a["e"], "x")
            return a["fd"]

        def close(self, fd):
            if fd in self.cl:
                raise OSError(self.cl[fd], "x")

        def scandir(self, arg):
            if isinstance(arg, int):
                a = self.fdscan.get(_glob_fd(arg), {"e": 9})
                isb = False
            else:
                a = self.scan.get(_glob_conv("scandir", arg), {"e": 2})
                isb = isinstance(arg, bytes)
            if "e" in a:
                raise OSError(a["e"], "x")
            return GlobArea.FakeScan(a, isb, None if isinstance(arg, int) else _glob_conv("scandir", arg))

    class FakeScan:
        def __init__(self, a, isb, b=None):
            self.a, self.isb, self.b = a, isb, b

        def __enter__(self):
            return self

        def __exit__(self, *e):
            return False

        def __iter__(self):
            for e in self.a["ents"]:
                nm = bytes(e[0])
                ent = GlobArea.FakeEntry(nm if self.isb else nm.decode("utf-8", "surrogateescape"), e[1],
                                         e[2] if len(e) > 2 else e[1])
                if self.b is not None:
                    jp = GlobArea.join_pf(self.b, nm)
                    ent.path = jp if self.isb else jp.decode("utf-8", "surrogateescape")
                yield ent
            if self.a["stop"] is not None:
                raise OSError(self.a["stop"], "x")

    class FakeEntry:
        def __init__(self, name, isdir, isdirnf=None):
            self.name, self.d, self.dnf = name, isdir, isdirnf

        def is_dir(self, *, follow_symlinks=True):
            d = self.d if follow_symlinks else self.dnf
            if isinstance(d, dict):
                raise OSError(d["e"], "x")
            return d

    class FakeSys:
        def __init__(self, evs):
            self.evs = evs
            self.calls = []

        @staticmethod
        def enc_arg(i, x):
            if x is None or isinstance(x, bool):
                return x
            if isinstance(x, (str, bytes)):
                return GlobArea.pv(x)
            if isinstance(x, int) and i != 2:
                return {"i": x}
            return {"o": type(x).__qualname__}

        def audit(self, ev, *args):
            self.calls.append([ev, [self.enc_arg(i, x) for i, x in enumerate(args)]])
            if ev in self.evs:
                raise RuntimeError("hook")

    class FakeCompileRe:
        def __getattr__(self, k):
            return getattr(re, k)

        @staticmethod
        def compile(regex, flags=0):
            k = cps(regex)
            if sum(k) % 7 == 0:
                raise ValueError("cboom")
            return _glob_types.SimpleNamespace(match=[k, bool(flags & re.IGNORECASE)])

    @staticmethod
    def run_gen(g, limit=5000):
        ys = []
        try:
            for y in g:
                ys.append(GlobArea.pv(y))
                if len(ys) > limit:
                    break
            exc = None
        except Exception as e:
            exc = [type(e).__name__, str(e)]
        return {"ys": ys, "exc": exc}

    @classmethod
    def run(cls, c):
        import glob as realglob
        import fnmatch
        f = c["fn"].split(".")[1]
        G, GP = cls.mods()

        def body():
            if f == "has_magic":
                return realglob.has_magic(cls.obj(c["x"]))
            if f == "isrecursive":
                return realglob._isrecursive(cls.obj(c["x"]))
            if f == "ishidden":
                return realglob._ishidden(cls.unpv(c["x"]))
            if f == "escape":
                return cls.pv(realglob.escape(PathArea.obj(c["x"])))
            if f == "translate":
                return cps(realglob.translate(cls.obj(c["pat"]), recursive=c["rec"], include_hidden=c["incl"],
                                              seps=cls.seps_obj(c["seps"])))
            if f == "compile":
                G.re, G.os = cls.FakeCompileRe(), os
                G._compile_pattern.cache_clear()
                try:
                    return G._compile_pattern(txt(c["pat"]["s"]), cls.seps_obj(c["seps"], True), c["cs"], c["rec"])
                finally:
                    G.re = re
                    G._compile_pattern.cache_clear()
            if f == "join":
                return cls.pv(realglob._join(cls.unpv(c["d"]), cls.unpv(c["b"])))
            if f in ("select", "gcompile", "sscandir"):
                return cls.run_sel(c, f, G, GP)
            fo = cls.FakeOs(c["fs"], GP)
            fsys = cls.FakeSys(c["aud"])
            G.os, GP.os, G.sys = fo, fo, fsys
            pat = cls.unpv(c["pat"])
            root = None if c["root"] is None else PathArea.obj(c["root"])
            dfd, rec, incl = c["dir_fd"], c["rec"], c["incl"]
            if f == "glob":
                return [cls.pv(x) for x in G.glob(pat, root_dir=root, dir_fd=dfd, recursive=rec, include_hidden=incl)]
            if f == "iglob":
                return cls.run_gen(G.iglob(pat, root_dir=root, dir_fd=dfd, recursive=rec, include_hidden=incl))
            if f == "iglob_aud":
                try:
                    G.iglob(pat, root_dir=root, dir_fd=dfd, recursive=rec, include_hidden=incl)
                    raised = None
                except Exception as e:
                    raised = type(e).__name__
                return {"aud": fsys.calls, "raised": raised}
            d, b = cls.unpv(c["d"]), cls.unpv(c["b"])
            if f == "iterdir":
                return cls.run_gen(G._iterdir(d, dfd, c["dironly"]))
            if f == "rlistdir":
                return cls.run_gen(G._rlistdir(d, dfd, c["dironly"], include_hidden=incl))
            if f == "glob0":
                return [cls.pv(x) for x in G._glob0(d, b, dfd, c["dironly"], incl)]
            if f == "glob1":
                return [cls.pv(x) for x in G._glob1(d, b, dfd, c["dironly"], incl)]
            if f == "glob2":
                return cls.run_gen(G._glob2(d, b, dfd, c["dironly"], incl))
            if f == "lexists":
                return G._lexists(d, dfd)
            return G._isdir(d, dfd)

        saved = fnmatch.re
        fnmatch.re = FnmatchArea.FakeRe
        fnmatch._compile_pattern.cache_clear()
        try:
            return common.py_result(body)
        finally:
            fnmatch.re = saved
            fnmatch._compile_pattern.cache_clear()

# ---- string ------------------------------------------------------------------

import string as _string_mod  # noqa: E402

_STR_EXCS = [{"c": "ValueError", "m": "boom"}, {"c": "TypeError", "m": "bad"}, {"c": "KeyError", "m": "'zz'"},
             {"c": "IndexError", "m": "ix"}]


def _str_exc(e):
    if e["c"] == "KeyError":
        return KeyError(e["m"][1:-1])
    return {"ValueError": ValueError, "TypeError": TypeError, "IndexError": IndexError}[e["c"]](e["m"])


class _TplNoHook(_string_mod.Template):
    """Subclasses of this skip `Template.__init_subclass__` when created, so a case can run it
    (or `_compile_pattern`) itself with a fake `re.compile`."""
    def __init_subclass__(cls):
        pass


class _TplSup:
    """After `Template` in the MRO: `super().__init_subclass__()` in `Template` lands here."""
    def __init_subclass__(cls, **kw):
        e = cls.__dict__.get("_sup_exc")
        if e is not None:
            raise e
        super().__init_subclass__(**kw)


class _TplNoInv(_string_mod.Template):
    """A Template whose `_invalid` returns None, so `substitute` falls through to the
    'Unrecognized named group' raise."""
    def _invalid(self, mo):
        return None


class _FakePat:
    def __init__(self, src, flags):
        self.src, self.flags = src, int(flags)


_ORIG_PAT = re.compile("x")


@area("string", 8)
class StringArea:
    """Lib/string/__init__.py. Cases (fn):
    capwords: {s} or {obj: {items: [{s}|{o: type}]} | {raise: exc}}, sep (cps or null).
    tsub/tsafe/tvalid/tids: tmpl {t} | {tb} | {to}; pat "default" or a subclass {delim, matches} whose
      matches come from the real re (a group is cps, null, or "nogroup" when the pattern has none);
      map null (no positional mapping) or {items: [[key, {v}|{raise}]]}; kws [[key, v]]; a value is
      {t: str, s} | {t: int, v} | {t: raise, e} (its __str__ raises).
    tcompile/tget/tinitsub: a class (own pattern: sentinel | compiled | {src} | {other}, delimiter,
      idpattern, braceidpattern, flags) run with re.compile replaced by a recorder (or raising rcerr);
      the answer is [result, class state after].
    fvformat/fformat/fparse/fgetfield/fconv: Formatter (subclass overriding get_value, convert_field,
      format_field, check_unused_args, parse as `ov`/`parse` say); objects as in unicodeobj_diff.py."""
    TPARTS = ["$", "$", "$$", "${", "}", "{", "a", "b", "_", "Z", "A", "0", "1", "ab", " ", "\n", "\r\n", "\r",
              "\x0b", "\x0c", "\x1c", "\x85", " ", "\xe9", "K", "ı", "ſ", "${a}", "${ab}",
              "${}", "${0}", "$a", "$_x", "$0", "${a b}", "$ ", "x", "${A}", "$ab", "${_}", "%", "#", "@", "\\",
              "%a", "#a", "@a", "@@", "%%", "#{a}", "%{a", "${a", "$\n", "\\a", "\\\\", "$@"]
    KEYS = ["a", "b", "ab", "_", "_x", "Z", "A", "AB", "\xe9", "", "a b", "0", "x"]
    CUSTOM = [dict(delimiter="%"),
              dict(delimiter="#", idpattern="[a-z]+", braceidpattern=r"[^}]*", flags=0),
              dict(delimiter="$$"),
              dict(delimiter="\\"),
              dict(braceidpattern="[^}]+"),
              dict(pattern=r"\$(?P<named>[a-z]*)"),
              dict(pattern=r"\$(?:(?P<escaped>\$)|(?P<named>[a-z]+)|\{(?P<braced>[a-z]*)\}|(?P<other>@)|(?P<invalid>))"),
              dict(delimiter="@", pattern=r"@(?:(?P<escaped>@)|(?P<named>[a-z]+)|(?P<braced>)|(?P<invalid>))"),
              dict(pattern=r"\$(?:(?P<escaped>\$)|(?P<named>[a-z]+)|(?P<invalid>\{))"),
              dict(idpattern="[a-z]*"),
              dict(delimiter="%", idpattern="[a-z]+", braceidpattern="[^}]*"),
              dict(delimiter="ab", flags=0),
              dict(pattern=r"(?P<invalid>\$)|(?P<escaped>%)|(?P<named>@[a-z]*)|(?P<braced>&)"),
              dict(pattern=r"(?P<other>[#@])|\$(?:(?P<escaped>\$)|(?P<named>[a-z]+)|\{(?P<braced>[a-z]+)\}|(?P<invalid>))")]
    _classes = {}
    CAPWORDS = ["", " ", "a", "ab", "AB", "aB", "hello", "WORLD", "\xdf", "ǆ", "ﬁ", "İ", "Σ",
                "ΑΣ", "ΣΑ", "xΣ ", "\t", "\n", "\x1c", "\x85", "　", "  ", "-",
                "a-b", "1a", "\xe9T\xc9", "o'neil", ",", "\U00010428", "\U00010400x"]

    @classmethod
    def cls_for(cls, i):
        if i not in cls._classes:
            cls._classes[i] = type(f"C{i}", (_string_mod.Template,), dict(cls.CUSTOM[i]))
        return cls._classes[i]

    @classmethod
    def tval(cls, r):
        x = r.random()
        if x < 0.7:
            return {"t": "str", "s": cps(r.choice(["", "v", "$a", "${b}", "\xe9", "12", "$$", "\n"]))}
        if x < 0.9:
            return {"t": "int", "v": r.choice([0, -1, 7, 10 ** 20])}
        return {"t": "raise", "e": r.choice(_STR_EXCS)}

    @classmethod
    def gen(cls, r):
        x = r.random()
        if x < 0.12:
            return cls.gen_cap(r)
        if x < 0.55:
            return cls.gen_tpl(r)
        if x < 0.65:
            return cls.gen_cls(r)
        return cls.gen_fmt(r)

    @classmethod
    def gen_cap(cls, r):
        sep = r.choice([None, None, None, " ", "", "-", "a", "  ", "Σ", ",", "ab"])
        c = {"mod": "textlibs", "fn": "string.capwords", "sep": None if sep is None else cps(sep)}
        if r.random() < 0.15:
            if r.random() < 0.2:
                c["obj"] = {"raise": r.choice(_STR_EXCS)}
            else:
                c["obj"] = {"items": [{"s": cps(r.choice(cls.CAPWORDS))} if r.random() < 0.8 else
                                      {"o": r.choice(["bytes", "int"])} for _ in range(r.randint(0, 3))]}
        else:
            c["s"] = cps("".join(r.choice(cls.CAPWORDS + [sep or " "]) for _ in range(r.randint(0, 6))))
        return c

    @classmethod
    def gen_tpl(cls, r):
        t = "".join(r.choice(cls.TPARTS) for _ in range(r.choice([0, 1, 2, 3, 4, 6, 9])))
        c = {"mod": "textlibs", "fn": r.choice(["string.tsub", "string.tsub", "string.tsafe", "string.tsafe",
                                                 "string.tvalid", "string.tids"])}
        y = r.random()
        c["tmpl"] = {"t": cps(t)} if y < 0.95 else ({"tb": 1} if y < 0.97 else {"to": "int"})
        if r.random() < 0.3 and "t" in c["tmpl"]:
            c["pat"] = {"custom": r.randrange(len(cls.CUSTOM))}
        else:
            c["pat"] = "default"
        if r.random() < 0.3:
            c["map"] = None
        else:
            keys = r.sample(cls.KEYS, r.randint(0, 5))
            c["map"] = {"items": [[cps(k), {"raise": r.choice(_STR_EXCS)} if r.random() < 0.1 else
                                   {"v": cls.tval(r)}] for k in keys]}
        c["kws"] = [[cps(k), cls.tval(r)] for k in r.sample(cls.KEYS, r.choice([0, 0, 1, 2, 3]))]
        if c["fn"] == "string.tsub" and c["pat"] == "default" and r.random() < 0.15:
            c["noinv"] = True
        cls.lean_pat(c)
        return c

    @staticmethod
    def enc_group(mo, name):
        try:
            g = mo.group(name)
        except IndexError:
            return "nogroup"
        return None if g is None else cps(g)

    @classmethod
    def lean_pat(cls, c):
        """Fill in the matches a custom class's real pattern finds (the Lean side gets them)."""
        if c["pat"] == "default":
            return
        k = cls.cls_for(c["pat"]["custom"])
        ms = []
        pat = k.pattern if isinstance(k.pattern, re.Pattern) else re.compile(k.pattern, (re.I if k.flags is None else k.flags) | re.X)
        for mo in pat.finditer(txt(c["tmpl"]["t"])):
            inv = mo.group("invalid") if "invalid" in pat.groupindex else None
            ms.append({"esc": cls.enc_group(mo, "escaped"), "named": cls.enc_group(mo, "named"),
                       "braced": cls.enc_group(mo, "braced"), "invalid": cls.enc_group(mo, "invalid"),
                       "inv": mo.start("invalid") if inv is not None else 0, "whole": cps(mo.group()),
                       "start": mo.start(), "stop": mo.end()})
        c["pat"] = {"custom": c["pat"]["custom"], "delim": cps(k.delimiter), "matches": ms}

    @classmethod
    def gen_cls(cls, r):
        pat = r.choice(["sentinel", "sentinel", "compiled", "src", "other"])
        if pat == "src":
            pat = {"src": cps(r.choice(["", "x", "(?P<named>a)", "\\$"]))}
        elif pat == "other":
            pat = {"other": r.choice(["int", "NoneType", "bytes"])}
        k = {"pattern": pat,
             "delim": cps(r.choice(["$", "$", "%", "#", "\\", ".", "$$", "", "\xe9", "{", " ", "*"])),
             "id": cps(r.choice([r"(?a:[_a-z][_a-z0-9]*)", "[a-z]+", "", "x{"])),
             "bid": r.choice([None, None, cps(""), cps("[^}]+")]),
             "flags": r.choice([None, None, 0, 2, 256, 66, 64])}
        fn = r.choice(["string.tcompile", "string.tget", "string.tinitsub"])
        c = {"mod": "textlibs", "fn": fn, "cls": k,
             "rcerr": r.choice(_STR_EXCS) if r.random() < 0.15 else None}
        if fn == "string.tget" and r.random() < 0.15:
            c["cls"] = None
        if fn == "string.tinitsub":
            c["super"] = r.choice(_STR_EXCS) if r.random() < 0.15 else None
        return c

    FMT_STRS = ["{}{0}", "{0}{}", "{a}{}", "{}{}", "{0}{1}", "{:{}}", "{:{:{}}}", "{0:{1}}", "{:{0}}", "{!x}",
                "{0!x}", "{!r}", "{a!s:>5}", "{0[0]}", "{0.real}", "{.real}", "{[0]}", "{0[a]}", "{a.real}",
                "{0[}", "{0.}", "{0..r}", "{a[0]}", "{0[0].real}", "{!\x01}", "{:{a}}", "{0}{a}{1}", "x{{y}}z",
                "{", "}", "{0:{}}{}", "{9}", "{99999999999999999999999}", "{0[99999999999999999999]}", "{0!a:^9}"]

    LAZY_STRS = ["{0.x}{", "ab{0}c{1!r:>3}}", "a{}b{:{}}c{", "{0}}", "{0!}", "x{0[}y", "{0}{1}{2!", "a{{b}}{0:x}{:",
                 "{0}{1:{2}}{3}}", "{}{a}{0[1].b}{", "\xe9{0}{\xe9}{"]

    @classmethod
    def gen_fmt(cls, r):
        import unicodeobj_diff as uo
        fn = r.choice(["string.fvformat", "string.fvformat", "string.fformat", "string.fparse", "string.fgetfield",
                       "string.fconv", "string.fparselazy"])
        c = {"mod": "textlibs", "fn": fn, "args": [uo.sf_obj(r) for _ in range(r.randint(0, 3))],
             "kw": [[cps(k), uo.sf_obj(r)] for k in r.sample(["a", "b", "format_string"], r.randint(0, 2))],
             "ov": r.sample(["gv", "cf", "ff", "cu"], r.choice([0, 0, 1, 2, 4]))}
        y = r.random()
        if y < 0.4:
            s = uo.sf_string(r)
        elif y < 0.6:
            s = uo.sf_clean(r)
        else:
            s = "".join(r.choice(cls.FMT_STRS + ["x", ""]) for _ in range(r.randint(1, 3)))
        z = r.random()
        c["fs"] = {"s": cps(s)} if z < 0.96 else ({"none": 1} if z < 0.98 else {"bad": "int"})
        if fn == "string.fparselazy" and r.random() < 0.5:
            c["fs"] = {"s": cps(r.choice(cls.LAZY_STRS) + r.choice(["", "x", "{0}", "{"]))}
        if fn == "string.fformat" and r.random() < 0.15:
            c["nofs"] = True
        if fn in ("string.fvformat", "string.fformat") and r.random() < 0.1:
            def item():
                return [cps(r.choice(["", "l"])), r.choice([None, cps("0"), cps(""), cps("a"), cps("0.real")]),
                        r.choice([None, cps(""), cps(">3"), cps("{}")]), r.choice([None, cps("r"), cps("q")])]
            c["parse"] = [item() for _ in range(r.randint(0, 3))]
            c["pstop"] = r.choice(_STR_EXCS) if r.random() < 0.3 else None
        if fn == "string.fgetfield":
            c["name"] = cps(r.choice(uo.SF_NAMES))
        if fn == "string.fconv":
            c["obj"] = uo.sf_obj(r)
            c["conv"] = r.choice([None, cps("s"), cps("r"), cps("a"), cps("x"), cps(""), cps("\x01"), cps("rs"),
                                  cps("\xe9")])
        return c

    @classmethod
    def run(cls, c):
        fn = c["fn"]
        if fn.startswith("string.t") and fn in ("string.tsub", "string.tsafe", "string.tvalid", "string.tids"):
            return cls.run_tpl(c)
        if fn == "string.capwords":
            return cls.run_cap(c)
        if fn in ("string.tcompile", "string.tget", "string.tinitsub"):
            return {"ok": cls.run_cls(c)}
        return cls.run_fmt(c)

    @classmethod
    def run_cap(cls, c):
        sep = None if c["sep"] is None else txt(c["sep"])
        if "obj" in c:
            o = c["obj"]

            class S:
                def split(self, sep):
                    if "raise" in o:
                        raise _str_exc(o["raise"])
                    return [txt(i["s"]) if "s" in i else (b"x" if i["o"] == "bytes" else 5) for i in o["items"]]
            arg = S()
        else:
            arg = txt(c["s"])
        return common.py_result(lambda: cps(_string_mod.capwords(arg, sep)))

    @staticmethod
    def tv(v):
        if v["t"] == "str":
            return txt(v["s"])
        if v["t"] == "int":
            return v["v"]
        e = v["e"]

        class Bad:
            def __str__(self):
                raise _str_exc(e)
        return Bad()

    @classmethod
    def run_tpl(cls, c):
        tm = c["tmpl"]
        t = txt(tm["t"]) if "t" in tm else (b"x$a" if "tb" in tm else 5)
        k = _string_mod.Template if c["pat"] == "default" else cls.cls_for(c["pat"]["custom"])
        if c.get("noinv"):
            k = _TplNoInv
        kws = {txt(a): cls.tv(v) for a, v in c["kws"]}
        args = ()
        if c["map"] is not None:
            table = {txt(a): v for a, v in c["map"]["items"]}

            class Mp:
                def __getitem__(self, key):
                    if key not in table:
                        raise KeyError(key)
                    v = table[key]
                    if "raise" in v:
                        raise _str_exc(v["raise"])
                    return cls.tv(v["v"])
            args = (Mp(),)
        fn = c["fn"]
        if fn == "string.tsub":
            return common.py_result(lambda: cps(k(t).substitute(*args, **kws)))
        if fn == "string.tsafe":
            return common.py_result(lambda: cps(k(t).safe_substitute(*args, **kws)))
        if fn == "string.tvalid":
            return common.py_result(lambda: k(t).is_valid())
        return common.py_result(lambda: [cps(i) for i in k(t).get_identifiers()])

    @staticmethod
    def enc_src(p):
        return {"str": cps(p)} if isinstance(p, str) else {"other": type(p).__name__}

    @classmethod
    def enc_pat(cls, p):
        if p is _ORIG_PAT:
            return "orig"
        return [cls.enc_src(p.src), p.flags]

    @classmethod
    def enc_state(cls, k):
        p = k.__dict__.get("pattern", _string_mod._TemplatePattern)
        if p is _string_mod._TemplatePattern:
            ps = "sentinel"
        elif isinstance(p, (_FakePat, re.Pattern)):
            ps = {"compiled": cls.enc_pat(p)}
        else:
            ps = {"src": cls.enc_src(p)}
        return [ps, None if k.flags is None else int(k.flags)]

    @classmethod
    def run_cls(cls, c):
        fn = c["fn"]
        kd = c["cls"]
        k = None
        if kd is not None:
            ns = {"delimiter": txt(kd["delim"]), "idpattern": txt(kd["id"]),
                  "braceidpattern": None if kd["bid"] is None else txt(kd["bid"]), "flags": kd["flags"]}
            p = kd["pattern"]
            if p == "compiled":
                ns["pattern"] = _ORIG_PAT
            elif isinstance(p, dict) and "src" in p:
                ns["pattern"] = txt(p["src"])
            elif isinstance(p, dict):
                ns["pattern"] = {"int": 5, "NoneType": None, "bytes": b"x"}[p["other"]]
            if c.get("super") is not None:
                ns["_sup_exc"] = _str_exc(c["super"])
            k = type("K", (_TplNoHook, _TplSup), ns)

        def fake_compile(src, flags=0):
            if c["rcerr"] is not None:
                raise _str_exc(c["rcerr"])
            return _FakePat(src, flags)
        saved = re.compile
        re.compile = fake_compile
        try:
            if fn == "string.tcompile":
                res = common.py_result(lambda: cls.enc_pat(k._compile_pattern()))
            elif fn == "string.tget":
                def get():
                    g = _string_mod._TemplatePattern.__get__(None, k)
                    return "descr" if g is _string_mod._TemplatePattern else cls.enc_pat(g)
                res = common.py_result(get)
            else:
                def init():
                    super(_TplNoHook, k).__init_subclass__()
                    return None
                res = common.py_result(init)
        finally:
            re.compile = saved
        return [res, None if k is None else cls.enc_state(k)]

    @staticmethod
    def enc_obj(o):
        if "__getattr__" in type(o).__dict__:  # an instance of sf_dec's class, whatever its name
            return [type(o).__name__, None]
        try:
            rp = cps(repr(o))
        except Exception:
            rp = None
        return [type(o).__name__, rp]

    @classmethod
    def run_fmt(cls, c):
        import unicodeobj_diff as uo
        args = [uo.sf_dec(a) for a in c["args"]]
        kwargs = {txt(k): uo.sf_dec(v) for k, v in c["kw"]}
        ov = c["ov"]
        ns = {}
        if "gv" in ov:
            def get_value(self, key, a, kw):
                if isinstance(key, int) and key >= len(args):
                    return "D"
                return _string_mod.Formatter.get_value(self, key, a, kw)
            ns["get_value"] = get_value
        if "cf" in ov:
            def convert_field(self, value, conversion):
                return _string_mod.Formatter.convert_field(self, value, None if conversion == "x" else conversion)
            ns["convert_field"] = convert_field
        if "ff" in ov:
            def format_field(self, value, spec):
                return "<" + _string_mod.Formatter.format_field(self, value, spec) + ">"
            ns["format_field"] = format_field
        if "cu" in ov:
            def check_unused_args(self, used, a, kw):
                raise ValueError(",".join(sorted(str(k) for k in used)))
            ns["check_unused_args"] = check_unused_args
        if c.get("parse") is not None:
            items = [(txt(a), None if b is None else txt(b), None if s is None else txt(s),
                      None if v is None else txt(v)) for a, b, s, v in c["parse"]]
            stop = c["pstop"]

            def parse(self, fs):
                yield from items
                if stop is not None:
                    raise _str_exc(stop)
            ns["parse"] = parse
        f = type("F", (_string_mod.Formatter,), ns)()
        fsj = c["fs"]
        fs = txt(fsj["s"]) if "s" in fsj else (None if "none" in fsj else 5)
        fn = c["fn"]
        if fn == "string.fvformat":
            return common.py_result(lambda: cps(f.vformat(fs, tuple(args), kwargs)))
        if fn == "string.fformat":
            pos = list(args) if c.get("nofs") else [fs] + list(args)
            return common.py_result(lambda: cps(f.format(*pos, **kwargs)))
        if fn == "string.fparselazy":
            def lazy():
                it = f.parse(fs)
                items = []
                try:
                    for a, b, s, v in it:
                        items.append([cps(a), None if b is None else cps(b), None if s is None else cps(s),
                                      None if v is None else cps(v)])
                except Exception as e:
                    return [items, [type(e).__name__, str(e)]]
                return [items, None]
            return common.py_result(lazy)
        if fn == "string.fparse":
            def parse_all():
                return [[cps(a), None if b is None else cps(b), None if s is None else cps(s),
                         None if v is None else cps(v)] for a, b, s, v in f.parse(fs)]
            return common.py_result(parse_all)
        if fn == "string.fgetfield":
            def gf():
                o, first = f.get_field(txt(c["name"]), tuple(args), kwargs)
                return [cls.enc_obj(o), {"i": first} if isinstance(first, int) else {"s": cps(first)}]
            return common.py_result(gf)
        conv = None if c["conv"] is None else txt(c["conv"])
        return common.py_result(lambda: cls.enc_obj(f.convert_field(uo.sf_dec(c["obj"]), conv)))


only = os.environ.get("TEXTLIBS_ONLY")
names = [n for n in AREAS if not only or n in only.split(",")]
weights = [AREAS[n][1] for n in names]


def gen_case(rng):
    cls = AREAS[rng.choices(names, weights)[0]][0]
    return cls.gen(rng)


def run_python(case):
    return AREAS[case["fn"].split(".", 1)[0]][0].run(case)


if __name__ == "__main__":
    common.main(gen_case, run_python)
