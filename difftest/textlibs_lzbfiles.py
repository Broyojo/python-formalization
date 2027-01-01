"""Differential test of Lib/compression/_common/_streams.py, Lib/lzma.py, Lib/bz2.py, Lib/compression/zstd/_zstdfile.py and Lib/compression/zstd/__init__.py.

    python3 difftest/textlibs_lzbfiles.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_dbm.py. self, the files, the compressors, the decompressors, the buffers and the modules io and _zstd are stand-ins that write down what is asked of them. No file is opened and nothing is compressed. A python3 without _bz2 gets an empty one, for the text of Lib/bz2.py takes only two names of it, and these are stand-ins here.
"""

import io
import os
import sys
import types

try:
    import _bz2
except ModuleNotFoundError:
    sys.modules["_bz2"] = types.ModuleType("_bz2")
    sys.modules["_bz2"].BZ2Compressor = sys.modules["_bz2"].BZ2Decompressor = None
import bz2 as BZ
import compression.zstd as ZS
import lzma as LZ
from compression._common import _streams as ST
from compression.zstd import _zstdfile as ZF

import common
import textlibs_dbm as Z
from textlibs_dbm import C, F, N, NS, P, Patch, T, U, V, X, Y, boolish, flt, known, maybe, meth, no, nothing, opt, r_, some, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"decompress": .12, "close": .3, "write": .2, "flush": .2, "seek": .1, "read": .05, "io.open": .2, "builtins.open": .2, "memoryview": .1, "._buffer": .2, ".read": .15, ".write": .3, ".flush": .3, "buffer": .1, "_zstd.train_dict": .1, "_zstd.finalize_dict": .1}
FILE = [OSError, FileNotFoundError, ValueError, KeyboardInterrupt]
CODE = [LZ.LZMAError, LZ.LZMAError, OSError, EOFError, ValueError, ZS.ZstdError]
NOT = io.UnsupportedOperation
U.ERR = [*dict.fromkeys((*U.ERR, NOT, EOFError, LZ.LZMAError, ZS.ZstdError, StopIteration))]      # the bodies raise these by themselves


class Blob(X):
    """An object that has a length and gives its bytes to join()"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(1, 2, 3, 0, 131072), [TypeError])

    def __buffer__(self, flags):
        if not self.w.__dict__.get("inside"):       # only what the function itself asks is a call
            raise TypeError
        return memoryview(self.w.call("buffer", (self,), {}, r_(b"", b"q", b"\0\xff"), [TypeError, BufferError, KeyboardInterrupt, StopIteration]))


class Part(X):
    """The view of a buffer as bytes"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 5), [ValueError])
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v), {}, None, [ValueError, TypeError])


for c in (Blob, Part):
    c.__name__ = c.__qualname__ = "AnObject"
for c in (X, C.Num, C.Word):        # Python may ask the right side of `a < b` first, which is b > a; no body has a > between two objects.
    if "__gt__" in vars(c):
        c.__gt__ = (lambda old: lambda self, o: self.w.call("<", (o, self), {}, boolish, [TypeError]) if isinstance(o, X) else old(self, o))(c.__gt__)
most = Z.most
within = P.within
number = r_(0, 1, 2, 5, 131071, 131072, 131073, 10 ** 30)
place = most(number, r_(-1, True, C.Num, lambda w: flt(w, 2.5), lambda w: flt(w, float("nan"))))
size = most(r_(-1, -1, 0, 1, 5, 131072), r_(None, True, False, -7, "a", b"a", (1,), C.Num, lambda w: flt(w, 2.5), lambda w: flt(w, -0.5), lambda w: known([1]), 10 ** 30, X))
piece = most(r_(b"ab", b"a", b"x" * 7, b""), r_(Blob, Blob, bytearray(b"k"), None, 5, "ab", (), (b"a",), lambda w: known([b"a"])))
block = most(r_(b"zz", b"zz", b"z", b""), r_(X, None, 5, bytearray(b"")))
decoder = lambda w: X(w, {"eof": r_(True, True, False, X), "needs_input": r_(True, False, False, X), "unused_data": most(r_(b"", b"", b"u"), r_(X, None)), "decompress": meth(piece, CODE)})
packer = lambda w: X(w, {"compress": meth(piece, CODE), "flush": meth(piece, CODE), "last_mode": r_(0, 1, 2, 2, C.Word, None)})
handle = lambda w: X(w, {"read": meth(block, FILE), "write": nothing(*FILE), "flush": nothing(*FILE), "close": nothing(*FILE), "seek": nothing(*FILE), "seekable": meth(boolish, FILE), "fileno": meth(r_(3, 4), FILE), "name": r_("/x", b"/x", 3, X)}) if w.rng.random() < .97 else None
buffered = lambda w: X(w, {**{n: meth(piece, FILE) for n in ("peek", "read", "read1", "readline", "readlines")}, "readinto": meth(number, FILE), "readinto1": meth(number, FILE), "seek": meth(number, FILE), "tell": meth(number, FILE), "seekable": meth(boolish, FILE), "close": nothing(*FILE)}) if w.rng.random() < .96 else None
BZ2, LZMA, ZSTD = [lambda w, n=n: w.__dict__["names"][n] for n in ("BZ2Decompressor", "LZMADecompressor", "ZstdDecompressor")]
table = lambda w: known(w.rng.choice([{}, {"a": 1}, {"format": 0, "filters": None}])) if w.rng.random() < .97 else w.rng.choice([None, 5, known({5: 1})])
made = lambda w: meth(decoder, CODE)(w)
mode_number = r_(1, 1, 1, 2, 2, 3, 3, 0, None, C.Word, True, lambda w: flt(w, 1.0))
SELF = {"closed": r_(False, False, False, True, X), "readable": meth(yes, [ValueError]), "writable": meth(yes, [ValueError]), "seekable": meth(yes, [ValueError]), "_fp": handle, "_eof": r_(False, False, False, True, X), "_decompressor": decoder, "_decomp_factory": made, "_decomp_args": table,
        "_trailing_error": r_((), (), LZ.LZMAError, LZ.LZMAError, OSError, (LZ.LZMAError, OSError), (ZS.ZstdError,), None, 5, (OSError, None), "a", ((OSError,),)), "_size": most(r_(-1, -1, 0, 5, 300000), place), "_pos": place, "read": meth(piece, CODE), "readall": meth(piece, CODE), "_rewind": nothing(*FILE),
        "_mode": mode_number, "_buffer": buffered, "_compressor": packer, "_closefp": boolish, "_close_fp": boolish, "flush": nothing(*FILE), "FLUSH_BLOCK": r_(1), "FLUSH_FRAME": r_(2), "value": r_(100, 200, X),
        "decompressed_size": r_(None, 0, 5, 10 ** 30, X, "a"), "dictionary_id": r_(0, 5, 2 ** 32 - 1, X), **{n: nothing(ValueError, NOT) for n in ("_check_not_closed", "_check_can_read", "_check_can_write", "_check_can_seek")}}


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=FILE: w.fn(n, give, list(exc))
    names = w.__dict__["names"] = {n: fn(n, packer if n.endswith("or") and "De" not in n else decoder, CODE) for n in ("LZMACompressor", "LZMADecompressor", "BZ2Compressor", "BZ2Decompressor", "ZstdCompressor", "ZstdDecompressor")}
    for n, f in names.items():
        N_NAMES[id(f)] = n, f
    names["ZstdCompressor"].FLUSH_FRAME = 2
    zdict = fn("ZstdDict", X, [ValueError])
    N_NAMES[id(zdict)] = "ZstdDict", zdict
    real = isinstance

    def isinstance_(o, c):
        if real(o, X) and (c is zdict or type(c) is tuple and os.PathLike in c):
            return w.call("isinstance", (o, c), {}, yes if c is zdict else boolish, [])
        return c is not zdict and real(o, c)
    view = fn("memoryview", lambda w: within(w, lambda w: X(w, {"nbytes": number, "cast": meth(lambda w: within(w, Part), [TypeError])})) if w.op in ("D.readinto", "S.nbytes", "S.write") or w.op[0] == "I" else Held(w, {"nbytes": number}), [TypeError, StopIteration])
    fake = NS(DEFAULT_BUFFER_SIZE=io.DEFAULT_BUFFER_SIZE, BufferedReader=fn("io.BufferedReader", X), TextIOWrapper=fn("io.TextIOWrapper", X, [LookupError, ValueError]), text_encoding=fn("io.text_encoding", r_("locale", "utf-8", X), [ValueError]), open=fn("io.open", handle))
    parts = NS(DecompressReader=fn("_streams.DecompressReader", X, CODE), BaseStream=NS(writelines=fn("_streams.BaseStream.writelines", None)))
    opened = fn("builtins.open", handle)
    of = lambda m, *l: [(m, n, names[n]) for n in l]
    op = w.op
    return V.Both(P.out(w), Patch(
        (ST, "memoryview", view), (LZ, "memoryview", view), (BZ, "memoryview", view), (ZF, "memoryview", view), *[(m, "isinstance", isinstance_) for m in (LZ, BZ, ZF, ZS)], *[(m, "io", fake) for m in (LZ, BZ, ZF)], *[(m, "_streams", parts) for m in (LZ, BZ, ZF)],
        (LZ, "builtins", NS(open=opened)), (BZ, "_builtin_open", opened), *of(LZ, "LZMACompressor", "LZMADecompressor"), *of(BZ, "BZ2Compressor", "BZ2Decompressor"), *of(ZF, "ZstdCompressor", "ZstdDecompressor"), *of(ZS, "ZstdCompressor", "ZstdDecompressor"), (ZS, "ZstdDict", zdict),
        (ZS, "FrameInfo", fn("FrameInfo", X)), (ZS, "_zstd", NS(**{n: fn("_zstd." + n, g, [ZS.ZstdError, ValueError]) for n, g in dict(get_frame_info=most(lambda w: (5, 0), r_((1,), (), None, 5, lambda w: C.Each(w, number), lambda w: known([1, 2]), (1, 2, 3))), train_dict=r_(b"d", X), finalize_dict=r_(b"d", X), get_param_bounds=lambda w: (1, 22)).items()})),
        *([(LZ, "LZMAFile", fn("LZMAFile", X))] if op == "L.open" else []), *([(BZ, "BZ2File", fn("BZ2File", X))] if op == "Z.open" else []), *([(ZF, "ZstdFile", fn("ZstdFile", X))] if op == "S.open" else [])))


class Held(X):
    """A memoryview that is kept and given to compress()"""


Held.__name__ = Held.__qualname__ = "AnObject"
N_NAMES = {}
before = T.VALUES[types.FunctionType]
T.VALUES[types.FunctionType] = lambda f: {"m": N_NAMES[id(f)][0]} if id(f) in N_NAMES else before(f)


def within_run(f):
    """f, while which runs the world knows it"""
    def run(*a, **k):
        w = C.LAST[0]
        w.__dict__["inside"] = True
        try:
            return f(*a, **k)
        finally:
            w.__dict__["inside"] = False
    return run


def add(n, f, *fixed, me=object, **k):
    def outside(w):
        w.op, w.pool = n, None
        N_NAMES.clear()
        return out(w)
    F.op(n, within_run(f), *fixed, **{"outside": outside, "bad": (0, 0, 0, .01, .05), "weight": 1, **(P.self_of(me, SELF) if me else P.free), **k})


def asked(f, name, **methods):
    """f with a class whose super() writes down what is asked of it"""
    under = type("Under", (type("Base", (), methods),), {})
    return types.FunctionType(f.__code__, f.__globals__, name, f.__defaults__, (types.CellType(under),)), under


B, D = ST.BaseStream, ST.DecompressReader
add("B.open", B._check_not_closed)
add("B.mayRead", B._check_can_read)
add("B.mayWrite", B._check_can_write)
add("B.maySeek", B._check_can_seek)
add("D.readable", D.readable, weight=.3)
add("D.make", Z.placed(D.__init__, "a"), handle, made, **opt(trailing_error=r_((), OSError, LZ.LZMAError, None), a=X), weight=2)
close, under = asked(D.close, "close", close=lambda self: self.w.call("RawIOBase.close", (self,), {}, None, [OSError]))
add("D.close", close, me=under)
add("D.seekable", D.seekable)
add("D.readinto", D.readinto, r_(X, bytearray(b"abc"), None), weight=3)
add("D.read", D.read, **opt(size=size), weight=12)
add("D.readall", D.readall, weight=4)
add("D.rewind", D._rewind, weight=2)
offset = most(r_(0, 1, 5, 100, 131072, 131073, 300000, -1, -5), r_(None, True, "a", C.Num, lambda w: flt(w, 2.5), lambda w: flt(w, float("nan")), (1,), 10 ** 6))
whence = most(r_(0, 1, 2), r_(3, -1, None, "a", "é", (1,), (), True, C.Word, lambda w: flt(w, 2.0), lambda w: known([1]), b"a", 10 ** 30))
add("D.seek", D.seek, offset, **opt(whence=whence), weight=12)
add("D.tell", D.tell, weight=.3)
name = most(r_("/x", b"/x", lambda w: X(w, {"read": X, "write": X})), r_(None, 5, X, "", bytearray(b"/x"), (1,), "é"))
data = most(r_(b"ab", b"", bytearray(b"abc"), b"x" * 300), r_(X, X, "a", None, 5))
settings = dict(format=r_(None, 0, 1, 3, X), check=most(r_(-1), r_(0, 4, None, C.Word, True, lambda w: flt(w, -1.0))), preset=most(r_(None), r_(6, 0, X)), filters=r_(None, X))
mode_of = lambda *l: most(r_(*l), r_(None, 5, b"r", "", "rw", "é", "bb", "b", "rbb", C.Word, lambda w: known(["r"]), (), ("r",)))
all_modes = ["r", "r", "r", "rb", "rb", "w", "wb", "x", "xb", "a", "ab"]
add("L.make", Z.placed(LZ.LZMAFile.__init__), weight=10, **opt(filename=name, mode=mode_of(*all_modes), **settings))
add("Z.make", Z.placed(BZ.BZ2File.__init__), name, weight=10, **opt(mode=mode_of(*all_modes), compresslevel=most(r_(1, 5, 9), r_(0, 10, None, "a", True, C.Num, lambda w: flt(w, 2.5), lambda w: flt(w, 9.5), lambda w: flt(w, float("nan")), lambda w: flt(w, float("inf")), 10 ** 30, (1,)))))
whole = most(r_(None), r_(5, 0, True, "a", X, lambda w: flt(w, 1.0)))
choices = most(r_(None), r_(lambda w: known({}), lambda w: known({1: 2}), 5, X, (), "a", lambda w: known([1])))
add("S.make", Z.placed(ZF.ZstdFile.__init__), name, weight=10, **opt(mode=mode_of(*all_modes), level=whole, options=choices, zstd_dict=r_(None, X)))
for l, c, m in (("L", LZ.LZMAFile, LZ), ("Z", BZ.BZ2File, BZ), ("S", ZF.ZstdFile, ZF)):
    add(l + ".close", c.close, weight=6)
    for n in ("closed", "name", "mode"):
        add(f"{l}.{n}", getattr(c, n).fget, weight=.7)
    for n in ("fileno", "seekable", "readable", "writable", "tell"):
        add(f"{l}.{n}", getattr(c, n), weight=1)
    add(l + ".peek", c.peek, **opt(**{"n" if l == "Z" else "size": size}))
    for n in ("read", "read1", "readline", "readlines")[:4 if l == "Z" else 3]:
        add(f"{l}.{n}", getattr(c, n), **opt(size=most(size, lambda w: X(w, {"__index__": meth(r_(1, -1, "a"), [TypeError])}))), weight=1.5)
    for n in {"L": (), "Z": ("readinto",), "S": ("readinto", "readinto1")}[l]:
        add(f"{l}.{n}", getattr(c, n), r_(X, bytearray(b"abc"), None))
    add(l + ".write", c.write, data, weight=3)
    add(l + ".seek", c.seek, offset, **opt(whence=whence), weight=1)
add("Z.writelines", BZ.BZ2File.writelines, r_(X, None, (b"a",)), weight=.5)
add("S.nbytes", ZF._nbytes, data, me=None)
add("S.flush", ZF.ZstdFile.flush, **opt(mode=most(r_(1, 2, 2), r_(0, None, "a", True, lambda w: flt(w, 2.0), lambda w: known([1]), lambda w: known({}), (1,), lambda w: (known([1]),), X, bytearray(b"a"), b"a"))), weight=6)
add("S.next", ZF.ZstdFile.__next__)
open_modes = ["rb", "r", "w", "rt", "rt", "wt", "xt", "at", "wb", "ab", "tr", "rtb", "t", "rtt"]
words = dict(encoding=most(r_(None), r_("utf-8", X)), errors=most(r_(None), r_("strict", X)), newline=most(r_(None), r_("", "\n")))
loose = lambda w: X(w, {"replace": meth(r_("r", X), [TypeError])})
open_mode = most(mode_of(*open_modes), r_(lambda w: Holder(w, {"replace": meth(r_("r", lambda w: Holder(w)), [TypeError])}), lambda w: known(["t"]), ("t",), lambda w: known({"t": 1}), b"rt", bytearray(b"rt")))


class Holder(X):
    """An object that says whether a text is in it"""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, boolish, [TypeError])


Holder.__name__ = Holder.__qualname__ = "AnObject"
add("L.open", Z.placed(LZ.open), name, me=None, weight=6, **opt(mode=open_mode, **settings, **words))
add("Z.open", BZ.open, name, me=None, weight=6, **opt(mode=open_mode, compresslevel=r_(9, 1, X), **words))
add("S.open", Z.placed(ZF.open), name, me=None, weight=6, **opt(mode=open_mode, level=whole, options=choices, zstd_dict=r_(None, X), **words))
add("L.compress", LZ.compress, data, me=None, weight=2, **opt(**settings))
add("Z.compress", BZ.compress, data, me=None, weight=2, **opt(compresslevel=r_(9, 1, None, X)))
add("I.compress", ZS.compress, data, me=None, weight=2, **opt(level=whole, options=choices, zstd_dict=r_(None, X)))
add("L.decompress", LZ.decompress, data, me=None, weight=6, **opt(format=r_(0, 1, X), memlimit=r_(None, 5), filters=r_(None, X)))
add("Z.decompress", BZ.decompress, data, me=None, weight=6)
add("I.decompress", ZS.decompress, data, me=None, weight=6, **opt(zstd_dict=r_(None, X), options=choices))
make, under = asked(ZS.FrameInfo.__init__, "__init__", __setattr__=lambda self, n, v: object.__getattribute__(self, "w").call("super().__setattr__", (self, n, v), {}, None, [AttributeError]))
add("I.make", make, r_(5, None, X), r_(0, 7, X), me=under)
add("I.repr", ZS.FrameInfo.__repr__, weight=2)
add("I.set", ZS.FrameInfo.__setattr__, r_("a", "é'", X, 5, None, ("a",), b"a"), X)
add("I.head", ZS.get_frame_info, r_(b"ab", X), me=None)
item = most(r_(b"ab", b"", b"abc", bytearray(b"x")), r_(Blob, Blob, Blob, None, 5, "a", (b"a",)))
samples = most(lambda w: known([item(w) for _ in range(w.rng.randrange(4))]), r_(*[lambda w: C.Each(w, item)] * 5, lambda w: tuple(item(w) for _ in range(3)), None, 5, "ab", "", b"ab", b"", lambda w: known({b"k": 1})))
amount = most(r_(0, 5, 10 ** 5), r_(None, True, False, -1, "a", Blob, (1,), lambda w: flt(w, 5.0), b"a", lambda w: known([1]), lambda w: known({})))
add("I.train", ZS.train_dict, samples, amount, me=None, weight=6)
add("I.final", lambda *a: ZS.finalize_dict(*a), most(lambda w: X(w, {"dict_content": r_(b"c", X)}), r_(None, 5, b"d")), samples, amount, amount, me=None, weight=7)
add("I.boundsC", ZS.CompressionParameter.bounds, weight=.5)
add("I.boundsD", ZS.DecompressionParameter.bounds, weight=.5)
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
