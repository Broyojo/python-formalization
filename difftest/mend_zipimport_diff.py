"""Difftest of single functions of Lib/zipimport.py (lean/PyLean/ImportSys/ZipMendDiff.lean).

Each function is called by itself, not through an import: _read_directory and _get_data on files
whose seek and read fail or come up short at a chosen place, the decompressor loaders with an
import that succeeds, raises, stops half way or asks for the decompressor again, _zstd_decompress
with a decompressor that rejects data or does not reach the end of a frame, __init__ with an
os.stat that raises what the case says.
"""

import importlib
import sys
import types
import zipimport

import common
import importsys_zip as Z

ARC = "arc"
EXCS = [OSError, FileNotFoundError, PermissionError, ValueError, KeyError, IndexError, TypeError,
        RuntimeError, KeyboardInterrupt, SystemExit, GeneratorExit, ImportError, EOFError]
BY_NAME = {e.__name__: e for e in EXCS}
NAMES = ["m.py", "m.pyc", "p/__init__.py", "p/__init__.pyc", "p/s.py", "n/", "sub/m.py", "é.py", ".py"]
real = {k: zipimport.__dict__[k] for k in ("_io", "_bootstrap_external", "time")}


def exc(rng, p=1.0):
    if rng.random() >= p:
        return None
    c = rng.choice(EXCS)
    return {"exc": c.__name__, "msg": str(c("boom"))}


def raise_(e):
    raise BY_NAME[e["exc"]]("gone" if e["msg"] == "gone" else "boom")


class File:
    def __init__(self, f):
        self.f, self.pos, self.ended = f, 0, False
        self.seeks = {k: v for k, v in f.get("seek", [])}
        self.reads = {k: v for k, v in f.get("read", [])}
        self.log = []

    def __enter__(self):
        return self

    def __exit__(self, *a):
        return None

    def seek(self, n, whence=0):
        if whence == 2:
            if self.f.get("seekend"):
                raise_(self.f["seekend"])
            self.pos = len(self.f["data"]) + n
            return self.pos
        self.log.append(("seek", n))
        if n in self.seeks:
            raise_(self.seeks[n])
        self.pos = n
        return n

    def tell(self):
        if self.pos == 0 and not self.ended and self.f.get("tell0"):
            raise_(self.f["tell0"])
        self.ended = True
        return self.pos

    def read(self, n):
        self.log.append(("read", self.pos))
        b = self.f["data"][self.pos:self.pos + n]
        r = self.reads.get(self.pos)
        if isinstance(r, dict):
            raise_(r)
        if r is not None:
            b = b[:r]
        self.pos += len(b)
        return bytes(b)


def opener(f, keep=None):
    def open_code(path):
        assert path == ARC
        if f.get("open"):
            raise_(f["open"])
        fp = File(f)
        if keep is not None:
            keep.append(fp)
        return fp
    return types.SimpleNamespace(open_code=open_code)


def add_faults(rng, f, run):
    """Run once without faults to see where the file is read, then put a fault at one place."""
    keep = []
    zipimport._io = opener(f, keep)
    try:
        run()
    except BaseException:
        pass
    finally:
        zipimport._io = real["_io"]
    log = keep[0].log if keep else []
    r = rng.random()
    if r < 0.08:
        f["open"] = exc(rng)
    elif r < 0.12:
        f["tell0"] = exc(rng)
    elif r < 0.17:
        f["seekend"] = exc(rng)
    elif r < 0.6 and log:
        for kind, pos in rng.sample(log, min(len(log), rng.choice([1, 1, 2]))):
            v = exc(rng) if kind == "seek" or rng.random() < 0.6 else rng.choice([0, 1, 3, 4, 29, 45])
            f.setdefault(kind, []).append([pos, v])
    for k in ("seek", "read"):
        if k in f:
            f[k] = [list(x) for x in dict((a, b) for a, b in f[k]).items()]
    return f


def rand_toc(rng, n="m.py"):
    return [ARC + "/" + n, rng.choice([0, 0, 8, 93, 12]), rng.randint(0, 6), rng.randint(0, 99),
            0, rng.randrange(65536), rng.randrange(65536), rng.randrange(2 ** 32)]


def rand_files(rng):
    return [[n, None if n.endswith("/") or rng.random() < 0.1 else rand_toc(rng, n)]
            for n in rng.sample(NAMES, rng.randint(0, 5))]


def archive(rng):
    """The cached directory of the archive, or none and a file that cannot be opened or read."""
    if rng.random() < 0.7:
        return {"cache": [[ARC, rand_files(rng)]], "file": {"data": []}}
    if rng.random() < 0.5:
        return {"cache": [], "file": {"data": [], "open": exc(rng)}}
    return {"cache": [], "file": {"data": list(Z.craft(rng))}}


def local_file(rng, toc):
    name, extra = rng.randint(0, 5), rng.randint(0, 5)
    off = rng.choice([0, 0, 3])
    toc[4] = off
    tail = rng.choice([[], [250], [251], [255], [254]])
    size = toc[2]
    body = [rng.randint(0, 5) for _ in range(size)]
    body[size - len(tail):] = tail if size >= len(tail) else []
    toc[2] = len(body)
    sig = b"PK\x03\x04" if rng.random() < 0.9 else b"PK\x03\x05"
    d = (bytes(off) + sig + bytes(22) + bytes([name, 0, extra, 0]) + bytes([9]) * (name + extra)
         + bytes(body))
    if rng.random() < 0.15:
        d = d[:rng.randint(0, len(d))]
    return {"data": list(d)}


def hook(rng):
    r = rng.random()
    if r < 0.4:
        return {}
    if r < 0.8:
        return {"exc": exc(rng), "first": rng.random() < 0.5}
    return {"reenter": True}


def rand_flags(rng):
    return [rng.random() < 0.3 for _ in range(5)]


FNS = ["norm", "compile", "dostime", "mtime", "pycsrc", "ispkg", "inval", "reader", "init", "getdata",
       "zlib", "zstdcls", "zstd", "readdir"]


def gen(rng):
    fn = rng.choice(FNS)
    c = {"mod": "importsys", "fn": "zm_" + fn}
    if fn in ("norm", "compile"):
        c["data"] = [rng.choice([13, 10, 13, 10, 65, 0, 255]) for _ in range(rng.randint(0, 12))]
        c["path"], c["name"] = rng.choice(["", "a.py", "é"]), rng.choice(["", "m"])
    elif fn == "dostime":
        c["d"], c["t"] = rng.choice([rng.randrange(65536), 0, 65535]), rng.choice([rng.randrange(65536), 0, 65535])
        c["mktime"] = exc(rng, 0.1)
    elif fn in ("mtime", "pycsrc"):
        c.update(archive(rng))
        c["path"] = rng.choice(NAMES + ["", "c", "zz.pyc", "m.pyo", "n/c", "n/o", "m.pyc", "é.pyc"])
        ents = {k: v for k, v in (c["cache"][0][1] if c["cache"] else [])}
        if ents and rng.random() < 0.7:
            c["path"] = rng.choice(list(ents)) + rng.choice("cco")
        c["mktime"] = exc(rng, 0.2)
        t = ents.get(c["path"][:-1])
        if fn == "pycsrc" and t:
            c["file"] = local_file(rng, t)
            add_faults(rng, c["file"], lambda: zipimport._get_data(ARC, tuple(t)))
        c["flags"] = [True, False, True, True, False]
    elif fn == "ispkg":
        c.update(archive(rng))
        c["prefix"] = rng.choice(["", "", "sub/", "p/"])
        c["name"] = rng.choice(["m", "p", "p.s", "x.m", "", "é", "zz", "s"])
    elif fn == "inval":
        c["cache"] = [[a, rand_files(rng)] for a in rng.sample([ARC, ARC + "x", "b", ""], rng.randint(0, 4))]
    elif fn == "reader":
        c["name"], c["hook"] = rng.choice(["m", "", "é.x"]), {"exc": exc(rng, 0.4)}
    elif fn == "init":
        c.update(archive(rng))
        r = rng.random()
        if r < 0.1:
            c["type"] = repr(rng.choice([bytes, int, type(None)]))
        c["path"] = rng.choice([ARC, ARC + "/a", ARC + "/a/b", ARC + "//a/", "", "/", "zz/y", ARC + "/a/b/c"])
        st, p = [], c["path"]
        while p and p not in [s[0] for s in st]:
            v = {"exc": "FileNotFoundError", "msg": "gone"}
            if p == ARC:
                v = rng.choice([0o100644, 0o100644, 0o100644, 0o040755, 0o120777, 0o140000])
            if rng.random() < 0.08:
                v = rng.choice([exc(rng), 0o040755])
            st.append([p, v])
            p = real["_bootstrap_external"]._path_split(p)[0]
        c["stats"] = st
    elif fn == "getdata":
        toc = rand_toc(rng) if rng.random() < 0.96 else None
        c["toc"] = toc
        c["file"] = {"data": []}
        if toc:
            c["file"] = local_file(rng, toc)
            add_faults(rng, c["file"], lambda: zipimport._get_data(ARC, tuple(toc)))
        c["flags"], c["hook"] = rand_flags(rng), hook(rng)
    elif fn in ("zlib", "zstdcls"):
        c["flags"], c["hook"] = rand_flags(rng), hook(rng)
    elif fn == "zstd":
        d = []
        for _ in range(rng.randint(0, 4)):
            n = rng.randint(1, 5)
            d += [n] + [rng.randint(0, 9) for _ in range(n - 1)]
            if n > 1 and rng.random() < 0.1:
                d[-1] = rng.choice([250, 251])
        if rng.random() < 0.15:
            d.append(rng.choice([255, 254, 9, 0]))
        c["data"] = d
        c["flags"] = [False, False, True, True, False] if rng.random() < 0.7 else rand_flags(rng)
        c["hook"] = hook(rng)
    else:
        d = Z.with_zipfile(rng) if rng.random() < 0.5 else Z.craft(rng)
        d = Z.damage(rng, d)
        c["file"] = add_faults(rng, {"data": list(d)}, lambda: zipimport._read_directory(ARC))
    return c


class Mod(types.ModuleType):
    """A module whose attributes are answered by a function."""

    def __init__(self, name, get):
        super().__init__(name)
        self.__dict__["get"] = get

    def __getattr__(self, k):
        if k.startswith("__"):
            raise AttributeError(k)
        return self.__dict__["get"](k)


def frame_size(d):
    if d[0] == 255:
        raise ValueError("bad frame")
    if d[0] == 254:
        raise KeyboardInterrupt("stop")
    return max(1, d[0])


class Dec:
    eof = False

    def decompress(self, b):
        b = bytes(b)
        if b[-1:] == b"\xfa":
            raise ValueError("bad data")
        self.eof = b[-1:] != b"\xfb"
        return b[::-1]


Err = type("error", (Exception,), {})


def inflate(b, w):
    assert w == -15
    if b[-1:] == b"\xfa":
        raise Err("bad deflate")
    return b + b"\x01"


ATTRS = {"decompress": inflate, "ZstdDecompressor": Dec, "get_frame_size": frame_size}


def hook_get(h):
    def get(k):
        if h.get("reenter"):
            (zipimport._get_zlib_decompress_func if k == "decompress"
             else zipimport._get_zstd_decompressor_class)()
        if h.get("exc") and not (k == "ZstdDecompressor" and h.get("first")):
            raise_(h["exc"])
        return ATTRS[k]
    return get


def tup(t):
    return None if t is None else tuple(t)


def mktime(c):
    def f(t):
        if c.get("mktime"):
            raise_(c["mktime"])
        assert t[6:] == (-1, -1, -1)
        r = 0
        for x in t[:6]:
            r = r * 1000 + x
        return r
    return f


class Reader:
    def __init__(self, z, n):
        self.r = z.archive + "|" + n


def call(c):
    fn = c["fn"][3:]
    G = zipimport.__dict__
    z = zipimport.zipimporter.__new__(zipimport.zipimporter)
    z.archive, z.prefix = ARC, c.get("prefix", "")
    if fn == "norm":
        return list(zipimport._normalize_line_endings(bytes(c["data"])))
    if fn == "compile":
        def comp(src, path, mode, *, dont_inherit, module):
            assert mode == "exec" and dont_inherit is True
            r = len(path) * 7 + len(module)
            for x in src:
                r = (r * 257 + x) % 1000003
            return r
        G["compile"] = comp
        return zipimport._compile_source(c["path"], bytes(c["data"]), c["name"])
    if fn == "dostime":
        return zipimport._parse_dostime(c["d"], c["t"])
    if fn == "mtime":
        return list(zipimport._get_mtime_and_size_of_source(z, c["path"]))
    if fn == "pycsrc":
        r = zipimport._get_pyc_source(z, c["path"])
        return None if r is None else list(r)
    if fn == "ispkg":
        return z.is_package(c["name"])
    if fn == "inval":
        assert z.invalidate_caches() is None
        return list(zipimport._zip_directory_cache)
    if fn == "reader":
        r = z.get_resource_reader(c["name"])
        return r.r
    if fn == "init":
        a = {repr(type(x)): x for x in (b"x", 3, None)}[c["type"]] if "type" in c else c["path"]
        z = zipimport.zipimporter(a)
        return [z.archive, z.prefix, list(zipimport._zip_directory_cache)]
    if fn == "getdata":
        return list(zipimport._get_data(ARC, tup(c["toc"])))
    if fn == "zstd":
        return list(zipimport._zstd_decompress(bytes(c["data"])))
    return [[k, None if t is None else list(t)] for k, t in zipimport._read_directory(ARC).items()]


STATE = ["_zlib_decompress", "_importing_zlib", "_zstd_decompressor_class", "_zstd_get_frame_size",
         "_importing_zstd"]
VALS = [inflate, True, Dec, frame_size, True]


def run_python(c):
    G = zipimport.__dict__
    saved = {k: G[k] for k in STATE}
    mods = {k: sys.modules.get(k) for k in ("zlib", "_zstd", "importlib.readers")}
    stats = {k: v for k, v in c.get("stats", [])}

    def path_stat(p):
        v = stats.get(p, {"exc": "FileNotFoundError", "msg": "gone"})
        if isinstance(v, dict):
            raise_(v)
        return types.SimpleNamespace(st_mode=v)

    h = c.get("hook") or {}
    zipimport._zip_directory_cache.clear()
    for a, f in c.get("cache", []):
        zipimport._zip_directory_cache[a] = {k: tup(t) for k, t in f}
    fl = c.get("flags", [False] * 5)
    try:
        for k, v, on in zip(STATE, VALS, fl):
            G[k] = v if on else (False if k.startswith("_importing") else None)
        G["_io"] = opener(c.get("file", {"data": []}))
        G["time"] = types.SimpleNamespace(mktime=mktime(c))
        real_be = real["_bootstrap_external"]
        G["_bootstrap_external"] = types.SimpleNamespace(
            _path_stat=path_stat, _path_split=real_be._path_split, _path_join=real_be._path_join)
        sys.modules["zlib"] = Mod("zlib", hook_get(h))
        sys.modules["_zstd"] = Mod("_zstd", hook_get(h))
        ATTRS["ZipReader"] = Reader
        sys.modules["importlib.readers"] = Mod("importlib.readers", hook_get(h))
        if c["fn"] in ("zm_zlib", "zm_zstdcls"):
            try:
                r = (zipimport._get_zlib_decompress_func() if c["fn"] == "zm_zlib"
                     else zipimport._get_zstd_decompressor_class())
                assert r is (inflate if c["fn"] == "zm_zlib" else Dec)
                r = None
            except BaseException as e:
                if isinstance(e, AssertionError):
                    raise
                r = Z.enc_exc(e)
            return {"ok": [[bool(G[k]) for k in [STATE[0], STATE[1], STATE[2], STATE[3], STATE[4]]], r]}
        try:
            return {"ok": {"val": call(c)}}
        except BaseException as e:
            r = Z.enc_exc(e)
            if isinstance(e, FileNotFoundError):
                r["msg"] = str(e)
            return {"ok": r}
    finally:
        G.update(saved)
        G.update(real)
        G.pop("compile", None)
        for k, v in mods.items():
            if v is None:
                sys.modules.pop(k, None)
            else:
                sys.modules[k] = v


if __name__ == "__main__":
    common.main(gen, run_python)
