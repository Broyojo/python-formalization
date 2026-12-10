"""Difftest cases for zipimport (lean/PyLean/ImportSys/Zip*.lean). Imported by importsys_diff.py.

A case is one archive file (bytes written by zipfile or by the hand-made writer below, then
possibly damaged), a zipimporter made on it, and one call. The callbacks outside zipimport
(marshal.loads, compile, _imp.source_hash, time.mktime, zlib's decompress, _zstd) are recorded
while the generator runs the real call once with wrappers in zipimport's globals; the Lean side
answers them from those tables, and run_zip then runs the real call again unwrapped.
"""

import importlib.util
import marshal
import os
import struct
import sys
import types
import zipfile
import zipimport
import zlib

ZIP_FNS = {"zread", "zinit", "zcode", "zfname", "zsrc", "zispkg", "zdata", "zfind"}

DIR = os.path.join(os.path.expanduser("~"), "pf", "tmp", f"zipdiff-{os.getpid()}")
os.makedirs(os.path.join(DIR, "d"), exist_ok=True)
ARCHIVE = os.path.join(DIR, "arc.zip")

ZSTD = getattr(zipfile, "ZIP_ZSTANDARD", None)
# Warm the decompressor caches: the model starts with them loaded.
zipimport._get_zlib_decompress_func()
try:
    zipimport._get_zstd_decompressor_class()
except zipimport.ZipImportError:
    ZSTD = None

NAMES = ["m.py", "m.pyc", "p/__init__.py", "p/__init__.pyc", "p/s.py", "p/s.pyc", "q/r/t.py",
         "n/", "x.txt", "é.py", "sub/m.py", "sub/m.pyc", "sub/p/__init__.py", "m.pyo"]
FULLNAMES = ["m", "p", "p.s", "q", "q.r", "q.r.t", "n", "x", "é", "zz", "", "a.m", "s", "t",
             "sub"]
SUBS = ["", "", "", "/sub", "/q", "/q/r", "/zz", "/sub/", "/sub/p"]
SOURCES = [b"x = 1\n", b"x = 1\r\ny = 2\r", b"def(:\n", b"\xff\xfe = 1\n", b"", b"y = '\xc3\xa9'\n"]


def enc_exc(e):
    cls = type(e).__name__
    msg = str(e)
    if isinstance(e, UnicodeDecodeError):
        msg = "~'utf-8' codec can't decode"
    if isinstance(e, FileNotFoundError):
        msg = "~"
    imp = isinstance(e, ImportError)
    return {"exc": cls, "msg": msg, "name": e.name if imp else None,
            "path": e.path if imp else None}


def enc_code(c):
    if c is None:
        return None
    if isinstance(c, types.CodeType):
        fn = c.co_filename
        return {"pyc": fn} if fn.startswith("PYC:") else {"src": fn}
    return {"other": type(c).__name__}


def dos(dt):
    y, mo, d, h, mi, s = dt
    return ((y - 1980) << 9) | (mo << 5) | d, (h << 11) | (mi << 5) | (s // 2)


def mk_pyc(rng, src, dt, k):
    magic = importlib.util.MAGIC_NUMBER if rng.random() < 0.85 else b"\x00\x0d\x0d\x0a"
    flags = rng.choice([0, 0, 1, 3, 3, 3, 4])
    if flags & 1:
        h = importlib.util.source_hash(src) if rng.random() < 0.7 else bytes(8)
        mid = h
    else:
        import time
        d, t = dos(dt)
        try:
            mt = int(zipimport._parse_dostime(d, t))
        except Exception:
            mt = 0
        mt += rng.choice([0, 0, 1, -1, 2, 3600])
        size = len(src) if rng.random() < 0.8 else len(src) + 1
        mid = struct.pack("<II", mt & 0xffffffff, size & 0xffffffff)
    r = rng.random()
    if r < 0.7:
        body = marshal.dumps(compile("y = 2\n", f"PYC:{k}", "exec"))
    elif r < 0.85:
        body = marshal.dumps(5)
    else:
        body = b"\x00junk"
    data = magic + struct.pack("<I", flags) + mid + body
    if rng.random() < 0.08:
        data = data[:rng.randint(0, 15)]
    return data


def rand_dt(rng):
    return (rng.randint(1980, 2100), rng.randint(1, 12), rng.randint(1, 28), rng.randint(0, 23),
            rng.randint(0, 59), rng.randint(0, 29) * 2)


def with_zipfile(rng):
    import io
    buf = io.BytesIO()
    names = rng.sample(NAMES, rng.randint(0, 7))
    if rng.random() < 0.6:
        # a module with both a pyc and a source, or a package with both
        names += rng.choice([["m.pyc", "m.py"], ["p/__init__.pyc", "p/__init__.py"],
                             ["sub/m.pyc", "sub/m.py"], ["m.pyc"], ["p/s.pyc", "p/s.py"]])
        names = list(dict.fromkeys(names))
    srcs = {}
    with zipfile.ZipFile(buf, "w") as zf:
        if rng.random() < 0.2:
            zf.comment = rng.choice([b"hello", b"PK\x05\x06xx", b"c" * 40])
        for i, n in enumerate(names):
            comps = [zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED] + ([ZSTD] if ZSTD else [])
            zi = zipfile.ZipInfo(n, rand_dt(rng))
            zi.compress_type = rng.choice(comps)
            if rng.random() < 0.1:
                zi.comment = b"file comment"
            if n.endswith("/"):
                data = b""
            elif n.endswith(".pyc") or n.endswith(".pyo"):
                base = n[:-1]
                src = srcs.get(base) or rng.choice(SOURCES)
                srcs[base] = src
                dt = rand_dt(rng)
                zi.date_time = dt
                data = mk_pyc(rng, src, dt, i)
            elif n.endswith(".py"):
                data = srcs.get(n) or rng.choice(SOURCES)
                srcs[n] = data
            else:
                data = b"some data"
            zf.writestr(zi, data)
    return buf.getvalue()


def craft(rng):
    """A hand-made archive: stored entries, optional zip64 fields, extras, comments, a zip64
    end record."""
    ents = rng.sample(["m.py", "p/__init__.py", "x.txt", "n/", "m.pyc"], rng.randint(1, 3))
    out = b""
    cds = []
    for n in ents:
        data = b"x = 1\n" if not n.endswith("/") else b""
        name = n.encode()
        off = len(out)
        crc = zlib.crc32(data)
        out += struct.pack("<4sHHHHHIIIHH", b"PK\x03\x04", 20, 0, 0, 0, 0x21, crc, len(data),
                           len(data), len(name), 0) + name + data
        fields = [f for f in ("fs", "ds", "fo") if rng.random() < 0.4]
        vals = {"fs": len(data), "ds": len(data), "fo": off}
        extra = b""
        if rng.random() < 0.2:
            extra += struct.pack("<HH", 0x5455, 5) + b"\x01\0\0\0\0"
        if fields:
            nv = len(fields) + rng.choice([0, 0, 0, -1, 1])
            nv = max(nv, 0)
            order = [f for f in ("fs", "ds", "fo") if f in fields]
            values = [vals[f] for f in order][:nv] + [7] * max(0, nv - len(order))
            z64 = struct.pack("<HH", 1, 8 * len(values)) + b"".join(
                struct.pack("<Q", v) for v in values)
            extra = z64 + extra if rng.random() < 0.7 else extra + z64
        comment = b"cm" if rng.random() < 0.25 else b""
        M = 0xffffffff
        cds.append(struct.pack(
            "<4sHHHHHHIIIHHHHHII", b"PK\x01\x02", 45, 45, 0, 0, 0, 0x21, crc,
            M if "ds" in fields else len(data), M if "fs" in fields else len(data), len(name),
            len(extra), len(comment), 0, 0, 0, M if "fo" in fields else off)
            + name + extra + comment)
    cd = b"".join(cds)
    cdoff = len(out)
    out += cd
    if rng.random() < 0.4:
        z64 = struct.pack("<4sQHHIIQQQQ", b"PK\x06\x06", 44, 45, 45, 0, 0, len(cds), len(cds),
                          len(cd), cdoff)
        loc = struct.pack("<4sIQI", b"PK\x06\x07", 0, len(out), 1)
        out += z64 + loc
        eocd = struct.pack("<4sHHHHIIH", b"PK\x05\x06", 0, 0, 0xffff, 0xffff, 0xffffffff,
                           0xffffffff, 0)
    else:
        eocd = struct.pack("<4sHHHHIIH", b"PK\x05\x06", 0, 0, len(cds), len(cds), len(cd),
                           cdoff, 0)
    return out + eocd


def damage(rng, b):
    r = rng.random()
    if r < 0.7 or not b:
        return b
    b = bytearray(b)
    if r < 0.65:
        return bytes(rng.randrange(256) for _ in range(rng.randint(1, 30))) + bytes(b)
    if r < 0.72:
        return bytes(b) + bytes(rng.randrange(256) for _ in range(rng.randint(1, 30)))
    if r < 0.9:
        for _ in range(rng.randint(1, 3)):
            # mostly in the central directory and end record, the tail of the file
            i = len(b) - 1 - min(len(b) - 1, int(rng.expovariate(1 / 60)))
            b[i] = rng.choice([0, 0xff, rng.randrange(256), b[i] ^ 1])
        return bytes(b)
    return bytes(b[:rng.randint(0, len(b))])


def stat_modes(path):
    """os.stat of path and of each path _path_split backs up to."""
    out = []
    cur = path
    for _ in range(256):
        try:
            out.append([cur, os.stat(cur).st_mode])
        except (OSError, ValueError):
            out.append([cur, None])
        i = cur.rfind("/")
        d = "" if i < 0 else cur[:i]
        if d == cur:
            break
        cur = d
    return out


class Rec:
    """Records every callback zipimport makes during one real call."""

    def __init__(self):
        self.t = {k: [] for k in ("loads", "compile", "hash", "mktime", "inflate", "fsize",
                                  "frame")}
        self.paths = []

    def add(self, k, key, thunk):
        try:
            v = thunk()
        except Exception as e:
            self.t[k].append([list(key), {"exc": type(e).__name__, "msg": str(e)}])
            raise
        return v

    def install(self):
        rec = self
        saved = {k: zipimport.__dict__.get(k) for k in
                 ("marshal", "_imp", "time", "_zlib_decompress", "_zstd_decompressor_class",
                  "_zstd_get_frame_size")}

        def loads(b):
            v = rec.add("loads", bytes(b), lambda: marshal.loads(b))
            if isinstance(v, types.CodeType):
                rec.t["loads"].append([list(bytes(b)), {"code": v.co_filename}])
            else:
                rec.t["loads"].append([list(bytes(b)), {"other": type(v).__name__}])
            return v

        def comp(src, path, mode, dont_inherit=False, module=None):
            v = rec.add("compile", src, lambda: compile(src, path, mode,
                                                        dont_inherit=dont_inherit, module=module))
            rec.t["compile"].append([list(src), 0])
            rec.paths.append(v.co_filename)
            return v

        def shash(tok, b):
            v = rec.add("hash", bytes(b), lambda: importlib.util._imp.source_hash(tok, b))
            rec.t["hash"].append([list(bytes(b)), list(v)])
            return v

        def mktime(tup):
            v = rec.add("mktime", tup[:6], lambda: __import__("time").mktime(tup))
            rec.t["mktime"].append([list(tup[:6]), int(v)])
            return v

        def inflate(raw, wbits):
            v = rec.add("inflate", bytes(raw), lambda: zlib.decompress(raw, wbits))
            rec.t["inflate"].append([list(bytes(raw)), list(v)])
            return v

        real_cls = saved["_zstd_decompressor_class"]
        real_fs = saved["_zstd_get_frame_size"]

        def fsize(d):
            v = rec.add("fsize", bytes(d), lambda: real_fs(d))
            rec.t["fsize"].append([list(bytes(d)), v])
            return v

        class Dec:
            def __init__(self):
                self.d = real_cls()

            def decompress(self, chunk):
                self.chunk = bytes(chunk)
                self.out = rec.add("frame", self.chunk, lambda: self.d.decompress(chunk))
                return self.out

            @property
            def eof(self):
                e = self.d.eof
                rec.t["frame"].append([list(self.chunk), [list(self.out), e]])
                return e

        imp = types.SimpleNamespace(check_hash_based_pycs=zipimport._imp.check_hash_based_pycs,
                                    pyc_magic_number_token=zipimport._imp.pyc_magic_number_token,
                                    source_hash=shash)
        zipimport.marshal = types.SimpleNamespace(loads=loads)
        zipimport._imp = imp
        zipimport.time = types.SimpleNamespace(mktime=mktime)
        zipimport.compile = comp
        zipimport._zlib_decompress = inflate
        if real_cls:
            zipimport._zstd_decompressor_class = Dec
            zipimport._zstd_get_frame_size = fsize
        return saved

    @staticmethod
    def restore(saved):
        for k, v in saved.items():
            setattr(zipimport, k, v)
        zipimport.__dict__.pop("compile", None)


def call(case):
    fn = case["fn"]
    zipimport._zip_directory_cache.clear()
    with open(ARCHIVE, "wb") as f:
        f.write(bytes(case["data"]))
    try:
        if fn == "zinit":
            z = zipimport.zipimporter(case["arg"])
            return {"ok": {"val": [z.archive, z.prefix, repr(z)]}}
        z = zipimport.zipimporter(ARCHIVE + case["sub"])
        if case.get("inval"):
            z.invalidate_caches()
        a = case["arg"]
        if fn == "zread":
            v = [[k, None if t is None else list(t)]
                 for k, t in zipimport._zip_directory_cache.get(ARCHIVE, {}).items()]
        elif fn == "zcode":
            v = enc_code(z.get_code(a))
        elif fn == "zfname":
            v = z.get_filename(a)
        elif fn == "zsrc":
            v = z.get_source(a)
        elif fn == "zispkg":
            v = z.is_package(a)
        elif fn == "zdata":
            v = list(z.get_data(a))
        else:
            s = z.find_spec(a)
            v = None if s is None else [s.name, s.origin if s.loader is not None else None,
                                        None if s.submodule_search_locations is None
                                        else list(s.submodule_search_locations)]
        return {"ok": {"val": v}}
    except Exception as e:
        return {"ok": enc_exc(e)}


def gen_zip(rng):
    data = with_zipfile(rng) if rng.random() < 0.75 else craft(rng)
    data = damage(rng, data)
    fn = rng.choice(["zread", "zread", "zinit", "zcode", "zcode", "zfname", "zsrc", "zispkg",
                     "zdata", "zfind", "zfind"])
    case = {"mod": "importsys", "fn": fn, "archive": ARCHIVE, "data": list(data),
            "sub": rng.choice(SUBS), "inval": rng.random() < 0.2,
            "check": zipimport._imp.check_hash_based_pycs}
    if fn == "zinit":
        case["arg"] = rng.choice([ARCHIVE, ARCHIVE + "/sub", ARCHIVE + "/a/b/", ARCHIVE + "/",
                                  os.path.join(DIR, "d"), os.path.join(DIR, "d", "x"), DIR + "/",
                                  ARCHIVE + "x", ""])
    elif fn == "zdata":
        n = rng.choice(NAMES + ["nope", "q/", "q/r/"])
        case["arg"] = rng.choice([n, ARCHIVE + "/" + n, ARCHIVE + "//" + n])
    else:
        case["arg"] = rng.choice(FULLNAMES)
        if rng.random() < 0.7:
            pre = case["sub"].strip("/")
            pre = pre + "/" if pre else ""
            cands = []
            for n in NAMES:
                if not n.startswith(pre):
                    continue
                rest = n[len(pre):]
                for sfx in ("/__init__.pyc", "/__init__.py", ".pyc", ".py", "/"):
                    if rest.endswith(sfx) and rest[:-len(sfx)]:
                        cands.append(rest[:-len(sfx)].replace("/", "."))
            if cands:
                case["arg"] = rng.choice(cands)
    with open(ARCHIVE, "wb") as f:
        f.write(data)
    case["modes"] = stat_modes(case["arg"] if fn == "zinit" else ARCHIVE + case["sub"])
    rec = Rec()
    saved = rec.install()
    try:
        call(case)
    finally:
        Rec.restore(saved)
    case.update(rec.t)
    case["paths"] = rec.paths
    return case


def run_zip(case):
    return call(case)
