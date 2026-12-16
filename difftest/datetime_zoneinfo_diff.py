"""Differential test: Lean models of zoneinfo (both twins) vs. the running CPython.

Usage: python3 difftest/datetime_zoneinfo_diff.py [--cases N] [--seed S]

Cases ("mod": "datetime", "fn" starting with "zi_"):
  zi_data      zoneinfo._common.load_data on generated TZif bytes (the reader both twins share)
  zi_c, zi_py  ZoneInfo.from_file(io.BytesIO(data)) of the C or the pure-Python class, then
               utcoffset/dst/tzname for None and for query datetimes, and fromutc
  zi_cache_*   a run of ZoneInfo(key) / clear_cache calls on keys under a temporary TZPATH
  zi_cerr_*    the same on the base class or a fresh subclass, with keys that are plain str
               (separate objects sharing a text) or str subclasses whose __eq__ raises (with their own or a shared hash),
               only_keys iterators that raise after their keys, and del Sub._weak_cache
  zi_tz_*      zoneinfo._tzpath (_validate_tzfile_path, _get_invalid_paths_message,
               _parse_python_tzpath, _reset_tzpath, reset_tzpath, find_tzfile,
               available_timezones) and _common.load_tzdata, on private copies of the modules:
               random keys (NUL, lone surrogates, '..', '.', '\\', empty, long), a temporary tree
               per case as TZPATH (TZif and other files, directories, symbolic links to files,
               directories, nowhere and themselves, names that are not UTF-8), the real
               os.environ for PYTHONTZPATH, and patched importlib.resources.files, sysconfig and
               warnings.warn (recording, or raising as the "error" filter does)
  zi_inst_*    the ZoneInfo class: repr/str (generated subclasses, str/int/None/str-subclass
               keys), __reduce__, _unpickle (bool/int/str/None/list/custom from_cache, with
               DeprecationWarning ignored or raised), the order of from_file, _load_timedelta
               identity over call sequences, the module __getattr__/__dir__, _ttinfo.__repr__,
               and the weakref callbacks run by zoneinfo_dealloc

TZif files range from well-formed v1-v4 files to truncated and inconsistent ones: counts at
their boundaries, indices out of range, designations without NUL or not UTF-8, extreme
transition times and offsets, isdst bytes other than 0/1, and footers built from the POSIX
TZ grammar and then mutated.
"""

import datetime as dtm
import io
import os
import struct
import sys
import tempfile
import warnings
import weakref

import common

warnings.simplefilter("ignore")

# The C class, captured before import_fresh_module rebinds the package.
import zoneinfo as CZ_PKG  # noqa: E402
import zoneinfo._common as ZCOMMON  # noqa: E402
CZI = CZ_PKG.ZoneInfo
assert type(CZI.__dict__["utcoffset"]).__name__ == "method_descriptor"
from test.support import import_helper  # noqa: E402
PZ_PKG = import_helper.import_fresh_module("zoneinfo", blocked=["_zoneinfo"])
PZI = PZ_PKG.ZoneInfo
assert PZI is not CZI and type(PZI.__dict__["utcoffset"]).__name__ == "function"
TZPATH_MODS = {id(m): m for m in (sys.modules.get("zoneinfo._tzpath"), PZ_PKG._tzpath,
                                  CZ_PKG._tzpath) if m is not None}.values()

EPOCH = dtm.datetime(1970, 1, 1)
MIN_TS = int((dtm.datetime(1, 1, 1) - EPOCH).total_seconds())
MAX_TS = int((dtm.datetime(9999, 12, 31, 23, 59, 59) - EPOCH).total_seconds())


class Sub(dtm.datetime):
    pass


# ---- TZ strings -------------------------------------------------------------

def gen_abbr(rng):
    r = rng.random()
    if r < 0.7:
        return "".join(rng.choice("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz")
                       for _ in range(rng.choice([1, 2, 3, 3, 3, 4, 5])))
    if r < 0.98:
        return "<" + "".join(rng.choice("ABCXYZ0123456789+-") for _ in range(rng.choice([1, 2, 3, 3, 5]))) + ">"
    return rng.choice(["<>", "<", "A<B>", "<A", "", "1AB"])


def gen_hms(rng, signed, hmax):
    s = ""
    if signed and rng.random() < 0.5:
        s += rng.choice("+-")
    edge = rng.random() < 0.15
    if edge:
        h = rng.choice([24, 25, 99, 100, 166, 167, 168, 999, 1000])
    else:
        h = rng.randint(0, hmax)
    s += rng.choice([str(h), str(h).zfill(2), str(h).zfill(3)]) if h < 1000 else str(h)
    if rng.random() < 0.5:
        s += ":" + (rng.choice(["60", "99", "5", "123"]) if edge and rng.random() < 0.5
                    else rng.choice(["00", "30", "45", "59", "15"]))
        if rng.random() < 0.4:
            s += ":" + (rng.choice(["99", "1", "600"]) if edge and rng.random() < 0.5
                        else rng.choice(["00", "15", "59", "30"]))
    return s


def gen_rule(rng):
    r = rng.random()
    if r < 0.55:
        edge = rng.random() < 0.1
        m = rng.choice([0, 13, 99]) if edge else rng.choice([1, 2, 3, 10, 11, 12, rng.randint(1, 12)])
        w = rng.choice([0, 6, 9]) if edge and rng.random() < 0.5 else rng.choice([1, 2, 3, 4, 5, 5])
        d = rng.choice([7, 8]) if edge and rng.random() < 0.5 else rng.choice([0, 1, 6, 0, rng.randint(0, 6)])
        s = f"M{m}.{w}.{d}"
        if rng.random() < 0.05:
            s = rng.choice([f"M{m}.{w}", f"M{m}{w}.{d}", f"M0{m}.{w}.{d}", f"M{m}.{w}.{d}0", "M", f"M{m}:{w}.{d}"])
    elif r < 0.8:
        s = "J" + str(rng.choice([0, 366, 1000]) if rng.random() < 0.08 else rng.choice([1, 59, 60, 61, 100, 365, rng.randint(1, 365)]))
    else:
        s = str(rng.choice([366, 999, 1000]) if rng.random() < 0.08 else rng.choice([0, 1, 58, 59, 60, 100, 200, 364, 365, rng.randint(0, 365)]))
    if rng.random() < 0.5:
        s += "/" + gen_hms(rng, True, 167 if rng.random() < 0.3 else 26)
    return s


def gen_tzstr(rng):
    r = rng.random()
    s = gen_abbr(rng)
    if r < 0.03:
        return s
    s += gen_hms(rng, True, 24)
    if r < 0.25:
        return s
    s += gen_abbr(rng)
    if rng.random() < 0.6:
        s += gen_hms(rng, True, 24)
    if rng.random() < 0.95:
        s += "," + gen_rule(rng)
        if rng.random() < 0.95:
            s += "," + gen_rule(rng)
    return s


def mutate(rng, b):
    b = bytearray(b)
    for _ in range(rng.choice([1, 1, 2])):
        k = rng.random()
        pos = rng.randint(0, len(b))
        if k < 0.25 and b:
            del b[min(pos, len(b) - 1)]
        elif k < 0.45:
            b[pos:pos] = bytes([0])
        elif k < 0.6:
            b[pos:pos] = bytes([rng.choice([0xff, 0xc3, 0xe2, 0x80])]) + (bytes([0xa9]) if rng.random() < 0.5 else b"")
        else:
            b[pos:pos] = rng.choice([b",", b"/", b":", b"<", b">", b"+", b"-", b"5", b"A", b" ", b"\n", b".", b"J", b"M"])
    return bytes(b)


def gen_footer(rng):
    s = gen_tzstr(rng).encode()
    if rng.random() < 0.15:
        s = mutate(rng, s)
    if rng.random() < 0.05:
        s = b""
    return s


# ---- TZif files -------------------------------------------------------------

def gen_time(rng):
    r = rng.random()
    if r < 0.85:
        return rng.randint(-2**31, 2**32)
    if r < 0.95:
        return rng.randint(MIN_TS - 10**6, MAX_TS + 10**6)
    return rng.choice([2**63 - 1, -2**63, 2**63 - 3600, -2**63 + 1800, 2**59, -2**59])


def gen_offset(rng):
    r = rng.random()
    if r < 0.85:
        return rng.choice([0, 3600, -3600, 7200, -18000, -14400, 19800, 1800, 3600 * 14, -3600 * 12,
                           rng.randint(-86400, 86400)])
    if r < 0.95:
        return rng.choice([-86400, 86400, 86399, -86399, 100000])
    return rng.choice([2**31 - 1, -2**31, 2**30])


def pack_block(rng, version, trans, idx, types, abbrs, leapcnt, isstd, isut, tsize, counts):
    timecnt, typecnt, charcnt = counts
    h = b"TZif" + version + bytes(15) + struct.pack(">6l", isut, isstd, leapcnt, timecnt, typecnt, charcnt)
    fmt = ">q" if tsize == 8 else ">l"
    body = b""
    for t in trans:
        body += struct.pack(fmt, t) if tsize == 8 else struct.pack(fmt, max(-2**31, min(2**31 - 1, t)))
    body += bytes(i & 0xff for i in idx)
    for (u, d, a) in types:
        body += struct.pack(">lBB", u, d & 0xff, a & 0xff)
    body += abbrs
    body += bytes(rng.randint(0, 255) for _ in range(leapcnt * (tsize + 4) + isstd + isut))
    return h + body


def gen_tzif(rng):
    version = rng.choice([b"2", b"2", b"3", b"4", b"\x00", b"1", b"0", b"9", bytes([rng.randint(0, 255)])])
    ntypes = rng.choice([1, 1, 2, 2, 3, 4, 6, 0])
    names = []
    abbrs = b""
    for _ in range(max(ntypes, 1)):
        n = rng.choice(["LMT", "EST", "EDT", "CET", "CEST", "UTC", "AB", "X", "+05", "-0330"])
        if rng.random() < 0.03:
            n = rng.choice(["\xe9T", "€X"])
        names.append(len(abbrs))
        abbrs += n.encode()
        abbrs += b"\x00"
    if rng.random() < 0.05:
        abbrs = abbrs[:-1]
    if rng.random() < 0.03:
        abbrs += b"\xff\x00"
        names.append(len(abbrs) - 2)
    types = []
    for i in range(ntypes):
        isdst = rng.choice([0, 0, 1, 1]) if rng.random() < 0.95 else rng.choice([2, 255, 128, 3])
        a = rng.choice(names) if rng.random() < 0.95 else rng.choice([len(abbrs), len(abbrs) + 3, 255, 128, 1])
        types.append((gen_offset(rng), isdst, a))
    ntrans = rng.choice([0, 0, 1, 1, 2, 3, 5, 8, 12])
    if ntypes == 0 and rng.random() < 0.8:
        ntrans = 0
    base = rng.randint(-2**31, 2**31)
    trans = sorted(base + rng.randint(-10**8, 10**8) * rng.choice([1, 1, 3]) for _ in range(ntrans))
    if rng.random() < 0.1 and trans:
        trans[rng.randrange(len(trans))] = gen_time(rng)
    if rng.random() < 0.05:
        rng.shuffle(trans)
    idx = [rng.randrange(max(ntypes, 1)) for _ in trans]
    if rng.random() < 0.03 and idx:
        idx[rng.randrange(len(idx))] = rng.choice([ntypes, 255])
    leapcnt = rng.choice([0, 0, 0, 1, 2])
    isstd = rng.choice([0, ntypes])
    isut = rng.choice([0, ntypes])
    counts = [len(trans), ntypes, len(abbrs)]
    if rng.random() < 0.06:
        k = rng.randrange(3)
        counts[k] = rng.choice([counts[k] + 1, counts[k] - 1, 0, -1, -2**31, 2**31 - 1, counts[k] + 6])
    v2 = version not in (b"\x00", b"1")
    if v2:
        if rng.random() < 0.5:
            v1 = pack_block(rng, version, trans, idx, types, abbrs, leapcnt, isstd, isut, 4, counts)
        else:
            v1 = b"TZif" + version + bytes(15) + struct.pack(">6l", 0, 0, 0, 0, 0, 0)
        if rng.random() < 0.02:
            v1 = v1[:rng.randint(0, len(v1))]
        data = v1 + pack_block(rng, version, trans, idx, types, abbrs, leapcnt, isstd, isut, 8, counts)
        footer = gen_footer(rng)
        r = rng.random()
        if r < 0.9:
            data += b"\n" + footer + b"\n"
        elif r < 0.94:
            data += b"\n" + footer
        elif r < 0.97:
            data += footer + b"\n"
        else:
            data += b"\n"
    else:
        data = pack_block(rng, version, trans, idx, types, abbrs, leapcnt, isstd, isut, 4, counts)
    if rng.random() < 0.04:
        data = data[:rng.randint(0, len(data))]
    return data, trans


def gen_footer_only(rng):
    """A v2 file with no transitions, one type, and a generated footer: mostly the TZ parser."""
    version = rng.choice([b"2", b"3", b"4"])
    hdr0 = b"TZif" + version + bytes(15) + struct.pack(">6l", 0, 0, 0, 0, 0, 0)
    ntypes = rng.choice([0, 1])
    hdr = b"TZif" + version + bytes(15) + struct.pack(">6l", 0, 0, 0, 0, ntypes, 4 * ntypes)
    body = struct.pack(">lBB", 0, 0, 0) + b"UTC\x00" if ntypes else b""
    return hdr0 + hdr + body + b"\n" + gen_footer(rng) + b"\n", []


def ts_to_fields(t):
    t = max(MIN_TS, min(MAX_TS, t))
    d = EPOCH + dtm.timedelta(seconds=t)
    return [d.year, d.month, d.day, d.hour, d.minute, d.second]


def gen_queries(rng, trans):
    qs, us = [], []
    for _ in range(rng.choice([4, 6, 8])):
        r = rng.random()
        if r < 0.45 and trans:
            t = rng.choice(trans) + rng.choice([-86400, -3601, -3600, -1, 0, 1, 1800, 3599, 3600, 7200, 86400])
        elif r < 0.8:
            y = rng.choice([1970, 2000, 2021, 2024, 2037, 2100, 1900, rng.randint(1971, 2200)])
            mo = rng.choice([1, 3, 3, 10, 10, 11, 12, rng.randint(1, 12)])
            d = rng.randint(1, 28)
            t = int((dtm.datetime(y, mo, d) - EPOCH).total_seconds()) + rng.randint(-2, 26) * 3600 + rng.choice([0, 1, -1, 1800])
        else:
            t = rng.randint(MIN_TS, MAX_TS) if rng.random() < 0.5 else rng.choice([MIN_TS, MAX_TS, MIN_TS + 3600, MAX_TS - 86400])
        f = ts_to_fields(t)
        sub = 1 if rng.random() < 0.15 else 0
        qs.append(f + [rng.choice([0, 1]), sub])
        if rng.random() < 0.7:
            us.append(f + [0, sub])
    return qs, us


def gen_case(rng):
    if rng.random() < 0.25:
        return gen_inst(rng)
    if rng.random() < 0.35:
        return gen_tz(rng)
    r = rng.random()
    if r < 0.3:
        data, _ = gen_tzif(rng) if rng.random() < 0.7 else gen_footer_only(rng)
        return {"mod": "datetime", "fn": "zi_data", "data": list(data)}
    if r < 0.9:
        data, trans = gen_tzif(rng) if rng.random() < 0.6 else gen_footer_only(rng)
        qs, us = gen_queries(rng, trans)
        return {"mod": "datetime", "fn": rng.choice(["zi_c", "zi_py"]), "data": list(data), "q": qs, "u": us}
    if rng.random() < 0.5:
        return gen_cerr(rng)
    ops = []
    for _ in range(rng.randint(1, 30)):
        k = rng.random()
        if k < 0.85:
            ops.append(["get", rng.randrange(14)])
        elif k < 0.9:
            ops.append(["clear"])
        else:
            ops.append(["keys", [rng.randrange(14) for _ in range(rng.randint(0, 3))]])
    return {"mod": "datetime", "fn": rng.choice(["zi_cache_c", "zi_cache_py"]), "ops": ops,
            "loads": LOADABLE}


def gen_cerr(rng):
    nkeys = 10
    # hold: the harness keeps every instance it gets referenced; otherwise it drops them after
    # each call, so the strong cache alone holds the cached zones and a C eject inside
    # clear_cache can collect one (its weak entry goes before the next pop)
    hold = rng.random() < 0.5
    kinds = [rng.choice([0, 0, 0, 1, 2, 3]) if rng.random() < 0.6 else 0 for _ in range(nkeys)]
    # separate str objects with equal text compare equal
    texts = [i if rng.random() < 0.6 else rng.randrange(nkeys) for i in range(nkeys)]
    sub = rng.random() < 0.4
    ops = []
    for _ in range(rng.randint(1, 25)):
        r = rng.random()
        if r < 0.7:
            ops.append(["get", rng.randrange(nkeys)])
        elif r < 0.77:
            ops.append(["clear"])
        elif r < 0.95 or not sub:
            ops.append(["keys", [rng.randrange(nkeys) for _ in range(rng.randint(0, 4))],
                        rng.random() < 0.3])
        else:
            ops.append(["del"])
    return {"mod": "datetime", "fn": rng.choice(["zi_cerr_c", "zi_cerr_py"]), "ops": ops,
            "kinds": kinds, "texts": texts, "loads": LOADABLE, "sub": sub, "hold": hold}


# ---- running CPython --------------------------------------------------------

def td_s(td):
    return None if td is None else td.days * 86400 + td.seconds


def enc_name(n):
    return None if n is None else list(n.encode("utf-8"))


def enc_exc(e):
    return {"exc": type(e).__name__, "msg": str(e)}


def lookup(z, arg):
    try:
        return {"ok": [td_s(z.utcoffset(arg)), td_s(z.dst(arg)), enc_name(z.tzname(arg))]}
    except Exception as e:
        return enc_exc(e)


def mkdt(q, tz=None):
    cls = Sub if q[7] else dtm.datetime
    return cls(*q[:6], fold=q[6], tzinfo=tz)


def run_zone(case, Z):
    try:
        z = Z.from_file(io.BytesIO(bytes(case["data"])))
    except Exception as e:
        return enc_exc(e)
    out = {"none": lookup(z, None), "q": [lookup(z, mkdt(q)) for q in case["q"]], "u": []}
    for q in case["u"]:
        dt = mkdt(q, z)
        try:
            r = z.fromutc(dt)
            off = r.replace(tzinfo=None) - dt.replace(tzinfo=None)
            out["u"].append({"ok": [td_s(off), bool(r.fold)]})
        except Exception as e:
            out["u"].append(enc_exc(e))
    return {"ok": out}


TMP = tempfile.mkdtemp(prefix="zi_diff_")
LOADABLE = list(range(8))
for k in LOADABLE:
    hdr = b"TZif2" + bytes(15) + struct.pack(">6l", 0, 0, 0, 0, 1, 4)
    blob = hdr + struct.pack(">lBB", 3600 * k, 0, 0) + b"ABC\x00"
    with open(os.path.join(TMP, f"k{k}"), "wb") as f:
        f.write(blob + blob + b"\nABC-%d\n" % k)
for m in TZPATH_MODS:
    m.reset_tzpath([TMP])


def run_cache(case, Z):
    Z.clear_cache()
    raised, refs = [], {}
    for op in case["ops"]:
        if op[0] == "get":
            try:
                inst = Z(f"k{op[1]}")
                refs.setdefault(op[1], []).append(weakref.ref(inst))
                del inst
                raised.append(False)
            except Exception:
                raised.append(True)
        elif op[0] == "clear":
            Z.clear_cache()
            raised.append(False)
        else:
            Z.clear_cache(only_keys=[f"k{k}" for k in op[1]])
            raised.append(False)
    # no gc.collect(): zones hold no cycles, so refcounting frees them at once
    if Z is PZI:
        keys = [int(k[1:]) for k in reversed(Z._strong_cache)]
    else:
        keys = sorted(k for k, rs in refs.items() if any(r() is not None for r in rs))
    Z.clear_cache()
    return {"ok": [keys, raised]}


class RaiseKey(str):
    def __eq__(self, other):
        raise RuntimeError("eq")
    __hash__ = str.__hash__


class SameHashKey(RaiseKey):
    def __hash__(self):
        return 0


class NoHashKey(str):
    __hash__ = None


def run_cerr(case, Z):
    Z.clear_cache()
    keys = [(str, RaiseKey, SameHashKey, NoHashKey)[kd]("".join(["k", str(t)]))
            for kd, t in zip(case["kinds"], case["texts"])]
    assert len({id(k) for k in keys}) == len(keys)
    index = {id(k): i for i, k in enumerate(keys)}
    if case["sub"]:
        class Sub(Z):
            pass
        cls = Sub
    else:
        cls = Z
    seen = []  # weakrefs, numbered by first appearance
    held = []

    def canon(inst):
        for n, r in enumerate(seen):
            if r() is inst:
                return n
        seen.append(weakref.ref(inst))
        return len(seen) - 1

    outs = []
    for op in case["ops"]:
        try:
            if op[0] == "get":
                inst = cls(keys[op[1]])
                if case["hold"]:
                    held.append(inst)
                outs.append({"ok": [index[id(inst.key)], canon(inst)]})
                del inst
            elif op[0] == "clear":
                cls.clear_cache()
                outs.append({"ok": None})
            elif op[0] == "keys":
                def it(ks=[keys[k] for k in op[1]], err=op[2]):
                    yield from ks
                    if err:
                        raise ValueError("it")
                cls.clear_cache(only_keys=it())
                outs.append({"ok": None})
            else:
                del cls._weak_cache
                outs.append({"ok": None})
        except Exception as e:
            outs.append({"exc": type(e).__name__})
    strong = None
    if Z is PZI:
        strong = [[index[id(k)], canon(v)] for k, v in cls._strong_cache.items()]
    alive = sorted({n for n, r in enumerate(seen) if r() is not None})
    try:
        cls.clear_cache()
    except AttributeError:  # C subclass after del Sub._weak_cache
        pass
    Z.clear_cache()
    return {"ok": [outs, alive, strong]}


# ---- _tzpath and load_tzdata (fn "zi_tz_*") ----------------------------------
#
# Private copies of zoneinfo/_tzpath.py and zoneinfo/_common.py, so changing their globals
# (TZPATH, sysconfig) leaves the zoneinfo package the other cases use alone. The environment is
# real where it can be (a temporary directory tree for TZPATH, os.environ for PYTHONTZPATH) and
# patched callbacks otherwise (importlib.resources.files, sysconfig, warnings.warn).

import importlib.resources  # noqa: E402
import importlib.util  # noqa: E402
import shutil  # noqa: E402
import zoneinfo._tzpath as _ZT_ORIG  # noqa: E402


def _load_copy(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


ZT = _load_copy("zi_tz_tzpath_copy", _ZT_ORIG.__file__)
ZC = _load_copy("zi_tz_common_copy", ZCOMMON.__file__)
TZ_TMP = tempfile.mkdtemp(prefix="zi_tz_")
__import__("atexit").register(shutil.rmtree, TZ_TMP, True)


def tocps(s):
    return [ord(c) for c in s]


def fromcps(l):
    return "".join(map(chr, l))


class MyImp(ImportError):
    pass


class MyFNF(FileNotFoundError):
    pass


class MyIsDir(IsADirectoryError):
    pass


EXC_CLASSES = {c.__name__: c for c in (ModuleNotFoundError, ImportError, FileNotFoundError,
                                       PermissionError, IsADirectoryError, ValueError, RuntimeError,
                                       TypeError, KeyError, MyImp, MyFNF, MyIsDir)}


def make_exc(spec):
    c, m = spec["c"], fromcps(spec["m"])
    if c == "UnicodeEncodeError":
        return UnicodeEncodeError(m, "x", 0, 1, "r")
    if c == "UnicodeDecodeError":
        return UnicodeDecodeError(m, b"x", 0, 1, "r")
    return EXC_CLASSES[c](m)


def gen_exc(rng, pool=None):
    c = rng.choice(pool or ["ModuleNotFoundError", "ImportError", "FileNotFoundError", "MyFNF",
                            "MyImp", "PermissionError", "ValueError", "RuntimeError",
                            "UnicodeEncodeError", "UnicodeDecodeError", "IsADirectoryError",
                            "MyIsDir", "KeyError"])
    m = c.lower() if c.startswith("Unicode") else rng.choice(["boom", "", "xé", "n\x00"])
    return {"c": c, "m": tocps(m)}


def enc_exc_tz(e):
    a = e.args[0] if e.args and isinstance(e.args[0], str) else ""
    return ["exc", type(e).__name__, tocps(a)]


SEGS = ["a", "b", "..", ".", "", "_", "...", "a.b", "\\", "\x00", "\ud800", "\udc80", "é",
        "UTC", "Europe", "London", "posixrules", "localtime", "right", "posix", " ", "a b"]


def gen_key(rng):
    r = rng.random()
    if r < 0.05:
        return rng.choice(["", ".", "..", "/", "//", "a" * rng.choice([255, 256, 4097, 5000]),
                           "_/", "../_", "_/..", "a/../b", "./a", "a/.", "a/", "a//b"])
    k = "/".join(rng.choice(SEGS) for _ in range(rng.randint(1, 4)))
    if rng.random() < 0.1:
        k = "/" + k
    if rng.random() < 0.1:
        k = k + "/"
    return k


def gen_path_str(rng):
    r = rng.random()
    if r < 0.5:
        return "/" + "/".join(rng.choice(["usr", "share", "zoneinfo", "a", "", ".", ".."])
                              for _ in range(rng.randint(0, 3)))
    if r < 0.8:
        return "/".join(rng.choice(["usr", "zoneinfo", "a", "", ".", ".."])
                        for _ in range(rng.randint(1, 3)))
    return rng.choice(["", "/", "//x", "rel", "\ud800", "\udc80/x", "/\x00", " /a", "~/x"])


# ---- temporary trees

NAMES = [b"a", b"b", b"_", b"...", b"a.b", b"\\", b"\xc3\xa9", b"\x80", b"UTC", b"Europe",
         b"London", b"posixrules", b"localtime", b"right", b"posix", b"zones", b" ", b"a b"]
DATA = [b"TZif2" + bytes(20), b"TZif", b"TZi", b"", b"XXXXXXXX", b"tzif", b"TZif\x00"]


def gen_tree(rng):
    nodes = []
    paths = [()]  # directories, as tuples of byte names
    for _ in range(rng.randint(0, 14)):
        parent = rng.choice(paths)
        name = rng.choice(NAMES)
        p = parent + (name,)
        if any(n["p"] == p for n in nodes):
            continue
        r = rng.random()
        if r < 0.35 and len(p) < 4:
            nodes.append({"p": p, "k": "d"})
            paths.append(p)
        elif r < 0.85:
            nodes.append({"p": p, "k": "f", "data": rng.choice(DATA)})
        else:
            nodes.append({"p": p, "k": "l", "t": None})
    return nodes


def build_tree(rng, nodes):
    base = tempfile.mkdtemp(prefix="t", dir=TZ_TMP).encode()
    for n in nodes:
        full = base + b"/" + b"/".join(n["p"])
        if n["k"] == "d":
            os.mkdir(full)
    for n in nodes:
        full = base + b"/" + b"/".join(n["p"])
        if n["k"] == "f":
            with open(full, "wb") as f:
                f.write(n["data"])
    for n in nodes:
        if n["k"] == "l":
            r = rng.random()
            others = [m for m in nodes if m is not n]
            if r < 0.6 and others:
                t = base + b"/" + b"/".join(rng.choice(others)["p"])
            elif r < 0.75:
                t = b"../" * (len(n["p"]) - 1) + (b"/".join(rng.choice(others)["p"]) if others else b"x")
            elif r < 0.9:
                t = base + b"/nonexistent"
            else:
                t = base + b"/" + b"/".join(n["p"])  # a loop
            n["t"] = t
            os.symlink(t, base + b"/" + b"/".join(n["p"]))
    desc = {"base": list(base),
            "nodes": [{"p": [list(c) for c in n["p"]], "k": n["k"],
                       **({"data": list(n["data"])} if n["k"] == "f" else {}),
                       **({"t": list(n["t"])} if n["k"] == "l" else {})} for n in nodes]}
    return base, desc


def gen_roots(rng, base, nodes):
    b = os.fsdecode(base)
    roots = []
    for _ in range(rng.randint(0, 4)):
        r = rng.random()
        if r < 0.35 or not nodes:
            roots.append(b + rng.choice(["", "/", "//", "/."]))
        elif r < 0.8:
            n = rng.choice(nodes)
            roots.append(b + "/" + "/".join(os.fsdecode(c) for c in n["p"]) + rng.choice(["", "", "/"]))
        else:
            roots.append(b + rng.choice(["/nope", "/a/../a", "/./a", "/\x00", "/\ud800"]))
    return roots


# ---- case generation

def gen_tz(rng):
    r = rng.random()
    if r < 0.2:
        k = gen_key(rng)
        if rng.random() < 0.1:
            return {"mod": "datetime", "fn": "zi_tz_validate", "isb": True,
                    "key": list(os.fsencode(k.replace("\ud800", "x")))}
        return {"mod": "datetime", "fn": "zi_tz_validate", "isb": False, "key": tocps(k)}
    if r < 0.27:
        return {"mod": "datetime", "fn": "zi_tz_msg",
                "paths": [tocps(gen_path_str(rng)) for _ in range(rng.randint(0, 4))]}
    if r < 0.37:
        ev = None if rng.random() < 0.1 else ":".join(gen_path_str(rng) for _ in range(rng.randint(1, 4)))
        if ev is not None and rng.random() < 0.1:
            ev = ""
        return {"mod": "datetime", "fn": "zi_tz_parse", "ev": None if ev is None else tocps(ev),
                "sl": rng.choice([0, 1, 4, 5, -1, 2**63, rng.randint(-10, 10)]),
                "mode": rng.choice(["always", "error"])}
    if r < 0.55:
        return gen_reset(rng)
    if r < 0.72:
        nodes = gen_tree(rng)
        k = gen_key(rng)
        if nodes and rng.random() < 0.6:
            k = "/".join(os.fsdecode(c) for c in rng.choice(nodes)["p"])
        return {"mod": "datetime", "fn": "zi_tz_find", "isb": False, "key": tocps(k),
                **tree_case(rng, nodes)}
    if r < 0.88:
        nodes = gen_tree(rng)
        td = {k: (gen_exc(rng) if rng.random() < 0.12 else None)
              for k in ("files", "joinpath", "open", "iterend", "close")}
        if rng.random() < 0.3:
            td["files"] = gen_exc(rng, ["ModuleNotFoundError"])
        lines = [rng.choice(["UTC", " UTC ", "", "  ", "\t\n", "Europe/London\n", "posixrules",
                             "localtime\n", "　a　", "\x85b", "\x1cc\x1f", "a b",
                             "\ud800", "UTC\r"]) for _ in range(rng.randint(0, 6))]
        td["lines"] = [tocps(l) for l in lines]
        return {"mod": "datetime", "fn": "zi_tz_avail", "tzdata": td, **tree_case(rng, nodes)}
    return gen_load(rng)


def gen_rules(rng, kind):
    rules = []
    for _ in range(rng.randint(0, 3)):
        sub = rng.choice(["", "a", "b", ".", "zoneinfo.a", "UTC", "\ud800", "x"])
        if kind == "isdir" and rng.random() < 0.6:
            v = rng.random() < 0.5
        else:
            v = gen_exc(rng)
        rules.append([tocps(sub), v])
    return rules


def gen_load(rng):
    return {"mod": "datetime", "fn": "zi_tz_load", "key": tocps(gen_key(rng)),
            "files": gen_rules(rng, "files"), "joinpath": gen_rules(rng, "joinpath"),
            "isdir": gen_rules(rng, "isdir"), "open": gen_rules(rng, "open")}


def gen_item(rng):
    r = rng.random()
    if r < 0.45:
        return {"k": "s", "v": tocps(gen_path_str(rng))}
    if r < 0.55:
        return {"k": "b", "v": list(os.fsencode(gen_path_str(rng).replace("\ud800", "x")))}
    if r < 0.65:
        return {"k": "o", "cls": rng.choice(["int", "NoneType", "float"])}
    rr = rng.choice(["s", "s", "b", "bad", "raise"])
    it = {"k": "p", "cls": "PL", "r": rr}
    if rr == "s":
        it["v"] = tocps(gen_path_str(rng))
    elif rr == "b":
        it["v"] = list(os.fsencode(gen_path_str(rng).replace("\ud800", "x")))
    elif rr == "bad":
        it["ty"] = "int"
    else:
        it["e"] = gen_exc(rng)
    return it


def gen_reset(rng):
    fn = rng.choice(["zi_tz_reset", "zi_tz_reset_pub"])
    r = rng.random()
    if r < 0.3:
        to = {"k": "none"}
    elif r < 0.4:
        kind = rng.choice(["str", "bytes", "badrepr"])
        to = {"k": "sb", "kind": kind, "v": tocps(gen_path_str(rng).replace("\ud800", "x"))}
    elif r < 0.45:
        to = {"k": "noiter", "kind": rng.choice(["int", "iterraise"])}
    else:
        to = {"k": "iter", "items": [gen_item(rng) for _ in range(rng.randint(0, 4))],
              "box": rng.choice(["list", "tuple", "gen"]),
              "stop": gen_exc(rng) if rng.random() < 0.15 else None}
        if to["box"] != "gen":
            to["stop"] = None
    environ = None
    if rng.random() < 0.6:
        environ = ":".join(gen_path_str(rng).replace("\x00", "").replace("\ud800", "\udcff")
                           for _ in range(rng.randint(1, 3)))
        if rng.random() < 0.1:
            environ = ""
    cverr = gen_exc(rng) if rng.random() < 0.1 else None
    cv = None if rng.random() < 0.2 else ":".join(gen_path_str(rng) for _ in range(rng.randint(1, 3)))
    case = {"mod": "datetime", "fn": fn, "to": to, "mode": rng.choice(["always", "error"]),
            "environ": None if environ is None else tocps(environ), "cverr": cverr,
            "cv": None if cv is None else tocps(cv), "sl": rng.choice([4, 5, 0, -3, 2**64])}
    describe_to(case["to"])
    return case


class BadRepr(str):
    def __repr__(self):
        raise RuntimeError("repr")


class IterRaise:
    def __iter__(self):
        raise RuntimeError("iter")


class PL:
    def __init__(self, it):
        self.it = it

    def __fspath__(self):
        it = self.it
        if it["r"] == "s":
            return fromcps(it["v"])
        if it["r"] == "b":
            return bytes(it["v"])
        if it["r"] == "bad":
            return 5
        raise make_exc(it["e"])


def to_object(to):
    k = to["k"]
    if k == "none":
        return None
    if k == "sb":
        v = fromcps(to["v"])
        return {"str": v, "bytes": os.fsencode(v), "badrepr": BadRepr(v)}[to["kind"]]
    if k == "noiter":
        return 5 if to["kind"] == "int" else IterRaise()

    def item(it):
        if it["k"] == "s":
            return fromcps(it["v"])
        if it["k"] == "b":
            return bytes(it["v"])
        if it["k"] == "o":
            return {"int": 7, "NoneType": None, "float": 1.5}[it["cls"]]
        return PL(it)
    items = [item(it) for it in to["items"]]
    if to["box"] == "list":
        return items
    if to["box"] == "tuple":
        return tuple(items)

    def gen():
        yield from items
        if to["stop"]:
            raise make_exc(to["stop"])
    return gen()


def describe_to(to):
    """What the environment model needs to know of `to`: str(type(to)), and what repr and
    iter do (computed by running them, as the callbacks they are)."""
    if to["k"] == "sb":
        o = to_object(to)
        to["ty"] = tocps(str(type(o)))
        try:
            to["repr"], to["re"] = tocps(repr(o)), None
        except Exception as e:
            to["repr"], to["re"] = [], {"c": type(e).__name__, "m": tocps(e.args[0])}
    elif to["k"] == "noiter":
        try:
            iter(to_object(to))
        except Exception as e:
            to["e"] = {"c": type(e).__name__, "m": tocps(e.args[0])}


# ---- running

class FakeSys:
    def __init__(self, case):
        self.case = case

    def get_config_var(self, name):
        assert name == "TZPATH"
        if self.case["cverr"]:
            raise make_exc(self.case["cverr"])
        return None if self.case["cv"] is None else fromcps(self.case["cv"])


def with_warn(mode, f):
    import warnings as W
    calls = []
    orig = W.warn

    def fake(msg, category=None, stacklevel=1, **kw):
        calls.append([tocps(msg), category.__name__, stacklevel])
        if mode == "error":
            raise category(msg)
    W.warn = fake
    try:
        try:
            r = ["ok", f()]
        except Exception as e:
            r = enc_exc_tz(e)
    finally:
        W.warn = orig
    return r, calls


def tree_case(rng, nodes):
    """The tree is built when the case is generated (the Lean model runs first) and removed
    after CPython has run the case."""
    base, desc = build_tree(rng, nodes)
    roots = gen_roots(rng, base, nodes)
    return {"tree": desc, "tzpath": [tocps(p) for p in roots], "base": list(base)}


def run_tz(case):
    fn = case["fn"]
    if fn == "zi_tz_validate":
        key = bytes(case["key"]) if case["isb"] else fromcps(case["key"])
        try:
            ZT._validate_tzfile_path(key)
            return {"ok": ["ok", None]}
        except Exception as e:
            return {"ok": enc_exc_tz(e)}
    if fn == "zi_tz_msg":
        return {"ok": ["ok", tocps(ZT._get_invalid_paths_message([fromcps(p) for p in case["paths"]]))]}
    if fn == "zi_tz_parse":
        ev = None if case["ev"] is None else fromcps(case["ev"])
        r, calls = with_warn(case["mode"], lambda: [tocps(p) for p in ZT._parse_python_tzpath(ev, case["sl"])])
        return {"ok": [r, calls]}
    if fn in ("zi_tz_reset", "zi_tz_reset_pub"):
        to = to_object(case["to"])
        old_env = os.environ.get("PYTHONTZPATH")
        old_sys = ZT.sysconfig
        if case["environ"] is None:
            os.environ.pop("PYTHONTZPATH", None)
        else:
            os.environ["PYTHONTZPATH"] = fromcps(case["environ"])
        ZT.sysconfig = FakeSys(case)
        ZT.TZPATH = ("/sentinel",)
        try:
            if fn == "zi_tz_reset":
                r, calls = with_warn(case["mode"], lambda: ZT._reset_tzpath(to, case["sl"]))
            else:
                r, calls = with_warn(case["mode"], lambda: ZT.reset_tzpath(to))
        finally:
            ZT.sysconfig = old_sys
            if old_env is None:
                os.environ.pop("PYTHONTZPATH", None)
            else:
                os.environ["PYTHONTZPATH"] = old_env
        if r[0] == "ok":
            r = ["ok", [tocps(p) for p in ZT.TZPATH]]
        return {"ok": [r, calls, [tocps(p) for p in ZT.TZPATH]]}
    if fn in ("zi_tz_find", "zi_tz_avail"):
        base = bytes(case["base"])
        try:
            ZT.TZPATH = tuple(fromcps(p) for p in case["tzpath"])
            if fn == "zi_tz_find":
                try:
                    r = ZT.find_tzfile(fromcps(case["key"]))
                    return {"ok": ["ok", None if r is None else tocps(r)]}
                except Exception as e:
                    return {"ok": enc_exc_tz(e)}
            return run_avail(case)
        finally:
            shutil.rmtree(base)
    return run_load(case)


def run_avail(case):
    td = case["tzdata"]

    class F:
        def __enter__(self):
            return self

        def __exit__(self, *a):
            self.close()
            return False

        def __iter__(self):
            for l in td["lines"]:
                yield fromcps(l)
            if td["iterend"]:
                raise make_exc(td["iterend"])

        def close(self):
            if td["close"]:
                raise make_exc(td["close"])

    class Z:
        def open(self, mode, encoding=None):
            assert mode == "r" and encoding == "utf-8"
            if td["open"]:
                raise make_exc(td["open"])
            return F()

    class T:
        def joinpath(self, name):
            assert name == "zones"
            if td["joinpath"]:
                raise make_exc(td["joinpath"])
            return Z()

    def files(name):
        assert name == "tzdata"
        if td["files"]:
            raise make_exc(td["files"])
        return T()
    orig = importlib.resources.files
    importlib.resources.files = files
    try:
        r = ZT.available_timezones()
        return {"ok": ["ok", sorted(tocps(z) for z in r)]}
    except Exception as e:
        return {"ok": enc_exc_tz(e)}
    finally:
        importlib.resources.files = orig


def first_rule(rules, s):
    for sub, v in rules:
        if fromcps(sub) in s:
            return v
    return None


def run_load(case):
    class H:
        def __init__(self, n):
            self.n = n

    class P:
        def __init__(self, pkg, res):
            self.pkg, self.res = pkg, res

        def is_dir(self):
            v = first_rule(case["isdir"], self.res)
            if isinstance(v, bool):
                return v
            if v:
                raise make_exc(v)
            return False

        def open(self, mode):
            assert mode == "rb"
            v = first_rule(case["open"], self.res)
            if v:
                raise make_exc(v)
            return H(len(self.res))

    class T:
        def __init__(self, pkg):
            self.pkg = pkg

        def joinpath(self, res):
            v = first_rule(case["joinpath"], res)
            if v:
                raise make_exc(v)
            return P(self.pkg, res)

    def files(pkg):
        v = first_rule(case["files"], pkg)
        if v:
            raise make_exc(v)
        return T(pkg)
    orig = importlib.resources.files
    importlib.resources.files = files
    try:
        h = ZC.load_tzdata(fromcps(case["key"]))
        return {"ok": ["ok", h.n]}
    except Exception as e:
        return {"ok": enc_exc_tz(e)}
    finally:
        importlib.resources.files = orig


# ---- ZoneInfo class (fn "zi_inst_*") ----------------------------------------
# repr/str of zones of generated subclasses (any __name__/__qualname__, __module__ a str,
# another object or absent) with str, int, None and str-subclass keys; __reduce__ of cached,
# uncached and file zones; _unpickle with bool/int/str/None/list/custom from_cache objects (with
# DeprecationWarning ignored or raised); from_file with a file whose repr shows its position or
# raises, over good and bad data; _load_timedelta identity over call sequences; the module
# __getattr__ and __dir__; _ttinfo.__repr__; the weakref callbacks of zoneinfo_dealloc.
K0_BLOB = open(os.path.join(TMP, "k0"), "rb").read()
PZ_GLOBALS = PZI.utcoffset.__globals__
NAME_CH = ["a", "Z", "_", "0", " ", ".", "'", '"', "\\", "é", "€", "\U0001f600", "\t", "<", ">"]
KEY_CH = NAME_CH + ["\n", "\x00", "\x7f", "\ud800", "\udfff", "\x85", " "]


def rstr(rng, chars, lo=0, hi=6):
    return "".join(rng.choice(chars) for _ in range(rng.randint(lo, hi)))


def gen_inst(rng):
    kind = rng.choice(["rs", "rs", "red", "unp", "unp", "ff", "td", "getattr", "dir", "tt", "dl",
                       "str", "str"])
    fn = "zi_inst_" + kind
    if kind == "str":
        return gen_str_case(rng)
    if kind == "rs":
        m = rng.random()
        mod = (None if m < 0.2 else ["o"] if m < 0.3 else
               ["s", tocps(rng.choice(["builtins", "__main__", "zoneinfo", "m.n", "", rstr(rng, NAME_CH)]))])
        k = rng.random()
        key = (["n"] if k < 0.3 else ["i", rng.choice([0, -1, 5, 2 ** 64, -(2 ** 70)])] if k < 0.45 else
               ["f", tocps(rstr(rng, KEY_CH))] if k < 0.6 else ["s", tocps(rstr(rng, KEY_CH))])
        return {"mod": "datetime", "fn": fn,
                "cls": {"name": tocps(rstr(rng, NAME_CH, 0, 5)), "qual": tocps(rstr(rng, NAME_CH, 0, 7)),
                        "mod": mod},
                "key": key, "frepr": tocps(rstr(rng, KEY_CH))}
    if kind == "red":
        return {"mod": "datetime", "fn": fn, "src": rng.choice(["cache", "nocache", "file"]),
                "key": rng.randrange(8)}
    if kind == "unp":
        r = rng.random()
        if r < 0.2:
            v = ["b", rng.random() < 0.5]
        elif r < 0.55:
            v = ["i", rng.choice([0, 1, -1, 2, 127, 128, -128, -129, 255, 256, 257, 512, 2 ** 31,
                                  2 ** 63, 2 ** 64, -(2 ** 64), 2 ** 64 + 1, 10 ** 30])]
        elif r < 0.65:
            v = ["s", tocps(rng.choice(["", "yes", "0"]))]
        elif r < 0.7:
            v = ["n"]
        elif r < 0.8:
            v = ["l", rng.choice([0, 1, 3])]
        else:
            v = ["x", rng.choice([True, False, None]), rng.choice(["no", None, 0, 1, 256, -1])]
        return {"mod": "datetime", "fn": fn, "v": v, "werr": rng.random() < 0.3}
    if kind == "ff":
        return {"mod": "datetime", "fn": fn, "rerr": rng.random() < 0.25, "lerr": rng.random() < 0.25,
                "len": len(K0_BLOB)}
    if kind == "td":
        pool = [0, 1, -1, 3600, -3600, 86399, 86400, -86400, 10 ** 15, -(10 ** 15), 2 ** 63]
        n = rng.choice([5, 50, 600, 1300])
        width = rng.choice([20, 600, 2000])
        seq = [rng.choice(pool) if rng.random() < 0.1 else rng.randrange(-width, width) for _ in range(n)]
        return {"mod": "datetime", "fn": fn, "seq": seq}
    if kind == "getattr":
        names = [rng.choice(["TZPATH", "tzpath", "TZPATH ", "nope", "find_tzfile", "ZoneInfo",
                             rstr(rng, KEY_CH)]) for _ in range(rng.randint(1, 4))]
        return {"mod": "datetime", "fn": fn, "names": [tocps(s) for s in names],
                "tz": [tocps(p) for p in CZ_PKG._tzpath.TZPATH]}
    if kind == "dir":
        base = list(vars(CZ_PKG))
        extras = []
        for _ in range(rng.randint(0, 5)):
            e = rng.choice(["TZPATH", "a", "Z", "_x", "zz", "é", "\U0001f600", "\ud800", "B" + rstr(rng, KEY_CH)])
            if e not in base and e not in extras:
                extras.append(e)
        return {"mod": "datetime", "fn": fn, "extras": [tocps(e) for e in extras],
                "globals": [tocps(g) for g in base + extras]}
    if kind == "tt":
        def secs():
            return rng.choice([0, 1, -1, 3600, -18000, 86399, 86400, -86401, 10 ** 6, 10 ** 14,
                               -(10 ** 14), rng.randrange(-400000, 400000)])
        return {"mod": "datetime", "fn": fn, "u": secs(), "d": secs(), "n": tocps(rstr(rng, KEY_CH))}
    return {"mod": "datetime", "fn": fn, "cbs": [rng.choice("bce") for _ in range(rng.randint(0, 6))]}


STR_MODS = ["m", "__main__", "builtins", "a.b"]
INT_POOL = [0, 1, -1, 5, -7, 2 ** 63, -(2 ** 64), 2 ** 70, 10 ** 4299, -(10 ** 4299),
            10 ** 4300 - 1, 10 ** 4300, -(10 ** 4300), 10 ** 5000]


def gen_ret(rng, own_ty, exc_ok=True, none_call=False):
    """An outcome of a __str__/__format__ the generated class defines: ["s", text],
    ["sub", text] (a str subclass instance), ["x", kind, ty] (a non-str object), ["e", cls, text],
    or ["nc"] (__format__ = None)."""
    r = rng.random()
    if r < 0.35:
        return ["s", tocps(rstr(rng, KEY_CH))]
    if r < 0.5:
        return ["sub", tocps(rstr(rng, KEY_CH))]
    if r < 0.75:
        k = rng.choice(["int", "none", "self", "list", "bytes"])
        ty = {"int": "int", "none": "NoneType", "self": own_ty, "list": "list", "bytes": "bytes"}[k]
        return ["x", k, tocps(ty)]
    if none_call and r < 0.82:
        return ["nc"]
    return ["e", rng.choice(["ValueError", "KeyError", "RuntimeError"]), tocps(rstr(rng, KEY_CH))]


def gen_str_case(rng):
    """ZoneInfo.__str__ of the pure-Python class over key objects."""
    k = rng.random()
    if k < 0.1:
        key = ["n"]
    elif k < 0.25:
        key = ["s", tocps(rstr(rng, KEY_CH))]
    elif k < 0.4:
        key = ["i", hex(rng.choice(INT_POOL + [rng.randrange(-10 ** 30, 10 ** 30)]))]
    else:
        name = rng.choice(["K", "Key", "k_1", "\u00e9"])
        mod = rng.choice(STR_MODS)
        ty = name if mod in ("builtins", "__main__") else mod + "." + name
        fmt = rng.choice(["object", "vs", "call", "call"])
        base = ("o" if fmt == "object" else rng.choice(["s", "i"]) if fmt == "vs"
                else rng.choice(["o", "s", "i"]))
        val = (rstr(rng, KEY_CH) if base == "s" else rng.choice([0, -3, 12345, 2 ** 64])
               if base == "i" else None)
        own_str = base == "o" or rng.random() < 0.6
        key = ["o", {"name": tocps(name), "mod": tocps(mod), "ty": tocps(ty), "base": base,
                     "val": tocps(val) if base == "s" else val,
                     "fmt": ["call", gen_ret(rng, ty, none_call=True)] if fmt == "call" else [fmt],
                     "str": gen_ret(rng, ty) if own_str else None}]
    nocache = key[0] == "o" and key[1]["base"] == "s" and rng.random() < 0.2
    if nocache:
        key[1]["val"] = tocps("k0")
    return {"mod": "datetime", "fn": "zi_inst_str", "key": key, "nocache": nocache,
            "frepr": tocps(rstr(rng, KEY_CH))}


class SSub(str):
    pass


def make_ret(spec, me):
    t = spec[0]
    if t == "s":
        return fromcps(spec[1])
    if t == "sub":
        return SSub(fromcps(spec[1]))
    if t == "x":
        return {"int": 7, "none": None, "self": me, "list": [], "bytes": b"b"}[spec[1]]
    raise {"ValueError": ValueError, "KeyError": KeyError,
           "RuntimeError": RuntimeError}[spec[1]](fromcps(spec[2]))


def make_key_obj(spec):
    if spec[0] == "n":
        return None
    if spec[0] == "s":
        return fromcps(spec[1])
    if spec[0] == "i":
        return int(spec[1], 16)
    d = spec[1]
    base = {"o": object, "s": str, "i": int}[d["base"]]
    ns = {"__module__": fromcps(d["mod"])}
    if d["str"] is not None:
        sspec = d["str"]
        ns["__str__"] = lambda self: make_ret(sspec, self)
    if d["fmt"][0] == "call":
        fspec = d["fmt"][1]
        if fspec[0] == "nc":
            ns["__format__"] = None
        else:
            ns["__format__"] = lambda self, spec: make_ret(fspec, self)
    cls = type(fromcps(d["name"]), (base,), ns)
    if d["base"] == "o":
        return cls()
    return cls(fromcps(d["val"]) if d["base"] == "s" else d["val"])


def res(f):
    try:
        return ["ok", f()]
    except Exception as e:
        return enc_exc_tz(e)


class SF(str):
    def __format__(self, spec):
        return "FMT"


def make_key(spec):
    k = spec[0]
    return (None if k == "n" else spec[1] if k == "i" else SF(fromcps(spec[1])) if k == "f"
            else fromcps(spec[1]))


def make_cls(Z, spec):
    name = fromcps(spec["name"])
    if spec["mod"] is None:
        g = {"Z": Z, "n": name}
        exec("L = type(n, (Z,), {})", g)  # globals without __name__: no __module__
        L = g["L"]
        assert "__module__" not in L.__dict__
    else:
        mod = fromcps(spec["mod"][1]) if spec["mod"][0] == "s" else 7
        L = type(name, (Z,), {"__module__": mod})
    L.__qualname__ = fromcps(spec["qual"])
    return L


def make_fc(spec):
    k = spec[0]
    if k in ("b", "i"):
        return spec[1]
    if k == "s":
        return fromcps(spec[1])
    if k == "n":
        return None
    if k == "l":
        return [0] * spec[1]
    t, ix = spec[1], spec[2]
    ns = {}

    def b(self):
        if t is None:
            raise ValueError("bool")
        return t
    ns["__bool__"] = b
    if ix != "no":
        def i(self):
            if ix is None:
                raise ValueError("index")
            return ix
        ns["__index__"] = i
    return type("X", (), ns)()


def run_inst(case):
    fn = case["fn"]
    if fn == "zi_inst_rs":
        out = {}
        frepr = fromcps(case["frepr"])

        class FR(io.BytesIO):
            def __repr__(self):
                return frepr
        for tag, Z in (("c", CZI), ("p", PZI)):
            L = make_cls(Z, case["cls"])
            z = L.from_file(FR(K0_BLOB), key=make_key(case["key"]))
            out["r" + tag] = res(lambda: tocps(repr(z)))
            out["s" + tag] = res(lambda: tocps(str(z)))
        return {"ok": out}
    if fn == "zi_inst_str":
        frepr = fromcps(case["frepr"])

        class FR(io.BytesIO):
            def __repr__(self):
                return frepr
        k = make_key_obj(case["key"])
        z = PZI.no_cache(k) if case["nocache"] else PZI.from_file(FR(K0_BLOB), key=k)
        assert z._key is k
        return {"ok": res(lambda: tocps(str(z)))}
    if fn == "zi_inst_red":
        out = {}
        key = f"k{case['key']}"
        for tag, Z in (("c", CZI), ("p", PZI)):
            src = case["src"]
            z = (Z(key) if src == "cache" else Z.no_cache(key) if src == "nocache"
                 else Z.from_file(io.BytesIO(K0_BLOB), key=key))

            def red():
                r = z.__reduce__()
                return [tocps(r[0].__name__), tocps(r[1][0]), [type(r[1][1]).__name__, r[1][1]]]
            out[tag] = res(red)
        return {"ok": out}
    if fn == "zi_inst_unp":
        out = {}
        for tag, Z in (("c", CZI), ("p", PZI)):
            v = make_fc(case["v"])

            def unp():
                with warnings.catch_warnings():
                    warnings.simplefilter("error" if case["werr"] else "ignore")
                    r = Z._unpickle("k0", v)
                return "cache" if r is Z("k0") else "nocache"
            out[tag] = res(unp)
        return {"ok": out}
    if fn == "zi_inst_ff":
        rerr = case["rerr"]
        data = b"XXXX" + bytes(40) if case["lerr"] else K0_BLOB

        class FP(io.BytesIO):
            def __repr__(self):
                if rerr:
                    raise KeyError("r")
                return f"F@{self.tell()}"
        out = {}
        for tag, Z in (("c", CZI), ("p", PZI)):
            out[tag] = res(lambda: tocps(repr(Z.from_file(FP(data)))))
        return {"ok": out}
    if fn == "zi_inst_td":
        f = PZ_GLOBALS["_load_timedelta"]
        f.cache_clear()
        objs, out = [], []
        for x in case["seq"]:
            try:
                r = f(x)
            except Exception as e:
                objs.append(None)
                out.append(enc_exc_tz(e))
                continue
            objs.append(r)
            idx = next(j for j, o in enumerate(objs) if o is r)
            out.append(["ok", [idx, tocps(str(r))]])
        return {"ok": out}
    if fn == "zi_inst_getattr":
        return {"ok": [res(lambda: [tocps(p) for p in CZ_PKG.__getattr__(fromcps(n))])
                       for n in case["names"]]}
    if fn == "zi_inst_dir":
        extras = [fromcps(e) for e in case["extras"]]
        for e in extras:
            setattr(CZ_PKG, e, 1)
        try:
            r = CZ_PKG.__dir__()
        finally:
            for e in extras:
                delattr(CZ_PKG, e)
        return {"ok": [tocps(s) for s in r]}
    if fn == "zi_inst_tt":
        PT = PZ_GLOBALS["_ttinfo"]
        return {"ok": res(lambda: tocps(repr(PT(dtm.timedelta(seconds=case["u"]),
                                                  dtm.timedelta(seconds=case["d"]),
                                                  fromcps(case["n"])))))}
    # zi_inst_dl
    log, errs = [], []

    class KD(str):
        def __del__(self):
            log.append(1000)

    def cb(i, raise_):
        def g(r):
            log.append(i)
            if raise_:
                raise ValueError("cb")
        return g
    old = sys.unraisablehook
    sys.unraisablehook = lambda u: errs.append(type(u.exc_value).__name__)
    try:
        z = CZI.no_cache(KD("k0"))
        refs = [weakref.ref(z) if k == "b" else weakref.ref(z, cb(i, k == "e"))
                for i, k in enumerate(case["cbs"])]
        del z
    finally:
        sys.unraisablehook = old
    del refs
    return {"ok": [log, errs]}


def run_python(case):
    fn = case["fn"]
    if fn.startswith("zi_inst_"):
        return run_inst(case)
    if fn.startswith("zi_tz_"):
        return run_tz(case)
    if fn == "zi_data":
        def f():
            ti, tu, uo, dst, ab, tz = ZCOMMON.load_data(io.BytesIO(bytes(case["data"])))
            return [list(ti), list(tu), list(uo), list(dst), [list(a.encode()) for a in ab],
                    None if tz is None else list(tz)]
        return common.py_result(f)
    if fn in ("zi_c", "zi_py"):
        return run_zone(case, CZI if fn == "zi_c" else PZI)
    if fn in ("zi_cerr_c", "zi_cerr_py"):
        return run_cerr(case, CZI if fn == "zi_cerr_c" else PZI)
    return run_cache(case, CZI if fn == "zi_cache_c" else PZI)


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
