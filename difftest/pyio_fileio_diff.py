"""Differential test: _pyio.FileIO against the Lean model (lean/PyLean/PyIO/FileIO.lean).

Usage: python3 difftest/pyio_fileio_diff.py [--cases N] [--seed S]

`_pyio.os` is swapped for a recording stand-in whose functions answer or raise as the
case says (the O_* constants, `strerror` and the rest are the real ones), and
`warnings.warn` for a recording stand-in. The object is built with `FileIO.__new__` and
its attributes set from the case (`_stat_atopen` and `name` may be absent), then one
method runs. The case compares its answer or exception, every call it made with its
arguments, and every attribute afterwards. The opener and `warnings.warn` may change
attributes of the object while they run (re-entry). Exits non-zero on any mismatch.
"""

import builtins
import errno
import os as real_os
import stat
import types
import warnings

import _pyio

import common

LOG = []
CASE = [None]
OBJ = [None]
# the `file` object given to __init__ and the buffer given to readinto, to check that the
# body passes these very objects on
FILE = [None]
BUF = [None]

EXC_SPECS = [
    ("OSError", (errno.EIO, "io")), ("OSError", (errno.ESPIPE, "Illegal seek")),
    ("BlockingIOError", (errno.EAGAIN, "again")), ("FileNotFoundError", (errno.ENOENT, "nf")),
    ("PermissionError", (errno.EACCES, "perm")), ("ValueError", ("bad",)),
    ("OverflowError", ("big",)), ("TypeError", ("type",)), ("KeyError", ("k",)),
]


def mk_exc(spec):
    cls, args = spec
    return getattr(builtins, cls)(*args)


def exc_json(spec):
    e = mk_exc(spec)
    if isinstance(e, BlockingIOError):
        kind = ["blocking", e.errno]
    elif isinstance(e, OSError):
        kind = ["os", e.errno]
    else:
        kind = ["other"]
    return {"cls": type(e).__name__, "msg": str(e), "kind": kind}


def answer(key, conv=lambda v: v):
    a = CASE[0]["env"][key]
    if isinstance(a, dict) and "raise" in a:
        raise mk_exc(a["raise"])
    return conv(a)


def arg_enc(v):
    return ["int", v] if type(v) is int else ["obj", repr(v)]


class FakeStat:
    def __init__(self, d):
        self.st_mode = (stat.S_IFDIR if d["isDir"] else stat.S_IFCHR if d["isChr"] else stat.S_IFREG) | 0o644
        self.st_size = d["size"]
        self.st_blksize = d["blksize"]


def patch(p):
    o = OBJ[0]
    for k, v in p.items():
        if k == "closed":
            o._IOBase__closed = v
        else:
            setattr(o, "_" + k, v)


def f_open(file, flags, mode=0o777):
    LOG.append(["osopen", arg_enc(file), file is FILE[0], flags, mode])
    return answer("osopen")


def f_close(fd):
    LOG.append(["close", fd])
    return answer("close")


def f_fstat(fd):
    LOG.append(["fstat", fd])
    return answer("fstat", FakeStat)


def f_lseek(fd, pos, how):
    LOG.append(["lseek", fd, arg_enc(pos), arg_enc(how)])
    return answer("lseek")


def f_read(fd, n):
    LOG.append(["read", fd, arg_enc(n)])
    return answer("read", bytes)


def f_readinto(fd, buf):
    if CASE[0]["op"]["op"] == "readinto":
        LOG.append(["readintoB", fd, buf is BUF[0], list(buf)])
        a = CASE[0]["env"]["readintoB"]
        st = bytes(a["store"][:len(buf)])
        buf[:len(st)] = st
        if "raise" in a:
            raise mk_exc(a["raise"])
        return a["ans"]
    LOG.append(["readinto", fd, len(buf)])
    script = CASE[0]["env"]["intos"]
    i = sum(1 for x in LOG if x[0] == "readinto") - 1
    if i >= len(script):
        return 0
    a = script[i]
    if isinstance(a, dict):
        raise mk_exc(a["raise"])
    d = bytes(a[:len(buf)])
    buf[:len(d)] = d
    return len(d)


def f_write(fd, b):
    LOG.append(["write", fd, repr(b)])
    return answer("write")


def f_ftruncate(fd, size):
    LOG.append(["ftruncate", fd, arg_enc(size)])
    return answer("ftruncate")


def f_isatty(fd):
    LOG.append(["isatty", fd])
    return answer("isatty")


FAKE_OS = types.SimpleNamespace(**{k: getattr(real_os, k) for k in dir(real_os) if k.startswith("O_")})
FAKE_OS.strerror = real_os.strerror
FAKE_OS.open, FAKE_OS.close, FAKE_OS.fstat, FAKE_OS.lseek = f_open, f_close, f_fstat, f_lseek
FAKE_OS.read, FAKE_OS.readinto, FAKE_OS.write = f_read, f_readinto, f_write
FAKE_OS.ftruncate, FAKE_OS.isatty = f_ftruncate, f_isatty
FAKE_OS.set_inheritable = lambda fd, v: LOG.append(["set_inheritable", fd, v])


def fake_warn(message, category=None, stacklevel=1, source=None):
    if source is not None:
        assert source is OBJ[0]
        LOG.append(["warnSelf", message, category.__name__, stacklevel])
    else:
        LOG.append(["warn", message, category.__name__, stacklevel])
    w = CASE[0]["env"]["warn"]
    patch(w["patch"])
    if w["raise"] is not None:
        raise mk_exc(w["raise"])


def make_opener():
    def opener(file, flags):
        LOG.append(["opener", arg_enc(file), file is FILE[0], flags])
        o = CASE[0]["env"]["opener"]
        patch(o["patch"])
        if o["raise"] is not None:
            raise mk_exc(o["raise"])
        return o["ans"] if o["ans"] is not None else "fd"
    return opener


CLOSEFD = {"True": True, "False": False, "0": 0, "1": 1, "'x'": "x", "None": None}
FILES = {"float": 2.5}


def file_obj(f):
    if f[0] == "float":
        return 2.5
    if f[0] == "int":
        return bool(f[1]) if f[2] else f[1]
    return {"'f'": "f", "b'f'": b"f", "'/d'": "/d"}[f[1]]


def mode_obj(m):
    if m[0] == "str":
        return m[1]
    return {"5": 5, "None": None, "b'r'": b"r"}[m[1]]


def build(st):
    o = _pyio.FileIO.__new__(_pyio.FileIO)
    o._fd = st["fd"]
    for k in ("created", "readable", "writable", "appending", "truncate"):
        setattr(o, "_" + k, st[k])
    o._seekable = st["seekable"]
    o._closefd = CLOSEFD[st["closefd"]]
    if st["stat"] != "missing":
        o._stat_atopen = None if st["stat"] is None else FakeStat(st["stat"])
    if st["name"] is not None:
        o.name = file_obj(st["name"]) if isinstance(st["name"], list) else st["name"]
    o._IOBase__closed = st["closed"]
    return o


def enc_state(o):
    d = o.__dict__
    if "_stat_atopen" not in d:
        sa = "missing"
    elif o._stat_atopen is None:
        sa = None
    else:
        s = o._stat_atopen
        sa = {"isDir": stat.S_ISDIR(s.st_mode), "isChr": stat.S_ISCHR(s.st_mode),
              "size": s.st_size, "blksize": s.st_blksize}
    return {"fd": int(o._fd), "created": o._created, "readable": o._readable,
            "writable": o._writable, "appending": o._appending, "seekable": o._seekable,
            "truncate": o._truncate, "closefd": repr(o._closefd), "stat": sa,
            "name": repr(d["name"]) if "name" in d else None,
            "closed": o._IOBase__closed}


def out_val(v):
    if v is None:
        return ["none"]
    if isinstance(v, bool):
        return ["bool", v]
    if isinstance(v, int):
        return ["int", v]
    if isinstance(v, (bytes, bytearray)):
        return ["bytes", list(v)]
    if isinstance(v, str):
        return ["str", v]
    return ["obj", repr(v)]


def run_python(c):
    CASE[0] = c
    LOG.clear()
    o = build(c["state"])
    OBJ[0] = o
    op = c["op"]
    saved_os, saved_warn = _pyio.os, warnings.warn
    _pyio.os = FAKE_OS
    warnings.warn = fake_warn
    try:
        try:
            k = op["op"]
            if k == "init":
                FILE[0] = file_obj(op["file"])
                o.__init__(FILE[0], mode_obj(op["mode"]), CLOSEFD[op["closefd"]],
                           opener=make_opener() if op["opener"] else None)
                v = None
            elif k == "read":
                sz = op["size"]
                v = o.read(None if sz is None else sz if isinstance(sz, int) else {"-1.5": -1.5, "2.5": 2.5, "'x'": "x"}[sz])
            elif k == "readall":
                v = o.readall()
            elif k == "readinto":
                BUF[0] = bytearray(op["buf"])
                try:
                    v = o.readinto(BUF[0])
                finally:
                    op["bufAfter"] = list(BUF[0])
            elif k == "write":
                v = o.write(b"ab")
            elif k == "seek":
                p = op["pos"]
                pos = 1.5 if p == "float" else p if isinstance(p, int) else "x"
                w = op["whence"]
                v = o.seek(pos, w if isinstance(w, int) else "w")
            elif k == "tell":
                v = o.tell()
            elif k == "truncate":
                sz = op["size"]
                v = o.truncate() if sz is None else o.truncate(sz if isinstance(sz, int) else "x")
            elif k == "close":
                v = o.close()
            elif k == "seekable":
                v = o.seekable()
            elif k == "readable":
                v = o.readable()
            elif k == "writable":
                v = o.writable()
            elif k == "fileno":
                v = o.fileno()
            elif k == "isatty":
                v = o.isatty()
            elif k == "isattyOpenOnly":
                v = o._isatty_open_only()
            elif k == "mode":
                v = o.mode
            elif k == "blksize":
                v = o._blksize
            elif k == "getstate":
                sub = type("".join(map(chr, op["cls"])), (_pyio.FileIO,), {})
                o.__class__ = sub
                try:
                    v = o.__getstate__()
                finally:
                    o.__class__ = _pyio.FileIO
            elif k == "repr":
                v = repr(o)
            elif k == "deallocWarn":
                v = o._dealloc_warn("SRC")
            elif k == "checkReadable":
                v = o._checkReadable()
            elif k == "checkWritable":
                v = o._checkWritable()
            r = ["ok", ["arg", arg_enc(v)] if k == "truncate" else out_val(v)]
        except Exception as e:
            r = ["exc", type(e).__name__, str(e)]
        if k == "readinto":
            r = [r, op["bufAfter"]]
    finally:
        _pyio.os, warnings.warn = saved_os, saved_warn
    state = enc_state(o)
    # the object never owned a real descriptor: mark it closed so that IOBase.__del__
    # does not call the real os.close on its fd
    o._IOBase__closed = True
    return {"ok": {"r": r, "log": list(LOG), "state": state}}


def maybe_exc(rng, p):
    return {"raise": rng.choice(EXC_SPECS)} if rng.random() < p else None


def ans_or_exc(rng, p, v):
    e = maybe_exc(rng, p)
    return e if e is not None else v


def gen_stat(rng):
    # S_ISDIR and S_ISCHR exclude each other
    k = rng.choice(["dir", "chr", "chr", "reg", "reg", "reg"])
    return {"isDir": k == "dir", "isChr": k == "chr",
            "size": rng.choice([0, -1, 5, 100, 65536, 65537, 200000, 300000]),
            "blksize": rng.choice([0, 512, 4096, 131072])}


def gen_patch(rng):
    p = {}
    if rng.random() < 0.3:
        p["readable"] = rng.random() < 0.5
    if rng.random() < 0.3:
        p["appending"] = rng.random() < 0.5
    if rng.random() < 0.15:
        p["closed"] = rng.random() < 0.5
    if rng.random() < 0.2:
        p["fd"] = rng.choice([-1, 9])
    return p


def jexc(e):
    return None if e is None else {"raise": e["raise"], "json": exc_json(e["raise"])}


def gen_case(rng):
    st = {"fd": rng.choice([-1, -1, 3, 0, 7]), "created": rng.random() < 0.2,
          "readable": rng.random() < 0.6, "writable": rng.random() < 0.6,
          "appending": rng.random() < 0.2, "truncate": rng.random() < 0.2,
          "seekable": rng.choice([None, None, True, False]),
          "closefd": rng.choice(["True", "True", "False", "0", "1", "'x'", "None"]),
          "stat": rng.choice(["missing", None, None, "s", "s", "s"]),
          "name": rng.choice([None, None, ["obj", "'f'"], ["int", 3, False]]),
          "closed": rng.random() < 0.2}
    if st["stat"] == "s":
        st["stat"] = gen_stat(rng)
    intos = []
    for _ in range(rng.randrange(0, 5)):
        if rng.random() < 0.15:
            intos.append({"raise": rng.choice(EXC_SPECS)})
        else:
            n = rng.choice([0, 1, 3, 100, 70000, 140000])
            intos.append([rng.randrange(256)] * n if n < 200 else [7] * n)
    env = {"close": ans_or_exc(rng, 0.2, None), "osopen": ans_or_exc(rng, 0.2, rng.choice([5, 0])),
           "fstat": ans_or_exc(rng, 0.15, gen_stat(rng)),
           "lseek": ans_or_exc(rng, 0.3, rng.choice([0, 10, 100000, 400000])),
           "read": ans_or_exc(rng, 0.2, [1, 2]),
           "readintoB": dict({"store": [rng.randrange(256) for _ in range(rng.choice([0, 1, 3, 5, 7]))]},
                             **(maybe_exc(rng, 0.25) or {"ans": rng.choice([0, 3, 5])})),
           "write": ans_or_exc(rng, 0.2, 2), "ftruncate": ans_or_exc(rng, 0.2, None),
           "isatty": ans_or_exc(rng, 0.2, rng.random() < 0.5), "intos": intos,
           "warn": {"patch": gen_patch(rng) if rng.random() < 0.3 else {},
                    "raise": rng.choice(EXC_SPECS) if rng.random() < 0.2 else None},
           "opener": {"patch": gen_patch(rng) if rng.random() < 0.3 else {},
                      "raise": rng.choice(EXC_SPECS) if rng.random() < 0.15 else None,
                      "ans": rng.choice([4, 4, -2, None, True])}}
    k = rng.choice(["init"] * 8 + ["read", "readall", "readall", "readinto", "write", "seek", "tell",
                    "truncate", "close", "close", "seekable", "readable", "writable", "fileno",
                    "isatty", "isattyOpenOnly", "mode", "blksize", "getstate", "repr",
                    "deallocWarn", "checkReadable", "checkWritable"])
    op = {"op": k}
    if k == "init":
        r = rng.random()
        op["file"] = (["float"] if r < 0.05 else
                      ["int", rng.choice([0, 3, -1]), False] if r < 0.3 else
                      ["int", rng.choice([0, 1]), True] if r < 0.4 else
                      ["obj", rng.choice(["'f'", "b'f'", "'/d'"])])
        if rng.random() < 0.08:
            op["mode"] = ["other", rng.choice(["5", "None", "b'r'"])]
        elif rng.random() < 0.7:
            op["mode"] = ["str", rng.choice(["r", "w", "a", "x", "rb", "r+", "w+", "a+", "x+", "rw", "",
                                             "b", "rr", "r++", "+r", "bb r", "q", "U", "ab+", "wb"])]
        else:
            op["mode"] = ["str", "".join(rng.choice("xrwab+t") for _ in range(rng.randrange(0, 4)))]
        op["closefd"] = rng.choice(["True", "True", "False", "0", "1", "'x'"])
        op["opener"] = rng.random() < 0.4
    elif k == "read":
        op["size"] = rng.choice([None, -1, 0, 3, 10, "-1.5", "2.5", "'x'"])
    elif k == "seek":
        op["pos"] = rng.choice([0, 5, -3, "float", "'x'"])
        op["whence"] = rng.choice([0, 1, 2, "'w'"])
    elif k == "truncate":
        op["size"] = rng.choice([None, None, 0, 7, "'x'"])
    elif k == "readinto":
        op["buf"] = [rng.randrange(256) for _ in range(rng.choice([0, 2, 5]))]
    elif k == "getstate":
        op["cls"] = [ord(c) for c in rng.choice(["FileIO", "a'b", 'a"b', "a'\"b", "a\\b", "\u00e9t\u00e9",
                                                 "x\ty", "\x7f", "\u0378", "\U0001f600",
                                                 "C\u3000", "\xa0", "", "'"])]
    # the exceptions' str() and hierarchy, for the model
    for key in ("close", "osopen", "fstat", "lseek", "read", "readintoB", "write", "ftruncate", "isatty"):
        v = env[key]
        if isinstance(v, dict) and "raise" in v:
            v["json"] = exc_json(v["raise"])
    for i, v in enumerate(intos):
        if isinstance(v, dict):
            v["json"] = exc_json(v["raise"])
    for key in ("warn", "opener"):
        if env[key]["raise"] is not None:
            env[key]["json"] = exc_json(env[key]["raise"])
    if k == "read" and isinstance(op["size"], str):
        s = op["size"]
        op["sizeObj"] = {"-1.5": {"lt": True}, "2.5": {"lt": False},
                         "'x'": {"exc": exc_json(("TypeError", ("'<' not supported between instances of 'str' and 'int'",)))}}[s]
    return {"mod": "pyio", "fn": "fileio", "state": st, "env": env, "op": op}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
