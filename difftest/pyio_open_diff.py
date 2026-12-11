"""Differential test: _pyio.open against the Lean model (lean/PyLean/PyIO/Open.lean).

Usage: python3 difftest/pyio_open_diff.py [--cases N] [--seed S]

FileIO, the three buffered classes and TextIOWrapper are swapped in _pyio's namespace for
recording stand-ins that answer or raise as the case says; `warnings.warn` and the `sys`
that _pyio reads (for text_encoding's flags) are swapped likewise. The case compares
open's answer or exception and every call it made, in order. Exits non-zero on any
mismatch. See difftest/common.py.
"""

import builtins
import types
import warnings

import _pyio

import common

LOG = []
CASE = [None]


def step(key):
    s = CASE[0]["env"][key]
    if s is not None:
        raise getattr(builtins, s[0])(s[1])


def op(path, flags):
    raise AssertionError("FakeRaw never calls the opener")


# closefd and opener: objects open passes to FileIO unread, named by their repr
OBJS = {"True": True, "False": False, "0": 0, "1": 1, "'x'": "x", "None": None, "op": op}


def tok(v):
    return "op" if v is op else repr(v)


def enc_file(f):
    if isinstance(f, bytes):
        return ["bytes", list(f)]
    return ["str", f] if isinstance(f, str) else ["int", f]


class FakeRaw:
    def __init__(self, file, mode, closefd, opener=None):
        LOG.append(["fileio", enc_file(file), mode, tok(closefd), tok(opener)])
        step("rawInit")
        self._blksize = CASE[0]["env"]["blksize"]

    def _isatty_open_only(self):
        LOG.append(["isatty"])
        s = CASE[0]["env"]["isatty"]
        if isinstance(s, list):
            raise getattr(builtins, s[0])(s[1])
        return s

    def close(self):
        LOG.append(["close", "FileIO"])
        step("close")


def fake_buffered(name):
    class B:
        def __init__(self, raw, size):
            LOG.append(["buffer", name, size])
            step("bufInit")

        def close(self):
            LOG.append(["close", name])
            step("close")
    B.__name__ = name
    return B


class FakeText:
    def __init__(self, buffer, encoding, errors, newline, line_buffering):
        LOG.append(["text", encoding, errors, newline, line_buffering])
        step("textInit")

    def __setattr__(self, k, v):
        LOG.append(["setMode"])
        step("setMode")

    def close(self):
        LOG.append(["close", "TextIOWrapper"])
        step("close")


class PathLike:
    def __init__(self, r):
        self.r = r

    def __fspath__(self):
        LOG.append(["fspath"])
        r = self.r
        if "str" in r:
            return r["str"]
        if "bytes" in r:
            return bytes(r["bytes"])
        if "bad" in r:
            return 1.5
        raise getattr(builtins, r["raise"])(r["msg"])


def simple_repr(m):
    return all(32 <= ord(ch) <= 126 and ch not in "'\\" for ch in m)


def norm(e, c):
    cls, msg = type(e).__name__, str(e)
    if cls == "TypeError":
        for p in ("invalid file", "invalid mode", "invalid buffering", "invalid encoding",
                  "invalid errors"):
            if msg.startswith(p + ":"):
                msg = "~" + p
        if msg.startswith("expected str, bytes or os.PathLike object"):
            msg = "~expected str, bytes or os.PathLike object"
        elif "__fspath__() to return str or bytes" in msg:
            msg = "~expected __fspath__() to return str or bytes"
    elif cls == "ValueError" and msg.startswith("invalid mode:") and not simple_repr(c["args"]["mode"]):
        msg = "~invalid mode"
    elif cls == "ValueError" and msg.startswith("unknown mode:"):
        msg = "~unknown mode"
    return {"exc": cls, "msg": msg}


def file_arg(f):
    if "int" in f:
        return f["int"]
    if "str" in f:
        return f["str"]
    if "bytes" in f:
        return bytes(f["bytes"])
    if "path" in f:
        return PathLike(f["path"])
    return 2.5 if f["other"] == "float" else None


def opt_str(v):
    return 7 if isinstance(v, dict) else v


def run_python(c):
    CASE[0] = c
    LOG.clear()
    a, env = c["args"], c["env"]
    names = ["FileIO", "BufferedRandom", "BufferedWriter", "BufferedReader", "TextIOWrapper", "sys"]
    saved = {n: getattr(_pyio, n) for n in names}
    real_warn = warnings.warn

    def warn(message, category, stacklevel=1):
        # every argument is logged: the exact message, the category and the stacklevel
        LOG.append(["warn", message, category.__name__, stacklevel])
        if message == "_pyio.open_code() may not be using hooks":
            step("codeWarn")
        elif category is EncodingWarning:
            step("encWarn")
        else:
            step("warn")

    _pyio.FileIO = FakeRaw
    for n in ("BufferedRandom", "BufferedWriter", "BufferedReader"):
        setattr(_pyio, n, fake_buffered(n))
    _pyio.TextIOWrapper = FakeText
    _pyio.sys = types.SimpleNamespace(flags=types.SimpleNamespace(
        utf8_mode=int(env["utf8"]), warn_default_encoding=int(env["warnFlag"])))
    warnings.warn = warn
    try:
        mode = a["mode"] if a["mode"] is not None else 5
        buffering = a["buffering"] if a["buffering"] is not None else 1.0
        newline = a["newline"]
        try:
            if c["fn"] == "opencode_py":
                r = _pyio._open_code_with_warning(file_arg(a["file"]))
            else:
                r = _pyio.open(file_arg(a["file"]), mode, buffering, opt_str(a["encoding"]),
                               opt_str(a["errors"]), newline, OBJS[a["closefd"]], OBJS[a["opener"]])
            if isinstance(r, FakeRaw):
                res = ["raw"]
            elif isinstance(r, FakeText):
                t = [x for x in LOG if x[0] == "text"][-1]
                b = [x for x in LOG if x[0] == "buffer"][-1]
                res = ["text", b[1], b[2], t[4], t[1]]
            else:
                b = [x for x in LOG if x[0] == "buffer"][-1]
                res = ["buffered", b[1], b[2]]
            out = {"ok": res}
        except Exception as e:
            out = norm(e, c)
    finally:
        for n, v in saved.items():
            setattr(_pyio, n, v)
        warnings.warn = real_warn
    return {"ok": {"r": out, "log": list(LOG)}}


EXCS = ["ValueError", "OSError", "LookupError"]


def maybe_raise(rng, p):
    return [rng.choice(EXCS), "boom"] if rng.random() < p else None


def gen_case(rng):
    r = rng.random()
    if r < 0.5:
        file = {"str": rng.choice(["f", "a.txt", ""])}
    elif r < 0.6:
        file = {"int": rng.choice([0, 3, -1])}
    elif r < 0.7:
        file = {"bytes": [102]}
    elif r < 0.9:
        file = {"path": rng.choice([{"str": "p"}, {"bytes": [112]}, {"bad": "float"},
                                    {"raise": rng.choice(EXCS), "msg": "fs"}])}
    else:
        file = {"other": rng.choice(["float", "NoneType"])}
    if rng.random() < 0.05:
        mode = None
    elif rng.random() < 0.6:
        mode = rng.choice(["r", "w", "a", "x", "rb", "wb", "ab", "xb", "r+", "w+b", "rt", "wt",
                           "r+b", "a+", "b", "t", "", "rw", "rr", "U", "rU", "tb", "br+", "+",
                           "r'", "r\\", "wé"])
    else:
        mode = "".join(rng.choice("axrwb+tU") for _ in range(rng.randrange(0, 4)))
    buffering = None if rng.random() < 0.04 else rng.choice([-1, -1, -5, 0, 0, 1, 1, 2, 8, 4096])
    enc = rng.choice([None, None, None, "utf-8", "latin-1", {"other": 1}])
    err = rng.choice([None, None, None, "strict", {"other": 1}])
    env = {"utf8": rng.random() < 0.5, "warnFlag": rng.random() < 0.3,
           "warn": maybe_raise(rng, 0.2), "rawInit": maybe_raise(rng, 0.1),
           "isatty": rng.choice([True, False, False, ["OSError", "tty"]]),
           "blksize": rng.choice([0, -1, 1, 4096, 131072, 200000, 8388608, 9000000, 2**40]),
           "bufInit": maybe_raise(rng, 0.15), "textInit": maybe_raise(rng, 0.15),
           "setMode": maybe_raise(rng, 0.1), "close": maybe_raise(rng, 0.3),
           "codeWarn": maybe_raise(rng, 0.2), "encWarn": maybe_raise(rng, 0.2)}
    nl = rng.choice([None] * 6 + ["\n", "", "\r\n"])
    fn = "opencode_py" if rng.random() < 0.15 else "open_py"
    return {"mod": "pyio", "fn": fn,
            "args": {"file": file, "mode": mode, "buffering": buffering, "encoding": enc,
                     "errors": err, "newline": nl, "closefd": rng.choice(["True", "True", "False", "0", "1", "'x'"]),
                     "opener": rng.choice(["None", "None", "op"])},
            "env": env}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=20000)
