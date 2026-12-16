"""Differential test: the C io.StringIO with its representation (lean/PyLean/PyIO/StringState.lean)
vs. the running CPython.

Usage: python3 difftest/pyio_sstate_diff.py [--cases N] [--seed S]

A case is `cls.__new__(cls)` (cls is io.StringIO, or a subclass that overrides nothing
when "exact" is false) followed by operations, `__init__` among them, so uninitialized
objects, re-initialization, closed objects and every newline mode are exercised; the
accumulating and realized states are reached by appending writes, seeks and reads.
Every operation's value or exception (class and message) is compared. The model's
allocator never fails, so positions are kept small or at least 2**62 - 8 (where
`resize_buffer` overflows without allocating). Exits non-zero on any mismatch.

The `readline` argument is None, an int, an object with no `__index__` (TypeError from
`_Py_convert_optional_to_ssize_t`), or an `Idx` whose `__index__` first acts on the
stream being read (init, read, write, seek, close; each in try/except Exception), then
returns an int, raises ValueError('boom'), or returns a non-int.
"""

import io
import sys

import common

M = sys.maxsize
BIG = [M, M - 1, M + 1, -M, -M - 1, 2**62, 2**62 + 1, 2**62 - 1, 2**62 - 2, 2**62 - 3, 2**63,
       -2**63, 2**63 - 2, 2**64, -2**64, 2**128, M - 2, M - 3]
CHARS = [ord(c) for c in "ab\n\n\n\r\r\r\x00é€😀 "] + [0xD800, 0xDC00, 0x0B, 0x0C, 0x1C, 0x85, 0x2028]
NEWLINES = [None, [], [10], [13], [13, 10]] * 8 + [
    [120], [10, 0], [0], [13, 0], [13, 10, 0], [0, 10], [10, 13], [0xD800], [233], [13, 10, 120], [10, 10]]


class Sub(io.StringIO):
    pass


class Plain:
    pass


class Unsafe(BaseException):
    """A write that would allocate a huge buffer; not caught by `except Exception`."""


NOINDEX = {"float": 2.5, "str": "1", "list": [1], "bytes": b"", "complex": 1j, "Plain": Plain()}
NONINT = {"str": "x", "float": 1.0, "NoneType": None}


class Idx:
    def __init__(self, f, hook, ret):
        self.f, self.hook, self.ret = f, hook, ret

    def __index__(self):
        for h in self.hook:
            try:
                apply(self.f, h)
            except Exception:
                pass
        r = self.ret
        if r == "raise":
            raise ValueError("boom")
        if isinstance(r, dict):
            return NONINT[r["nonint"]]
        return r


def small_int(rng, n=8):
    return rng.choice([0, 0, 1, 1, 2, 3, -1, -1, -2, rng.randint(-3, n + 3), rng.randint(0, n + 3)])


def an_int(rng, n=8):
    return rng.choice(BIG) if rng.random() < 0.15 else small_int(rng, n)


def opt_int(rng, n=8):
    return None if rng.random() < 0.25 else an_int(rng, n)


def gen_text(rng, maxn=6):
    r = rng.random()
    if r < 0.1:
        # a newline split across writes, or a lone \r / \n at either end
        return rng.choice([[13], [10], [13, 10], [97, 13], [10, 97], [13, 13], [10, 13]])
    if r < 0.13:
        return [rng.choice(CHARS) for _ in range(rng.randint(40, 300))]
    return [rng.choice(CHARS) for _ in range(rng.randint(0, maxn))]


def gen_init(rng):
    nl = rng.choice(NEWLINES) if rng.random() < 0.97 else [rng.choice(CHARS)]
    v = None if rng.random() < 0.15 else gen_text(rng, rng.choice([0, 0, 3, 8, 16]))
    return {"op": "init", "v": v, "nl": nl}


def gen_hook_op(rng):
    k = rng.choice(["init", "read", "write", "write", "seek", "seek", "close"])
    if k == "init":
        return gen_init(rng)
    if k == "read":
        return {"op": k, "n": opt_int(rng)}
    if k == "write":
        return {"op": k, "b": gen_text(rng)}
    if k == "seek":
        return {"op": k, "pos": rng.choice([0, 0, small_int(rng), an_int(rng)])}
    return {"op": k}


def gen_size(rng, n=8):
    r = rng.random()
    if r < 0.65:
        return opt_int(rng, n)
    if r < 0.75:
        return {"noindex": rng.choice(sorted(NOINDEX))}
    hook = [gen_hook_op(rng) for _ in range(rng.choice([0, 0, 1, 1, 1, 2, 3]))]
    q = rng.random()
    if q < 0.65:
        ret = an_int(rng, n)
    elif q < 0.85:
        ret = "raise"
    else:
        ret = {"nonint": rng.choice(sorted(NONINT))}
    return {"index": {"hook": hook, "ret": ret}}


def gen_case(rng):
    ops = []
    if rng.random() < 0.9:
        ops.append(gen_init(rng))
    n = 8
    for _ in range(rng.randint(1, 20)):
        k = rng.choice(["read", "read", "readline", "readline", "readline", "write", "write", "write", "write",
                        "seek", "seek", "tell", "truncate", "getvalue", "getvalue", "next", "next",
                        "newlines", "close", "closed", "line_buffering", "init"])
        if k == "readline":
            ops.append({"op": k, "n": gen_size(rng, n)})
        elif k in ("read", "truncate"):
            ops.append({"op": k, "n": opt_int(rng, n)})
        elif k == "write":
            ops.append({"op": k, "b": gen_text(rng)})
        elif k == "seek":
            whence = rng.choice([0, 0, 0, 0, 1, 1, 2, 2, 2, 3, -1, 2**31, -2**31 - 1])
            pos = rng.choice([0, 0, 0, an_int(rng, n), small_int(rng, n), n + 3])
            ops.append({"op": k, "pos": pos, "whence": whence})
        elif k == "close":
            if rng.random() < 0.6:
                continue
            ops.append({"op": k})
        elif k == "init":
            if rng.random() < 0.6:
                continue
            ops.append(gen_init(rng))
        else:
            ops.append({"op": k})
    ops += [{"op": "getvalue"}, {"op": "tell"}, {"op": "newlines"}, {"op": "closed"},
            {"op": "line_buffering"}]
    return {"mod": "pyio", "fn": "sstate_c", "exact": rng.random() < 0.75, "ops": ops}


def enc(v):
    if v is None or isinstance(v, (bool, int)):
        return v
    if isinstance(v, str):
        return {"s": [ord(ch) for ch in v]}
    if isinstance(v, (list, tuple)):
        return [enc(x) for x in v]
    raise TypeError(type(v))


def norm(e, op):
    """Messages embedding formatted objects become the model's `~` text: the model
    renders `repr(newline)` only for code points below 0x7F."""
    cls, msg = type(e).__name__, str(e)
    if cls == "UnicodeEncodeError":
        msg = "~utf-8 encode error"
    elif (cls == "ValueError" and msg.startswith("illegal newline value: ") and op["op"] == "init"
          and any(c >= 0x7F for c in op["nl"])):
        msg = "~illegal newline value"
    return {"exc": cls, "msg": msg}


def text(l):
    return None if l is None else "".join(map(chr, l))


def apply(f, op):
    k = op["op"]
    if k == "init":
        return f.__init__(text(op["v"]), text(op["nl"]))
    if k == "readline":
        n = op["n"]
        if isinstance(n, dict) and "noindex" in n:
            n = NOINDEX[n["noindex"]]
        elif isinstance(n, dict):
            n = Idx(f, n["index"]["hook"], n["index"]["ret"])
        return f.readline(n)
    if k in ("read", "truncate"):
        return getattr(f, k)(op["n"])
    if k == "write":
        try:
            p = f.tell()
        except ValueError:
            p = None
        if not (p is None or p < 2**24 or p >= 2**62 - 8):
            raise Unsafe(p)
        return f.write(text(op["b"]))
    if k == "seek":
        return f.seek(op["pos"], op.get("whence", 0))
    if k == "next":
        return next(f)
    if k == "closed":
        return f.closed
    if k == "line_buffering":
        return f.line_buffering
    if k == "newlines":
        return f.newlines
    return getattr(f, k)()


def run_python(c):
    cls = io.StringIO if c["exact"] else Sub
    f = cls.__new__(cls)
    out = []
    for op in c["ops"]:
        try:
            out.append({"ok": enc(apply(f, op))})
        except StopIteration:
            out.append({"exc": "StopIteration", "msg": ""})
        except Exception as e:
            out.append(norm(e, op))
    try:
        f.close()
    except Exception:
        pass
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=17000)
