"""Differential test of `frame_lineno_set_impl`: the model's decision against what
a real `frame.f_lineno = n` does from a trace function, on small functions with
loops, `with`, `try` and multi-line expressions.

Each jump runs in a forked child, which reports the decision and leaves from inside
the trace function, so the jumped frame is never resumed. What the test compares is
the decision. Resuming is another matter: CPython approves jumps that crash when the
frame runs on (bytecode-flineno-iter-index-as-object, bytecode-flineno-null-on-stack),
and with the jump in this process those end the whole run with a segfault at whichever
case first reaches them. These cases stay in the generator on purpose.

`frame_set` runs the whole setter from a `sys.monitoring` callback (any event), from ordinary code
(no event) or on a suspended generator, and compares the exception, the text of the warning, the
target, the locals, the handled exception and the number of stack entries popped, read from the
interpreter frame through ctypes. `frame_lines` compares `marklines` with `co_lines()` on real and
random line tables, and `frame_mark` checks on code of the standard library that the hypotheses of
the `mark_stacks` statement hold (well formed, all paths to a unit agree).

Also covers the standalone iterator, enumerate, reversed and cell models.
"""

import ctypes
import functools
import json
import os
import random
import signal
import sys
import warnings
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import main

BODIES = [
    "for i in [1, 2]:\n    x = i\n    y = x\nz = 1\nreturn z",
    "for i in [1]:\n    for j in [2]:\n        x = j\n    y = 1\nz = 2\nreturn z",
    "try:\n    x = 1\n    y = 2\nexcept ValueError:\n    z = 3\nfinally:\n    w = 4\nreturn 5",
    "try:\n    raise ValueError\nexcept ValueError:\n    x = 1\n    y = 2\nz = 3\nreturn z",
    "with C():\n    x = 1\n    y = 2\nz = 3\nreturn z",
    "with C() as a:\n    with C() as b:\n        x = 1\n    y = 2\nz = 3\nreturn z",
    "x = (p,\n     q,\n     r)\ny = 1\nreturn x",
    "x = [p,\n     q]\nfor i in x:\n    y = i\nreturn 1",
    "x = f(p,\n      q)\ny = (x,\n     x)\nreturn y",
    "while p:\n    x = 1\n    if q:\n        break\n    p = 0\ny = 2\nreturn y",
    "x = 1\nif x:\n    y = 2\nelse:\n    y = 3\nz = 4\nreturn z",
    "a = [i for i in [1, 2]]\nb = [j\n     for j in a]\nreturn b",
    "x, y = p, q\ny, x = x, y\nz = 1\nreturn z",
    # GET_ITER pushes two slots on 3.15, whatever the iterable: the iterable and a
    # tagged index for an exact list, tuple, str or bytes (Python/ceval.c:1134-1138),
    # the iterator and NULL for the rest (:1139-1162). mark_stacks gives both Iterator.
    "x = [p,\n     q]\nfor i in iter(x):\n    y = i\nreturn 1",
    "x = [p,\n     q]\nfor i in (v for v in x):\n    y = i\nreturn 1",
    "x = (p,\n     q)\nfor i in x:\n    y = i\nreturn 1",
    "x = f(p,\n      q)\nfor i in 'ab':\n    y = i\nz = (y,\n     y)\nreturn z",
    "x = [p,\n     q,\n     r]\nfor i in b'ab':\n    for j in range(2):\n        y = (i,\n             j)\nreturn y",
    # POP_ITER takes the two slots, on the normal exit and through `break`.
    "for i in [1, 2]:\n    if i:\n        break\n    x = 1\nelse:\n    y = 2\nz = 3\nreturn z",
    "for i in [1]:\n    for j in [2]:\n        if j:\n            break\n    x = 1\ny = (x,\n     x)\nreturn y",
    "with C():\n    for i in [1, 2]:\n        x = i\n    y = 2\nz = 3\nreturn z",
    "try:\n    for i in [1, 2]:\n        x = i\nfinally:\n    y = 1\nreturn y",
    # SEND and END_SEND see the two slots of GET_ITER, YIELD_VALUE and RESUME are
    # between them. The jump is taken at a line event, so not at a suspended frame.
    "x = yield p\ny = (x,\n     q)\nreturn y",
    "yield from [p, q]\nx = 1\ny = (x,\n     x)\nreturn y",
    "x = yield from (v for v in [p])\nfor i in [x]:\n    y = i\nreturn 1",
    # GET_AITER has its own arm on 3.15 and pushes one slot, and END_ASYNC_FOR pops two.
    "async for i in A():\n    x = i\n    y = x\nz = 1\nreturn z",
    "x = [p,\n     q]\nasync for i in A():\n    y = i\nawait B()\nreturn 1",
    "async with D():\n    x = await B()\n    y = 2\nz = 3\nreturn z",
]

HEAD = ("class C:\n    def __enter__(self):\n        return 1\n    def __exit__(self, *a):\n        return False\n"
        "def f(*a):\n    return 1\n"
        "class A:\n    def __init__(self):\n        self.n = 0\n    def __aiter__(self):\n        return self\n"
        "    async def __anext__(self):\n        self.n += 1\n        if self.n > 2:\n            raise StopAsyncIteration\n"
        "        return self.n\n"
        "class B:\n    def __await__(self):\n        yield 1\n        return 2\n"
        "class E:\n    def __iter__(self):\n        return self\n    def __next__(self):\n        raise StopIteration\n"
        "class D:\n    async def __aenter__(self):\n        return 1\n    async def __aexit__(self, *a):\n        return False\n")


def build(body):
    head = "async def" if ("async " in body or "await " in body) else "def"
    src = HEAD + head + " victim(p=1, q=2, r=3):\n" + "\n".join("    " + l for l in body.split("\n")) + "\n"
    ns = {}
    exec(compile(src, "<v>", "exec"), ns)
    return ns


def line_table(co):
    """`marklines`, lines 1580-1604 of Objects/frameobject.c."""
    n = len(co.co_code) // 2
    lines = [-1] * n
    last = -1
    for start, end, line in co.co_lines():
        if line is not None and line != last:
            lines[start // 2] = line
            last = line
    return lines


def drive(r):
    """Run what calling the victim made, when that is a generator or coroutine."""
    if hasattr(r, "send"):
        while True:
            r.send(None)


def attempt_here(body, frm, to, report):
    """The child's half of `attempt`: `report` gets the decision and does not return."""
    ns = build(body)
    v = ns["victim"]
    done = [False]

    def tracer(frame, event, arg):
        if frame.f_code is v.__code__ and event == "line" and not done[0] and frame.f_lineno == frm:
            done[0] = True
            out = {"lasti": frame.f_lasti // 2}
            try:
                frame.f_lineno = to
                out["res"] = ["ok", frame.f_lasti // 2]
            except ValueError as e:
                out["res"] = ["err", str(e)]
            except Exception as e:
                out["res"] = ["other", type(e).__name__]
            report(out)
        return tracer

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        sys.settrace(tracer)
        try:
            drive(v())
        except BaseException:
            pass
        sys.settrace(None)
    report({})


def attempt(body, frm, to):
    """The decision of `frame.f_lineno = to` at the first line event on `frm`, or {}
    when the frame never reaches that line. A child that dies is a harness error, not
    a skipped case: the decision itself must never crash."""
    rd, wr = os.pipe()
    sys.stdout.flush()
    sys.stderr.flush()
    pid = os.fork()
    if pid == 0:
        os.close(rd)

        def report(out):
            os.write(wr, json.dumps(out).encode())
            os._exit(0)

        try:
            attempt_here(body, frm, to, report)
        finally:
            os._exit(70)
    os.close(wr)
    data = b""
    while chunk := os.read(rd, 65536):
        data += chunk
    os.close(rd)
    _, status = os.waitpid(pid, 0)
    if status != 0 or not data:
        why = signal.Signals(-os.waitstatus_to_exitcode(status)).name if os.WIFSIGNALED(status) else status
        raise RuntimeError(f"child died ({why}) on {body!r} {frm} -> {to}")
    return json.loads(data)


def gen_frame(r):
    body = r.choice(BODIES)
    ns = build(body)
    co = ns["victim"].__code__
    lines = sorted({l for _, _, l in co.co_lines() if l is not None})
    frm = r.choice(lines)
    to = r.choice(lines + [lines[0] - 1, lines[-1] + 1, lines[-1] + 5])
    out = attempt(body, frm, to)
    if "res" not in out:
        return None
    code = [[co.co_code[i], co.co_code[i + 1]] for i in range(0, len(co.co_code), 2)]
    return dict(mod="bytecode", fn="frame_jump", code=code, table=list(co.co_exceptiontable),
                lines=line_table(co), first=co.co_firstlineno, value=to, lasti=out["lasti"],
                res=out["res"])


SCRIPT = [0, 1, 2, 3, -1, -2, -3]


class Seq:
    def __init__(self, script, has_len):
        self.script = script

    def __getitem__(self, i):
        a = self.script[i] if i < len(self.script) else -1
        if a == -1:
            raise IndexError("out")
        if a == -2:
            raise StopIteration
        if a == -3:
            raise ValueError("v")
        return a


class SeqLen(Seq):
    def __len__(self):
        return len(self.script)


def run_seq(script, ops, rev):
    s = SeqLen(script, True)
    it = reversed(s) if rev else iter(s)
    out = []
    for op, arg in ops:
        try:
            if op == "next":
                out.append(next(it))
            elif op == "hint":
                out.append(it.__length_hint__())
            elif op == "set":
                it.__setstate__(arg)
                out.append("set")
            else:
                r = it.__reduce__()
                out.append(r[2] if len(r) > 2 else None)
        except StopIteration:
            out.append("stop")
        except Exception as e:
            out.append(type(e).__name__)
    return out


def gen_iter(r):
    k = r.random()
    if k < 0.45:
        script = [r.choice(SCRIPT) for _ in range(r.randint(0, 5))]
        ops = [[r.choice(["next", "next", "hint", "set", "reduce"]), r.choice([-5, -1, 0, 1, 2, 7, 2**63 - 1])]
               for _ in range(r.randint(1, 7))]
        rev = r.random() < 0.5
        return dict(mod="bytecode", fn="iter_seq", script=script, ops=ops, rev=rev,
                    res=run_seq(script, ops, rev))
    if k < 0.8:
        start = r.choice([0, 1, -1, 2**63 - 2, 2**63 - 1, 2**63, -2**63, -2**63 - 1, 2**64, -2**64, 10**20])
        n = r.randint(0, 5)
        e = enumerate(range(100), start)
        got = [next(e)[0] for _ in range(n)]
        return dict(mod="bytecode", fn="enum_counts", start=str(start), n=n,
                    res=[[str(x) for x in got], str(e.__reduce__()[1][1])])
    CT = type((lambda x: lambda: x)(0).__closure__[0])
    a, b = r.choice([None, 0, 1, 2]), r.choice([None, 0, 1, 2])
    ca, cb = CT(a) if a is not None else CT(), CT(b) if b is not None else CT()
    res = [ca < cb, ca <= cb, ca == cb, ca != cb, ca > cb, ca >= cb]
    return dict(mod="bytecode", fn="cell_cmp", a=a, b=b, res=res)


MORE = [
    "try:\n    raise ValueError\nexcept ValueError:\n    try:\n        raise KeyError\n    except KeyError:\n"
    "        x = 1\n    y = 2\nz = 3\nreturn z",
    "try:\n    f(p)\nfinally:\n    try:\n        [].x\n    except AttributeError as e:\n        x = e\n    y = 1\nreturn y",
    "x = f(p, q, r,\n      " + ", ".join(["p"] * 9) + ",\n      " + ", ".join(["q"] * 9) + ",\n      r)\ny = 1\nreturn y",
    "x = [" + ",\n     ".join(f"[p, q, r, p, q, r, p, q, r, {i}" for i in range(3)) + ",\n     r]]]]\ny = 1\nreturn y",
    "\n".join("    " * i + f"for i{i} in (p,):" for i in range(9)) + "\n" + "    " * 9 + "x = 1\ny = 2\nreturn y",
    "x = 1\ndel x\ny = lambda: (p, z)\nz = 3\nreturn y",
    "yield p\nfor i in [1, 2]:\n    yield i\n    x = i\ny = 1\nyield y",
    "try:\n    yield 1\nexcept ValueError:\n    yield 2\n    x = 3\nfinally:\n    y = 4\nyield y",
    "try:\n    raise ValueError\nexcept ValueError:\n    yield 2\n    x = 3\nyield p",
    "match p:\n    case [a, b]:\n        x = 1\n    case {'k': c}:\n        x = 2\n    case int():\n        x = 3\nreturn x",
    "x = p if q else r\nwhile x and q:\n    x = 0\n    continue\nassert x == 0\nreturn x",
    "for i in E():\n    x = i\ny = 1\nreturn y",
    "try:\n    try:\n        raise ValueError\n    except KeyError:\n        x = 1\n    finally:\n        y = 2\n"
    "except ValueError:\n    z = 3\nreturn p",
    "with C():\n    raise ValueError\n    x = 1\ny = 2\nreturn y",
    "while True:\n    x = 1\n    if p:\n        return x\ny = 2",
    "global g1\ng1 = p\nx = {**{'a': g1}, 'b': q}\ny = f'{x}{p!r:>5}'\nreturn y",
]
EVENTS = {0: "PY_START", 1: "PY_RESUME", 2: "PY_RETURN", 3: "PY_YIELD", 4: "CALL", 5: "LINE", 6: "INSTRUCTION",
          7: "JUMP", 8: "BRANCH_LEFT", 9: "BRANCH_RIGHT", 10: "STOP_ITERATION", 11: "RAISE", 12: "EXCEPTION_HANDLED",
          13: "PY_UNWIND", 14: "PY_THROW", 15: "RERAISE", 16: "C_RETURN", 17: "C_RAISE"}


class MyInt(int):
    pass


OTHER = [True, 2.0, "3", None, MyInt(3)]
PyLong = lambda a: ctypes.c_ssize_t.from_address(a).value


class Raw:
    """The interpreter frame of a frame object (`_PyInterpreterFrame`, 64-bit, GIL build)."""

    def __init__(self, frame):
        self.obj = id(frame)
        self.f = PyLong(self.obj + 24)
        self.n = len(frame.f_code.co_varnames) + len(set(frame.f_code.co_cellvars) - set(frame.f_code.co_varnames)) + len(
            frame.f_code.co_freevars)
        self.excs = []

    def slot(self, a):
        bits = PyLong(a)
        if bits & 3 == 3:
            return "int"
        bits &= ~3
        if bits == 0:
            return "unbound"
        if bits == id(None):
            return "None"
        x = ctypes.cast(bits, ctypes.py_object).value
        return self.exc(x) if isinstance(x, BaseException) else "set"

    def exc(self, x):
        for i, y in enumerate(self.excs):
            if x is y:
                return f"exc{i}"
        self.excs.append(x)
        return f"exc{len(self.excs) - 1}"

    def locals(self):
        return [self.slot(self.f + 80 + 8 * i) for i in range(self.n)]

    def stack(self):
        base = self.f + 80 + 8 * self.n
        return [self.slot(a) for a in range(PyLong(self.f + 64) - 8, base - 8, -8)]

    def lineno(self):
        return ctypes.c_int.from_address(self.obj + 40).value


def act(frame, value, mode, report):
    """`frame.f_lineno = value`, in the child: what the frame was and what became of it."""
    raw = Raw(frame)
    handled = lambda: "NULL" if sys.exception() is None else raw.exc(sys.exception())
    out = {"locals": raw.locals(), "stack": raw.stack(), "excval": handled(), "lasti": frame.f_lasti // 2}
    out["after"] = out["locals"]
    text = []

    def show(message, category, *a):
        text.append(str(message))
        if mode == "bind":
            names = frame.f_code.co_varnames
            for i, n in enumerate(names):
                if raw.locals()[i] == "unbound" and n not in frame.f_code.co_cellvars:
                    frame.f_locals[n] = 5
                    break
        out["after"] = raw.locals()

    warnings.resetwarnings()
    warnings.simplefilter("error" if mode == "error" else "always")
    warnings.showwarning = show
    exc = None
    try:
        frame.f_lineno = value
    except Exception as e:
        exc = [type(e).__name__, str(e)]
        if mode == "error" and type(e) is RuntimeWarning:
            text.append(str(e))
    out["res"] = {"exc": exc, "warn": text, "lasti": frame.f_lasti // 2, "locals": raw.locals(), "stack": raw.stack(),
                  "excval": handled(), "zeroed": exc is not None or raw.lineno() == 0}
    report(out)


def set_here(body, how, ev, nth, value, mode, report):
    ns = build(body)
    v = ns["victim"]
    go = lambda fr: act(fr, value, mode, report)
    if how == "plain":
        ns["f"] = lambda *a: go(sys._getframe(1))
        try:
            drive(v())
        except BaseException:
            pass
        return report({})
    mon = sys.monitoring
    mon.use_tool_id(4, "t")
    if how == "suspended":
        g = v()
        for _ in range(nth):
            next(g, None)
        fr = getattr(g, "gi_frame", None)
        if fr is None:
            return report({})

        def dummy():
            x = 1
            return x

        mon.register_callback(4, mon.events.LINE, lambda *a: go(fr))
        mon.set_local_events(4, dummy.__code__, mon.events.LINE)
        dummy()
        return report({})
    seen = [0]

    def cb(*a):
        fr = sys._getframe(1)
        if fr.f_code is v.__code__:
            seen[0] += 1
            if seen[0] == nth:
                go(fr)

    e = getattr(mon.events, EVENTS[ev])
    mon.register_callback(4, e, cb)
    mon.set_events(4, mon.events.CALL if ev in (16, 17) else e)
    try:
        r = v()
        if hasattr(r, "send"):
            r.send(None)
            if ev == 14:
                r.throw(ValueError)
            drive(r)
    except BaseException:
        pass
    mon.set_events(4, 0)
    report({})


def in_child(f, *args):
    rd, wr = os.pipe()
    sys.stdout.flush()
    sys.stderr.flush()
    pid = os.fork()
    if pid == 0:
        os.close(rd)

        def report(out):
            os.write(wr, json.dumps(out).encode())
            os._exit(0)

        try:
            f(*args, report)
        finally:
            os._exit(70)
    os.close(wr)
    data = b""
    while chunk := os.read(rd, 65536):
        data += chunk
    os.close(rd)
    _, status = os.waitpid(pid, 0)
    if status != 0 or not data:
        raise RuntimeError(f"child died ({status}) on {args!r}")
    return json.loads(data)


def units(co):
    return [[co.co_code[i], co.co_code[i + 1]] for i in range(0, len(co.co_code), 2)]


def gen_set(r):
    body = r.choice(BODIES + MORE * 2)
    co = build(body)["victim"].__code__
    lines = sorted({l for _, _, l in co.co_lines() if l is not None})
    how = "suspended" if "yield" in body and r.random() < 0.5 else r.choice(["event"] * 12 + ["plain"])
    ev = -1 if how == "plain" else 5 if how == "suspended" or r.random() < 0.55 else r.choice(list(EVENTS))
    k = r.random()
    value = r.choice(OTHER) if k < 0.04 else r.choice(
        [2 ** 31 - 1, 2 ** 31, -2 ** 31, -2 ** 31 - 1, 2 ** 70, -2 ** 70, 0]) if k < 0.1 else r.choice(
        lines * 2 + [lines[0] - 1, lines[-1] + 1])
    mode = r.choice(["record", "record", "error", "bind"])
    out = in_child(set_here, body, how, ev, r.randint(1, 6), value, mode)
    if "res" not in out:
        return None
    return dict(mod="bytecode", fn="frame_set", code=units(co), table=list(co.co_exceptiontable),
                linetable=list(co.co_linetable), first=co.co_firstlineno, ev=ev,
                value=str(value) if type(value) is int else None, suspended=how == "suspended", mode=mode,
                **{k: out[k] for k in ("locals", "stack", "excval", "lasti", "after", "res")})


@functools.cache
def stdlib():
    """The code objects of a sample of the standard library."""
    top = Path(os.__file__).parent
    todo = []
    for f in ["ast.py", "argparse.py", "asyncio/base_events.py", "asyncio/tasks.py", "contextlib.py", "dataclasses.py",
              "datetime.py", "_pydatetime.py", "decimal.py", "_pydecimal.py", "difflib.py", "enum.py", "functools.py",
              "heapq.py", "inspect.py", "ipaddress.py", "json/decoder.py", "logging/__init__.py", "pathlib/__init__.py",
              "pickle.py", "random.py", "shutil.py", "statistics.py", "subprocess.py", "tarfile.py", "tempfile.py",
              "threading.py", "traceback.py", "typing.py", "zipfile/__init__.py"]:
        if (top / f).exists():
            todo.append(compile((top / f).read_text(encoding="utf-8"), f, "exec"))
    out = []
    while todo:
        co = todo.pop()
        todo += [c for c in co.co_consts if hasattr(c, "co_code")]
        if len(co.co_code) <= 1600:
            out.append(co)
    return out


def varint(n):
    out = []
    while n >= 64:
        out.append(64 | n & 63)
        n >>= 6
    return out + [n]


def random_table(r):
    """Location entries of every kind, with small, repeated and negative steps of the line."""
    t, n = [], 0
    for _ in range(r.randint(0, 12)):
        k, size = r.choice([0, 3, 9, 10, 10, 11, 12, 13, 13, 14, 15, 15]), r.randint(1, 8)
        n += size
        t.append(128 | k << 3 | size - 1)
        d = r.choice([0, 0, 1, -1, 2, -3, 40, -40, 5000])
        step = varint(d * 2 if d >= 0 else -d * 2 + 1)
        t += [r.randrange(128)] if k < 10 else [r.randrange(128), r.randrange(128)] if k < 13 else step if k == 13 else (
            step + varint(r.randrange(100)) + varint(r.randrange(200)) + varint(r.randrange(200))) if k == 14 else []
    return t, n


def gen_lines(r):
    co = r.choice(stdlib())
    if r.random() < 0.7:
        t, n = random_table(r)
        co = co.replace(co_linetable=bytes(t), co_firstlineno=r.choice([1, 100, 100, 20000]))
    else:
        t, n = list(co.co_linetable), len(co.co_code) // 2
    lines, last = [-1] * n, -1
    for start, _, line in co.co_lines():
        if line is not None and line != last:
            lines[start // 2] = last = line
    return dict(mod="bytecode", fn="frame_lines", linetable=t, first=co.co_firstlineno, len=n, res=lines)


def gen_mark(r):
    co = r.choice(stdlib())
    return dict(mod="bytecode", fn="frame_mark", code=units(co), table=list(co.co_exceptiontable), res=[True, True])


def gen_case(rng):
    k = rng.random()
    return gen_frame(rng) if k < 0.25 else gen_set(rng) if k < 0.7 else gen_lines(rng) if k < 0.85 else gen_mark(
        rng) if k < 0.9 else gen_iter(rng)


def run_python(case):
    return {"ok": case["res"]}


if __name__ == "__main__":
    main(gen_case, run_python, default_cases=5000)
