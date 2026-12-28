"""Differential test of helpers of Lib/pdb.py: find_first_executable_line, find_function, lasti2lineno, the default backend and _rstr.

    python3 difftest/textlibs_pdb.py --cases 20000 --seed 1

The code objects are compiled from random sources by the real compile; dis reads them. For find_function the bytes of a file are given to the real tokenize.open in place of the file (tokenize._builtin_open is replaced), or it raises OSError, and linecache has entries, which need not be lines; the model joins and splits them itself.
The model is given the lines as tokenize.open reads them and what compile gives for each run of successive lines; which runs are tried, and which lines are a def, it has to find.
Most cases are commands: for breakpoints (textlibs_pdbcmds.py), those that move in the stack or run the program (textlibs_pdbrun.py), those that print values and lines, display and alias (textlibs_pdbshow.py), and what is done with a line, with exceptions and at a stop (textlibs_pdbchain.py)."""

import collections
import dis
import io
import linecache
import re
import tokenize
import types

import common
import pdb

import textlibs_pdbchain
import textlibs_pdbcmds
import textlibs_pdbout
import textlibs_pdbrun
import textlibs_pdbshow

SEEN = collections.Counter()
NAMES = ["f", "f", "f", "g", "ff", "a.b", "f(", "", "fé", "class"]
LINES = ["def f():\n", "def f(): return 1\n", "def f(a, b=(1,\n", "   2)): return a\n", "async def f(x):\n", "async  def  f (x): await x\n", "def f[T](x): return x\n", "def f [T, U] (x):\n", "def f(x: int) -> 'a':\n", "def g(): pass\n", "def ff(): f(\n",
         "class f:\n", "  def f(self):\n", "    pass\n", "    return 1\n", "  return 2\n", "    '''doc'''\n", "    yield 1\n", "    x = lambda: 0; return x\n", "\n", "# c\n", ")\n", "@f\n", "x = 1\n", "    def f(): pass\n", "    async def g(): pass\n", "def\tf\t(): 0\n",
         "def f\u3000():\n", "def fé(): return 1\n", "asyncdef f(): 1\n", "def f[]( ): 1\n", "def f[(](): 1\n", "deff(): 1\n", "def f() : global x; x = 1\n", "def a.b(): 1\n", "def f((): 1\n", "'''\n", "def f(): x = 1; return ('''\n", "def f(\\\n", "):\n", "def f(): '\0'\n", "def f(): return", "    nonlocal q\n", "def class(): 1\n"]


def code_of(c):
    return [c.co_name, c.co_firstlineno, [[i.opname, i.positions.lineno] for i in dis.get_instructions(c)]]


def compiled(text):
    try:
        c = compile(text, "<f>", "exec")
    except Exception:
        return None
    return [code_of(x) for x in c.co_consts if isinstance(x, types.CodeType)]


def codes(rng):
    """All code objects of a random source that compiles"""
    while True:
        c = "".join(rng.choice(LINES) for _ in range(rng.randrange(1, 5)))
        try:
            todo, out = [compile(c, "<f>", "exec")], []
        except Exception:
            continue
        while todo:
            x = todo.pop()
            out.append(x)
            todo += [y for y in x.co_consts if isinstance(y, types.CodeType)]
        return out


def answer(f, args=True):
    try:
        return f()
    except BaseException as e:
        SEEN[type(e).__name__] += 1
        return ["exc", type(e).__name__, list(e.args) if args else None]


def gen_case(rng):
    if rng.random() < .8:
        return rng.choice([textlibs_pdbcmds.cmds, textlibs_pdbrun.steps, textlibs_pdbshow.show, textlibs_pdbchain.chain, textlibs_pdbout.out, textlibs_pdbout.out])(rng, SEEN)
    k = rng.random()
    case = {"mod": "textlibs"}
    if k < .1:
        c = rng.choice(codes(rng))
        if rng.random() < .5:  # other lines, and none
            c = c.replace(co_linetable=rng.choice([c.co_linetable, b"", bytes([0x80 | 15 << 3 | 7]) * 40, c.co_linetable[:rng.randrange(1, 9)] + bytes([0x80 | 15 << 3 | 7]) * 40]), co_firstlineno=rng.randrange(1, 99))
        return case | {"fn": "pdb.first", "code": code_of(c), "_py": pdb.find_first_executable_line(c)}
    if k < .2:
        c = rng.choice(codes(rng))
        at = [rng.randrange(-3, len(c.co_code) + 5) for _ in range(5)]
        return case | {"fn": "pdb.lasti", "starts": [list(x) for x in dis.findlinestarts(c)], "at": at, "_py": [pdb.lasti2lineno(c, i) for i in at]}
    if k < .25:
        cur, to = rng.choice(["settrace", "monitoring"]), rng.choice(["settrace", "monitoring", "", "Settrace", "sys.monitoring", "%s", "é"])
        pdb.set_default_backend(cur)
        s = pdb._rstr(to)
        return case | {"fn": "pdb.backend", "cur": cur, "to": to, "_py": [pdb.get_default_backend(), answer(lambda: pdb.set_default_backend(to)), pdb.get_default_backend(), int(repr(s) == to and s.__repr__() is s)]}
    name = rng.choice(NAMES)
    lines = [rng.choice(LINES[:20] if rng.random() < .6 else LINES) for _ in range(rng.randrange(8))]
    if rng.random() < .3:  # a def that is likely to be found
        i = rng.randrange(len(lines) + 1)
        lines[i:i] = rng.choice([["def f(a, b=(1,\n", "   2)): return a\n"], ["def f():\n", "\n", "    '''doc'''\n", "    return 1\n"], ["async def f(x):\n", "    pass\n"], ["def f [T, U] (x):\n", "    return 1\n"], ["def f():\n", "    x = lambda: 0; return x\n"]])
    src = rng.choice(["file", "file", "file", "os"])
    data = "".join(lines).encode()
    if rng.random() < .1:
        data = rng.choice([b"# coding: nope\n", b"# coding: latin-1\n", b"\xef\xbb\xbf", b"\xff\n", b"\xef\xbb\xbf# coding: latin-1\n"]) + data
    if rng.random() < .03:
        data += b"\xff\xfe"
    if rng.random() < .1:
        data = data.replace(b"\n", rng.choice([b"\r\n", b"\r"]))
    cache = [rng.choice(LINES[:20]) for _ in range(rng.randrange(6))] if src == "os" else []
    if rng.random() < .4:  # entries that are not lines: without line ends, as timeit has them, or with several, or empty
        cache = [rng.choice([l, l[:-1], l[:-1], l + rng.choice(LINES[:20]), l.replace("\n", "\r\n"), l[:4], ""]) for l in cache]

    def opened(filename, mode):
        assert filename == "/none.py" and mode == "rb"
        if src == "os":
            raise FileNotFoundError(2, "No such file")
        return io.BytesIO(data)
    old = tokenize._builtin_open
    tokenize._builtin_open = opened
    linecache.clearcache()
    linecache.cache["/none.py"] = (0, None, cache, "/none.py")
    try:
        read, after = [], None
        try:
            fp = tokenize.open("/none.py")
        except OSError:
            given, read = ["os", [], None], []
        except Exception as e:
            given = ["bad", [], type(e).__name__]
        else:
            try:
                for l in fp:
                    read.append(l)
            except Exception as e:
                after = type(e).__name__
            given = ["file", read, after]
        r = answer(lambda: pdb.find_function(name, "/none.py"), False)
        if type(r) is tuple:
            SEEN["found"] += 1
            r = list(r)
    finally:
        tokenize._builtin_open = old
        linecache.clearcache()
    if src == "os":  # what a text ends in LF for, found by another way than the source's
        text = "".join(cache)
        cut = [-1] + [i for i, c in enumerate(text) if c == "\n"] + [len(text) - 1] * (text[-1:] not in ("", "\n"))
        read = [text[a + 1:b + 1] for a, b in zip(cut, cut[1:])]
    table = {}
    for i in range(len(read)):
        for j in range(i, len(read)):
            t = "".join(read[i:j + 1])
            if t not in table:
                table[t] = compiled(t)
    # The pattern alone, as re has it, for each line
    cre = re.compile(r"(?:async\s+)?def\s+%s(\s*\[.+\])?\s*[(]" % re.escape(name))
    return case | {"fn": "pdb.find", "name": name, "src": given, "cache": cache, "file": "/none.py", "table": list(table.items()), "_py": [r, [cre.match(l) is not None for l in given[1]]]}


def run_python(case):
    return {"ok": case["_py"]}


if __name__ == "__main__":
    import atexit
    import warnings
    warnings.simplefilter("ignore")
    atexit.register(lambda: print(dict(SEEN)))
    common.main(gen_case, run_python)
