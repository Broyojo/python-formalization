"""proxy_bypass_macosx_sysconf(host) and _proxy_bypass_macosx_sysconf of Lib/urllib/request.py.

    python3 difftest/mend3_macbypass_diff.py --cases 20000 --seed 1

The first one is defined on macOS only: its source is taken from the file and run with a _get_proxy_settings that gives the settings of
the case (None, or the dict that Modules/_scproxy.c builds) or raises. The second one and the real fnmatch run as they are; in one case
of ten fnmatch is replaced by a function that raises for some entries. No host is asked.
"""

import ast
import fnmatch
import inspect
import urllib.request as R

import common

NAME = "proxy_bypass_macosx_sysconf"
TREE = ast.parse(inspect.getsource(R))
SOURCE = next(n for n in ast.walk(TREE) if isinstance(n, ast.FunctionDef) and n.name == NAME)
SPACE = dict(vars(R))
exec(compile(ast.Module([SOURCE], []), R.__file__, "exec"), SPACE)
PARTS = ["0", "1", "10", "10", "10", "127", "192", "168", "169", "254", "255", "256", "300", "511", "65536", "00", "010", "\u0661\u0660", "1\u0660"]
MASKS = ["/0", "/1", "/7", "/8", "/9", "/15", "/16", "/24", "/31", "/32", "/33", "/99", "/", "/x", "/08", "/-1", "/\u0668", "/8/8", ".", ".x", "x", ":80", "/8.1"]


def cps(s):
    return [ord(c) for c in s]


def dotted(rng, n):
    return ".".join(rng.choice(PARTS) for _ in range(n))


def gen_host(rng):
    k = rng.random()
    if k < 0.6:
        h = ".".join(rng.choice(["0", "1", "10", "10", "127", "192", "168", "254", "255", str(rng.randrange(256))]) for _ in range(4))
    elif k < 0.7:
        h = dotted(rng, rng.randrange(1, 6))
    else:
        h = rng.choice(["localhost", "a", "a.b", "www.example.com", "example.com", "", ".", "[::1]", "\u0661.2.3.4", "1.2.3.4/8", "\ud800.x", "a\n.b", "A.B", "1.2.3.4 "])
    if rng.random() < 0.3:
        h += rng.choice([":80", ":", ":x", ":\u0661", ":1:2"])
    return h


def near(rng, host):
    """An address entry that shares the first bits with the host."""
    try:
        v = [int(x) for x in host.split(":")[0].split(".")]
        assert len(v) == 4
    except (ValueError, AssertionError):
        return dotted(rng, 2)
    if rng.random() < 0.5:
        v[rng.randrange(4)] ^= 1 << rng.randrange(9)
    n = rng.choice([1, 2, 3, 4, 4, 5])
    s = ".".join(map(str, (v + [0])[:n]))
    return s + (rng.choice(["", f"/{rng.randrange(35)}", f"/{8 * n}"]))


def gen_entry(rng, host):
    k = rng.random()
    if k < 0.04:
        return None
    if k < 0.08:
        return ""
    if k < 0.5:
        return near(rng, host)
    if k < 0.7:
        return dotted(rng, rng.randrange(1, 7)) + (rng.choice(MASKS) if rng.random() < 0.6 else "")
    if k < 0.72:
        big = rng.choice(["9" * 4300, "9" * 4301, "0" * 4301, "0" * 4299 + "8", "1" * 5000])
        return rng.choice([big, "10." + big, "10/" + big, big + "." + big + "1/" + big, "10.1/" + big + "1"])
    return rng.choice(["*", "*.b", "*.example.com", "a.?", "[a", "*:80", host, host.split(":")[0], host.upper(), "10.*", "*.1", " 10", "\ud800*", "-1", "/8", "+10.1"])


def gen(rng):
    host = gen_host(rng)
    case = {"mod": "corelibs", "fn": "valmod.mac_bypass", "host": cps(host)}
    k = rng.random()
    if k < 0.03:
        case["raise"] = rng.choice([["ValueError", "x"], ["MemoryError", ""], ["TypeError", "bad"]])
        settings = None
    elif k < 0.08:
        settings = None
    else:
        settings = {"exclude_simple": rng.random() < 0.4}
        if rng.random() < 0.95:
            settings["exceptions"] = tuple(gen_entry(rng, host) for _ in range(rng.choice([0, 1, 1, 1, 2, 3, 5])))
        case["settings"] = [settings["exclude_simple"], [None if v is None else cps(v) for v in settings["exceptions"]] if "exceptions" in settings else None]
    table = {}
    raising = rng.random() < 0.1
    for v in (settings or {}).get("exceptions", ()):
        if v and v not in table:
            table[v] = ["ValueError", "fnmatch " + str(len(v))] if raising and rng.random() < 0.5 else fnmatch.fnmatch(host, v)
    case["fnmatch"] = [[cps(k), v] for k, v in table.items()]

    def fake_settings():
        if "raise" in case:
            c, m = case["raise"]
            raise getattr(__import__("builtins"), c)(m)
        return settings

    def fake_match(h, v):
        assert h == host
        if isinstance(table[v], list):
            raise ValueError(table[v][1])
        return table[v]

    SPACE["_get_proxy_settings"] = fake_settings
    old = fnmatch.fnmatch
    if raising:
        fnmatch.fnmatch = fake_match
    try:
        case["_got"] = common.py_result(lambda: SPACE[NAME](host))
    finally:
        fnmatch.fnmatch = old
    return case


if __name__ == "__main__":
    common.main(gen, lambda c: c["_got"])
