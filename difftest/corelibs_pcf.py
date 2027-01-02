"""Python/pathconfig.c: lean/PyLean/CoreLibs/Pcf against the C functions.

A case is a list of calls on one _Py_path_config, which is empty at first; after each one the strings with their addresses, the answers of the getters and the calls out of the file are compared. corelibs_pcf_shim.c compiles the file as a whole."""

import common
from corelibs_cln import build

shim = build("corelibs_pcf_shim")
COUNT = {}
TEXTS = ["", "/", "/usr", "/usr/lib/python3.15", "/home/é", "a", "x:y", "python3", "日本", "./x/", ":"]
PATHS = ["/usr/lib/python3.15", "/usr/lib/python315.zip", "", ":", "::", "a:b:", "/x", "é", "."]
ARGS = ["-c", "-m", "", "-", "-mx", "x.py", "dir/x.py", "/x.py", "//x.py", "/a/b/x.py", "a/", "/", "./x.py", "../x.py", "é/x", "a//b", "-c/x", "..."]
LINKS = ["y.py", "/y.py", "/abs/dir/y.py", "sub/y.py", "../y.py", "./y.py", "/", "a/", "é/y", ""]
REAL = ["/r/x.py", "/x", "/", "nosep", "", "/a/b/c/d.py", "/é/x"]


def gen_case(rng):
    opt = lambda p=.3: None if rng.random() < p else rng.choice(TEXTS)
    calls = []
    for _ in range(rng.randint(1, 6)):
        k = rng.randrange(16)
        if k == 0:
            calls.append(["clear", None])
        elif k < 3:
            calls.append(["setpath", opt(.15)])
        elif k < 5:
            calls.append(["sethome", opt(.15)])
        elif k < 7:
            calls.append(["setname", opt(.15)])
        elif k < 12:
            calls.append(["read" if k < 9 else "update", [*(opt(.6 if k < 9 else .3) for _ in range(6)), rng.choice([-1, 0, 0, 1, 1, 2]), [rng.choice(PATHS) for _ in range(rng.choice([0, 1, 2, 3, 4]))]]])
        else:
            arg = rng.choice(ARGS)
            if rng.random() < .01:
                arg = rng.choice(["a" * 4095, "a/" + "b" * 4093, "a" * 4094 + "/", "a" * 4096, "/" + "b" * 5000])
            calls.append(["sys", rng.choice([[arg], [arg], [arg], [arg, "b"], [arg, "-m"], []])])
    p = rng.choice([1, 1, 1, .9, .7])
    many = lambda f, n: [f() for _ in range(rng.randrange(n))]
    link = lambda: [0, None] if (r := rng.random()) < .1 else [-1, None] if r < .4 else (lambda t: [len(t), t])(rng.choice(LINKS) if rng.random() < .97 else rng.choice(["c" * 4096, "/" + "c" * 4095, "d/" + "c" * 4094]))
    tapes = {"memory": many(lambda: [int(rng.random() < p), None], 30), "setstring": many(lambda: [int(rng.random() < p), None], 12),
             "getcwd": many(lambda: [1, rng.choice(["/", "/cwd", "/é/x"])] if rng.random() < .8 else [0, None], 4), "readlink": many(link, 6),
             "realpath": many(lambda: [1, rng.choice(REAL)] if rng.random() < .6 else [0, None], 6), "fromwide": many(lambda: [int(rng.random() < .9), None], 6)}
    return dict(mod="corelibs", fn="pcf.run", calls=calls, tapes=[[k, v] for k, v in tapes.items()])


DEFAULT = {"memory": [1, None], "setstring": [1, None], "getcwd": [1, "/cwd"], "readlink": [-1, None], "realpath": [0, None], "fromwide": [1, None]}


# The shim gives the functions other names, which __func__ shows.
FUNC = {"x_setpath": "Py_SetPath", "x_sethome": "Py_SetPythonHome", "x_setname": "Py_SetProgramName", "x_update": "_PyPathConfig_UpdateGlobal"}


def show(t):
    return "NULL" if t is None else "'%s'" % (t if len(t) < 300 else "%s...%d" % (t[:5] + t[-5:], len(t)))


def run_python(c):
    log, ids, tapes = [], {0: "NULL"}, {k: list(v) for k, v in c["tapes"]}
    made = [0]

    def told(what, *a):
        if what == "address":
            ids[a[0]] = "p%d" % made[0]
            made[0] += 1
            return 0, None
        if what == "free":
            log.append("free %s" % ids[a[0]])
            return 0, None
        if what == "fatal":
            a = (FUNC[a[0]], a[1])
        log.append(" ".join([what, *(show(x) if isinstance(x, str) and what != "fatal" else str(x) for x in a)]))
        if what == "fatal":
            return 0, None
        key = "memory" if what in ("dup", "malloc") else what
        r = tapes[key].pop(0) if tapes[key] else DEFAULT[key]
        if what == "readlink" and r[0] > 0 and len(a[0]) >= 4096:
            # no link has such a name
            r = [-1, None]
        return tuple(r)

    shim.reset()
    for f, x in c["calls"]:
        r, v = shim.run(told, f, tuple(x) if f in ("read", "update") else x)
        for a, b in FUNC.items():
            r = str(r).replace(a, b)
        k = "%s %s" % (f, r)
        COUNT[k] = COUNT.get(k, 0) + 1
        log.append("%s %s" % (f, r))
        if f in ("read", "update"):
            log.append(" ".join([*map(show, v[:6]), str(v[6])]))
        elif f == "sys":
            log.append(show(v))
        *s, build_, g = shim.fields()
        log.append(" ".join("%s=%s" % (ids[p], show(t)) for p, t in s) + " %d" % build_)
        log.append(" ".join(ids[p] for p in g[:8]))
        if r == "fatal":
            break
    return {"ok": log}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
