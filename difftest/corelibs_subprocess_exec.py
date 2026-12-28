"""Difftest of Popen._execute_child (POSIX, Lib/subprocess.py:1992-2159) against lean/PyLean/CoreLibs/SubprocMod/Exec.lean.

The method itself runs, on a new Popen object. `os`, `sys` and `_fork_exec` of the module subprocess are replaced: os.pipe, dup, close, read,
waitpid, strerror, sys.audit and _fork_exec answer from a script or raise, and are logged with all their arguments; all else of `os` is the
real one (fspath, fsencode, path.dirname, path.join, get_exec_path with the real os.environ). Compared: the log, the exception by type, args and
filename, and pid, _child_created and returncode. One case in 200 also starts a real child with Popen and compares the exception.

Run: python3 difftest/corelibs_subprocess_exec.py --cases 20000 --seed 1
"""

import argparse
import builtins
import json
import os
import random
import subprocess
import sys

import common

REAL_OS, REAL_SYS = os, sys


class Ext(Exception):
    pass


class ExtChild(ChildProcessError):
    pass


def cps(s):
    return [ord(c) for c in s]


def T(s):
    return ["t", cps(s)]


def Y(b):
    return ["y", list(b)]


class Objects:
    """The objects of a case: made from JSON, and known again by identity."""

    def __init__(self):
        self.ids = {}
        self.keep = []

    def make(self, j):
        k = j[0]
        if k == "n":
            return None
        if k in "bi":
            return j[1]
        if k == "t":
            return "".join(map(chr, j[1]))
        if k == "y":
            return bytes(j[1])
        name = "".join(map(chr, j[2]))
        if k == "p":
            a = j[3]

            def fspath(self_):
                if a[0] == "raises":
                    raise Ext(a[1])
                if a[0] == "bad":
                    return {"int": 3, "NoneType": None}["".join(map(chr, a[1]))]
                return self.make(a)
            x = type(name, (), {"__fspath__": fspath})()
        else:
            truth, lt = j[3], j[4] if len(j) > 4 else None

            def less(self_, o):
                assert o == 0 and type(o) is int
                if type(lt) is int:
                    raise Ext(lt)
                return "yes" if lt else []
            if name == "float":
                x = {(True, True): -1.0, (True, False): 1.5, (False, False): 0.0}[truth, lt] + 0.0
                x = float(repr(x))  # an object of its own
            else:
                x = type(name, (), {"__bool__": lambda self_: truth, **({} if lt is None else {"__lt__": less})})()
        self.ids[id(x)] = j[1]
        self.keep.append(x)
        return x

    def put(self, x):
        if x is None:
            return ["n"]
        if id(x) in self.ids:
            return ["#", self.ids[id(x)]]
        t = type(x)
        return ["b", x] if t is bool else ["i", x] if t is int else T(x) if t is str else Y(x) if t is bytes else ["?", repr(x)]


class Proxy:
    def __init__(self, real, **kw):
        self.__dict__.update(kw)
        self.__dict__["_real"] = real

    def __getattr__(self, n):
        if n == "getandroidapilevel":
            raise AttributeError(n)
        return getattr(self._real, n)


def exc_key(e):
    if isinstance(e, (Ext, ExtChild)):
        return ["ext", e.args[0]]
    return [type(e).__name__, repr(e.args), repr(getattr(e, "filename", None))]


def run_python(c):
    O = Objects()
    log = []

    def ans(j):
        if isinstance(j, list) and j[:1] == ["ext"]:
            raise (ExtChild if j[2] else Ext)(j[1])
        return j
    reads, dups = list(c["reads"]), list(c["dups"])

    def audit(ev, x, l, d, e):
        assert ev == "subprocess.Popen"
        log.append(["audit", O.put(x), [O.put(a) for a in l], O.put(d), None if e is None else [[O.put(k), O.put(v)] for k, v in e.items()]])
        ans(c["audit"])

    def pipe():
        log.append(["pipe"])
        return tuple(ans(c["pipe"]))

    def dup(x):
        log.append(["dup", x])
        return ans(dups.pop(0) if dups else 9)

    def close(x):
        log.append(["close", x])
        for a, b in c["closebad"]:
            if a == x:
                raise Ext(b)

    def read(x, n):
        log.append(["read", x, n])
        r = ans(reads.pop(0) if reads else [])
        return b"A" * r["rep"] if isinstance(r, dict) else bytes(r)

    def waitpid(x, f):
        assert f == 0
        log.append(["wait", x])
        return tuple(ans(c["wait"]))

    def strerror(n):
        if not -2**31 <= n < 2**31:
            raise OverflowError("too large")
        return "E%d" % n

    def fork(args, exes, cf, keep, cwd, env, a1, a2, a3, a4, a5, a6, r, w, restore, session, group, gid, gids, uid, umask, pre):
        assert type(exes) is tuple and type(keep) is tuple
        log.append(["fork", [O.put(a) for a in args], [list(x) for x in exes], O.put(cf), list(keep), O.put(cwd), None if env is None else [list(x) for x in env],
                    [a1, a2, a3, a4, a5, a6], r, w] + [O.put(x) for x in (restore, session, group, gid, gids, uid, umask, pre)])
        return ans(c["fork"])

    p = subprocess.Popen.__new__(subprocess.Popen)
    p.pid = p.returncode = None
    p._child_created = False

    def ends(*a):
        log.append(["ends", list(a)])
        ans(c["ends"])

    def spawn(args, exe, env, restore, cf, *a):
        log.append(["spawn", [O.put(x) for x in args], O.put(exe), None if env is None else [[O.put(k), O.put(v)] for k, v in env.items()], O.put(restore), O.put(cf), list(a)])
        if c["spawnpid"] is not None:
            p.pid, p._child_created = c["spawnpid"], True
        ans(c["spawn"])

    def handle(sts):
        p.returncode = sts + 1000
    p._close_pipe_fds, p._posix_spawn, p._handle_exitstatus = ends, spawn, handle
    m = O.make
    a = c["args"]
    if a[0] == "obj":
        args = m(a[1])
    else:
        items = [m(x) for x in a[1]]
        if a[2] is None:
            args = items if len(items) % 2 else tuple(items)
        else:
            def gen():
                yield from items
                raise Ext(a[2])
            args = gen()
    env = None if c["env"] is None else {m(k): m(v) for k, v in c["env"]}
    old = REAL_OS.environ.get("PATH")
    if c["path"] is None:
        REAL_OS.environ.pop("PATH", None)
    else:
        REAL_OS.environ["PATH"] = "".join(map(chr, c["path"]))
    saved = {k: getattr(subprocess, k) for k in ("os", "sys", "_fork_exec", "_USE_POSIX_SPAWN", "_HAVE_POSIX_SPAWN_CLOSEFROM")}
    psys = Proxy(REAL_SYS, audit=audit)
    if c["android"]:
        psys.__dict__["getandroidapilevel"] = lambda: 30
    subprocess.os = Proxy(REAL_OS, pipe=pipe, dup=dup, close=close, read=read, waitpid=waitpid, strerror=strerror)
    subprocess.sys, subprocess._fork_exec = psys, fork
    subprocess._USE_POSIX_SPAWN, subprocess._HAVE_POSIX_SPAWN_CLOSEFROM = c["spawnok"], c["closefrom"]
    err = None
    try:
        r = p._execute_child(args, m(c["executable"]), m(c["preexec"]), m(c["close_fds"]), c["pass"], m(c["cwd"]), env, None, 0, m(c["shell"]), *c["endfds"],
                             m(c["restore"]), m(c["gid"]), m(c["gids"]), m(c["uid"]), m(c["umask"]), m(c["session"]), m(c["group"]))
        assert r is None
    except Exception as e:
        err = e
    finally:
        for k, v in saved.items():
            setattr(subprocess, k, v)
        if old is None:
            REAL_OS.environ.pop("PATH", None)
        else:
            REAL_OS.environ["PATH"] = old
    created, p._child_created = p._child_created, False  # so that __del__ does nothing
    return {"err": None if err is None else exc_key(err), "pid": p.pid, "created": created, "rc": p.returncode, "log": log}, O


def lean_out(r, O):
    """The model's exception is `raise cls(*args)`; the call is made here."""
    e, pid, created, rc, log = r["ok"]
    back = {v: x for x in O.keep for v in [O.ids[id(x)]]}

    def obj(j):
        return back[j[1]] if j[0] == "#" else O.make(j)
    if e is not None and e[0] == "py":
        name, args = "".join(map(chr, e[1])), [obj(a) for a in e[2]]
        try:
            raise getattr(builtins, name, subprocess.SubprocessError)(*args)
        except Exception as x:
            e = exc_key(x)
    return {"err": e, "pid": pid, "created": created, "rc": rc, "log": log}


NAMES = ["ls", "/bin/ls", "./a", "a/b", "", "/", "//x", "x/", "é", "/\udcff", "\udcfe\ud800\udc80b", "a\ud800", "-c", "a b"]


def gen_case(rng):
    n = [0]

    def oid():
        n[0] += 1
        return n[0]

    def text():
        return rng.choice(NAMES)

    def path():
        t = text()
        a = rng.choice([T(t), T(t), T(t), Y(t.encode("utf-8", "surrogatepass")), ["bad", cps(rng.choice(["int", "NoneType"]))], ["raises", 100 + rng.randint(0, 9)]])
        return ["p", oid(), cps("MyPath"), a]

    def other(t=None):
        return ["o", oid(), cps("Thing"), rng.random() < 0.5 if t is None else t]

    def name(odd=0.06):
        r = rng.random()
        if r < odd:
            return rng.choice([["n"], ["i", rng.choice([0, 3])], other(), ["b", True]])
        return T(text()) if r < 0.6 else Y(text().encode("utf-8", "surrogatepass")) if r < 0.8 else path()

    def rare(p, common_, *l):
        return rng.choice(l) if rng.random() < p else common_

    def ext(child=None):
        return ["ext", 200 + rng.randint(0, 50), rng.random() < 0.5 if child is None else child]
    c = {"mod": "corelibs", "fn": "subproc.exec"}
    r = rng.random()
    c["args"] = ["obj", name(0.1)] if r < 0.4 else ["seq", [name() for _ in range(rng.choice([0, 1, 1, 1, 2, 3]))], rare(0.05, None, 7)]
    c["executable"] = ["n"] if rng.random() < 0.6 else name(0.1)
    spawny = rng.random() < 0.4
    q = 0.04 if spawny else 0.25
    c["shell"] = rare(0.35, ["b", False], ["b", True], ["b", True], ["i", 1], ["n"], other())
    c["preexec"] = rare(q, ["n"], other(True))
    c["close_fds"] = rare(q, ["b", True], ["b", False], ["i", 0], ["i", 1], other())
    c["pass"] = [] if spawny and rng.random() < 0.95 else [rng.choice([3, 4, 5, 7, 9, 10, 11, 0, 2, 100]) for _ in range(rng.choice([0, 0, 1, 2, 4]))]
    c["cwd"] = ["n"] if rng.random() > q else name(0.02)
    c["endfds"] = [rng.choice([-1, -1, 0, 1, 2, 3, 5, 8] if rng.random() < q else [-1, 3, 12]) for _ in range(6)]
    c["restore"] = rare(q, ["b", True], ["b", False])
    c["session"] = rare(q, ["b", False], ["b", True], ["i", 0], ["i", 2], other())
    c["group"] = rare(q, ["i", -1], ["i", 0], ["i", 5], ["b", True], ["n"])
    c["gid"], c["uid"] = rare(q, ["n"], ["i", 0], ["i", 5]), rare(q, ["n"], ["i", 0], ["i", 1000])
    c["gids"] = rare(q, ["n"], other(True), other(False))
    c["umask"] = rare(q, ["i", -1], ["i", 0], ["i", 18], ["i", -5], ["b", False], ["n"], T("x"), other(), other() + [True], other() + [False], other() + [120], ["o", oid(), cps("float"), True, True], ["o", oid(), cps("float"), True, False], ["o", oid(), cps("float"), False, False])
    c["env"] = None
    paths = ["/bin:/usr/bin", "", ":", "/a/:b", "x", "/a//::c", "é:\udcff/", "/usr/local/bin:/usr/bin:/bin"]
    if rng.random() < 0.4:
        env = {}
        for _ in range(rng.choice([0, 1, 1, 2, 3])):
            k = rng.choice([T("PATH"), T("PATH"), T("PATH"), Y(b"PATH"), Y(b"PATH"), T("A"), T(""), T("a=b") if rng.random() < 0.3 else T("B"), Y(b"C"), T("\ud800") if rng.random() < 0.3 else T("D\udc80"), path(), ["i", 4] if rng.random() < 0.3 else T("E")])
            v = rng.choice([T(rng.choice(paths)), T(rng.choice(paths)), Y(rng.choice(paths).encode("utf-8", "surrogatepass")), T("a=b"), path(), T("x\ud9ffy") if rng.random() < 0.3 else T("y"), ["n"] if rng.random() < 0.3 else T("")])
            env[json.dumps(k)] = [k, v]
        c["env"] = list(env.values())
    c["path"] = rare(0.1, cps(rng.choice(paths)), None)
    c["spawnok"], c["closefrom"], c["android"] = rng.random() < (0.9 if spawny else 0.5), rng.random() < 0.7, rng.random() < 0.05
    c["spawnpid"], c["spawn"] = rng.choice([None, 55]), rare(0.3, None, ext())
    c["audit"] = rare(0.03, None, ext())
    w = rng.choice([4, 4, 4, 9, 3, 0, 1, 2])
    c["pipe"] = rare(0.03, [rng.choice([3, 0, 5]), w], ext())
    c["dups"] = rng.choice([[4], [1, 4], [1, 2, 7], [2, 10], [ext()], [1, ext()], [0, 5]])
    c["closebad"] = [[rng.choice([0, 1, 2, 3, 4, 5, 9]), 300 + rng.randint(0, 9)]] if rng.random() < 0.06 else []
    c["fork"] = rare(0.06, 77, ext())
    c["ends"] = rare(0.03, None, ext())
    msg = rng.choice(["", "", "", "noexec", "noexec:chdir", "Exception occurred in preexec_fn.", "x:y", "é", "noexec:"]).encode()
    nm = rng.choice([b"OSError"] * 6 + [b"SubprocessError"] * 3 + [b"FileNotFoundError", b"PermissionError", b"IOError", b"BlockingIOError", b"ValueError", b"MemoryError", b"RuntimeError", b"int", b"print",
                     b"True", b"len", b"UnicodeDecodeError", b"", b"Foo", b"OS\xffError", b"oserror"])
    hx = rng.choice([b"2", b"d", b"0", b"", b"14", b"1F", b"0x10", b"0x", b"0x_1", b"1_0", b"1__0", b" 7 ", b"-3", b"+a", b"zz", b"ffffffffff", b"-", b"\xff", b"0X1g", b"_1", b"7_", b"z" * 210, b"z" * 200 + b"'", b"z" * 199 + b"'", b"'" + b"z" * 200 + b'"', b"\xff" * 60, b"1" * 201])
    data = nm + b":" + hx + b":" + msg
    r = rng.random()
    if r < 0.3:
        data = b""
    elif r < 0.45:
        data = rng.choice([b"oops", b":", b"::", b"a:b", b"OSError:2", b"\x00\t\n\r'\"\\\x7f\xff", b"it's", b"OSError:2:\xff", b"OSError:2:\xed\xa0\x80", b"SubprocessError:0:\xf4\x90\x80\x80", b"OSError:2:\xf0\x9f\x98\x80",
                           bytes(rng.choice(b":::a0\xc3\xa9\xe2\x82\xac\xf0'\"") for _ in range(rng.randint(0, 14)))])
    k = rng.randint(0, len(data))
    c["reads"] = [list(x) for x in ([data[:k], data[k:]] if rng.random() < 0.3 else [data]) if x]
    if rng.random() < 0.01:
        c["reads"] = [{"rep": rng.choice([49999, 50000])}, {"rep": rng.choice([1, 2])}, {"rep": 5}]
    if rng.random() < 0.03:
        c["reads"].insert(rng.randint(0, len(c["reads"])), ext())
    c["wait"] = rare(0.25, [77, rng.choice([0, 256, 9])], [5, 0], ext(True), ext(False))
    return c


def real_cases():
    """Real children: what the C code writes to the pipe is turned into the exception that the statement says."""
    def boom():
        raise ZeroDivisionError
    out = []
    for kw, want in [
        (dict(args=["/nonexistent/x"], close_fds=False, preexec_fn=int), ("FileNotFoundError", 2, "/nonexistent/x")),
        (dict(args=["nonexistent-cmd-x"]), ("FileNotFoundError", 2, "nonexistent-cmd-x")),
        (dict(args=["/etc/passwd"], preexec_fn=int), ("PermissionError", 13, "/etc/passwd")),
        (dict(args=["ls"], cwd="/nonexistent/d"), ("FileNotFoundError", 2, "/nonexistent/d")),
        (dict(args=["ls"], process_group=2**22 - 1), ("PermissionError", 1, None)),
        (dict(args=["ls"], preexec_fn=boom), ("SubprocessError", None, None)),
    ]:
        try:
            subprocess.Popen(stdout=subprocess.DEVNULL, **kw).wait()
            got = None
        except (OSError, subprocess.SubprocessError) as e:
            got = (type(e).__name__, getattr(e, "errno", None), getattr(e, "filename", None))
            if want[1] and e.args != (want[1], os.strerror(want[1])) or not want[1] and e.args != ("Exception occurred in preexec_fn.",):
                got = e.args
        out.append((kw, got, want))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=20000)
    ap.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    cases = [gen_case(rng) for _ in range(a.cases)]
    bad, ways = 0, {}
    for c, lo in zip(cases, common.run_lean(cases)):
        py, O = run_python(c)
        le = lean_out(lo, O) if "ok" in lo else lo
        w = "%s %s" % (py["log"][-1][0] if py["log"] else "-", "ok" if py["err"] is None else py["err"][0] if len(py["err"]) == 3 else "ext")
        ways[w] = ways.get(w, 0) + 1
        if py != le:
            bad += 1
            if bad <= 8:
                print("MISMATCH", json.dumps(c), "\n  python", py, "\n  lean  ", le, file=sys.stderr)
    for kw, got, want in real_cases():
        if got != want:
            bad += 1
            print("REAL", kw, got, want, file=sys.stderr)
    print(", ".join(f"{k}: {v}" for k, v in sorted(ways.items())))
    print(f"python {sys.version.split()[0]}: {len(cases) - bad}/{len(cases)} agree")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
