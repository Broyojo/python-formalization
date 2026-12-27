"""Differential test: the file system of lean/PyLean/TextLibs/Fs against the kernel, by random sequences of calls in a new temporary directory.

The directory stands for the root: an absolute path of the model gets its name in front, and a call that would leave it by `..` is not made. The model has a second file system at /m. There is no mount here, so that `rename`
gives EXDEV between /m and the rest is done by a wrapper of `os.rename`, from fs/namei.c; everything else is the kernel. After each call the whole tree is compared, the contents of the files and the texts of the links included (null where the call has changed nothing). The numbers of descriptors are compared too. copy2, copytree, rmtree and move of shutil and mkdir of pathlib (pmkdir) run on the kernel
here, and their bodies in the model there.

Usage: python3 difftest/textlibs_fs.py --cases 20000 --seed 1
"""

import errno
import fcntl
import io
import os
import pathlib
import shutil
import stat
import tempfile

import common

TMP = os.path.realpath(tempfile.mkdtemp(prefix="pf-fs-"))
ROOT = os.path.join(TMP, "r")
NAMES = ["a", "b", "c"]
real_rename = os.rename


def text(t):
    a, c, s = t
    if a:
        return ROOT + "".join("/" + n for n in c) + "/" * (s or not c)
    return "/".join(c) + "/" * s


def untext(x):
    a = x == ROOT or x.startswith(ROOT + "/")
    if a:
        x = x[len(ROOT):].lstrip("/")
    return [a, [n for n in x.split("/") if n], x.endswith("/")]


def under(p):
    return os.path.relpath(p, ROOT).split("/") if p != ROOT else []


def leaves(t, at=None):
    """Whether resolving the path goes above the root"""
    try:
        cur = [] if t[0] else under(os.readlink("/proc/self/" + ("cwd" if at is None else f"fd/{at}")))
    except OSError:
        return False
    if cur[:1] == [".."] or cur and cur[-1].endswith(" (deleted)"):
        # the model gives ENOENT for every name in a directory that is gone, also for `.` and `..` (but for rmdir)
        return cur[:1] == [".."] or len(t[1]) != 1 or t[1][0] in (".", "..") or t[2]
    todo, links = list(t[1]), 0
    while todo:
        n = todo.pop(0)
        if n == ".":
            continue
        if n == "..":
            if not cur:
                return True
            cur.pop()
            continue
        try:
            to = untext(os.readlink("/".join([ROOT, *cur, n])))
        except OSError:
            cur.append(n)
            continue
        links += 1
        if links > 45:
            return False
        if to[0]:
            cur = []
        todo = to[1] + todo
    return False


def parent(x):
    return x.rstrip("/").rpartition("/")[0] or "."


def in_m(x):
    return (os.path.realpath(x) + "/").startswith(ROOT + "/m/")


def rename(a, b, **k):
    if not k and a and b and os.path.isdir(parent(a)) and os.path.isdir(parent(b)) and in_m(parent(a)) != in_m(parent(b)):
        raise OSError(errno.EXDEV, "Invalid cross-device link", a, None, b)
    return real_rename(a, b, **k)


os.rename = rename


LIVE = []


def txt(rng, trail=.05):
    if LIVE and rng.random() < .35:  # a path that is there
        return [True, rng.choice(LIVE).split("/"), rng.random() < trail]
    c = [rng.choice(NAMES) for _ in range(rng.choice([1, 1, 1, 2, 2, 3]))]
    if rng.random() < .1:
        c[rng.randrange(len(c))] = rng.choice([".", "..", ".."])
    if rng.random() < .02:
        c = []
    a = rng.random() < .35
    if rng.random() < .3:
        a, c = True, ["m", *c]
    return [a, c, rng.random() < trail and bool(c)]


KIND = [(stat.S_ISREG, "file"), (stat.S_ISDIR, "dir"), (stat.S_ISLNK, [False, [], False])]


def kind(st):
    return next(k for f, k in KIND if f(st.st_mode))


def js(v):
    return common.json.dumps(v, separators=(",", ":"))


def listing(d, fd=None):
    """The names with what they are, the text of a link included"""
    with os.scandir(d) as it:
        names = [e.name for e in it]
    out = []
    for n in names:
        x = dict(dir_fd=fd) if fd is not None else {}
        p = n if fd is not None else os.path.join(d, n)
        st = os.stat(p, follow_symlinks=False, **x)
        out.append(n + " " + js(untext(os.readlink(p, **x)) if stat.S_ISLNK(st.st_mode) else kind(st)))
    return sorted(out)


def dump(d=ROOT, pre=()):
    out = [] if pre else [" " + js("dir")]
    for n in os.listdir(d):
        p, q = os.path.join(d, n), (*pre, n)
        if os.path.islink(p):
            k = js(untext(os.readlink(p)))
        elif os.path.isdir(p):
            k = js("dir")
            out += dump(p, q)
        else:
            k = js("file") + js(list(open(p, "rb").read()))
        out.append("/".join(q) + " " + k)
    return sorted(out)


def inside(p, q):
    try:
        return (os.path.realpath(q) + "/").startswith(os.path.realpath(p) + "/")
    except OSError:
        return False


OPS = (["mkdir"] * 9 + ["openw"] * 8 + ["symlink"] * 5 + ["write"] * 7 + ["read"] * 3 + ["close"] * 5 + ["openr"] * 6 + ["rename"] * 5 + ["unlink", "rmdir"] * 3 + ["stat"] * 4 + ["same", "readlink", "scandir", "scanfd", "fstat",
       "sendfile", "chdir", "makedirs", "pmkdir", "pmkdir"] * 2 + ["copyfileobj", "fastcopy"] * 8 + ["copy2", "copytree", "rmtree"] * 2 + ["rmtree-ignore"] + ["move"] * 5)
CHANGE = {"rename", "unlink", "rmdir", "rmtree", "rmtree-ignore", "move"}


def step(rng, base, fds):
    """One call: the case for the model and what the kernel has said, or None if it is not made"""
    o = rng.choice(OPS)
    c = {"o": o, "p": txt(rng)}
    if o == "pmkdir" and rng.random() < .5:
        c["p"][1] += rng.choices(NAMES, k=rng.randrange(1, 4))
    fd = lambda: rng.choice(fds) if fds and rng.random() < .93 else rng.randrange(4)
    if o in ("symlink", "rename", "same", "copy2", "copytree", "move"):
        c["q"] = txt(rng, 0 if o == "symlink" else .05)
    if o in ("stat", "openr", "unlink", "rmdir", "rmtree", "rmtree-ignore") and rng.random() < .35:
        c["at"] = fd()
    if o in ("fstat", "scanfd", "close", "read", "write", "sendfile", "copyfileobj", "fastcopy"):
        c["d"] = fd()
        c["i"] = fd()
    if o in ("read", "sendfile", "copyfileobj", "fastcopy") and rng.random() < .9:
        mode = lambda n, m: n in fds and stat.S_ISREG(os.fstat(base + n).st_mode) and fcntl.fcntl(base + n, fcntl.F_GETFL) & 3 == m
        out, src = [n for n in range(12) if mode(n, os.O_WRONLY)], [n for n in range(12) if mode(n, os.O_RDONLY)]
        if o == "read" and src:
            c["d"] = rng.choice(src)
        elif out and src:
            c["d"], c["i"] = rng.choice(out), rng.choice(src)
    at = c.get("at")
    r = base + at if at is not None else None
    for k in ("p",) if o == "symlink" else ("p", "q"):
        if k in c and "d" not in c and leaves(c[k], r if k == "p" else None):
            if o == "rmdir" and not c[k][0] and c[k][1] in ([".."], ["."]):  # refused before it is looked up
                continue
            return None
    p, q = text(c["p"]), text(c["q"]) if "q" in c else None
    x = {"dir_fd": r} if r is not None else {}
    if o in CHANGE:
        for t, z in ((c["p"], p), (c.get("q"), q)):
            if t is None:
                continue
            try:
                z = os.path.join(os.getcwd() if at is None else os.readlink(f"/proc/self/fd/{r}"), z)
            except OSError:
                if t[0]:
                    return None
                continue
            if not os.path.realpath(z).startswith(ROOT + "/") or os.path.realpath(z) == ROOT + "/m":
                return None
    if o == "copytree" and inside(p, q) or o == "symlink" and not c["q"][0] and not c["q"][1]:
        return None
    if o == "copy2" and c["p"][1][-1:] == [".."]:  # the name that is put after a directory
        return None
    d, i = base + c.get("d", 0), base + c.get("i", 0)
    if o == "mkdir":
        f = lambda: os.mkdir(p)
    elif o == "makedirs":
        c["ok"] = rng.random() < .5
        f = lambda: os.makedirs(p, exist_ok=c["ok"])
    elif o == "pmkdir":
        c["f"], c["ok"], c["pm"] = rng.random() < .8, rng.random() < .5, rng.random() < .3
        f = lambda: pathlib.Path(p).mkdir(parents=c["f"], exist_ok=c["ok"], **({"parent_mode": 0o777} if c["pm"] else {}))
    elif o == "symlink":
        f = lambda: os.symlink(q, p)
    elif o in ("unlink", "rmdir"):
        f = lambda: getattr(os, o)(p, **x)
    elif o == "rename":
        f = lambda: os.rename(p, q)
    elif o == "stat":
        c["f"] = rng.random() < .5
        f = lambda: kind(os.stat(p, follow_symlinks=c["f"], **x))
    elif o == "same":
        f = lambda: os.path.samestat(os.lstat(p), os.stat(q))
    elif o == "readlink":
        f = lambda: untext(os.readlink(p))
    elif o == "scandir":
        f = lambda: listing(p or "")
    elif o == "scanfd":
        f = lambda: listing(d, d)
    elif o == "fstat":
        f = lambda: kind(os.fstat(d))
    elif o == "openr":
        f = lambda: os.open(p, os.O_RDONLY, **x) - base
    elif o == "openw":
        f = lambda: os.open(p, os.O_WRONLY | os.O_CREAT | os.O_TRUNC) - base
    elif o == "close":
        f = lambda: os.close(d)
    elif o == "read":
        c["n"] = rng.choice([0, 1, 2, 5, 100])
        f = lambda: list(os.read(d, c["n"]))
    elif o == "write":
        c["b"] = [rng.randrange(256) for _ in range(rng.choice([0, 1, 2, 7]))]
        f = lambda: os.write(d, bytes(c["b"]))
    elif o == "sendfile":
        try:
            if os.path.samestat(os.fstat(d), os.fstat(i)):  # a file sent to itself grows while it is read
                return None
        except OSError:
            pass
        c["off"], c["n"] = rng.choice([0, 0, 1, 3, 50]), rng.choice([0, 1, 4, 100, 2**31])
        f = lambda: os.sendfile(d, i, c["off"], c["n"])
    elif o == "chdir":
        f = lambda: os.chdir(p)
    elif o == "copy2":
        f = lambda: shutil.copy2(p, q) and None
    elif o == "copytree":
        f = lambda: shutil.copytree(p, q, symlinks=True) and None
    elif o == "rmtree":
        f = lambda: shutil.rmtree(p, **x)
    elif o == "rmtree-ignore":
        f = lambda: shutil.rmtree(p, ignore_errors=True, **x)
    elif o == "move":
        def f():
            v = shutil.move(p, q)
            return None if v is None else untext(v)
    else:
        try:
            if d == i or not stat.S_ISREG(os.fstat(d).st_mode) or not stat.S_ISREG(os.fstat(i).st_mode) or os.path.samestat(os.fstat(d), os.fstat(i)):
                return None
            if fcntl.fcntl(d, fcntl.F_GETFL) & 3 != os.O_WRONLY or fcntl.fcntl(i, fcntl.F_GETFL) & 3 != os.O_RDONLY:
                return None
        except OSError:
            return None
        src, dst = io.FileIO(i, "rb", closefd=False), io.FileIO(d, "wb", closefd=False)
        if o == "copyfileobj":
            c["n"] = rng.choice([None, 0, -1, 1, 2, 5, 1000])
            f = lambda: shutil.copyfileobj(src, dst, *([] if c["n"] is None else [c["n"]]))
        else:
            f = lambda: shutil._fastcopy_sendfile(src, dst)
    try:
        v = {"ok": f()}
    except shutil.Error as e:
        v = {"e": type(e).__name__}
    except OSError as e:
        v = {"e": errno.errorcode.get(e.errno) or {FileNotFoundError: "ENOENT"}.get(type(e), "OSError")}
    if o.startswith("open") and "ok" in v:
        fds.append(v["ok"])
    if o == "close" and "ok" in v and c["d"] in fds:
        fds.remove(c["d"])
    return c, v


def gen_case(rng):
    LIVE.clear()
    os.mkdir(ROOT)
    os.mkdir(ROOT + "/m")
    os.chdir(ROOT)
    hold = [os.open(os.devnull, os.O_RDONLY)]
    top = max(int(x) for x in os.listdir("/proc/self/fd") if os.path.exists("/proc/self/fd/" + x))
    while hold[-1] < top:
        hold.append(os.open(os.devnull, os.O_RDONLY))
    base = os.dup(hold[0])
    os.close(base)
    fds, ops, out, last = [], [], [], dump()
    try:
        for _ in range(rng.choice([5, 15, 30, 45])):
            r = step(rng, base, fds)
            if r:
                ops.append(r[0])
                now = dump()
                out.append([r[1], now if now != last else None])
                last = now
                LIVE[:] = [x.split(" ")[0] for x in now if x[0] != " "]
    finally:
        os.closerange(base, base + 60)
        for h in hold:
            os.close(h)
        os.chdir(TMP)
        shutil.rmtree(ROOT)
    for c, (v, _) in zip(ops, out):
        s = STAT.setdefault(c["o"], [0, 0])
        s["ok" not in v] += 1
    return dict(mod="textlibs", fn="fs.run", ops=ops, py={"ok": out})


STAT = {}

if __name__ == "__main__":
    try:
        common.main(gen_case, lambda c: c["py"])
    finally:
        print("calls that gave a value, that raised:", {k: tuple(v) for k, v in sorted(STAT.items())})
        os.chdir("/")
        shutil.rmtree(TMP)
