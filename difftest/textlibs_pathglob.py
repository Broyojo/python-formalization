"""pathlib.Path.glob on real directories, against lean/PyLean/TextLibs/Pl/GlobTree.lean.

Each tree is made on disk: files, directories (some that may not be listed, or not be entered), symbolic links to files, directories,
other links, and to nothing. The model gets the names, kinds and modes, and the order of os.scandir. The paths come in their order, with
their class; an exception with its class and its message.

    python3 difftest/textlibs_pathglob.py [--cases N] [--seed S]
"""
import atexit
import os
import shutil
import tempfile
from pathlib import Path, PosixPath

import common

NAMES = ["a", "b", "ab", "A", "B", "aB", ".a", ".h", "x.y", "a.py", "-", "!", "[", "]", "*", "?", "a b", "\u00e9", "\u00c9", "[a]", "b-", "\\", "^", "c", "z", "\n", "a\nb"]
SEGS = ["a", "b", "*", "*", "**", "**", "?", "a*", "*a", "*b*", "..", ".", "", "", "[ab]", "[!a]", "[a-c]*", "[c-a]", "[b-a!a]", "[!]", "[]]", "[]", "[^a]", "[!a-c]?", ".*", "*.*", "x.y", "a**", "a?", "[A-Z]*",
        "\u00e9", "[\u00e0-\u00ff]", "[*]", "[[]*", "[a", "?b", "[a-]", "[--a]", "[Z-a]", "[\\]", "none", "l", "l?", "[b-a!-a]", "[+-a]", "a[!b]b", "*[!x]*", "\n", "?\n?"]
BASE = os.path.expanduser("~/pf/tmp")
TOP = os.path.realpath(tempfile.mkdtemp(prefix="glob", dir=BASE if os.path.isdir(BASE) else None))
HOME = os.getcwd()


def clean():
    os.chdir(HOME)
    for d, ds, _ in os.walk(TOP):
        for x in ds:
            if not os.path.islink(os.path.join(d, x)):
                os.chmod(os.path.join(d, x), 0o755)
    shutil.rmtree(TOP)


atexit.register(clean)
cps = lambda s: [ord(c) for c in s]


class Tree:
    count = 0

    def __init__(self, r):
        Tree.count += 1
        # above the tree there is more on disk than the model has: so many .. do not lead there
        self.dir = os.path.join(TOP, "t%d" % Tree.count, "u", "v", "w", "x", "y", "z")
        os.makedirs(self.dir)
        dirs, every = [self.dir], []
        for _ in range(r.randint(2, 16)):
            p = os.path.join(r.choice(dirs[-4:]), r.choice(NAMES + ["l", "l1", "l2"]))
            if os.path.lexists(p):
                continue
            x = r.random()
            if x < .45:
                os.mkdir(p)
                dirs.append(p)
            elif x < .7:
                open(p, "w").close()
            else:
                t = r.choice(every + [self.dir + "/none", p] + dirs) if every else self.dir + "/none"
                if t in dirs and r.random() < .7 and (p + "/").startswith(t + "/"):
                    t = self.dir + "/none"      # circles are rarer
                os.symlink(os.path.relpath(t, os.path.dirname(p)) if r.random() < .5 else t, p)
            every.append(p)
        self.links = [p for p in every if os.path.islink(p)]
        # the nodes: / is 0, then the directories down to the tree, then what is in it
        self.ids, self.nodes = {}, []
        names = [x for x in self.dir.split("/") if x]
        at = "/"
        self.add(at)
        for i, x in enumerate(names):
            up, at = at, os.path.join(at, x)
            self.nodes[self.ids[up]] = ["d", True, True, [[cps(x), self.add(at)]], self.ids[os.path.dirname(up)]]
        self.fill(self.dir)
        ends = {p: os.path.realpath(p) for p in self.links}
        for p in dirs[1:]:
            if r.random() < .12:
                m = r.choice([0o000, 0o444, 0o111])
                self.nodes[self.ids[p]][1:3] = [bool(m & 4), bool(m & 1)]
        self.modes = {p: (0o444 if self.nodes[self.ids[p]][1] else 0) | (0o111 if self.nodes[self.ids[p]][2] else 0) | (0o200) for p in dirs[1:]}
        for p in reversed(dirs[1:]):
            os.chmod(p, self.modes[p])
        # a link through a directory that may not be entered leads nowhere, so this comes after chmod
        for p, t in ends.items():
            self.nodes[self.ids[p]] = ["l", self.ids[t] if os.path.exists(p) else None]
        self.dirs = dirs
        # circles by links: with recurse_symlinks they end at the limit of links of the system
        self.round = self.circle()

    def add(self, p):
        self.ids[p] = len(self.nodes)
        self.nodes.append(["f"])
        return self.ids[p]

    def fill(self, p):
        with os.scandir(p) as it:
            es = list(it)
        kids = [[cps(e.name), self.add(e.path)] for e in es]
        self.nodes[self.ids[p]] = ["d", True, True, kids, self.ids[os.path.dirname(p)]]
        for e in es:
            if e.is_dir(follow_symlinks=False):
                self.fill(e.path)

    def circle(self):
        state = {}

        def go(n):
            if self.nodes[n][0] == "l":
                n = self.nodes[n][1]
            if n is None or self.nodes[n][0] != "d":
                return False
            if state.get(n) == 1:
                return True
            if n in state:
                return False
            state[n] = 1
            bad = any(go(k) for _, k in self.nodes[n][3])
            state[n] = 2
            return bad
        return any(go(i) for i in range(len(self.nodes)))


CUR = [None, 0]


def gen(r):
    if CUR[1] == 0:
        CUR[:] = [Tree(r), 40]
        os.chdir(TOP)
    CUR[1] -= 1
    t = CUR[0]
    cwd = r.choice([t.dir, t.dir, r.choice(t.dirs)])
    try:
        os.chdir(cwd)
    except PermissionError:
        cwd = t.dir
        os.chdir(cwd)
    names = [os.path.basename(p) for p in t.ids if p.startswith(t.dir + "/")]
    x = r.random()
    if x < .5:
        me = r.choice(["", ".", "."])
    elif x < .7:
        me = r.choice(list(t.ids))
        me = me if me.startswith(t.dir) else t.dir
    elif x < .75:
        me = "/" + r.choice(t.dirs)
    else:
        me = "/".join(r.choice(names + ["..", "a", "none"]) if names else "a" for _ in range(r.randint(1, 2)))
    me = Path(me)
    if r.random() < .04:
        pat = r.choice(["", "/", ".", "./", "/a", "//a", "./.", "'", "/**"])
    else:
        pat = "/".join(r.choice(names) if names and r.random() < .3 else r.choice(SEGS) for _ in range(r.choice([1, 1, 2, 2, 3, 4])))
        if r.random() < .75:
            # from a path that is there
            here = [os.path.relpath(p, me) for p in t.ids if p.startswith(t.dir + "/")] or ["a"]
            segs = r.choice(here).split("/")
            for i, x in enumerate(segs):
                y = r.random()
                if y < .35:
                    segs[i] = r.choice(["*", "**", "?" * len(x), x[:1] + "*", "*" + x[-1:], "[" + x[:1] + "]*", "[!" + x[:1] + "]*", "[!q]" + x[1:], x.swapcase(), x[:-1] + "[a-z]", x[:1] + "[" + x[1:] + "]", "**/" + x, x + "/.."])
            pat = "/".join(segs) + r.choice(["", "", "", "/", "/*", "/**", "/**/", "//"])
    kw = {}
    if r.random() < .4:
        kw["case_sensitive"] = r.choice([True, False, None])
    if r.random() < .35:
        kw["recurse_symlinks"] = r.choice([True, False]) if not t.round else False
    c = {"mod": "textlibs", "fn": "plg.glob", "nodes": t.nodes, "root": 0, "cwd": t.ids[cwd], "self": cps(str(me)), "pat": cps(pat), "case": kw.get("case_sensitive"), "links": kw.get("recurse_symlinks", False)}
    try:
        out = list(me.glob(pat, **kw))
        assert all(type(p) is PosixPath for p in out)
        c["_py"] = {"ok": [cps(str(p)) for p in out]}
    except Exception as e:
        assert len(e.args) == 1
        c["_py"] = {"exc": type(e).__name__, "msg": cps(e.args[0])}
    c["_text"] = [str(me), pat, str(kw), len(c["_py"].get("ok", []))]
    n = len(c["_py"]["ok"]) if "ok" in c["_py"] else c["_py"]["exc"]
    n = n if type(n) is str or n < 2 else "more"
    HOW[str(n)] = HOW.get(str(n), 0) + 1
    return c


HOW = {}


def agree(py, lean):
    return py == lean


if __name__ == "__main__":
    common.agree = agree
    atexit.register(lambda: print("paths given:", sorted(HOW.items()), file=__import__("sys").stderr))
    common.main(gen, lambda c: c["_py"])
