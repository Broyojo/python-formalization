"""Differential test: bodies of the text libraries run on actual values, lean/PyLean/TextLibs/Rt.

Each case calls the function of CPython with real arguments (real files in a fresh directory
where it reads or writes any) and the mirrored body in the world of actual values.
What CPython gives is noted when the case is made, because the order of os.listdir and of a
set is a part of the input of the model.

Usage: python3 difftest/textlibs_values.py --cases 20000 --seed 1
"""

import io
import mailbox
import os
import shutil
import tarfile
import tempfile
import zipfile

import common

BASE = os.path.expanduser("~/pf/tmp/realtext")
os.makedirs(BASE, exist_ok=True)
DIR = tempfile.mkdtemp(dir=BASE)
os.chdir(DIR)
cp = lambda s: [ord(c) for c in s]


def parts(rng, n=4, first=True):
    c = [rng.choice(["a", "b", "d", "", ".", "..", "a b", "\u00e9", "..a", "x.y"]) for _ in range(rng.randrange(n + 1))]
    return rng.choice(["", "", "", "/", "//", "///"] if first else [""]) + "/".join(c) + rng.choice(["", "", "", "/", "//"])


def link(rng):
    few = [parts(rng, 2) for _ in range(3)]
    ms = []
    for _ in range(rng.randrange(1, 7)):
        ms.append((rng.choice(few), rng.choice("0125"), rng.choice(few + [parts(rng, 3), "a", "", "b"])))
    t = tarfile.TarFile(fileobj=io.BytesIO(), mode="w")
    l = []
    for i, (n, ty, ln) in enumerate(ms):
        x = tarfile.TarInfo(n)
        x.type, x.linkname, x.offset = ty.encode(), ln, 512 * i
        l.append(x)
    t.members, t._loaded = l, True
    k = rng.randrange(len(l))
    return {"members": [[cp(n), ord(ty), cp(ln)] for n, ty, ln in ms], "at": k}, lambda: next(i for i, x in enumerate(l) if x is t._find_link_target(l[k]))


os.makedirs("w/s")
open("w/f", "w").close()
open("w/s/g", "w").close()


def entry(rng):
    up = rng.choice(["", "./", ".//", "s/../", "../w/", "s/..//./", os.path.join(DIR, "w") + "/", "//" + os.path.join(DIR, "w")[1:] + "//"])
    d = rng.random() < 0.4
    p = up + (rng.choice(["s", "s/", "s/.", ".", "s//"]) if d else rng.choice(["f", "s/g", "s//g", "s/./g"]))
    arc = None if rng.random() < 0.4 else parts(rng) + rng.choice(["", "", "", "\0q"])

    def go():
        os.chdir(DIR + "/w")
        try:
            z = zipfile.ZipInfo.from_file(p, arc)
        finally:
            os.chdir(DIR)
        return [cp(z.orig_filename), cp(z.filename)]
    return {"path": cp(p), "arc": None if arc is None else cp(arc), "dir": d}, go


def extract(rng):
    to = rng.choice(["t", "./t", "t/", "t//u", "t/../v", ".", "", DIR + "/t", "//" + DIR[1:] + "/t/", "t/./u/"])
    name = parts(rng)
    skip = rng.random() < 0.4
    if not name:
        name = "a"

    def go():
        os.mkdir("x")
        os.chdir("x")
        try:
            os.makedirs(to or ".", exist_ok=True)
            os.makedirs("t", exist_ok=True)
            f = io.BytesIO()
            with zipfile.ZipFile(f, "w") as z:
                z.writestr("q", b"")
            z = zipfile.ZipFile(f)
            i = z.infolist()[0]
            i.filename = name
            i.orig_filename = "q"
            z._ignore_invalid_names = skip
            r = z._extract_member(i, to, None)
            return None if r is None else cp(r)
        finally:
            os.chdir(DIR)
            shutil.rmtree("x")
            shutil.rmtree(DIR + "/t", ignore_errors=True)
    return {"name": cp(name), "to": cp(to), "skip": skip}, go


def folders(rng, md):
    root = tempfile.mkdtemp(dir=DIR)
    if md:
        b = mailbox.Maildir(root)
    else:
        b = mailbox.MH(root)
    for _ in range(rng.randrange(6)):
        n = rng.choice([".", ""]) + rng.choice(["a", "b", ".c", "d.e", "1", "\u00e9", " "])
        p = os.path.join(root, n)
        if not os.path.lexists(p):
            os.mkdir(p) if rng.random() < 0.6 else open(p, "w").close()
    tree = [[cp(n), os.path.isdir(os.path.join(root, n))] for n in os.listdir(root)]
    r = common.py_result(lambda: [cp(x) for x in b.list_folders()])
    shutil.rmtree(root)
    return {"root": cp(root), "tree": tree}, lambda: r["ok"]


SPECIAL = list(mailbox.Babyl._special_labels)


def babyl(rng):
    ls = [[rng.choice(SPECIAL + ["foo", "bar", "a b", "", "\u00e9\U0001f600", "x,y", "l\nm", "\ud800" if rng.random() < 0.1 else "z", "Unseen"]) for _ in range(rng.randrange(5))] for _ in range(rng.randrange(4))]
    b = mailbox.Babyl.__new__(mailbox.Babyl)
    b._toc, b._labels = {}, dict(enumerate(ls))
    l = b.get_labels()

    def go():
        f = io.BytesIO()

        def pre():
            b._pre_mailbox_hook(f)
            return list(f.getvalue())
        return [[cp(x) for x in l], common.py_result(pre)]
    return {"labels": [[cp(x) for x in y] for y in ls], "order": [cp(x) for x in l]}, go


GEN = {"rt.link": link, "rt.entry": entry, "rt.extract": extract, "rt.maildir": lambda r: folders(r, True), "rt.mh": lambda r: folders(r, False), "rt.babyl": babyl}


def gen_case(rng):
    fn = rng.choice(list(GEN))
    c, go = GEN[fn](rng)
    return {"mod": "textlibs", "fn": fn, **c, "_py": common.py_result(go)}


def run_python(c):
    return c["_py"]


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python)
    finally:
        os.chdir("/")
        shutil.rmtree(DIR)
