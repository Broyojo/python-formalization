"""Differential test of Lib/getopt.py against lean/PyLean/CoreLibs/GetoptObj/.

Usage: python3 difftest/corelibs_getopt_diff.py [--cases N] [--seed S]
"""

import getopt
import os

import common


class Raises:
    def startswith(self, *a):
        raise ValueError("s")

    def __eq__(self, other):
        raise RuntimeError("eq")

    def __bool__(self):
        raise ValueError("b")

    __hash__ = None


class Quiet:
    """No option in any test, but its truth raises."""

    def startswith(self, *a):
        return False

    def __eq__(self, other):
        return False

    def __getitem__(self, i):
        return None

    def __bool__(self):
        raise ValueError("b")

    __hash__ = None


OBJS = [5, 0, None, b"-a", b"", ["-"], [], Raises(), Quiet()]


def dec(x):
    return x if type(x) is str else OBJS[x["o"]]


def enc(x):
    if type(x) is str:
        return x
    return {"o": next(i for i, o in enumerate(OBJS) if o is x)}


class BadIter:
    def __iter__(self):
        yield "a"
        raise ValueError("it")


def longs(j):
    if j is None:
        return BadIter()
    if type(j) is str:
        return j
    return iter([dec(x) for x in j])


class E(getopt.GetoptError):
    def __init__(self, fail, *a):
        object.__setattr__(self, "log", [])
        object.__setattr__(self, "fail", fail)
        super().__init__(*a)

    def __setattr__(self, n, v):
        if len(self.log) == self.fail:
            raise ValueError("set")
        self.log.append([n, v])
        object.__setattr__(self, n, v)


def run(c):
    fn = c["fn"].split(".")[1]
    try:
        if fn == "init":
            a = [c["msg"]] + ([c["opt"]] if "opt" in c else [])
            e = E.__new__(E, "before")
            try:
                e.__init__(c["fail"], *a)
                exc = None
                log = e.log + [["args", list(e.args)]]
                assert str(e) == c["msg"] and e.msg == c["msg"] and e.opt == c.get("opt", "")
            except ValueError as x:
                exc, log = str(x), e.log
                assert e.args == ("before",)
            return {"ok": [exc, log[::-1]]}
        if fn == "shorthas":
            return {"ok": getopt.short_has_arg(chr(c["c"]), c["shorts"])}
        if fn == "longhas":
            return {"ok": list(getopt.long_has_args(c["text"], [dec(x) for x in c["longs"]]))}
        args = [dec(x) for x in c["args"]]
        keep = list(args)
        if fn == "longs":
            o, a = getopt.do_longs([], c["text"], [dec(x) for x in c["longs"]], args)
        elif fn == "shorts":
            o, a = getopt.do_shorts([], c["text"], c["shorts"], args)
        elif fn == "getopt":
            o, a = getopt.getopt(args, c["shorts"], longs(c["longs"]))
        else:
            os.environ.pop("POSIXLY_CORRECT", None)
            if c["posix"]:
                os.environ["POSIXLY_CORRECT"] = "1"
            elif len(args) % 2:
                os.environ["POSIXLY_CORRECT"] = ""
            o, a = getopt.gnu_getopt(args, c["shorts"], longs(c["longs"]))
        assert len(keep) == len(args) and all(x is y for x, y in zip(keep, args))
        return {"ok": [[[n, enc(v) if n is not None else [enc(x) for x in v]] for n, v in o], [enc(x) for x in a]]}
    except getopt.GetoptError as e:
        assert str(e) == e.msg and e.args == (e.msg, e.opt)
        return {"ok": {"getopt": [e.msg, e.opt]}}
    except Exception as e:
        return {"ok": {"exc": type(e).__name__, "msg": str(e.args[0])}}


NAMES = ["a", "ab", "abc", "b", "foo", "foobar", "for", "", "é", "a-b"]


def gen(rng):
    fn = rng.choice(["getopt", "getopt", "gnu", "gnu", "gnu", "longs", "shorts", "longhas", "shorthas", "init"])
    c = {"mod": "corelibs", "fn": "getopt." + fn}
    pick = lambda alphabet, n: "".join(rng.choice(alphabet) for _ in range(rng.randint(0, n)))
    p = rng.choice([0, 0, 0, .1, .3])

    def item(s):
        return {"o": rng.randrange(len(OBJS))} if rng.random() < p else s()

    def word():
        k = rng.random()
        if k < .3:
            return "-" + pick("abc:é-", 4)
        if k < .65:
            n = rng.choice(NAMES)
            return "--" + n[: rng.randint(0, len(n))] + rng.choice(["", "", "=", "=x", "=?", "=-a=b", "?"])
        if k < .72:
            return "--"
        return rng.choice(["-", "", "x", "a b", "+a", "=", "x-", "--"])

    shorts = "".join(rng.choice("abcé") + rng.choice(["", "", ":", "::", ":::"]) for _ in range(rng.randint(0, 4)))
    if rng.random() < .3:
        shorts = rng.choice(["-", "+", ":", "--", "-+", "+-", "::"]) + shorts
    if rng.random() < .1:
        shorts = pick("ab:-+", 5)
    c["shorts"] = shorts
    ls = [item(lambda: rng.choice(NAMES) + rng.choice(["", "", "=", "=?", "=?", "?"])) for _ in range(rng.randint(0, 5))]
    if fn in ("getopt", "gnu"):
        k = rng.random()
        if k < .05:
            ls = None
        elif k < .15:
            ls = rng.choice(NAMES) + rng.choice(["", "=", "=?"])
        c["posix"] = rng.random() < .25
    c["longs"] = ls
    c["args"] = [item(word) for _ in range(rng.randint(0, 6))]
    c["text"] = pick("abcé:-", 4) if fn == "shorts" else word()[2:] if rng.random() < .9 else pick("ab=?", 4)
    c["c"] = ord(rng.choice("abc:é-"))
    if fn == "init":
        c["msg"] = word()
        if rng.random() < .7:
            c["opt"] = word()
        c["fail"] = rng.randint(0, 4)
    return c


if __name__ == "__main__":
    common.main(gen, run)
