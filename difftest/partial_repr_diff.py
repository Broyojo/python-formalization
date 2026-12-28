"""repr() of a C functools.partial whose arguments, keys and values run code that changes the keywords while they are shown.

    python3 difftest/partial_repr_diff.py --cases 20000 --seed 1

Each text of an object with code takes the next action of the case: raise, delete a keyword, set one (new or old), ask the repr of the partial
object again, or give it another state. Tags that begin with = are objects without code.
"""

import functools

from common import main

LOG, ACTS, HERE = [], [], [None, None]


class Stop(Exception):
    pass


class Obj:
    def __init__(self, tag):
        self.tag = tag

    def text(self):
        LOG.append(self.tag)
        a = ACTS.pop(0) if ACTS else [None]
        p, kw = HERE
        if a[0] == "raise":
            raise Stop(self.tag)
        if a[0] == "rec":
            return self.tag + repr(p)
        if a[0] == "del":
            kw.pop(obj(a[1]), None)
        elif a[0] == "set":
            kw[obj(a[1])] = obj(a[2])
        elif a[0] == "state":
            p.__setstate__((g, (), {}, None))
        return self.tag


class Key(Obj):
    __str__ = Obj.text

    def __repr__(self):
        raise AssertionError("a key and a module are shown with str")


class Val(Obj):
    __repr__ = Obj.text

    def __str__(self):
        raise AssertionError("a value is shown with repr")

    def __call__(self):
        pass


def g():
    pass


class P(functools.partial):
    pass


PLAIN = {"=7": 7, "='a'": "a", "=None": None, "=Placeholder": functools.Placeholder, "=2.5": 2.5}
OBJS = {}


def obj(tag):
    if tag in PLAIN:
        return PLAIN[tag]
    if tag.startswith("="):
        return tag[1:]
    if tag not in OBJS:
        OBJS[tag] = (Key if tag[0] in "km" else Val)(tag)
    return OBJS[tag]


def gen(rng):
    plain = rng.random() < .4  # all keys are strings, or none
    key = lambda: ("=k" if plain else "k") + str(rng.randrange(14))
    val = lambda: rng.choice(["=7", "='a'", "=None", "=2.5"]) if rng.random() < .3 else f"v{rng.randrange(20)}"
    kw, n = {}, rng.choice([0, 1, 2, 3, 4, 5, 6, 10, 11])
    while len(kw) < n:
        kw[key()] = val()
    act = lambda: rng.choice([[None], [None], ["del", key()], ["del", key()], ["set", key(), val()], ["set", key(), val()], ["set", key(), val()], ["rec"], ["state"], ["raise"] if rng.random() < .3 else [None]])
    args = [rng.choice(["=Placeholder", "a1", "a2", "=7"]) for _ in range(rng.choice([0, 0, 1, 2, 3]))]
    if args and args[-1] == "=Placeholder":
        args.append("=7")
    return {"mod": "corelibs", "fn": "functools.reprC", "args": args, "kw": list(kw.items()), "module": rng.choice(["=a.b", "=", "m", "m"]) if rng.random() < .5 else "=a.b",
            "acts": [act() for _ in range(rng.choice([0, 1, 3, 8, 20, 30]))]}


def run_python(c):
    kw = {}
    for k, v in c["kw"]:
        kw[obj(k)] = obj(v)
    p = P(g)
    p.__setstate__((obj("f"), tuple(map(obj, c["args"])), kw, None))
    P.__module__ = obj(c["module"])
    HERE[:] = p, kw
    LOG.clear()
    ACTS[:] = c["acts"]
    try:
        r = repr(p)
    except Stop as e:
        r = list(e.args)
    log = list(LOG)
    ACTS.clear()
    P.__module__ = "a"
    return {"ok": [log, r, repr(p) == "..."]}


if __name__ == "__main__":
    assert functools.partial.__repr__.__class__.__name__ == "wrapper_descriptor"  # the C class
    main(gen, run_python)
