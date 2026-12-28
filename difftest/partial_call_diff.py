"""The call of a C functools.partial with stored arguments, placeholders and keywords, and keys whose __hash__ changes the stored keywords.

    python3 difftest/partial_call_diff.py --cases 20000 --seed 1

Keys with ! are of a subclass of str; each hash of one takes the next action of the case: raise, delete a stored keyword or set one. The log
has the hashes in their order, those of the dictionary of the called function at the end among them. Where the C code would write or read
cells that it does not have (undefined behaviour), which a small simulation of the sizes finds, the call is not made and the outcome is
"undefined". A call of a method gives PY_VECTORCALL_ARGUMENTS_OFFSET, with the object as the first argument.
"""

import functools
import types

from common import main

LOG, ACTS, HERE = [], [], [None]


class Stop(Exception):
    pass


def act(kw):
    a = ACTS.pop(0) if ACTS else [None]
    if a[0] == "raise":
        return True
    if a[0] == "del":
        kw.pop(a[1], None)
    elif a[0] == "set":
        kw[a[1]] = a[2]


class S(str):
    __eq__ = str.__eq__

    def __hash__(self):
        if HERE[0] is not None:
            LOG.append(str(self))
            if act(HERE[0]):
                raise Stop(str(self))
        return str.__hash__(self)


def f(*a, **k):
    HERE[0] = None
    return a, k


def key(t):
    return S(t[1:]) if t.startswith("!") else t


def gen(rng):
    plain = rng.random() < .3
    name = lambda: rng.choice("abcdefgh")
    val = lambda: str(rng.randrange(30))
    kw = {}
    for _ in range(rng.choice([0, 0, 1, 2, 3, 4, 8, 12])):
        kw[name()] = val()
    kwds = {}
    for _ in range(rng.choice([0, 0, 1, 2, 3, 5, 8])):
        kwds[name()] = val()
    args = [rng.choice(["Placeholder", "x", "y", "z"]) for _ in range(rng.choice([0, 0, 1, 1, 2, 3, 5]))]
    if args and args[-1] == "Placeholder":
        args[-1] = "x"
    offset = rng.random() < .5
    act = lambda: rng.choice([[None], [None], ["del", name()], ["set", name(), val()], ["set", name(), val()], ["raise"] if rng.random() < .3 else [None]])
    return {"mod": "corelibs", "fn": "functools.callC", "args": args, "kw": list(kw.items()), "pos": [val() for _ in range(rng.choice([0, 1, 1, 2, 3, 6]) or offset)],
            "kwds": [[("" if plain or rng.random() < .3 else "!") + k, v] for k, v in kwds.items()], "offset": offset, "acts": [act() for _ in range(rng.choice([0, 1, 2, 4, 12]))]}


def undefined(c, kw):
    """Whether the cells of the names are not all written, or more than all"""
    n, tail, merged = len(kw), 0, None
    if not n or len(c["pos"]) < c["args"].count("Placeholder"):
        return False
    ACTS[:] = c["acts"]
    for k, v in c["kwds"]:
        t = k.lstrip("!")
        if k != t and act(kw):
            return False
        if t not in kw:
            tail += 1
            continue
        merged = dict(kw) if merged is None else merged
        if k != t and act(kw):
            return False
        merged[t] = v
    size = len(kw if merged is None else merged)
    return not n <= size <= n + tail


def run_python(c):
    if undefined(c, dict(c["kw"])):
        return {"ok": "undefined"}
    kw = dict(c["kw"])
    p = functools.partial(f)
    p.__setstate__((f, tuple(functools.Placeholder if a == "Placeholder" else a for a in c["args"]), kw, None))
    kwds = {key(k): v for k, v in c["kwds"]}
    pos = c["pos"]
    LOG.clear()
    ACTS[:] = c["acts"]
    HERE[0] = kw
    try:
        if c["offset"]:
            r = types.MethodType(p, pos[0])(*pos[1:], **kwds)
        else:
            r = p(*pos, **kwds)
        r = [list(r[0]), [[str(k), v] for k, v in r[1].items()]]
    except (Stop, TypeError) as e:
        r = [type(e).__name__, *e.args]
    HERE[0] = None
    return {"ok": [list(LOG), r, [list(p) for p in kw.items()]]}


if __name__ == "__main__":
    assert type(functools.partial.__call__).__name__ == "wrapper_descriptor"  # the C class
    main(gen, run_python)
