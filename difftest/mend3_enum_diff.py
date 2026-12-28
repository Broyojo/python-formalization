"""E[name] and len(E) (Lib/enum.py:800-804, :812-816) for class statements with random names, plain ones and others,
sometimes one twice.

A body is plain if every line makes a member or an alias. Both sides say which bodies are plain: Python by looking at the class that the
statement gives, Lean by `Mend.PlainName` and `Mend.plainValue`."""

import enum

import common

NAMES = ["A", "B", "C", "a", "é", "x_", "_x", "_x_", "__x", "x__", "__x__", "_", "__", "___", "____", "_____", "_a_b_", "__a_b__", "mro", "",
         "_E__p", "_E__p_", "_E__p__", "_E__", "_E_p", "_EE__q", "_EE__q__", "name", "value", "x y", "_1_", "__1__", "___a__", "keys", "E"]


class Descr:
    def __get__(self, obj, cls=None):
        return 5


def gen(r):
    plain = [n for n in NAMES if not n.startswith("_") and n not in ("", "mro")] + ["_x", "x__", "_E_p", "__x"]
    pool = NAMES if r.random() < 0.4 else plain
    names = r.sample(pool, r.randint(0, min(6, len(pool))))

    def value():
        k = r.random()
        if k < 0.5:
            return r.choice([1, 2, 3, 0, -1, 10 ** 30])
        if k < 0.65:
            return r.choice(["s", "", "é"])
        if k < 0.75:
            return [r.randrange(2) for _ in range(r.randrange(3))]
        if k < 0.85:
            return {"obj": r.randrange(2)}
        if k < 0.95 or pool is plain:
            return {"list": r.randrange(2)}
        return r.choice([{"nonmember": 1}, {"descr": 0}])
    return {"mod": "corelibs", "fn": "enumdc.mend_names", "cls": r.choice(["E", "E", "EE"]), "body": [[n, value()] for n in names],
            "keys": [r.choice(names + NAMES) for _ in range(4)]}


def run_python(c):
    objs = [object(), object()]

    def value(v):
        if isinstance(v, list):
            return tuple(v)
        if isinstance(v, dict):
            (k, x), = v.items()
            return {"obj": lambda: objs[x], "list": lambda: [x], "nonmember": lambda: enum.nonmember(x), "descr": Descr}[k]()
        return v
    ns = enum.EnumType.__prepare__(c["cls"], (enum.Enum,))
    try:
        for n, v in c["body"]:
            ns[n] = value(v)
        cls = enum.EnumType(c["cls"], (enum.Enum,), ns)
    except (ValueError, TypeError):
        return {"ok": "not plain"}
    if any(n not in cls.__members__ for n, _ in c["body"]):
        return {"ok": "not plain"}
    out = []
    for k in c["keys"]:
        try:
            out.append(["ok", cls[k].name])
        except Exception as e:
            assert e.args == (k,)
            out.append([type(e).__name__, k])
    return {"ok": [len(cls), out]}


if __name__ == "__main__":
    common.main(gen, run_python)
