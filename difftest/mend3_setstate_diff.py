"""Element.__setstate__(d) of _elementtree with an exact dict.

    python3 difftest/mend3_setstate_diff.py --cases 20000 --seed 1

d has 0 to 7 keys: the five names, near misses, other strings and objects that are no strings, in any order. Values: None, numbers, strings,
lists and instances of a list subclass (of Elements, or with something else at any place), dicts, objects whose class has a name of 1 to 300
characters, ASCII or not. Compared: the exception, and by identity tag, text and tail (and whether they are joined), attrib and the children,
of an element that had all of them.
"""

import _elementtree
import _suggestions

import common

NAMES = ["tag", "attrib", "text", "tail", "_children"]
Element = _elementtree.Element


class L(list):
    pass


def gen(rng):
    objs = [{"kind": "none", "name": "NoneType"}]

    def add(o):
        objs.append(o)
        return len(objs) - 1

    def elem():
        return add({"kind": "elem", "name": "Element"})

    def plain():
        k = rng.random()
        if k < 0.3:
            return add({"kind": "int", "name": "int"})
        if k < 0.5:
            return add({"kind": "str", "name": "str"})
        if k < 0.6:
            return add({"kind": "dict", "name": "dict"})
        n = rng.choice([1, 5, 65, 66, 67, 99, 100, 101, 199, 200, 201, 300])
        return add({"kind": "obj", "name": "".join(rng.choice(rng.choice(["ab", "\u00e9\u20ac", "x\U00010437"])) for _ in range(n))})

    def lst():
        items = [elem() for _ in range(rng.choice([0, 1, 2, 3, 5]))]
        if rng.random() < 0.35:
            items.insert(rng.randrange(len(items) + 1), rng.choice([0, plain()]))
        k = rng.choice(["list", "list", "sublist"])
        return add({"kind": k, "name": "list" if k == "list" else "L", "items": items})

    def value(key):
        if key == "_children":
            return lst() if rng.random() < 0.85 else plain()
        if key in ("text", "tail"):
            return rng.choice([lst, plain, lambda: 0])()
        return rng.choice([plain, plain, elem, lst, lambda: 0])()
    init = [add({"kind": "str", "name": "str"}), plain(), plain(), add({"kind": "dict", "name": "dict"})] + [elem() for _ in range(rng.randrange(4))]
    keys = [k for k in NAMES if rng.random() < (0.9 if k == "tag" else 0.6)]
    if rng.random() < 0.25:
        keys += rng.sample(["Tag", "tags", "x", "", "children", "_childre", "attrib ", "\u00e9", "tail\0", "zzzzzzzzzz", 3, None, "b", True], rng.randrange(1, 4))
    rng.shuffle(keys)
    d = [[k, value(k)] for k in keys]
    return {"mod": "textlibs", "fn": "etreeset", "objs": objs, "init": init, "d": [[k if type(k) is str else {"o": repr(k)}, v] for k, v in d],
            "suggest": {k: _suggestions._generate_suggestions(NAMES, k) for k in keys if type(k) is str}}


def run_python(c):
    objs = []
    for o in c["objs"]:
        k = o["kind"]
        objs.append(None if k == "none" else 10**6 + len(objs) if k == "int" else f"s{len(objs)}" if k == "str" else {"n": len(objs)} if k == "dict" else
                    Element("e") if k == "elem" else [objs[i] for i in o["items"]] if k == "list" else L(objs[i] for i in o["items"]) if k == "sublist" else
                    type(o["name"], (), {})())
    init = [objs[i] for i in c["init"]]
    e = Element("t")
    e.tag, e.text, e.tail, e.attrib = init[:4]
    e.extend(init[4:])
    d = {}
    for k, v in c["d"]:
        d[k if type(k) is str else eval(k["o"])] = objs[v]
    err = None
    try:
        assert e.__setstate__(d) is None
    except Exception as x:
        err = [type(x).__name__, str(x)]

    def number(x):
        return next((i for i, o in enumerate(objs) if o is x), None)

    def shown(name):
        """The object, or the exact list of the dict that was joined."""
        try:
            x = getattr(e, name)
            if number(x) != c["init"][1 + (name == "tail")] and type(d.get(name)) is list and x is not d[name]:
                assert x == "".join(d[name])  # the join of one string is that very string
                return [number(d[name]), True]
            return [number(x), False]
        except TypeError as t:
            assert "sequence item" in str(t)
        return [number(d[name]), True]
    a = e.attrib
    if number(a) is None:
        assert a == {}
    return {"ok": {"err": err, "tag": number(e.tag), "text": shown("text"), "tail": shown("tail"), "attrib": number(a), "children": [number(x) for x in e]}}


if __name__ == "__main__":
    common.main(gen, run_python)
