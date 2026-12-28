"""Differential test: _install_loggers and _install_handlers of logging.config on actual registries.

The functions of CPython run on a ConfigParser, a fresh root and Manager, and real handlers; the
mirrored bodies (lean/PyLean/TextLibs/Rt/LogInst.lean, LogHand.lean) get the same sections and
loggers. Compared are the exception with its class and argument, and all the loggers that are left.

Usage: python3 difftest/textlibs_loginst.py --cases 20000 --seed 1
"""

import configparser
import logging
import logging.config
import logging.handlers
import sys
import types

import common

NAMES = ["a", "b", "a.b", "a.b.c", "a-b", "a.c", "ab", "a.bc", "b.a", "a..b", "\u00e9", "a.b.c.d", "a!x"]
LEVELS = ["DEBUG", "INFO", "WARN", "NOTSET", "CRITICAL", "debug", "5", ""]
INTS = ["0", "1", " 7 ", "-1", "x", "1_0", "", "x" * 300, "\u00e9" * 250, "1" * 4300, "1" * 4301, "1" * 4301 + "x", "'" * 199, "a\"'" * 80, "\u0661\u0662", "1.0", "\U0001f600" * 220]


def commas(rng, names):
    sep = lambda: rng.choice([",", ",", ", ", " ,", ",\n "])
    out = ""
    for i, n in enumerate(names):
        out += (sep() if i else rng.choice(["", " "])) + n
    return out


def parser(sects, rng):
    cp = configparser.ConfigParser(interpolation=None)
    if rng.random() < 0.1:
        cp["DEFAULT"]["level"] = "ERROR"
    for n, d in sects.items():
        cp[n] = d
    return cp


def common_part(cp):
    sects = [[n, [[k, cp[n][k]] for k in cp[n]]] for n in cp.sections()]
    ints = []
    for t in {v for _, s in sects for k, v in s if k == "propagate"}:
        try:
            ints.append([t, int(t)])
        except ValueError as e:
            ints.append([t, exc(e)])
    return {"sects": sects, "levels": [[k, v] for k, v in logging._nameToLevel.items()], "ints": ints}


def exc(e):
    if len(e.args) != 1:
        raise e
    return [type(e).__name__, str(e.args[0])]


class Rec(logging.Handler):
    def __init__(self, *args, **kw):
        if "bad" in kw:
            raise ValueError("bad handler")
        super().__init__()
        self.made = (args, kw)


class Mem(logging.handlers.MemoryHandler):
    def __init__(self, *args, **kw):
        super().__init__(1)
        self.made = (args, kw)


MOD = types.ModuleType("textlibs_h")
MOD.Rec, MOD.Mem = Rec, Mem
sys.modules["textlibs_h"] = MOD


def lgr(l, ids):
    if isinstance(l, logging.PlaceHolder):
        return None
    return [l.level, [ids[id(h)] for h in l.handlers], int(l.propagate), int(l.disabled)]


def loggers(rng):
    keep = logging.root, logging.Logger.root, logging.Logger.manager
    root = logging.RootLogger(30)
    logging.root = logging.Logger.root = root
    logging.Logger.manager = root.manager = logging.Manager(root)
    try:
        hs = [logging.Handler() for _ in range(4)]
        ids = {id(h): i for i, h in enumerate(hs)}
        hnames = {"h%d" % i: h for i, h in enumerate(hs[:rng.choice([2, 4, 4, 4])])}
        for n in rng.sample(NAMES, rng.randrange(7)):
            logging.getLogger(n)
        for l in [root, *root.manager.loggerDict.values()]:
            if isinstance(l, logging.Logger):
                l.setLevel(rng.choice([0, 10, 50]))
                l.disabled = rng.random() < 0.3
                l.propagate = rng.random() < 0.6
                for h in rng.sample(hs, rng.randrange(3)):
                    l.addHandler(h)

        def section():
            d = {}
            if rng.random() < 0.6:
                d["level"] = rng.choice(LEVELS[:5]) if rng.random() < 0.96 else rng.choice(LEVELS)
            if rng.random() < 0.98:
                d["handlers"] = commas(rng, [rng.choice(["h0", "h1", "h1", "h2", "h3"]) for _ in range(rng.randrange(4))])
            return d
        listed = ["l%d" % i for i in range(rng.randrange(4))]
        sects = {}
        for n in listed:
            if rng.random() < 0.98:
                d = section()
                if rng.random() < 0.99:
                    d["qualname"] = rng.choice(NAMES) if rng.random() < 0.97 else rng.choice(["", "root"])
                if rng.random() < 0.5:
                    d["propagate"] = rng.choice(INTS[:4]) if rng.random() < 0.85 else rng.choice(INTS)
                sects["logger_" + n] = d
        if rng.random() < 0.98:
            sects["logger_root"] = section()
        listed.insert(rng.randrange(len(listed) + 1), "root" if rng.random() < 0.98 else "l0")
        if rng.random() < 0.05:
            listed.append(rng.choice(listed))
        if rng.random() < 0.99:
            sects["loggers"] = {"keys": commas(rng, listed)} if rng.random() < 0.99 else {}
        cp = parser(sects, rng)
        de = rng.random() < 0.6
        c = {**common_part(cp), "disable": int(de), "handlers": [[n, ids[id(h)]] for n, h in hnames.items()], "root": lgr(root, ids),
             "dict": [[n, lgr(l, ids)] for n, l in root.manager.loggerDict.items()]}
        r = None
        try:
            logging.config._install_loggers(cp, hnames, de)
        except Exception as e:
            r = exc(e)
        c["_py"] = {"ok": [r, lgr(root, ids), [[n, lgr(l, ids)] for n, l in root.manager.loggerDict.items()]]}
        return c
    finally:
        logging.root, logging.Logger.root, logging.Logger.manager = keep


CLASSES = ["textlibs_h.Rec", "Rec_", "textlibs_h.Mem", "Mem_", "nomod_x.C", "Nope", "textlibs_h.Nope", "handlers.Nope"]
VALUES = ["()", "(1,)", "(1, DEBUG)", "{}", "{'x': 1}", "{'bad': 1}", "(undefined,)"]


def handlers(rng):
    logging.Rec_, logging.Mem_ = Rec, Mem
    try:
        fs = {"f0": logging.Formatter(), "f1": logging.Formatter()}
        listed = [rng.choice(["x", "y", "z", "w"]) if rng.random() < 0.2 else n for n in rng.sample(["x", "y", "z", "w"], rng.randrange(5))]
        sects = {}
        for n in set(listed):
            if rng.random() < 0.97:
                d = {}
                if rng.random() < 0.98:
                    d["class"] = rng.choice(CLASSES[:4]) if rng.random() < 0.95 else rng.choice(CLASSES)
                for k, good, bad, p in [("args", VALUES[:3], VALUES[6:], 0.6), ("kwargs", VALUES[3:5], VALUES[3:], 0.5), ("level", LEVELS[:5], LEVELS, 0.5), ("formatter", ["f0", "f1", ""], ["f2"], 0.5), ("target", listed + [""], ["q"], 0.7)]:
                    if rng.random() < p:
                        d[k] = rng.choice(good) if rng.random() < 0.96 else rng.choice(bad)
                sects["handler_" + n] = d
        if rng.random() < 0.99:
            sects["handlers"] = {"keys": commas(rng, listed) if listed else ""} if rng.random() < 0.99 else {}
        cp = parser(sects, rng)
        classes, values, bad = [], [], []
        kinds = [Rec, Mem]
        texts = {v for n in cp.sections() for k, v in cp[n].items() if k == "class"}
        for t in sorted(texts):
            try:
                try:
                    k = eval(t, vars(logging))
                except (AttributeError, NameError):
                    k = logging.config._resolve(t)
                classes.append([t, kinds.index(k)])
            except Exception as e:
                classes.append([t, exc(e)])
        seen = []
        for t in VALUES:
            try:
                seen.append(eval(t, vars(logging)))
                values.append([t, len(seen) - 1])
            except Exception as e:
                values.append([t, exc(e)])
        for i, a in enumerate(seen):
            for j, k in enumerate(seen):
                for m, cls in enumerate(kinds):
                    if isinstance(k, dict):
                        try:
                            cls(*a, **k)
                        except Exception as e:
                            bad.append([m, i, j, *exc(e)])
        c = {**common_part(cp), "classes": classes, "values": values, "bad": bad, "mem": [1], "formatters": [["f0", 0], ["f1", 1]]}
        try:
            d = logging.config._install_handlers(cp, fs)
        except Exception as e:
            c["_py"] = {"ok": [exc(e)]}
            return c
        # a handler whose name came twice is not in the dict: give back all that were made, by the weak map or the targets
        if len(set(n.strip() for n in listed)) != len(listed):
            c["_twice"] = True
        num = {}
        order = [n for i, n in enumerate(listed)]
        for i, n in enumerate(order):
            num[id(d[n])] = max(i, num.get(id(d[n]), 0))
        fid = {id(f): i for i, f in enumerate(fs.values())}
        show = lambda h: [kinds.index(type(h)), seen.index(h.made[0]), seen.index(h.made[1]), h.name, h.level, fid.get(id(h.formatter)), num.get(id(getattr(h, "target", None)))]
        c["_num"] = {n: num[id(h)] for n, h in d.items()}
        c["_py"] = {"ok": [None, [[n, num[id(h)]] for n, h in d.items()], [show(d[n]) if num[id(d[n])] == i else "gone" for i, n in enumerate(order)]]}
        return c
    finally:
        del logging.Rec_, logging.Mem_


GEN = {"loggers": loggers, "handlers": handlers}


def gen_case(rng):
    fn = rng.choice(list(GEN))
    return {"mod": "textlibs", "fn": "li." + fn, **GEN[fn](rng)}


def run_python(c):
    return c["_py"]


def agree(py, lean, plain=common.agree):
    """A handler whose name came again is out of reach afterwards: it is not compared."""
    if len(py["ok"]) == 3 and isinstance(py["ok"][2], list) and "gone" in py["ok"][2] and len(lean["ok"]) == 3:
        lean = {"ok": [*lean["ok"][:2], ["gone" if p == "gone" else l for p, l in zip(py["ok"][2], lean["ok"][2], strict=True)]]}
    return plain(py, lean)


if __name__ == "__main__":
    common.agree = agree
    common.main(gen_case, run_python)
