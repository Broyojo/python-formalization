"""`py_make_scanner` (Lib/json/scanner.py), `_colorize_json` and `main` (Lib/json/tool.py) on scripted objects and streams
(scripted.py), against ScanObj.lean, ToolObj.lean and ToolMain.lean."""

import json
import json.scanner
import json.tool
import sys
import types

import common
import scripted as X
from scripted import I, T, cps, dec, g_act, g_raise, g_val, step
from json_diff import float_table, gen_doc, rand_val_json, tool_text

WORDS = ["null", "true", "false", "NaN", "Infinity", "-Infinity", "nul", "tru", "nullx", "fals", "Na", "Infinit", "-Infinit",
         "0", "-0", "12", "-", "1.5", "1.", "1e5", "1E+", "-2.50e-07", "01", "1.5e", ".5", "+1", '"', '"a"', "{", "{}", "[", "[1]",
         "x", "é", "١", " ", "n", "t", "f", "N", "I"]


class F:
    """A scripted stream."""

    def __init__(self, n):
        self.n = n

    def read(self):
        return step("read", self)

    def readlines(self):
        return step("readlines", self)

    def close(self):
        step("close", self)

    def __enter__(self):
        step("enter", self)

    def __exit__(self, *exc):
        step("exit", self)

    def write(self, t):
        step("write", self, t)


ENC = X.enc


def enc(v):
    return {"e": v.n} if type(v) is F else ENC(v)


X.enc = enc


def scripted_open(path, mode="r", encoding=None):
    assert encoding == "utf-8" and mode in "rw"
    r = step("open", path, mode == "w")
    return F(object.__getattribute__(r, "n"))


def gen_scan(rng, c):
    s = "".join(rng.choice(["", "", " ", "a"]) + rng.choice(WORDS) for _ in range(rng.randint(0, 3)))
    k = rng.randint(-len(s) - 2, len(s) + 2) if rng.random() < 0.5 else 0
    idx = I(k)
    r = rng.random()
    if r < 0.06:
        idx = I(rng.choice(X.HUGE))
    elif r < 0.14:
        idx = g_val(rng)
    string = T(s)
    r = rng.random()
    if r < 0.12:
        string = rng.choice([{"e": 20}, {"e": 20}, {"e": 20}, g_val(rng), {"b": list(s.encode())}, {"l": [T(x) for x in s]}])
    c.update(s=string, idx=idx)
    p = 0.99 if rng.random() < 0.8 else 0.85
    tape = [{"ret": {"e": k + 1}} if rng.random() < p else g_act(rng) for k in range(11)]
    if string == {"e": 20}:
        # the character, the comparisons with it, and the slices
        tape.append({"ret": T(rng.choice('"{[ntfNI-1x'))} if rng.random() < 0.7 else g_act(rng, 0.8))
        for _ in range(8):
            tape.append(rng.choice([{"ret": rng.random() < 0.3}, {"ret": T(rng.choice(WORDS))}, g_act(rng)]))
    if type(idx) is dict and "e" in idx:
        tape += [{"ret": I(rng.randint(-2, 4))} if rng.random() < 0.8 else g_act(rng) for _ in range(5)]
    tape += [g_act(rng, 0.8) for _ in range(4)]
    c["tape"] = tape


def g_theme(rng, tape, n):
    """What a theme gives for `n` spans."""
    p = 1 if rng.random() < 0.8 else 0.9
    for _ in range(n):
        for _ in range(2):
            v = {"ret": T(rng.choice(["<", ">", ""]))} if rng.random() < 0.85 else {"ret": rng.choice([None, True, I(7), {"e": 5}])}
            tape.append(v if rng.random() < p else g_raise(rng))
            if v == {"ret": {"e": 5}}:
                tape.append({"ret": T("[")} if rng.random() < 0.9 else g_act(rng))


def shown(tape):
    """`f"{x}"` of a tuple, a list or bytes, whose text the model does not have, becomes one of None."""
    return [{"ret": None} if a.get("ret") is not None and type(a["ret"]) is dict and set(a["ret"]) & {"t", "l", "b"} else a
            for a in tape]


def gen_main(rng, c):
    lines = rng.random() < 0.45
    if lines:
        docs = [rng.choice([json.dumps(rand_val_json(rng, 1), ensure_ascii=rng.random() < 0.5)] * 6 + [gen_doc(rng), "", "nul"])
                for _ in range(rng.randint(0, 3))]
        floats = [f for d in docs for f in float_table(d + "\n")]
        inp = {"l": [T(d + "\n") for d in docs]}
    else:
        text = json.dumps(rand_val_json(rng, 0), ensure_ascii=rng.random() < 0.5) if rng.random() < 0.85 else tool_text(rng)
        inp, floats = T(text), float_table(text)
    infile = rng.choice(["-", "-", "in", "a b", ""])
    outfile = rng.choice([None, None, "out", "-", "in"])
    if outfile is not None and infile == "" or infile.startswith("--"):
        infile = "in"
    color = rng.random() < 0.4
    p = 1 if rng.random() < 0.6 else 0.93
    ok = lambda v: {"ret": v} if rng.random() < p else g_raise(rng)
    tape = []
    if infile != "-":
        tape.append(ok({"e": 3}))
    tape.append(ok(inp))
    if infile != "-":
        tape.append(ok(None))
    if outfile is not None:
        tape.append(ok({"e": 4}))
    tape += [ok(None), ok(color)]
    if color:
        tape.append(ok(rng.choice([{"e": 5}] * 9 + [None, {"t": []}, T("a")])))
        spans = []
        g_theme(rng, spans, 6)
        tape += shown(spans)
    else:
        tape += [ok(None) for _ in range(rng.choice([0, 3, 12]))]
    c.update(infile=cps(infile), outfile=None if outfile is None else cps(outfile), tape=tape, json_lines=lines,
             sort_keys=rng.random() < 0.3, ensure_ascii=rng.random() < 0.6, compact=rng.random() < 0.2,
             lim=4300, indent=rng.choice([4, 4, 0, 2, -1, "\t", None]), floats=floats, color=0, strict_out=False)


def gen_case(rng):
    fn = rng.choice(["scan", "scan", "scan", "colorize", "main", "main"])
    c = {"mod": "json", "fn": "any." + fn, "lim": rng.choice([0, 640, 4300, 4300])}
    if fn == "scan":
        gen_scan(rng, c)
    elif fn == "colorize":
        s = rng.choice([gen_doc(rng), tool_text(rng), "".join(rng.choice(WORDS + ['\\"', "\\\n", ":", "\\"]) for _ in range(6))])
        tape = []
        g_theme(rng, tape, 8)
        c.update(s=cps(s), theme={"e": 9} if rng.random() < 0.95 else g_val(rng), tape=shown(tape))
    else:
        gen_main(rng, c)
    return c


def argv(c):
    s = lambda k: "".join(map(chr, c[k]))
    out = ["json.tool"]
    out += ["--sort-keys"] * c["sort_keys"] + ["--no-ensure-ascii"] * (not c["ensure_ascii"]) + ["--json-lines"] * c["json_lines"]
    if c["compact"]:
        out.append("--compact")
    elif c["indent"] is None:
        out.append("--no-indent")
    elif c["indent"] == "\t":
        out.append("--tab")
    else:
        out.append(f"--indent={c['indent']}")
    if c["outfile"] is not None:
        return out + [s("infile"), s("outfile")]
    return out + ([] if s("infile") == "-" else [s("infile")])


def run_main(c):
    t = json.tool
    old = sys.argv, t.sys, t.can_colorize, t.get_theme
    sys.argv = argv(c)
    t.sys = types.SimpleNamespace(stdin=F(1), stdout=F(2))
    t.open = scripted_open
    t.can_colorize = lambda file: step("can_colorize", file)
    t.get_theme = lambda tty_file: types.SimpleNamespace(syntax=step("theme", tty_file))
    try:
        return X.run(c, t.main)
    finally:
        sys.argv, t.sys, t.can_colorize, t.get_theme = old
        del t.open


def run_python(c):
    if c["fn"] == "any.scan":
        return X.run(c, lambda: json.scanner.py_make_scanner(X.Ext(0))(dec(c["s"]), dec(c["idx"])))
    if c["fn"] == "any.colorize":
        return X.run(c, lambda: json.tool._colorize_json("".join(map(chr, c["s"])), dec(c["theme"])), cps)
    return run_main(c)


if __name__ == "__main__":
    common.main(gen_case, run_python)
