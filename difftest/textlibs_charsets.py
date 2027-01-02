"""Differential test of the table encodings of Lib/encodings (lean/PyLean/TextLibs/Chs).

    python3 difftest/textlibs_charsets.py --cases 50000 --seed 1

The first cases of each run are one for each file: each of the 256 bytes decoded alone, with the text of the error, and every one of
the 0x110000 characters encoded. The others are random: inputs of many kinds, errors, error handlers from a script, and for the
incremental classes an instance whose errors is any object or was deleted. The objects are those of unicodeobj_wrap_diff.py.
"""

import codecs
import importlib
import json
import mmap
import sys
import warnings
from pathlib import Path

import common
import unicodeobj_diff as U
import unicodeobj_wrap_diff as W

LIB = Path(codecs.__file__).parent / "encodings"
MODS = [p.stem for p in sorted(LIB.glob("*.py")) if "charmap_decode" in p.read_text(encoding="utf-8") and p.stem != "charmap"]
M = {n: importlib.import_module("encodings." + n) for n in MODS}


def mapped(data, closed=False):
    m = mmap.mmap(-1, len(data))
    m[:] = data
    if closed:
        m.close()
    return m


W.ODD["mmap"] = lambda: mapped(b"ab\x81\xff")
W.ODD["mmapclosed"] = lambda: mapped(b"ab", True)
BARE = {n: [b for b in range(256) if m.decoding_table[b] == "\ufffe"] for n, m in M.items()}
OTHER = [0xfffe, 0xffff, 0xd800, 0xdc81, 0xdcff, 0x1f600, 0x10ffff, 0x80, 0x81, 0xff, 0x100, 0x20ac, 0x2122, 0x3b1, 0x416, 0x627, 0xfe8e]
state = {"sweep": 0}


def seen(d):
    """What the interpreter says of the object; an mmap is asked for its buffer alone."""
    if not d["k"].startswith("mmap"):
        return W.seen(d)
    o = W.build(d)
    return {"tp": "mmap.mmap", "none": False, "kind": d["k"], "buf": W.ask(lambda: memoryview(o), lambda m: list(bytes(m)))}


def one(m, b):
    try:
        t, n = m.Codec().decode(bytes([b]))
        assert n == 1
        return [ord(c) for c in t]
    except UnicodeDecodeError as e:
        return f"{type(e).__name__}: {e}"


def sweep(m):
    runs = []
    codecs.register_error("chs_runs", lambda e: (runs.append((e.start, e.end)), ("", e.end))[1])
    out, n = m.Codec().encode("".join(map(chr, range(0x110000))), "chs_runs")
    assert n == 0x110000
    good, at = [], 0
    for a, b in runs:
        good += range(at, a)
        at = b
    good += range(at, 0x110000)
    assert len(good) == len(out)
    return {"dec": [one(m, b) for b in range(256)], "enc": [[c, b] for c, b in zip(good, out)]}


def gen_case(rng):
    if state["sweep"] < len(MODS):
        state["sweep"] += 1
        return {"mod": "textlibs", "fn": "chs.sweep", "file": MODS[state["sweep"] - 1]}
    f = rng.choice(MODS)
    fn = rng.choice(["encode", "decode", "incEncode", "incDecode"])
    c = {"mod": "textlibs", "fn": "chs." + fn, "file": f}
    m = M[f]
    if fn.endswith("ecode"):
        pool = lambda: rng.choice(BARE[f]) if BARE[f] and rng.random() < .25 else rng.randrange(256)
        raw = {"k": rng.choice(["b", "b", "b", "bsub", "ba", "mv", "mvs"]), "v": [pool() for _ in range(rng.choice([0, 1, 2, 3, 5, 9]))]}
        if rng.random() < .04:
            raw = {"k": "str", "v": [97]}
    else:
        bad = rng.choice([0, .1, .1, .4])
        raw = {"k": rng.choice(["str", "str", "strsub"]), "v": [rng.choice(OTHER) if rng.random() < bad else ord(rng.choice(m.decoding_table)) for _ in range(rng.choice([0, 1, 2, 3, 5, 9]))]}
        c["names"] = U.char_names(raw["v"])
    if rng.random() < .06:
        raw = {"k": rng.choice(list(W.ODD))}
    errors = W.errors(rng) if rng.random() < .8 else None
    if fn.startswith("inc"):
        c["cls"] = rng.choice(["IncrementalEncoder", "IncrementalDecoder", "K", "é" * 60])
    c["dscript"] = [U.gen_dec_step(rng) for _ in range(rng.randrange(1, 5))]
    c["escript"] = [U.gen_enc_step(rng) for _ in range(rng.randrange(1, 5))]
    c["raw"], c["rawe"] = raw, errors
    c["input"], c["errors"] = seen(raw), errors and seen(errors)
    return c


def run_python(c):
    m = M[c["file"]]
    fn = c["fn"][4:]
    if fn == "sweep":
        return {"ok": sweep(m)}
    d, e = U.dec_handler(c["dscript"]), U.enc_handler(c["escript"])
    codecs.register_error("uo_cb", lambda x: d(x) if isinstance(x, UnicodeDecodeError) else e(x))
    input, errors = W.build(c["raw"]), c["rawe"] and W.build(c["rawe"])
    enc = fn.endswith("ncode")
    val = (lambda t: list(t)) if enc else (lambda t: [ord(x) for x in t])
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        if fn in ("encode", "decode"):
            args = (input,) if c["rawe"] is None else (input, errors)
            return common.py_result(lambda: (lambda r: [val(r[0]), r[1]])(getattr(m.Codec(), fn)(*args)))
        base = m.IncrementalEncoder if enc else m.IncrementalDecoder
        o = type(c["cls"], (base,), {})(errors)
        if c["rawe"] is None:
            del o.errors
        before = dict(vars(o))
        r = common.py_result(lambda: val(getattr(o, "encode" if enc else "decode")(input, *[[], [True], [W.ODD["boolbad"]()]][len(c["dscript"]) % 3])))
        assert before == vars(o)
        return r


if __name__ == "__main__":
    common.main(gen_case, run_python)
