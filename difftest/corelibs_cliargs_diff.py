"""Differential test of `_default_mime_types` and `_parse_args` of Lib/mimetypes.py against lean/PyLean/CoreLibs/MimeMod/.

Usage: python3 difftest/corelibs_cliargs_diff.py [--cases N] [--seed S]

`parse_args` records the runs of the real argparse as climain_diff.py does: every operation of the world may raise, and the model has to ask for the same
operations in the same order. `known` compares guesses with the real default tables.
"""

import mimetypes
import posixpath

import climain_diff as C
import common

OPTS = ["-e", "--extension", "-l", "--lenient", "-h", "--help"]
REAL = mimetypes.MimeTypes()
NAMES = ["suffix_map", "_suffix_map_default", "encodings_map", "_encodings_map_default", "types_map", "_types_map_default", "common_types", "_common_types_default"]
EXTS = [*REAL.suffix_map, *REAL.encodings_map, *REAL.types_map[True], *REAL.types_map[False], ".x", ""]


def defaults(rng):
    old = [{rng.choice("ab"): "v"} for _ in range(rng.randint(1, 4))]
    names = [rng.randrange(len(old)) for _ in NAMES]
    c = {"mod": "corelibs", "fn": "mimetypes.defaults", "names": names, "old": [[list(p) for p in d.items()] for d in old]}
    saved = [getattr(mimetypes, n) for n in NAMES]
    try:
        for n, i in zip(NAMES, names):
            setattr(mimetypes, n, old[i])
        assert mimetypes._default_mime_types() is None
        got = [getattr(mimetypes, n) for n in NAMES]
    finally:
        for n, d in zip(NAMES, saved):
            setattr(mimetypes, n, d)
    dicts = list(old)
    for d in got:
        if not any(d is e for e in dicts):
            dicts.append(d)
    c["_got"] = {"ok": [[next(i for i, e in enumerate(dicts) if e is d) for d in got], [[list(p) for p in d.items()] for d in dicts]]}
    return c


def known(rng):
    def case(e):
        return rng.choice([e, e, e.upper(), e.title(), e.lower()])
    path = rng.choice(["f", "d/f", "a.b/f", ".f", "", "f.txt"]) + "".join(case(rng.choice(EXTS)) for _ in range(rng.choice([1, 1, 2, 3])))
    strict = rng.random() < .5
    return {"mod": "corelibs", "fn": "mimetypes.known", "path": path, "strict": strict, "_got": {"ok": list(REAL._guess_file_type(path, strict, posixpath.splitext))}}


def parse_args(rng):
    def run_it(run, asys, args):
        with C.patched(*C.argparse_ops(run, asys)):
            return C.finish(run, lambda: mimetypes._parse_args(args), lambda r: [[[k, C.aval(v)] for k, v in vars(r[0]).items()], C.cps(r[1])])
    return C.argparse_case(rng, "corelibs", "mimetypes.parse_args", OPTS, run_it)


def gen(rng):
    k = rng.random()
    if k < .005:
        return defaults(rng)
    if k < .3:
        return known(rng)
    if k < .301:
        return {"mod": "corelibs", "fn": "mimetypes.parser", "_got": C.real_parser(lambda: mimetypes._parse_args([]))}
    return parse_args(rng)


if __name__ == "__main__":
    common.main(gen, C.run_python)
