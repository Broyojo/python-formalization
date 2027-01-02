"""The small functions of Modules/main.c: lean/PyLean/CoreLibs/Mrs against the C functions.

A case is one call with a config and what each outside call answers. The answer, what is written through a pointer, and the calls with their arguments in order are compared."""

import common
import corelibs_cln

shim = corelibs_cln.build("corelibs_mrs_shim")
COUNT = {}


def gen_case(rng):
    f = rng.choice(["signals", "code", "stdin", "print", "exit", "importer", "importer", "importer", "path", "path", "header", "header", "readline", "readline", "readline", "inspect"])
    some = lambda p, v: v if rng.random() < p else 0
    env = [rng.choice([0, 0, 0, 0, 1, -1]), some(.7, rng.choice([1, 2])), some(.7, 5), some(.7, 6), int(rng.random() < .4), rng.choice([0, 1, 3, 130, -1]), rng.choice([7, 7, 7, 0, -1]), rng.choice([0, 0, -1, 1]), some(.8, 8), rng.choice([0, 0, -1, 1]), some(.8, 9),
           rng.choice([4, 4, 1000, 0])]
    config = [some(.2, 1), some(.2, 2), some(.2, 3), *(some(p, rng.choice([1, 2, -1])) for p in (.3, .3, .2, .3, .7, .2))]
    return dict(mod="corelibs", fn="mrs.run", f=f, env=env, version=rng.choice(["3.15.2 (main)", "3", ""]), platform=rng.choice(["linux", "darwin", "%s"]), config=config, x=rng.choice([0, 1, 1, 2]), y=rng.randrange(1, 4))


def run_python(c):
    r, log = shim.run(c["f"], tuple(c["env"]), c["version"], c["platform"], tuple(c["config"]), c["x"], c["y"])
    k = "%s %s %s" % (c["f"], r.split()[0], " ".join(l.split()[0] for l in log))
    COUNT[k] = COUNT.get(k, 0) + 1
    return {"ok": "; ".join([r, *log])}


if __name__ == "__main__":
    try:
        common.main(gen_case, run_python, 3000)
    finally:
        for k, n in sorted(COUNT.items()):
            print("%7d %s" % (n, k))
