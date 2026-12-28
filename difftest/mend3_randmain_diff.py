"""random.main(arg_list): what `python -m random` does for a command line.

    python3 difftest/mend3_randmain_diff.py --cases 20000 --seed 1

The real main and _parse_args run on argparse as in climain_diff.py. choice, randint, uniform and _test of the module are replaced by
functions that note the call and give an object or any exception (often a ValueError); in one case of five they are the real choice,
randint and uniform on random.seed(n), with their own refusals. The model has to ask for the same calls in the same order and end alike.
The single argument is often a number at an edge: 0, negative, huge, more than 4300 digits, nan, '1_0', ' 7 '.
"""

import random
import struct

import climain_diff as cli
import common

SINGLE = ["0", "-0", "1", "5", "+3", " 7 ", "1_0", "0.0", "2.5", "nan", "inf", "-inf", "1e400", "1" + "0" * 400, "9" * 5000, "a b  c", "", "  ", "a",
          "\u0663", "x\u2003y", "3.0", "1__0", "0x10", "--"]
NEGATIVE = ["-1", "-5", "-1" + "0" * 400, "-" + "9" * 5000, "-2.5", "-.5"]


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def gen(rng):
    real = rng.random() < 0.2
    k = rng.random()
    run = cli.Run(rng, 0 if real else rng.choice([0, 0, 0.05, 0.3]))
    if k < 0.4:
        args = [rng.choice(SINGLE + NEGATIVE)]
    elif k < 0.5:
        args = [rng.choice(["-i", "--integer", "-f", "--test", "--float", "--int"]), rng.choice(["0", "1", "7", "-3", "0.0", "2.5", "x", "nan"])]
    elif k < 0.55:
        args = [rng.choice(["--test", "-c", "-h", "--test=0", "-i0", "-f0"])]
    elif k < 0.65:
        args = ["-c"] + [rng.choice(SINGLE) for _ in range(rng.randrange(4))]
    elif k < 0.75:
        args = [rng.choice(SINGLE) for _ in range(rng.randrange(4))]
    else:
        args = cli.cli_args(rng, cli.Random.OPTS)
    given = rng.random() < 0.6
    asys = cli.ArgparseSys(run, args if given else ["prog"] + args)
    env = cli.env_of([a for a in args if len(a) < 300])
    env["digits"] = cli.env_of(["".join(sorted(set("".join(args))))])["digits"]
    known = {tuple(p[0]) for p in env["ints"]}
    for a in args:
        try:
            if tuple(cli.cps(a)) not in known:
                env["ints"].append([cli.cps(a), int(a)])
        except ValueError:
            pass
        if len(a) >= 300:
            try:
                env["floats"].append([cli.cps(a), bits(float(a))])
            except ValueError:
                pass
    intfloats = []
    for _, n in env["ints"]:
        try:
            intfloats.append([n, bits(float(n))])
        except OverflowError:
            pass
    old = random.choice, random.randint, random.uniform
    seed = rng.randrange(1000)

    def call(name, f, encode):
        def g(*a):
            args = encode(*a)
            if not real or name == "test":
                if rng.random() < 0.15:
                    def fail():
                        e = ValueError("refused")
                        run.trace.append([name, args, {"e": ["ValueError", "refused"]}])
                        raise e
                    fail()
                return run.do(name, args, (lambda: None) if name == "test" else run.any)
            state = random.getstate()
            random.seed(seed)
            try:
                r = f(*a)
            except Exception as e:
                run.trace.append([name, args, {"e": [type(e).__name__, str(e)]}])
                raise
            finally:
                random.setstate(state)
            r = str(r)
            run.trace.append([name, args, {"v": cli.enc(r)}])
            return r
        return g

    with cli.patched(*cli.argparse_ops(run, asys), (random, "choice", call("choice", old[0], lambda s: [[cli.cps(x) for x in s]])),
                     (random, "randint", call("randint", old[1], lambda a, b: [a, b])),
                     (random, "uniform", call("uniform", old[2], lambda a, b: [a, bits(b)])),
                     (random, "_test", call("test", None, lambda n: [n]))):
        got = cli.finish(run, lambda: random.main(args if given else None), cli.enc)
    return {"mod": "corelibs", "fn": "rand.main", "args": [cli.cps(a) for a in args] if given else None, "trace": run.trace,
            "excargs": run.excargs, "intfloats": intfloats, "splits": [[cli.cps(a), [cli.cps(w) for w in a.split()]] for a in args], **env, "_got": got}


if __name__ == "__main__":
    common.main(gen, lambda c: c["_got"])
