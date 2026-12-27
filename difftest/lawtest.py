"""Driver for tests of proved laws on the running CPython, without the model.

A law is a function `law(rng)` that makes one random input of the class that the Lean statement describes, runs the real module and asserts what the statement says."""

import argparse
import random
import sys
import traceback


def main(laws, default_cases=20000):
    ap = argparse.ArgumentParser()
    ap.add_argument("--cases", type=int, default=default_cases)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--law", action="append", help="only this law")
    args = ap.parse_args()
    chosen = {k: v for k, v in laws.items() if not args.law or k in args.law}
    each, bad = -(-args.cases // len(chosen)), 0
    for name, (law, share) in chosen.items():
        n, good = max(1, int(each * share)), 0
        for i in range(n):
            seed = f"{args.seed}/{name}/{i}"
            try:
                law(random.Random(seed))
                good += 1
            except Exception:
                bad += 1
                if bad <= 5:
                    print(f"FAILS {name} for the seed {seed!r}", file=sys.stderr)
                    traceback.print_exc()
        print(f"{name:28s} {good}/{n}")
    print(f"python {sys.version.split()[0]}: {bad} failures")
    sys.exit(1 if bad else 0)
