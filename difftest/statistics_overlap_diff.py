"""Difftest of statistics.NormalDist.overlap (Lib/statistics.py:1298-1330): the generator and the runner of the statistics
part of corelibs_diff.py on this method alone: means and deviations of every size, zeros, infinities, NaN, equal deviations.

Run: python3 difftest/statistics_overlap_diff.py --cases 20000 --seed 1
"""

import os

os.environ["CALSTAT_FNS"] = "s.nd.overlap"
os.environ["CALSTAT_CAL_SHARE"] = "0"

import common  # noqa: E402
import corelibs_diff as cd  # noqa: E402


def gen(rng):
    c = cd.calstat_gen(rng)
    return {"mod": "corelibs", **c}


if __name__ == "__main__":
    common.main(gen, cd.calstat_run, default_cases=20000)
