"""Differential test: Lib/http/cookiejar.py (and Lib/urllib/error.py, response.py, robotparser.py) against lean/PyLean/CoreLibs/NetMod. See corelibs_net_steps.py for how the functions run: each alone, with every operation on a value as a scripted step. No network, file or clock is used.

Usage: python3 difftest/corelibs_net.py --cases 20000 --seed 1
"""

import http.cookiejar
import urllib.error
import urllib.response
import urllib.robotparser

import common
import corelibs_net_steps as N
from steplib import LEFT, S

MORE = {"SystemExit": SystemExit, "GeneratorExit": GeneratorExit, "KeyError": KeyError, "AttributeError": AttributeError, "TypeError": TypeError, "urllib.error.HTTPError": urllib.error.HTTPError, "urllib.error.URLError": urllib.error.URLError}


def module(module, volatile=(), skip=(), **c):
    """All functions of the file; an argument with a default is left out in two cases of five."""
    N.xclasses(module, *MORE.items())
    m = N.Module(module, volatile, skip=skip)
    for k, f in m.fns.items():
        args = lambda f=f: [LEFT if i in f.left and S.rng.random() < .4 else N.val() for i in range(len(f.names))]
        m.case(k, args, weight=1 + len(m.trees[k]) // 800, **{"raises": ["OSError", "ValueError", "KeyboardInterrupt", "AttributeError", "KeyError", "TypeError"], **c.get(k, {})})
    return m


cj = module(http.cookiejar, volatile=("debug", "logger"))
er, rs = module(urllib.error), module(urllib.response)
rp = module(urllib.robotparser, **{"RobotFileParser.read": {"raises": ["urllib.error.HTTPError", "urllib.error.HTTPError", "OSError"]}})
gen_case = N.make("netmod", cj=cj, er=er, rs=rs, rp=rp)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
