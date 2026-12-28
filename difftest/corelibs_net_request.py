"""Differential test: Lib/urllib/request.py against lean/PyLean/CoreLibs/NetMod. See corelibs_net_steps.py for how the functions run: each alone, with every operation on a value as a scripted step. No network, file or clock is used.

Five functions are not modelled yet and are left out: SKIP.

Usage: python3 difftest/corelibs_net_request.py --cases 20000 --seed 1
"""

import socket
import urllib.request

import common
import corelibs_net_steps as N
from corelibs_net import MORE, module
from steplib import LEFT, S

SKIP = ("FTPHandler.ftp_open", "ftpwrapper.retrfile", "ftpwrapper.endtransfer", "ftpwrapper.real_close", "_proxy_bypass_macosx_sysconf")
WINDOWS = ("getproxies_registry", "proxy_bypass_registry")
MORE |= {"socket.gaierror": socket.gaierror, "UnicodeEncodeError": UnicodeEncodeError, "AssertionError": AssertionError}
GAI = {"raises": ["socket.gaierror", "socket.gaierror", "OSError", "AttributeError", "UnicodeEncodeError"]}
rq = module(urllib.request, ("FileHandler.names", "http.client.HTTPConnection.debuglevel", "http.client.HTTPSConnection.debuglevel"), SKIP + WINDOWS, **{"FileHandler.get_names": GAI, "_is_local_authority": GAI, "thishost": GAI})
gen_case = N.make("netmod", rq=rq)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
