"""Differential test of Lib/uuid.py against lean/PyLean/CoreLibs/UuidMod/.

Usage: python3 difftest/corelibs_uuid_diff.py [--cases N] [--seed S]

`init`, `from_int`, `setstate`: every property of the UUID, or the exception; the texts are made from the grammar and then damaged. `calls`: some calls one after the other of the
generators and of getnode, with the clock, the random numbers, the hash functions and the functions of `_uuid` replaced; any of them may raise. `search`, `stdout`, `mac`: the search
for an address in the output of commands, with os.environ, shutil.which, Popen and the socket functions replaced. `main` records the real argparse as climain_diff.py does.
"""

import contextlib
import hashlib
import os
import random
import shutil
import socket
import subprocess
import time
import uuid

import climain_diff as C
import common

FUNCS = ("uuid1", "uuid3", "uuid4", "uuid5", "uuid6", "uuid7", "uuid8")
C.MODES = FUNCS
OPTS = ["-u", "--uuid", "-n", "--namespace", "-N", "--name", "-C", "--count", "-h", "--help"]
cps = C.cps
SAFE = [None, 0, -1]
M = "corelibs"


def bits(rng, n):
    """Numbers of n bits and their neighbours."""
    return rng.choice([0, 1, (1 << n) - 1, 1 << (n - 1), rng.getrandbits(n), rng.getrandbits(n), rng.getrandbits(n), rng.getrandbits(max(n // 2, 1))])


def near(rng, n):
    return rng.choice([bits(rng, n)] * 12 + [-1, 1 << n, (1 << n) + 1, -(1 << n), rng.getrandbits(n + 9), -rng.getrandbits(n)])


def full(rng):
    """An int with a chosen version and variant."""
    n = rng.getrandbits(128) if rng.random() < .8 else bits(rng, 128)
    if rng.random() < .6:
        n = n & ~(0xf << 76) | rng.choice([1, 3, 4, 5, 6, 6, 7, 7, 8, 0, 15]) << 76
        n = n & ~(0xe << 60) | rng.choice([8, 8, 8, 10, 0, 12, 14]) << 60
    return n


def out(f, enc=lambda v: v):
    try:
        return enc(f())
    except Exception as e:
        return {"e": [type(e).__name__, str(e)]}


def describe(u):
    def st(d):
        return [d["int"], [d["is_safe"]] if "is_safe" in d else None]
    return [u.int, u.is_safe.value, out(lambda: u.bytes, list), out(lambda: u.bytes_le, list), out(lambda: u.hex, cps), out(lambda: str(u), cps), out(lambda: u.urn, cps),
            out(lambda: repr(u), cps), list(u.fields), u.time_low, u.time_mid, u.time_hi_version, u.clock_seq_hi_variant, u.clock_seq_low, u.node, u.time, u.clock_seq,
            u.variant, u.version, hash(u), int(u), out(lambda: setattr(u, rng_name(u), 1)), st(u.__getstate__())]


def rng_name(u):
    return ["x", "int", "is_safe"][hash(u) % 3]


def klass(rng):
    return uuid.UUID if rng.random() < .7 else type(rng.choice(["U", "\u00c9t\u00e9", "UUID'"]), (uuid.UUID,), {})


def hex_text(rng):
    t = str(uuid.UUID(int=full(rng)))
    if rng.random() < .4:
        t = t.replace("-", "")
    if rng.random() < .3:
        t = t.upper()
    t = rng.choice(["", "", "", "urn:uuid:", "urn:", "uuid:", "{", "{urn:uuid:", "uuurn:rn:id:", "}{"]) + t + rng.choice(["", "", "", "}", "}}", "{"])
    if rng.random() < .5:
        for _ in range(rng.randint(1, 3)):
            i = rng.randrange(len(t) + 1)
            x = rng.choice(["_", "-", "+", " ", "\u0663", "\uff11", "g", "0x", "0X", "\u2003", "\x1f", "{", "urn:", "", "\ud800", "\u00e9", "\0", "'", "\n"])
            t = t[:i] + x + t[i + rng.choice([len(x), len(x), 0, 1]):]
    elif rng.random() < .2:
        h = "%032x" % rng.getrandbits(128)
        t = rng.choice(["+" + h[1:], "-" + h[1:], "0x" + h[2:], "+0x" + h[3:], " " + h[1:], h[:-1] + " ", h[:5] + "_" + h[6:], h[:5] + "__" + h[7:], "_" + h[1:], "0x_" + h[3:], "\u0660" + h[1:],
                        "-" + "0" * 31, " " * 32, "0" * 31, "0" * 33, "0_" * 16, "\u3000" + h[1:]])
    return t


def value(f, enc=lambda v: v):
    try:
        return {"ok": enc(f())}
    except Exception as e:
        return {"exc": type(e).__name__, "msg": str(e)}


def init(rng):
    cls, kw, c = klass(rng), {}, {"mod": M, "fn": "uuid.init"}
    c["cls"] = cps(cls.__name__)
    kinds = ["hex", "hex", "hex", "bytes", "bytes_le", "fields", "int"]
    for k in {rng.choice(kinds) for _ in range(rng.choice([1] * 20 + [0, 2, 3]))}:
        if k == "hex":
            kw[k] = hex_text(rng)
            c[k] = cps(kw[k])
        elif k == "int":
            kw[k] = c[k] = near(rng, 128) if rng.random() < .3 else full(rng)
        elif k == "fields":
            f = [near(rng, n) if rng.random() < .3 else rng.getrandbits(n) for n in (32, 16, 16, 8, 8, 48)]
            f = f if rng.random() < .9 else (f + [1])[:rng.choice([0, 5, 7])]
            kw[k] = rng.choice([list, tuple])(f)
            c[k] = f
        else:
            b = full(rng).to_bytes(16)
            b = b if rng.random() < .85 else (b + b)[:rng.choice([0, 1, 15, 17, 32])]
            if rng.random() < .1:
                kw[k] = rng.choice([bytearray, list, tuple])(b)
                c[k] = {"len": len(b), "repr": repr(kw[k])}
            else:
                kw[k] = b
                c[k] = list(b)
    if rng.random() < .35:
        kw["version"] = c["version"] = rng.choice([1, 2, 3, 4, 5, 6, 7, 8, 8, 0, 9, -1, 1 << 70])
    c["is_safe"] = rng.choice(SAFE)
    if c["is_safe"] is not None or rng.random() < .5:
        kw["is_safe"] = uuid.SafeUUID(c["is_safe"])
    return c | {"_got": value(lambda: cls(**kw), describe)}


def from_int(rng):
    cls, n = klass(rng), near(rng, 128)
    return {"mod": M, "fn": "uuid.from_int", "cls": cps(cls.__name__), "int": n, "_got": value(lambda: cls._from_int(n), describe)}


def setstate(rng):
    cls, d, c = klass(rng), {}, {"mod": M, "fn": "uuid.setstate"}
    c["cls"] = cps(cls.__name__)
    if rng.random() < .95:
        d["int"] = c["int"] = near(rng, 128) if rng.random() < .6 else full(rng)
        if rng.random() < .1:
            d["int"] = c["int"] = -full(rng)
    if rng.random() < .6:
        d["is_safe"] = rng.choice([None, 0, -1, 1, 5, -2])
        c["safe"] = [d["is_safe"]]
    u = object.__new__(cls)
    r = out(lambda: u.__setstate__(d))
    s = getattr(u, "is_safe", None)
    return c | {"_got": {"ok": [r, getattr(u, "int", None), None if s is None else [s.value], None if r else describe(u)]}}


def compare(rng):
    a = full(rng)
    b = rng.choice([a, a + 1, a - 1, full(rng), None])
    x = uuid.UUID(int=0)
    object.__setattr__(x, "int", a)
    y = uuid.UUID(int=0)
    object.__setattr__(y, "int", b)
    if b is None:
        y = rng.choice([a, str(x), None, 1.5])
    r = [getattr(x, f"__{n}__")(y) for n in ("eq", "lt", "gt", "le", "ge")]
    return {"mod": M, "fn": "uuid.compare", "a": a, "b": b, "_got": {"ok": [None if v is NotImplemented else v for v in r]}}


# ---- calls that are replaced ----------------------------------------------------------------------------------------------------------------

class Script:
    def __init__(self, rng, perr, classes):
        self.rng, self.perr, self.classes, self.trace, self.n = rng, perr, classes, [], 0

    def do(self, name, args, val, enc=lambda v: v, perr=None):
        if self.rng.random() < (self.perr if perr is None else perr):
            self.n += 1
            e = self.rng.choice(self.classes)
            e = e(f"m{self.n}") if e is not subprocess.TimeoutExpired else SubTimeout(f"m{self.n}")
            self.trace.append([name, args, {"e": ["TimeoutExpired" if type(e) is SubTimeout else type(e).__name__, str(e)]}])
            raise e
        try:
            v = val()
        except Exception as e:
            self.trace.append([name, args, {"e": [type(e).__name__, str(e)]}])
            raise
        self.trace.append([name, args, {"v": enc(v)}])
        return v


class SubTimeout(subprocess.TimeoutExpired):
    def __init__(self, m):
        super().__init__("c", 1)
        self.m = m

    def __str__(self):
        return self.m


MISSING = object()


@contextlib.contextmanager
def patched(*ps):
    old = [(o, n, o.__dict__.get(n, MISSING)) for o, n, _ in ps]
    try:
        for o, n, v in ps:
            if v is MISSING:
                if n in o.__dict__:
                    delattr(o, n)
            else:
                setattr(o, n, v)
        yield
    finally:
        for o, n, v in reversed(old):
            if v is MISSING:
                if n in o.__dict__:
                    delattr(o, n)
            else:
                setattr(o, n, v)


class Digest:
    def __init__(self, b):
        self.b = b

    def digest(self):
        return self.b


def calls(rng):
    s = Script(rng, rng.choice([0, 0, .1, .4]), [OSError, ValueError, NotImplementedError, RuntimeError, KeyboardInterrupt, SystemExit])
    base = rng.choice([0, 1766791234567890123, 1766791234567890123, rng.getrandbits(62), 1 << 60])
    clock = [base]
    step = rng.choice([1, 100, 1000, 10 ** 6, 10 ** 7])

    def tick():
        clock[0] += rng.choice([0, 0, 1, step, step, -step, 3 * step, -50 * step])
        return clock[0]
    rare = rng.random() < .1

    def take(n):
        return rng.choice([bytes(n), b"\xff" * n]) if rng.random() < .15 else rng.randbytes(n)
    os_name = rng.choice(["posix", "posix", "nt", "java"])
    count = rng.randint(0, 3)
    getters = [lambda i=i: s.do("getter", [i], lambda: rng.choice([None, None, near(rng, 48), bits(rng, 48), 0, -1, 1 << 48])) for i in range(count)]
    getters = {"posix": [uuid._unix_getnode], "nt": [uuid._windll_getnode]}.get(os_name, []) + getters
    c = {"mod": M, "fn": "uuid.calls", "safe": rng.random() < .4, "create": rng.random() < .4, "stable": rng.random() < .6, "getters": count, "os": os_name}
    last_ms = rng.choice([None, base // 10 ** 6, base // 10 ** 6 + 5, base // 10 ** 6 - 5, 2 ** 48 - 1, 2 ** 48])
    last = rng.choice([None, None, base // 100 + 0x01b21dd213814000 + rng.randint(-3, 3), 2 ** 60 - 1])
    c["vars"] = [rng.choice([None, None, None, near(rng, 48)]), last, rng.choice([None, last]), last_ms, rng.choice([0, 5, 2 ** 41, 2 ** 42 - 1, 2 ** 42 - 2, bits(rng, 42)])]
    names = ("_node", "_last_timestamp", "_last_timestamp_v6", "_last_timestamp_v7", "_last_counter_v7")

    def odd16():
        return take(rng.choice([15, 17, 0])) if rare else take(16)
    ps = [(time, "time_ns", lambda: s.do("time_ns", [], tick)), (os, "urandom", lambda n: s.do("urandom", [n], lambda: take(n), list)),
          (random, "getrandbits", lambda k: s.do("getrandbits", [k], lambda: near(rng, k))),
          (hashlib, "md5", lambda b, usedforsecurity: Digest(s.do("md5", [list(b)], lambda: MD5(b, usedforsecurity=False).digest(), list))),
          (hashlib, "sha1", lambda b, usedforsecurity: Digest(s.do("sha1", [list(b)], lambda: SHA1(b, usedforsecurity=False).digest(), list))),
          (uuid, "bytes", lambda t, enc: s.do("encode", [cps(t)], lambda: t.encode(enc), list)),
          (uuid, "_generate_time_safe", (lambda: s.do("time_safe", [], lambda: (odd16(), rng.choice([0, -1, None, 1, 7])), lambda v: [list(v[0]), v[1]])) if c["safe"] else None),
          (uuid, "_UuidCreate", (lambda: s.do("create", [], odd16, list)) if c["create"] else None),
          (uuid, "_has_stable_extractable_node", c["stable"]), (uuid, "_GETTERS", getters)] + [(uuid, n, v) for n, v in zip(names, c["vars"])]
    pick = rng.choice([FUNCS, ("uuid7",), ("uuid6",), ("uuid1", "getnode"), ("getnode", "_random_getnode", "_unix_getnode", "_windll_getnode", "_uuid7_get_counter_and_tail")])
    c["calls"], got = [], []
    with patched(*ps):
        for _ in range(rng.randint(1, 5)):
            n, s.trace = rng.choice(pick), []
            enc = describe if n in FUNCS else (list if n.startswith("_uuid7") else (lambda v: v))
            if n in ("uuid3", "uuid5"):
                ns = uuid.UUID(int=full(rng))
                nm = rng.choice(["python.org", "", "\u00e9\U0001f600", "a\ud800", b"python.org", b"", b"\xff"])
                args, enc_args = (ns, nm), [ns.int, list(nm) if type(nm) is bytes else {"s": cps(nm)}]
            elif n in ("uuid1", "uuid6"):
                args = enc_args = [rng.choice([None, None, near(rng, 48)]), rng.choice([None, None, near(rng, 14)])]
            elif n == "uuid8":
                args = enc_args = [rng.choice([None, near(rng, k)]) for k in (48, 12, 62)]
            else:
                args = enc_args = []
            try:
                r = enc(getattr(uuid, n)(*args))
            except BaseException as e:
                r = {"e": [type(e).__name__, str(e)]}
            got.append([r, [getattr(uuid, v) for v in names]])
            c["calls"].append([n, enc_args, s.trace])
    return c | {"_got": {"ok": got}}


MD5, SHA1 = hashlib.md5, hashlib.sha1


# ---- the search for an address --------------------------------------------------------------------------------------------------------------

def mac(rng, delim=None):
    b = bytes([rng.choice([0, 2, 0x52, 0x54, 0xfa, 0xfe, 0x10, 1])]) + (rng.randbytes(5) if rng.random() < .9 else bytes(5))
    if rng.random() < .1:
        b = bytes(6)
    d = delim or rng.choice([":", ":", ":", ".", "-"])
    f = rng.choice(["%02x", "%02x", "%x", "%02X"])
    w = d.join(f % x for x in b)
    if rng.random() < .3:
        i = rng.randrange(len(w) + 1)
        w = w[:i] + rng.choice(["_", "+", "-", "g", ":", ".", "", "0", "0x", "\xe9", "fe80::"]) + w[i + rng.choice([0, 1]):]
    return w


KEYS = ["hwaddr", "ether", "address:", "lladdr", "link/ether", "lan0", "Address", "10.0.0.1", "(10.0.0.1)", "HWaddr", "Ether"]


def output(rng, delim, table):
    if rng.random() < (.9 if table else .1):  # columns
        head = ["Name", "Mtu", "Network", "Address", "Ipkts"]
        rng.random() < .3 and rng.shuffle(head)
        rows = [head] + [["en0", "1500", rng.choice(["link#2", ""]), rng.choice([mac(rng, delim), "fe80::1", "10.0.0.1"]), "12"] for _ in range(rng.randint(0, 4))]
    else:
        def words():
            if rng.random() < .5:  # a keyword with an address near it
                return rng.choice([[k, m], [m, k], [k, "at", m]]) if (k := rng.choice(KEYS), m := mac(rng, delim)) else []
            return [rng.choice([rng.choice(KEYS), mac(rng, delim), "eth0:", "at", "UP", "1", "ff"]) for _ in range(rng.randint(0, 3))]
        rows = [words() + words() for _ in range(rng.randint(0, 5))]
    text = "".join(rng.choice(["", "", "\t", " "]) + rng.choice([" ", "  ", "\t", "\x0b"]).join(r) + rng.choice(["\n", "\n", "\n", " \r\n", "\n\n", "\x0c\n"]) for r in rows)
    return text[:len(text) - rng.choice([0, 0, 1])].encode("latin-1")


class Env:
    def __init__(self, s, d):
        self.s, self.d = s, d

    def look(self):
        return self.s.do("environ", [], lambda: self.d, lambda d: [[cps(k), cps(v)] for k, v in d.items()])

    def get(self, k, default=None):
        return self.look().get(k, default)

    def keys(self):
        return self.look().keys()

    def __getitem__(self, k):
        return self.d[k]


class Proc:
    def __init__(self, s, i, b, true):
        self.s, self.i, self.b, self.true = s, i, b, true

    def __bool__(self):
        return self.true

    def communicate(self):
        return self.s.do("communicate", [self.i], lambda: self.b, list), None


def machine(rng, c, body):
    """Runs `body` with the commands replaced; adds what the model needs to `c`."""
    s = Script(rng, rng.choice([0, 0, 0, .05, .2]), [OSError, FileNotFoundError, PermissionError, subprocess.SubprocessError, subprocess.TimeoutExpired, ValueError, RuntimeError, KeyboardInterrupt])
    delim = rng.choice([":", ":", ":", "."])
    sep = rng.choice([":", ":", ";"])
    env = {k: v for k, v in [("PATH", rng.choice(["/bin", "/bin:/x", "", ":", "a;b"])), ("LC_ALL", "de"), ("HOME", "/h")] if rng.random() < .7}
    c |= {"delim": ord(delim), "short": rng.random() < .4, "defpath": cps("/d:/e"), "pathsep": ord(sep), "hasip": rng.random() < .9}
    texts = [output(rng, delim, c.get("name") in ("under", "_netstat_getnode")) for _ in range(2)]
    procs = [0]

    def popen(command, stdout, stderr, env):
        assert stdout == subprocess.PIPE and stderr == subprocess.DEVNULL and type(command) is tuple
        procs[0] += 1
        true = rng.random() < .97
        p = Proc(s, procs[0], rng.choice(texts), true)
        return s.do("popen", [[cps(x) for x in command], [[cps(k), cps(v)] for k, v in env.items()]], lambda: p, lambda p: p.i if true else None)
    ps = [(os, "environ", Env(s, env)), (os, "defpath", "/d:/e"), (os, "pathsep", sep),
          (shutil, "which", lambda n, path: s.do("which", [cps(n), cps(path)], lambda: "/sbin/" + n if rng.random() < .9 else None, lambda v: v if v is None else cps(v))),
          (subprocess, "Popen", popen), (socket, "gethostname", lambda: s.do("hostname", [], lambda: "h", cps)),
          (socket, "gethostbyname", (lambda h: s.do("ip", [cps(h)], lambda: "10.0.0.1", cps)) if c["hasip"] else MISSING),
          (os, "fsencode", lambda t: s.do("fsencode", [cps(t)], lambda: t.encode(), list)), (uuid, "_MAC_DELIM", delim.encode()), (uuid, "_MAC_OMITS_LEADING_ZEROES", c["short"])]
    with patched(*ps):
        try:
            r = body()
        except BaseException as e:
            r = {"e": ["TimeoutExpired" if type(e) is SubTimeout else type(e).__name__, str(e)]}
    return c | {"trace": s.trace, "_got": {"ok": [r, None]}}


def search(rng):
    n = rng.choice(["near", "near", "under", "_ifconfig_getnode", "_ip_getnode", "_arp_getnode", "_lanscan_getnode", "_netstat_getnode"])
    c = {"mod": M, "fn": "uuid.search", "name": n}
    if n == "near":
        keys = [rng.choice(KEYS[:9]) for _ in range(rng.randint(1, 5))]
        k, i = rng.choice([("add", 1), ("add", 2), ("add", -1), ("const", -1), ("const", 0), ("const", -3), ("add", 0)])
        arg = rng.choice(["", "-a"])
        c["args"] = [cps("cmd"), cps(arg), [cps(x) for x in keys], k, i]
        return machine(rng, c, lambda: uuid._find_mac_near_keyword("cmd", arg, [x.encode() for x in keys], (lambda _: i) if k == "const" else (lambda j: i + j)))
    if n == "under":
        h = rng.choice(["Address", "Address", "Name", "Ipkts", "address", "x"])
        c["args"] = [cps("cmd"), cps("-i"), cps(h)]
        return machine(rng, c, lambda: uuid._find_mac_under_heading("cmd", "-i", h.encode()))
    return machine(rng, c, getattr(uuid, n))


def stdout(rng):
    args = [rng.choice(["", "-a", "b c"]) for _ in range(rng.choice([0, 1, 1, 2]))]

    def body():
        r = uuid._get_command_stdout("cmd", *args)
        return None if r is None else list(r.read())
    return machine(rng, {"mod": M, "fn": "uuid.stdout", "args": [cps("cmd")] + [cps(a) for a in args]}, body)


def parse_mac(rng):
    d, short = rng.choice([":", ":", "."]), rng.random() < .4
    w = mac(rng, d if rng.random() < .9 else None).encode("latin-1")
    with patched((uuid, "_MAC_DELIM", d.encode()), (uuid, "_MAC_OMITS_LEADING_ZEROES", short)):
        r = uuid._parse_mac(w)
    return {"mod": M, "fn": "uuid.mac", "delim": ord(d), "short": short, "word": list(w), "_got": {"ok": None if r is None else [r, uuid._is_universal(r)]}}


# ---- the command line -----------------------------------------------------------------------------------------------------------------------

def cli_args(rng, opts):
    if rng.random() < .25:
        return OLD_ARGS(rng, opts)
    a = []
    if rng.random() < .85:
        f = rng.choice(FUNCS + ("uuid3", "uuid5", "uuid3", "uuid5", "uuid2", "uuid", ""))
        a += rng.choice([["-u", f], ["--uuid", f], ["--uuid=" + f], ["-u" + f], ["--uu", f]])
    if rng.random() < .8:
        a += [rng.choice(["-n", "--namespace"]), rng.choice(["@dns", "@url", "@oid", "@x500", "@dn", "", "it's", hex_text(rng), hex_text(rng), str(uuid.UUID(int=full(rng)))])]
    if rng.random() < .8:
        a += [rng.choice(["-N", "--name"]), rng.choice(["python.org", "", "\u00e9", "x y"])]
    if rng.random() < .5:
        a += [rng.choice(["-C", "--count", "--co"]), rng.choice(["0", "1", "2", "3", "-1", "x", "\u0663", " 2 "])]
    return a


OLD_ARGS, C.cli_args = C.cli_args, cli_args


def main_case(rng):
    def run_it(run, asys, args):
        def gen(name):
            return lambda *a: run.do("gen", [cps(name), [a[0].int, cps(a[1])] if a else None], run.obj)
        ps = [(uuid, n, gen(n)) for n in FUNCS] + [(uuid, "print", lambda o: run.do("print", [C.enc(o)], lambda: None))]
        with C.patched(*C.argparse_ops(run, asys)), patched(*ps):
            return C.finish(run, uuid.main)
    c = C.argparse_case(rng, M, "uuid.main", OPTS, lambda run, asys, args: run_it(run, asys if args is None else C.ArgparseSys(run, ["prog"] + args), None))
    return c | {"args": None}


def gen(rng):
    k = rng.random()
    if k < .001:
        return {"mod": M, "fn": "uuid.parser", "_got": C.real_parser(uuid.main)}
    for p, f in [(.3, init), (.33, from_int), (.38, setstate), (.4, compare), (.62, calls), (.78, search), (.82, stdout), (.88, parse_mac), (1, main_case)]:
        if k < p:
            return f(rng)


if __name__ == "__main__":
    common.main(gen, C.run_python)
