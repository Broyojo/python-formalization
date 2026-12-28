"""Cases of the small functions of subprocess, threading, concurrent.futures and email on actual values, see corelibs_values.py

The first argument of some is an `Env`: what the outsides (a decoder, repr(), the names of signals, the CPUs) say for the other arguments, asked here of the real ones."""

import os
import signal
import subprocess
import sys
import threading
import types
from concurrent.futures import thread
from contextlib import contextmanager
from email import charset, header, headerregistry

from valueslib import Obj, mutate, word


def env(**fields):
    return Obj("Env", fields)


@contextmanager
def patched(where, **new):
    """The attributes `new` of `where` for a moment"""
    old = {k: where.__dict__[k] for k in new}
    try:
        for k, v in new.items():
            setattr(where, k, v)
        yield
    finally:
        for k, v in old.items():
            setattr(where, k, v)


# subprocess

def decode_args(rng):
    data = b"".join(rng.choice([b"\r", b"\n", b"\r\n", b"a", b"\xc3\xa9", b"\xff", b"\r\r\n", b"\0"][: rng.choice([4, 8])]) for _ in range(rng.randrange(9)))
    enc, err = rng.choice(["utf-8", "ascii", "latin-1", "utf-16-le"]), rng.choice(["strict", "strict", "replace", "ignore", "surrogateescape"])
    try:
        dec = data.decode(enc, err)
    except UnicodeError as e:
        dec = (type(e).__name__, str(e))
    return env(dec=dec), data, enc, err


def popen(**attrs):
    p = object.__new__(subprocess.Popen)
    p.__dict__.update(attrs)
    return p


def optim(e):
    with patched(subprocess, sys=types.SimpleNamespace(flags=types.SimpleNamespace(optimize=e.fields["opt"]))):
        return subprocess._optim_args_from_interpreter_flags()


def command(rng):
    out, code = word(rng, "ab \n\n", 7), rng.choice([0, 0, 1, 2, 127, 255])
    return env(out=(out, code) if code else out), "printf %s '" + out + "'; exit " + str(code)


def reprs(*values):
    return [(v, repr(v)) for v in values]


SIGNALS = {int(s): s.name for s in signal.Signals}


def some_args(rng):
    return rng.choice([lambda: word(rng, "ls -a'\"\n\u00e9", 12), lambda: ["ls"] * rng.randrange(30), lambda: ("a'", word(rng, "xy\"", 70)), lambda: [], lambda: word(rng, "ab", 60), lambda: b"ls"])()


def failure(rng):
    code, cmd = rng.choice([0, 1, 255, -9, -15, -1, -64, -65, -33, -1000, 10**30, -(10**30), rng.randrange(-70, 5)]), some_args(rng)
    return env(sig=SIGNALS, rp=reprs(cmd, -code)), Obj("CalledProcessError", {"cmd": cmd, "returncode": code})


def done(rng):
    out = lambda: rng.choice([None, None, "", b"", "a\n", b"\xff"])
    a, r, o, e = some_args(rng), rng.choice([0, 1, -9, None]), out(), out()
    return env(rp=reprs(a, r, o, e)), Obj("CompletedProcess", {"args": a, "returncode": r, "stdout": o, "stderr": e})


def process(rng):
    r, a = rng.choice([None, 0, -9, 255]), some_args(rng)
    if rng.random() < .5:
        a = "x" * max(0, rng.randrange(78, 84) - len(f"<Popen: returncode: {r} args: ''>"))
    return env(rp=reprs(a)), Obj("Popen", {"returncode": r, "args": a})


# threading and concurrent.futures

def dicts(rng):
    def one(k):
        return {i + k: rng.choice(["a", "b", i]) for i in range(rng.choice([0, 0, 1, 2, 5]))}
    return one(0), one(rng.choice([0, 100]))


def with_dicts(f):
    def call(active, limbo):
        with patched(threading, _active=active, _limbo=limbo):
            return f()
    return call


def pool_args(rng):
    return (env(cpus=rng.choice([None, 0, 1, 2, 27, 28, 29, 64, 10**20]), counter=rng.choice([0, 1, 12, 10**9])), rng.choice([None, None, 0, -1, 1, 5, 33, 10**20, -(10**20)]), rng.choice([None, "", "p", "\u00e9 0"]))


def pool(e, workers, prefix):
    with patched(os, process_cpu_count=lambda: e.fields["cpus"]), patched(thread.ThreadPoolExecutor, _counter=staticmethod(lambda: e.fields["counter"])):
        p = thread.ThreadPoolExecutor(workers, *([] if prefix is None else [prefix]))
        return p._max_workers, p._thread_name_prefix


class Flag:
    def __init__(self, x):
        self.is_set = self.is_done = lambda: x


class Worker(threading.Thread):
    pass


def some_thread(rng):
    init, started, done, daemon = rng.random() < .9, *(rng.random() < .5 for _ in range(3))
    cls, ident, name = rng.choice([threading.Thread, Worker]), rng.choice([None, 0, 1, 140000000000001]), word(rng, "T-1 %s()", 6)
    t = object.__new__(cls)
    t.__dict__.update(_initialized=init, _started=Flag(started), _os_thread_handle=Flag(done), _daemonic=daemon, _ident=ident, _name=name)
    return (Obj("Thread", {"__class__": Obj("type", {"__name__": cls.__name__}), "_initialized": init, "_started": Obj("Event", {"flag": started}), "_os_thread_handle": Obj("handle", {"done": done}), "_daemonic": daemon, "_ident": ident, "_name": name}, t),)


FNS = {
    "Thread.__repr__": (some_thread, lambda t: repr(t.real)),
    "_translate_newlines": (decode_args, lambda e, *a: subprocess._translate_newlines(*a)),
    "Popen._translate_newlines": (decode_args, lambda e, *a: popen()._translate_newlines(*a)),
    "_optim_args_from_interpreter_flags": (lambda rng: (env(opt=rng.choice([0, 0, 1, 2, 3, -1, rng.randrange(300)])),), optim),
    "getstatusoutput": (command, lambda e, c: subprocess.getstatusoutput(c)),
    "getoutput": (command, lambda e, c: subprocess.getoutput(c)),
    "CalledProcessError.__str__": (failure, lambda e, x: str(subprocess.CalledProcessError(x.fields["returncode"], x.fields["cmd"]))),
    "CompletedProcess.__repr__": (done, lambda e, x: repr(subprocess.CompletedProcess(**x.fields))),
    "Popen.__repr__": (process, lambda e, x: repr(popen(**x.fields))),
    "active_count": (dicts, with_dicts(threading.active_count)),
    "_enumerate": (dicts, with_dicts(threading._enumerate)),
    "enumerate": (dicts, with_dicts(threading.enumerate)),
    "ThreadPoolExecutor.__init__": (pool_args, pool),
}

# email

PART = "ab.@\"\\ \t(,;:<[\u00e9\u00a0"


def address(rng):
    name, user, domain = (rng.choice(["", "a", "a.b", word(rng, PART, 4)]) for _ in range(3))
    return Obj("Address", {"display_name": name, "username": user, "domain": domain}, headerregistry.Address(name, user, domain))


def group(rng):
    name, l = rng.choice([None, None, "", "g", "g.h", word(rng, PART, 3)]), [address(rng) for _ in range(rng.choice([0, 1, 1, 2, 3]))]
    return Obj("Group", {"display_name": name, "addresses": tuple(l)}, headerregistry.Group(name, [a.real for a in l]))


def pair(make):
    def gen(rng):
        a, k = make(rng), rng.random()
        if k < .2:
            return a, rng.choice([None, "a", 1, address(rng), group(rng)])
        if k < .4:
            return a, make(rng)
        g = dict(a.fields)
        if k < .8:
            f = rng.choice(list(g))
            g[f] = make(rng).fields[f]
            if isinstance(a.fields[f], tuple) and rng.random() < .5:
                g[f] = a.fields[f][::-1]
        if a.cls == "Address":
            return a, Obj("Address", g, headerregistry.Address(*g.values()))
        return a, Obj("Group", g, headerregistry.Group(g["display_name"], [x.real for x in g["addresses"]]))
    return gen


def real(x):
    return x.real if isinstance(x, Obj) else x


def parts(rng):
    pool = rng.choice([" \t", " \t\u00a0\n", " ab"])
    return rng.choice([0, 0, 0, 1, 9]), [(word(rng, " \t", 2), word(rng, pool, 3)) for _ in range(rng.choice([0, 1, 2, 5]))]


def acc(k, l):
    a = header._Accumulator(k)
    for p in l:
        a.push(*p)
    return a


def named(t):
    c = object.__new__(charset.Charset)
    c.input_charset = t
    return c


def charsets(rng):
    a = rng.choice(["utf-8", "us-ascii", "UTF-8", "\u0130so", "ISO-8859-1", "\u03a3\u03a3", ""])
    b = rng.choice([a, a.lower(), a.upper(), mutate(rng, a, "aU-8")])
    b = b if rng.random() < .5 else Obj("Charset", {"input_charset": b}, named(b))
    return Obj("Charset", {"input_charset": a}, named(a)), b


def header_groups(rng):
    l = [group(rng) for _ in range(rng.choice([0, 1, 2, 4]))]
    return rng.choice([None, None, None, (), tuple(address(rng) for _ in range(2))]), tuple(l)


def addresses(kept, groups):
    h, known = object.__new__(headerregistry.AddressHeader), {id(a.real): a for g in groups for a in g.fields["addresses"]}
    h._addresses, h._groups = kept, tuple(g.real for g in groups)
    r = h.addresses
    assert h.addresses is r
    return r if r is kept else tuple(known[id(a)] for a in r)


MAIL = {
    "AddressHeader.addresses": (header_groups, addresses),
    "Address.addr_spec": (lambda rng: (address(rng),), lambda a: a.real.addr_spec),
    "Address.__str__": (lambda rng: (address(rng),), lambda a: str(a.real)),
    "Address.__eq__": (pair(address), lambda a, b: headerregistry.Address.__eq__(a.real, real(b))),
    "Group.__str__": (lambda rng: (group(rng),), lambda g: str(g.real)),
    "Group.__eq__": (pair(group), lambda a, b: headerregistry.Group.__eq__(a.real, real(b))),
    "Header._nonctext": (lambda rng: (rng.choice(["(", ")", "\\", "[", " ", "\t", "\n", "\x1c", "\x85", "\u200b", "\u3000", "/", chr(rng.randrange(0x3100))]),), lambda c: header.Header()._nonctext(c)),
    "_Accumulator.__str__": (parts, lambda k, l: str(acc(k, l))),
    "_Accumulator.__len__": (parts, lambda k, l: len(acc(k, l))),
    "_Accumulator.is_onlyws": (parts, lambda k, l: acc(k, l).is_onlyws()),
    "Charset.__eq__": (charsets, lambda a, b: a.real == real(b)),
}
