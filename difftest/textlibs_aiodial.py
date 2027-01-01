"""Differential test of Lib/asyncio/base_events.py: create_connection(), create_server(), create_datagram_endpoint(), _connect_sock() and the two loops that read a file, of BaseEventLoop.

    python3 difftest/textlibs_aiodial.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioconn.py. self, the sockets, the files, the transports and the waiters write down what is asked of them. No socket is opened or bound, no name is looked up, no file is read and nothing is waited for.
"""

import collections.abc
import itertools
import socket
import sys
import types

import common
import textlibs_aioconn as N
import textlibs_socket as S
from textlibs_aioconn import A, Aw, B, BAD, C, CANCEL, EXIT, F, Kls, M, Named, NS, Patch, T, U, V, X, ans, boolish, co, finished, flt, given_flag, host, known, maker, me, meth, no, number, opt, port, r_, sec, small, some, switch, time_, truly, two, yes

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"bind": .4, "os.stat": .4, "close": .4, "os.remove": .3}
L = M.BaseEventLoop
E = S.error
OSE = E(OSError)
FNF = E(FileNotFoundError)
C.World.dress = staticmethod(lambda c: c if isinstance(c, S.Made) else E(c))
for l in (U.P.EXC, U.ERR):
    l[:] = [e if isinstance(e, S.Made) else E(e) for e in l]


def made(cls, *a):
    """The class of the OSErrors of the test. That the module makes one from a number and a text is a call of the outside; from a text alone it is made as always."""
    if len(a) == 2 and sys._getframe(1).f_code.co_filename == M.__file__:
        return S.now[-1].call("OSError", a, {}, lambda w: U.P.make(w.rng.choice([OSE, OSE, E(PermissionError)]), w.rng.choice(["m", "", "é", "[Errno 98] x"])), [])
    return type.__call__(cls, *a)


S.Made.__call__ = made
S.Err.errno = property(lambda self: S.now[-1].call("errno", (self,), {}, lambda w: w.rng.choice([99, 99, 98, 98, 98, 13, None, 99.0, X(w)]), []))


plain_val = U.val


def once(j):
    """The classes of the test have the names of those that they stand for: each name is written down once."""
    if isinstance(j, dict):
        return {k: once(v) for k, v in j.items()}
    if isinstance(j, list):
        return list(dict.fromkeys(j)) if j[-2:] == ["BaseException", "object"] else [once(v) for v in j]
    return j



def val(x):
    v = once(plain_val(x))
    return [v[0], plain_val(v[1])] if isinstance(x, BaseException) and not isinstance(x, X) else v

U.val = U.P.val = F.B.val = C.Q.M.val = T.val = C.val = S.val = val


class World(U.World):
    """The list exceptions of create_connection() is changed by the calls of _connect_sock(): what is in it goes into the state behind each call. The first of two numbers by which a list is known is 0, and the second 1, for the lists that have a name in the state."""
    excs = mine = iterator = None
    listed = False      # the attribute append has been read

    def call(self, name, args=(), kw={}, give=None, exc=None):
        """A method is called as an object: which one it is was seen when it was read."""
        methods = self.__dict__.setdefault("methods", {})
        what = methods.get(id(args[0]), (name,))[0] if name == "()" else name
        r = self.call_(what, name, args, kw, give, exc)
        if name == "getattr" and args[1] in ("_connect_sock", "append"):
            methods[id(r)] = args[1], r
            self.listed = args[1] == "append"
        if name == "iter":
            self.iterator = r
        return r

    def call_(self, what, name, args, kw, give, exc):
        if what == "_connect_sock":
            self.excs = args[1]
        if what == "append":
            self.mine = args[1]
        for x in [args[1]] if what in ("_connect_sock", "append", "Server") else []:
            if type(x) is list and id(x) not in U.NEW:
                U.NEW[id(x)] = 0, 1, x
        n = len(self.script)
        try:
            if name == "()" and exc and OSError in exc and self.rng.random() < .1:        # a text with capitals, for lower()
                e = U.P.make(OSE, self.rng.choice(["[Errno 98] Address already in use", "\u0130\u03a3 \u00c9", "A\u03a3"]))
                self.log.append([name, [U.val(a) for a in args], [[k, U.val(v)] for k, v in kw.items()]])
                self.script.append(["exc", [[k.__name__ for k in type(e).__mro__], str(e)], []])
                raise e
            return super().call(name, args, kw, give, [c if isinstance(c, S.Made) else E(c) for c in exc] if exc else exc)
        finally:
            if len(self.script) > n and self.script[-1][0] == "exc":
                self.script[-1][1][0] = once(self.script[-1][1][0])
            if self.excs is not None and len(self.script) > n:
                self.script[-1][2].append(["exceptions", U.val(self.excs)])


U.World = World


def generator(g):
    """The generator of the functions for staggered_race(), by self, the iterator of the addresses and the local addresses"""
    v = g.gi_frame.f_locals
    S.now[-1].excs = v["exceptions"]
    U.NEW.setdefault(id(v["exceptions"]), (0, 1, v["exceptions"]))
    i = S.now[-1].iterator if isinstance(v[".0"], X) else v[".0"]        # the iterator of an object is on the stack of the generator, where nobody can look
    return [{"m": g.__qualname__.removeprefix("BaseEventLoop.")}, U.val(v["self"]), U.val(i), U.val(v["laddr_infos"])]


T.VALUES[types.GeneratorType] = generator


class Got(A.Size):
    """An amount of bytes that is an object; what is reckoned with it is one too, or a number: that Python asks the right side first when its class is a subclass of that of the left one is a limit of the entries."""
    __add__ = lambda self, o: self.w.call("+", (self, o), {}, amount, [TypeError])
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, amount, [TypeError])
    __iadd__ = lambda self, o: self.w.call("+=", (self, o), {}, amount, [TypeError])
    __sub__ = lambda self, o: self.w.call("-", (self, o), {}, amount, [TypeError])
    __rsub__ = lambda self, o: self.w.call("-", (o, self), {}, amount, [TypeError])


Got.__name__ = Got.__qualname__ = "AnObject"
amount = r_(Got, Got, Got, 5, 100, 0, -1, 10 ** 5000, None, "a")
an_error = lambda w: w.rng.choice([U.P.make(OSE, "m"), U.P.make(OSE, "m"), U.P.make(OSE, "n"), U.P.make(E(ConnectionRefusedError), "m"), U.P.make(E(TimeoutError), "")]) if w.rng.random() < .96 else r_(None, 5, X)(w)


def fails(w):
    """What _connect_sock() leaves in the list exceptions"""
    if w.excs is not None and w.rng.random() < .9:
        w.excs.append(known([an_error(w) for _ in range(w.rng.choice([1, 1, 1, 0, 2]))]) if w.rng.random() < .97 else r_(None, lambda w: A.Rows(w, an_error))(w))


class Dial(Aw):
    """The coroutine of _connect_sock()"""

    def __await__(self):
        yield from ()
        old = list(U.P.EXC)
        U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
        r = self.w.rng.random()
        try:
            fails(self.w)
            if r < (.25 if self.w.__dict__.get("easy") else .55):
                self.w.bad, bad = 1, self.w.bad
                try:
                    return self.w.call("await", (self,), {}, some, [OSE] * 20 + [CANCEL])
                finally:
                    self.w.bad = bad
            return self.w.call("await", (self,), {}, sock, [OSE, OSE, CANCEL])
        finally:
            U.P.EXC[:] = old


Dial.__name__ = Dial.__qualname__ = "AnObject"


def race(w):
    r = Aw(w)

    class Race(Aw):
        def __await__(self):
            yield from ()
            for _ in range(w.rng.randrange(3)):
                fails(w)
            old = list(U.P.EXC)
            U.P.EXC[:] = [e for e in old if not issubclass(e, StopIteration)]
            try:
                return w.call("await", (self,), {}, lambda w: (sock(w) if w.rng.random() < (.85 if w.__dict__.get("easy") else .6) else None, 0, []) if w.rng.random() < .97 else w.rng.choice([(), None, 5]), [CANCEL, RuntimeError])
            finally:
                U.P.EXC[:] = old
    Race.__name__ = Race.__qualname__ = "AnObject"
    return Race(w)


family = number(2, 2, 2, 10, 10)


class Family(N.Member):
    """A real member of an IntEnum, whose != is written down too"""
    __ne__ = lambda self, o: C.LAST[0].call("!=", (self, o), {}, lambda w: self is not o if int.__ne__(self, o) is NotImplemented else int.__ne__(self, o), [])


FAMILY = Family("AddressFamily", {m.name: m.value for m in socket.AddressFamily})
T.VALUES[FAMILY] = lambda x: {"o": 4 * 10 ** 6 + x.value}
address = lambda w: w.rng.choice([("1.2.3.4", 80), ("::1", 80, 0, 0), "é"])
info = lambda w: (w.rng.choice([FAMILY.AF_INET, FAMILY.AF_INET, FAMILY.AF_INET6]) if w.op in ("adlConnect", "adlKept") and w.rng.random() < .6 else family(w), 1, 6, "", address(w)) if w.rng.random() < .985 else w.rng.choice([(), (1,), None, 5, A.Rows(w, some), A.Rows(w, some), (1, 2, 3, 4, 5, 6), (10 ** 5000, 1, 6, "", "h"), (2, 1, 6, "", 10 ** 5000)])
row = info


def info(w):
    """An address. A family that is a NaN is a limit of the entry of create_datagram_endpoint(), where it is a key."""
    r = row(w)
    return info(w) if w.op == "adlGram" and type(r) is tuple and any(isinstance(x, float) and float.__ne__(x, x) for x in r) else r


infos = lambda *n: lambda w: known([info(w) for _ in range(max(1, w.rng.choice(n)) if w.__dict__.get("easy") else w.rng.choice(n))]) if w.rng.random() < (.97 if w.__dict__.get("easy") else .9) else w.rng.choice([A.Rows(w, info), A.Rows(w, info), A.Rows(w, info), None, (), 5])
sock = lambda w: X(w, {"type": number(*[1] * 15, 2), "setblocking": meth(None, [OSError]), "bind": meth(None, [OSError] * 6 + [TypeError]), "close": meth(None, [OSError, OSError, RuntimeError]), "setsockopt": meth(None, [OSError])}) if w.rng.random() < .985 else w.rng.choice([None, 5])
file = lambda w: X(w, {**({"seek": meth(some, [OSError])} if w.rng.random() < .8 else {}), "readinto": X}) if w.rng.random() < .98 else None
got = r_(0, 0, 0, 0, 1, 5, 100, 100, 16384, 16384, 7, None, Got, Got, True, lambda w: flt(w, 1.5), "a", -1)
server = lambda w: X(w, {"_start_serving": meth(None, [OSError])})
ME = {"sock_connect": meth(ans(None, *[OSError] * 5, CANCEL, KeyboardInterrupt), [ValueError]), "_connect_sock": meth(Dial, [TypeError]), "_ensure_resolved": meth(ans(infos(0, 1, 1, 2, 2, 3), OSError, CANCEL), [RuntimeError]), "_create_connection_transport": meth(ans(two, OSError, CANCEL), [RuntimeError]),
      "_create_server_getaddrinfo": meth(ans(some), [RuntimeError]), "run_in_executor": meth(ans(got, OSError, CANCEL), [RuntimeError]), "sock_sendall": meth(ans(None, OSError, CANCEL), [RuntimeError]), "_make_datagram_transport": meth(N.wire, [RuntimeError])}
self_ = lambda w, gives={}: B.SelfL(w, {**B.ME, **N.ME, **ME})


def out(w):
    S.now[:] = [w]
    p = N.out(w)
    fn = lambda n, give=some, exc=BAD: w.fn(n, give, list(exc))
    iterable, before = Kls(w, "collections.abc.Iterable"), None

    def isinstance_(v, c):
        def give(w):
            if isinstance(v, U.P.Obj) or type(c) is Kls and c is not iterable:
                return w.rng.choice([True, False, True, X(w)])
            return isinstance(v, collections.abc.Iterable if c is iterable else c)
        return w.call("isinstance", (v, c), {}, give, [])
    consts = {n: getattr(socket, n) for n in ("SOCK_STREAM", "SOCK_DGRAM", "AF_INET", "AF_INET6", "AF_UNIX", "SOL_SOCKET", "SO_REUSEADDR", "SO_KEEPALIVE", "SO_BROADCAST", "IPPROTO_IPV6", "IPV6_V6ONLY")}
    module = NS(**{n: int(v) for n, v in consts.items()}, socket=fn("socket.socket", sock, [OSError] * 4 + [TypeError]), error=OSError)
    name = Named(w, "socket")
    new = [("socket", module), ("hasattr", lambda o, n: w.call("hasattr", (name, n), {}, r_(True, True, True, False), []) if o is module else hasattr(o, n)), ("isinstance", isinstance_), ("OSError", OSE), ("collections", NS(abc=NS(Iterable=iterable))),
           ("os", NS(name="posix", stat=fn("os.stat", lambda w: X(w, {"st_mode": some}), [FileNotFoundError, FileNotFoundError, PermissionError, OSError]), remove=fn("os.remove", None, [FileNotFoundError, PermissionError]))), ("stat", NS(S_ISSOCK=fn("stat.S_ISSOCK", yes, []))),
           ("set", fn("set", infos(0, 1, 2, 2, 3), [TypeError])), ("itertools", NS(chain=NS(from_iterable=fn("itertools.chain.from_iterable", X, [TypeError])))), ("tasks", NS(gather=fn("tasks.gather", ans(some, OSError, CANCEL), [])  , sleep=fn("tasks.sleep", ans(None, CANCEL), []))),
           ("Server", fn("Server", server, [])), ("bytearray", fn("bytearray", X, [ValueError, TypeError])), ("memoryview", fn("memoryview", View, [])), ("staggered", NS(staggered_race=fn("staggered.staggered_race", race, [TypeError]))), ("_set_reuseport", fn("_set_reuseport", None, [ValueError])),
           ("_interleave_addrinfos", fn("_interleave_addrinfos", infos(1, 2, 2, 3), [TypeError])), ("ExceptionGroup", fn("ExceptionGroup", an_error, [ValueError])), ("_SendfileFallbackProtocol", fn("_SendfileFallbackProtocol", lambda w: X(w, {"drain": meth(ans(None, OSError, CANCEL), [RuntimeError]), "restore": meth(ans(None, OSError, CANCEL), [RuntimeError])}), [TypeError]))]
    return V.Both(p, Patch(*[(M, n, f) for n, f in new]))


class View(X):
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, View, [TypeError])


View.__name__ = View.__qualname__ = "AnObject"


def add(name, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = name, Kls(w, "concurrent.futures.ThreadPoolExecutor")
        return out(w)
    F.op(name, f, *fixed, **{"self_": self_, "outside": outside, "bad": (0, 0, 0, .03, .1), "weight": 1, **k})


holder = lambda w: X(w, {"append": meth(None, [RuntimeError])}) if w.rng.random() < .99 else None
local = opt(local_addr_infos=lambda w: None if w.rng.random() < .4 else infos(0, 1, 2, 2, 3)(w))
add("adlConnect", co(L._connect_sock), truly, holder, info, weight=8, bad=(0, 0, .03, .1, .3), **local)


def kept(o, *a, **k):
    w = o.w
    w.mine = None
    try:
        finished(L._connect_sock(o, *a, **k), True)
    except BaseException:
        pass
    return (() if w.listed else None) if w.mine is None else tuple(w.mine)


add("adlKept", kept, holder, info, weight=6, bad=(0, 0, .03, .1, .3), **local)


def one_of(o, a, l):
    """What the function for the address a does, out of the generator that create_connection() gives to staggered_race()"""
    seen = []

    class Stop(BaseException):
        pass

    def race(g, d, loop):
        seen.append(g)
        raise Stop

    class Bare(L):
        __del__ = lambda self: None
        _connect_sock = property(lambda self: o._connect_sock)

        async def _ensure_resolved(self, x, **k):
            return l if x == "local" else [5, a, 6]
    old = M.staggered, M._interleave_addrinfos
    M.staggered, M._interleave_addrinfos = NS(staggered_race=race), lambda x, n: x
    try:
        finished(L.create_connection(object.__new__(Bare), None, "h", 80, local_addr=None if l is None else "local", happy_eyeballs_delay=1), True)
    except Stop:
        pass
    finally:
        M.staggered, M._interleave_addrinfos = old
    _, two, _ = seen[0]
    return two()


add("adlOneOf", one_of, info, lambda w: None if w.rng.random() < .3 else known([info(w)]), weight=1)
some_host = lambda w: None if w.rng.random() < .15 else host(w)
some_port = lambda w: None if w.rng.random() < .15 else port(w)
given = lambda w: sock(w) if w.rng.random() < .3 else None
dial = opt(host=some_host, port=some_port, ssl=lambda w: None if w.rng.random() < .6 else sec(w), family=small, proto=small, flags=small, sock=given, local_addr=r_(None, None, ("h", 0), X), server_hostname=lambda w: None if w.rng.random() < .7 else r_("h", "", X)(w), ssl_handshake_timeout=lambda w: None if w.rng.random() < .8 else time_(w),
           ssl_shutdown_timeout=lambda w: None if w.rng.random() < .8 else time_(w), happy_eyeballs_delay=r_(None, None, None, 0.25, 0), interleave=r_(None, 0, 1, 2, X), all_errors=boolish)


def usual(w):
    """The first argument: it settles whether the others are those of an ordinary call, in which little fails."""
    w.easy = w.rng.random() < .55
    if w.easy:
        w.bad = 0
    return maker(w)


def often(names, **k):
    """The arguments of names, and in an ordinary call those of k, or none for a name that is not in k"""
    one = lambda n, f: lambda w: (k[n](w) if n in k else NONE.get(n, None)) if w.__dict__.get("easy") else f(w)
    return opt(**{n: one(n, f) for n, f in names["some"].items()})


NONE = {"family": 0, "proto": 0, "flags": 0, "all_errors": False, "start_serving": True, "backlog": 100}


def places(f, n, names, m):
    """f with its arguments: the test gives some behind the first n by place, and those behind the m first of them are keyword-only in f."""
    names = list(names["some"])
    return co(lambda o, *a, **k: f(o, *a[:n + m], **dict(zip(names[m:], a[n + m:])), **k))


dial = often(dial, host=r_("h", "127.0.0.1"), port=r_(80, 443), ssl=r_(None, True, X), local_addr=r_(None, ("h", 0)), happy_eyeballs_delay=r_(None, None, 0.25), interleave=r_(None, 1), all_errors=r_(True, False))
add("adlOpen", places(L.create_connection, 1, dial, 2), truly, usual, weight=30, **dial)


async def create_server(o, f, six, px, *a, **k):
    M._HAS_IPv6 = six
    M.sys = NS(platform="linux" if px else "cygwin")
    return await L.create_server(o, f, *a, **k)


create_server.__qualname__ = L.create_server.__qualname__
hosts = lambda w: r_("h", "", None, "h", known_hosts, known_hosts, lambda w: A.Rows(w, host), 5, b"h", lambda w: A.Rows(w, host), ("a", "b"))(w)
known_hosts = lambda w: known([host(w) for _ in range(w.rng.randrange(4))])
off = lambda f: lambda w: None if w.rng.random() < .85 else f(w)
serve = opt(host=hosts, port=port, family=small, flags=small, sock=lambda w: sock(w) if w.rng.random() < .2 else None, backlog=r_(100, 5), ssl=r_(*[None] * 9, *[X] * 6, True, False, 5), reuse_address=r_(None, True, False, boolish), reuse_port=r_(None, True, False, boolish), keep_alive=r_(None, True, False, boolish),
            ssl_handshake_timeout=off(time_), ssl_shutdown_timeout=off(time_), start_serving=r_(True, False, boolish))
serve = often(serve, host=r_("h", "", None, ("a", "b"), lambda w: known(["h", "::1"])), port=r_(80, 0), reuse_address=r_(None, True, False), reuse_port=r_(None, True), keep_alive=r_(None, True), ssl=r_(None, X), start_serving=r_(True, False))
add("adlServe", places(create_server, 3, serve, 2), truly, usual, r_(True, True, False), r_(True, True, False), weight=36, bad=(0, 0, .02, .05, .15), **serve)
pair = lambda w: None if w.rng.random() < .3 else w.rng.choice([("h", 80), ("::1", 0)]) if w.rng.random() < .9 else r_((), (1,), "ab", X, 5, known_hosts, "")(w)
path = lambda w: None if w.rng.random() < .3 else w.rng.choice(["/tmp/s", "\0abc", "a"]) if w.rng.random() < .92 else r_("", X, 5, ("a", 1), b"\0", b"a")(w)


def gram_case(w):
    """Unix sockets have paths, the others pairs."""
    w.unix = w.rng.random() < .3
    return usual(w)


where = lambda w: (path if w.unix else pair)(w)
def has_class(b):
    if isinstance(b, dict):
        b = [*b, *b.values()]
    return isinstance(b, (tuple, list)) and any(isinstance(x, type) or has_class(x) for x in b)


def shown(w):
    """A truth that is shown in a message: a tuple, list or dict with a class in it is none, for the repr() of a class cannot be seen by the test"""
    b = boolish(w)
    if has_class(b):
        return shown(w)
    if isinstance(b, (list, dict)):
        return known(list(b) if isinstance(b, list) else dict(b))
    return b


gram = opt(local_addr=where, remote_addr=where, family=lambda w: 1 if w.unix else r_(0, 0, 2, 10, X, None, 10 ** 5000)(w), proto=r_(0, 0, 17, X), flags=r_(0, 0, 1, X), reuse_port=r_(None, None, True, False, shown), allow_broadcast=r_(None, None, True, False, shown), sock=lambda w: gram_sock(w) if w.rng.random() < .12 else None)
gram_sock = lambda w: X(w, {"type": number(2, 2, 2, 2, 1), "setblocking": meth(None, [OSError])})
gram = often(gram, local_addr=lambda w: "/tmp/s" if w.unix else ("h", 80), remote_addr=lambda w: w.rng.choice([None, "/tmp/r" if w.unix else ("h", 81)]), family=lambda w: 1 if w.unix else r_(0, 2)(w), reuse_port=r_(None, True), allow_broadcast=r_(None, True))
add("adlGram", places(L.create_datagram_endpoint, 1, gram, 2), truly, gram_case, weight=36, bad=(0, 0, .02, .05, .15), **gram)
offset = r_(0, 0, 5, 100, 10 ** 30, None, Got)
count = r_(None, None, 10 ** 5000, 0, 1, 100, 100, 5000, 16384, 16385, 40000, 262144, 262145, -1, Got, "a", lambda w: flt(w, 100.0), True)
add("adlSock", co(L._sock_sendfile_fallback), truly, some, file, offset, count, weight=14, bad=(0, 0, 0, .01, .04))
add("adlWire", co(L._sendfile_fallback), truly, lambda w: X(w, {"write": meth(some, [RuntimeError])}), file, offset, count, weight=14, bad=(0, 0, 0, .01, .04))
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()


def families(x):
    """The families of the addresses in the arguments of a case that are lists, dicts or tuples"""
    if type(x) is list:
        return [x[0]] if len(x) == 5 and x[3] == "" and type(x[0]) is list or len(x) == 5 and x[3] == "" and type(x[0]) is dict and "d" in x[0] else [f for y in x for f in families(y)]
    return [f for y in x.values() for f in families(y)] if type(x) is dict else []


def gen_case(r):
    """Two families that are containers are compared with !=, which is a limit of all entries."""
    while True:
        c = T.gen_case(r)
        if c.get("op") not in ("adlConnect", "adlKept") or len(families([c["args"], c["left"]])) < 2:
            return c


if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(gen_case, U.run_python)
