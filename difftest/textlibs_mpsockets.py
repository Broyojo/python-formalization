"""Differential test of Lib/multiprocessing/connection.py: Listener, Client, Pipe, SocketListener, SocketClient, PipeConnection, ConnectionWrapper, the xmlrpc parts, wait() and the functions that make a connection shareable.

    python3 difftest/textlibs_mpsockets.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_mpconnection.py. socket, selectors, _winapi, os, time, util, reduction, xmlrpc.client and the two handshakes are objects that write down what is asked of them: no socket, pipe or file is opened and
nothing is sent. PipeConnection and the Pipe() of Windows are compiled from the source of the module, for a _winapi of the test.
"""

import ast
import builtins
import multiprocessing.connection as M
from multiprocessing.process import AuthenticationString

import common
import textlibs_mpconnection as N
from textlibs_mpconnection import C, F, Lock, Mod, NS, Named, Num, Patch, T, Text, U, Word, X, boolish, flt, known, meth, r_, some

before = U.val


def val(x):
    return before(float("nan") if type(x) is float and x != x else x)        # which sign a nan of an operator has depends on the machine


U.val = U.P.val = F.B.val = T.Q.M.val = T.val = C.val = N.val = val

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
GLOBALS = ("default_family", "xmlrpclib")
C.SILENT.add("exc.winerror")
U.ERR += [EOFError, AssertionError]        # the bodies raise these by themselves
T.VALUES[AuthenticationString] = lambda x: U.val(bytes(x))
M.INFINITE, M.WAIT_OBJECT_0 = 0xffffffff, 0        # as _winapi has them


class Key(bytes):
    """A plain subclass"""


T.VALUES[Key] = T.VALUES[AuthenticationString]
WINERROR = r_(231, 231, 231, 5, 5, 109, 2, None, 0)
WINDOWS, make = {}, U.P.make


def with_winerror(c, *a):
    """An OSError has the attribute winerror, which is asked, as on Windows."""
    if issubclass(c, OSError):
        c = WINDOWS.setdefault(c, type(c.__name__, (c,), {"__module__": "builtins", "winerror": property(lambda e: C.LAST[0].call("exc.winerror", (e,), {}, C.LAST[0].winerror))}))
    return make(c, *a)


U.P.make = with_winerror
CONSTANTS = dict(ERROR_PIPE_BUSY=231, ERROR_ACCESS_DENIED=5, PIPE_ACCESS_DUPLEX=3, PIPE_ACCESS_INBOUND=1, GENERIC_READ=0x80000000, GENERIC_WRITE=0x40000000, FILE_FLAG_OVERLAPPED=0x40000000, FILE_FLAG_FIRST_PIPE_INSTANCE=0x80000, PIPE_TYPE_MESSAGE=4,
                 PIPE_READMODE_MESSAGE=2, PIPE_WAIT=0, NMPWAIT_WAIT_FOREVER=0xffffffff, NULL=0, OPEN_EXISTING=3, ERROR_IO_PENDING=997, ERROR_OPERATION_ABORTED=995, ERROR_MORE_DATA=234, ERROR_BROKEN_PIPE=109)


def windows(name, kind, has):
    """The definition of this name that has the text has in it, for a _winapi"""
    l = [n for n in ast.walk(ast.parse(open(M.__file__).read())) if isinstance(n, kind) and n.name == name and has in ast.dump(n)]
    assert len(l) == 1
    env = {}
    old, M._winapi = M._winapi, NS(CloseHandle=windows)
    exec(compile(ast.Module(l, []), M.__file__, "exec"), M.__dict__, env)
    M._winapi = old
    return env[name]


PIPE, PIPES = windows("PipeConnection", ast.ClassDef, "WriteFile"), windows("Pipe", ast.FunctionDef, "CreateNamedPipe")
assert PIPE._close.__defaults__ == (windows,)


class Sock(Lock):
    """A socket or a selector: `with` mostly gives itself"""

    def __enter__(self):
        return self.w.call("with", (self,), {}, r_(*[self] * 9, lambda w: Sock(w, object.__getattribute__(self, "gives"))))

    def __exit__(self, t, v, tb):
        return self.w.call("with end", (self, v), {}, r_(None, None, None, False, boolish, True))


class Size(Num):
    """An object as the right side of =="""
    __eq__ = lambda self, o: self.w.call("==", (o, self), {}, r_(True, True, False, boolish), [TypeError])
    __ne__ = Word.__ne__
    __radd__ = lambda self, o: self.w.call("+", (o, self), {}, r_(Num, 5, 9, 100), [TypeError])
    __hash__ = object.__hash__


Sock.__name__ = Sock.__qualname__ = Size.__name__ = Size.__qualname__ = "AnObject"
OSERRORS = [OSError, OSError, OSError, ConnectionRefusedError, TypeError, ValueError, KeyboardInterrupt]
sock = r_(*[lambda w: Sock(w, {**{n: meth(None, OSERRORS) for n in ("setblocking", "bind", "listen", "close", "setsockopt", "connect")}, "detach": meth(r_(7, 8, 0, X), [OSError]), "getsockname": meth(address, OSERRORS), "accept": meth(accepted, OSERRORS)})] * 30, None, 5)
address = r_(("localhost", 5000), ("", 0), "/tmp/s", "\0ab", "", b"\0ab", "\\\\.\\pipe\\x", None, (), X, 5)
accepted = r_(*[lambda w: (sock(w), address(w))] * 20, (1,), None, lambda w: known([sock(w), address(w)]), (1, 2, 3), 5, "ab")
family = r_("AF_INET", "AF_UNIX", "AF_PIPE", "AF_INET", "AF_UNIX", "AF_PIPE", "AF_INET6", Text("AF_PIPE"), Text("AF_UNIX"), Word)
maybe = r_(None, None, "", family, family, family, 0)
key = r_(None, b"k", b"", b"secret", AuthenticationString(b"pw"), Key(b"k"), "k", 5, bytearray(b"k"), (), X, False)
backlog = r_(1, 5, 128, 0, None, True, X)
conn = lambda w: X(w, {n: some for n in ("fileno", "close", "poll", "recv_bytes", "send_bytes", "readable", "writable")})
below = r_(None, *[lambda w: X(w, {"accept": meth(conn, OSERRORS), "close": meth(None, OSERRORS), "_address": address, "_last_accepted": address})] * 9)
ME = {"_listener": below, "_authkey": r_(None, None, b"k", b"", X), "_socket": sock, "_unlink": r_(None, None, X, X, X), "_send_ov": r_(None, None, None, None, None, X, 0), "_handle": r_(3, 7, 7, 0, X, None), "_got_empty_message": r_(False, False, False, False, True, boolish),
      "_get_more_data": meth(some, OSERRORS), "_bad_message_length": meth(None, OSERRORS), "close": meth(None, OSERRORS), "_dumps": meth(r_(b"x", "x", some), [TypeError]), "_loads": meth(some, [TypeError]),
      "_conn": lambda w: X(w, {"recv_bytes": meth(r_(b"x", some), OSERRORS), "send_bytes": meth(None, OSERRORS)})}
me = lambda w, gives={}: X(w, ME)
STATES = {"default_family": r_("AF_UNIX", "AF_UNIX", "AF_INET", "AF_PIPE"), "xmlrpclib": lambda w: M if w.rng.random() < .1 else X(w, {"dumps": meth(r_("<a/>", "é\u20ac\U0001f600", "\ud800x", "a\udcff\udcfe", "", None, b"x", lambda w: X(w, {"encode": meth(some)}), Text("é")), [TypeError, OverflowError]),
                                                                                                    "loads": meth(r_(*[lambda w: ((some(w),), some(w))] * 9, ((), None), ((1, 2), None), (1, None), (1,), None, lambda w: known([known([some(w)]), "m"]), ("a", None), ("ab", None)), [ValueError])})}


def result(w):
    """What GetOverlappedResult() gives: the bytes and the error"""
    w.count = w.rng.choice([0, 3, 5, getattr(w, "count", 3), getattr(w, "count", 3)])
    return w.count, w.rng.choice([0, 0, 0, 0, 0, 995, 234, 234, 109, None, False, Word(w)])


pairs = r_(*[result] * 30, None, (1,), (1, 2, 3), lambda w: known([*result(w)]))
raw = r_(b"abc", b"", b"12345", b"x" * 128, bytearray(b"abc"), N.long_, N.long_, None, "abc", (1, 2, 3))
ov = lambda w: X(w, {"event": r_(9, X), "cancel": meth(None, OSERRORS), "GetOverlappedResult": meth(pairs, OSERRORS), "getbuffer": meth(raw, OSERRORS)})
started = r_(*[lambda w: (ov(w), w.rng.choice([0, 0, 997, 997, 997, 234, 109, None, True, Word(w)]))] * 30, None, (1,), (1, 2), (1, 2, 3))


def left_(w):
    """How much of the message is left"""
    w.count = w.rng.choice([1, 2, 3, 5, 5, 5, 100, 0, -1, True])
    return w.rng.choice([w.count] * 14 + [None, "a", Size(w)])


api = lambda w: Named(w, "_winapi", {**{n: (lambda w, v=v: v) for n, v in CONSTANTS.items()}, "WriteFile": meth(started, OSERRORS), "ReadFile": meth(started, OSERRORS), "WaitForMultipleObjects": meth(r_(0, 0, 0, 0, 0, 258, 1, False, None, Word), [KeyboardInterrupt, OSError]),
                                     "PeekNamedPipe": meth(r_(*[lambda w: (w.rng.choice([0, 0, 0, 5, None, False, Word(w)]), left_(w))] * 25, (), (1,), None, 5, lambda w: known([0, left_(w)]), b"\0\5", "ab", lambda w: C.Dict(w, {}, left_)), OSERRORS), "CreateNamedPipe": meth(r_(7, 8, X), [OSError]), "CreateFile": meth(r_(9, X), OSERRORS),
                                     "SetNamedPipeHandleState": meth(None, OSERRORS), "ConnectNamedPipe": meth(lambda w: X(w, {"GetOverlappedResult": meth(pairs, OSERRORS)}), OSERRORS)})
events = r_(*[lambda w: known([entry(w) for _ in range(w.rng.randrange(1, 4))])] * 6, *[lambda w: known([])] * 9, lambda w: (entry(w),), (), None, 5, lambda w: C.Each(w, entry), lambda w: known({}))
entry = r_(*[lambda w: (X(w, {"fileobj": some}), 1)] * 30, None, (1,), (1, 2, 3), lambda w: known([X(w, {"fileobj": some}), 1]), "ab")


def clock(w):
    """The time goes on."""
    if w.rng.random() < .05:
        return N.number(w)
    w.time = getattr(w, "time", w.rng.choice([0.0, 100.25, 5.5, 1e9])) + w.rng.choice([0.0, 0.25, 1.0, 3.0, 20.0, 1e-9])
    return flt(w, w.time)


def importing(w):
    real = builtins.__import__

    def f(n, g=None, l=None, names=(), level=0):
        if n != "xmlrpc.client" or not g or g.get("__name__") != M.__name__:
            return real(n, g, l, names, level)
        return NS(client=w.call("import", (n,), {}, STATES["xmlrpclib"] if w.rng.random() < .5 else some, [ImportError, ModuleNotFoundError, SyntaxError]))
    return f


def out(w):
    w.read, T.NOW[0], T.S1.NOW[0], C.LAST[0] = T.Deaf(), w, w, w
    w.winerror = r_(231, 231, 5) if w.rng.random() < .15 else WINERROR
    fn = lambda n, give=some, exc=OSERRORS: w.fn(n, give, list(exc))
    os_, socket_ = Mod(w, "os", {"name": r_("posix", "posix", "posix", "nt", Text("posix"), Word)}), Mod(w, "socket", {"SOL_SOCKET": r_(1), "SO_REUSEADDR": r_(2), "AF_INET": r_(2), "AF_UNIX": r_(1), "AF_INET6": r_(10), "socket": meth(sock, OSERRORS), "socketpair": meth(accepted_pair, OSERRORS)})
    os_.__dict__["held"] = dict(pipe=fn("os.pipe", r_(*[(3, 4)] * 12, (0, 1), (3,), None, lambda w: known([5, 6]), (1, 2, 3))), unlink=Named(w, "os.unlink"))
    pipe_errors = [OSError] * 5 + [ValueError]
    made = {"Connection": fn("Connection", X, [ValueError, OSError]), "PipeConnection": fn("PipeConnection", X, [ValueError]), "SocketListener": fn("SocketListener", below), "PipeListener": fn("PipeListener", X, pipe_errors), "SocketClient": fn("SocketClient", conn), "PipeClient": fn("PipeClient", conn),
            "address_type": fn("address_type", r_(family, family, family, None, ""), [ValueError]), "_validate_family": fn("_validate_family", None, [ValueError]), "arbitrary_address": fn("arbitrary_address", address, [ValueError]), "deliver_challenge": fn("deliver_challenge", None, [M.AuthenticationError, EOFError]),
            "answer_challenge": fn("answer_challenge", None, [M.AuthenticationError, EOFError]), "getattr": lambda o, n: getattr(o, n) if isinstance(n, str) else super(T.World, w).call("getattr", (o, n), {}, some, [TypeError]), "_WaitSelector": fn("_WaitSelector", selector), "selectors": Named(w, "selectors", {"EVENT_READ": r_(1)}),
            "time": NS(monotonic=fn("time.monotonic", clock)), "reduction": NS(DupFd=fn("reduction.DupFd")), "_winapi": api(w), "wait": fn("wait", r_(lambda w: known([]), X, boolish, lambda w: known([1])), [OSError]),
            "io": NS(BytesIO=fn("io.BytesIO", lambda w: X(w, {"write": meth(r_(3, None), [MemoryError])}))), "util": NS(is_abstract_socket_namespace=fn("util.is_abstract_socket_namespace", r_(True, False, False, X), [TypeError]), Finalize=fn("util.Finalize", X, [ValueError])), "socket": socket_, "os": os_}
    if w.op.startswith("xml"):
        made.update(ConnectionWrapper=fn("ConnectionWrapper", X, [AttributeError]), Client=fn("Client", conn), _xml_dumps=Named(w, "_xml_dumps"), _xml_loads=Named(w, "_xml_loads"))
    if w.op == "waitM":
        del made["wait"]
    if w.op == "reduceConn":
        made["rebuild_connection"] = Named(w, "rebuild_connection")
    return Patch(*[(M, n, v) for n, v in made.items()], (PIPE._close, "__defaults__", (w.fn("_winapi.CloseHandle", None, [OSError]),)), (builtins, "__import__", importing(w)))


accepted_pair = r_(*[lambda w: (sock(w), sock(w))] * 20, (1,), None, lambda w: known([sock(w), sock(w)]), (1, 2, 3))
selector = r_(*[lambda w: Sock(w, {"register": meth(some, [ValueError, KeyError]), "select": meth(events, [OSError, KeyboardInterrupt])})] * 30, None, 5)


def fun(name, f, *fixed, weight=1, bad=(0, 0, 0, .03, .1), **k):
    """An op whose globals are set before and read behind; xmlrpclib may be missing."""
    def out_(w):
        w.op = name
        return out(w)
    F.op(name, f, *fixed, **{"self_": me, "outside": out_, "bad": bad, "weight": weight, **k})
    made = F.OPS.pop(name)

    def run_op(w):
        new = {n: STATES[n](w) for n in GLOBALS}
        if new["xmlrpclib"] is M:
            del new["xmlrpclib"]
        args, holder, names, run, *_ = made(w)
        old = M.default_family

        def start():
            M.__dict__.pop("xmlrpclib", None)
            for n, v in new.items():
                setattr(M, n, v)
            return run()

        def back():
            M.default_family = old
            M.__dict__.pop("xmlrpclib", None)
        w.after = [*w.after, back]
        return args, holder, names, start, [["connection." + n, U.val(v)] for n, v in new.items()], [("connection.", M, n) for n in GLOBALS]
    F.OPS[name] = run_op


def waited(*a, **k):
    """wait(), whose own list is made before the selector is closed"""
    r = WAIT(*a, **k)
    if type(r) is list and id(r) not in T.Q.GIVEN:
        U.NEW[id(r)] = len(C.LAST[0].log) - 1, 0, r
    return r


WAIT, L, S = M.wait, M.Listener, M.SocketListener
fun("listenInit", L.__init__, left=("address", "family", "backlog", "authkey"), some={"address": address, "family": maybe, "backlog": backlog, "authkey": r_(None, None, None, key)}, weight=12, bad=(0, 0, .05, .2, .6))
fun("listenAccept", L.accept, weight=3)
fun("listenClose", L.close, weight=2)
fun("belowAddress", L.address.fget)
fun("belowLast", L.last_accepted.fget)
fun("listenEnter", L.__enter__)
fun("listenExit", L.__exit__, some, some, some)
fun("clientM", M.Client, address, self_=None, left=("family", "authkey"), some={"family": maybe, "authkey": key}, weight=6)
duplex = {"left": ("duplex",), "some": {"duplex": r_(True, False, None, 0, 1, "", "a", X)}, "self_": None}
fun("pipeM", M.Pipe, weight=4, **duplex)
fun("pipeW", PIPES, weight=8, bad=(0, 0, .02, .05), **duplex)
fun("sockInit", S.__init__, address, family, left=("backlog",), some={"backlog": backlog}, weight=8)
fun("sockAccept", S.accept, weight=2)
fun("sockClose", S.close, weight=4, bad=(0, .1, .3))
fun("sockClient", M.SocketClient, address, self_=None, weight=4)
fun("pipeClose", PIPE._close, left=("_CloseHandle",), some={"_CloseHandle": meth(None, [OSError])}, weight=2)
fun("pipeSend", PIPE._send_bytes, raw, weight=8)
fun("pipeRecv", PIPE._recv_bytes, left=("maxsize",), some={"maxsize": r_(None, None, 0, 5, 127, 128, 129, 10 ** 30, -5, True, "a", Num, lambda w: flt(w, 5.0), lambda w: flt(w, float("nan")), lambda w: flt(w, 300.5))}, weight=12, bad=(0, 0, .03, .1, .2))
fun("pipePoll", PIPE._poll, N.number, weight=3)
fun("moreData", PIPE._get_more_data, ov, r_(None, None, 0, 5, 8, 10, 100, 10 ** 30, True, "a", Num, lambda w: flt(w, 8.0), lambda w: flt(w, float("nan"))), weight=8)
W = M.ConnectionWrapper
fun("wrapInit", W.__init__, conn, some, some, weight=2)
fun("wrapSend", W.send, some)
fun("wrapRecv", W.recv)
fun("xmlDumps", M._xml_dumps, some, self_=None, weight=2)
fun("xmlLoads", M._xml_loads, r_(b"<a/>", "é€\U0001f600".encode(), b"\xff", b"a\xc3", b"\xed\xa0\x80", b"\xe2\x82", b"\xf5a", b"", bytearray(b"ab"), bytearray(b"\xe9"), "a", None, 5, lambda w: X(w, {"decode": meth(some)}), Key(b"k")), self_=None, weight=3)
fun("xmlAccept", M.XmlListener.accept, weight=3)
fun("xmlClient", lambda a, k: M.XmlClient(*a, **k), lambda w: tuple(some(w) for _ in range(w.rng.randrange(4))), C.kw, self_=None, weight=2)
fun("waitM", waited, r_(*[lambda w: known([some(w) for _ in range(w.rng.randrange(4))])] * 6, (), (1, 2), "ab", None, 5, lambda w: C.Each(w, some), lambda w: known({"a": 1})), self_=None, left=("timeout",), some={"timeout": N.number}, weight=14, bad=(0, 0, 0, .02, .05))
fun("reduceConn", M.reduce_connection, conn, self_=None)
fun("rebuildConn", M.rebuild_connection, lambda w: X(w, {"detach": meth(r_(7, X), [OSError])}), some, some, self_=None)
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    import sys
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
