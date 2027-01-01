"""Differential test of Lib/ssl.py.

    python3 difftest/textlibs_tls.py --cases 50000 --seed 1

The worlds and objects are those of textlibs_aioproactor.py. self, the contexts, the objects of _ssl, the sockets, the certificates and the buffers are stand-ins that write down what is asked of them. No socket is opened, no name is looked up, no certificate or key is read and no handshake is made; the base classes _SSLContext and socket are stand-ins too, by the cell __class__ of each method.
"""

import ssl as M
import sys
import types

import common
import textlibs_aioproactor as P
from textlibs_aioproactor import A, C, F, N, NS, Patch, T, U, V, X, Y, boolish, flt, future, given_flag, known, maybe, meth, no, nothing, opt, r_, rows, some, yes
from textlibs_mpprocess import Mod

for t in (U.OPS, U.WEIGHTS, F.OPS, F.WEIGHTS):
    t.clear()
C.World.aims = {"socket.inet_aton": .4, "socket.inet_pton": .4, ".AF_INET6": .15, "load_verify_locations": .15, "enum_certificates": .15, "VerifyMode": .6, "getpeername": .35, "recv": .5, "close": .5, "_sendfile_zerocopy": .6, "read": .35, "socket.connect": .15}
S = M.SSLContext
O, K = M.SSLObject, M.SSLSocket
SERVER, CLIENT = M.Purpose
T.VALUES[M.Purpose] = lambda x: {"m": str(x)}
LOST = [OSError, OSError, ValueError, KeyboardInterrupt]
Y.ERRNO[0] = r_(107, 107, 107, 22, 22, 9, None)
named = lambda w, n: N.Named(w, n)


class Host(str):
    """A name whose encoding is a call of the outside"""

    def encode(self, *a):
        return C.LAST[0].call("str.encode", (self, *a), {}, r_(b"h", b"xn--9ca", bytearray(b"h"), b"\xe9h", b"a\x80"), [UnicodeEncodeError])


class With(X):
    """A socket or a memoryview that a with statement gets; its __exit__() gives nothing true"""
    __enter__ = lambda self: self.w.call("with", (self,), {}, self.__dict__["inside"], [ValueError])
    __exit__ = lambda self, t, v, tb: self.w.call("with end", (self, v), {}, lambda w: None, [OSError])


class Bytes(X):
    """The bytes of a memoryview"""
    __len__ = lambda self: self.w.call("len", (self,), {}, r_(0, 1, 2, 3, 5), [ValueError])
    __getitem__ = lambda self, k: self.w.call("[]", (self, k), {}, X, [ValueError])


class Trusted(X):
    """The frozenset of the purposes of a certificate of Windows"""
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, lambda w: k in self.__dict__.setdefault("oids", w.rng.choice([("1.2.3",), ("1.2.3", "1.2.4"), ("1.2",)])), [TypeError])


class Flags(X):
    """Flags that are no int"""
    __and__ = lambda self, o: self.w.call("&", (self, o), {}, r_(0, 32, X), [TypeError])
    __iand__ = lambda self, o: self.w.call("&=", (self, o), {}, r_(0, 4, X), [TypeError])
    __ior__ = lambda self, o: self.w.call("|=", (self, o), {}, r_(0, 32, X), [TypeError])


for c in (With, Bytes, Trusted, Flags):
    c.__name__ = c.__qualname__ = "AnObject"


def within(w, inside):
    o = With(w)
    o.__dict__["inside"] = inside
    return o


class Ended(M.SSLError):
    """An SSLError that is asked for the first of its arguments"""

    @property
    def args(self):
        return First(self)

    @args.setter
    def args(self, v):
        BaseException.args.__set__(self, v)


class First(tuple):
    def __new__(cls, e):
        f = super().__new__(cls, BaseException.args.__get__(e))
        f.e = e
        return f

    def __getitem__(self, k):
        assert k == 0
        return C.LAST[0].call("args[0]", (self.e,), {}, r_(8, 8, 8, 1, 2, None), [])


Ended.__name__ = "SSLError"
GAVE_UP = M._GiveupOnSSLSendfile


def under(base, name):
    """The class that a method takes for its own, with the property or the method that it asks super() for"""
    class Asked:
        def __get__(self, o, t):
            return self if o is None else o.w.call(f"{base}.{name}.__get__", (o,), {}, GETS.get(name, X), [ValueError])

        def __set__(self, o, v):
            o.w.call(f"{base}.{name}.__set__", (o, v), {}, None, [ValueError, TypeError])
    Base = type("Base", (), {name: Asked()})
    return type("Under", (Base,), {})


GETS = {"_msg_callback": r_(None, *[lambda w: X(w, {"user_function": X})] * 4, 5), "verify_mode": r_(0, 1, 2, 7), "protocol": r_(2, 16, 17), "options": r_(0, 5), "verify_flags": r_(0, 32), "minimum_version": r_(-2, 771), "maximum_version": r_(-1, 772)}


def rebuilt(f, cls):
    """The function f with the cell __class__ of another class"""
    return types.FunctionType(f.__code__, M.__dict__, f.__name__, f.__defaults__, tuple(types.CellType(cls) if n == "__class__" else c for n, c in zip(f.__code__.co_freevars, f.__closure__ or ()))) if f.__code__.co_freevars else f


def self_of(cls, state):
    """An instance of the class that writes down what is asked of it"""
    class Me(A.Me, cls):
        __del__ = lambda self: None

        def __getattribute__(self, n):
            if n == "__class__" and sys._getframe(1).f_code.co_filename == M.__file__:
                return object.__getattribute__(self, "w").call("getattr", (self, n), {}, lambda w: of_class(w), [AttributeError])
            return super().__getattribute__(n)
    Me.__name__ = Me.__qualname__ = "AnObject"
    return {"self_": lambda w, gives={}: Me(w, state)}


free = {"self_": None}
isinstance_ = lambda w: lambda o, c: w.call("isinstance", (o, c), {}, r_(*[True] * 12, False, 0, X) if isinstance(o, (X, N.Named)) else isinstance(o, R), []) if c is w.asn else isinstance(o, c if isinstance(c, type) else str)
bad_path = [OSError, TypeError, ValueError]
four = r_(*[lambda w: (w.rng.choice([129, 130]), "serverAuth", "TLS Web", "1.2.3")] * 9, (1, 2, 3), (1, 2, 3, 4, 5), (), None, 5)
places = r_(*[("SSL_CERT_FILE", "/a", "SSL_CERT_DIR", "/b")] * 8, ("A", "/a", "B"), ("A",), (), None, ("A", "/a", "B", "/b", "C"))
moment = lambda w: (w.rng.choice([1999, 2018, 2049]), 1, w.rng.choice([1, 31]), w.rng.choice([0, 23]), w.rng.choice([0, 59]), w.rng.choice([0, 61]), 0, 1, -1)[:9 if w.rng.random() < .93 else w.rng.randrange(9)]
context = lambda w: X(w, {"load_verify_locations": nothing(OSError, FileNotFoundError, ValueError, TypeError), "load_cert_chain": nothing(OSError, FileNotFoundError, ValueError), "load_default_certs": nothing(*LOST), "verify_mode": r_(0, 1, 2, 2, X), "verify_flags": r_(0, 32, 5, Flags),
                          "wrap_socket": meth(peer, [ValueError, OSError])})
cert = lambda w: X(w, {"getpeercert": meth(r_(b"ab", None, X), [ValueError])})
peer = lambda w: within(w, lambda w: cert(w) if w.rng.random() < .97 else None) if w.rng.random() < .97 else None
piece = lambda w: (X(w) if w.rng.random() < .5 else b"c", w.rng.choice(["x509_asn", "x509_asn", "x509_asn", "pkcs_7_asn", X(w)]), w.rng.choice([True, True, False, Trusted(w), Trusted(w), X(w)]))
stored = lambda w: piece(w) if w.rng.random() < .97 else w.rng.choice([(1, 2), None, (1, 2, 3, 4)])


def out(w):
    Y.NOW[0] = C.LAST[0] = w
    fn = lambda n, give=some, exc=(RuntimeError,): w.fn(n, give, list(exc))
    w.asn = named(w, "_ASN1Object")
    purpose = NS(SERVER_AUTH=SERVER, CLIENT_AUTH=CLIENT)
    flags = Mod(w, "sys.flags", {"ignore_environment": r_(0, 0, 0, 1, X)})
    environ = NS(get=fn("os.environ.get", r_("/x", "/x", "", None, X)))
    path = NS(isfile=fn("os.path.isfile", r_(True, True, False, X), []), isdir=fn("os.path.isdir", r_(True, True, False, X), []))
    ssl_ = Mod(w, "_ssl", {"HAS_ALPN": r_(True, True, True, False, X)})
    ssl_.__dict__["held"] = dict(get_default_verify_paths=fn("_ssl.get_default_verify_paths", places, [MemoryError]), HOSTFLAG_NEVER_CHECK_SUBJECT=32, VERIFY_X509_PARTIAL_CHAIN=524288, VERIFY_X509_STRICT=32, ENCODING_DER=2)
    sys_ = Mod(w, "sys", {"platform": r_("linux", "linux", "win32")})
    sys_.__dict__["held"] = dict(flags=flags)
    socket_ = Mod(w, "socket", {"AF_INET6": r_(10, 10, 10, 10, 10, 10)})
    socket_.__dict__["held"] = dict(inet_aton=fn("socket.inet_aton", r_(b"\1\2\3\4", b"\0\0\0\1"), [OSError, OSError, TypeError]), inet_ntoa=fn("socket.inet_ntoa", r_(*["1.2.3.4"] * 6, "0.0.0.1"), [OSError]), inet_pton=fn("socket.inet_pton", r_(b"\0" * 15 + b"\1", b"\1\2\3\4"), [OSError, OSError, ValueError, TypeError]))
    kinds = [(M, n, fn(n, X, [ValueError, ValueError, TypeError])) for n in ("TLSVersion", "_TLSMessageType", "_TLSAlertType", "_SSLMethod", "VerifyFlags", "VerifyMode") if w.op != "tlpSet_minimum_version"]
    content = fn("_TLSContentType", r_(20, 21, 21, 22, 23, 256, 256, X), [ValueError])
    content.HEADER, content.ALERT = 256, 21
    if w.op != "tlpSet_minimum_version":
        kinds.append((M, "Options", fn("Options", X, [ValueError])))
    return V.Both(P.out(w), Patch((M, "sys", sys_), (M, "os", NS(environ=environ, path=path)), (M, "_ssl", ssl_), (M, "_socket", socket_), *kinds, (M, "_TLSContentType", content),
                                  (M, "warnings", NS(warn=fn("warnings.warn", None, [DeprecationWarning, RuntimeWarning]))), (M, "isinstance", isinstance_(w)), (M, "_ASN1Object", w.asn), (M, "Purpose", purpose),
                                  (M, "hasattr", lambda o, n: w.call("hasattr", (o, n), {}, r_(True, True, True, False), [])), (M, "callable", lambda o: w.call("callable", (o,), {}, r_(True, True, False), [])),
                                  (M, "_txt2obj", fn("_ssl.txt2obj", four, [ValueError, TypeError])), (M, "_nid2obj", fn("_ssl.nid2obj", four, [ValueError, TypeError])), (M, "DefaultVerifyPaths", fn("DefaultVerifyPaths", X, [TypeError])),
                                  (M, "base64", NS(b64encode=fn("base64.b64encode", r_(b"QQ==", X), [TypeError]), decodebytes=fn("base64.decodebytes", r_(b"ab"), [ValueError]))), (M, "str", str_(w)),
                                  (M, "enum_certificates", fn("enum_certificates", lambda w: known([stored(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .8 else rows(stored, 0, 1, 2)(w), [PermissionError, PermissionError, OSError])),
                                  (M, "create_connection", fn("create_connection", lambda w: within(w, X) if w.rng.random() < .97 else None, [OSError, TimeoutError])), (M, "_GLOBAL_DEFAULT_TIMEOUT", named(w, "_GLOBAL_DEFAULT_TIMEOUT")),
                                  (M, "_create_stdlib_context", fn("_create_stdlib_context", context, [ValueError, OSError])), (M, "memoryview", fn("memoryview", view, [TypeError, BufferError])), (M, "SSLObject", named(w, "SSLObject")),
                                  (M, "getattr", lambda o, n, *d: w.call("getattr", (o, n), {}, X, [AttributeError]) if isinstance(o, N.Named) else getattr(o, n, *d))), Patch((M, "SSLContext", fn("SSLContext", context, [ValueError]))) if w.op in ("tldDefault", "tldLoose") else Patch())


def view(w):
    """What memoryview() gives"""
    gives = {"nbytes": r_(0, 5, 100, X), "cast": meth(lambda w: within(w, Bytes) if w.rng.random() < .98 else 5, [TypeError])}
    return within(w, lambda w: X(w, gives) if w.rng.random() < .98 else None)


def str_(w):
    """str() with two arguments is a call; with one it is that of the value, and str(self.__class__) too"""
    return lambda *a: w.call("str", a, {}, r_("QQ==", "QQ==\nQQ==", ""), [UnicodeDecodeError, TypeError]) if len(a) == 2 else str(*a)


def add(n, f, *fixed, **k):
    def outside(w):
        w.op, w.pool = n, None
        return out(w)
    F.op(n, f, *fixed, **{"outside": outside, "bad": (0, 0, 0, .02, .08), "weight": 1, **k})


def worded(f):
    """f, whose TypeError or ValueError with an object has the text that str() gives when it is raised; a __str__() that raises then comes out"""
    def g(*a, **k):
        try:
            return f(*a, **k)
        except (TypeError, ValueError) as e:
            if len(e.args) != 1 or not isinstance(e.args[0], X):
                raise
            x = e
        raise type(x)(str(x))
    return g


# ---- names, addresses, dates and certificates
label = lambda w: w.rng.choice(["a", "b", "A", "B", "", "www", "*", "É", "é", "İ", "xn--9ca", "x*", "*x", "**"])


def pair(w):
    """A name of a certificate, and a host that is often one that it stands for"""
    l = [label(w) for _ in range(w.rng.choice([0, 1, 2, 2, 3, 3, 4]))]
    if l and w.rng.random() < .5:
        l = ["*" if k == 0 else "b" if "*" in x else x for k, x in enumerate(l)]
    h = [w.rng.choice([x, x, x.lower(), x.swapcase(), label(w)]) if "*" not in x else w.rng.choice(["q", "www", "", "a.b"]) for x in l]
    w.host = ".".join(h) + w.rng.choice(["", "", "", "."])
    return ".".join(l) + w.rng.choice(["", "", "", "."]) if w.rng.random() < .97 else None


add("tltMatch", M._dnsname_match, pair, lambda w: w.host, **free, weight=14)
add("tltPack", M._inet_paton, r_(*["1.2.3.4"] * 9, "0.0.0.1", "::1", "127.1", "", "é", None, X, b"1.2.3.4", 5), **free, weight=5)
add("tltSame", M._ipaddress_match, r_("1.2.3.4", "1.2.3.4", "1.2.3.4\n", "1.2.3.4 ", " 1.2.3.4", "0.0.0.1\x1c", "::1\n", "", "x\u2003"), r_(b"\1\2\3\4", b"\1\2\3\4", b"\0" * 15 + b"\1", "1.2.3.4", None, X), **free, weight=5)
add("tltPaths", M.get_default_verify_paths, **free, weight=4)


class Tup:
    """The base class whose __new__() makes the named tuple"""

    def __new__(cls, *a):
        return C.LAST[0].call("super().__new__", (cls, *a), {}, X, [TypeError])


Sub = type("Sub", (Tup,), {})
klass = lambda w: w.rng.choice([Sub, Own])
Own = type("Own", (Sub,), {})
T.VALUES[type] = lambda x: {"m": x.__name__}
R = M._ASN1Object
number = r_(129, 130, 0, -1, None, "serverAuth", "1.3.6", X)
for n, f in ("New", R.__new__), ("Id", R.__dict__["fromnid"].__func__), ("Name", R.__dict__["fromname"].__func__):
    add("tlo" + n, rebuilt(f, Sub), klass, number, **free)


def when(w):
    m = w.rng.choice(["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec", "jan", "DEC", "oCT", "Foo", "ja", "", "Ja1", "\u01c6an", "ßan", "J'a"])
    return m + w.rng.choice(["  5 09:34:43 2018 GMT", " 5 09:34:43 2018 GMT", "", " ", "x"])


def timed(f):
    """time.strptime() and calendar.timegm() are read inside of the function."""
    import calendar
    import time

    def run(t):
        w = C.LAST[0]
        with Patch((time, "strptime", w.fn("time.strptime", moment, [ValueError])), (calendar, "timegm", w.fn("calendar.timegm", r_(5, 0, -1), [ValueError]))):
            return f(t)
    return run


odd = r_(b"Jan  5 09:34:43 2018 GMT", bytearray(b"Jan x"), b"", bytearray(), b"Ja'", None, 5, True, 10 ** 30, lambda w: flt(w, 2.5), (), ("J", "a", "n", "x"), lambda w: known(["J"]), lambda w: known([]), lambda w: known({}), lambda w: known({"Jan": 1}))
add("tltTime", timed(M.cert_time_to_seconds), lambda w: odd(w) if w.rng.random() < .3 else when(w), **free, weight=5)
add("tltPem", M.DER_cert_to_PEM_cert, r_(b"ab", b"", None, "x", X), **free, weight=2)
HEAD, FOOT = M.PEM_HEADER, M.PEM_FOOTER


def pem(w):
    c = lambda *l: w.rng.choice(l)
    return c(*[""] * 12, " ", "\n", "x") + c(*[HEAD] * 10, HEAD[:-1], HEAD.lower()) + c("\nQQ==\n", "\nQQ==\n", "QQ==", "", "é", "\x80", "\udc80", HEAD) + c(*[FOOT] * 12, FOOT[1:], FOOT[5:], FOOT.lower()) + c("", "\n", " \n\x1f", "\u2003", "x")


add("tltDer", M.PEM_cert_to_DER_cert, lambda w: w.rng.choice([odd(w), odd(w), (HEAD + "QQ==" + FOOT).encode(), bytearray((HEAD + FOOT).encode())]) if w.rng.random() < .3 else pem(w), **free, weight=5)
add("tltMethod", M.get_protocol_name, r_(2, 3, 4, 5, 16, 17, 2, 3, 4, 5, 16, 17, 0, 1, 6, True, None, "2", lambda w: flt(w, 2.0), (2,), lambda w: known([2]), lambda w: known({}), lambda w: bytearray(b"x"), M.PROTOCOL_TLS, M.PROTOCOL_TLS_SERVER), **free, weight=3)

# ---- SSLContext
host = lambda w: w.rng.choice([None, Host("h"), Host("é"), Host(""), b"h", b"\xe9", bytearray(b"h"), X(w, {"decode": meth(r_("h", X), [UnicodeDecodeError])}), 5])
protocol = r_("h2", "http/1.1", "h2", "a", "", "é", "a" * 255, "a" * 256, b"h2", None, 5, X)
fine = r_("h2", "http/1.1", "a", "a" * 255)
protocols = lambda w: known([(fine if w.rng.random() < .9 else protocol)(w) for _ in range(w.rng.randrange(4))]) if w.rng.random() < .6 else w.rng.choice([("h2",), (), "h2", None, 5, b"h2", rows(fine, 0, 1, 2)(w)])
CTX = {"sslsocket_class": lambda w: X(w, {"_create": meth(X, LOST)}), "sslobject_class": lambda w: X(w, {"_create": meth(X, LOST)}), "_encode_hostname": meth(r_("h", None, X), [UnicodeEncodeError, UnicodeDecodeError]), "_set_npn_protocols": nothing(ValueError), "_set_alpn_protocols": nothing(ValueError),
       "load_verify_locations": nothing(M.SSLError, M.SSLCertVerificationError, PermissionError, ValueError), "_windows_cert_stores": r_(("CA", "ROOT"), ("CA", "ROOT"), (), None, lambda w: rows(X, 0, 1, 2)(w)), "_load_windows_store_certs": nothing(OSError), "set_default_verify_paths": nothing(M.SSLError),
       "options": r_(33554435, 1, 0, 2 ** 31 + 33554432, Flags), "_host_flags": r_(0, 4, 32, 36, 33, Flags)}
me = self_of(object, CTX)
side, limit = r_(True, False, 0, X), r_(None, X)
add("tlcNew", lambda c, *a, **k: of_new(c, *a, **k), lambda w: named(w, "SSLContext"), **free, **opt(protocol=r_(None, 2, 16, 17, 5, X)), weight=2)


def of_new(c, *a, **k):
    w = C.LAST[0]
    with Patch((M, "_SSLContext", NS(__new__=w.fn("_SSLContext.__new__", X, [ValueError, TypeError])))):
        return S.__new__(c, *a, **k, **({"more": 1} if w.rng.random() < .3 else {}))


add("tlcHost", S._encode_hostname, host, **me, weight=4)
add("tlcWrap", S.wrap_socket, X, **me, **opt(server_side=side, do_handshake_on_connect=side, suppress_ragged_eofs=side, server_hostname=r_("h", None, ""), session=maybe(X)), weight=2)
add("tlcBio", S.wrap_bio, X, X, **me, **opt(server_side=side, server_hostname=r_("h", None, ""), session=maybe(X)), weight=2)
add("tlcNpn", S.set_npn_protocols, protocols, **me, weight=4)
add("tlcAlpn", S.set_alpn_protocols, protocols, **me, weight=6)
add("tlcName", S.set_servername_callback, maybe(X, .25), **me, weight=2)
SHIM = next(c for c in S.set_servername_callback.__code__.co_consts if isinstance(c, types.CodeType))
INNER = next(c for c in S._msg_callback.fset.__code__.co_consts if isinstance(c, types.CodeType))
old = T.VALUES[types.FunctionType]


def function(f):
    """The functions that the setters make: they are known by what they hold on to."""
    if f.__code__ not in (SHIM, INNER):
        return old(f)
    v = dict(zip(f.__code__.co_freevars, [U.val(c.cell_contents) for c in f.__closure__]))
    return [{"m": "shim_cb"}, v["self"], v["server_name_callback"]] if f.__code__ is SHIM else [{"m": "inner"}, v["callback"], U.val(f.user_function)]


T.VALUES[types.FunctionType] = function


def shim(o, f, *a):
    return types.FunctionType(SHIM, M.__dict__, "shim_cb", (), tuple(types.CellType({"self": o, "server_name_callback": f}[n]) for n in SHIM.co_freevars))(*a)


add("tlcShim", shim, X, X, r_("h", None, "xn--9ca"), X, **me, weight=2)
aim = lambda w: X(w, {"oid": r_("1.2.3", "1.2.3", "1.2.4")})
add("tlcStore", S._load_windows_store_certs, r_("CA", "ROOT"), aim, **me, weight=8)
add("tlcLoad", worded(S.load_default_certs), **me, **opt(purpose=r_(aim, aim, aim, SERVER, CLIENT, None, "x", 5)), weight=4)
for n in ("minimum_version", "maximum_version", "options", "protocol", "verify_flags", "verify_mode", "_msg_callback"):
    p, u = getattr(S, n), under("_SSLContext", n)
    own = self_of(u, {k: v for k, v in CTX.items() if k != n})

    def on(f, u=u):
        g = rebuilt(f, u)

        def run(o, *a):
            with Patch((M, "SSLContext", u)):
                return g(o, *a)
        return run
    add("tlpGet_" + n, on(p.fget), **own)
    if p.fset:
        add("tlpSet_" + n, on(p.fset), {"minimum_version": r_(768, 768, 769, 771, 772, -2, None, X), "_msg_callback": maybe(X, .2)}.get(n, r_(0, 1, 2, 5, None, X)), **own, weight=3 if n == "minimum_version" else 1)
add("tlpCommon", S.hostname_checks_common_name.fget, **me)
add("tlpSetCommon", S.hostname_checks_common_name.fset, r_(True, False, 0, 1, None, X), **me)
ALWAYS = [c for c in next(c for c in compile(open(M.__file__, encoding="utf-8").read(), M.__file__, "exec").co_consts if isinstance(c, types.CodeType) and c.co_name == "SSLContext").co_consts if isinstance(c, types.CodeType) and c.co_name == "hostname_checks_common_name" and c.co_argcount == 1][-1]
assert ALWAYS.co_firstlineno in (590, 591)
add("tlpAlways", types.FunctionType(ALWAYS, M.__dict__), **me, weight=.3)


def inner(f, *a):
    w = C.LAST[0]
    g = types.FunctionType(INNER, M.__dict__, "inner", (), (types.CellType(f),))
    return g(*a)


code = r_(772, 771, 20, 21, 22, 256, 257, 1, X)
add("tlcInner", inner, X, X, r_("read", "write"), code, code, code, lambda w: b"ab", **free, weight=8)

# ---- the contexts that the module makes
file = r_(None, None, None, "/f", "", X)
plan = lambda w: w.rng.choice([X(w), X(w), X(w), SERVER, SERVER, CLIENT, CLIENT, CLIENT, 5, None, "x"])
FOUR = dict(cafile=file, capath=file, cadata=r_(None, None, "c", b"c", b""))
by_name = lambda f, *names: lambda *a, **k: f(*a[:1], **dict(zip(names, a[1:])), **k)
add("tldDefault", worded(by_name(M.create_default_context, *FOUR)), **free, **opt(purpose=plan, **FOUR), weight=8)
LOOSE = dict(cert_reqs=r_(0, 1, 2, None, X), check_hostname=r_(True, False, 0, X), purpose=plan, certfile=file, keyfile=file, **FOUR)
add("tldLoose", worded(by_name(M._create_unverified_context, *LOOSE)), **free, **opt(protocol=r_(None, None, 2, 16, 17, X), **LOOSE), weight=12)
add("tldPeer", M.get_server_certificate, r_(*[("h", 443)] * 9, ("h",), None, ("h", 1, 2)), **free, **opt(ssl_version=r_(2, 16, X), ca_certs=r_(None, "/f", ""), timeout=r_(None, 5, X)), weight=4)
# ---- SSLObject and SSLSocket
CHAIN = lambda w: X(w, {"public_bytes": meth(r_(b"ab", b"c", X), [ValueError])})
chain = r_(None, None, *[lambda w: known([CHAIN(w) for _ in range(w.rng.randrange(4))])] * 3, rows(CHAIN, 0, 1, 2))
CALLS = "selected_alpn_protocol cipher group client_sigalg server_sigalg shared_ciphers compression pending version verify_client_post_handshake".split()
READ = [Ended, Ended, Ended, Ended, OSError, ValueError, KeyboardInterrupt]
TLSOBJ = {**{n: meth(some, LOST) for n in [*CALLS, "shutdown", "write", "getpeercert", "get_channel_binding", "do_handshake"]}, "read": meth(r_(b"ab", 2, X), READ), "get_verified_chain": meth(chain, [OSError]), "get_unverified_chain": meth(chain, [OSError]),
          "context": X, "session": maybe(X), "session_reused": r_(True, False, None), "server_side": r_(True, False), "server_hostname": r_("h", None), "uses_ktls_for_send": meth(r_(True, True, True, False, X), [OSError]), "sendfile": maybe(X, .3)}
tlsobj = lambda w: X(w, TLSOBJ)
of_class = lambda w: X(w, {"__name__": r_("SSLSocket", "SSLObject", "Mine", X)})
checked = dict(context=lambda w: X(w, {"check_hostname": r_(True, False, False, X)}) if w.rng.random() < .97 else None, server_hostname=r_("h", "h", None, "", X), session=r_(None, None, None, 0, X))
add("toxCheck", by_name(M._check_sslobject_params, *checked), side, **free, **opt(**checked), weight=6)
OBJ = {"_sslobj": lambda w: tlsobj(w) if w.rng.random() < .95 else None, "__class__": of_class}
obj = self_of(object, OBJ)
add("toxNo", O.__init__, **obj, **opt(a=X), weight=.5)
wraps = lambda w: X(w, {"_wrap_bio": meth(X, LOST), "check_hostname": r_(True, False, X)}) if w.rng.random() < .97 else None
maker = lambda w: X(w, {"__new__": meth(lambda w: X(w), [TypeError])})
MAKE = dict(server_side=side, server_hostname=r_("h", "h", "h", None, ""), session=r_(None, None, None, X), context=wraps)
add("toxMake", lambda c, i, u, *a, **k: O.__dict__["_create"].__func__(c, i, u, *a, **k), maker, X, X, **free, **opt(**MAKE), weight=5)
for n in ("context", "session", "session_reused", "server_side", "server_hostname"):
    add("toxGet_" + n, getattr(O, n).fget, **obj, weight=.5)
    if getattr(O, n).fset:
        add("toxSet_" + n, getattr(O, n).fset, some, **obj, weight=.5)
for n in CALLS:
    add("toxCall_" + n, getattr(O, n), **obj, weight=.4)
add("toxCall_shutdown", O.unwrap, **obj, weight=.5)
size = r_(0, 5, 1024, None, X)
add("toxRead", O.read, **obj, **opt(len=size, buffer=maybe(X)))
add("toxWrite", O.write, some, **obj, weight=.5)
add("toxCert", O.getpeercert, **obj, **opt(binary_form=side), weight=.7)
binding = r_("tls-unique", "tls-unique", "tls-exporter", "", None, 5)
add("toxBinding", O.get_channel_binding, **obj, **opt(cb_type=binding), weight=.7)
add("toxChain_get_verified_chain", O.get_verified_chain, **obj)
add("toxChain_get_unverified_chain", O.get_unverified_chain, **obj)
add("toxNpn", O.selected_npn_protocol, **obj, weight=.5)
add("toxShake", O.do_handshake, **obj, weight=.5)
add("toxDoc", M._sslcopydoc, lambda w: X(w, {"__name__": r_("read", "x")}), **free, weight=.7)


class Made(M.SSLError):
    """The SSLError that _create() makes: what is set on it is written down."""

    def __setattr__(self, n, v):
        BaseException.__setattr__(self, n, v) if n in ("args", "known") else C.LAST[0].call("setattr", (self, n, v), {}, None, [AttributeError])


Made.__name__ = "SSLError"


def over(n):
    """The class under SSLSocket, whose method n is that of socket.socket"""
    give = {"accept": lambda w: (X(w), addr(w)) if w.rng.random() < .96 else w.rng.choice([None, (1,), (1, 2, 3)]), "connect_ex": r_(0, 0, 0, 111, None, X), "connect": None}.get(n, some)

    def asked(self, *a, **k):
        return self.w.call("socket." + n, (self, *a), k, give, LOST)
    return type("Under", (type("Base", (), {n: asked}),), {})


addr = P.addr
timeout = r_(None, None, lambda w: flt(w, 0.0), lambda w: flt(w, 0.0), lambda w: flt(w, 5.5), 0, 5, X)
wrapping = lambda w: X(w, {"_wrap_socket": meth(tlsobj, LOST), "wrap_socket": meth(X, LOST), "_encode_hostname": meth(r_("h", None), [UnicodeEncodeError]), "check_hostname": r_(True, False, False, X)}) if w.rng.random() < .97 else None
CONNECT = ("tosReal",)
SOCK = {"_sslobj": lambda w: None if w.rng.random() < (.9 if w.op in CONNECT else .05 if w.op in ("tosUnwrap", "tosPost", "tosWrite") else .7 if w.op in ("tosSendTo", "tosRecvFrom", "tosRecvFromInto") else .2) else tlsobj(w), "__class__": of_class, "_context": wrapping, "context": wrapping, "_session": maybe(X), "server_side": r_(*[False] * 9, True, X), "server_hostname": r_("h", None),
        "_connected": lambda w: w.rng.random() < .1 if w.op in CONNECT else r_(True, False, X)(w), "_checkClosed": nothing(ValueError), "_check_connected": nothing(OSError), "getpeername": meth(addr, [OSError]), "settimeout": nothing(OSError, ValueError), "gettimeout": meth(lambda w: None if w.op == "tosCreate" and w.rng.random() < .8 else timeout(w), [OSError]),
        "do_handshake_on_connect": r_(True, True, False, X), "do_handshake": nothing(*LOST, Ended), "suppress_ragged_eofs": r_(True, True, True, False, X), "read": meth(r_(b"ab", 2, X), LOST), "send": meth(r_(1, 1, 1, 2, 2, 3, X, None), LOST), "_sendfile_use_send": meth(some, LOST),
        "_sendfile_zerocopy": meth(r_(5, 0, X), [GAVE_UP, GAVE_UP, GAVE_UP, OSError]), "_real_connect": meth(r_(None, 0, 111), LOST), "recv": meth(r_(b"", b"", b"", b"a", X), [OSError]), "getblocking": meth(r_(True, False), [OSError]), "setblocking": nothing(OSError), "close": nothing(OSError, OSError, ValueError)}


def sock_op(n, name, *fixed, f=None, **k):
    """A method of SSLSocket whose super() is the stand-in for socket.socket"""
    u = over(name)
    add(n, rebuilt(f or K.__dict__[name], u), *fixed, **self_of(u, SOCK), **k)


add("tosNo", K.__init__, **self_of(object, SOCK), **opt(a=X), weight=.5)
plain = self_of(object, SOCK)
add("tosContext", K.context.fget, **plain, weight=.4)
add("tosSetContext", K.context.fset, X, **plain)
add("tosSession", K.session.fget, **plain, weight=.5)
add("tosReused", K.session_reused.fget, **plain, weight=.5)
add("tosSetSession", K.session.fset, X, **plain)
add("tosDup", K.dup, **plain, weight=.5)
add("tosPass", K._checkClosed, **plain, **opt(msg=X), weight=.3)
add("tosLinked", K._check_connected, **plain)
add("tosWrite", K.write, some, **plain)
add("tosCert", K.getpeercert, **plain, **opt(binary_form=side))
add("tosChain_get_verified_chain", K.get_verified_chain, **plain)
add("tosChain_get_unverified_chain", K.get_unverified_chain, **plain)
add("tosNpn", K.selected_npn_protocol, **plain, weight=.5)
add("tosAlpn", K.selected_alpn_protocol, **plain)
for n in CALLS[1:8]:
    add("tosCall_" + n, getattr(K, n), **plain, weight=.5)
add("tosVersion", K.version, **plain, weight=.5)
add("tosUnwrap", K.unwrap, **plain)
add("tosPost", K.verify_client_post_handshake, **plain)
add("tosBinding", K.get_channel_binding, **plain, **opt(cb_type=binding), weight=2)
sock_op("tosShut", "shutdown", r_(0, 1, 2, X))
sock_op("tosClose", "_real_close")
zero = r_(0, 0, 0, 1, False, None, X)
sock_op("tosSend", "send", some, **opt(flags=zero), weight=2)
sock_op("tosSendTo", "sendto", some, r_(0, 1, ("h", 80), X), **opt(addr=r_(None, ("h", 80), X)), weight=2)
for n in ("sendmsg", "recvmsg", "recvmsg_into"):
    add("tosNever_" + n, getattr(K, n), **plain, **opt(a=X), weight=.5)
sock_op("tosRecv", "recv", **opt(buflen=size, flags=zero), weight=2)
sock_op("tosRecvFrom", "recvfrom", **opt(buflen=size, flags=zero), weight=2)
sock_op("tosRecvFromInto", "recvfrom_into", X, **opt(nbytes=size, flags=zero), weight=2)
add("tosRead", K.read, **plain, **opt(len=size, buffer=maybe(X)), weight=7)
sock_op("tosInto", "recv_into", r_(X, X, X, X, None, b"ab"), **opt(nbytes=r_(None, None, 0, 5, X), flags=zero), weight=6)
sock_op("tosSendAll", "sendall", r_(X, b"ab", "ab"), **opt(flags=zero), weight=10)
sock_op("tosSendFile", "sendfile", X, **opt(offset=r_(0, 5, X), count=r_(None, 5)), weight=14)
add("tosShake", K.do_handshake, **plain, **opt(block=side), weight=6)
DIAL = type("Under", (type("Base", (), {n: over(n).__base__.__dict__[n] for n in ("connect", "connect_ex")}),), {})
add("tosReal", rebuilt(K._real_connect, DIAL), addr, r_(True, False, False, X), **self_of(DIAL, SOCK), weight=10)
add("tosConnect", K.connect, addr, **plain, weight=.5)
add("tosConnectEx", K.connect_ex, addr, **plain, weight=.5)
sock_op("tosAccept", "accept", weight=3)


class Fresh(type("Base", (), {"__init__": lambda self, *a, **k: self.w.call("socket.__init__", (self, *a), k, None, [OSError])})):
    """The class that _create() takes for SSLSocket"""


class New(A.Me, Fresh):
    """A new instance: its __init__() is called by the function that is tested."""

    def __init__(self, w=None, gives={}, **k):
        A.Me.__init__(self, w, gives)


New.__name__ = New.__qualname__ = "AnObject"
plainsock = lambda w: X(w, {"getsockopt": meth(r_(*[1] * 40, 2, X), [OSError]), "gettimeout": meth(lambda w: timeout(w) if w.rng.random() < .15 else None, [OSError]), "family": r_(2, 10), "type": r_(1, 5), "proto": r_(0, 6), "fileno": meth(r_(5, 7), [OSError]), "detach": nothing(OSError)})
CREATE = dict(server_side=r_(False, False, False, True, X), do_handshake_on_connect=r_(True, True, False, X), suppress_ragged_eofs=side, server_hostname=r_("h", "h", "h", None, ""), context=wrapping, session=r_(None, None, None, X))


def created(c, q, *a, **k):
    w = C.LAST[0]
    with Patch((M, "SSLSocket", Fresh), (M, "SSLError", w.fn("SSLError", lambda w: U.P.make(Made, "e"), []))):
        return K.__dict__["_create"].__func__(c, q, *a, **k)


PEER = {**SOCK, "_sslobj": tlsobj, "getpeername": lambda w: meth(addr, [OSError])(w) if w.rng.random() < .6 else meth(addr, [OSError, ConnectionResetError])(w)}
add("tosCreate", created, lambda w: X(w, {"__new__": meth(lambda w: New(w, PEER), [TypeError])}), plainsock, **free, **opt(**CREATE), weight=20, bad=(0, 0, 0, 0, .03))
create = F.OPS["tosCreate"]


def with_context(w):
    """Most calls of _create() give a context, and a host name when they are for the side of a client only; the others end at the second step."""
    free = w.rng.random() < .15
    while True:
        r = create(w)
        side, _, _, host, context, session = (x and x[0] for x in r[0].left)
        server = bool(side is not None and side is not False)
        if (isinstance(context, X) and server == (not host) and not (server and session is not None)) or free:
            return r


F.OPS["tosCreate"] = with_context
U.OPS.update(F.OPS)
U.WEIGHTS.update(F.WEIGHTS)
for n, f in list(U.OPS.items()):
    U.OPS[n] = (lambda n, f: lambda w: (setattr(w, "op", n), C.LAST.__setitem__(0, w), f(w))[2])(n, f)
T.NAMES = ()

if __name__ == "__main__":
    import atexit
    if "--seen" in sys.argv:
        sys.argv.remove("--seen")
        atexit.register(lambda: print(dict(sorted(U.SEEN.items()))))
    common.main(T.gen_case, U.run_python)
