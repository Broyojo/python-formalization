"""Lib/webbrowser.py, in the way of textlibs_platform2.py.

The functions run unchanged, in copies of the module that were loaded as on Linux, macOS, Windows and iOS; os, subprocess, shutil, shlex, sys, the imports
and the other functions and classes of the module are calls that are answered at random. No browser and no other program is started, and no network is used.
"""

import builtins
import collections
import linecache
import sys
import types
import webbrowser

import common
import textlibs_ftplib as F
import textlibs_imaplib as I
import textlibs_os as Q0
import textlibs_pdbout as P
import textlibs_platform as B
import textlibs_platform2 as C
import textlibs_poplib as L
import textlibs_sax as A
import textlibs_shelve as S
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X

thing, method, Const = I.thing, S.method, B.Const
SEEN = collections.Counter()
REFS = C.REFS
FILE = webbrowser.__file__
old_val = C.val


class Meta(type):
    """A class of the module that stands for itself: a call of it and isinstance() with it are calls of the outside"""

    def __call__(cls, *a, **k):
        if X.NOW[0].op == "get" and cls.__name__ == "Konqueror":  # a value of the dict that is called
            return X.NOW[0].call("call", (cls,), {}, Browser)
        return X.NOW[0].call(cls.__name__, a, k, Browser)

    def __instancecheck__(cls, x):
        return X.NOW[0].call("isinstance", (x, cls), {}, lambda w: w.rng.random() < .4)


STANDS = {n: Meta(n, (), {}) for n in ("BackgroundBrowser", "GenericBrowser", "Konqueror", "Mozilla", "Epiphany", "Chrome", "Opera", "Edge", "Elinks", "MacOS", "IOSBrowser", "WindowsDefault")}


def val(x):
    return [{"m": "class"}, x.__name__] if type(x) is Meta else old_val(x)


F.val = P.val = Q0.val = M.val = X.val = I.val = L.val = S.val = A.val = B.val = C.val = val


def load(platform):
    """The module as it is on another system"""
    was, had = sys.platform, sys.modules.get("_ios_support")
    m = types.ModuleType("webbrowser_" + platform)
    m.__file__ = FILE
    sys.modules["_ios_support"] = types.SimpleNamespace(objc=None)
    sys.platform = platform
    try:
        with open(FILE, encoding="utf-8") as f:
            exec(compile(f.read(), FILE, "exec"), vars(m))
    finally:
        sys.platform = was
        del sys.modules["_ios_support"]
        if had is not None:
            sys.modules["_ios_support"] = had
    return m


MODS = {p: load(p) for p in ("linux", "darwin", "win32", "ios")}
FIRST = {p: dict(vars(m)) for p, m in MODS.items()}
INIT = {p: m.BaseBrowser.__init__ for p, m in MODS.items()}


def compare(self, sign, o):
    """The sides as they stand in the source, by the line that asks"""
    f = sys._getframe(1)
    while f and f.f_code.co_filename != FILE:
        f = f.f_back
    line = linecache.getline(FILE, f.f_lineno) if f else ""
    # the text on the left of the first is made by an f-string; self is on the right of the second when it is what .basename gave just now
    turned = "== _os_preferred_browser" in line or "== controller.basename" in line and self.w.script[-1][:2] == ["ok", val(self)]
    return self.w.call(sign, (o, self) if turned else (self, o), {}, X.truth)


DIGITS = ["\xe9", "\uff11", "\u0661", "\u2003\u0660\xa0", "\uff11\xe9", "\u2003 1", "\xa0-1\n", "+\uff10", "0_\u0661", "\U0001d7ec", "\xb2", "\x1f1", "1\x7f\xe9", b"1", b"\xe9", 1.0]


class Environ(dict):
    """The data of os.environ of Windows: names in capitals, and each name that is asked for is put into capitals (Lib/os.py)"""
    get = lambda self, k, d=None: dict.get(self, k.upper(), d)
    __contains__ = lambda self, k: dict.__contains__(self, k.upper())
    __getitem__ = lambda self, k: dict.__getitem__(self, k.upper())


URLS = ["http://a.b/", "https://a", "HTTP://x", "file:///a", " -x", "-a", "\u2003-a", "a%action", "%action", "%s", "", "a\"b", ":", "a:b:c", "\x1f-", "\xe9:", "http", "\u0130:x", "--\u0301", "https:", "a'b-", "\ud800"]


def url(w):
    r = w.rng
    return r.choice(URLS) if r.random() < .82 else r.choice([None, 0, 5, b"", b"-a", b" x", bytearray(b"-"), ["-"], (), {}, 10 ** 4300]) if r.random() < .5 else I.It(w) if r.random() < .8 else I.Word(w, r.choice(["-a", "http:x"]))


def text(w):
    r = w.rng
    return r.choice(["", "a", "-n", "a b", "firefox", "%s", "x%s%s", "%action", "openURL(%s%action)", "-new-tab", ",new-tab"]) if r.random() < .93 else thing(w)


def words(w):
    r = w.rng
    k = r.random()
    if k < .8:
        l = [text(w) for _ in range(r.randrange(4))]
        return l if r.random() < .8 else tuple(l)
    w.member = text
    return C.Row(w) if k < .9 else r.choice([None, 5, "a%s", b"ab", {}, {"%s": 1}])


for _n, _give in (("lstrip", lambda w: w.rng.choice(["-a", "a", ""]) if w.rng.random() < .8 else thing(w)), ("partition", lambda w: C.row(lambda w: w.rng.choice(["http", "HTTPS", "file", ""]) if w.rng.random() < .9 else thing(w), lambda w: w.rng.choice([":", ""]) if w.rng.random() < .9 else thing(w), thing)(w)),
                  ("lower", lambda w: w.rng.choice(["http", "https", "firefox", "a"]) if w.rng.random() < .8 else thing(w)), ("get", lambda w: thing(w))):
    for _c in I.It, I.Word:
        setattr(_c, _n, method(_n, _give))
I.It.encode = X.Asked.encode = method("encode", lambda w: b"a" if w.rng.random() < .5 else thing(w))
for _c in {I.Word, X.Word}:
    _c.replace = method("replace", lambda w: w.rng.choice(["http://a", "a:b", "-a", ""]) if w.rng.random() < .5 else thing(w))
X.Own.__format__ = X.Asked.__format__ = I.It.__format__  # the text of any object in an f-string is one call
I.It.basename = property(method(".basename", lambda w: w.rng.choice(NAMES) if w.rng.random() < .8 else I.known(w) if w.rng.random() < .5 else I.It(w)))
NAMES = ["firefox", "chrome", "a", "Firefox", "links", "x y", "b", "A\u03a3", "\u03a3"]


class Lock(I.It):
    __enter__ = method("__enter__")

    def __exit__(self, t, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, None, None, False, 0, True, 1, "a"]))


class Browser(I.It):
    """A browser that is registered"""
    open = method("open", X.truth)


class Set(I.It):
    """One whose attributes are set, which is a call"""

    def __setattr__(self, n, v):
        self.w.call("setattr", (self, n, v)) if n in ("name", "basename", "argtypes", "restype") else object.__setattr__(self, n, v)


class Copy(Set):
    pass


class TimeoutExpired(Exception):
    pass


class Process(I.It):
    wait = method("wait", lambda w: w.rng.choice([0, 0, 1, None, -9]) if w.rng.random() < .85 else thing(w), [TimeoutExpired, OSError])
    poll = method("poll", lambda w: w.rng.choice([None, None, 0, 1]) if w.rng.random() < .9 else thing(w), [OSError])
    returncode = property(method(".returncode", lambda w: w.rng.choice([0, 0, 1, False, 0.0, -1, None, "0"]) if w.rng.random() < .9 else I.It(w)))


class Pipe(I.It):
    write, close = method("write"), method("close", lambda w: w.rng.choice([None, None, 256, 0]) if w.rng.random() < .85 else thing(w))


class Send(Set):
    __call__ = method("call")


class Objc(I.It):
    objc_getClass, sel_registerName = method("objc_getClass"), method("sel_registerName")
    objc_msgSend = property(method(".objc_msgSend", Send))


class Raw(I.It):
    decode = method("decode", lambda w: strips(w))


class Strip(I.It):
    strip = method("strip", lambda w: w.rng.choice(["firefox.desktop", ""]) if w.rng.random() < .7 else thing(w))


def strips(w):
    return w.rng.choice(["firefox.desktop\n", "", " a.desktop", "x\x1c"]) if w.rng.random() < .8 else Strip(w)


class Parser(I.It):
    add_argument, parse_args = method("add_argument"), method("parse_args")
    add_mutually_exclusive_group = method("add_mutually_exclusive_group", lambda w: Parser(w) if w.rng.random() < .95 else I.known(w))


class Args(I.It):
    url, new_win = property(method(".url", url)), property(method(".new_win"))


class Group(I.It):
    """What a plist holds in the place of a dict"""
    get = method("get", lambda w: handler(w) if w.rng.random() < .3 else w.rng.choice(["https", "http", "com.a", "", None]) if w.rng.random() < .8 else handlers(w))


def handler(w):
    r = w.rng
    k = r.random()
    if k < .8:
        d = {"LSHandlerURLScheme": r.choice(["https", "https", "http", "mailto"]), "LSHandlerRoleAll": r.choice(["com.a", "", None, 0, I.It(w)]), "LSHandlerRoleViewer": r.choice(["com.b", "", None, 5])}
        return {n: d[n] for n in d if r.random() < .8}
    return Group(w) if k < .9 else r.choice([None, 5, "a", ["https"]])


def handlers(w):
    r = w.rng
    if r.random() < .8:
        return [handler(w) for _ in range(r.randrange(5))]
    w.member = handler
    return C.Row(w) if r.random() < .6 else r.choice([None, 5, "ab", (), {"a": 1}])


def plist(w):
    r = w.rng
    return ({"LSHandlers": handlers(w)} if r.random() < .8 else {"a": 5} if r.random() < .5 else {}) if r.random() < .85 else Group(w) if r.random() < .7 else r.choice([None, [], "a", 5])


def pair(w):
    """What the dict of browsers has under a name"""
    r = w.rng
    klass = lambda: None if r.random() < .5 else I.It(w) if r.random() < .8 else STANDS["Konqueror"]
    k = r.random()
    if k < .92:
        return [klass(), None if r.random() < .4 else Browser(w)]
    return r.choice([[None], [], (None, 5), None, "ab", 5, {1: None, 0: None}, {1: 5}])


def browser(w):
    r = w.rng
    k = r.random()
    if k < .75:
        return r.choice(NAMES + ["FIREFOX", "/usr/bin/firefox", "a%s", "links %s &", "%s", "", " ", "\xe9", "\u2003a b", "a\tb", "%action"])
    return I.It(w) if k < .88 else I.known(w) if k < .97 else {0: "a", "%s": 1}


def order(w):
    return [browser(w) for _ in range(w.rng.randrange(5))]


class Grow:
    """The lists that the module holds may be changed by a call"""

    def __setattr__(self, n, v):
        REFS[int(n[7:])][:] = v


CONFIG = {"name": lambda w: w.rng.choice(["firefox", "default", "Google Chrome", "safari", "x"]) if w.rng.random() < .92 else I.known(w) if w.rng.random() < .5 else I.It(w), "args": words, "remote_args": words, "raise_opts": lambda w: w.rng.choice([None, ["-noraise", ""], ["-noraise", ""], ["", "-raise"], [], ("a",)]) if w.rng.random() < .93 else I.It(w),
          "background": X.truth, "redirect_stdout": X.truth, **{n: (lambda w: None if w.rng.random() < .2 else text(w)) for n in ("remote_action", "remote_action_newwin", "remote_action_newtab")}}
OPS = {"register": 20, "get": 30, "open": 15, "open_new": 2, "open_new_tab": 2, "_synthesize": 25, "BaseBrowser.__init__": 2, "BaseBrowser.open": 1, "BaseBrowser.open_new": 1, "BaseBrowser.open_new_tab": 1, "BaseBrowser._check_url": 10, "GenericBrowser.__init__": 8, "GenericBrowser.open": 15, "BackgroundBrowser.open": 15,
       "UnixBrowser._invoke": 25, "UnixBrowser.open": 30, "Konqueror.open": 12, "register_X_browsers": 20, "register_standard_browsers": 45, "WindowsDefault.open": 3, "_macos_default_browser_bundle_id": 20, "MacOS.open": 20, "MacOSXOSAScript.__init__": 3, "MacOSXOSAScript.open": 15, "IOSBrowser.open": 10, "parse_args": 5, "main": 5}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
WHERE = {"WindowsDefault": ["win32"], "_macos_default_browser_bundle_id": ["darwin"], "MacOS": ["darwin"], "MacOSXOSAScript": ["darwin"], "IOSBrowser": ["ios"]}
BUNDLES = MODS["darwin"].MacOS._BUNDLE_IDS
EXC = {"subprocess.check_output": [FileNotFoundError, B.CalledProcessError, PermissionError, NotADirectoryError, OSError], "subprocess.Popen": [OSError, FileNotFoundError], "os.startfile": [OSError], "builtins.open": [OSError, FileNotFoundError], "plistlib.load": [ValueError, KeyError, OSError], "get": None}


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    I.It.compare = compare
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    head, _, last = op.partition(".")
    where = r.choice(WHERE.get(head, ["linux", "linux", "darwin", "win32", "ios"]))
    m, first = MODS[where], FIRST[where]
    for n, v in first.items():
        setattr(m, n, v)
    m.BaseBrowser.__init__ = INIT[where]
    call = lambda n, give=None: w.fn(n, give or thing, EXC.get(n))
    # the state
    held = [order(w), {}, order(w), []]
    for _ in range(r.randrange(6)):
        held[1][r.choice(["firefox", "chrome", "a", "links", "b", "", "\xe9"])] = pair(w)
    m._tryorder = None if r.random() < .25 else held[0]
    m._browsers = held[1]
    m._os_preferred_browser = r.choice([None, None, "firefox.desktop", "a.desktop", ""]) if r.random() < .92 else I.It(w)
    m._lock = Lock(w)
    platforms = ["linux", "linux", "linux", "darwin", "win32", "windows", "ios", "serenityos", "wi", ""]
    now = types.SimpleNamespace(platform=r.choice(platforms), audit=call("sys.audit"), modules=sys.modules)
    env = {n: r.choice(["", ":0", "x"]) for n in ("DISPLAY", "WAYLAND_DISPLAY", "TERM", "PROGRAMFILES", "PROGRAMFILES(x86)", "GNOME_DESKTOP_SESSION_ID", "KDE_FULL_SESSION") if r.random() < .6}
    if r.random() < .6:
        env["BROWSER"] = ":".join(r.choice(NAMES + ["", "a", "b %s", "x\ty", "FIREFOX", "\xe9", "\u2003"]) for _ in range(r.randrange(1, 5)))
    folds = r.random() < .4
    if folds:
        env = Environ({k.upper(): v for k, v in env.items()})
    attrs = [["os.environ folds names", folds], ["sys.platform", now.platform], ["os.environ", val(dict(env))], ["os.pathsep", ":"], ["_lock", val(m._lock)], ["_os_preferred_browser", val(m._os_preferred_browser)]]
    w.sets = [(m, "", [lambda w: ("_tryorder", w.rng.choice([None, held[0], held[2]])), lambda w: ("_os_preferred_browser", w.rng.choice([None, "firefox.desktop"]))]), (Grow(), "", [lambda w: ("object 0", order(w)), lambda w: ("object 2", order(w))]), (now, "sys.", [lambda w: ("platform", w.rng.choice(platforms))])] if r.random() < .4 else []
    objc = None if r.random() < .1 else Objc(w)
    attrs.append(["objc", val(objc)])
    # the outside
    which = lambda w: None if w.rng.random() < .5 else "/usr/bin/x" if w.rng.random() < .8 else thing(w)
    base = lambda w: w.rng.choice(NAMES) if w.rng.random() < .85 else thing(w)
    raw = lambda w: w.rng.choice([b"firefox.desktop\n", b"", b"\xe9", bytearray(b" a"), b"\xc3\xa9 "]) if w.rng.random() < .8 else Raw(w) if w.rng.random() < .8 else w.rng.choice([None, "a"])
    m.sys, m.shutil = now, types.SimpleNamespace(which=call("shutil.which", which))
    m.shlex = types.SimpleNamespace(split=call("shlex.split", lambda w: [w.rng.choice(["a", "%s", "&", ""]) for _ in range(w.rng.randrange(4))] if w.rng.random() < .9 else w.rng.choice([(), ("a", "&"), None, 5, ["a", I.It(w)], ["a", None]])))
    m.os = types.SimpleNamespace(environ=env, pathsep=":", path=types.SimpleNamespace(basename=call("os.path.basename", base), join=call("os.path.join", text), expanduser=call("os.path.expanduser")), startfile=call("os.startfile"), popen=call("os.popen", lambda w: Pipe(w) if w.rng.random() < .9 else None),
                                 getenv=call("os.getenv", lambda w: w.rng.choice(["", "GNOME", "KDE", "ubuntu:GNOME", "KDE:GNOME", "X:", ":"]) if w.rng.random() < .95 else I.known(w)))
    m.subprocess = types.SimpleNamespace(DEVNULL=B.DEVNULL, TimeoutExpired=TimeoutExpired, CalledProcessError=B.CalledProcessError, Popen=call("subprocess.Popen", lambda w: Process(w) if w.rng.random() < .97 else I.known(w)), run=call("subprocess.run", lambda w: Process(w) if w.rng.random() < .97 else I.known(w)), check_output=call("subprocess.check_output", raw))
    m.plistlib = types.SimpleNamespace(load=call("plistlib.load", plist))
    m.builtins = types.SimpleNamespace(open=call("builtins.open", lambda w: Lock(w) if w.rng.random() < .97 else I.known(w)))
    m.objc, m.print = objc, call("print")
    for n in "c_void_p", "c_char_p", "c_ulong":
        setattr(m, n, Const(n))
    gives = {"register_standard_browsers": thing, "register_X_browsers": thing, "register": thing, "get": lambda w: Browser(w) if w.rng.random() < .97 else I.known(w), "open": thing, "_synthesize": pair, "parse_args": lambda w: Args(w) if w.rng.random() < .97 else I.known(w), "_macos_default_browser_bundle_id": lambda w: w.rng.choice(["com.a", None, ""])}
    for n, g in gives.items():
        if n != op:
            setattr(m, n, call(n, g))
    modules = {"copy": types.SimpleNamespace(copy=call("copy.copy", Copy)), "warnings": types.SimpleNamespace(_deprecated=call("warnings._deprecated")), "argparse": types.SimpleNamespace(ArgumentParser=call("argparse.ArgumentParser", lambda w: Parser(w) if w.rng.random() < .97 else I.known(w)))}
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(m) or n not in modules:
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError, ModuleNotFoundError])
        return modules[n]
    # the arguments
    left, kw = [], {}

    def maybe(**give):
        for n, g in give.items():
            if r.random() < .4:
                left.append(None)
            else:
                kw[n] = g(w)
                left.append([kw[n]])
    new = lambda w: w.rng.choice([0, 1, 2, 2, True, False, 3, -1, None, 1.0, 2.0, 0.0, "1", [], 10 ** 4300]) if w.rng.random() < .93 else I.It(w)
    raising = lambda w: w.rng.choice([True, False, 0, 1, 2, -1, None, "1", "x", *DIGITS]) if w.rng.random() < .93 else I.It(w)
    a, o = [], None
    if op == "register":
        a = [browser(w), None if r.random() < .5 else I.It(w)]
        maybe(instance=thing, preferred=X.truth)
    elif op == "get":
        maybe(using=lambda w: None if w.rng.random() < .1 else browser(w))
    elif op == "_synthesize":
        a = [browser(w)]
        maybe(preferred=X.truth)
    elif op == "main":
        maybe(arg_list=thing)
    elif op == "parse_args":
        a = [thing(w)]
    elif op == "GenericBrowser.__init__":
        a = [r.choice(["a", "", "a b", ["a", "%s"], ["a"], [], ("a", "b"), (), None, 5, b"ab", bytearray(b"ab"), {0: "a"}, {}]) if r.random() < .8 else [I.It(w), "x"] if r.random() < .5 else I.Word(w, "firefox")]
    elif op == "UnixBrowser._invoke":
        a = [words(w) if r.random() < .3 else [text(w) for _ in range(r.randrange(3))] if r.random() < .8 else I.It(w), X.truth(w) if r.random() < .5 else r.random() < .6, raising(w)]
        maybe(url=thing)
    elif last == "__init__":
        maybe(name=text)
    elif op in ("open_new", "open_new_tab") or last in ("open_new", "open_new_tab", "_check_url"):
        a = [url(w)]
    elif op == "open" or last == "open":
        a = [url(w)]
        maybe(new=new, autoraise=raising)
    if last:
        cl = first[head]
        if head == "UnixBrowser":
            cl = first[r.choice(["UnixBrowser", "Mozilla", "Epiphany", "Chrome", "Opera", "Elinks", "Edge"])]
        stubs = {"_check_url": staticmethod(call("self._check_url")), "_invoke": lambda self, *z: w.call("self._invoke", z, {}, X.truth), "open": lambda self, *z: w.call("self.open", z)}
        if op == "MacOSXOSAScript.__init__":
            m.BaseBrowser.__init__ = lambda self, *z: w.call("super().__init__", z)
        named = type(r.choice([cl.__name__, "Sub", "a" * 101]), (cl,), {n: f for n, f in stubs.items() if n != last})
        o = named.__new__(named)
        for n in CONFIG if last not in ("__init__", "_check_url") else ():
            if n == "name" and r.random() < .97 or n != "name" and r.random() < .35 and (hasattr(cl, n)):
                setattr(o, n, CONFIG[n](w))
        attrs += [["self.__class__.__name__", named.__name__], *(["self." + n, val(getattr(o, n))] for n in (*CONFIG, "_BUNDLE_IDS") if hasattr(o, n))]
        if r.random() < .3 and last == "open":
            w.sets = w.sets + [(o, "self.", [lambda w: ("name", w.rng.choice(["default", "a"])), lambda w: ("args", ["%s"]), lambda w: ("remote_action", "x")])]
        if r.random() < .3 and last == "_invoke":
            w.sets = w.sets + [(o, "self.", [lambda w: ("raise_opts", w.rng.choice([None, ["a", "b"]])), lambda w: ("background", w.rng.random() < .5)])]
    w.log.clear()
    w.script.clear()
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    attrs += [["object %d" % i, held_as(x)] for i, x in enumerate(held)]
    REFS.extend(held)
    attrs += [["_tryorder", val(m._tryorder)], ["_browsers", val(m._browsers)], ["the next object", {"i": len(REFS)}], *w.more]
    w.more = []
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = r.choice([.1, .3])
    f = getattr(o if o is not None else m, last or head)
    if op in ("register_X_browsers", "register_standard_browsers"):
        for n, c in STANDS.items():
            setattr(m, n, c)
    elif op == "get":
        for n in "BackgroundBrowser", "GenericBrowser":
            setattr(m, n, STANDS[n])
    sys.set_int_max_str_digits(4300)
    try:
        builtins.__import__ = bring
        try:
            x = f(*a, **kw)
        finally:
            builtins.__import__ = importer
        sys.set_int_max_str_digits(0)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        res = ["exc", [k.__name__ for k in type(e).__mro__], val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if m._tryorder is not None and not any(m._tryorder is x for x in REFS):
        REFS.append(m._tryorder)
    after = [[val(getattr(m, n))] for n in ("_tryorder", "_browsers", "_os_preferred_browser")] + [[held_as(x)] for x in REFS] + [[val(getattr(o, n))] if o is not None and hasattr(o, n) and (n != "basename" or n in vars(o)) else None for n in ("name", "args", "basename")]
    return {"mod": "textlibs", "fn": "pm.run", "op": "web." + op, "args": given, "left": left, "attrs": attrs, "script": w.script,
            "names": ["_tryorder", "_browsers", "_os_preferred_browser", *("object %d" % i for i in range(len(REFS))), "self.name", "self.args", "self.basename"], "_py": [res, w.log, after]}


def held_as(x):
    return [val(v) for v in x] if type(x) is list else {"d": [[val(k), val(v)] for k, v in x.items()]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
