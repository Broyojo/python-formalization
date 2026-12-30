"""Lib/sysconfig/__init__.py, in the way of textlibs_webbrowser.py.

The functions run unchanged, in a copy of the module; os, os.path, sys, the imports and the other functions of the module are calls that are answered at random.
Nothing of the system is read or changed, and no other program is started.
"""

import builtins
import collections
import sys
import sysconfig
import types

import common
import textlibs_imaplib as I
import textlibs_platform as B
import textlibs_platform2 as C
import textlibs_shelve as S
import textlibs_sax as A
import textlibs_webbrowser as WB
import textlibs_xmlrpc as M
import textlibs_xmlrpcserver as X

thing, method = I.thing, S.method
val = C.val
SEEN = collections.Counter()
REFS = C.REFS
FILE = sysconfig.__file__
m = types.ModuleType("sysconfig_again")
m.__file__, m.__package__ = FILE, "sysconfig"
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
FIRST = dict(vars(m))


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]}


def obj_(w):
    return It(w)


class It(I.It):
    """An object here: a module, a file, a dict of another kind"""
    readline = method("readline", lambda w: line(w))
    build_time_vars = property(method(".build_time_vars", lambda w: built(w)))
    loader = property(method(".loader", obj_))
    exec_module = method("exec_module")
    keys, items = None, None  # only a Map has them
    __ne__ = lambda self, o: self.w.call("!=", (o, self) if turned(self, o) else (self, o), {}, X.truth)
    lower = method("lower", lambda w: w.rng.choice(["linux", "sunos", "aix", "darwin", "x"]))
    replace = method("replace", lambda w: w.rng.choice(["linux", "sunos", "a_b", ""]))
    __or__ = method("|", lambda w: table(w))
    __ror__ = lambda self, o: self.w.call("|", (o, self), {}, table)
    __getitem__ = method("[]", lambda w: text(w))
    get = method("get", lambda w: text(w))
    __setitem__ = lambda self, k, v: self.w.call("[]=", (self, k, v)) and None


class Map(It):
    """A mapping that is no dict: ** of it is one call, which gives its pairs"""

    def keys(self):
        g = sys._getframe(1)
        if g.f_code.co_name != "_subst_vars":
            return self.w.call("keys", (self,), {}, lambda w: w.rng.sample(NAMES, 4) if w.rng.random() < .5 else thing(w))
        self.map = self.w.call("**", (self,), {}, lambda w: table(w), [OSError, ValueError])
        return list(self.map)

    items = method("items", lambda w: [pair(w) for _ in range(w.rng.randrange(4))] if w.rng.random() < .5 else thing(w) if w.rng.random() < .5 else It(w))
    update = property(method(".update", thing))
    __contains__ = lambda self, k: self.w.call("in", (k, self), {}, X.truth)

    def __getitem__(self, k):
        return self.map[k] if sys._getframe(1).f_code.co_name == "_subst_vars" else super().__getitem__(k)


class Plain(M.Text):
    """An instance of a subclass of str that changes none of its methods"""
    locals().update({n: getattr(str, n) for n in vars(str) if n not in ("__new__", "__init__", "__hash__", "__doc__", "__getattribute__")})
    __bool__ = lambda self: self.w.call("bool", (self,), {}, lambda w: len(self) > 0)
    __hash__ = str.__hash__


def pair(w):
    r = w.rng
    k = r.choice(NAMES) if r.random() < .9 else some(w)
    return r.choice([(k, text(w))] * 12 + [[k, 1], "ab", (k,), (k, 1, 2), None, 5, "", b"ab"]) if r.random() < .95 else some(w)


class Lock(It):
    __enter__ = method("__enter__")

    def __exit__(self, t, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, None, None, False, 0, True, 1, "a"]))


def obj(w):
    return It(w)


def some(w):
    return It(w) if w.rng.random() < .5 else I.known(w)


NAMES = ["prefix", "exec_prefix", "base", "userbase", "platlibdir", "srcdir", "Py_GIL_DISABLED", "Py_DEBUG", "ABIFLAGS", "host_prefix", "host_exec_prefix", "abi_thread", "a", "b", "", "\xe9"]
PATHS = ["/usr", "/v", "/", "", "~/x", "/usr/lib", "C:\\a", "/usr", "\xe9"]


def text(w):
    return w.rng.choice(PATHS) if w.rng.random() < .93 else some(w)


def number(w):
    return w.rng.choice([0, 1, None, "", "t", 1, 0]) if w.rng.random() < .9 else some(w)


def table(w, names=NAMES, most=6):
    r = w.rng
    return {k: number(w) if k.startswith("Py_") else text(w) for k in r.sample(names, r.randrange(most + 1))}


def built(w):
    if w.rng.random() < .1:
        return some(w)
    d = table(w)
    for k in "prefix", "exec_prefix":
        if w.rng.random() < .85:
            d[k] = w.rng.choice(["/usr", "/usr", "/v", ""])
    return d


VALUES = ["1", "0", "-5", " 7 ", "0x10", "1.5", '"abc"', '""', '"', '"a" "b"', 'x"', "", "a b", "1_000", "\uff11", '"12"', "\xe9", "9" * 4301, '"1', "\u2028 3", "\x0c4\r", "+\u0663"]
WORDS = ["HAVE_X", "_Py_X", "_Py_", "_PyX", "A", "AB", "A1", "a_b", "MACOSX_DEPLOYMENT_TARGET", "IPHONEOS_DEPLOYMENT_TARGET", "Py_DEBUG", "_X", "\xc9A", "A\xe9", "A-B", "", "_Py_1"]


def line(w):
    r = w.rng
    k = r.random()
    if k < .5:
        return r.choice(["#define ", "#define ", "#define ", "#define  ", " #define ", "#Define ", "# define "]) + r.choice(WORDS) + r.choice([" ", " ", " ", " ", "  ", "\t", ""]) + r.choice(VALUES) + r.choice(["\n", "\n", "\n", "\n", "", "\r\n", "\n\n", "\nx\n"])
    if k < .75:
        return r.choice(["/* #undef ", "/* #undef ", "/* #undef ", "/*#undef ", "/** #undef "]) + r.choice(WORDS) + r.choice([" */\n", " */\n", " */\n", " */", "*/\n", " */\nx", "  */\n"])
    if k < .95:
        return r.choice(["", "", "", "\n", "/* x */\n", "#ifdef A\n", "x"])
    return some(w) if k > .97 else Plain(w, "#define %s %s\n" % (r.choice(WORDS), r.choice(VALUES)) if r.random() < .6 else "/* #undef %s */\n" % r.choice(WORDS) if r.random() < .7 else "")


FORMATS = ["{a}/lib", "{base}", "{base}/{platlibdir}/python{b}", "{a}{b}{a}", "", "x", "{{a}}", "{", "}", "{a", "{a{b}", "a}b", "{{", "}}", "{{{a}}}", "{\xe9}", "{prefix}{exec_prefix}", "{ a}", "{a }", "{a}}", "%s{a}", "\ud800{a}", "{b'}", "{a\n}", "{1a}", "{a1}", "{}", "{0}", "{a}{}", "{a}{00012}", "{9223372036854775807}", "{9223372036854775808}", "{99999999999999999999a}", "{\xb2}", "{\u0663}", "{\u0663\uff11}", "{-1}", "{ 1}", "{1_0}", "{+1}"]
KEYS = ["prefix", "home", "user"]
MAKE = ["$(a)", "${b}", "$(a", "${a}", "$(a)$(b)", "x$(a)y${b}z", "$(1a)", "$(a b)", "$()", "$(a}", "$$(a)", "${a$(b)}", "$(a_1)", "$(\xe9)", "", "x", "$(prefix)", "$(z)", "\n$(a)\n", "$((a)"]


def swap(w, d):
    d.update(table(w, most=3))


class Grow:
    def __setattr__(self, n, v):
        d = REFS[int(n[7:])]
        d.clear()
        d.update(v)


CONDITIONS = [OSError, ValueError, KeyError, AttributeError]
OPS = {"_get_implementation": 1, "_getuserbase": 14, "joinuser": 2, "_safe_realpath": 3, "is_python_build": 4, "_subst_vars": 16, "_extend_dict": 7, "_expand_vars": 14, "_get_preferred_schemes": 4, "get_preferred_scheme": 12, "get_default_scheme": 1,
       "get_makefile_filename": 8, "_import_from_directory": 8, "_get_sysconfigdata_name": 5, "_get_sysconfigdata": 7, "_installation_is_relocated": 8, "_init_posix": 7, "_init_non_posix": 14, "parse_config_h": 24, "get_config_h_filename": 5, "get_scheme_names": 2,
       "get_path_names": 1, "get_paths": 7, "get_path": 7, "_init_config_vars": 22, "get_config_vars": 14, "get_config_var": 4, "get_platform": 40, "get_python_version": 1, "_get_python_version_abi": 3, "expand_makefile_vars": 14}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
SYSTEMS = ["Linux", "Linux", "SunOS", "SunOS", "AIX", "CYGWIN_NT-10.0", "Darwin", "FreeBSD", "HP-UX", "Android", "a/b", "GNU/kFreeBSD", "", "\u0130", "LINUX", "linuxx", "sunos5", "\u03a3", "A\u03a3", "A\u03a3 B", "\u03a3A"]
RELEASES = ["5.10", "5.11.0.1", "4.1", "6.1", "5", "", "9x", "a.b", "\xe9", "3.4.6(0.341/5/3)", "x3.1", "\uff15.1", "\u0665.2", "\u0669", ".5.", "7.2-RELEASE", None]
MACHINES = ["x86_64", "aarch64", "arm", "armv7l", "armv8l", "i686", "sun4u", "i86pc", "Power Macintosh", "a/b c", "", "mips"]
OUTSIDE = {"_get_implementation": lambda w: w.rng.choice(["Python"] * 8 + ["PYTHO\u03a3", "\u03a3n"]) if w.rng.random() < .9 else some(w), "_getuserbase": text, "_safe_realpath": text, "_subst_vars": text, "_extend_dict": thing, "_get_preferred_schemes": lambda w: {k: w.rng.choice(["posix_prefix", "nt", "zz", "venv"]) if w.rng.random() < .93 else some(w) for k in KEYS} if w.rng.random() < .92 else some(w),
           "get_preferred_scheme": lambda w: w.rng.choice(["posix_prefix", "nt"]), "get_makefile_filename": text, "_import_from_directory": lambda w: It(w), "_get_sysconfigdata_name": lambda w: "_sysconfigdata_x" if w.rng.random() < .9 else some(w), "_get_sysconfigdata": built, "_init_posix": None,
           "_init_non_posix": None, "get_paths": lambda w: {k: text(w) for k in ("stdlib", "data")} if w.rng.random() < .9 else some(w), "get_path": text, "_expand_vars": thing, "get_config_vars": None, "get_config_var": lambda w: w.rng.choice(["21", 21, "", "t", None]) if w.rng.random() < .85 else some(w), "_init_config_vars": None}


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    I.It.compare = lambda self, sign, o: self.w.call(sign, (self, o), {}, X.truth) if not turned(self, o) else self.w.call(sign, (o, self), {}, X.truth)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, thing
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    vars(m).update(FIRST)
    # the state
    paths = {k: r.choice(FORMATS) if r.random() < .95 else some(w) for k in r.sample(["stdlib", "platlib", "data", "scripts"], r.randrange(4))}
    schemes = {n: paths if n == "posix_prefix" else {"data": r.choice(FORMATS)} if r.random() < .8 else {} for n in r.sample(["posix_prefix", "nt", "venv", "posix_home", "nt_user", "\xe9"], r.randrange(1, 7))}
    if r.random() < .8:
        schemes["posix_prefix"] = paths
    config = table(w)
    for k in "prefix", "exec_prefix":
        if r.random() < .93:
            config[k] = r.choice(["/usr", "/usr", "/v"])
    modules, spare = {"m": It(w), "k": None}, table(w)
    held = [schemes, paths, config, modules, spare]
    now = types.ModuleType("sys")
    vars(now).clear()
    vars(now)["__name__"] = "sys"
    plain = lambda *l: r.choice(l) if r.random() < .96 else some(w)
    now.platform = r.choice(["linux", "linux", "linux", "darwin", "darwin", "ios", "android", "win32", "wasi", "emscripten", "tvos", "watchos", "vxworks", "sunos5"])
    now.modules, now.maxsize = modules, r.choice([2 ** 63 - 1, 2 ** 63 - 1, 2 ** 31 - 1, 5])
    now.version_info = r.choice([(3, 15, 2), (3, 15), (4, "a"), (3,), [3, 1], ()]) if r.random() < .5 else (3, 15, 2)
    for n in "prefix", "exec_prefix", "base_prefix", "base_exec_prefix":
        setattr(now, n, plain("/usr", "/usr", "/usr", "/v"))
    for n, g in {"_framework": lambda: plain("", "Python", "Python"), "abiflags": lambda: plain("", "t", "td"), "platlibdir": lambda: plain("lib", "lib64"), "executable": lambda: plain("/usr/bin/python3", ""), "winver": lambda: plain("3.15", "3.15t", "", "315"), "dllhandle": lambda: plain(5, 0),
                 "_vpath": lambda: plain("..", "")}.items():
        if r.random() < (.85 if n not in ("winver", "dllhandle") else .6):
            setattr(now, n, g())
    now.implementation = types.SimpleNamespace()
    if r.random() < .75:
        now.implementation._multiarch = plain("x86_64-linux-gnu", "", "arm64-iphoneos")
    env = {n: g() for n, g in {"PYTHONUSERBASE": lambda: r.choice(["", "/u"]), "_PYTHON_HOST_PLATFORM": lambda: r.choice(["linux-arm", "ios-13.0-arm64-iphoneos", "wasi", "a", "", "-x", "wasi-wasm32", "android-24-arm", "sunos-5", "darwin-x", "cygwin-y"]), "APPDATA": lambda: r.choice(["", "C:\\a"]),
                               "_PYTHON_PROJECT_BASE": lambda: r.choice(["", "/c"]), "_PYTHON_SYSCONFIGDATA_NAME": lambda: r.choice(["", "x"]), "_PYTHON_SYSCONFIGDATA_PATH": lambda: r.choice(["", "/d"]), "a": lambda: "A", "b": lambda: "", "base": lambda: "/e"}.items() if r.random() < (.12 if op == "get_platform" else .25)}
    system = r.choice(["posix", "posix", "posix", "nt", "java"])
    folds = system == "nt" and r.random() < .7
    if folds:
        env = WB.Environ({k.upper(): v for k, v in env.items()})
    call = lambda n, give=None: w.fn(n, give or thing, {"realpath": [OSError, OSError, ValueError]}.get(n))
    path = types.SimpleNamespace(**{n: call("os.path." + n, text) for n in ("join", "expanduser", "normpath", "basename", "dirname")}, **{n: call("os.path." + n, X.truth) for n in ("isfile", "exists")})
    five = C.row(lambda w: w.rng.choice(SYSTEMS), thing, lambda w: w.rng.choice(RELEASES), thing, lambda w: w.rng.choice(MACHINES) if w.rng.random() < .97 else It(w) if now.platform != "android" else None)
    m.os = types.SimpleNamespace(name=system, environ=env, path=path)
    if r.random() < .93:
        m.os.uname = call("os.uname", five)
    m.sys, m.realpath = now, call("realpath", text)
    m._INSTALL_SCHEMES, m._CONFIG_VARS, m._CONFIG_VARS_INITIALIZED = schemes, r.choice([None, config, config]), r.random() < .6
    if m._CONFIG_VARS_INITIALIZED:
        m._CONFIG_VARS = config
    m._CONFIG_VARS_LOCK, m._PROJECT_BASE, m._PYTHON_BUILD, m._HAS_USER_BASE = Lock(w), plain("/b", ""), X.truth(w) if r.random() < .3 else r.random() < .3, r.random() < .5
    m._PY_VERSION, m._PY_VERSION_SHORT, m._PY_VERSION_SHORT_NO_DOT, m._BASE_PREFIX, m._BASE_EXEC_PREFIX, m._SCHEME_KEYS = plain("3.15.2"), plain("3.15"), plain("315"), plain("/usr"), plain("/usr"), plain(FIRST["_SCHEME_KEYS"])
    default = r.choice(["posix_prefix", "posix_prefix", "nt", "zz"])
    f = FIRST[op] if op != "joinuser" else None
    if op in ("get_paths", "get_path"):
        f.__defaults__ = (default, None, True)
    # the outside
    first = {"_init_posix", "_init_non_posix", "_init_config_vars", "get_config_vars"}

    def filled(name):
        def g(w):
            if m._CONFIG_VARS is not None and type(m._CONFIG_VARS) is dict and w.rng.random() < .9:
                d = m._CONFIG_VARS
                d.update(table(w))
                for k in ("host_prefix", "host_exec_prefix", "ABIFLAGS"):
                    if w.rng.random() < .85:
                        d[k] = text(w)
                w.more.append(["object %d" % next(i for i, x in enumerate(REFS) if x is d), holds(d)])
            return thing(w)
        return g

    def anew(w):
        if w.rng.random() < .8:
            m._CONFIG_VARS, m._CONFIG_VARS_INITIALIZED = spare, w.rng.random() < .9
            w.more += [["_CONFIG_VARS", val(spare)], ["_CONFIG_VARS_INITIALIZED", m._CONFIG_VARS_INITIALIZED]]
        return thing(w)
    gives = {**OUTSIDE, "_init_posix": filled("p"), "_init_non_posix": filled("n"), "_init_config_vars": anew, "get_config_vars": lambda w: config if w.rng.random() < .9 else some(w)}
    for n, g in gives.items():
        if n != op:
            setattr(m, n, call(n, g))
    bring_in = {"_winapi": types.SimpleNamespace(GetModuleFileName=call("_winapi.GetModuleFileName", text)), "_sysconfig": types.SimpleNamespace(config_vars=call("_sysconfig.config_vars", lambda w: table(w, ["Py_GIL_DISABLED", "Py_DEBUG", "SOABI", "prefix"], 4) if w.rng.random() < .5 else {"Py_GIL_DISABLED": number(w), "Py_DEBUG": number(w)}), get_platform=call("_sysconfig.get_platform", lambda w: w.rng.choice(["win-amd64", ""]) if w.rng.random() < .9 else some(w))),
                "_osx_support": types.SimpleNamespace(customize_config_vars=call("_osx_support.customize_config_vars"), get_platform_osx=call("_osx_support.get_platform_osx", C.row(lambda w: w.rng.choice(["macosx", ""]) if w.rng.random() < .8 else some(w), lambda w: "15.5" if w.rng.random() < .8 else some(w), lambda w: "arm64" if w.rng.random() < .8 else some(w)))),
                "_aix_support": types.SimpleNamespace(aix_platform=call("_aix_support.aix_platform")), "warnings": types.SimpleNamespace(warn=call("warnings.warn"))}
    lib = types.SimpleNamespace(import_module=call("importlib.import_module", lambda w: It(w) if w.rng.random() < .93 else I.known(w)), machinery=types.SimpleNamespace(PathFinder=types.SimpleNamespace(find_spec=call("importlib.machinery.PathFinder.find_spec", lambda w: It(w) if w.rng.random() < .9 else None))),
                                util=types.SimpleNamespace(module_from_spec=call("importlib.util.module_from_spec", lambda w: It(w))))
    bring_in |= {"importlib": lib, "importlib.machinery": lib, "importlib.util": lib}
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(m) or n not in bring_in:
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError, ModuleNotFoundError])
        return bring_in[n]
    # the arguments
    a, left, kw = [], [], {}

    def maybe(**give):
        for n, g in give.items():
            if r.random() < .4:
                left.append(None)
            else:
                kw[n] = g(w)
                left.append([kw[n]])
    name = lambda w: w.rng.choice([*schemes, "zz", "posix_prefix"]) if w.rng.random() < .9 else some(w)
    own = lambda w: w.rng.choice([config, spare, None])
    mapping = lambda w: Map(w) if w.rng.random() < .15 else own(w)
    simple = lambda w: w.rng.choice([None, 5, "a", [], (), b"", bytearray(b"")])
    if op == "joinuser":
        a = [text(w) for _ in range(r.randrange(4))]
        join = types.FunctionType(FIRST["_getuserbase"].__code__.co_consts[next(i for i, c in enumerate(FIRST["_getuserbase"].__code__.co_consts) if type(c) is types.CodeType)], vars(m))
        f = join
    elif op == "_safe_realpath":
        a = [text(w)]
    elif op == "_subst_vars":
        a = [r.choice(FORMATS) if r.random() < .8 else Plain(w, r.choice(FORMATS)) if r.random() < .7 else I.known(w), r.choice([table(w), config, {"a": "1", "b": "2"}, {"a": some(w), "b": text(w), 5: 6}, Map(w), {Plain(w, "a"): text(w), "b": "2"}]) if r.random() < .92 else simple(w) if r.random() < .5 else Map(w)]
    elif op == "_extend_dict":
        a = [r.choice([config, spare, config, Map(w)]) if r.random() < .9 else simple(w), (Map(w) if r.random() < .3 else table(w)) if r.random() < .8 else config if r.random() < .5 else simple(w)]
    elif op == "_expand_vars":
        a = [name(w), mapping(w)]
    elif op == "get_preferred_scheme":
        a = [r.choice(KEYS + ["prefix", "zz"]) if r.random() < .9 else some(w)]
    elif op == "_import_from_directory":
        a = [text(w), r.choice(["m", "k", "new", "new"]) if r.random() < .9 else some(w)]
    elif op == "_init_posix":
        a = [r.choice([config, spare, config, spare, Map(w)]) if r.random() < .93 else simple(w)]
    elif op == "_init_non_posix":
        a = [config]
    elif op == "parse_config_h":
        a = [It(w) if r.random() < .98 else I.known(w)]
        maybe(vars=lambda w: own(w) if w.rng.random() < .85 else x if type(x := some(w)) is not dict else spare)
    elif op == "get_paths":
        maybe(scheme=name, vars=own, expand=X.truth)
    elif op == "get_path":
        a = [r.choice(["stdlib", "data", "zz"]) if r.random() < .9 else some(w)]
        maybe(scheme=name, vars=own, expand=X.truth)
    elif op == "get_config_vars":
        a = [r.choice(NAMES) if r.random() < .9 else some(w) for _ in range(r.choice([0, 0, 1, 2, 3]))]
    elif op == "get_config_var":
        a = [r.choice(NAMES) if r.random() < .8 else some(w)]
    elif op == "expand_makefile_vars":
        plainly = {"a": r.choice(["1", "", "${b}", "$(b)"]), "b": r.choice(["2", "$", "(a)"]), "prefix": "/usr"}
        a = ["".join(r.choice(MAKE) for _ in range(r.randrange(1, 4))) if r.random() < .8 else Plain(w, r.choice(MAKE) + r.choice(["", "x", "$(a)"])) if r.random() < .65 else some(w) if r.random() < .5 else r.choice([b"$(a)", bytearray(b"a"), None, 5]), plainly if r.random() < .75 else config if r.random() < .5 else {"a": some(w)} if r.random() < .5 else some(w)]
    given, left = [val(x) for x in a], [x and [val(x[0])] for x in left]
    w.sets = [(Grow(), "", [lambda w: ("object 2", {"prefix": w.rng.choice(["/usr", "/v"]), "exec_prefix": "/usr", "a": "1"})]), (now, "sys.", [lambda w: ("prefix", w.rng.choice(["/usr", "/v"])), lambda w: ("platform", w.rng.choice(["linux", "darwin"]))]), (m.os, "os.", [lambda w: ("name", w.rng.choice(["posix", "nt"]))])]
    if op in ("_expand_vars", "get_platform", "parse_config_h") or op == "_extend_dict" and a[1] is config:  # no call changes the dict that is gone through, a limit of the entries
        w.sets = w.sets[1:]
    if op == "_get_sysconfigdata_name" or op == "get_platform":
        w.sets = []
    w.log.clear()
    w.script.clear()
    attrs = [["object %d" % i, holds_new(x, held)] for i, x in enumerate(held)]
    REFS.extend(held)
    given = [val(x) for x in a]
    left = [None if x is None else x for x in left]
    k = iter(kw.values())
    left = [None if x is None else [val(next(k))] for x in left]
    attrs += [[n, val(getattr(m, n))] for n in ("_INSTALL_SCHEMES", "_CONFIG_VARS", "_CONFIG_VARS_INITIALIZED", "_CONFIG_VARS_LOCK", "_PROJECT_BASE", "_PYTHON_BUILD", "_HAS_USER_BASE", "_PY_VERSION", "_PY_VERSION_SHORT", "_PY_VERSION_SHORT_NO_DOT", "_BASE_PREFIX", "_BASE_EXEC_PREFIX", "_SCHEME_KEYS")]
    attrs += [["sys." + n, val(v)] for n, v in vars(now).items() if n not in ("__name__", "implementation")]
    if hasattr(now.implementation, "_multiarch"):
        attrs.append(["sys.implementation._multiarch", val(now.implementation._multiarch)])
    if hasattr(m.os, "uname"):
        attrs.append(["os.uname", {"m": "os.uname"}])
    attrs += [["os.name", system], ["os.environ", {"d": [[k, v] for k, v in env.items()]}], ["os.environ folds names", folds], ["the default scheme", default], ["the next object", {"i": len(REFS)}], *w.more]
    w.more = []
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = .2
    asked = w.call

    def find():
        """A dict that the function has made gets its number"""
        g = sys._getframe(2)
        while g and g.f_code is not f.__code__:
            g = g.f_back
        for x in [g.f_locals.get(n) for n in ("res", "vars")] * (op in ("_expand_vars", "parse_config_h")) + [m._CONFIG_VARS] if g else ():
            if type(x) is dict and not any(x is y for y in REFS):
                REFS.append(x)

    def calls(*z, **k):
        find()
        return asked(*z, **k)
    w.call = calls
    sys.set_int_max_str_digits(4300)
    missing = None
    try:
        builtins.__import__ = bring
        try:
            x = f(*a, **kw)
        finally:
            builtins.__import__ = importer
        sys.set_int_max_str_digits(0)
        if op in ("_expand_vars", "parse_config_h", "_get_preferred_schemes") and type(x) is dict and not any(x is y for y in REFS):
            REFS.append(x)
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as e:
        w.bad = 0
        if type(e) is KeyError and e.args and not hasattr(e, "known"):
            missing = [val(e.args[0])]
        res = ["exc", [k.__name__ for k in type(e).__mro__], "" if missing else val(str(e))]
        SEEN["%s %s" % (op, type(e).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    if any(c[0] == "index" for c in w.log) or op in ("get_path", "get_preferred_scheme") and any(type(r[1]) is list and r[1] and r[1][0] in ({"m": "bytes"}, {"m": "bytearray"}) for r in w.script if r[0] == "ok") and type(a[0]) in (int, bool):
        return None  # an object as the index of a text, and a number as that of bytes: limits of the entries
    if op == "get_platform" and any(c[0] == "replace" and c[1][1:] == ["/", ""] and s[0] == "ok" and type(s[1]) is not str and not (type(s[1]) is dict and "u" in s[1]) for c, s in zip(w.log, w.script)):
        return None  # the name of the system is a text, a limit of the entry
    after = [[val(m._CONFIG_VARS)], [val(m._CONFIG_VARS_INITIALIZED)], *([holds(x)] for x in REFS), missing]
    return {"mod": "textlibs", "fn": "sc.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": ["_CONFIG_VARS", "_CONFIG_VARS_INITIALIZED", *("object %d" % i for i in range(len(REFS))), "the missing key"], "_py": [res, w.log, after]}


def turned(self, o):
    """The object stands on the right of the sign"""
    g = sys._getframe(2)
    while g and g.f_code.co_filename != FILE:
        g = g.f_back
    if g is None:
        return False
    n = g.f_code.co_name
    if n == "get_config_vars":
        return any(self is g.f_locals.get(k) for k in ("prefix", "exec_prefix"))
    if n == "_extend_dict":
        return self is g.f_locals.get("key") and type(g.f_locals["target_keys"]) in (list, tuple)
    return n == "get_preferred_scheme" and self is m.sys.base_prefix or n == "_installation_is_relocated" and any(self is getattr(m.sys, k, None) for k in ("base_prefix", "base_exec_prefix"))


def holds_new(x, held):
    """What a dict of the state holds, where another one of them is known by its number"""
    return {"d": [[val(k), [{"m": "the object"}, {"i": next(i for i, y in enumerate(held) if y is v)}] if any(v is y for y in held) else val(v)] for k, v in x.items()]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
