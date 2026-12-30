"""Lib/getpass.py, in the way of textlibs_sysconfig.py.

The functions run unchanged, in a copy of the module; os, io, sys, termios, msvcrt, contextlib, pwd, print and the other functions of the module are calls that are answered at random.
No terminal is opened or changed, and nothing of the user is read.
"""

import builtins
import collections
import getpass
import sys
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
SEEN = collections.Counter()
REFS = C.REFS
FILE = getpass.__file__
m = types.ModuleType("getpass_again")
m.__file__ = FILE
with open(FILE, encoding="utf-8") as _f:
    exec(compile(_f.read(), FILE, "exec"), vars(m))
FIRST = dict(vars(m))
Editor = m._PasswordLineEditor
Failed = type("termios.error", (Exception,), {})
USUAL = dict(m._POSIX_CTRL_CHARS)
old_val = C.val


class Bound:
    """A method of self in dispatch"""

    def __init__(self, w, n):
        self.w, self.n = w, n

    def __call__(self, *a):
        return self.w.call("call", (self, *a), {}, thing)


def val(x):
    if type(x) is Bound:
        return {"m": "self." + x.n}
    if type(x) is types.MethodType and isinstance(x.__self__, Editor):
        return {"m": "self." + x.__name__}
    if x is m.GetPassWarning:
        return {"m": "GetPassWarning"}
    if x is str:
        return {"m": "str"}
    if type(x) is Shown:
        return old_val(str.__str__(x) + "")
    if type(x) is frozendict:
        return old_val(dict(x))
    return old_val(x)


for _m in (C, B, A, S, I, X, M):
    _m.val = val
C.F.val = C.P.val = C.Q0.val = val


def holds(x):
    return {"d": [[val(k), val(v)] for k, v in x.items()]} if type(x) is dict else [val(v) for v in x]


class It(I.It):
    """An object here: a file, the stack of the with statement, the editor"""
    write, flush, close, readline = method("write"), method("flush"), method("close"), method("readline", lambda w: line(w))
    encoding = property(method(".encoding", lambda w: w.rng.choice(["ascii", "utf-8", None])))
    decode = method("decode", lambda w: text(w))
    enter_context, __enter__ = method("enter_context"), method("__enter__", lambda w: It(w))
    fileno = method("fileno", lambda w: w.rng.choice([0, 5]) if w.rng.random() < .85 else some(w), [AttributeError, ValueError, OSError])
    read = method("read", lambda w: key(w))
    isprintable, isascii = method("isprintable", X.truth), method("isascii", X.truth)
    keys = None

    def __exit__(self, t, e, tb):
        return self.w.call("__exit__", (self, e), {}, lambda w: w.rng.choice([None, None, None, False, 0, True, 1, "a"]))


class Shown(str):
    """The text of the prompt, whose encode is a call"""

    def encode(self, *a):
        return NOW[0].call("encode", (str.__str__(self) + "", *a), {}, It)


NOW = [None]
# bugs/bytesobj-seq-repeat-specialized-overflow-message.yaml: the text changes when the instruction is specialized
FAR, FAR_LATER = "cannot fit 'int' into an index-sized integer", "Python int too large to convert to C ssize_t"
WORDS = ["Password: ", "", "a", "\xe9", "\u4e2d", "a b", "P\n", "\x00", "\ud800", "x" * 40]
KEYS = ["a", "b", " ", "\xe9", "", "\n", "\r", *USUAL.values(), "\x00", "ab", "\r\n", "\U00010400"]


def some(w):
    return It(w) if w.rng.random() < .5 else I.known(w)


def text(w):
    return w.rng.choice(WORDS)


def key(w):
    return w.rng.choice(KEYS) if w.rng.random() < .94 else some(w)


def line(w):
    return w.rng.choice(["pw\n", "pw", "", "\n", "pw\n\n", "pw\r\n", "\xe9", " \n", "a\x00\n"]) if w.rng.random() < .8 else some(w)


def typed(w):
    return w.rng.choice(["\r", "\n", "\x03", "\b", "\b", "a", "b", " ", "\x00", "\xe0", "\u4e2d", "", "\x7f"])


def modes(w):
    r = w.rng
    return [r.choice([0, 5]), 1, 2, r.choice([0, 8, 0x8a3b, 2 ** 32 - 1, 8 | 2 | 0x8000, 0x8000]), 4, 5, cc(w)]


def cc(w):
    r = w.rng
    return [bytes([r.randrange(256)]) if r.random() < .93 else r.choice([0, 1, b"", b"ab"]) if r.random() < .6 else some(w) for _ in range(r.choice([0, 1, 3, 5, 20, 20, 20]))]


def listed(w):
    """The characters are a list, a limit of the entry, or an object, or a value that has no members"""
    return It(w) if w.rng.random() < .6 else w.rng.choice([None, 5, [], ["a"], (b"a", b"b", b"c"), True])


def anything(w):
    r = w.rng
    k = r.random()
    return modes(w) if k < .85 else [1, 2, 3, 4, 5, 6, listed(w)] if k < .93 else [1, 2] if k < .96 else listed(w)


ECHO = ["*", "*", "a", " ", "~", "\x7f", "\x1f", "\xe9", "", "ab", "\n", "\u4e2d", None]
OPS = {"_get_terminal_ctrl_chars": 8, "unix_getpass": 26, "win_getpass": 12, "fallback_getpass": 5, "_check_echo_char": 7, "_raw_input": 16, "_readline_with_echo_char": 4, "__init__": 6, "refresh_display": 7, "insert_char": 7, "is_eol": 3, "is_eof": 3, "handle_move_start": 2,
       "handle_move_end": 2, "handle_erase": 4, "handle_kill_line": 3, "handle_kill_forward": 4, "handle_erase_word": 8, "handle_literal_next": 2, "handle_eof": 2, "handle_interrupt": 1, "handle_nop": 1, "handle": 5, "readline": 14, "getuser": 10}
CHOICES = [o for o, n in OPS.items() for _ in range(n)]
METHODS = [n for n in vars(Editor) if n in OPS and n != "__init__"]
ATTRS = ["stream", "echo_char", "prompt", "password", "cursor_pos", "eof_pressed", "literal_next", "ctrl", "dispatch"]


def characters(w):
    r = w.rng
    d = dict(USUAL)
    for k in r.sample(list(d), r.choice([0, 0, 1, 3])):
        d[k] = r.choice(["a", "\x00", "", "\x04", "\x01"]) if r.random() < .8 else some(w)
    if r.random() < .06:
        del d[r.choice(list(d))]
    if r.random() < .03:
        d = {M.Text(w, k) if r.random() < .5 else k: v for k, v in d.items()}
    return d if r.random() < .9 else r.choice([None, 5, True, 2.5, float("nan"), [], ["a"], (), ("a", "b"), "", "ab", b"", b"ab", bytearray(b"x")]) if r.random() < .8 else It(w)


def asked_for(w, n):
    """Another method of self, as a call"""
    def f(self, *z):
        return w.call("self." + n, z, {}, X.truth if n in ("is_eol", "is_eof", "handle") else thing)
    f.__name__ = n
    return f


def gen_case(rng):
    r, op = rng, rng.choice(CHOICES)
    sys.set_int_max_str_digits(0)
    A.SELF[0] = None
    REFS.clear()
    B.REFS.clear()
    w = X.NOW[0] = NOW[0] = M.World(rng)
    w.op, w.once, w.words, w.pair, w.right, w.which, w.lines, w.code, w.made = op, True, True, None, None, None, [], None, thing
    w.octets, w.part, w.member = lambda w: b"a", thing, lambda w: listed(w) if op == "_get_terminal_ctrl_chars" and w.log[-1][1][1] == {"i": 6} else It(w) if w.rng.random() < .5 else I.known(w)
    M.start(w)
    M.MADE[0] = False
    bad, w.bad = w.bad, 0
    for n in "str", "isinstance", "print":
        vars(m).pop(n, None)
    vars(m).update(FIRST)
    given, kw, left = [], {}, []
    right = []
    I.It.compare = lambda self, sign, o: self.w.call(sign, (o, self) if (any(self is x for x in right) or op == "is_eof" and o is a[0]) and o is not self else (self, o), {}, X.truth)
    call = lambda n, give=None, exc=None: w.fn(n, give or thing, exc)
    sets, attrs = [], []

    def maybe(p=.6, **give):
        for n, g in give.items():
            if r.random() > p:
                left.append(None)
            else:
                kw[n] = g(w)
                left.append([val(kw[n])])
    stream = lambda w: It(w) if w.rng.random() < .8 else I.known(w)
    prompt = lambda w: text(w) if w.rng.random() < .9 else some(w)
    echo = lambda w: w.rng.choice(ECHO) if w.rng.random() < .9 else some(w)
    # the outside
    now = types.SimpleNamespace(stdin=It(w), stderr=It(w))
    now.__stdin__ = now.stdin if r.random() < .75 else r.choice([It(w), None])
    if r.random() < .05:
        now.stdin = None
    m.sys = now
    env = {n: r.choice(["", "me", "you"]) for n in ("LOGNAME", "USER", "LNAME", "USERNAME") if r.random() < .3}
    flags = {"O_RDWR": 2, "O_NOCTTY": r.choice([256, 131072, 0])}
    m.os = types.SimpleNamespace(environ=env, getuid=call("os.getuid", lambda w: w.rng.choice([0, 501]) if w.rng.random() < .9 else some(w)), open=call("os.open", lambda w: 5 if w.rng.random() < .9 else some(w), [OSError]), **flags)
    m.io = types.SimpleNamespace(FileIO=call("io.FileIO", stream, [OSError]), TextIOWrapper=call("io.TextIOWrapper", It, [OSError]))
    m.contextlib = types.SimpleNamespace(ExitStack=call("contextlib.ExitStack", It))
    t = m.termios = types.ModuleType("termios")
    vals = {"ECHO": 8, "ICANON": r.choice([2, 256]), "IEXTEN": r.choice([0x8000, 0x400]), "TCSAFLUSH": 2, "TCSASOFT": 16, "VERASE": 2, "VKILL": 3, "VWERASE": r.choice([4, 14]), "VLNEXT": 14, "VEOF": r.choice([0, 4]), "VINTR": r.choice([0, 8, True, -1])}
    for n, v in vals.items():
        if r.random() < (.5 if n == "TCSASOFT" else .985):
            setattr(t, n, v)
            attrs.append(["termios." + n, val(v)])
    t.error = Failed
    t.tcgetattr, t.tcsetattr = call("termios.tcgetattr", anything if op == "_get_terminal_ctrl_chars" else modes, [Failed, OSError]), call("termios.tcsetattr", None, [Failed, Failed, OSError])
    m.msvcrt = types.SimpleNamespace(putwch=call("msvcrt.putwch"), getwch=call("msvcrt.getwch", typed))
    m.print = call("print")
    if op not in ("_readline_with_echo_char",):
        pass
    outside = {"_check_echo_char": None, "fallback_getpass": lambda w: "pw" if w.rng.random() < .7 else some(w), "_raw_input": lambda w: "pw" if w.rng.random() < .7 else some(w), "_readline_with_echo_char": None, "_get_terminal_ctrl_chars": lambda w: dict(USUAL)}
    for n, g in outside.items():
        if n != op:
            setattr(m, n, call(n, g, [Failed, OSError, EOFError]))
    if op == "_readline_with_echo_char":
        m._PasswordLineEditor = call("_PasswordLineEditor", It)
    if op == "_check_echo_char":
        m.isinstance = lambda x, c: w.call("isinstance", (x, c), {}, lambda w: w.rng.random() < .7) if isinstance(x, It) else isinstance(x, c)
    if op == "_raw_input":
        m.str = lambda x: Shown(str(x))
    attrs += [["sys." + n, val(v)] for n, v in vars(now).items()] + [["os." + n, v if type(v) is dict else {"i": v}] for n, v in flags.items()] + [["os.environ", {"d": [[k, v] for k, v in env.items()]}], ["os.environ folds names", False]]
    bring_in = {"pwd": types.SimpleNamespace(getpwuid=call("pwd.getpwuid", C.row(lambda w: "me" if w.rng.random() < .8 else some(w), thing, thing), [KeyError])), "warnings": types.SimpleNamespace(warn=call("warnings.warn"))}
    importer = builtins.__import__

    def bring(n, g=None, l=None, wanted=(), *z, **k):
        if g is not vars(m) or n not in bring_in:
            return importer(n, g, l, wanted, *z, **k)
        w.call("import", (n,), {}, thing, [ImportError, ModuleNotFoundError])
        return bring_in[n]
    a, names = [], ["the cause", "the missing key"]
    e = None
    if op == "_get_terminal_ctrl_chars":
        a = [r.choice([0, 5]) if r.random() < .9 else some(w)]
    elif op in ("unix_getpass", "win_getpass", "fallback_getpass"):
        maybe(prompt=prompt, stream=stream, echo_char=echo)
        if op != "unix_getpass" and "echo_char" in kw and r.random() < .3:
            kw["echo_char"] = "*"
            left[-1] = ["*"]
    elif op == "_check_echo_char":
        a = [echo(w)]
    elif op == "_raw_input":
        maybe(.75, prompt=prompt, stream=stream, input=stream, echo_char=lambda w: None if w.rng.random() < .6 else echo(w), term_ctrl_chars=lambda w: r.choice([None, {"EOF": "a"}]))
    elif op == "_readline_with_echo_char":
        a = [some(w), some(w), echo(w)]
        maybe(term_ctrl_chars=lambda w: r.choice([None, {"EOF": "a"}, {}]), prompt=prompt)
    elif op != "getuser":
        cls = type("_PasswordLineEditor", (Editor,), {n: asked_for(w, n) for n in METHODS if n != op})
        e = object.__new__(cls)
        names += ["self." + n for n in ATTRS]
        f = getattr(e, op)
        password = [r.choice(["a", " ", " ", "b", "\xe9", "\x16", ""]) if r.random() < .98 else some(w) for _ in range(r.choice([0, 0, 1, 2, 3, 5, 9]))]
        n = len(password)
        state = {"stream": It(w) if r.random() < .95 else I.known(w), "echo_char": r.choice(["*", "*", "", "ab"]), "prompt": text(w), "password": password, "cursor_pos": r.choice([0, 1, n, n, n, n - 1, n // 2, n // 2] + ([-1, n + 1, n + 9, -9] if r.random() < .1 else [])),
                 "eof_pressed": r.choice([False, False, True, True, 0, None]), "literal_next": r.choice([False, False, False, True, 0, None]), "ctrl": characters(w), "dispatch": {k: Bound(w, r.choice(METHODS)) if r.random() < .85 else some(w) for k in r.sample(KEYS, 8)}}
        if op in ("handle_eof", "handle_literal_next") and r.random() < .5:
            state["eof_pressed"] = state["literal_next"] = False
        if op == "readline" and r.random() < .6:
            state["eof_pressed"] = state["literal_next"] = False
        if op != "__init__":
            for k, v in state.items():
                if r.random() < .995:
                    setattr(e, k, v)
            sets.append((e, "self.", [lambda w: ("cursor_pos", w.rng.choice([0, 1, 2, n])), lambda w: ("literal_next", w.rng.choice([True, False])), lambda w: ("eof_pressed", w.rng.choice([True, False]))]))
        if op == "__init__":
            a = [some(w), echo(w), characters(w)]
            maybe(prompt=prompt)
        elif op == "refresh_display":
            maybe(prev_len=lambda w: w.rng.choice([None, 0, 1, n + 1, 7, True, -1, -50]) if w.rng.random() < .9 else w.rng.choice([2 ** 63, 2 ** 64, 2 ** 63 - len(getattr(e, "prompt", "")), -2 ** 63, -2 ** 63 - 1, -2 ** 70]) if w.rng.random() < .8 else w.rng.choice([1.0, 2.5, float("nan"), "", "ab", [], [1], (), (1,), b"", b"a", bytearray(b"a"), {}]))
        elif op in ("insert_char", "is_eol", "is_eof", "handle"):
            a = [key(w) if r.random() < .8 else some(w)]
            if op == "is_eol":
                right.append(a[0])
        elif op == "readline":
            a = [It(w)]
    given = [val(x) for x in a]
    if e is not None:
        if op != "__init__":
            d = vars(e)
            for k in "password", "dispatch":
                if k in d:
                    attrs.append(["object %d" % len(REFS), holds(d[k])])
                    REFS.append(d[k])
            attrs += [["self." + k, val(v)] for k, v in d.items()]
    else:
        f = FIRST[op]
    first = len(REFS)
    attrs += [["the next object", {"i": first}], *w.more]
    w.more = []
    w.log.clear()
    w.script.clear()
    w.sets = sets
    w.bad, w.hashes, w.unm = bad, True, True
    w.ends = .2
    if op in ("readline", "win_getpass"):
        w.bad = min(bad, .02)
    turns = [0]
    if op == "readline":
        asked = w.call

        def calls(n, *z, **k):
            turns[0] += n == "read"
            if turns[0] > 300:
                raise KeyboardInterrupt("too long")
            return asked(n, *z, **k)
        w.call = calls
    sys.set_int_max_str_digits(4300)
    if op in ("_get_terminal_ctrl_chars", "refresh_display", "__init__", "is_eof"):
        SEEN["%s kinds: %s" % (op, type(next(iter(kw.values()), None) if op == "refresh_display" else a[2] if op == "__init__" else getattr(e, "ctrl", None)).__name__)] += 1
    missing = cause = None
    try:
        builtins.__import__ = bring
        try:
            x = f(*a, **kw)
        finally:
            builtins.__import__ = importer
        sys.set_int_max_str_digits(0)
        if op == "_get_terminal_ctrl_chars":
            if type(x) is dict:
                REFS.append(x)  # a new dict, with a number of its own
                names.append("object 0")
            else:
                x = m.GetPassWarning  # the mapping of the module is no answer
        res = ["ok", val(x)]
        SEEN[op + " ok"] += 1
    except BaseException as y:
        w.bad = 0
        if turns[0] > 300:
            sys.set_int_max_str_digits(0)
            return None
        if type(y) is KeyError and y.args and op in ("__init__", "is_eof") and y.args[0] in USUAL:
            missing = [val(y.args[0])]
        if y.__cause__ is not None and op == "getuser":
            cause = [[[k.__name__ for k in type(y.__cause__).__mro__], val(str(y.__cause__))]]
        res = ["exc", [k.__name__ for k in type(y).__mro__], "" if missing else val(FAR if type(y) is OverflowError and str(y) == FAR_LATER else str(y))]
        SEEN["%s %s" % (op, type(y).__name__)] += 1
    finally:
        sys.set_int_max_str_digits(0)
    after = [cause, missing, *([holds(x)] for x in REFS if op == "_get_terminal_ctrl_chars")]
    if e is not None:
        if op == "__init__":
            for k in "password", "dispatch":
                if k in vars(e):
                    REFS.append(vars(e)[k])
        after += [[val(vars(e)[k])] if k in vars(e) else None for k in ATTRS]
        names += ["object %d" % i for i in range(len(REFS))]
        after += [[holds(x)] for x in REFS]
    return {"mod": "textlibs", "fn": "gw.run", "op": op, "args": given, "left": left, "attrs": attrs, "script": w.script, "names": names, "_py": [res, w.log, after]}


if __name__ == "__main__":
    import atexit
    atexit.register(lambda: print(dict(sorted(SEEN.items()))))
    common.main(gen_case, M.run_python)
