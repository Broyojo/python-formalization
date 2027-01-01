"""Lazy imports of python3 itself, for difftest/corelibs_lzo.py: real packages in a directory of their own, the statement `lazy import`, and what a program sees before, while and after they are resolved. It ends with the line that the difftest waits for."""

import builtins
import sys
import tempfile
import threading
import types
from pathlib import Path

LAZY = types.LazyImportType


def write(where, files):
    for name, text in files.items():
        p = Path(where, name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)


def run(text, name="user", **names):
    """The names that a module with this text has"""
    g = {"__name__": name, "__builtins__": builtins, **names}
    exec(compile(text, "user.py", "exec"), g)
    return g


def raised(f, kind):
    try:
        f()
    except BaseException as e:
        assert type(e) is kind, repr(e)
        return e
    raise AssertionError("nothing raised")


def same(a, b):
    assert a == b, (a, b)


def main(where):
    sys.path.insert(0, where)
    log = builtins.log = []
    write(where, {
        "plain.py": "log.append('plain'); x = 5",
        "pack/__init__.py": "log.append('pack'); y = 6; z = 0",
        "pack/sub.py": "log.append('pack.sub'); w = 7",
        "pack/deep/__init__.py": "log.append('pack.deep')",
        "pack/deep/er.py": "log.append('pack.deep.er')",
        "wrong.py": "log.append('wrong'); raise ValueError('no')",
        "chain.py": "try:\n    1 / 0\nexcept ZeroDivisionError as e:\n    raise KeyError('k') from e",
        "stop.py": "raise KeyboardInterrupt",
        "once.py": "log.append('once')\nif log.count('once') < 2: raise OSError('first')",
        "self_.py": "import builtins\nbuiltins.seen.append(builtins.lazy_self.resolve())",
        "slow.py": "import builtins\nbuiltins.inside.set(); builtins.go.wait(20); log.append('slow')",
    })

    # a module: nothing runs before the name is used, and then the name has the module
    g = run("lazy import plain")
    z = g["plain"]
    same((type(z), repr(z), log), (LAZY, "<lazy_import 'plain'>", []))
    e = raised(lambda: z.x, AttributeError)
    same(str(e), "cannot access attribute 'x' on unresolved lazy import 'plain'")
    same((z.__class__, log), (LAZY, []))
    m = z.resolve()
    same((log, m.x, m is sys.modules["plain"], g["plain"] is z), (["plain"], 5, True, True))
    same((z.resolve() is m, log, repr(z)), (True, ["plain"], "<lazy_import 'plain'>"))
    exec("v = plain.x", g)
    same((g["v"], g["plain"] is m), (5, True))
    raised(lambda: z.resolve(1), TypeError)

    # a function looks in the same dict; a dotted name gives the first package; a name of a module gives its value
    log.clear()
    g = run("lazy import pack.sub\nlazy import pack.sub as s\nlazy from pack import y, z\ndef f(): return y")
    same([repr(g[k]) for k in ("pack", "s", "y", "z")], ["<lazy_import 'pack.sub'>", "<lazy_import 'pack.sub'>", "<lazy_import 'pack.y'>", "<lazy_import 'pack.z'>"])
    zs, zy = g["s"], g["y"]
    same((g["f"](), g["y"], type(g["z"]), log), (6, 6, LAZY, ["pack"]))
    same((eval("z", g), g["z"]), (0, 0))
    exec("p = pack", g)
    same((g["p"] is sys.modules["pack"], g["pack"] is g["p"]), (True, True))
    same((eval("s", g).w, g["s"] is sys.modules["pack.sub"], log), (7, True, ["pack", "pack.sub"]))
    same((zs.resolve() is g["s"], zy.resolve()), (True, 6))

    # the statement that is not at the top: no object can be made there; the whole module as one
    raised(lambda: compile("def f():\n    lazy import plain", "f", "exec"), SyntaxError)
    raised(lambda: compile("lazy from plain import *", "f", "exec"), SyntaxError)

    # a failure: the exception of the module, an ImportError as its cause, and the name keeps the lazy import, so the next use tries again
    log.clear()
    g = run("\n\nlazy import wrong")
    z = g["wrong"]
    first = raised(lambda: eval("wrong", g), ValueError)
    cause = first.__cause__
    same((str(first), type(cause), str(cause), cause.__cause__), ("no", ImportError, "lazy import of 'wrong' raised an exception during resolution", None))
    t = cause.__traceback__
    same((t.tb_lineno, t.tb_frame.f_code.co_filename, t.tb_frame.f_code.co_name, t.tb_next), (3, "user.py", "<module>", None))
    same((g["wrong"] is z, "wrong" in sys.modules), (True, False))
    second = raised(z.resolve, ValueError)
    same((second is first, str(second.__cause__), log), (False, str(cause), ["wrong", "wrong"]))
    g = run("lazy import once")
    raised(lambda: eval("once", g), OSError)
    same((eval("once", g) is sys.modules["once"], type(g["once"])), (True, types.ModuleType))
    # an exception with a cause of its own keeps it, and gets a note
    g = run("\nlazy import chain")
    e = raised(lambda: eval("chain", g), KeyError)
    same((type(e.__cause__), e.__notes__), (ZeroDivisionError, ["lazy import of 'chain' declared in <module> at user.py:2"]))
    e = raised(lambda: eval("stop", run("lazy import stop")), KeyboardInterrupt)
    same(str(e.__cause__), "lazy import of 'stop' raised an exception during resolution")
    # no such module, no such name in it
    e = raised(lambda: eval("nowhere", run("lazy import nowhere")), ModuleNotFoundError)
    same((str(e), e.name, str(e.__cause__)), ("No module named 'nowhere'", "nowhere", "lazy import of 'nowhere' raised an exception during resolution"))
    g = run("lazy from plain import nothing")
    e = raised(lambda: eval("nothing", g), ImportError)
    same((str(e).split(" (")[0], str(e.__cause__), type(g["nothing"])), ("cannot import name 'nothing' from 'plain'", "lazy import of 'plain.nothing' raised an exception during resolution", LAZY))

    # the module asks for the lazy import by which it is imported: this is a cycle in one thread
    builtins.seen = []
    g = run("lazy import self_")
    builtins.lazy_self = z = g["self_"]
    e = raised(z.resolve, ImportCycleError)
    same((str(e), e.name, g["self_"] is z), ("cannot import name 'self_' (most likely due to a circular import)", "self_", True))
    same((str(e.__cause__), seen), ("lazy import of 'self_' raised an exception during resolution", []))
    raised(z.resolve, ImportCycleError)

    # a second thread, while the first one is inside: no cycle, both get the module, and it runs once
    log.clear()
    builtins.inside, builtins.go, got = threading.Event(), threading.Event(), []
    z = run("lazy import slow")["slow"]
    ts = [threading.Thread(target=lambda: got.append(z.resolve())) for _ in range(2)]
    ts[0].start()
    assert inside.wait(20)
    ts[1].start()
    ts[1].join(0.2)
    same((got, ts[1].is_alive()), ([], True))
    go.set()
    for t in ts:
        t.join(20)
    same((len(got), got[0] is got[1] is sys.modules["slow"], log), (2, True, ["slow"]))

    # an __import__() of the program is asked when the name is used, with the names, a level of 0, and the tuple with the one name that is asked for
    asked = []

    class Hooked:
        b, c = 8, 9

    def hook(name, globals=None, locals=None, fromlist=(), level=0):
        asked.append((name, fromlist, level))
        return Hooked
    z = run("lazy from some.where import b, c", __builtins__={**vars(builtins), "__import__": hook})
    same((asked, type(z["b"])), ([], LAZY))
    same((z["c"].resolve(), z["b"].resolve(), asked), (9, 8, [("some.where", ("c",), 0), ("some.where", ("b",), 0)]))
    z = run("lazy import k", __builtins__={"__import__": hook, "__lazy_import__": builtins.__lazy_import__})["k"]
    asked.clear()
    same((z.resolve(), asked), (Hooked, [("k", None, 0)]))
    d = {"__import__": hook, "__lazy_import__": builtins.__lazy_import__}
    z = run("lazy import k", __builtins__=d)["k"]
    del d["__import__"]
    e = raised(z.resolve, ImportError)
    same(str(e), "__import__ not found")

    # the modes and the filter
    old = sys.get_lazy_imports()
    try:
        sys.set_lazy_imports("all")
        same(type(run("import colorsys")["colorsys"]), LAZY)
        sys.set_lazy_imports("normal")
        same(type(run("import colorsys")["colorsys"]), types.ModuleType)
        calls = []
        sys.set_lazy_imports_filter(lambda *a: calls.append(a) or a[1] != "plain")
        # pack is there already, so its y is taken at once; a name that it has not is asked for later
        g = run("lazy import plain\nlazy from pack import y\nlazy from pack import none")
        same((type(g["plain"]), g["y"], type(g["none"]), calls), (types.ModuleType, 6, LAZY, [("user", "plain", None), ("user", "pack", ("y",)), ("user", "pack", ("none",))]))
    finally:
        sys.set_lazy_imports_filter(None)
        sys.set_lazy_imports(old)
    # a name and a fromlist of a subclass of str are names like others; another object is refused, the name first
    class P(str):
        pass
    log.clear()
    sys.modules.pop("pack", None), sys.modules.pop("pack.sub", None), sys.modules.pop("plain", None)
    g = run("z = __lazy_import__(N, globals())\nw = __lazy_import__(M, globals(), globals(), (W,))\nv = __lazy_import__('pack.sub', globals(), globals(), W)", N=P("plain"), M=P("pack.sub"), W=P("w"))
    z, w, v = g["z"], g["w"], g["v"]
    same((type(z), repr(z), repr(w), repr(v), log), (LAZY, "<lazy_import 'plain'>", "<lazy_import 'pack.sub...'>", "<lazy_import 'pack.sub...'>", []))
    same((z.resolve() is sys.modules["plain"], log), (True, ["plain"]))
    same((w.resolve().w, v.resolve().w), (7, 7))
    for a in ("5", "['b']"):
        same(str(raised(lambda: run("__lazy_import__('a', globals(), globals(), %s)" % a), TypeError)), "lazy_import: fromlist must be None, a string, or a tuple")
    # the type
    raised(lambda: LAZY("plain"), TypeError)
    print("the lazy imports have run")


with tempfile.TemporaryDirectory() as where:
    main(where)
