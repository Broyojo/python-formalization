"""Lib/threading.py: each function and method, run on scripted steps; no lock and no thread is made. See corelibs_subprocess_steps.py and corelibs_selectors.py; new here:

* a function or a `lambda` that a body makes is a value: its name with what it takes from the body. It is run alone too, as `outer.inner`, with these values as its first arguments. A decorator of it is a call.
* `global X; X = v` is the step `X = _`; a name of the module that is set again after its import, or that the end of the interpreter sets to None, is a step each time that it is read. `_active`, `_limbo`, `_dangling` and `_threading_atexits` are always the same objects.
* `'...' % (a, b)` with a `%d` in it: first all values, then their texts in order, `%d` as the text. `{x:#x}` is the text of the step `format(_, '#x')`.
* `del x` of a local name, and `args = None` before the end, do nothing that others can see.
"""

import ast
import re
import threading

import common
import corelibs_selectors as C
import corelibs_subprocess_steps as Q
import steplib as L
from corelibs_subprocess_steps import LEFT, S, args_, call, const, flag, maybe, none, ns, obj, rnd

for n, b in [("RuntimeError", "Exception"), ("BrokenBarrierError", "RuntimeError"), ("AttributeError", "Exception"), ("AssertionError", "Exception"), ("SystemExit", "BaseException"), ("DeprecationWarning", "Exception")]:
    if n not in Q.X:
        L.xclass(n, b)


class Clo:
    """A function that a body makes, with what it takes from it"""
    def __init__(self, n, *a):
        self.n, self.a = n, a


ENC = L.enc
L.enc = lambda x: {"l": [8, L.T(x.n), [L.enc(a) for a in x.a]]} if isinstance(x, Clo) else ENC(x)


def pct(f, *a):
    a = list(a)
    return "".join(x if i % 2 == 0 else repr(a.pop(0)) if x == "r" else str(a.pop(0)) for i, x in enumerate(re.split(r"%([srd])", f)))


class Steps(C.Steps):
    """`inner`: the functions in the functions, which `Threads.collect` takes out"""

    def visit_FunctionDef(self, n):
        if not getattr(self, "local", None):
            self.made, self.free = [], set()
            self.globals = {x for y in ast.walk(n) if isinstance(y, ast.Global) for x in y.names}
            a = n.args
            for x in a.posonlyargs:
                a.args = [*a.posonlyargs, *a.args]
                a.posonlyargs = []
                break
            n.body = [ast.ImportFrom(x.module, x.names, 0) if isinstance(x, ast.ImportFrom) else x for x in n.body]
            for x in n.body:        # a name that is imported here is a local name
                if isinstance(x, ast.ImportFrom):
                    n.body.append(ast.Global([]))
                    n.body[-1].stores = [ast.Name(y.name, ast.Store()) for y in x.names]
                    n.body[-1]._fields = ("stores",)
            n.body = [y for x in n.body for y in self.out(x, n)]
            n = super().visit_FunctionDef(n)
            return n
        raise AssertionError

    def out(self, x, f):
        """A statement of `f` with the functions in it taken out"""
        me = self
        params = {a.arg for a in ast.walk(f) if isinstance(a, ast.arg)} | {y.id for y in ast.walk(f) if isinstance(y, ast.Name) and isinstance(y.ctx, ast.Store)}
        order = list(dict.fromkeys([a.arg for a in ast.walk(f.args) if isinstance(a, ast.arg)] + [y.id for y in ast.walk(f) if isinstance(y, ast.Name) and isinstance(y.ctx, ast.Store)]))

        def take(name, args, body):
            own = {a.arg for a in ast.walk(args) if isinstance(a, ast.arg)} | {y.id for b in body for y in ast.walk(b) if isinstance(y, ast.Name) and isinstance(y.ctx, ast.Store)}
            glob = {g for b in body for y in ast.walk(b) if isinstance(y, ast.Global) for g in y.names}
            used = {y.id for b in body for y in ast.walk(b) if isinstance(y, ast.Name)}
            free = [p for p in order if p in params and p in used and p not in own | glob]
            args.args = [ast.arg(p) for p in free] + args.args
            me.made.append(ast.FunctionDef(name, args, body, [], None, None, []))
            return ast.Call(ast.Name("_CLO"), [const(name), *[ast.Name(p, ast.Load()) for p in free]], [])

        class T(ast.NodeTransformer):
            def visit_Lambda(self, n):
                return take("lambda", n.args, [ast.Return(n.body)])

            def visit_FunctionDef(self, n):
                c = take(n.name, n.args, n.body)
                for d in reversed(n.decorator_list):
                    c = ast.Call(d, [c], [])
                return ast.Assign([ast.Name(n.name, ast.Store())], c)

        r = T().visit(x)
        return [r]

    def visit_ImportFrom(self, n):
        x, = n.names
        return ast.Assign([ast.Name(x.name, ast.Store())], call("_step", const(f"from {n.module} import {x.name}")))

    def visit_Global(self, n):
        return ast.Pass()

    def visit_Assign(self, n):
        t = n.targets[0]
        if isinstance(t, ast.Name) and t.id in self.globals:
            return ast.Expr(call("_quiet", const(f"{t.id} = _"), self.visit(n.value)))
        return super().visit_Assign(n)

    def visit_Name(self, n):
        if n.id in self.globals and isinstance(n.ctx, ast.Load):
            return call("_glob", const(n.id))
        return super().visit_Name(n)

    def path(self, n):
        return n.id if isinstance(n, ast.Name) and n.id in self.globals else super().path(n)

    def visit_Delete(self, n):
        r = []
        for t in n.targets:
            if not isinstance(t, ast.Name):
                r.append(super().visit_Delete(ast.Delete([t])))
        return r or ast.Pass()

    def visit_FormattedValue(self, n):
        if n.format_spec:
            return ast.FormattedValue(call("_step", const(f"format(_, {n.format_spec.values[0].value!r})"), self.visit(n.value)), -1, None)
        return super().generic_visit(n)

    def visit_BinOp(self, n):
        if isinstance(n.op, ast.Mod) and isinstance(n.left, ast.Constant) and isinstance(n.right, ast.Tuple) and "%d" in n.left.value:
            return call("_pctd", n.left, *[self.visit(x) for x in n.right.elts])
        return super().visit_BinOp(n)

    def visit_List(self, n):
        if any(isinstance(x, ast.Starred) for x in n.elts):
            return ast.List([ast.Starred(call("_items", self.visit(x.value)), ast.Load()) if isinstance(x, ast.Starred) else self.visit(x) for x in n.elts], ast.Load())
        return super().visit_List(n)

    def visit_Call(self, n):
        if isinstance(n.func, ast.Name) and n.func.id == "_CLO":
            return call("_clo", *[self.visit(a) for a in n.args])
        if ast.unparse(n) == "tuple(result)":
            return n
        return super().visit_Call(n)


GLOBS = ["_profile_hook", "_trace_hook", "_CRLock", "_SHUTTING_DOWN", "_main_thread", "_active_limbo_lock", "excepthook", "_set_name", "_HAVE_THREAD_NATIVE_ID", "_sys", "_sys.stderr", "_sys.excepthook", "_sys.flags.thread_inherit_context"]


def load(module, steps=Steps, globs=GLOBS, given={}, **kw):
    def collect(self, body, make, prefix=""):
        for x in body:
            if isinstance(x, ast.FunctionDef):
                before = set(self.fns)
                kept = []

                def make2():
                    s = make()
                    s = steps(s.consts, s.lists, s.plain) if not isinstance(s, steps) else s
                    s.fresh = self.steps.fresh
                    kept.append(s)
                    return s
                Q.Module.collect(self, [x], make2, prefix)
                name, = set(self.fns) - before
                self.trees[name] = x
                for i in next((s.made for s in kept if getattr(s, "made", None)), []):
                    i.name, short = f"{name.split('.')[-1]}.{i.name}", i.name
                    Q.Module.collect(self, [i], make2, prefix)
                    self.trees[prefix + i.name] = i
            else:
                Q.Module.collect(self, [x], make, prefix)
    old = Q.Steps
    Q.Steps = steps
    try:
        m = type("Module", (Q.Module,), dict(collect=collect, trees={}))(module, globs=globs, **kw)
    finally:
        Q.Steps = old
    m.common["given"].update(dict(_inv=lambda a: ~a, _fmt=lambda f, *a: f.format(*a), _clo=Clo, _pctd=pct, **given))
    return m


OPTS = dict(fresh=("Timer.__init__", "__init__"), lists={"concurrent_tee": ["result"]}, plain=("reversed", "range"))
th = load(threading, **OPTS)
num = lambda: rnd(0, 1, 2, 3, -1, obj(), obj())
state = lambda: rnd(0, 1, -1, -2, -2, 5, obj())
time = lambda: rnd(LEFT, None, 0, 5, -1, obj(), obj())
bit = lambda: rnd(True, True, False, obj(), obj())
some = {"_ == _": lambda: rnd(True, False, obj()), "_ != _": lambda: rnd(True, False, obj()), "._count": num, "._value": num, "._initial_value": num, "._state": state, "._parties": num, "_CRLock": none, ".broken": flag, "._initialized": lambda: rnd(True, True, True, False, obj()), "._flag": bit, ".daemon": flag, "._daemonic": bit, "._ident": none, "._context": none, "._target": none,
        "._action": none, "_.is_set()": bit, "_.is_done()": bit, "_.acquire(_)": bit, "_.acquire(_, _)": bit, "_._is_owned()": bit, "_.locked()": bit, "_._release_save()": obj, "_.wait_for(_, _)": bit, "._timeout": none, "excepthook": none, "_sys.excepthook": none, ".stderr": none, ".excepthook": none, "_sys": none, "_set_name": none, "._name": lambda: rnd("", "a", obj()), "_ - _": lambda: rnd(0, 1, 3, -1, obj()),
        "_ + _": lambda: rnd(0, 1, 2, obj()), "_HAVE_THREAD_NATIVE_ID": flag, "_sys.flags.thread_inherit_context": flag, "_SHUTTING_DOWN": lambda: rnd(True, False, False, obj()), "_trace_hook": none, "_profile_hook": none, "_daemon_threads_allowed()": bit, "_newname(_)": lambda: rnd("Thread-1", obj()), "str(_)": obj, "_main_thread._os_thread_handle.is_done()": lambda: rnd(True, False, False, obj()), "_is_main_interpreter()": bit}


def seen(*steps):
    """These steps may give an object that an earlier one gave, or an argument."""
    def f():
        l = [x for _, a in S.log[-9:] for x in a if len(x.get("a", ())) == 2 and x["a"][0] == 3]
        return L.ob(S.rng.choice(l)["a"][1][0]) if l and S.rng.random() < .5 else obj()
    return dict.fromkeys(steps, f)


case = lambda name, args, w=1, **c: th.case(name, args, weight=w, **{**c, "kinds": {**some, **c.get("kinds", {})}})
one, two, three = ns(1), ns(2), ns(3)
cond = {"odds": {"truth": .6, "_ == _": .5, "_ < _": .3, "_ > _": .5, "_ <= _": .3}}
missing = ["KeyError"] * 4 + ["ValueError"]
for n in "setprofile setprofile_all_threads settrace settrace_all_threads".split():
    case(n, one)
for n in "getprofile gettrace RLock _enumerate enumerate active_count activeCount currentThread main_thread".split():
    case(n, ns(0))
P = "_RLock."
case(P + "__init__", one)
case(P + "__repr__", one, 5, raises=missing)
case(P + "_at_fork_reinit", one)
case(P + "acquire", ns(1, flag, time), 4)
case(P + "release", one, 4)
case(P + "__exit__", ns(4))
case(P + "locked", one)
case(P + "_acquire_restore", lambda: [obj(), rnd((num(), obj()), (num(), obj()), obj(), (obj(),), (1, 2, 3))], 3)
case(P + "_release_save", one, 3)
case(P + "_is_owned", one)
case(P + "_recursion_count", one, 2)
P = "Condition."
case(P + "__init__", ns(1, maybe), 5)
case(P + "_at_fork_reinit", one)
case(P + "__enter__", one)
case(P + "__exit__", lambda: [obj(), args_()])
case(P + "__repr__", one, 2)
case(P + "_release_save", one)
case(P + "_acquire_restore", two)
case(P + "_is_owned", one, 2)
case(P + "wait", ns(1, time), 9, raises=["ValueError", "KeyboardInterrupt"] * 3)
case(P + "wait_for", ns(2, time), 12, kinds={"_()": bit, "_ - _": num}, odds={"truth": .3, "_ <= _": .3})
case(P + "notify", ns(1, lambda: rnd(LEFT, 0, 1, 2, 3, -1, obj())), 10, raises=["ValueError", "RuntimeError"] * 3, odds={"truth": .8, "_ > _": .7})
case(P + "notify_all", one)
case(P + "notifyAll", one)
P = "Semaphore."
case(P + "__init__", ns(1, lambda: rnd(LEFT, 0, 1, 7, -1, obj())), 2)
case(P + "__repr__", one, 2)
case(P + "acquire", ns(1, lambda: rnd(LEFT, True, True, False, obj()), time), 12, odds={"truth": .8, "_ == _": .6, "_ <= _": .3})
case(P + "release", ns(1, lambda: rnd(LEFT, 0, 1, 7, -1, obj())), 3)
case(P + "__exit__", ns(4))
P = "BoundedSemaphore."
case(P + "__init__", ns(1, lambda: rnd(LEFT, 0, 1, 7, -1, obj())))
case(P + "__repr__", one, 2)
case(P + "release", ns(1, lambda: rnd(LEFT, 0, 1, 7, -1, obj())), 5)
P = "Event."
case(P + "__init__", one)
case(P + "__repr__", one, 2)
for n in "_at_fork_reinit is_set isSet set clear".split():
    case(P + n, one)
case(P + "wait", ns(1, time), 3)
P = "Barrier."
case(P + "__init__", lambda: [obj(), rnd(0, 1, 7, -1, obj()), rnd(LEFT, None, obj()), time()], 3)
case(P + "__repr__", one, 3)
case(P + "wait", ns(1, time), 6, odds={"_ == _": .5})
case(P + "_enter", one, 5)
case(P + "_release", one, 4, raises=["ValueError", "KeyboardInterrupt"] * 3)
case(P + "_wait", two, 5, odds={"_ == _": .6, "_ < _": .4, "truth": .7})
case(P + "_wait.lambda", one)
case(P + "_exit", one, 3)
case(P + "reset", one, 4)
for n in "abort _break parties broken".split():
    case(P + n, one)
case(P + "n_waiting", one, 2)
P = "serialize_iterator."
case(P + "__init__", two)
case(P + "__iter__", one)
case(P + "__next__", one, 2)
case(P + "send", two, 2)
case(P + "throw", lambda: [obj(), args_()], 2)
case(P + "close", one, 2)
case("synchronized_iterator", one)
case("synchronized_iterator.inner", lambda: [obj(), args_(), obj()])
case("concurrent_tee", ns(1, lambda: rnd(LEFT, 0, 1, 2, 3, -1, obj())), 5, odds={"_ < _": .2, "_ == _": .3})
P = "_concurrent_tee."
case(P + "__init__", two, 2)
case(P + "__iter__", one)
case(P + "__next__", one, 6, kinds={".link": lambda: rnd(obj(), obj(), obj(), (obj(), None), (obj(), obj())), "_[_]": lambda: rnd(None, None, obj())}, raises=["KeyError", "ValueError"])
case("_newname", lambda: [rnd("Thread-%d", obj())])
P = "Thread."
case(P + "__init__", lambda: [obj(), rnd(LEFT, None, None, None, obj()), rnd(LEFT, None, obj(), obj()), rnd(LEFT, None, "", "a", obj()), rnd(LEFT, obj()), rnd(LEFT, None, obj()), rnd(LEFT, None, True, False, obj()), rnd(LEFT, None, obj())], 14, raises=["AttributeError"] * 4 + ["ValueError"])
case(P + "_after_fork", ns(1, maybe), 4)
case(P + "__repr__", one, 5)
case(P + "start", one, 12, raises=["ValueError", "KeyboardInterrupt"] * 3, odds={"truth": .4})
case(P + "run", one, 4)
case(P + "_bootstrap", one, 4, raises=["ValueError", "SystemExit"], kinds={"_sys": lambda: rnd(None, None, obj())})
case(P + "_set_ident", one)
case(P + "_set_native_id", one)
case(P + "_set_os_name", one, 4, raises=["OSError", "ValueError"])
case(P + "_bootstrap_inner", one, 14, raises=["ValueError", "SystemExit"])
case(P + "_delete", one)
case(P + "join", ns(1, time), 6, odds={"truth": .8}, kinds=seen("current_thread()"))
case(P + "name", one)
case(P + "name=", two, 3)
for n in "ident native_id is_alive daemon".split():
    case(P + n, one, 2)
case(P + "daemon=", lambda: [obj(), rnd(True, False, obj())], 3)
for n in "isDaemon getName".split():
    case(P + n, one)
for n in "setDaemon setName".split():
    case(P + n, two)
case("_make_invoke_excepthook", ns(0), 3)
case("_make_invoke_excepthook.invoke_excepthook", lambda: [obj(), obj(), obj(), obj(), rnd(None, obj(), obj()), obj()], 10, raises=["ValueError", "SystemExit"])
case("Timer.__init__", lambda: [obj(), obj(), obj(), rnd(LEFT, None, obj()), rnd(LEFT, None, obj())], 3)
case("Timer.cancel", one)
case("Timer.run", one, 3)
case("_MainThread.__init__", one, 5)
case("_DeleteDummyThreadOnDel.__init__", two)
case("_DeleteDummyThreadOnDel.__del__", lambda: [obj(), rnd(LEFT, obj()), rnd(LEFT, obj())], 4, kinds=seen("._dummy_thread"))
P = "_DummyThread."
case(P + "__init__", one, 5)
case(P + "is_alive", one, 2)
case(P + "join", ns(1, time))
case(P + "_after_fork", ns(1, maybe), 2)
case("current_thread", ns(0), 3, raises=missing)
case("_register_atexit", lambda: [obj(), args_(), obj()], 2)
case("_register_atexit.lambda", lambda: [obj(), args_(), obj()])
case("_shutdown", ns(0), 6, odds={"truth": .4})
case("_after_fork", ns(0), 14, raises=missing, ints={"len(_)": [1, 1, 1, 0, 2]}, kinds=seen("_[_]", "_MainThread()"), items=seen("next"))
assert set(th.main) == set(th.fns), set(th.main) ^ set(th.fns)
gen_case = Q.make(key="threadmod", th=th)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
