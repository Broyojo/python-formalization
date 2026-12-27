"""Lib/selectors.py: each function and method, run on scripted steps, also the classes for epoll, devpoll and kqueue, whose bodies need no such system then. See corelibs_subprocess_steps.py; two things are new here:

* `'{!r} ...'.format(a, b)` is computed from the texts of the arguments, which are all known before the first is made a text.
* `~x`, `x & y` and `x | y` of ints are computed.

The choice of `DefaultSelector` at the end of the module is run as a function without arguments that gives `DefaultSelector`.
"""

import ast
import selectors

import common
import corelibs_email_steps as E
import corelibs_subprocess_steps as Q
import steplib as L
from corelibs_subprocess_steps import LEFT, S, args_, call, const, maybe, none, ns, obj, rnd

for n, b in [("RuntimeError", "Exception"), ("NotImplementedError", "RuntimeError"), ("AttributeError", "Exception"), ("TypeError", "Exception")]:
    if n not in Q.X:
        L.xclass(n, b)
E.NUMS["|"] = lambda a, b: a | b


class Steps(Q.Steps):
    def visit_UnaryOp(self, n):
        return call("_inv", self.visit(n.operand)) if isinstance(n.op, ast.Invert) else super().generic_visit(n)

    def visit_Call(self, n):
        if isinstance(n.func, ast.Attribute) and n.func.attr == "format" and isinstance(n.func.value, ast.Constant):
            return call("_fmt", n.func.value, *[self.visit(a) for a in n.args])
        return super().visit_Call(n)


def load(module, given, **kw):
    """The functions of the module, with the choice at its end as one more"""
    def collect(self, body, steps, prefix=""):
        if not prefix and isinstance(body[-1], ast.If) and "DefaultSelector" in ast.unparse(body[-1]):
            f = ast.parse("def DefaultSelector():\n    return DefaultSelector").body[0]
            body = body[:-1] + [ast.FunctionDef("DefaultSelector", f.args, [body[-1], *f.body], [], None, None, [])]
        Q.Module.collect(self, body, steps, prefix)
    old = Q.Steps
    Q.Steps = Steps
    try:
        m = type("Module", (Q.Module,), dict(collect=collect))(module, **kw)
    finally:
        Q.Steps = old
    m.common["given"].update(given)
    return m


se = load(selectors, dict(_inv=lambda a: ~a, _fmt=lambda f, *a: f.format(*a)), consts=dict(EVENT_READ=1, EVENT_WRITE=2), lists={"select": ["ready"]})
del se.fns["SelectSelector._select"]        # below `if sys.platform == 'win32'`
fd = lambda: rnd(3, 4, 0, -1, obj(), obj())
bits = lambda: rnd(0, 1, 1, 2, 2, 3, 3, 4, 5, -1, obj(), obj())
data = lambda: rnd(LEFT, None, "a", obj())
time = lambda: rnd(LEFT, None, 0, 5, -1, obj(), obj())
two = lambda: rnd((obj(), obj()), (3, 1), (4, bits()), (3, obj()), obj())
some = {"_ & _": bits, "_ | _": bits, "_ == _": lambda: rnd(True, False, obj()), "_fileobj_lookup": fd, "_._fileobj_lookup(_)": fd, "_fileobj_to_fd(_)": fd, ".fd": fd, ".events": bits, ".data": lambda: rnd(None, "a", obj()), "._EVENT_READ": bits, "._EVENT_WRITE": bits, "_._select(_, _, _, _)": lambda: rnd((obj(), obj(), obj()), (obj(), obj(), obj()), obj()),
        "._max_events": lambda: rnd(0, 1, 2, obj()), "int(_)": fd, "_(_)": none, "_.get(_)": none, "_.get(_, _)": none, "._map": none, "_.get_map()": none, "getattr(_, _, _)": lambda: rnd(None, obj(), obj(), obj())}
case = lambda name, args, w=1, **c: se.case(name, args, weight=w, **{**c, "kinds": {**some, **c.get("kinds", {})}})
missing = ["KeyError"] * 4 + ["ValueError"]
case("_fileobj_to_fd", lambda: [rnd(3, -1, None, obj(), obj(), obj())], 4, raises=["AttributeError", "TypeError", "ValueError"] * 2, odds={"isinstance(_, int)": .3, "_ < _": .4})
case("_SelectorMapping.__init__", ns(2))
case("_SelectorMapping.__len__", ns(1))
case("_SelectorMapping.get", ns(2, maybe), 2)
case("_SelectorMapping.__getitem__", ns(2), 2)
case("_SelectorMapping.__iter__", ns(1))
case("BaseSelector.register", ns(3, maybe))
case("BaseSelector.unregister", ns(2))
case("BaseSelector.modify", ns(3, maybe))
case("BaseSelector.select", ns(1, maybe))
case("BaseSelector.close", ns(1))
case("BaseSelector.get_key", ns(2), 3, raises=missing)
case("BaseSelector.get_map", ns(1))
case("BaseSelector.__enter__", ns(1))
case("BaseSelector.__exit__", lambda: [obj(), args_()])
case("_BaseSelectorImpl.__init__", ns(1))
def lookup():
    a = [obj(), obj()]
    S.look = a[1]
    return a
case("_BaseSelectorImpl._fileobj_lookup", lookup, 6, raises=["ValueError"] * 6, kinds={".fileobj": lambda: S.look if S.rng.random() < .3 else obj()})
case("_BaseSelectorImpl.register", ns(2, bits, data), 5, odds={"_ in _": .3})
case("_BaseSelectorImpl.unregister", ns(2), 3, raises=missing)
case("_BaseSelectorImpl.modify", ns(2, bits, data), 6, raises=missing, odds={"_ != _": .4})
case("_BaseSelectorImpl.close", ns(1))
case("_BaseSelectorImpl.get_map", ns(1))
case("SelectSelector.__init__", ns(1))
case("SelectSelector.register", ns(2, bits, data), 3)
case("SelectSelector.unregister", ns(2), 2)
case("SelectSelector.select", ns(1, time), 8, raises=["InterruptedError"] * 4, odds={"truth": .8}, kinds={"_ | _": obj})
case("_PollLikeSelector.__init__", ns(1))
case("_PollLikeSelector.register", ns(2, bits, data), 5)
case("_PollLikeSelector.unregister", ns(2), 3, raises=["OSError"] * 4)
case("_PollLikeSelector.modify", ns(2, bits, data), 8, raises=missing)
case("_PollLikeSelector.select", ns(1, time), 8, raises=["InterruptedError"] * 4, odds={"truth": .8}, items={"next": two})
case("EpollSelector.fileno", ns(1))
case("EpollSelector.select", ns(1, time), 8, raises=["InterruptedError"] * 4, odds={"truth": .8}, items={"next": two}, ints={"len(_)": [0, 0, 1, 3]})
case("EpollSelector.close", ns(1))
case("DevpollSelector.fileno", ns(1))
case("DevpollSelector.close", ns(1))
case("KqueueSelector.__init__", ns(1))
case("KqueueSelector.fileno", ns(1))
case("KqueueSelector.register", ns(2, bits, data), 6)
case("KqueueSelector.unregister", ns(2), 5, raises=["OSError"] * 4)
case("KqueueSelector.select", ns(1, time), 8, raises=["InterruptedError"] * 4, odds={"truth": .8}, kinds={".ident": fd, ".filter": lambda: rnd(-1, -2, obj())})
case("KqueueSelector.close", ns(1))
case("_can_use", lambda: [rnd("poll", "epoll", "kqueue", "devpoll", obj())], 4, raises=["OSError"] * 4)
case("DefaultSelector", ns(0), 3, kinds={"_can_use(_)": lambda: rnd(True, False, False, obj())})
assert set(se.main) == set(se.fns), set(se.main) ^ set(se.fns)
gen_case = Q.make(key="selectmod", se=se)

if __name__ == "__main__":
    common.main(gen_case, lambda c: c["py"])
