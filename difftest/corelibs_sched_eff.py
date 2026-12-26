"""Lib/sched.py with scripted times, priorities, clocks, delay functions and actions, for the misc area of corelibs_diff.py
(`"k": "eff"` of misc.sched). The model is lean/PyLean/CoreLibs/Misc/Sched/Eff.lean, run by EffTape.lean.

Each call of a comparison, `-`, `__bool__`, a clock, a delay function or an action writes a line to a log and takes a pair
from a tape: commands to run on the scheduler first, and an outcome: the default, a bool, an object with a __bool__ of its
own, or an exception."""

import sched

ERR = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError, "RuntimeError": RuntimeError,
       "StopIteration": StopIteration, "RecursionError": RecursionError}
DEPTH = 2


class State:
    def __init__(self, tape):
        self.tape, self.log, self.objs, self.depth = list(tape), [], {}, 0
        self.clock, self.handles, self.cur = 0, [], ("()", "dict")
        self.sc = sched.scheduler(self.obj(4), self.obj(5))

    def obj(self, r):
        if r in FIXED:
            return FIXED[r]
        if r not in self.objs:
            self.objs[r] = (Fun if r < 10 else Obj)(self, r)
        return self.objs[r]

    def call(self, line, default):
        self.log.append(line)
        cmds, (k, *v) = self.tape.pop(0) if self.tape else ([], ["d"])
        if self.depth < DEPTH:
            self.depth += 1
            try:
                for c in cmds:
                    self.cmd(c)
            finally:
                self.depth -= 1
        if k == "d":
            return default()
        if k == "b":
            return v[0]
        if k == "r":
            return self.obj(200 + v[0])
        raise ERR[k](*(() if k == "StopIteration" else v))

    def enter(self, t, p, a, arg, kw):
        kws = {}
        if arg is not None:
            kws["argument"] = self.obj(arg)
        if kw is not None:
            kws["kwargs"] = self.obj(kw)
        ev = self.sc.enterabs(self.obj(t), self.obj(p), self.obj(a), **kws)
        assert ev.time is self.obj(t) and ev.priority is self.obj(p) and ev.action is self.obj(a)
        assert ev.argument is (() if arg is None else self.obj(arg))
        assert ev.kwargs is self.obj(kw) if kw is not None else (
            type(ev.kwargs) is dict and not ev.kwargs and all(ev.kwargs is not h.kwargs for h in self.handles))
        self.handles.append(ev)
        return ev

    def cmd(self, c):
        k, *a = c
        if k == "enter":
            self.log.append(f"= {self.enter(*a).sequence}")
        elif k == "cancel":
            if a[0] < len(self.handles):
                self.sc.cancel(self.handles[a[0]])
        elif k == "run":
            self.log.append(f"= {name(self.sc.run(self.obj(a[0])))}")
        elif k == "queue":
            self.log.append(f"= {[e.sequence for e in self.sc.queue]}")
        elif k == "empty":
            self.log.append(f"= {str(self.sc.empty()).lower()}")
        elif k == "settime":
            self.sc.timefunc = self.obj(a[0])
        elif k == "setdelay":
            self.sc.delayfunc = self.obj(a[0])
        else:
            raise AssertionError(k)

    def op(self, op):
        k, *a = op
        if k == "init":
            kw = {}
            if a[0] is not None:
                kw["timefunc"] = self.obj(a[0])
            if a[1] is not None:
                kw["delayfunc"] = self.obj(a[1])
            self.sc.__init__(**kw)
        elif k == "cancelobj":
            self.sc.cancel(self.obj(a[0]))
        elif k == "cancelfake":
            if a[0] >= len(self.handles):
                return False
            v = a[2] if a[1] == "sequence" else self.obj(a[2])
            self.sc.cancel(self.handles[a[0]]._replace(**{a[1]: v}))
        else:
            self.cmd(op)
        return True

    def attrs(self):
        num = {id(sched._time): 2, id(sched.time.sleep): 3}
        fn = lambda f: num.get(id(f)) or f.r
        seq = eval(repr(self.sc._sequence_generator)[5:])
        return [[e.sequence for e in self.sc._queue], seq, fn(self.sc.timefunc), fn(self.sc.delayfunc)]


FIXED = {0: None, 1: (), 2: sched._time, 3: sched.time.sleep, 8: True, 9: False}


def name(o):
    if o is None or o is True or o is False or type(o) is tuple:
        return repr(o)
    if type(o) is dict:
        return "dict"
    if type(o) is int:
        assert o == 0
        return "50"  # the 0 of delayfunc(0)
    return str(o.r)


class Obj:
    def __init__(self, st, r):
        self.st, self.r = st, r

    def _cmp(self, op, other, f):
        if isinstance(other, sched.Event):
            return self.st.call(f"eqev {self.r} {other.sequence}", lambda: False)
        n = "()" if type(other) is tuple else name(other)
        v = {"()": 1, "dict": 0, "None": 0, "True": 8, "False": 9}.get(n)
        v = other.r % 10 if v is None else v
        return self.st.call(f"{op} {self.r} {n}", lambda: f(self.r % 10, v))

    __hash__ = None

    def __eq__(self, o):
        return self._cmp("eq", o, lambda a, b: a == b)

    def __lt__(self, o):
        return self._cmp("lt", o, lambda a, b: a < b)

    def __gt__(self, o):
        return self._cmp("gt", o, lambda a, b: a > b)

    def __bool__(self):
        r = self.st.call(f"bool {self.r}", lambda: self.r % 2 == 1)
        return r if type(r) is bool else r.r % 2 == 1

    def __sub__(self, o):
        v = {"()": 1, "None": 0, "True": 8, "False": 9}.get(name(o))
        v = o.r % 10 if v is None else v
        return self.st.call(f"sub {self.r} {name(o)}", lambda: self.st.obj(50 + (self.r % 10 - v) % 10))

    # As an action, an argument and a kwargs.
    def __call__(self):
        st = self.st
        (arg, kw), st.cur = st.cur, ("()", "dict")
        return st.call(f"act {self.r} {arg} {kw}", lambda: None)

    def __iter__(self):
        self.st.cur = (name(self), self.st.cur[1])
        return iter(())

    def keys(self):
        self.st.cur = (self.st.cur[0], name(self))
        return []


class Fun:
    def __init__(self, st, r):
        self.st, self.r = st, r

    def __call__(self, *args):
        st = self.st
        shown = "[" + ", ".join(name(a) for a in args) + "]"
        if self.r % 2 == 0:
            r = st.call(f"call {self.r} {shown}", lambda: st.obj(40 + min(st.clock, 9)))
            st.clock += 1
            return r
        return st.call(f"call {self.r} {shown}", lambda: None)


def run(case):
    st = State(case["tape"])
    out = []
    for op in case["ops"]:
        try:
            r = {"ok": None} if st.op(op) else None
        except Exception as e:
            r = {"exc": type(e).__name__, "msg": "" if isinstance(e, StopIteration) else str(e.args[0] if e.args else "")}
        out.append([r, st.attrs()])
    return {"ok": [out, st.log]}


def gen(rng):
    tv = lambda: rng.choice([10, 11, 12, 13, 21, 22, 15, 29, 59])
    opt = lambda: None if rng.random() < 0.6 else rng.randint(30, 33)

    def cmd():
        u = rng.random()
        if u < 0.35:
            return ["enter", tv(), tv(), rng.randint(20, 23), opt(), opt()]
        if u < 0.65:
            return ["cancel", rng.randint(0, 5)]
        if u < 0.75:
            return ["run", rng.choice([8, 9, 9, 9, 201, 202])]
        if u < 0.83:
            return ["queue"]
        if u < 0.88:
            return ["empty"]
        return rng.choice([["settime", 6], ["settime", 4], ["setdelay", 7], ["setdelay", 5]])

    wild = rng.choice([0, 0.03, 0.1, 0.3])

    def outcome():
        cmds = [cmd() for _ in range(rng.choice([1, 1, 2]))] if rng.random() < wild * 2 else []
        u = rng.random()
        if u > wild * 2:
            r = ["d"]
        elif u < wild * 0.6:
            r = [rng.choice(["ValueError", "TypeError", "RuntimeError", "StopIteration", "KeyError"]), f"m{rng.randrange(5)}"]
        elif u < wild * 1.2:
            r = ["b", rng.random() < 0.5]
        else:
            r = ["r", rng.randrange(4)]
        return [cmds, r]

    ops = []
    if rng.random() < 0.15:
        ops.append(["init", rng.choice([None, 4, 6]), rng.choice([None, 5, 7])])
        if None in ops[0]:
            ops.append(["init", 4, 5])
    for _ in range(rng.choice([3, 6, 12, 20])):
        u = rng.random()
        if u < 0.5:
            ops.append(["enter", tv(), tv(), rng.randint(20, 23), opt(), opt()])
        elif u < 0.55:
            ops.append(["cancelobj", rng.randint(10, 14)])
        elif u < 0.65:
            f = rng.choice(["time", "priority", "sequence", "action", "argument", "kwargs"])
            ops.append(["cancelfake", rng.randint(0, 5), f, rng.randrange(6) if f == "sequence" else rng.randint(30, 33)])
        else:
            ops.append(cmd())
    return {"fn": "misc.sched", "k": "eff", "ops": ops, "tape": [outcome() for _ in range(rng.choice([0, 5, 20, 60]))]}
