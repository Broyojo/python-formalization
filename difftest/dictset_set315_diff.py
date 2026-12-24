"""Differential test: the Objects/setobject.c slots, methods and C API of 3.15.2 (`SetSlots315`).

Usage: python3 difftest/dictset_set315_diff.py [--cases N] [--seed S]

Scenarios as in dictset_diff.py (same pool, slots, digest and Lean handler), with operations that
reach what the older generator does not: the number slots called directly with operands that are
not sets (`NotImplemented`), rich comparison with any operand, `repr`, `__sizeof__`,
`__reduce__`, `set.add` (with the change in `sys.getrefcount(key)`), `frozenset(...)`/`set(...)`/`set.__init__` with 0-2 arguments and
keywords, whether the new frozenset is tracked by the GC (`_PyFrozenSet_MaybeUntrack`),
`_PySet_NextEntryRef` and `_PySet_Update`, the set iterator, and set subclass and frozendict
operands.
"""

import ctypes
import gc
import sys

import common
import dictset_diff as D

import _testinternalcapi as ti

GC_FLAG = 1 << 14

# PyFrozenSet_New and PySet_Add through ctypes, on a raw pointer so that the new frozenset keeps
# a reference count of 1 (`_PyObject_IsUniquelyReferenced`): a py_object result would add one.
API = ctypes.pythonapi
API.PyFrozenSet_New.restype = ctypes.c_void_p
API.PyFrozenSet_New.argtypes = [ctypes.c_void_p]
API.PySet_Add.restype = ctypes.c_int
API.PySet_Add.argtypes = [ctypes.c_void_p, ctypes.py_object]
API.Py_DecRef.restype = None
API.Py_DecRef.argtypes = [ctypes.c_void_p]


def may_track(o):
    """`_PyObject_GC_MAY_BE_TRACKED(o)`."""
    if not type(o).__flags__ & GC_FLAG:
        return False
    return not isinstance(o, tuple) or gc.is_tracked(o)


SAFE = [0]


def arg5(rng, n, s=None):
    k = lambda: rng.randrange(n)
    safe = SAFE[0] or [0]
    o = rng.random()
    if o < 0.35:
        j = rng.randrange(3)
        return ["s", j]
    if o < 0.45:
        return ["d", rng.randrange(3)]
    if o < 0.70:
        return ["l", [k() for _ in range(rng.randint(0, 8))]]
    if o < 0.80:
        return ["g", [k() for _ in range(rng.randint(0, 4))]]
    if o < 0.92:
        # The subclass instance is built in Python first, so its contents are plain hashables.
        return ["S", [rng.choice(safe) for _ in range(rng.randint(0, 4))],
                [k() for _ in range(rng.randint(0, 4))]]
    return ["n"]


def op5(rng, n, mt, imm, gt):
    k = lambda: rng.randrange(n)
    s = rng.choice([0, 0, 1])
    if rng.random() < 0.08:
        # PySet_Add on a new exact frozenset that only the caller holds; tracked keys often.
        pick = lambda: rng.choice(gt) if gt and rng.random() < 0.4 else k()
        return ["s5_fadd", 2, [pick() for _ in range(rng.randint(0, 6))], gt]
    o = rng.random()
    if o < 0.22:
        return [rng.choice(["s5_or", "s5_and", "s5_sub", "s5_xor"]), rng.randrange(3), arg5(rng, n)]
    if o < 0.34:
        return [rng.choice(["s5_ior", "s5_iand", "s5_isub", "s5_ixor"]), s, arg5(rng, n)]
    if o < 0.44:
        return ["s5_cmp", rng.randrange(3), arg5(rng, n),
                rng.choice(["lt", "le", "eq", "ne", "gt", "ge"])]
    if o < 0.50:
        return [rng.choice(["s5_repr", "s5_sizeof", "s5_reduce"]), rng.randrange(3)]
    if o < 0.62:
        j = k()
        return ["s5_add", s, j, j in imm]
    nargs = rng.choice([0, 1, 1, 1, 1, 2])
    kw = rng.random() < 0.15
    if o < 0.78:
        return ["s5_fnew", 0, [arg5(rng, n) for _ in range(nargs)], kw, mt]
    if o < 0.84:
        return ["s5_snew", 0, [arg5(rng, n) for _ in range(nargs)], kw]
    if o < 0.90:
        args = [a for a in (arg5(rng, n) for _ in range(nargs)) if a != ["s", s]]
        return ["s5_init", s, args, kw]
    t = rng.choice([0, 0, 1, 2, -1])
    if o < 0.95:
        return ["c_snext", t, rng.choice([0, 0, 1, 2, 3, 5, 7, 8, 9, 31, 32, 33, 1000,
                                          rng.randrange(80)])]
    return ["c_supd", t, arg5(rng, n)]


def gen_case(rng):
    pool = D.Pool()
    if rng.random() < 0.25:
        D.int_pool(pool, rng, rng.randint(8, 60), 256)
    else:
        D.mixed_pool(pool, rng)
    n = len(pool.specs)
    objs = [D.build(s) for s in pool.specs]
    mt = [s["u"] for s, o in zip(pool.specs, objs) if may_track(o)]
    # PyObject_GC_IsTracked(key): an untracked exact frozenset is a GC type but not tracked.
    gt = [s["u"] for s, o in zip(pool.specs, objs) if gc.is_tracked(o)]
    # Immortal pool objects (small ints, bools): sys.getrefcount says nothing about them.
    imm = {i for i, o in enumerate(objs) if sys._is_immortal(o)}
    SAFE[0] = [s["u"] for s in pool.specs
               if s["hk"] == 0 and not s["r"] and s["py"][0] in ("int", "str", "float", "bool")]
    ops = []
    its = []
    for _ in range(rng.randint(5, 60)):
        r = rng.random()
        if r < 0.55:
            ops.append(op5(rng, n, mt, imm, gt))
        elif r < 0.80:
            ops.append(D.set_op(rng, n))
        elif r < 0.90:
            if not its or rng.random() < 0.25:
                j = rng.randrange(4)
                its.append(j)
                # Slots 0 and 1 keep their object; an iterator over slot 2 would outlive it.
                ops.append(["sit_new", j, rng.randrange(2)])
            else:
                ops.append([rng.choice(["it_next", "it_next", "it_hint", "it_reduce"]),
                            rng.choice(its)])
        elif r < 0.95:
            ops.append(D.fz_op(rng, n, pool.specs))
        else:
            ops.append(D.dict_op(rng, n) or ["set", 0, 0, 0])
    return {"mod": "dictset", "fn": "scenario", "pool": pool.specs, "ops": ops, "target": None}


class Runner5(D.Runner):
    def step(self, op):
        name = op[0]
        if name[:3] == "s5_":
            return self.step5(op)
        if name in ("c_snext", "c_supd"):
            s = self.c_target(op[1], self.ss)
            if name == "c_snext":
                r = ti.set_next_entry(s, op[2])
                return None if r is None else [r[1], r[2], self.E(r[3])]
            ti.set_update(s, self.set_arg(op[2]))
            return None
        return super().step(op)

    def step5(self, op):
        name = op[0]
        ss = self.ss
        s = ss[op[1]]
        if name in ("s5_or", "s5_and", "s5_sub", "s5_xor"):
            r = getattr(s, "__%s__" % name[3:])(self.set_arg(op[2]))
            if r is NotImplemented:
                return "NI"
            ss[2] = r
            return None
        if name in ("s5_ior", "s5_iand", "s5_isub", "s5_ixor"):
            r = getattr(s, "__%s__" % name[3:])(self.set_arg(op[2]))
            if r is NotImplemented:
                return "NI"
            assert r is s
            return "self"
        if name == "s5_cmp":
            r = getattr(s, "__%s__" % op[3])(self.set_arg(op[2]))
            return "NI" if r is NotImplemented else r
        if name == "s5_repr":
            return repr(s)
        if name == "s5_sizeof":
            return s.__sizeof__()
        if name == "s5_reduce":
            r = s.__reduce__()
            assert len(r) == 3 and len(r[1]) == 1
            return [r[0].__name__, [self.Es(a) for a in r[1]],
                    None if r[2] is None else "state"]
        if name == "s5_add":
            # set_add_entry takes its own reference: +1 when the key is stored, 0 when the set
            # already holds an equal key.
            x = self.pool[op[2]]
            assert sys._is_immortal(x) == op[3]
            if op[3]:
                s.add(x)
                return None
            r0 = sys.getrefcount(x)
            s.add(x)
            return sys.getrefcount(x) - r0
        if name == "s5_fadd":
            return self.fadd(op[2], op[3])
        args = [self.set_arg(a) for a in op[2]]
        kw = {"x": 1} if op[3] else {}
        if name == "s5_fnew":
            r = frozenset(*args, **kw)
            ss[2] = r
            if len(args) == 1 and r is args[0]:
                return "same"
            return gc.is_tracked(r)
        if name == "s5_snew":
            ss[2] = set(*args, **kw)
            return None
        if name == "s5_init":
            s.__init__(*args, **kw)
            return None
        raise ValueError(name)


    def fadd(self, keys, gt):
        p = API.PyFrozenSet_New(None)
        out = []
        try:
            for u in keys:
                x = self.pool[u]
                assert gc.is_tracked(x) == (u in gt), u
                r = common.py_result(lambda: (API.PySet_Add(p, x), None)[1])
                out.append([r, gc.is_tracked(ctypes.cast(p, ctypes.py_object).value)])
        finally:
            f = ctypes.cast(p, ctypes.py_object).value
            API.Py_DecRef(p)
        assert type(f) is frozenset
        self.ss[2] = f
        return out


def run_python(case):
    r = Runner5(case)
    out = []
    for op in case["ops"]:
        res = r.run_op(op)
        out.append([res, r.digest()])
    return {"ok": out}


if __name__ == "__main__":
    common.main(gen_case, run_python, default_cases=2000)
