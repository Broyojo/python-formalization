"""Lib/graphlib.py on nodes and graphs whose special methods are scripted, for the misc area of corelibs_diff.py (`"k": "eff"`).

The model is lean/PyLean/CoreLibs/Misc/Graphlib/Eff.lean, run by EffTape.lean. Each call of `__hash__`, `__eq__`, `__repr__`
and of the methods of the graph writes a line to a log and takes its outcome from a tape: normal (1), "no" (0), or an
exception. The nodes 2v and 2v + 1 are two objects with the hash v."""

import graphlib

ERR = {"ValueError": ValueError, "TypeError": TypeError, "KeyError": KeyError, "RuntimeError": RuntimeError,
       "StopIteration": StopIteration}


class Hang(Exception):
    pass


class State:
    def __init__(self, tape):
        self.tape, self.log, self.nodes, self.active = list(tape), [], {}, 0

    def call(self, line):
        self.log.append(line)
        x = self.tape.pop(0) if self.tape else 1
        if isinstance(x, list):
            raise ERR[x[0]](*x[1:] if x[0] != "StopIteration" else ())
        return x == 1

    def node(self, r):
        if r not in self.nodes:
            self.nodes[r] = Node(self, r)
        return self.nodes[r]


class Node:
    def __init__(self, st, r):
        self.st, self.r = st, r

    def __hash__(self):
        self.st.call(f"hash {self.r}")
        return self.r // 2

    def __eq__(self, other):
        return self.st.call(f"eq {self.r} {other.r}")

    def __repr__(self):
        self.st.call(f"repr {self.r}")
        return f"<{self.r}>"


class Seq:
    """What `node, predecessors = item` and `*predecessors` iterate over."""

    def __init__(self, st, line, xs):
        self.st, self.line, self.xs = st, line, xs

    def __iter__(self):
        self.st.call(self.line)
        return iter(self.xs)


class Graph:
    def __init__(self, st, pairs):
        self.st, self.pairs, self.pos = st, pairs, 0

    def items(self):
        self.st.call("items")
        return self

    def __iter__(self):
        return self

    def __next__(self):
        self.st.call("next")
        if self.pos == len(self.pairs):
            raise StopIteration
        i, (n, preds) = self.pos, self.pairs[self.pos]
        self.pos += 1
        st = self.st
        return Seq(st, f"unpack {i}", [st.node(n), Seq(st, f"star {i}", [st.node(p) for p in preds])])


class Sorter(graphlib.TopologicalSorter):
    def is_active(self):
        self.st.active += 1
        if self.st.active > 2000:
            raise Hang
        return super().is_active()


class Sub(Sorter):
    @property
    def add(self):
        base = super().add
        if self.st.call("getadd"):
            return base

        def add(node, *predecessors):
            if self.st.call(f"call {node.r}"):
                base(node, *predecessors)
        return add


def gen_odd(rng):
    a, c = rng.sample([0, 2, 4, 6], 2)
    if rng.random() < 0.5:
        # an old generator on a sorter that was initialized again, with more nodes passed out: the loop never ends
        ops = [["init", [[a, []]]], ["gen"], ["next"], ["init", [[a, []], [c, []]]], ["prepare"], ["get_ready"], ["next"],
               ["next"]]
        tape = []
    else:
        # two keys with equal hashes, the second then taken for the first, which is done: a status below -2
        ops = [["add", a, []], ["add", a + 1, [c] * rng.randrange(1, 3)], ["prepare"], ["get_ready"], ["done", [a]],
               ["done", [c]], ["done", [a]]]
        tape = [1, 1, 1, 0, 1, 0]
    return {"fn": "misc.graphlib", "k": "eff", "sub": False, "ops": ops, "tape": tape}


def gen(rng):
    if rng.random() < 0.02:
        return gen_odd(rng)
    n = rng.choice([1, 2, 3, 4, 5, 6])
    # with an `__eq__` that says no, few objects: the order in a set of several equal hashes depends on its table
    no = 0.15 if n < 5 and rng.random() < 0.4 else 0
    twins = rng.random() < 0.5
    nodes = [2 * v + (rng.randrange(2) if twins else 0) for v in range(n)]
    if twins and n < 5:
        nodes += [2 * rng.randrange(n) + 1]
    dag = rng.random() < 0.6

    def edge():
        i = rng.randrange(len(nodes))
        ps = rng.choices(nodes[:i] if dag else nodes, k=rng.choice([0, 0, 1, 1, 2, 3])) if i or not dag else []
        return [nodes[i], ps]

    exc = rng.choice([0, 0.02, 0.05, 0.2])

    def outcome():
        x = rng.random()
        if x < exc:
            return [rng.choice(list(ERR)), rng.choice(["e1", "e2"])]
        return 0 if x < exc + no else 1

    ops = [["init", None if rng.random() < 0.3 else [edge() for _ in range(rng.randrange(5))]]]
    ops += [["add", *edge()] for _ in range(rng.randrange(6))]
    style = rng.choice(["static", "drive", "chaos", "chaos"])
    if rng.random() < 0.3:
        ops.append(["find"])
    if style == "static":
        ops.append(["gen"])
        ops += [["next"]] * rng.randrange(1, len(nodes) + 3)
        if rng.random() < 0.3:
            ops.insert(rng.randrange(1, len(ops) + 1), ["close"])
        if rng.random() < 0.3:
            ops.insert(rng.randrange(1, len(ops) + 1), rng.choice([["get_ready"], ["done_last"], ["prepare"], ["gen"]]))
    elif style == "drive":
        ops.append(["prepare"])
        for _ in range(len(nodes) + 1):
            ops += [["get_ready"], ["done_last"]]
    else:
        for _ in range(rng.randrange(1, 14)):
            ops.append(rng.choice([["prepare"], ["get_ready"], ["get_ready"], ["done_last"], ["gen"], ["next"], ["next"],
                                   ["close"], ["find"], ["info", rng.choice(nodes)], ["add", *edge()],
                                   ["done", rng.choices(nodes + [98], k=rng.randrange(4))], ["init", [edge()]]]))
    return {"fn": "misc.graphlib", "k": "eff", "sub": rng.random() < 0.3, "ops": ops,
            "tape": [outcome() for _ in range(rng.choice([0, 10, 60, 200]))]}


def run(case):
    st = State(case["tape"])
    cls = Sub if case["sub"] else Sorter
    ts = cls.__new__(cls)
    ts.st = st
    ts._node2info, ts._ready_nodes, ts._npassedout, ts._nfinished = {}, None, 0, 0
    static, last, out = iter(()), (), []

    def refs(xs):
        return [x.r for x in xs]

    def outcome(thunk, enc=lambda x: x):
        st.active = 0
        try:
            return ["ok", enc(thunk())]
        except Hang:
            return ["fuel"]
        except graphlib.CycleError as e:
            assert e.args[0] == "nodes are in a cycle" and len(e.args) == 2
            return ["cycle", refs(e.args[1])]
        except Exception as e:
            if isinstance(e, KeyError) and isinstance(e.args[0], Node):
                return ["key", e.args[0].r]
            return ["exc", type(e).__name__, str(e.args[0]) if e.args else ""]

    def step(op):
        nonlocal static, last
        name = op[0]
        if name == "init":
            g = None if op[1] is None else Graph(st, op[1])
            return outcome(lambda: ts.__init__(g))
        if name == "info":
            def index():
                i = ts._get_nodeinfo(st.node(op[1]))
                return [x is i for x in ts._node2info.values()].index(True)
            return outcome(index)
        if name == "add":
            return outcome(lambda: graphlib.TopologicalSorter.add(ts, st.node(op[1]), *map(st.node, op[2])))
        if name == "prepare":
            return outcome(ts.prepare)
        if name == "find":
            return outcome(ts._find_cycle, lambda c: None if c is None else refs(c))
        if name == "get_ready":
            def ready():
                nonlocal last
                last = ts.get_ready()
                assert type(last) is tuple
                return last
            return outcome(ready, refs)
        if name == "done":
            return outcome(lambda: ts.done(*map(st.node, op[1])))
        if name == "done_last":
            return outcome(lambda: ts.done(*last))
        if name == "gen":
            static = ts.static_order()
            return None
        if name == "next":
            return outcome(lambda: next(static, None), lambda x: None if x is None else x.r)
        if hasattr(static, "close"):
            static.close()
        return ["ok", None]

    for op in case["ops"]:
        r = step(op)
        out.append([r, [[[k.r, i.node.r, i.npredecessors, refs(i.successors)] for k, i in ts._node2info.items()],
                        None if ts._ready_nodes is None else refs(ts._ready_nodes), ts._npassedout, ts._nfinished]])
    return {"ok": [out, st.log]}
