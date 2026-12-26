import PyLean.Registry
import PyLean.CoreLibs.Misc.Graphlib.EffWrong

/-! Registry entries of `Eff.lean`: `TopologicalSorter` on arbitrary objects as nodes. For each statement `EffWrong.lean`
proves that only the mirror satisfies it, and refutes wrong functions. -/

namespace PyLean.CoreLibs.Misc

open PyLean.Registry

def graphlibEffScope : String :=
  "Nodes are arbitrary objects: the __hash__, __eq__ and __repr__ run for a node are any functions of the state, so they raise anything and may answer differently each time. They do not use the sorter that calls them. A dict or set is its keys in insertion order with one lookup per operation."

def graphlibEffEntries : List Entry := [
  { id := "misc-graphlib-nodeinfo-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter._get_nodeinfo", "_NodeInfo.__init__"]
    statement := "_get_nodeinfo(node) looks node up once: when it is found the result is its own _NodeInfo and nothing changes. Otherwise a new _NodeInfo with this node, 0 predecessors and no successors is stored by a second lookup, as the last item of _node2info, and is the result. When the second lookup does find a key, that key stays, with the new _NodeInfo. An exception of a lookup is the outcome with nothing stored; a TypeError of __hash__ reads \"cannot use 'T' as a dict key (...)\"."
    source := "Lib/graphlib.py:54-57, 12-23; Objects/dictobject.c:2441-2460", status := .proven
    prop := ``Graphlib.Eff.NodeinfoBody, thm := some ``Graphlib.Eff.nodeinfoBody_proven, notes := graphlibEffScope },
  { id := "misc-graphlib-add-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.add"]
    statement := "add(node, *preds) after prepare() is the ValueError 'Nodes cannot be added after a call to prepare()' with nothing changed. Otherwise _get_nodeinfo(node), npredecessors plus len(preds) at once, then for each predecessor in order _get_nodeinfo(pred) and node appended to its successors, a predecessor given twice twice; so new nodes come last, node before its predecessors. Nothing else changes. An exception of a lookup is the outcome and keeps what was done before it: the full count, and the earlier edges."
    source := "docstring of add; Lib/graphlib.py:59-84", status := .proven
    prop := ``Graphlib.Eff.AddBody, thm := some ``Graphlib.Eff.addBody_proven, notes := graphlibEffScope },
  { id := "misc-graphlib-init-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.__init__"]
    statement := "__init__(graph) first makes the sorter empty: no nodes, _ready_nodes None, both counters 0, whatever it held. None is done then. Otherwise graph.items() is iterated, and for each item in order it is unpacked into node and predecessors, self.add is read, *predecessors is expanded, and then that add is called, the one of a subclass if there is one. The first exception of any of these steps is the outcome, and what was added before it stays."
    source := "Lib/graphlib.py:44-52", status := .proven
    prop := ``Graphlib.Eff.InitBody, thm := some ``Graphlib.Eff.initBody_proven
    notes := graphlibEffScope ++ " The steps of __init__ on the graph and on self are user code that may use the new sorter. An endless iterator is the model's fuel." },
  { id := "misc-graphlib-get-ready-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.get_ready"]
    statement := "get_ready() before prepare() is the ValueError 'prepare() must be called first'. Otherwise the result is the ready nodes in their order; each is looked up in turn and its npredecessors becomes -1; then no node is ready and _npassedout is larger by their number; nothing else changes. When a lookup raises, or finds no key (KeyError), that is the outcome: the nodes before it are marked, the ready nodes and _npassedout are as before."
    source := "docstring of get_ready; Lib/graphlib.py:112-136", status := .proven
    prop := ``Graphlib.Eff.GetReadyBody, thm := some ``Graphlib.Eff.getReadyBody_proven, notes := graphlibEffScope },
  { id := "misc-graphlib-done-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.done"]
    statement := "done(*nodes) before prepare() is a ValueError. Otherwise the nodes are taken in order, and the first bad one is the outcome, those before it staying done: \"node N was not added using add()\", \"node N was not passed out (still not ready)\", \"node N was already marked done\", or for a status below -2 the AssertionError \"node N: unknown status S\", with N its repr(), whose exception comes first. For a good one npredecessors becomes -2, then each successor in order is looked up and has one predecessor less, a successor that has none left is appended to the ready nodes, and at the end _nfinished grows by one. An exception of a lookup of a successor keeps all that, but for _nfinished."
    source := "docstring of done; Lib/graphlib.py:155-200", status := .proven
    prop := ``Graphlib.Eff.DoneBody, thm := some ``Graphlib.Eff.doneBody_proven
    notes := graphlibEffScope ++ " assert statements run (no -O)." },
  { id := "misc-graphlib-find-cycle-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter._find_cycle"]
    statement := "The loop with two stacks of _find_cycle is a recursive depth-first search, with every lookup in its place: from the nodes in insertion order that were not seen before, through the successors of each in their order. It ends with the outcome of that search, and exactly when the search ends: the exception of the first lookup that raises (a KeyError when one finds no key); or at the first node met that is on the path, the cycle from that node on, along the path, and the node again; or None."
    source := "comment Lib/graphlib.py:260-309; Lib/graphlib.py:203-240", status := .proven
    prop := ``Graphlib.Eff.FindCycleBody, thm := some ``Graphlib.Eff.findCycleBody_proven
    notes := graphlibEffScope ++ " That it ends for nodes with a lawful __eq__ is misc-graphlib-find-cycle-total." },
  { id := "misc-graphlib-prepare-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.prepare"]
    statement := "prepare() once nodes were passed out is the ValueError 'cannot prepare() after starting sort' with nothing changed. Otherwise _ready_nodes, if it is None, becomes the list of the nodes with no predecessors in insertion order, and is kept if it is not; then _find_cycle runs. Its exception is the outcome; a cycle is CycleError('nodes are in a cycle', cycle) with that list as args[1], each time prepare() is called; else None. In all of these cases _ready_nodes stays set and the nodes and counters are as before."
    source := "docstring of prepare; Lib/graphlib.py:86-110", status := .proven
    prop := ``Graphlib.Eff.PrepareBody, thm := some ``Graphlib.Eff.prepareBody_proven, notes := graphlibEffScope },
  { id := "misc-graphlib-static-next-any", pyFile := "Lib/graphlib.py", pyFns := ["TopologicalSorter.static_order"]
    statement := "One next() on the generator of static_order(), in any state of the sorter. The first runs prepare(), nothing having run before it. While nodes of the group are left the next one is given and nothing runs. When none is left, done(*group) runs, and only then. After prepare() or done() the generator ends if is_active() is false; else get_ready() gives the next group, in its order, and its first node is given. An exception of any of them is the outcome and ends the generator, a StopIteration as RuntimeError 'generator raised StopIteration'; a generator that ended gives StopIteration and runs nothing. When no node is ready but some passed out are not done, next() never returns."
    source := "docstring of static_order; Lib/graphlib.py:242-255; Python/intrinsics.c:140-182", status := .proven
    prop := ``Graphlib.Eff.StaticNextBody, thm := some ``Graphlib.Eff.staticNextBody_proven
    notes := graphlibEffScope ++ " prepare, is_active, get_ready and done are those of the class, not overridden. close() is in the difftest only." }
]

end PyLean.CoreLibs.Misc
