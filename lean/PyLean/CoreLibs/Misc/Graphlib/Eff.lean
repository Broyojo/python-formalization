import PyLean.CoreLibs.Functools.Eff

/-!
`TopologicalSorter` of `Lib/graphlib.py` (CPython 3.15.2) on arbitrary objects as nodes.

A node is an identity (`Ref`). A dict or a set of nodes is a keyed store: its keys in insertion order, and a lookup that the
world decides. A lookup runs the `__hash__` of the node and then the `__eq__` of keys. Both are any function of the state
`σ`: they raise any exception, or the lookup finds one of the keys or none, and twice the same lookup can have two answers.
For an unhashable node the hash raises `TypeError`. `repr(node)` is any function of the state too. `del d[k]`, `d[k] = v` and `s.add(k)`
are one lookup each.

Scope: `__hash__`, `__eq__` and `__repr__` of nodes do not use the sorter that calls them, so no dict changes during a lookup
or an iteration; the methods that `static_order` and `prepare` call on `self` are not overridden (`add`, called by `__init__`,
may be); `assert` statements run (no `-O`); memory and the stack are not exhausted.
-/

namespace PyLean.CoreLibs.Misc.Graphlib.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref)

/-- What is raised. -/
inductive Exc where
  /-- An exception with its class and text: of user code, or of a `raise` with a text. -/
  | py (e : PyExc)
  /-- `KeyError(node)`, of a subscript or a `del`. -/
  | keyError (node : Ref)
  /-- `CycleError('nodes are in a cycle', cycle)`: `args[1]` is that list. -/
  | cycleError (cycle : List Ref)
  /-- The steps given to a loop of the model are used up; never an outcome of Python. -/
  | fuel
  deriving DecidableEq

/-- Python code over a state: its result or exception, and the state it leaves in both cases. -/
def XM (τ α : Type) := τ → Except Exc α × τ

section
variable {σ τ α β : Type}

instance : Monad (XM τ) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s =>
    match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s

def raise (e : Exc) : XM τ α := fun s => (.error e, s)
def valueError (t : String) : XM τ α := raise (.py (.valueError t))

/-- What `__hash__`, `__eq__` and `__repr__` of nodes do. -/
structure World (σ : Type) where
  hash : Ref → σ → Py Unit × σ
  /-- After the hash: the position of the key of a dict or set, with these keys, that a lookup of `node` finds. -/
  find : (keys : List Ref) → (node : Ref) → σ → Py (Option (Fin keys.length)) × σ
  repr : Ref → σ → Py String × σ
  /-- `%T` of the node, its type's name with the module. -/
  typeName : Ref → String

inductive Box where
  | dict
  | set
  deriving DecidableEq

/-- `dict_unhashable_type` and `set_unhashable_type`, Objects/dictobject.c:2441-2460 and Objects/setobject.c:345-359: a
`TypeError` of `__hash__`, not one of a subclass, gets a new text. -/
def unhashable (c : Box) (type : String) : PyExc → PyExc
  | .typeError m => .typeError (match c with
    | .dict => s!"cannot use '{type}' as a dict key ({m})"
    | .set => s!"cannot use '{type}' as a set element ({m})")
  | e => e

/-- A lookup of `node` in a dict or set with these keys. -/
def World.lookup (W : World σ) (c : Box) (keys : List Ref) (node : Ref) : σ → Py (Option (Fin keys.length)) × σ := fun s =>
  match W.hash node s with
  | (.error e, s) => (.error (unhashable c (W.typeName node) e), s)
  | (.ok _, s) => W.find keys node s

/-- A call of user code. -/
def user (m : σ → Py α × σ) : XM σ α := fun s =>
  match m s with
  | (.error e, s) => (.error (.py e), s)
  | (.ok a, s) => (.ok a, s)

def look (W : World σ) (c : Box) (keys : List Ref) (node : Ref) : XM σ (Option Nat) := do
  let r ← user (W.lookup c keys node)
  pure (r.map (·.val))

/-- `d[node]` and `del d[node]`: the position, or `KeyError`. -/
def lookKey (W : World σ) (keys : List Ref) (node : Ref) : XM σ Nat := do
  match ← look W .dict keys node with
  | some i => pure i
  | none => raise (.keyError node)

/-! ### The sorter -/

/-- `_NodeInfo`, Lib/graphlib.py:9-23. -/
structure Info where
  node : Ref
  npredecessors : Int
  successors : List Ref
  deriving DecidableEq

/-- `_NodeInfo(node)`, Lib/graphlib.py:12-23. -/
def Info.new (node : Ref) : Info := ⟨node, 0, []⟩

/-- `_node2info`: keys and values in insertion order. -/
abbrev N2I := List (Ref × Info)

def keysOf (m : N2I) : List Ref := m.map (·.1)
def infoAt (m : N2I) (i : Nat) : Info := ((m[i]?).map (·.2)).getD (Info.new 0)
/-- Assignments to attributes of the `_NodeInfo` in position `i`. -/
def onInfo (m : N2I) (i : Nat) (f : Info → Info) : N2I := m.modify i fun e => (e.1, f e.2)

/-- The attributes of a `TopologicalSorter`, Lib/graphlib.py:44-48. -/
structure Sorter where
  node2info : N2I
  ready : Option (List Ref)
  npassedout : Nat
  nfinished : Nat
  deriving DecidableEq

/-- Lib/graphlib.py:45-48. -/
def Sorter.new : Sorter := ⟨[], none, 0, 0⟩

/-- The program of a method: the sorter is part of the state. -/
abbrev SM (σ α : Type) := XM (Sorter × σ) α

def get : SM σ Sorter := fun s => (.ok s.1, s)
def upd (f : Sorter → Sorter) : SM σ Unit := fun s => (.ok (), (f s.1, s.2))
/-- Code that does not touch the sorter. -/
def out (m : XM σ α) : SM σ α := fun s => ((m s.2).1, (s.1, (m s.2).2))

def updInfo (i : Nat) (f : Info → Info) : SM σ Unit := upd fun S => { S with node2info := onInfo S.node2info i f }

/-- `for x in xs: body(x)`. -/
def each (body : α → XM τ Unit) : List α → XM τ Unit
  | [] => pure ()
  | x :: xs => do body x; each body xs

/-- `TopologicalSorter._get_nodeinfo`, Lib/graphlib.py:54-57. The result is the position of the `_NodeInfo`. The assignment is a
second lookup: when it finds a key, that key stays, with the new `_NodeInfo`. -/
def getNodeinfo (W : World σ) (node : Ref) : SM σ Nat := do
  let S ← get
  match ← out (look W .dict (keysOf S.node2info) node) with
  | some i => pure i
  | none =>
    match ← out (look W .dict (keysOf S.node2info) node) with
    | some i => do updInfo i fun _ => Info.new node; pure i
    | none => do
      upd fun S => { S with node2info := S.node2info ++ [(node, Info.new node)] }
      pure S.node2info.length

/-- `TopologicalSorter.add`, Lib/graphlib.py:59-84. -/
def addE (W : World σ) (node : Ref) (predecessors : List Ref) : SM σ Unit := do
  let S ← get
  if S.ready.isSome then valueError "Nodes cannot be added after a call to prepare()"
  else do
    let nodeinfo ← getNodeinfo W node
    updInfo nodeinfo fun i => { i with npredecessors := i.npredecessors + predecessors.length }
    each (fun pred => do
      let predInfo ← getNodeinfo W pred
      updInfo predInfo fun i => { i with successors := i.successors ++ [node] }) predecessors

/-- What `__init__` does with its argument and with `self.add`. All of it is user code that can have the new sorter in its
hands, so it works on the whole state. -/
structure InitWorld (σ : Type) where
  /-- `iter(graph.items())`. -/
  items : SM σ Unit
  /-- The iterator's `__next__`; `none` is its end. -/
  next : SM σ (Option Ref)
  /-- `node, predecessors = item`. -/
  unpack : Ref → SM σ (Ref × Ref)
  /-- `self.add`; `none` is the method of `TopologicalSorter`, bound to `self`. -/
  getAdd : SM σ (Option Ref)
  /-- `*predecessors`. -/
  star : Ref → SM σ (List Ref)
  /-- A call of another `add` that a subclass or an instance has. -/
  callAdd : Ref → Ref → List Ref → SM σ Unit

/-- The loop of `__init__`, Lib/graphlib.py:51-52. -/
def initLoop (W : World σ) (I : InitWorld σ) : Nat → SM σ Unit
  | 0 => raise .fuel
  | fuel + 1 => do
    match ← I.next with
    | none => pure ()
    | some item => do
      let (node, predecessors) ← I.unpack item
      let add ← I.getAdd
      let preds ← I.star predecessors
      match add with
      | none => addE W node preds
      | some f => I.callAdd f node preds
      initLoop W I fuel

/-- `TopologicalSorter.__init__`, Lib/graphlib.py:44-52; `isNone`: `graph is None`. -/
def initE (W : World σ) (I : InitWorld σ) (fuel : Nat) (isNone : Bool) : SM σ Unit := do
  upd fun _ => Sorter.new
  if isNone then pure ()
  else do
    I.items
    initLoop W I fuel

/-- `prepare() must be called first`, Lib/graphlib.py:123, :149 and :168. -/
def notPrepared : Exc := .py (.valueError "prepare() must be called first")

/-- `TopologicalSorter.get_ready`, Lib/graphlib.py:112-136. -/
def getReadyE (W : World σ) : SM σ (List Ref) := do
  let S ← get
  match S.ready with
  | none => raise notPrepared
  | some result => do
    each (fun node => do
      let i ← out (lookKey W (keysOf S.node2info) node)
      updInfo i fun i => { i with npredecessors := -1 }) result
    upd fun S => { S with ready := some [], npassedout := S.npassedout + result.length }
    pure result

/-- `TopologicalSorter.is_active`, Lib/graphlib.py:138-150. -/
def isActiveE : SM σ Bool := do
  let S ← get
  match S.ready with
  | none => raise notPrepared
  | some ready => pure (decide (S.nfinished < S.npassedout) || !ready.isEmpty)

/-- The body of the loop of `done`, Lib/graphlib.py:172-200. -/
def doneOne (W : World σ) (node : Ref) : SM σ Unit := do
  let S ← get
  match ← out (look W .dict (keysOf S.node2info) node) with
  | none => do
    let r ← out (user (W.repr node))
    valueError s!"node {r} was not added using add()"
  | some i =>
    let nodeinfo := infoAt S.node2info i
    let stat := nodeinfo.npredecessors
    if stat ≠ -1 then
      if stat ≥ 0 then do
        let r ← out (user (W.repr node))
        valueError s!"node {r} was not passed out (still not ready)"
      else if stat = -2 then do
        let r ← out (user (W.repr node))
        valueError s!"node {r} was already marked done"
      else do
        let r ← out (user (W.repr node))
        raise (.py (.assertionError s!"node {r}: unknown status {stat}"))
    else do
      updInfo i fun i => { i with npredecessors := -2 }
      each (fun successor => do
        let j ← out (lookKey W (keysOf S.node2info) successor)
        updInfo j fun i => { i with npredecessors := i.npredecessors - 1 }
        let S ← get
        if (infoAt S.node2info j).npredecessors = 0 then
          upd fun S => { S with ready := S.ready.map (· ++ [successor]) }
        else pure ()) nodeinfo.successors
      upd fun S => { S with nfinished := S.nfinished + 1 }

/-- `TopologicalSorter.done`, Lib/graphlib.py:155-200. -/
def doneE (W : World σ) (nodes : List Ref) : SM σ Unit := do
  let S ← get
  match S.ready with
  | none => raise notPrepared
  | some _ => each (doneOne W) nodes

/-! ### `_find_cycle` -/

/-- `seen`, and `node2stacki` with its keys in insertion order. -/
structure Acc where
  seen : List Ref
  stacki : List (Ref × Nat)
  deriving DecidableEq

/-- The keys of `node2stacki`. -/
def Acc.nodes (a : Acc) : List Ref := a.stacki.map (·.1)

/-- `stack` and `itstack` zipped, the top first: a node, and the successors that its iterator has not given yet. -/
abbrev Frames := List (Ref × List Ref)

/-- `stack`. -/
def stackOf (fr : Frames) : List Ref := (fr.map (·.1)).reverse

/-- `node2stacki[node] = v`, for the lookup's result. -/
def setAt (d : List (Ref × Nat)) (node : Ref) (v : Nat) : Option Nat → List (Ref × Nat)
  | some i => d.modify i fun e => (e.1, v)
  | none => d ++ [(node, v)]

def valAt (d : List (Ref × Nat)) (i : Nat) : Nat := ((d[i]?).map (·.2)).getD 0

/-- The inner loop `while stack:`, Lib/graphlib.py:227-239: go on with the next successor of the topmost node that has one
(`go`), or leave the loop with an empty stack. -/
def backtrack (W : World σ) (go : Ref → Frames → Acc → XM σ (List Ref ⊕ Acc)) : Frames → Acc → XM σ (List Ref ⊕ Acc)
  | [], a => pure (.inr a)
  | (x, node :: rest) :: fr, a => go node ((x, rest) :: fr) a
  | (x, []) :: fr, a => do
    let i ← lookKey W a.nodes x
    backtrack W go fr { a with stacki := a.stacki.eraseIdx i }

/-- The loop `while True:`, Lib/graphlib.py:214-239. The result is the cycle, or `seen` and `node2stacki` at its end. -/
def walk (W : World σ) (m : N2I) : Nat → Ref → Frames → Acc → XM σ (List Ref ⊕ Acc)
  | 0, _, _, _ => raise .fuel
  | fuel + 1, node, fr, a => do
    if (← look W .set a.seen node).isSome then
      if (← look W .dict a.nodes node).isSome then do
        let i ← lookKey W a.nodes node
        pure (.inl ((stackOf fr).drop (valAt a.stacki i) ++ [node]))
      else backtrack W (walk W m fuel) fr a
    else do
      let added ← look W .set a.seen node
      let seen := if added.isSome then a.seen else a.seen ++ [node]
      let i ← lookKey W (keysOf m) node
      let at? ← look W .dict a.nodes node
      backtrack W (walk W m fuel) ((node, (infoAt m i).successors) :: fr)
        { seen, stacki := setAt a.stacki node (stackOf fr).length at? }

/-- The loop `for node in n2i:`, Lib/graphlib.py:210-239. -/
def forNodes (W : World σ) (m : N2I) (fuel : Nat) : List Ref → Acc → XM σ (Option (List Ref))
  | [], _ => pure none
  | node :: rest, a => do
    if (← look W .set a.seen node).isSome then forNodes W m fuel rest a
    else
      match ← walk W m fuel node [] a with
      | .inl cycle => pure (some cycle)
      | .inr a => forNodes W m fuel rest a

/-- `TopologicalSorter._find_cycle`, Lib/graphlib.py:203-240. -/
def findCycleE (W : World σ) (fuel : Nat) (m : N2I) : XM σ (Option (List Ref)) := forNodes W m fuel (keysOf m) ⟨[], []⟩

/-- `if self._ready_nodes is None: self._ready_nodes = [...]`, Lib/graphlib.py:100-103. -/
def firstReady (S : Sorter) : Sorter :=
  if S.ready.isNone then
    { S with ready := some (S.node2info.filterMap fun e => if e.2.npredecessors = 0 then some e.2.node else none) }
  else S

/-- `TopologicalSorter.prepare`, Lib/graphlib.py:86-110. -/
def prepareE (W : World σ) (fuel : Nat) : SM σ Unit := do
  let S ← get
  if S.npassedout > 0 then valueError "cannot prepare() after starting sort"
  else do
    upd firstReady
    let S ← get
    let cycle ← out (findCycleE W fuel S.node2info)
    match cycle with
    | some (x :: c) => raise (.cycleError (x :: c))
    | _ => pure ()

/-! ### `static_order` -/

/-- The generator that `static_order()` returns: not started, suspended in `yield from node_group` with these nodes of the
group still to come, or finished. -/
inductive Gen where
  | start
  | group (rest node_group : List Ref)
  | finished
  deriving DecidableEq

/-- An exception that leaves a generator: `StopIteration` becomes `RuntimeError`, `stopiteration_error`, Python/intrinsics.c:140-182. -/
def genExc : Exc → Exc
  | .py e => .py (Functools.genExc e)
  | e => e

/-- The loop `while self.is_active():`, Lib/graphlib.py:252-255, to the next `yield` or the end. -/
def staticLoop (W : World σ) : Nat → SM σ (Option Ref × Gen)
  | 0 => raise .fuel
  | fuel + 1 => do
    if ← isActiveE then
      match ← getReadyE W with
      | x :: rest => pure (some x, .group rest (x :: rest))
      | [] => do doneE W []; staticLoop W fuel
    else pure (none, .finished)

/-- What a resumed generator runs. -/
def staticBody (W : World σ) (fuel : Nat) : Gen → SM σ (Option Ref × Gen)
  | .finished => pure (none, .finished)
  | .group (x :: rest) g => pure (some x, .group rest g)
  | .group [] g => do doneE W g; staticLoop W fuel
  | .start => do prepareE W fuel; staticLoop W fuel

/-- `next()` on the generator of `static_order`, Lib/graphlib.py:242-255: a node, `none` for `StopIteration`, or an
exception; the generator after it; the state after it. -/
def staticNext (W : World σ) (fuel : Nat) (g : Gen) (s : Sorter × σ) : Except Exc (Option Ref) × Gen × (Sorter × σ) :=
  match staticBody W fuel g s with
  | (.ok (r, g), s) => (.ok r, g, s)
  | (.error e, s) => (.error (genExc e), .finished, s)

/-- `close()` on it: `GeneratorExit` at the `yield`, where nothing catches it. -/
def staticClose (_ : Gen) (s : Sorter × σ) : Except Exc Unit × Gen × (Sorter × σ) := (.ok (), .finished, s)

end

end PyLean.CoreLibs.Misc.Graphlib.Eff
