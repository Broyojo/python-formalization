import PyLean.TextLibs.Tb.FormatSpec

/-!
Bodies of `WeakSet`, Lib/_weakrefset.py, in the world of `Tb/World.lean`. The set `self.data`, the references and what they give are steps, so an item
can die between any two steps: a reference then gives None. A generator expression that is given to a call is an object, made by a step from the iterator
of `other`; its body is `refsGen`, `refsRemGen`, `inGen` or `unionGen`, for any way `yld` in which the values are taken.
-/

namespace PyLean.TextLibs.Ws

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

section
variable {U O : Type} (W : World U O)

def dat (x : O) : M U O := W.attr "data" x
def void (m : M U O) : M U Unit := do let _ ← m
/-- `__init__`, :12-22. The step `_remove(selfref=_)` makes the function of :15-18. -/
def init (x : O) (data : Opt O) : M U Unit := do
  W.setattr "data" x (← W.call "set()" [])
  W.setattr "_remove" x (← W.call "_remove(selfref=_)" [← W.call "ref(_)" [x]])
  let d := data.getD W.none
  if W.isNone d = true then pure () else void (W.call "_.update(_)" [x, d])
/-- `_remove(item, selfref)`, :15-18 -/
def remover (item ref : O) : M U Unit := do
  let x ← W.call "_()" [ref]
  if W.isNone x = true then pure () else void (W.call "_.discard(_)" [← dat W x, item])
/-- `__iter__`, :24-30 -/
def iter (n : Nat) (yld : O → M U Unit) (x : O) : M U Unit := do
  let it ← W.call "iter(_)" [← W.call "_.copy()" [← dat W x]]
  forX W (fun _ r => do
    let i ← W.call "_()" [r]
    if W.isNone i = true then pure () else yld i) it n ()
def len (x : O) : M U Int := do W.num "len(_)" [← dat W x]
/-- `__contains__`, :35-40 -/
def contains (x i : O) : M U Bool := do
  let r ← tryX (do return some (← W.call "ref(_)" [i])) fun e => if W.isExc "TypeError" e = true then some (pure none) else none
  match r with
  | none => return false
  | some r => W.test "_ in _" [r, ← dat W x]
/-- `__reduce__`, :42-43 -/
def reduce (x : O) : M U O := do
  let c ← W.attr "__class__" x
  let l ← W.call "list(_)" [x]
  return W.tup [c, W.tup [l], ← W.call "_.__getstate__()" [x]]
/-- `add`, :45-46 -/
def add (x i : O) : M U Unit := do
  let d ← dat W x
  void (W.call "_.add(_)" [d, ← W.call "ref(_, _)" [i, ← W.attr "_remove" x]])
def clear (x : O) : M U Unit := do void (W.call "_.clear()" [← dat W x])
def copy (x : O) : M U O := W.call "_.__class__(_)" [x, x]
/-- `pop`, :54-62 -/
def pop (n : Nat) (x : O) : M U O :=
  whileX (fun (_ : Unit) => do
    let r ← tryX (do W.call "_.pop()" [← dat W x]) fun e => if W.isExc "KeyError" e = true then some (raise (.named "KeyError" "'pop from empty WeakSet'")) else none
    let i ← W.call "_()" [r]
    return if W.isNone i = true then .inl () else .inr i) n ()
/-- `remove`, :64-65, and `discard`, :67-68 -/
def drop (method : String) (x i : O) : M U Unit := do
  let d ← dat W x
  void (W.call method [d, ← W.call "ref(_)" [i]])
/-- `update`, :70-72 -/
def update (n : Nat) (x o : O) : M U Unit := do
  let it ← W.call "iter(_)" [o]
  forX W (fun _ e => void (W.call "_.add(_)" [x, e])) it n ()
def ior (x o : O) : M U O := do let _ ← W.call "_.update(_)" [x, o]; return x
/-- `difference`, :78-81, and `symmetric_difference`, :122-125 -/
def viaCopy (method : String) (x o : O) : M U O := do
  let c ← W.call "_.copy()" [x]
  let _ ← W.call method [c, o]
  return c
/-- `difference_update`, :84-85, `intersection_update`, :97-98, `symmetric_difference_update`, :128-129 -/
def viaOp (method : String) (x o : O) : M U Unit := void (W.call method [x, o])
/-- `self.data.method(ref(item) for item in o)` -/
def withRefs (method gen : String) (more : List O) (x o : O) : M U O := do
  let d ← dat W x
  let it ← W.call "iter(_)" [o]
  W.call method [d, ← W.call gen (it :: more)]
def genRefs : String := "(ref(item) for item in _)"
def genRem : String := "(ref(item, self._remove) for item in _), self"
/-- `__isub__`, :86-91, and `__ixor__`, :130-135 -/
def orClear (method gen : String) (self : Bool) (x o : O) : M U O := do
  let _ ← if W.same x o = true then (do W.call "_.clear()" [← dat W x]) else withRefs W method gen (if self = true then [x] else []) x o
  return x
/-- `intersection`, :93-94 -/
def inter (x o : O) : M U O := do
  let it ← W.call "iter(_)" [o]
  W.call "_.__class__(_)" [x, ← W.call "(item for item in _ if item in self), self" [it, x]]
/-- `__iand__`, :99-101 -/
def iand (x o : O) : M U O := do let _ ← withRefs W "_.intersection_update(_)" genRefs [] x o; return x
/-- `__lt__`, :107-108, and `__gt__`, :114-115 -/
def order (op : String) (x o : O) : M U O := do
  let d ← dat W x
  W.call op [d, ← W.call "set(_)" [← W.call "map(ref, _)" [o]]]
/-- `__eq__`, :117-120 -/
def eq (x o : O) : M U O := do
  let t ← W.test "isinstance(_, _.__class__)" [o, x]
  if t = false then return W.notImplemented else order W "_ == _" x o
def union (x o : O) : M U O := do W.call "_.__class__(_)" [x, ← W.call "(e for s in (self, other) for e in s), self, other" [x, o]]
def isdisjoint (x o : O) : M U Bool := do
  let k ← W.num "len(_)" [← W.call "_.intersection(_)" [x, o]]
  return k = 0
def repr (x : O) : M U O := do W.call "repr(_)" [← dat W x]

/-! ### The generator expressions -/

/-- `(ref(item) for item in other)` -/
def refsGen (n : Nat) (yld : O → M U Unit) (it : O) : M U Unit := forX W (fun _ i => do yld (← W.call "ref(_)" [i])) it n ()
/-- `(ref(item, self._remove) for item in other)` -/
def refsRemGen (n : Nat) (yld : O → M U Unit) (x it : O) : M U Unit := forX W (fun _ i => do yld (← W.call "ref(_, _)" [i, ← W.attr "_remove" x])) it n ()
/-- `(item for item in other if item in self)` -/
def inGen (n : Nat) (yld : O → M U Unit) (x it : O) : M U Unit := forX W (fun _ i => do
  let t ← W.test "_ in _" [i, x]
  if t = true then yld i else pure ()) it n ()
/-- `(e for s in (self, other) for e in s)` -/
def unionGen (n : Nat) (yld : O → M U Unit) (x o : O) : M U Unit := eachX (fun _ s => do
  let it ← W.call "iter(_)" [s]
  forX W (fun _ e => yld e) it n ()) [x, o] ()
end
end PyLean.TextLibs.Ws
