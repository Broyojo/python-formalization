import PyLean.CoreLibs.Tlo.Model

/-! What the functions of _thread._local do: in each law the calls come one after the other, and the first that fails says how it ends. -/

namespace PyLean.CoreLibs.Tlo
variable {O E S : Type}

def DUMMY : String := "_thread._localdummy"
/-- The report of an exception that cannot be raised, after a call that gave this number -/
def report (W : World O E S) (what : String) (self : O) (r : Int × Mem O S) : Mem O S :=
  if r.1 < 0 then W.act (.unraisable s!"Exception ignored while {what} %R" self) r.2 else r.2
/-- The dict of this thread is taken out again; the exception that was set stays -/
def takenOut (W : World O E S) (self : O) (m : Mem O S) : Mem O S :=
  let e := W.getExc m
  W.setExc e.1 (report W "deleting thread local of" self (W.int (.delItem e.2.dicts e.2.key) e.2))
/-- The same with the weak reference -/
def takenOutBoth (W : World O E S) (self wr : O) (m : Mem O S) : Mem O S :=
  let e := W.getExc m
  let m := report W "deleting thread local of" self (W.int (.delItem e.2.dicts e.2.key) e.2)
  W.setExc e.1 (report W "discarding thread watchdog of" self (W.int (.discard m.dogs wr) m))

def dummies (W : World O E S) (m : Mem O S) : Int × Mem O S :=
  let a := W.obj (.alloc DUMMY) m
  let b := W.obj (.alloc DUMMY) { a.2 with key := a.1 }
  if m.key ≠ none then (0, m)
  else if a.1 = none then (-1, { a.2 with key := none })
  else if b.1 = none then (-1, { b.2 with key := none, sentinel := none })
  else (0, { b.2 with sentinel := b.1 })
def WatchSays (W : World O E S) (self : O) (m : Mem O S) (r : Option O × Mem O S) : Prop :=
  let a := W.obj (.weakref (some self) none) m
  match a.1 with
  | none => r = (none, a.2)
  | some x =>
    let b := W.obj (.pair x a.2.key) a.2
    match b.1 with
    | none => r = (none, b.2)
    | some x =>
      let c := W.obj (.clearLocals x) b.2
      match c.1 with
      | none => r = (none, c.2)
      | some x => r = W.obj (.weakref c.2.sentinel (some x)) c.2
def MadeSays (W : World O E S) (self : O) (m : Mem O S) (r : Option (O × O) × Mem O S) : Prop :=
  let a := dummies W m
  let b := W.obj .newDict a.2
  if a.1 < 0 then r = (none, a.2)
  else match b.1 with
    | none => r = (none, b.2)
    | some d =>
      let c := W.int (.setItem b.2.dicts b.2.key d) b.2
      if c.1 < 0 then r = (none, c.2)
      else ∃ w, WatchSays W self c.2 w ∧
        match w.1 with
        | none => r = (none, takenOut W self w.2)
        | some x =>
          let e := W.int (.add w.2.dogs x) w.2
          if e.1 < 0 then r = (none, takenOut W self e.2) else r = (some (d, x), e.2)
/-- The arguments of a type without __init__() of its own: a number below 0 for an exception, above it when there are some -/
def given (W : World O E S) (args kw : Option O) (m : Mem O S) : Int × Mem O S :=
  let ask (o : Option O) (m : Mem O S) := match o with | none => (0, m) | some o => W.int (.isTrue o) m
  let a := ask args m
  if W.hasInit then (0, m) else if a.1 ≠ 0 then a else ask kw a.2
def NewSays (W : World O E S) (type : String) (args kw : Option O) (m : Mem O S) (r : Option O × Mem O S) : Prop :=
  let g := given W args kw m
  let a := W.obj .newDict g.2
  let b := W.obj .newSet a.2
  let c := W.obj (.alloc type) b.2
  if g.1 < 0 then r = (none, g.2)
  else if 0 < g.1 then r = (none, W.act (.raise "TypeError" "Initialization arguments are not supported") g.2)
  else match a.1, b.1, c.1 with
    | none, _, _ => r = (none, a.2)
    | some _, none, _ => r = (none, b.2)
    | some _, some _, none => r = (none, c.2)
    | some d, some s, some self =>
      ∃ q, MadeSays W self ⟨c.2.key, c.2.sentinel, false, args, kw, some d, some s, c.2.rest⟩ q ∧
        r = if q.1.isSome then (some self, q.2) else (none, W.act (.decref self) q.2)
def DictSays (W : World O E S) (self : O) (m : Mem O S) (r : Option O × Mem O S) : Prop :=
  let a := dummies W m
  let b := W.find (.find a.2.dicts a.2.key) a.2
  if a.1 < 0 then r = (none, a.2)
  else if b.1.1 < 0 then r = (none, b.2)
  else if b.1.2.isSome then r = (b.1.2, b.2)
  else ∃ q, MadeSays W self b.2 q ∧
    match q.1 with
    | none => r = (none, q.2)
    | some (d, x) =>
      let i := W.int (.init self q.2.args q.2.kw) q.2
      if W.hasInit = false then r = (some d, q.2)
      else if i.1 < 0 then r = (none, takenOutBoth W self x i.2) else r = (some d, i.2)
def SetSays (W : World O E S) (self name : O) (v : Option O) (m : Mem O S) (r : Int × Mem O S) : Prop :=
  ∃ q, DictSays W self m q ∧
    match q.1 with
    | none => r = (-1, q.2)
    | some d =>
      let c := W.int (.isDict name) q.2
      if c.1 = -1 then r = (-1, c.2)
      else if c.1 = 1 then r = (-1, W.act (.error "AttributeError" "'%.100s' object attribute %R is read-only" self name) c.2)
      else r = W.int (.set self name v d) c.2
def GetSays (W : World O E S) (self name : O) (m : Mem O S) (r : Option O × Mem O S) : Prop :=
  ∃ q, DictSays W self m q ∧
    match q.1 with
    | none => r = (none, q.2)
    | some d =>
      let c := W.int (.isDict name) q.2
      let f := W.find (.find (some d) (some name)) c.2
      if c.1 = -1 then r = (none, c.2)
      else if c.1 = 1 then r = (some d, c.2)
      else if W.exact = true ∧ f.1.1 ≠ 0 then r = (f.1.2, f.2)
      else r = W.obj (.get self name d) (if W.exact then f.2 else c.2)
/-- One thing of a local object is taken out by a callback, if it is there -/
def without (W : World O E S) (self : O) (what : Option O) (c : O → Call O) (m : Mem O S) : Mem O S :=
  match what with
  | none => m
  | some d => report W "clearing thread local" self (W.int (c d) m)
def cleared (W : World O E S) (ref key wr : O) (m : Mem O S) : Mem O S :=
  let a := W.obj (.deref ref) m
  match a.1 with
  | none => a.2
  | some self =>
    let b := without W self a.2.dicts (.pop · key) a.2
    W.act (.decref self) (without W self b.dogs (fun s => .discard (some s) wr) b)
/-- The references of the object are given back one by one, each after its field is NULL -/
def emptied (W : World O E S) (m : Mem O S) : Mem O S :=
  let give (o : Option O) (m : Mem O S) := match o with | none => m | some o => W.act (.decref o) m
  let m := give m.args { m with args := none }
  let m := give m.kw { m with kw := none }
  let m := give m.dicts { m with dicts := none }
  give m.dogs { m with dogs := none }
def ended (W : World O E S) (self : O) (m : Mem O S) : Mem O S := W.act (.decrefType self) (W.act (.free self) m)
def unreferenced (W : World O E S) (self : O) (m : Mem O S) : Mem O S := if m.weakrefs then W.act (.clearWeakrefs self) m else m

structure Fns (O E S : Type) where
  dummyDealloc : World O E S → O → Mem O S → Mem O S
  watch : World O E S → O → Mem O S → Option O × Mem O S
  dummies : World O E S → Mem O S → Int × Mem O S
  made : World O E S → O → Mem O S → Option (O × O) × Mem O S
  new : World O E S → String → Option O → Option O → Mem O S → Option O × Mem O S
  clear : World O E S → Mem O S → Int × Mem O S
  dealloc : World O E S → O → Mem O S → Mem O S
  dict : World O E S → O → Mem O S → Option O × Mem O S
  set : World O E S → O → O → Option O → Mem O S → Int × Mem O S
  get : World O E S → O → O → Mem O S → Option O × Mem O S
  callback : World O E S → O → O → O → Mem O S → Mem O S
def fns : Fns O E S := ⟨Tlo.dummyDealloc, sentinelWr, localdummies, localsdict, localNew, localClear, localDealloc, ldict, setattro, getattro, clearLocals⟩

structure Law (F : Fns O E S) : Prop where
  dummyDealloc : ∀ W self m, F.dummyDealloc W self m = ended W self (unreferenced W self m)
  watch : ∀ W self m, WatchSays W self m (F.watch W self m)
  dummies : ∀ W m, F.dummies W m = Tlo.dummies W m
  made : ∀ W self m, MadeSays W self m (F.made W self m)
  new : ∀ W type args kw m, NewSays W type args kw m (F.new W type args kw m)
  clear : ∀ W m, F.clear W m = (0, emptied W m)
  dealloc : ∀ W self m, F.dealloc W self m = ended W self (emptied W (W.act (.untrack self) (unreferenced W self m)))
  dict : ∀ W self m, DictSays W self m (F.dict W self m)
  set : ∀ W self name v m, SetSays W self name v m (F.set W self name v m)
  get : ∀ W self name m, GetSays W self name m (F.get W self name m)
  callback : ∀ W ref key wr m, F.callback W ref key wr m = cleared W ref key wr m

end PyLean.CoreLibs.Tlo
