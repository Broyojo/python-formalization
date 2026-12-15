import PyLean.CoreLibs.Coll.ODictG

/-!
The pure-Python `OrderedDict.__init__`, `__ior__`, `__or__` and `__ror__` (Lib/collections/__init__.py:113-117,
:326-342, CPython 3.15.2), with `MutableMapping.update` (Lib/_collections_abc.py:965-984) dispatching on its
argument as the source does, and the class's own hooks (`__setitem__`, `update`, the constructor, and how an
instance reads as an argument) as parameters, since a subclass may override each of them with Python code.

Scope, stated once:
* `isinstance(other, Mapping)` and `isinstance(other, (dict, frozendict))` are facts of `other` (the
  constructor of `UArg` / `Option MArg`); an `__instancecheck__` or `__class__` property that runs code is out
  of scope.
* Every callback (the argument's `__iter__`/`keys()`/`__getitem__`/iteration, the class hooks) is a function of
  its inputs: one that mutates `self` or the argument behind the model's back is out of scope.
* A constructor (`self.__class__(x)`) returns a new instance, the id `fresh`; one returning an existing object
  is out of scope. Hooks change only the instance they are called on.
-/

namespace PyLean.CoreLibs.Coll

open PyLean

variable {κ ν : Type} [DecidableEq κ]

/-- A `Mapping` argument: `iter(other)` with what its `next()`s give, and `other[key]`. -/
structure MArg (κ ν : Type) where
  iter : Py (FIt κ)
  getitem : κ → Py ν

/-- The `other` argument of `MutableMapping.update`: a `Mapping`, or any other object, with what `hasattr(other,
"keys")` gives (an exception that is not an `AttributeError` propagates out of `hasattr`), `other.keys()` called
and iterated, `other[key]`, and `iter(other)` with each item unpacked by `key, value = item` (which may raise). -/
inductive UArg (κ ν : Type) where
  | mapping (m : MArg κ ν)
  | other (hasKeys : Py Bool) (keys : Py (FIt κ)) (getitem : κ → Py ν) (pairs : Py (FIt (Py (κ × ν))))

/-- `MutableMapping.update(self, other, **kwds)`, Lib/_collections_abc.py:965-984, `self[key] = value` being
`type(self).__setitem__` (`SI`): the state of `self` it leaves and the exception that stopped it. In
`self[key] = other[key]` the right side is evaluated first. -/
def mmUpdate (SI : OD κ ν → κ → ν → Py (OD κ ν)) (o : OD κ ν) (other : UArg κ ν) (kwds : List (κ × ν)) :
    Out (OD κ ν) :=
  let byKey : Py (FIt κ) → (κ → Py ν) → Out (OD κ ν) := fun ks g =>
    forPy (fun o key => do
      let v ← g key
      SI o key v) o ks
  let r : Out (OD κ ν) := match other with
    | .mapping m => byKey m.iter m.getitem                    -- :974-976
    | .other hk ks g ps =>
      match hk with                                           -- :977
      | .error e => (o, some e)
      | .ok true => byKey ks g                                -- :978-979
      | .ok false => forPy (fun o p => do                     -- :980-982
          let (k, v) ← p
          SI o k v) o ps
  r.andThen (fun o => loopS (fun o (p : κ × ν) => SI o p.1 p.2) o kwds)   -- :983-984

/-- An instance read as an argument by `update` or a constructor: a `Mapping` whose `iter()` is the
`__iter__` generator (:146-153), the keys in link order, and whose `[key]` is `dict.__getitem__`. -/
def odArg (o : OD κ ν) : UArg κ ν :=
  .mapping ⟨.ok (FIt.ofList o.keysList), fun k => match D.get? o.d k with
    | some v => .ok v
    | none => .error (.keyError "~key")⟩

/-- What the four methods look up on `type(self)`: its name, `__setitem__`, the bound `update`, the
constructor `cls(arg)` (the storage of the new instance), and how an instance reads as an argument (its
`__iter__` and `__getitem__`). Each is Python code a subclass may override. -/
structure ODCls (κ ν : Type) where
  name : String
  setitem : OD κ ν → κ → ν → Py (OD κ ν)
  update : OD κ ν → UArg κ ν → Out (OD κ ν)
  call : UArg κ ν → Py (OD κ ν)
  asArg : OD κ ν → UArg κ ν

/-- The argument `()`, `__init__`'s default: not a `Mapping`, no `keys`, no items. -/
def emptyArg : UArg κ ν := .other (.ok false) (.ok (FIt.ofList [])) (fun _ => .error (.typeError "~not subscriptable"))
  (.ok (FIt.ofList []))

/-- `OrderedDict.__init__(self, other=(), /, **kwds)`, :113-117: `self.__update(other, **kwds)`. The name
`__update` is mangled to `_OrderedDict__update`, which is `MutableMapping.update` itself (:228) whatever `update`
a subclass defines; its `self[key] = value` is the class's `__setitem__`. `self` may already hold items
(`__init__` called again on an instance). It returns `None`: the state of `self` and the exception. -/
def odInitM (C : ODCls κ ν) (o : OD κ ν) (other : UArg κ ν) (kwds : List (κ × ν)) : Out (OD κ ν) :=
  mmUpdate C.setitem o other kwds                                              -- :117

/-- `OrderedDict` itself: `__setitem__` of :119-131, `update` of :228 (`MutableMapping.update`), `cls(arg)` a new
instance (`__new__`, :104-111) initialised by `__init__(arg)` (:113-117), `__iter__` and `dict.__getitem__`. -/
def odClass (K : KOps κ) : ODCls κ ν where
  name := "OrderedDict"
  setitem := odSet K
  update o a := mmUpdate (odSet K) o a []
  call a := (mmUpdate (odSet K) OD.new a []).toPy
  asArg := odArg

/-- `OrderedDict.__ior__(self, other)`, :326-328: `self.update(other)` (the class's `update`), then
`return self`: the state of `self`, and the object returned, `self` (its id), or the exception. -/
def odIorM (C : ODCls κ ν) (self : Nat) (o : OD κ ν) (other : UArg κ ν) : OD κ ν × Py Nat :=
  match C.update o other with                                                 -- :327
  | (o', none) => (o', .ok self)                                              -- :328
  | (o', some e) => (o', .error e)

/-- `OrderedDict.__or__(self, other)`, :330-335: `NotImplemented` (`none`) unless `other` is a `dict` or a
`frozendict` (both Mappings, so an `MArg`; :331-332); else `new = self.__class__(self)` (:333), `new.update(other)`
(:334), `return new` (:335): the new object `fresh`, of `self`'s class, with its storage. `self` is unchanged. -/
def odOrM (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν) (other : Option (MArg κ ν)) :
    Option (Py (Nat × String × OD κ ν)) :=
  other.map fun m => do
    let n ← C.call (C.asArg o)                                                -- :333
    match C.update n (.mapping m) with                                        -- :334
    | (n', none) => pure (fresh, C.name, n')                                  -- :335
    | (_, some e) => .error e

/-- `OrderedDict.__ror__(self, other)`, :337-342: `NotImplemented` unless `other` is a `dict` or `frozendict`
(:338-339); else `new = self.__class__(other)` (:340), `new.update(self)` (:341), `return new` (:342). -/
def odRorM (C : ODCls κ ν) (fresh : Nat) (o : OD κ ν) (other : Option (MArg κ ν)) :
    Option (Py (Nat × String × OD κ ν)) :=
  other.map fun m => do
    let n ← C.call (.mapping m)                                               -- :340
    match C.update n (C.asArg o) with                                         -- :341
    | (n', none) => pure (fresh, C.name, n')                                  -- :342
    | (_, some e) => .error e

end PyLean.CoreLibs.Coll
