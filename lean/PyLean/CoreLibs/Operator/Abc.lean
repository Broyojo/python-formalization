import PyLean.Core

/-!
`Lib/abc.py` (CPython 3.15.2), which is a thin class over `Modules/_abc.c`: `ABCMeta.__new__`, `register`,
`__instancecheck__` and `__subclasscheck__` each make one call into C. The C functions are mirrored, with the
three weak sets and the global invalidation counter, and with hooks that can raise. A hook is a pure function here;
`AbcObj.lean` has the bodies over arbitrary objects.
-/

namespace PyLean.CoreLibs.Operator

open PyLean

/-- What `__subclasshook__` returns. -/
inductive HookRet where
  | tru | fals | notImplemented
  /-- Anything else. -/
  | other
  deriving Repr, DecidableEq

/-- A class hierarchy. `hook cls sub` is `cls.__subclasshook__(sub)`. `isAbc c` says that `issubclass(_, c)` goes
through `ABCMeta`; for another class it is the plain type test. -/
structure AbcWorld where
  hook : Nat → Nat → Py HookRet
  mro : Nat → List Nat
  subclasses : Nat → List Nat
  isAbc : Nat → Bool

/-- `_abc_data`, Modules/_abc.c:58-68. -/
structure AbcData where
  registry : List Nat := []
  cache : List Nat := []
  neg : List Nat := []
  version : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- All the ABCs' data, and `abc_invalidation_counter`. -/
structure AbcState where
  data : List (Nat × AbcData) := []
  counter : Nat := 0
  deriving Repr, DecidableEq

def AbcState.get (s : AbcState) (c : Nat) : AbcData := (s.data.lookup c).getD {}

def AbcState.put (s : AbcState) (c : Nat) (d : AbcData) : AbcState :=
  { s with data := (c, d) :: s.data }

/-- `_add_to_weak_set` on the positive cache. -/
def addCache (s : AbcState) (c sub : Nat) : AbcState :=
  let d := s.get c
  s.put c { d with cache := sub :: d.cache }

def addNeg (s : AbcState) (c sub : Nat) : AbcState :=
  let d := s.get c
  s.put c { d with neg := sub :: d.neg }

mutual
  /-- `_abc__abc_subclasscheck_impl`, Modules/_abc.c:717-853, after the class check of the argument. -/
  def subCheck (W : AbcWorld) : Nat → Nat → Nat → AbcState → Py Bool × AbcState
    | 0, _, _, s => (.error .modelFuel, s)
    | fuel + 1, cls, sub, s =>
      let d := s.get cls
      if sub ∈ d.cache then (.ok true, s) else
      let afterNeg (s : AbcState) : Py Bool × AbcState :=
        match W.hook cls sub with
        | .error e => (.error e, s)
        | .ok .tru => (.ok true, addCache s cls sub)
        | .ok .fals => (.ok false, addNeg s cls sub)
        | .ok .other =>
          (.error (.assertionError
            "__subclasshook__ must return either False, True, or NotImplemented"), s)
        | .ok .notImplemented =>
          if cls ∈ W.mro sub then (.ok true, addCache s cls sub)
          else if sub ∈ (s.get cls).registry then (.ok true, s)  -- `subclasscheck_check_registry`, fast path
          else
            match anySub W fuel sub (s.get cls).registry s with
            | (.error e, s) => (.error e, s)
            | (.ok true, s) => (.ok true, addCache s cls sub)
            | (.ok false, s) =>
              match anySub W fuel sub (W.subclasses cls) s with
              | (.error e, s) => (.error e, s)
              | (.ok true, s) => (.ok true, addCache s cls sub)
              | (.ok false, s) => (.ok false, addNeg s cls sub)
      if d.version < s.counter then
        afterNeg (s.put cls { d with neg := [], version := s.counter })
      else if sub ∈ d.neg then (.ok false, s)
      else afterNeg s

  /-- `PyObject_IsSubclass(sub, x)` over a list, stopping at the first true or the first failure: the loops of
  `subclasscheck_check_registry`, :857-919, and step 6 of the check, :815-841. -/
  def anySub (W : AbcWorld) : Nat → Nat → List Nat → AbcState → Py Bool × AbcState
    | 0, _, _, s => (.error .modelFuel, s)
    | _ + 1, _, [], s => (.ok false, s)
    | fuel + 1, sub, x :: xs, s =>
      if W.isAbc x then
        match subCheck W fuel x sub s with
        | (.error e, s) => (.error e, s)
        | (.ok true, s) => (.ok true, s)
        | (.ok false, s) => anySub W fuel sub xs s
      else if x ∈ W.mro sub then (.ok true, s)
      else anySub W fuel sub xs s
end

/-- `_abc__abc_subclasscheck_impl` with its first test: `issubclass(1, C)`. -/
def subclassCheck (W : AbcWorld) (fuel cls : Nat) (sub : Option Nat) (s : AbcState) : Py Bool × AbcState :=
  match sub with
  | none => (.error (.typeError "issubclass() arg 1 must be a class"), s)
  | some c => subCheck W fuel cls c s

/-- `PyObject_IsSubclass(a, b)`. -/
def isSubclass (W : AbcWorld) (fuel a b : Nat) (s : AbcState) : Py Bool × AbcState :=
  if W.isAbc b then subCheck W fuel b a s else (.ok (decide (b ∈ W.mro a)), s)

/-- `_abc__abc_register_impl`, Modules/_abc.c:558-607, and `ABCMeta.register`, Lib/abc.py:110-115. The result is
the subclass, as a class decorator wants. The `Py_TPFLAGS_SEQUENCE` copy at :596-605 only affects `match`. -/
def register (W : AbcWorld) (fuel cls : Nat) (sub : Option Nat) (s : AbcState) : Py Nat × AbcState :=
  match sub with
  | none => (.error (.typeError "Can only register classes"), s)
  | some c =>
    match isSubclass W fuel c cls s with
    | (.error e, s) => (.error e, s)
    | (.ok true, s) => (.ok c, s)
    | (.ok false, s) =>
      match isSubclass W fuel cls c s with
      | (.error e, s) => (.error e, s)
      | (.ok true, s) => (.error (.named "RuntimeError" "Refusing to create an inheritance cycle"), s)
      | (.ok false, s) =>
        let d := s.get cls
        (.ok c, { s.put cls { d with registry := c :: d.registry } with counter := s.counter + 1 })

/-- What `PyObject_GetOptionalAttr` swallows. -/
def isAttributeError (e : PyExc) : Bool := e.className == "AttributeError"

/-- `instance.__class__`, Modules/_abc.c:632-640 and Lib/_py_abc.py:95-100: `type(instance)` when it is an
`AttributeError`, and any other exception goes out. -/
def classRead (klass : Py Nat) (subtype : Nat) : Py Nat :=
  match klass with
  | .error e => if isAttributeError e then .ok subtype else .error e
  | .ok k => .ok k

/-- `_abc__abc_instancecheck_impl`, Modules/_abc.c:622-696. `klass` is `instance.__class__`, which may raise, and
`subtype` is `type(instance)`. -/
def instanceCheck (W : AbcWorld) (fuel cls : Nat) (klass : Py Nat) (subtype : Nat) (s : AbcState) :
    Py Bool × AbcState :=
  match classRead klass subtype with
  | .error e => (.error e, s)
  | .ok k =>
    let d := s.get cls
    if k ∈ d.cache then (.ok true, s) else
    if subtype = k then
      if d.version = s.counter ∧ k ∈ d.neg then (.ok false, s)
      else subCheck W fuel cls k s
    else
      match subCheck W fuel cls k s with
      | (.error e, s) => (.error e, s)
      | (.ok true, s) => (.ok true, s)
      | (.ok false, s) => subCheck W fuel cls subtype s

/-- A value in a class, as the abstract method machinery reads it: `getattr(value, "__isabstractmethod__",
False)` followed by a truth test, which may raise. -/
abbrev IsAbs := Py Bool

/-- A class as `compute_abstract_methods` and `update_abstractmethods` read it. -/
structure AbsClass where
  /-- `cls.__dict__.items()`, with the abstractness of each value. -/
  own : List (String × IsAbs)
  /-- `base.__abstractmethods__` for each base, empty for a base without it. -/
  parents : List (List String)
  /-- The abstractness of `getattr(cls, name)`, `none` when the class has no such attribute. -/
  lookup : String → Option IsAbs

/-- Add the names whose test says so; the first failure stops it. -/
def absScan {β : Type} (name : β → String) (test : β → IsAbs) : List β → Py (List String)
  | [] => .ok []
  | x :: xs =>
    match test x with
    | .error e => .error e
    | .ok b =>
      match absScan name test xs with
      | .error e => .error e
      | .ok r => .ok (if b then name x :: r else r)

def inheritedScan (c : AbsClass) : List (List String) → Py (List String)
  | [] => .ok []
  | names :: rest =>
    match absScan id (fun n => (c.lookup n).getD (.ok false)) names with
    | .error e => .error e
    | .ok a =>
      match inheritedScan c rest with
      | .error e => .error e
      | .ok r => .ok (a ++ r)

/-- `compute_abstract_methods`, Modules/_abc.c:362-482, run by `ABCMeta.__new__`, Lib/abc.py:105-108: the class's
own items first, then what the bases list. -/
def computeAbstract (c : AbsClass) : Py (List String) :=
  match absScan Prod.fst Prod.snd c.own with
  | .error e => .error e
  | .ok a =>
    match inheritedScan c c.parents with
    | .error e => .error e
    | .ok b => .ok (a ++ b)

/-- `update_abstractmethods`, Lib/abc.py:146-181: the same two scans the other way round. `none` when the class has
no `__abstractmethods__`, which leaves it alone. -/
def updateAbstract (hasAbs : Bool) (c : AbsClass) : Py (Option (List String)) :=
  if !hasAbs then .ok none else
  match inheritedScan c c.parents with
  | .error e => .error e
  | .ok a =>
    match absScan Prod.fst Prod.snd c.own with
    | .error e => .error e
    | .ok b => .ok (some (a ++ b))

/-! ### The decorators: `abstractmethod`, `abstractclassmethod`, `abstractstaticmethod` -/

/-- An object, by identity. -/
abbrev ObjRef := Nat

/-- The statement `o.name = value`: `STORE_ATTR` calls `PyObject_SetAttr`, Objects/object.c:1509-1565, which runs
`type(o).__setattr__`. That is user code: it may raise, store elsewhere, or do nothing, and it may change anything in
the world `σ`. The value stored here is always `True`, given as `true`. -/
abbrev SetAttrFn (σ : Type) := ObjRef → String → Bool → σ → σ × Py Unit

/-- `abstractmethod`, Lib/abc.py:7-25: `funcobj.__isabstractmethod__ = True` (:24), whose exception propagates, then
`return funcobj` (:25), the same object. -/
def abstractmethod {σ : Type} (setattr : SetAttrFn σ) (funcobj : ObjRef) (s : σ) : σ × Py ObjRef :=
  match setattr funcobj "__isabstractmethod__" true s with
  | (s, .error e) => (s, .error e)
  | (s, .ok ()) => (s, .ok funcobj)

/-- `super().__init__(callable)`: for `abstractclassmethod` the next class in the MRO is `classmethod` unless a
subclass puts another class between them, so it is a callback too. `classmethod.__init__` is `cm_init`,
Objects/funcobject.c:1580-1592, and `staticmethod.__init__` is `sm_init`, :1842-1854; see `cmSetCallable`. -/
abbrev SuperInitFn (σ : Type) := ObjRef → ObjRef → σ → σ × Py Unit

/-- `cm_set_callable`, Objects/funcobject.c:1543-1554, which `cm_init` (:1580-1592) calls, and `sm_set_callable`,
:1805-1816, for `sm_init` (:1842-1854): the callable `cm_new`/`sm_new` already stored is a no-op (:1547-1550);
another is stored and `functools_wraps` (:1389-1407) copies `__module__`, `__name__`, `__qualname__` and `__doc__`
from it, reading its attributes, which can raise (:1377-1387). `cur self` is the stored callable. -/
def cmSetCallable {σ : Type} (cur : ObjRef → σ → ObjRef) (store : ObjRef → ObjRef → σ → σ)
    (wraps : ObjRef → ObjRef → σ → σ × Py Unit) : SuperInitFn σ := fun self c s =>
  if cur self s = c then (s, .ok ()) else wraps self c (store self c s)

/-- The body shared by `abstractclassmethod.__init__`, Lib/abc.py:43-45, and `abstractstaticmethod.__init__`,
:63-65: `callable.__isabstractmethod__ = True` (:44, :64), whose exception propagates before `super().__init__`
runs, then `super().__init__(callable)` (:45, :65), whose result is the result. -/
def abstractDescrInit {σ : Type} (setattr : SetAttrFn σ) (superInit : SuperInitFn σ) (self callable : ObjRef)
    (s : σ) : σ × Py Unit :=
  match setattr callable "__isabstractmethod__" true s with
  | (s, .error e) => (s, .error e)
  | (s, .ok ()) => superInit self callable s

/-- `abstractclassmethod.__init__`, Lib/abc.py:43-45. -/
def abstractclassmethodInit {σ : Type} (setattr : SetAttrFn σ) (superInit : SuperInitFn σ) (self callable : ObjRef)
    (s : σ) : σ × Py Unit :=
  abstractDescrInit setattr superInit self callable s

/-- `abstractstaticmethod.__init__`, Lib/abc.py:63-65. -/
def abstractstaticmethodInit {σ : Type} (setattr : SetAttrFn σ) (superInit : SuperInitFn σ) (self callable : ObjRef)
    (s : σ) : σ × Py Unit :=
  abstractDescrInit setattr superInit self callable s

/-- Objects as the generic store sees them: an object with a `__dict__` maps to its dict (the names with the
`True`/other values stored), one without maps to `none`, with its type name. -/
structure AttrWorld where
  objs : List (ObjRef × (String × Option (List (String × Bool))))
  deriving Repr, DecidableEq


/-- An object the world does not list is a plain `object()`: no `__dict__`. -/
def AttrWorld.entry (w : AttrWorld) (o : ObjRef) : String × Option (List (String × Bool)) :=
  (w.objs.lookup o).getD ("object", none)

/-- The value stored under `name` in the instance dict of `o`. -/
def AttrWorld.attr (w : AttrWorld) (o : ObjRef) (n : String) : Option Bool :=
  (w.entry o).2.bind (fun d => d.lookup n)

/-- Replace the entry of `o`. -/
def AttrWorld.update (w : AttrWorld) (o : ObjRef)
    (g : String × Option (List (String × Bool)) → String × Option (List (String × Bool))) : AttrWorld :=
  ⟨w.objs.map (fun p => if p.1 = o then (o, g p.2) else p)⟩

/-- Objects/object.c:2073-2076. -/
def noDictErr (tn n : String) : PyExc :=
  .named "AttributeError" s!"~'{tn}' object has no attribute '{n}' and no __dict__ for setting new attributes"

/-- `object.__setattr__` for a name with no data descriptor on the type, `_PyObject_GenericSetAttrWithDict`,
Objects/object.c:2017-2116: into the instance dict (:2058-2060, :2093), or, with no dict and no descriptor, the
`AttributeError` of :2070-2076. -/
def genericSetAttr : SetAttrFn AttrWorld := fun o n v w =>
  match w.entry o with
  | (_, some d) =>
    (w.update o (fun r => (r.1, some ((n, v) :: d.filter (·.1 != n)))), .ok ())
  | (tn, none) => (w, .error (noDictErr tn n))

end PyLean.CoreLibs.Operator
