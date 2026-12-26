import PyLean.CoreLibs.Functools.EffUnique

/-!
`Lib/abc.py` (CPython 3.15.2) and the functions of `Modules/_abc.c` that it calls, over arbitrary objects.

`EM` and `Then` are those of CoreLibs/Functools/Eff.lean: a piece of code is a function of the state that gives a value or
an exception, and the state it leaves in both cases. The state is a pair: `σ` is everything user code can see or change,
and `Heap` is what the C code keeps for itself: the `_abc_data` objects, the invalidation counter, and the two collection
flags of each type. Every operation on an object is any function of the whole state, so a `__subclasshook__`, a
`__subclasscheck__`, a `__getattribute__` or a truth test can raise anything, register a class, run another check, empty a
cache, or answer differently the next time.

Not modelled: `MemoryError` of an allocation, and other threads.
-/

namespace PyLean.CoreLibs.Operator.AbcObj

open PyLean PyLean.CoreLibs.Functools.Eff

/-! ### The state of the C code -/

/-- `_abc_data`, Modules/_abc.c:58-68. A set of weak references is the list of the classes it refers to; `none` is the
`NULL` of a set that was never made. -/
structure Data where
  registry : Option (List Ref) := none
  cache : Option (List Ref) := none
  negative : Option (List Ref) := none
  version : Nat := 0
  deriving DecidableEq, Repr

/-- The three sets of an `_abc_data`. -/
inductive Slot where
  | registry | cache | negative
  deriving DecidableEq, Repr

def Data.get (d : Data) : Slot → Option (List Ref)
  | .registry => d.registry
  | .cache => d.cache
  | .negative => d.negative

def Data.set (d : Data) : Slot → List Ref → Data
  | .registry, l => { d with registry := some l }
  | .cache, l => { d with cache := some l }
  | .negative, l => { d with negative := some l }

structure Heap where
  /-- The `_abc_data` objects that exist. -/
  data : List (Ref × Data) := []
  /-- `abc_invalidation_counter`, a `uint64_t`. -/
  counter : Nat := 0
  /-- `tp_flags & COLLECTION_FLAGS` of the types for which it is not 0. -/
  flags : List (Ref × Nat) := []
  deriving DecidableEq, Repr

/-- `Py_TPFLAGS_SEQUENCE`, `Py_TPFLAGS_MAPPING` (Include/object.h) and `COLLECTION_FLAGS`, Modules/_abc.c:484. -/
def flagSeq : Nat := 32
def flagMap : Nat := 64

def Heap.dataOf (h : Heap) (impl : Ref) : Data := (h.data.lookup impl).getD {}

/-- Change the `_abc_data` object `impl`. -/
def Heap.upd (h : Heap) (impl : Ref) (d : Data) : Heap :=
  { h with data := (impl, d) :: h.data.filter fun p => p.1 ≠ impl }

/-- The classes in one of the sets of `impl`; none for `NULL`. -/
def Heap.members (h : Heap) (impl : Ref) (k : Slot) : List Ref := ((h.dataOf impl).get k).getD []

def flagsIn (fl : List (Ref × Nat)) (c : Ref) : Nat := (fl.lookup c).getD 0
def Heap.flagsOf (h : Heap) (c : Ref) : Nat := flagsIn h.flags c
def setFlagsIn (fl : List (Ref × Nat)) (c : Ref) (v : Nat) : List (Ref × Nat) := (c, v) :: fl.filter fun p => p.1 ≠ c

/-- `counter + 1` in a `uint64_t`. -/
def bump (n : Nat) : Nat := (n + 1) % 2 ^ 64

abbrev St (σ : Type) := σ × Heap
abbrev AM (σ α : Type) := EM (St σ) α

/-! ### What operations on objects do -/

/-- A part of an f-string: literal text, or the `str` object that a replacement field gave. -/
inductive Piece where
  | lit (s : String)
  | obj (o : Ref)
  deriving DecidableEq, Repr

structure AWorld (σ : Type) where
  /-- `PyObject_GetAttr(o, name)`; the name is an object, a `str` or not. -/
  getattr : Ref → Ref → AM σ Ref
  setattr : Ref → Ref → Ref → AM σ Unit
  call : Ref → List Ref → List (String × Ref) → AM σ Ref
  /-- `PyObject_IsTrue`. -/
  truth : Ref → AM σ Bool
  /-- `iter(o)`, and `next` of an iterator, `none` at its end. -/
  iter : Ref → AM σ Ref
  next : Ref → AM σ (Option Ref)
  /-- `PyObject_IsSubclass(a, b)`, the builtin `issubclass`: it runs `type(b).__subclasscheck__`. -/
  issub : Ref → Ref → AM σ Bool
  /-- `super().__new__(mcls, name, bases, namespace, **kwargs)` in `ABCMeta.__new__`: `type.__new__`, or the `__new__` of
  a class between the two in the MRO of the metaclass. -/
  superNew : Ref → Ref → Ref → Ref → List (String × Ref) → AM σ Ref
  /-- `PyMapping_Items(o)`: a new list. -/
  mappingItems : Ref → AM σ (List Ref)
  /-- `PySequence_Fast(o, "items() returned non-iterable")`, its items. -/
  seqFast : Ref → AM σ (List Ref)
  /-- `a, b = o` and `a, b, c, d = o`. -/
  unpack2 : Ref → AM σ (Ref × Ref)
  unpack4 : Ref → AM σ (Ref × Ref × Ref × Ref)
  /-- A new empty `set`, or `frozenset` that the C code fills. -/
  newSet : (frozen : Bool) → AM σ Ref
  /-- `PySet_Add` and `set.add`: they hash the key and compare it. -/
  setAdd : Ref → Ref → AM σ Unit
  /-- `frozenset(o)` of a set. -/
  frozenOf : Ref → AM σ Ref
  /-- `PyWeakref_NewRef(o)`. -/
  weakref : Ref → AM σ Unit
  /-- `PySet_Contains` of a weak reference to `o` in a set of weak references to these objects: it hashes and compares the
  classes. -/
  setHas : List Ref → Ref → AM σ Bool
  /-- The order in which a copy of a set of weak references gives them. -/
  order : List Ref → St σ → List Ref
  /-- Whether the class that a weak reference refers to is still there. -/
  alive : Ref → St σ → Bool
  /-- `PyType_Check(o)`, which does not look at `o.__class__`, and `type(o)`. -/
  isType : Ref → St σ → Bool
  typeOf : Ref → St σ → Ref
  /-- `PyType_IsSubtype(a, b)`: `b` is in the MRO of `a`. -/
  isSubtype : Ref → Ref → St σ → Bool
  /-- `PyTuple_Check(o)`, with the items. -/
  tupleItems : Ref → Option (List Ref)
  /-- `PyList_Check(o)`, and the item of a list at an index at this moment, `none` from its length on. -/
  isList : Ref → Bool
  listItem : Ref → Nat → St σ → Option Ref
  /-- `PyDict_Pop` of `__abc_tpflags__` from the real dict of a type, `none` when it is not there. -/
  popTpflags : Ref → St σ → Option Ref × St σ
  /-- The value of an exact `int`. -/
  exactInt : Ref → Option Int
  /-- `Py_TPFLAGS_IMMUTABLETYPE`, and `_PyType_GetSubclasses`. -/
  immutable : Ref → Bool
  children : Ref → St σ → List Ref
  /-- A new `_abc_data` object. -/
  newData : St σ → Ref × St σ
  /-- `repr(o)`, a `str` object. -/
  repr : Ref → AM σ Ref
  /-- `format(o, "")`, a `str` object: a replacement field without a specification. -/
  format : Ref → AM σ Ref
  /-- The `str` of an f-string, and an exact `str`. -/
  joined : List Piece → Ref
  str : String → Ref
  bool : Bool → Ref
  int : Nat → Ref
  /-- `Py_BuildValue("NNNK", ...)` of `_get_dump`: a new tuple of three new sets, of weak references to these classes, and
  the version. -/
  newDump : List Ref → List Ref → List Ref → Nat → AM σ Ref
  none : Ref
  notImplemented : Ref
  /-- `print`. -/
  print : Ref
  /-- `isinstance(e, AttributeError)` and `isinstance(e, TypeError)`. -/
  isAttrErr : PyExc → Bool
  isTypeErr : PyExc → Bool
  /-- A copy of a set has the same members. -/
  order_perm : ∀ l s, (order l s).Perm l

section
variable {σ : Type}

/-! ### Helpers of the C code -/

/-- A read of the state that runs no code and cannot fail. -/
def look {α : Type} (g : St σ → α) : AM σ α := fun s => (.ok (g s), s)

/-- A change of the state that runs no code and cannot fail. -/
def change (g : St σ → St σ) : AM σ Unit := fun s => (.ok (), g s)

/-- `PyObject_GetOptionalAttr`, and `getattr` with a default: `none` for an `AttributeError`. -/
def getOpt (W : AWorld σ) (o name : Ref) : AM σ (Option Ref) := fun s =>
  match W.getattr o name s with
  | (.ok v, s) => (.ok (some v), s)
  | (.error e, s) => if W.isAttrErr e then (.ok none, s) else (.error e, s)

/-- `o.name(*args)`. -/
def callMethod (W : AWorld σ) (o : Ref) (name : String) (args : List Ref) : AM σ Ref := do
  let m ← W.getattr o (W.str name)
  W.call m args []

/-- `_PyObject_IsAbstract`, Objects/object.c:1252-1266, and `getattr(v, "__isabstractmethod__", False)` as a condition,
Lib/abc.py:174 and :178. -/
def isAbstract (W : AWorld σ) (v : Ref) : AM σ Bool := do
  match ← getOpt W v (W.str "__isabstractmethod__") with
  | none => pure false
  | some a => W.truth a

/-- `if (is_abstract && PySet_Add(set, o) < 0)`, and `if ...: abstracts.add(name)`. -/
def addIf (W : AWorld σ) (b : Bool) (set o : Ref) : AM σ Unit := if b then W.setAdd set o else pure ()

/-- `Py_IS_TYPE(impl, state->_abc_data_type)`, Modules/_abc.c:172-176. -/
def needData (impl : Ref) : AM σ Ref := fun s =>
  if (s.2.data.lookup impl).isSome then (.ok impl, s)
  else (.error (.typeError "_abc_impl is set to a wrong type"), s)

/-- `_get_impl`, Modules/_abc.c:165-178. -/
def getImpl (W : AWorld σ) (self : Ref) : AM σ Ref := do
  let impl ← W.getattr self (W.str "_abc_impl")
  needData impl

/-- `_in_weak_set`, Modules/_abc.c:181-201: no weak reference is made for an empty set, and an object that has none is in
no set. -/
def inWeakSet (W : AWorld σ) (impl : Ref) (k : Slot) (o : Ref) : AM σ Bool := fun s =>
  if s.2.members impl k = [] then (.ok false, s)
  else match W.weakref o s with
    | (.error e, s) => if W.isTypeErr e then (.ok false, s) else (.error e, s)
    | (.ok (), s) => W.setHas (s.2.members impl k) o s

/-- The set of `impl` is made when it is not there, Modules/_abc.c:228-230. -/
def makeSet (s : St σ) (impl : Ref) (k : Slot) : St σ :=
  match (s.2.dataOf impl).get k with
  | none => (s.1, s.2.upd impl ((s.2.dataOf impl).set k []))
  | some _ => s

/-- The new reference goes into the set. -/
def insertRef (s : St σ) (impl : Ref) (k : Slot) (o : Ref) : St σ :=
  (s.1, s.2.upd impl ((s.2.dataOf impl).set k (s.2.members impl k ++ [o])))

/-- `_add_to_weak_set`, Modules/_abc.c:223-257: here an object without weak references is the exception. `PySet_Add` looks
for an equal reference first. -/
def addToWeakSet (W : AWorld σ) (impl : Ref) (k : Slot) (o : Ref) : AM σ Unit := fun s =>
  match W.weakref o (makeSet s impl k) with
  | (.error e, s) => (.error e, s)
  | (.ok (), s) =>
    match W.setHas (s.2.members impl k) o s with
    | (.error e, s) => (.error e, s)
    | (.ok true, s) => (.ok (), s)
    | (.ok false, s) => (.ok (), insertRef s impl k o)

/-! ### `ABCMeta.__new__` -/

/-- The loop over the items of the class's own namespace, Modules/_abc.c:385-414. -/
def ownLoop (W : AWorld σ) (abstracts : Ref) : List Ref → AM σ Unit
  | [] => pure ()
  | item :: items => do
    let it ← W.seqFast item
    match it with
    | [key, value] => do
      let b ← isAbstract W value
      addIf W b abstracts key
      ownLoop W abstracts items
    | _ => raise (.typeError "items() returned item which size is not 2")

/-- `while ((key = PyIter_Next(iter)))`, Modules/_abc.c:443-468: `self.key`, and a name that is not there is skipped. -/
def namesLoop (W : AWorld σ) (self abstracts it : Ref) : Nat → AM σ Unit
  | 0 => raise .modelFuel
  | fuel + 1 => do
    match ← W.next it with
    | none => pure ()
    | some key => do
      match ← getOpt W self key with
      | none => namesLoop W self abstracts it fuel
      | some value => do
        let b ← isAbstract W value
        addIf W b abstracts key
        namesLoop W self abstracts it fuel

/-- The loop over the bases, Modules/_abc.c:426-469. -/
def basesLoop (W : AWorld σ) (fuel : Nat) (self abstracts : Ref) : List Ref → AM σ Unit
  | [] => pure ()
  | base :: bases => do
    match ← getOpt W base (W.str "__abstractmethods__") with
    | none => basesLoop W fuel self abstracts bases
    | some names => do
      let it ← W.iter names
      namesLoop W self abstracts it fuel
      basesLoop W fuel self abstracts bases

/-- `compute_abstract_methods`, Modules/_abc.c:362-482. -/
def computeAbstract (W : AWorld σ) (fuel : Nat) (self : Ref) : AM σ Unit := do
  let abstracts ← W.newSet true
  let ns ← W.getattr self (W.str "__dict__")
  let items ← W.mappingItems ns
  ownLoop W abstracts items
  let bases ← W.getattr self (W.str "__bases__")
  match W.tupleItems bases with
  | none => raise (.typeError "__bases__ is not tuple")
  | some l => do
    basesLoop W fuel self abstracts l
    W.setattr self (W.str "__abstractmethods__") abstracts

/-- `val & COLLECTION_FLAGS`, in two's complement. -/
def collBits (v : Int) : Nat := (if v / 32 % 2 = 1 then flagSeq else 0) + (if v / 64 % 2 = 1 then flagMap else 0)

/-- `flags | bits` for two values of `COLLECTION_FLAGS`. -/
def orBits (a b : Nat) : Nat := a ||| b

def tpflagsBoth : PyExc := .typeError "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING"

/-- The end of `_abc__abc_init`, Modules/_abc.c:520-542, for a type: `__abc_tpflags__` leaves the namespace, and an exact
`int` gives the flags of the new class. -/
def takeTpflags (W : AWorld σ) (self : Ref) : AM σ Unit := fun s =>
  match W.popTpflags self s with
  | (none, s) => (.ok (), s)
  | (some f, s) =>
    match W.exactInt f with
    | none => (.ok (), s)
    | some v =>
      if v < -(2 ^ 63) ∨ 2 ^ 63 ≤ v then (.error (.overflowError "Python int too large to convert to C long"), s)
      else if collBits v = flagSeq + flagMap then (.error tpflagsBoth, s)
      else (.ok (), (s.1, { s.2 with flags := setFlagsIn s.2.flags self (orBits (s.2.flagsOf self) (collBits v)) }))

/-- `if (PyType_Check(o))`. -/
def ifType (W : AWorld σ) (o : Ref) (m : AM σ Unit) : AM σ Unit := fun s => if W.isType o s then m s else (.ok (), s)

/-- `abc_data_new`, Modules/_abc.c:124-143: no set yet, and the counter of this moment. -/
def newAbcData (W : AWorld σ) : AM σ Ref := fun s =>
  let p := W.newData s
  (.ok p.1, (p.2.1, p.2.2.upd p.1 { version := p.2.2.counter }))

/-- `_abc__abc_init`, Modules/_abc.c:497-544. -/
def abcInit (W : AWorld σ) (fuel : Nat) (self : Ref) : AM σ Unit := do
  computeAbstract W fuel self
  let data ← newAbcData W
  W.setattr self (W.str "_abc_impl") data
  ifType W self (takeTpflags W self)

/-! ### `ABCMeta.register` -/

/-- `set_flags_recursive`, Objects/typeobject.c:6531-6551. `kids` is `_PyType_GetSubclasses`; the world is stopped, so no
class comes or goes meanwhile. `none` when the recursion is deeper than the fuel. -/
def spreadFlags (imm : Ref → Bool) (kids : Ref → List Ref) (flag : Nat) : Nat → Ref → List (Ref × Nat) → Option (List (Ref × Nat))
  | 0, _, _ => none
  | n + 1, c, fl =>
    if imm c = true ∨ flagsIn fl c = flag then some fl
    else (kids c).foldlM (fun fl d => spreadFlags imm kids flag n d fl) (setFlagsIn fl c flag)

/-- `if (PyType_Check(self))` and what follows, Modules/_abc.c:596-605. -/
def copyFlags (W : AWorld σ) (fuel : Nat) (self subclass : Ref) : AM σ Unit := fun s =>
  if W.isType self s = true ∧ s.2.flagsOf self ≠ 0 then
    match spreadFlags W.immutable (fun c => W.children c s) (s.2.flagsOf self) fuel subclass s.2.flags with
    | none => (.error .modelFuel, s)
    | some fl => (.ok (), (s.1, { s.2 with flags := fl }))
  else (.ok (), s)

/-- `increment_invalidation_counter`, Modules/_abc.c:46-53. -/
def bumpCounter : AM σ Unit := change fun s => (s.1, { s.2 with counter := bump s.2.counter })

def cycleErr : PyExc := .named "RuntimeError" "Refusing to create an inheritance cycle"

/-- `_abc__abc_register_impl`, Modules/_abc.c:558-607. -/
def abcRegister (W : AWorld σ) (fuel : Nat) (self subclass : Ref) : AM σ Ref := do
  let t ← look fun s => W.isType subclass s
  if t = false then raise (.typeError "Can only register classes")
  else do
    let r ← W.issub subclass self
    if r then pure subclass
    else do
      let r ← W.issub self subclass
      if r then raise cycleErr
      else do
        let impl ← getImpl W self
        addToWeakSet W impl .registry subclass
        bumpCounter
        copyFlags W fuel self subclass
        pure subclass

/-! ### `ABCMeta.__instancecheck__` -/

/-- `_abc__abc_instancecheck_impl`, Modules/_abc.c:622-696. What `__subclasscheck__` returns goes out as it is. -/
def abcInstancecheck (W : AWorld σ) (self instance_ : Ref) : AM σ Ref := do
  let impl ← getImpl W self
  let c ← getOpt W instance_ (W.str "__class__")
  let subclass ← look fun s => c.getD (W.typeOf instance_ s)
  let incache ← inWeakSet W impl .cache subclass
  if incache then pure (W.bool true)
  else do
    let subtype ← look fun s => W.typeOf instance_ s
    if subtype = subclass then do
      let fresh ← look fun s => decide ((s.2.dataOf impl).version = s.2.counter)
      let neg ← if fresh then inWeakSet W impl .negative subclass else pure false
      if neg then pure (W.bool false)
      else callMethod W self "__subclasscheck__" [subclass]
    else do
      let result ← callMethod W self "__subclasscheck__" [subclass]
      let b ← W.truth result
      if b then pure result
      else callMethod W self "__subclasscheck__" [subtype]

/-! ### `ABCMeta.__subclasscheck__` -/

/-- The loop of `subclasscheck_check_registry`, Modules/_abc.c:889-915, over its own copy of the registry: a class that is
gone is skipped. -/
def registryLoop (W : AWorld σ) (impl subclass : Ref) : List Ref → AM σ Bool
  | [] => pure false
  | rkey :: rest => do
    let there ← look fun s => W.alive rkey s
    if there then do
      let r ← W.issub subclass rkey
      if r then do
        addToWeakSet W impl .cache subclass
        pure true
      else registryLoop W impl subclass rest
    else registryLoop W impl subclass rest

/-- `subclasscheck_check_registry`, Modules/_abc.c:857-919: a class that is in the registry itself is not put in the cache. -/
def checkRegistry (W : AWorld σ) (impl subclass : Ref) : AM σ Bool := do
  let direct ← inWeakSet W impl .registry subclass
  if direct then pure true
  else do
    let copy ← look fun s => W.order (s.2.members impl .registry) s
    registryLoop W impl subclass copy

/-- The loop over `self.__subclasses__()`, Modules/_abc.c:824-841. The length and the item are those of the moment. -/
def subclassesLoop (W : AWorld σ) (impl subclass l : Ref) : Nat → Nat → AM σ Bool
  | 0, _ => raise .modelFuel
  | fuel + 1, pos => do
    let item ← look fun s => W.listItem l pos s
    match item with
    | none => pure false
    | some scls => do
      let r ← W.issub subclass scls
      if r then do
        addToWeakSet W impl .cache subclass
        pure true
      else subclassesLoop W impl subclass l fuel (pos + 1)

def hookErr : PyExc := .assertionError "__subclasshook__ must return either False, True, or NotImplemented"

/-- `_abc__abc_subclasscheck_impl` from the hook on, Modules/_abc.c:770-847. -/
def afterCaches (W : AWorld σ) (fuel : Nat) (impl self subclass : Ref) : AM σ Bool := do
  let ok ← callMethod W self "__subclasshook__" [subclass]
  if ok = W.bool true then do
    addToWeakSet W impl .cache subclass
    pure true
  else if ok = W.bool false then do
    addToWeakSet W impl .negative subclass
    pure false
  else if ok ≠ W.notImplemented then raise hookErr
  else do
    let direct ← look fun s => W.isSubtype subclass self s
    if direct then do
      addToWeakSet W impl .cache subclass
      pure true
    else do
      let r ← checkRegistry W impl subclass
      if r then pure true
      else do
        let subclasses ← callMethod W self "__subclasses__" []
        if W.isList subclasses = false then raise (.typeError "__subclasses__() must return a list")
        else do
          let r ← subclassesLoop W impl subclass subclasses fuel 0
          if r then pure true
          else do
            addToWeakSet W impl .negative subclass
            pure false

/-- `PySet_Clear` of the negative cache if it is there, and its version brought up to `counter`, Modules/_abc.c:747-758. -/
def refresh (s : St σ) (impl : Ref) (counter : Nat) : St σ :=
  let d := s.2.dataOf impl
  (s.1, s.2.upd impl { d with negative := d.negative.map fun _ => [], version := counter })

/-- `_abc__abc_subclasscheck_impl`, Modules/_abc.c:717-853. -/
def abcSubclasscheck (W : AWorld σ) (fuel : Nat) (self subclass : Ref) : AM σ Bool := do
  let t ← look fun s => W.isType subclass s
  if t = false then raise (.typeError "issubclass() arg 1 must be a class")
  else do
    let impl ← getImpl W self
    let incache ← inWeakSet W impl .cache subclass
    if incache then pure true
    else do
      let stale ← look fun s => decide ((s.2.dataOf impl).version < s.2.counter)
      if stale then do
        change fun s => refresh s impl s.2.counter
        afterCaches W fuel impl self subclass
      else do
        let neg ← inWeakSet W impl .negative subclass
        if neg then pure false
        else afterCaches W fuel impl self subclass

/-! ### Lib/abc.py -/

/-- The functions of `_abc` that `ABCMeta` calls, Lib/abc.py:85-87, each any function of its arguments and the state. -/
structure AbcFns (σ : Type) where
  init : Ref → AM σ Ref
  register : Ref → Ref → AM σ Ref
  instancecheck : Ref → Ref → AM σ Ref
  subclasscheck : Ref → Ref → AM σ Ref
  getDump : Ref → AM σ Ref
  cacheToken : AM σ Ref

def cInit (W : AWorld σ) (fuel : Nat) (self : Ref) : AM σ Ref := do
  abcInit W fuel self
  pure W.none

def cSubclasscheck (W : AWorld σ) (fuel : Nat) (self subclass : Ref) : AM σ Ref := do
  let b ← abcSubclasscheck W fuel self subclass
  pure (W.bool b)

/-- `_abc__get_dump`, Modules/_abc.c:341-358. -/
def cGetDump (W : AWorld σ) (self : Ref) : AM σ Ref := do
  let impl ← getImpl W self
  fun s => W.newDump (s.2.members impl .registry) (s.2.members impl .cache) (s.2.members impl .negative) (s.2.dataOf impl).version s

/-- The functions of Modules/_abc.c; the last is `_abc_get_cache_token_impl`, :932-937. -/
def cFns (W : AWorld σ) (fuel : Nat) : AbcFns σ where
  init := cInit W fuel
  register := abcRegister W fuel
  instancecheck := abcInstancecheck W
  subclasscheck := cSubclasscheck W fuel
  getDump := cGetDump W
  cacheToken := look fun s => W.int s.2.counter

/-- `ABCMeta.__new__`, Lib/abc.py:105-108. -/
def metaNew (W : AWorld σ) (A : AbcFns σ) (mcls name bases namespace_ : Ref) (kwargs : List (String × Ref)) : AM σ Ref := do
  let cls ← W.superNew mcls name bases namespace_ kwargs
  let _ ← A.init cls
  pure cls

/-- `ABCMeta.register`, Lib/abc.py:110-115. -/
def metaRegister (A : AbcFns σ) (cls subclass : Ref) : AM σ Ref := A.register cls subclass

/-- `ABCMeta.__instancecheck__`, Lib/abc.py:117-119. -/
def metaInstancecheck (A : AbcFns σ) (cls instance_ : Ref) : AM σ Ref := A.instancecheck cls instance_

/-- `ABCMeta.__subclasscheck__`, Lib/abc.py:121-123. -/
def metaSubclasscheck (A : AbcFns σ) (cls subclass : Ref) : AM σ Ref := A.subclasscheck cls subclass

/-- `print(<f-string>, file=file)`. -/
def printTo (W : AWorld σ) (file : Ref) (text : List Piece) : AM σ Unit := do
  let _ ← W.call W.print [W.joined text] [("file", file)]
  pure ()

/-- `print(f"<label>{x!r}", file=file)`. -/
def printRepr (W : AWorld σ) (file : Ref) (label : String) (x : Ref) : AM σ Unit := do
  let r ← W.repr x
  let t ← W.format r
  printTo W file [.lit label, .obj t]

/-- `ABCMeta._dump_registry`, Lib/abc.py:125-135. -/
def dumpRegistry (W : AWorld σ) (A : AbcFns σ) (cls file : Ref) : AM σ Ref := do
  let m ← W.getattr cls (W.str "__module__")
  let m ← W.format m
  let q ← W.getattr cls (W.str "__qualname__")
  let q ← W.format q
  printTo W file [.lit "Class: ", .obj m, .lit ".", .obj q]
  let token ← A.cacheToken
  let token ← W.format token
  printTo W file [.lit "Inv. counter: ", .obj token]
  let d ← A.getDump cls
  let d ← W.unpack4 d
  printRepr W file "_abc_registry: " d.1
  printRepr W file "_abc_cache: " d.2.1
  printRepr W file "_abc_negative_cache: " d.2.2.1
  printRepr W file "_abc_negative_cache_version: " d.2.2.2
  pure W.none

/-- The inner loop of `update_abstractmethods`, Lib/abc.py:172-175: `getattr(cls, name, None)`, and the `None` is asked
like any other value. -/
def updNames (W : AWorld σ) (cls abstracts it : Ref) : Nat → AM σ Unit
  | 0 => raise .modelFuel
  | fuel + 1 => do
    match ← W.next it with
    | none => pure ()
    | some name => do
      let v ← getOpt W cls name
      let b ← isAbstract W (v.getD W.none)
      addIf W b abstracts name
      updNames W cls abstracts it fuel

/-- `for scls in cls.__bases__`, Lib/abc.py:171-175. The default `()` has no items. -/
def updBases (W : AWorld σ) (fuel : Nat) (cls abstracts it : Ref) : Nat → AM σ Unit
  | 0 => raise .modelFuel
  | n + 1 => do
    match ← W.next it with
    | none => pure ()
    | some scls => do
      match ← getOpt W scls (W.str "__abstractmethods__") with
      | none => updBases W fuel cls abstracts it n
      | some names => do
        let names ← W.iter names
        updNames W cls abstracts names fuel
        updBases W fuel cls abstracts it n

/-- `for name, value in cls.__dict__.items()`, Lib/abc.py:177-179. -/
def updOwn (W : AWorld σ) (abstracts it : Ref) : Nat → AM σ Unit
  | 0 => raise .modelFuel
  | n + 1 => do
    match ← W.next it with
    | none => pure ()
    | some item => do
      let p ← W.unpack2 item
      let b ← isAbstract W p.2
      addIf W b abstracts p.1
      updOwn W abstracts it n

/-- `update_abstractmethods`, Lib/abc.py:146-181. -/
def updateAbstractmethods (W : AWorld σ) (fuel : Nat) (cls : Ref) : AM σ Ref := do
  match ← getOpt W cls (W.str "__abstractmethods__") with
  | none => pure cls
  | some _ => do
    let abstracts ← W.newSet false
    let bases ← W.getattr cls (W.str "__bases__")
    let it ← W.iter bases
    updBases W fuel cls abstracts it fuel
    let d ← W.getattr cls (W.str "__dict__")
    let items ← callMethod W d "items" []
    let it ← W.iter items
    updOwn W abstracts it fuel
    let f ← W.frozenOf abstracts
    W.setattr cls (W.str "__abstractmethods__") f
    pure cls

end

end PyLean.CoreLibs.Operator.AbcObj
