import PyLean.CoreLibs.Abq.Model

/-!
The laws of Modules/_abc.c. A step asks the world one thing, and may end the function: `M A` is an answer or a failure, which is NULL or -1 in C. The laws give the steps in their order.
-/

namespace PyLean.CoreLibs.Abq
variable {O S : Type} [DecidableEq O]

/-- What a part of a function does: it goes on with an answer, or fails -/
abbrev M (O S A : Type) := St O S → Option A × St O S
def M.pure {A : Type} (a : A) : M O S A := fun s => (some a, s)
def M.bind {A B : Type} (m : M O S A) (f : A → M O S B) : M O S B := fun s => match m s with | (none, s) => (none, s) | (some a, s) => f a s
instance : Monad (M O S) := { pure := M.pure, bind := M.bind }
def read {A : Type} (f : St O S → A) : M O S A := fun s => (some (f s), s)
def change (f : St O S → St O S) : M O S Unit := fun s => (some (), f s)
/-- A new exception -/
def raise {A : Type} (c : Cls) (t : String) : M O S A := fun s => (none, { s with exc := some (.new c t) })
/-- A call that gives a number fails when it is below 0; else the answer is whether it is above 0 -/
def yes (W : World O S) (n : Num O) : M O S Bool := fun s => match W.num n s with | (r, s) => if r < 0 then (none, s) else (some (decide (0 < r)), s)
def found (W : World O S) (g : Get O) : M O S (Option O) := fun s => match W.look g s with | (.bad, s) => (none, s) | (.missing, s) => (some none, s) | (.found x, s) => (some (some x), s)

/-- The int of C for a yes or no, and -1 for a failure: the number r that is given has this sign -/
def Signed (r : Int × St O S) (m : Option Bool × St O S) : Prop :=
  r.2 = m.2 ∧ match m.1 with | none => r.1 < 0 | some false => r.1 = 0 | some true => 0 < r.1

/-- self._abc_impl, which has to be exactly of the type _abc_data -/
def theImpl (W : World O S) (self : O) : M O S O := do
  let impl ← W.ptr (.getAttr self "_abc_impl")
  if (← read fun s => decide (some (W.typeOf impl s.rest) = s.dataType)) then return impl
  raise .typeError "_abc_impl is set to a wrong type"

/-- Whether a weak reference to x is in a set; an x that can have none is in no set -/
def within (W : World O S) (impl : O) (f : Field) (x : O) : M O S Bool := do
  match ← read fun s => (s.dataOf impl).get f with
  | none => return false
  | some set =>
    if (← read fun s => W.size set s.rest) = 0 then return false
    let ref ← fun s => match W.ptr (.ref x none) s with
      | (none, s) => if typeErr W s then (some none, { s with exc := none }) else (none, s)
      | (some r, s) => (some (some r), s)
    match ref with
    | none => return false
    | some r => yes W (.contains set r)

/-- The set, which is made when it is NULL. When it cannot be made, *pset is NULL afterwards, also when that call had filled it. -/
def theSet (W : World O S) (impl : O) (f : Field) : M O S O := do
  match ← read fun s => (s.dataOf impl).get f with
  | some set => return set
  | none =>
    fun s => match W.ptr (.newSet none) s with
      | (none, s) => (none, s.setData impl ((s.dataOf impl).put f none))
      | (some set, s) => (some set, s.setData impl ((s.dataOf impl).put f (some set)))

/-- Puts a weak reference to x in a set, which is made when it is NULL. The reference has a callback that holds a weak reference to the set. -/
def putIn (W : World O S) (impl : O) (f : Field) (x : O) : M O S Bool := do
  let set ← theSet W impl f
  let back ← W.ptr (.ref set none)
  let callback ← W.ptr (.callback back)
  let r ← W.ptr (.ref x (some callback))
  yes W (.add set r)

def empty (W : World O S) : Option O → M O S Unit
  | none => return ()
  | some set => do let _ ← yes W (.clear set)

/-! Loops: the relation between the state before and what comes out -/

/-- name is noted when value is abstract -/
def noted (W : World O S) (abstracts name value : O) : M O S Unit := do
  let a ← fun s => match W.num (.isAbstract value) s with | (r, s) => if r < 0 then (none, s) else (some (decide (r ≠ 0)), s)
  if a then let _ ← yes W (.add abstracts name)

/-- One item of __dict__: its first two parts are the name and the value -/
def oneItem (W : World O S) (abstracts items : O) (i : Nat) : M O S Unit := do
  let it ← fun s => W.ptr (.fast (W.at_ items i s.rest)) s
  if (← read fun s => W.size it s.rest) ≠ 2 then raise .typeError "items() returned item which size is not 2"
  let name ← read fun s => W.at_ it 0 s.rest
  let value ← read fun s => W.at_ it 1 s.rest
  noted W abstracts name value
/-- The items from i on -/
inductive Items (W : World O S) (abstracts items : O) : Nat → St O S → Option Unit × St O S → Prop
  | done {i s} : ¬ i < W.size items s.rest → Items W abstracts items i s (some (), s)
  | stop {i s s'} : i < W.size items s.rest → oneItem W abstracts items i s = (none, s') → Items W abstracts items i s (none, s')
  | more {i s s' r} : i < W.size items s.rest → oneItem W abstracts items i s = (some (), s') → Items W abstracts items (i + 1) s' r → Items W abstracts items i s r

/-- One name of a base: self.name, if there is one, is looked at -/
def oneName (W : World O S) (self abstracts name : O) : M O S Unit := do
  match ← found W (.attr self (.inl name)) with
  | none => return ()
  | some value => noted W abstracts name value
/-- The names that an iterator has -/
inductive Names (W : World O S) (self abstracts it : O) : St O S → Option Unit × St O S → Prop
  | done {s s'} : W.ptr (.next it) s = (none, s') → s'.exc = none → Names W self abstracts it s (some (), s')
  | raised {s s' e} : W.ptr (.next it) s = (none, s') → s'.exc = some e → Names W self abstracts it s (none, s')
  | stop {s s' s'' x} : W.ptr (.next it) s = (some x, s') → oneName W self abstracts x s' = (none, s'') → Names W self abstracts it s (none, s'')
  | more {s s' s'' x r} : W.ptr (.next it) s = (some x, s') → oneName W self abstracts x s' = (some (), s'') → Names W self abstracts it s'' r → Names W self abstracts it s r

/-- The iterator over base.__abstractmethods__, if there is one -/
def ofBase (W : World O S) (base : O) : M O S (Option O) := do
  match ← found W (.attr base (.inr "__abstractmethods__")) with
  | none => return none
  | some names => return some (← W.ptr (.iter names))
/-- The bases, in their order -/
inductive Bases (W : World O S) (self abstracts : O) : List O → St O S → Option Unit × St O S → Prop
  | done {s} : Bases W self abstracts [] s (some (), s)
  | stop {b l s s'} : ofBase W b s = (none, s') → Bases W self abstracts (b :: l) s (none, s')
  | skip {b l s s' r} : ofBase W b s = (some none, s') → Bases W self abstracts l s' r → Bases W self abstracts (b :: l) s r
  | fails {b l s s' s'' it} : ofBase W b s = (some (some it), s') → Names W self abstracts it s' (none, s'') → Bases W self abstracts (b :: l) s (none, s'')
  | more {b l s s' s'' it r} : ofBase W b s = (some (some it), s') → Names W self abstracts it s' (some (), s'') → Bases W self abstracts l s'' r → Bases W self abstracts (b :: l) s r

/-- A new frozenset, and the items of self.__dict__ -/
def startAbstracts (W : World O S) (self : O) : M O S (O × O) := do
  let abstracts ← W.ptr (.newFrozen none)
  let ns ← W.ptr (.getAttr self "__dict__")
  let items ← W.ptr (.items ns)
  return (abstracts, items)
/-- The bases, which have to be a tuple -/
def theBases (W : World O S) (self : O) : M O S (List O) := do
  let bases ← W.ptr (.getAttr self "__bases__")
  if W.isTuple bases then read fun s => tuple W bases s.rest
  else raise .typeError "__bases__ is not tuple"
/-- self.__abstractmethods__ is set to the frozenset of the abstract names -/
inductive Abstracts (W : World O S) (self : O) (s : St O S) : Option Unit × St O S → Prop
  | start {s1} : startAbstracts W self s = (none, s1) → Abstracts W self s (none, s1)
  | items {s1 a i s2} : startAbstracts W self s = (some (a, i), s1) → Items W a i 0 s1 (none, s2) → Abstracts W self s (none, s2)
  | noBases {s1 a i s2 s3} : startAbstracts W self s = (some (a, i), s1) → Items W a i 0 s1 (some (), s2) → theBases W self s2 = (none, s3) → Abstracts W self s (none, s3)
  | bases {s1 a i s2 s3 l s4} : startAbstracts W self s = (some (a, i), s1) → Items W a i 0 s1 (some (), s2) → theBases W self s2 = (some l, s3) → Bases W self a l s3 (none, s4) → Abstracts W self s (none, s4)
  | set {s1 a i s2 s3 l s4 r s5} : startAbstracts W self s = (some (a, i), s1) → Items W a i 0 s1 (some (), s2) → theBases W self s2 = (some l, s3) → Bases W self a l s3 (some (), s4) →
      W.num (.setAttr self "__abstractmethods__" a) s4 = (r, s5) → Abstracts W self s (if r < 0 then none else some (), s5)

/-- A new _abc_data, with no sets and the version of now -/
def fresh (W : World O S) (hasState : O → Bool) (type : O) : M O S O := do
  let self ← W.ptr (.alloc type)
  if hasState type then
    change fun s => { s with data := (self, ⟨none, none, none, s.counter⟩) :: s.data.filter (·.1 ≠ self) }
    return self
  fun s => (none, s)

/-- The bits 5 and 6 of a C long, two's complement -/
def seqBit (v : Int) : Bool := v / 32 % 2 = 1
def mapBit (v : Int) : Bool := v / 64 % 2 = 1
/-- __abc_tpflags__ is taken out of the __dict__ of a class, and the flag that it has is set -/
def takeFlags (W : World O S) (self : O) : M O S O := do
  if W.isType self then
    match ← found W (.pop self) with
    | none => return W.pyNone
    | some flags =>
      if W.isExactInt flags then
        let v ← fun s => match W.num (.asLong flags) s with | (v, s) => if v = -1 ∧ s.exc ≠ none then (none, s) else (some v, s)
        if seqBit v && mapBit v then raise .typeError "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING"
        change (W.eff (.flags self (if seqBit v then 32 else if mapBit v then 64 else 0)))
      return W.pyNone
  else return W.pyNone

/-- After the abstract names: the new _abc_data is self._abc_impl, and the flags are taken -/
def setUp (W : World O S) (hasState : O → Bool) (self type : O) : M O S O := do
  let data ← fresh W hasState type
  let _ ← yes W (.setAttr self "_abc_impl" data)
  takeFlags W self

/-- register(): what is refused, what is already so, and what is done -/
def enter (W : World O S) (self subclass : O) : M O S O := do
  if W.isType subclass then
    if ← yes W (.isSubclass subclass self) then return subclass
    if ← yes W (.isSubclass self subclass) then raise .runtimeError "Refusing to create an inheritance cycle"
    let impl ← theImpl W self
    let _ ← putIn W impl .registry subclass
    change fun s => { s with counter := (s.counter + 1) % 18446744073709551616 }
    if W.isType self then
      change fun s => if W.collection self s.rest = 0 then s else W.eff (.flagsBelow subclass 96 (W.collection self s.rest)) s
    return subclass
  else raise .typeError "Can only register classes"

/-- x.__class__, and the type of x when it has none -/
def classOf (W : World O S) (x : O) : M O S O := do
  match ← found W (.attr x (.inr "__class__")) with
  | some c => return c
  | none => read fun s => W.typeOf x s.rest

/-- isinstance(): instance.__class__ and, when it says no and is another, the type -/
def ofInstance (W : World O S) (self x : O) : M O S O := do
  let impl ← theImpl W self
  let subclass ← classOf W x
  if ← within W impl .cache subclass then return W.pyTrue
  let type ← read fun s => W.typeOf x s.rest
  if type = subclass then
    if (← read fun s => decide ((s.dataOf impl).version = s.counter)) then
      if ← within W impl .negative subclass then return W.pyFalse
    W.ptr (.call self "__subclasscheck__" subclass)
  else
    let result ← W.ptr (.call self "__subclasscheck__" subclass)
    let t ← fun s => match W.num (.isTrue result) s with | (t, s) => if t = -1 then (none, s) else (some (decide (t ≠ 0)), s)
    if t then return result
    W.ptr (.call self "__subclasscheck__" type)

/-- An answer that is kept in a cache -/
def kept (W : World O S) (impl subclass : O) (b : Bool) : M O S O := do
  let _ ← putIn W impl (if b then .cache else .negative) subclass
  return if b then W.pyTrue else W.pyFalse

/-- The registered classes that are alive, in the order of the copy: the first one of which subclass is a subclass is the answer True, `none` is no answer -/
def ofRegistered (W : World O S) (impl subclass : O) : List O → M O S (Option O)
  | [] => return none
  | w :: l => do
    match ← found W (.deref w) with
    | none => ofRegistered W impl subclass l
    | some c => if ← yes W (.isSubclass subclass c) then return some (← kept W impl subclass true) else ofRegistered W impl subclass l
/-- subclass itself is registered: this is not kept in the cache -/
def viaRegistry (W : World O S) (impl subclass : O) : M O S (Option O) := do
  if ← within W impl .registry subclass then return some W.pyTrue
  match ← read fun s => (s.dataOf impl).registry with
  | none => return none
  | some registry => do
    let copy ← W.ptr (.newFrozen (some registry))
    ofRegistered W impl subclass (W.entries copy)

/-- After the caches: the hook, the real inheritance, and the registry; an answer, or the list of self.__subclasses__() -/
def asked (W : World O S) (self subclass impl : O) : M O S (O ⊕ O) := do
  let ok ← W.ptr (.call self "__subclasshook__" subclass)
  if ok = W.pyTrue then return .inl (← kept W impl subclass true)
  if ok = W.pyFalse then return .inl (← kept W impl subclass false)
  if ok = W.notImplemented then
    if (← read fun s => W.isSubtype subclass self s.rest) then return .inl (← kept W impl subclass true)
    match ← viaRegistry W impl subclass with
    | some answer => return .inl answer
    | none =>
      let l ← W.ptr (.subclasses self)
      if W.isList l then return .inr l
      raise .typeError "__subclasses__() must return a list"
  else raise .assertionError "__subclasshook__ must return either False, True, or NotImplemented"
/-- The caches: an answer, or self._abc_impl. A negative cache of an older version is emptied and not asked. -/
def cached (W : World O S) (self subclass : O) : M O S (O ⊕ O) := do
  if W.isType subclass then
    let impl ← theImpl W self
    if ← within W impl .cache subclass then return .inl W.pyTrue
    let now ← read fun s => s.counter
    if (← read fun s => decide ((s.dataOf impl).version < now)) then
      empty W (← read fun s => (s.dataOf impl).negative)
      change fun s => s.setData impl { s.dataOf impl with version := now }
      return .inr impl
    if ← within W impl .negative subclass then return .inl W.pyFalse
    return .inr impl
  else raise .typeError "issubclass() arg 1 must be a class"

/-- The i-th of the subclasses -/
def oneBelow (W : World O S) (subclass l : O) (i : Nat) : M O S Bool := do
  let c ← W.ptr (.item l i)
  yes W (.isSubclass subclass c)
/-- The subclasses from i on -/
inductive Below (W : World O S) (impl subclass l : O) : Nat → St O S → Option O × St O S → Prop
  | no {i s} : ¬ i < W.size l s.rest → Below W impl subclass l i s (kept W impl subclass false s)
  | fails {i s s'} : i < W.size l s.rest → oneBelow W subclass l i s = (none, s') → Below W impl subclass l i s (none, s')
  | yes {i s s'} : i < W.size l s.rest → oneBelow W subclass l i s = (some true, s') → Below W impl subclass l i s (kept W impl subclass true s')
  | more {i s s' r} : i < W.size l s.rest → oneBelow W subclass l i s = (some false, s') → Below W impl subclass l (i + 1) s' r → Below W impl subclass l i s r

/-- issubclass() -/
def SubclassSays (W : World O S) (self subclass : O) (s : St O S) (r : Option O × St O S) : Prop :=
  match cached W self subclass s with
  | (none, s1) => r = (none, s1)
  | (some (.inl answer), s1) => r = (some answer, s1)
  | (some (.inr impl), s1) => match asked W self subclass impl s1 with
    | (none, s2) => r = (none, s2)
    | (some (.inl answer), s2) => r = (some answer, s2)
    | (some (.inr l), s2) => Below W impl subclass l 0 s2 r

/-- _abc_init() -/
def InitSays (W : World O S) (hasState : O → Bool) (self type : O) (s : St O S) (r : Option O × St O S) : Prop :=
  (∃ s1, Abstracts W self s (none, s1) ∧ r = (none, s1)) ∨ ∃ s1, Abstracts W self s (some (), s1) ∧ s1.dataType = some type ∧ r = setUp W hasState self type s1

/-- What a function with a loop gives: with each bound that is enough it is r -/
def Ends {A : Type} (f : Nat → Option A) (r : A) : Prop := ∃ n, ∀ m, n ≤ m → f m = some r
/-- A bound that is not enough gives `none`, one that is gives what the law says, and one is enough when the loops end -/
def Loops {A : Type} (f : Nat → Option A) (says : A → Prop) : Prop := (∀ n r, f n = some r → says r) ∧ ∀ r, says r → Ends f r

def ofInt (r : Int × St O S) (m : Option Unit × St O S) : Prop := r = (if m.1 = none then -1 else 0, m.2)

structure Fns (O S : Type) where
  moduleState : World O S → O → O
  counter : St O S → Nat
  increment : St O S → St O S
  version : O → St O S → Nat
  setVersion : O → Nat → St O S → St O S
  new : World O S → (O → Bool) → O → St O S → Option O × St O S
  impl : World O S → O → St O S → Option O × St O S
  inSet : World O S → O → Field → O → St O S → Int × St O S
  destroy : World O S → O → O → St O S → Option O × St O S
  add : World O S → O → Field → O → St O S → Int × St O S
  resetRegistry : World O S → O → St O S → Option O × St O S
  resetCaches : World O S → O → St O S → Option O × St O S
  dump : World O S → Bool → O → St O S → Option O × St O S
  abstracts : World O S → Nat → O → St O S → Option (Int × St O S)
  init : World O S → Nat → (O → Bool) → O → St O S → Option (Option O × St O S)
  register : World O S → O → O → St O S → Option O × St O S
  instancecheck : World O S → O → O → St O S → Option O × St O S
  checkRegistry : World O S → O → O → St O S → (Int × Option O) × St O S
  subclasscheck : World O S → Nat → O → O → St O S → Option (Option O × St O S)
  token : World O S → St O S → Option O × St O S
  exec : World O S → O → St O S → Int × St O S
  pyInit : World O S → St O S → Option O × St O S

def fns : Fns O S := ⟨moduleState_, counter_, increment_, version_, setVersion_, new_, impl_, inSet_, destroy_, add_, resetRegistry_, resetCaches_, dump_, abstracts_, init_, register_, instancecheck_, checkRegistry_, subclasscheck_, token_, exec_, pyInit_⟩

structure Law (F : Fns O S) : Prop where
  moduleState : ∀ W m, F.moduleState W m = W.moduleState m
  counter : ∀ s, F.counter s = s.counter
  increment : ∀ s, F.increment s = { s with counter := (s.counter + 1) % 18446744073709551616 }
  version : ∀ i s, F.version i s = (s.dataOf i).version
  setVersion : ∀ i v s, F.setVersion i v s = s.setData i { s.dataOf i with version := v }
  new : ∀ W h t s, F.new W h t s = fresh W h t s
  impl : ∀ W o s, F.impl W o s = theImpl W o s
  inSet : ∀ W i f x s, Signed (F.inSet W i f x s) (within W i f x s)
  destroy : ∀ W w r s, match W.alive w s.rest with
    | none => F.destroy W w r s = (some W.pyNone, s)
    | some set => match W.num (.discard set r) s with | (n, s1) => F.destroy W w r s = (if n < 0 then none else some W.pyNone, s1)
  add : ∀ W i f x s, Signed (F.add W i f x s) (putIn W i f x s)
  resetRegistry : ∀ W o s, F.resetRegistry W o s = (do let i ← theImpl W o; empty W (← read fun s => (s.dataOf i).registry); return W.pyNone : M O S O) s
  resetCaches : ∀ W o s, F.resetCaches W o s = (do
    let i ← theImpl W o
    let d ← read fun s => s.dataOf i
    empty W d.cache
    empty W d.negative
    return W.pyNone : M O S O) s
  dump : ∀ (W : World O S) (b : Bool) (o : O) (s : St O S), match theImpl W o s with
    | (none, s1) => F.dump W b o s = (none, s1)
    | (some i, s1) =>
      let copy (f : Field) (s : St O S) := W.ptr (.newSet ((s.dataOf i).get f)) s
      if b then ∃ n c r s2 s3 s4, copy .negative s1 = (n, s2) ∧ copy .cache s2 = (c, s3) ∧ copy .registry s3 = (r, s4) ∧ F.dump W b o s = W.ptr (.pack r c n (s1.dataOf i).version) s4
      else ∃ n c r s2 s3 s4, copy .registry s1 = (r, s2) ∧ copy .cache s2 = (c, s3) ∧ copy .negative s3 = (n, s4) ∧ F.dump W b o s = W.ptr (.pack r c n (s4.dataOf i).version) s4
  abstracts : ∀ W o s, Loops (fun n => F.abstracts W n o s) fun r => ∃ m, Abstracts W o s m ∧ ofInt r m
  init : ∀ W h o t s, (∀ s1, Abstracts W o s (some (), s1) → s1.dataType = some t) → Loops (fun n => F.init W n h o s) (InitSays W h o t s)
  register : ∀ W o c s, F.register W o c s = enter W o c s
  instancecheck : ∀ W o x s, F.instancecheck W o x s = ofInstance W o x s
  checkRegistry : ∀ W i c s, match viaRegistry W i c s with
    | (none, s1) => F.checkRegistry W i c s = ((-1, none), s1)
    | (some none, s1) => F.checkRegistry W i c s = ((0, none), s1)
    | (some (some a), s1) => F.checkRegistry W i c s = ((1, some a), s1)
  subclasscheck : ∀ W o c s, Loops (fun n => F.subclasscheck W n o c s) (SubclassSays W o c s)
  token : ∀ W s, F.token W s = W.ptr (.int s.counter) s
  exec : ∀ (W : World O S) (m : O) (s : St O S), match W.ptr (.typeSpec m) { s with counter := 0 } with | (t, s1) => F.exec W m s = (if t = none then -1 else 0, { s1 with dataType := t })
  pyInit : ∀ W s, F.pyInit W s = W.ptr .moduleDef s

end PyLean.CoreLibs.Abq
