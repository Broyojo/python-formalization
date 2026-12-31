import PyLean.CoreLibs.Tal.Model

/-! What each function of the second part of Objects/typevarobject.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Tal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Gal (Made)
open PyLean.CoreLibs.Tva (Al LazyAt KindAt UnpackAt TypingAt CallerAt NameAt)

structure Fns where
  contains : ∀ {O E S : Type} [DecidableEq O], World O E S → O → S → Bool
  unpackAll : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  getValue : ∀ {O E S : Type}, World O E S → O → L E S O
  repr : ∀ {O E S : Type}, World O E S → O → L E S O
  value : ∀ {O E S : Type}, World O E S → O → L E S O
  evValue : ∀ {O E S : Type}, World O E S → O → L E S O
  parameters : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  typeParams : ∀ {O E S : Type}, World O E S → O → L E S O
  module : ∀ {O E S : Type}, World O E S → O → L E S O
  setModule : ∀ {O E S : Type}, World O E S → O → Option O → L E S Unit
  checkParams : ∀ {O E S : Type} [DecidableEq O], World O E S → Option O → L E S (Option O)
  convert : ∀ {O E S : Type} [DecidableEq O], World O E S → Option O → S → Option O
  alloc : ∀ {O E S : Type}, World O E S → O → O → Option O → Option O → Option O → Option O → L E S O
  reduce : ∀ {O E S : Type}, World O E S → O → L E S O
  subscript : ∀ {O E S : Type}, World O E S → O → O → L E S O
  newImpl : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Option O → Option O → L E S O
  new : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Option O → Option O → L E S O
  make : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → O → L E S O
  callArgs : ∀ {O E S : Type}, World O E S → String → O → O → Option O → L E S O
  initSubclass : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S O
  classGetitem : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S O
  subscriptGeneric : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
def fns : Fns where
  contains := contains_
  unpackAll := unpackAll_
  getValue := getValue_
  repr := repr_
  value := value_
  evValue := evValue_
  parameters := parameters_
  typeParams := typeParams_
  module := module_
  setModule := setModule_
  checkParams := checkParams_
  convert := convert_
  alloc := alloc_
  reduce := reduce_
  subscript := subscript_
  newImpl := newImpl_
  new := new_
  make := make_
  callArgs := callArgs_
  initSubclass := initSubclass_
  classGetitem := classGetitem_
  subscriptGeneric := subscriptGeneric_

section
variable {O E S α β : Type}
/-- Each item in its order: typing.Unpack[p] for a TypeVarTuple p, any other one itself -/
def EachAt (W : World O E S) : List O → S → Res E S β → (List O → S → Prop) → Prop
  | [], s, _, K => K [] s
  | p :: l, s, y, K => (W.typeOf p s = W.tvtType → UnpackAt W.toWorld p s y fun q s => EachAt W l s y fun r s => K (q :: r) s) ∧ (W.typeOf p s ≠ W.tvtType → EachAt W l s y fun r s => K (p :: r) s)
/-- The tuple itself when no item is a TypeVarTuple, else a new one -/
def UnpackedAt (W : World O E S) (params : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := ((∀ p ∈ W.items params s, W.typeOf p s ≠ W.tvtType) → K params s) ∧ ((∃ p ∈ W.items params s, W.typeOf p s = W.tvtType) → EachAt W (W.items params s) s y fun l s => Made (W.newTuple l s) K)
/-- A value that is there is given, else the function is called and its answer kept, over one that came meanwhile; behind an exception everything stays as it is. -/
def ValueAt (W : World O E S) (x : O) (s : S) (y : Res E S O) : Prop := (∀ v, (W.al x s).value = some v → y = (.ok v, s)) ∧ ∀ f, (W.al x s).value = none → (W.al x s).compute = some f →
  Ask (W.callNoArgs f s) y fun v s => y = (.ok v, W.putAl x { W.al x s with value := some v } s)
/-- The default of a type parameter, by its class; it is computed and kept as `__default__` does it. -/
def DefaultAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := KindAt W.toWorld x s W.typevarType
  (LazyAt W.toWorld (W.tv x s).dflt (W.tv x s).evDflt (fun v s => W.putTv x { W.tv x s with dflt := v } s) s y (K W.noDefault s) K)
  (LazyAt W.toWorld (W.ps x s).dflt (W.ps x s).evDflt (fun v s => W.putPs x { W.ps x s with dflt := v } s) s y (K W.noDefault s) K)
  (Ask (W.repr x s) y fun r s => y = (.error (.new "TypeError" ("Expected a type param, got " ++ r)), s))
/-- The type parameters in their order; `seen` says that an earlier one has a default. -/
def ChecksAt (W : World O E S) : List O → Bool → S → Res E S β → (S → Prop) → Prop
  | [], _, s, _, K => K s
  | p :: l, seen, s, y, K => DefaultAt W p s y fun d s => (d ≠ W.noDefault → ChecksAt W l true s y K) ∧ (d = W.noDefault → (seen = false → ChecksAt W l false s y K) ∧
    (seen = true → Ask (W.repr p s) y fun r s => y = (.error (.new "TypeError" ("non-default type parameter '" ++ r ++ "' follows default type parameter")), s)))
/-- No type parameters, and an empty tuple, are NULL. -/
def CheckedAt (W : World O E S) (params : Option O) (s : S) (y : Res E S β) (K : Option O → S → Prop) : Prop := Opt params (K none s) fun p => (W.items p s = [] → K none s) ∧ (W.items p s ≠ [] → ChecksAt W (W.items p s) false s y (K (some p)))
/-- The checks in their order: type_params is a tuple, its items, the qualname; then the new alias with the value, and with the name for a qualname that is None or left out -/
def NewAt (W : World O E S) (name value : O) (params qualname : Option O) (s : S) (y : Res E S O) : Prop :=
  ((∃ p, params = some p ∧ W.isTuple p s = false) → y = (.error (.new "TypeError" "type_params must be a tuple"), s)) ∧ ((∀ p, params = some p → W.isTuple p s = true) → CheckedAt W params s y fun c s =>
    (qualname = none ∨ qualname = some W.none → CallerAt W.toWorld s fun m => Made (W.newAl ⟨name, name, c, none, some value, some m⟩ s) fun x s => y = (.ok x, s)) ∧
    ∀ q, qualname = some q → q ≠ W.none → (W.isStr q s = false → y = (.error (.new "TypeError" "qualname must be a string"), s)) ∧ (W.isStr q s = true → CallerAt W.toWorld s fun m => Made (W.newAl ⟨name, q, c, none, some value, some m⟩ s) fun x s => y = (.ok x, s)))
/-- typing.NAME(cls, *args, **kw) -/
def ArgsAt (W : World O E S) (name : String) (cls args : O) (kw : Option O) (s : S) (y : Res E S O) : Prop := Ask (W.imp "typing" s) y fun m s => Ask (W.getAttrString m name s) y fun f s => Made (W.newTuple (cls :: W.items args s) s) fun t s => Ask (W.callKw f t kw s) y fun r s => y = (.ok r, s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  contains : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s, F.contains W p s = true ↔ ∃ x ∈ W.items p s, W.typeOf x s = W.tvtType
  unpackAll : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s y, UnpackedAt W p s y (fun r s => y = (.ok r, s)) ↔ Gives (F.unpackAll W p) s y
  /-- An alias has a value, or a function that computes it. -/
  getValue : ∀ {O E S : Type} (W : World O E S) x s y, ((W.al x s).value ≠ none ∨ (W.al x s).compute ≠ none) → (ValueAt W x s y ↔ Gives (F.getValue W x) s y)
  repr : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (W.al x s).qualname, s) ↔ Gives (F.repr W x) s y
  value : ∀ {O E S : Type} (W : World O E S) x s y, ((W.al x s).value ≠ none ∨ (W.al x s).compute ≠ none) → (ValueAt W x s y ↔ Gives (F.value W x) s y)
  evValue : ∀ {O E S : Type} (W : World O E S) x s y, ((W.al x s).value ≠ none ∨ (W.al x s).compute ≠ none) →
    (((∀ f, (W.al x s).compute = some f → y = (.ok f, s)) ∧ ∀ v, (W.al x s).compute = none → (W.al x s).value = some v → Made (W.newConst v s) fun c s => y = (.ok c, s)) ↔ Gives (F.evValue W x) s y)
  parameters : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, Opt (W.al x s).params (Made (W.newTuple [] s) fun t s => y = (.ok t, s)) (fun p => UnpackedAt W p s y fun r s => y = (.ok r, s)) ↔ Gives (F.parameters W x) s y
  typeParams : ∀ {O E S : Type} (W : World O E S) x s y, Opt (W.al x s).params (Made (W.newTuple [] s) fun t s => y = (.ok t, s)) (fun p => y = (.ok p, s)) ↔ Gives (F.typeParams W x) s y
  /-- What was set or what the constructor found; else the module of the function; else None -/
  module : ∀ {O E S : Type} (W : World O E S) x s y, Opt (W.al x s).module (Opt (W.al x s).compute (y = (.ok W.none, s)) fun f => Opt (W.fnModule f s) (y = (.ok W.none, s)) fun m => y = (.ok m, s)) (fun m => y = (.ok m, s)) ↔ Gives (F.module W x) s y
  /-- Any object is taken; NULL is `del`, which never fails. -/
  setModule : ∀ {O E S : Type} (W : World O E S) x v s y, y = (.ok (), W.putAl x { W.al x s with module := v } s) ↔ Gives (F.setModule W x v) s y
  checkParams : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s y, CheckedAt W p s y (fun r s => y = (.ok r, s)) ↔ Gives (F.checkParams W p) s y
  convert : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s, (F.convert W p s = none ↔ p = none ∨ p = some W.none ∨ ∃ t, p = some t ∧ W.isTuple t s = true ∧ W.items t s = []) ∧ (F.convert W p s ≠ none → F.convert W p s = p)
  alloc : ∀ {O E S : Type} (W : World O E S) n q p c v m s y, Made (W.newAl ⟨n, q, p, c, v, m⟩ s) (fun x s => y = (.ok x, s)) ↔ Gives (F.alloc W n q p c v m) s y
  reduce : ∀ {O E S : Type} (W : World O E S) x s y, y = (.ok (W.al x s).name, s) ↔ Gives (F.reduce W x) s y
  subscript : ∀ {O E S : Type} (W : World O E S) x a s y, (((W.al x s).params = none → y = (.error (.new "TypeError" "Only generic type aliases are subscriptable"), s)) ∧ ((W.al x s).params ≠ none → Ask (W.genericAlias x a s) y fun r s => y = (.ok r, s))) ↔ Gives (F.subscript W x a) s y
  newImpl : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) n v p q s y, NewAt W n v p q s y ↔ Gives (F.newImpl W n v p q) s y
  new : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) n v p q s y, NameAt W.toWorld "typealias" n s y (NewAt W n v p q s y) ↔ Gives (F.new W n v p q) s y
  /-- The function is kept and not called; there is no module of its own. -/
  make : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) n p f s y, ((p = W.none ∨ (W.isTuple p s = true ∧ W.items p s = []) → Made (W.newAl ⟨n, W.codeName f s, none, some f, none, none⟩ s) fun x s => y = (.ok x, s)) ∧
    (¬(p = W.none ∨ (W.isTuple p s = true ∧ W.items p s = [])) → Made (W.newAl ⟨n, W.codeName f s, some p, some f, none, none⟩ s) fun x s => y = (.ok x, s))) ↔ Gives (F.make W n p f) s y
  callArgs : ∀ {O E S : Type} (W : World O E S) n c a k s y, ArgsAt W n c a k s y ↔ Gives (F.callArgs W n c a k) s y
  initSubclass : ∀ {O E S : Type} (W : World O E S) c a k s y, ArgsAt W "_generic_init_subclass" c a k s y ↔ Gives (F.initSubclass W c a k) s y
  classGetitem : ∀ {O E S : Type} (W : World O E S) c a k s y, ArgsAt W "_generic_class_getitem" c a k s y ↔ Gives (F.classGetitem W c a k) s y
  subscriptGeneric : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s y, Opt (W.generic s) (y = (.error (.new "SystemError" "Cannot find Generic type"), s)) (fun g => UnpackedAt W p s y fun p s => TypingAt W.toWorld "_GenericAlias" [g, p] s y fun r s => y = (.ok r, s)) ↔ Gives (F.subscriptGeneric W p) s y
end PyLean.CoreLibs.Tal
