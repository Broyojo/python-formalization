import PyLean.CoreLibs.Gal.Model

/-! What each function of Objects/genericaliasobject.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Gal

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

structure Fns where
  typeRepr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S String
  reprList : ∀ {O E S : Type} [DecidableEq O], World O E S → O → String → L E S String
  repr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S String
  tupleIndex : ∀ {O : Type} [DecidableEq O], Buf O → Nat → O → Int
  tupleAdd : ∀ {O : Type} [DecidableEq O], Buf O → Nat → O → Buf O × Nat
  tupleExtend : ∀ {O : Type}, Buf O → Nat → List O → Option (Buf O × Nat)
  makeParams : ∀ {O E S : Type} [DecidableEq O], World O E S → Nat → O → L E S O
  subsTvars : ∀ {O E S : Type} [DecidableEq O], World O E S → O → List O → List O → L E S O
  isUnpacked : ∀ {O E S : Type}, World O E S → O → L E S Bool
  unpackedArgs : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S (Option O)
  unpackArgs : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  subs : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → O → O → L E S O
  getitem : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  hash : ∀ {O E S : Type}, World O E S → O → L E S Int
  origClass : ∀ {O E S : Type}, World O E S → O → O → L E S O
  call : ∀ {O E S : Type}, World O E S → O → O → Option O → L E S O
  vectorcall : ∀ {O E S : Type}, World O E S → O → List O → Nat → Option O → L E S O
  getattro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  compare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  mroEntries : ∀ {O E S : Type}, World O E S → O → O → L E S O
  instancecheck : ∀ {O E S : Type}, World O E S → O → O → L E S O
  subclasscheck : ∀ {O E S : Type}, World O E S → O → O → L E S O
  reduce : ∀ {O E S : Type}, World O E S → O → L E S O
  dir : ∀ {O E S : Type}, World O E S → O → L E S O
  paramsHeld : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  parameters : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  tupleArgs : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  setup : ∀ {O E S : Type}, World O E S → O → O → L E S (Ga O)
  new : ∀ {O E S : Type}, World O E S → O → List O → List (String × O) → L E S O
  generic : ∀ {O E S : Type}, World O E S → O → O → L E S O
  iternext : ∀ {O E S : Type}, World O E S → O → L E S O
  iterReduce : ∀ {O E S : Type}, World O E S → O → L E S O
  iter : ∀ {O E S : Type}, World O E S → O → L E S O
  dealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
def fns : Fns where
  typeRepr := typeRepr_
  reprList := reprList_
  repr := repr_
  tupleIndex := tupleIndex_
  tupleAdd := tupleAdd_
  tupleExtend := tupleExtend_
  makeParams := makeParams_
  subsTvars := subsTvars_
  isUnpacked := isUnpacked_
  unpackedArgs := unpackedArgs_
  unpackArgs := unpackArgs_
  subs := subs_
  getitem := getitem_
  hash := hash_
  origClass := origClass_
  call := call_
  vectorcall := vectorcall_
  getattro := getattro_
  compare := compare_
  mroEntries := mroEntries_
  instancecheck := instancecheck_
  subclasscheck := subclasscheck_
  reduce := reduce_
  dir := dir_
  paramsHeld := paramsHeld_
  parameters := parameters_
  tupleArgs := tupleArgs_
  setup := setup_
  new := new_
  generic := generic_
  iternext := iternext_
  iterReduce := iterReduce_
  iter := iter_
  dealloc := dealloc_

section
variable {O E S α β : Type}
/-- The step gives a and the state s: a new object. -/
def Made (r : α × S) (K : α → S → Prop) : Prop := ∀ a s, r = (a, s) → K a s

/-! ### Texts -/
/-- The name of what looks like a class: MODULE.QUALNAME, without the module for builtins; the repr() of what has no __qualname__, or no __module__, or None as __module__ -/
def NameAt (W : World O E S) (p : O) (s : S) (y : Res E S β) (K : String → S → Prop) : Prop :=
  Ask (W.getOpt p "__qualname__" s) y fun q s => Opt q (Ask (W.repr p s) y K) fun q => Ask (W.getOpt p "__module__" s) y fun m s => Opt m (Ask (W.repr p s) y K) fun m => (m = W.none → Ask (W.repr p s) y K) ∧
    (m ≠ W.none → (W.isStr m s = true ∧ W.text m s = "builtins" → Ask (W.strOf q s) y K) ∧ (¬(W.isStr m s = true ∧ W.text m s = "builtins") → Ask (W.strOf m s) y fun a s => Ask (W.strOf q s) y fun b s => K (a ++ "." ++ b) s))
/-- `...`, None for the class of None, the repr() of what has both __origin__ and __args__, else the name -/
def TextAt (W : World O E S) (p : O) (s : S) (y : Res E S β) (K : String → S → Prop) : Prop := (p = W.ellipsis → K "..." s) ∧ (p ≠ W.ellipsis → (p = W.noneType → K "None" s) ∧ (p ≠ W.noneType →
  Ask (W.hasAttr p "__origin__" s) y fun o s => (o = false → NameAt W p s y K) ∧ (o = true → Ask (W.hasAttr p "__args__" s) y fun a s => (a = false → NameAt W p s y K) ∧ (a = true → Ask (W.repr p s) y K))))
/-- The texts of n items of a list from item i on; each is read when its turn comes, and one that is no longer there is an IndexError. -/
def ItemsAt (W : World O E S) (p : O) : Nat → Nat → S → Res E S β → (List String → S → Prop) → Prop
  | 0, _, s, _, K => K [] s
  | n + 1, i, s, y, K => Opt (W.items p s)[i]? (y = (.error (.new "IndexError" "list index out of range"), s)) fun x => TextAt W x s y fun t s => ItemsAt W p n (i + 1) s y fun ts s => K (t :: ts) s
def commas : List String → String | [] => "" | [t] => t | t :: l => t ++ ", " ++ commas l
/-- An argument: a list itself is written with the texts of its items between brackets. -/
def ArgAt (W : World O E S) (p : O) (s : S) (y : Res E S β) (K : String → S → Prop) : Prop := (W.exactList p s = true → ItemsAt W p (W.items p s).length 0 s y fun ts s => K ("[" ++ commas ts ++ "]") s) ∧ (W.exactList p s = false → TextAt W p s y K)
def ArgsAt (W : World O E S) : List O → S → Res E S β → (List String → S → Prop) → Prop
  | [], s, _, K => K [] s
  | p :: l, s, y, K => ArgAt W p s y fun t s => ArgsAt W l s y fun ts s => K (t :: ts) s

/-! ### The type variables of the arguments -/
/-- Those of l that are not there already go to the end, each once. -/
def fresh [DecidableEq O] : List O → List O → List O
  | acc, [] => acc
  | acc, x :: l => if x ∈ acc then fresh acc l else fresh (acc ++ [x]) l
/-- The items: a list, or a subclass of list, is made a tuple of first. -/
def SeqAt (W : World O E S) (a : O) (s : S) (y : Res E S β) (K : List O → S → Prop) : Prop := (W.isList a s = true → Ask (W.seq a s) y K) ∧ (W.isList a s = false → K (W.items a s) s)
/-- The arguments in turn; acc has the variables found so far, and R says what the function gives for a tuple or a list. A class has none, what has __typing_subst__ is one, any other has those of its __parameters__, if this is a tuple; a tuple or a list without __parameters__ is looked through. -/
def FindAt [DecidableEq O] (W : World O E S) (R : O → S → Res E S O → Prop) : List O → List O → S → Res E S β → (List O → S → Prop) → Prop
  | [], acc, s, _, K => K acc s
  | t :: l, acc, s, y, K => (W.isType t s = true → FindAt W R l acc s y K) ∧ (W.isType t s = false → Ask (W.hasAttr t "__typing_subst__" s) y fun r s => (r = true → FindAt W R l (fresh acc [t]) s y K) ∧ (r = false →
      Ask (W.getOpt t "__parameters__" s) y fun sub s =>
        (sub = none ∧ (W.isTuple t s = true ∨ W.isList t s = true) → Behind (R t s) y fun p s => (W.isTuple p s = true → FindAt W R l (fresh acc (W.items p s)) s y K) ∧ (W.isTuple p s = false → FindAt W R l acc s y K)) ∧
        (¬(sub = none ∧ (W.isTuple t s = true ∨ W.isList t s = true)) → Opt sub (FindAt W R l acc s y K) fun p => (W.isTuple p s = true → FindAt W R l (fresh acc (W.items p s)) s y K) ∧ (W.isTuple p s = false → FindAt W R l acc s y K))))
def MakeAt [DecidableEq O] (W : World O E S) (R : Nat × O → S → Res E S O → Prop) (a : Nat × O) (s : S) (y : Res E S O) : Prop :=
  Ask (W.enter a.1 s) y fun _ s => SeqAt W a.2 s y fun l s => FindAt W (fun t => R (a.1 + 1, t)) l [] s y fun r s => Made (W.newTuple r s) fun p s => y = (.ok p, s)

/-! ### Substitution -/
/-- The value of x, when it is one of the parameters -/
def bound {γ : Type} [DecidableEq O] : List O → List γ → O → Option γ
  | p :: ps, v :: vs, x => if p = x then some v else bound ps vs x
  | _, _, _ => none
/-- What comes in the place of the parameters l of an argument: the value of each; the items of the value for a TypeVarTuple (what can be iterated) whose value is a tuple; itself for one that is no parameter here. -/
def picked [DecidableEq O] (W : World O E S) (ps vs : List O) (s : S) : List O → List O
  | [] => []
  | x :: l => (match bound ps vs x with | none => [x] | some v => if W.hasIter x s = true ∧ W.isTuple v s = true then W.items v s else [v]) ++ picked W ps vs s l
def TvarsAt [DecidableEq O] (W : World O E S) (ps vs : List O) (obj : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop :=
  Ask (W.getOpt obj "__parameters__" s) y fun p s => Opt p (K obj s) fun p => (W.isTuple p s = true ∧ W.items p s ≠ [] → Made (W.newTuple (picked W ps vs s (W.items p s)) s) fun t s => Ask (W.getItem obj t s) y K) ∧
    (¬(W.isTuple p s = true ∧ W.items p s ≠ []) → K obj s)
def UnpackedAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop := (W.isType x s = true → K false s) ∧ (W.isType x s = false →
  Ask (W.getOpt x "__typing_is_unpacked_typevartuple__" s) y fun t s => Opt t (K false s) fun t => Ask (W.isTrue t s) y K)
/-- The arguments of `*tuple[...]`; for any other object its __typing_unpacked_tuple_args__, unless this is None -/
def TupleArgsAt (W : World O E S) (x : O) (s : S) (y : Res E S β) (K : Option O → S → Prop) : Prop :=
  (W.isAlias x s = true ∧ (W.alias x s).starred = true ∧ (W.alias x s).origin = W.tupleType → K (some (W.alias x s).args) s) ∧ (¬(W.isAlias x s = true ∧ (W.alias x s).starred = true ∧ (W.alias x s).origin = W.tupleType) →
    Ask (W.getOpt x "__typing_unpacked_tuple_args__" s) y fun r s => Opt r (K none s) fun r => (r = W.none → K none s) ∧ (r ≠ W.none → K (some r) s))
/-- The given arguments in turn: a tuple of arguments that does not end with `...` comes in the place of the argument. -/
def FlatAt (W : World O E S) : List O → List O → S → Res E S β → (List O → S → Prop) → Prop
  | [], acc, s, _, K => K acc s
  | x :: l, acc, s, y, K => (W.isType x s = true → FlatAt W l (acc ++ [x]) s y K) ∧ (W.isType x s = false → TupleArgsAt W x s y fun r s => Opt r (FlatAt W l (acc ++ [x]) s y K) fun r =>
      (W.isTuple r s = true ∧ (W.items r s).getLast? ≠ some W.ellipsis → Ask (W.seq r s) y fun m s => FlatAt W l (acc ++ m) s y K) ∧ (¬(W.isTuple r s = true ∧ (W.items r s).getLast? ≠ some W.ellipsis) → FlatAt W l (acc ++ [x]) s y K))
def GivenAt (W : World O E S) (item : O) (s : S) (K : List O → Prop) : Prop := (W.isTuple item s = true → K (W.items item s)) ∧ (W.isTuple item s = false → K [item])
def UnpackAt (W : World O E S) (item : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := GivenAt W item s fun l => FlatAt W l [] s y fun r s => Made (W.newTuple r s) K
/-- Each parameter that has a __typing_prepare_subst__ other than None is asked in turn for new arguments. -/
def PrepAt (W : World O E S) (self : O) : List O → O → S → Res E S β → (O → S → Prop) → Prop
  | [], item, s, _, K => K item s
  | p :: l, item, s, y, K => Ask (W.getOpt p "__typing_prepare_subst__" s) y fun f s => Opt f (PrepAt W self l item s y K) fun f => (f = W.none → PrepAt W self l item s y K) ∧ (f ≠ W.none →
      (W.isTuple item s = true → Ask (W.call f [self, item] s) y fun i s => PrepAt W self l i s y K) ∧ (W.isTuple item s = false → Made (W.newTuple [item] s) fun t s => Ask (W.call f [self, t] s) y fun i s => PrepAt W self l i s y K))
/-- What comes in the place of an argument that is no class, tuple or list: the answer of its __typing_subst__ to its value, or what its own parameters make of it -/
def ValueAt [DecidableEq O] (W : World O E S) (ps vs : List O) (x : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop :=
  Ask (W.getOpt x "__typing_subst__" s) y fun f s => Opt f (TvarsAt W ps vs x s y K) fun f =>
    Opt (bound ps vs x) (Ask (W.repr x s) y fun r s => y = (.error (.new "TypeError" s!"argument {r} with __typing_subst__ was not found in __parameters__"), s)) fun v => Ask (W.call f [v] s) y K
/-- The arguments of the alias in turn; acc has the new ones so far. A tuple stays a tuple and a list a new list, with new items. -/
def ReplAt [DecidableEq O] (W : World O E S) (R : O → S → Res E S O → Prop) (ps vs : List O) : List O → List O → S → Res E S β → (List O → S → Prop) → Prop
  | [], acc, s, _, K => K acc s
  | x :: l, acc, s, y, K => (W.isType x s = true → ReplAt W R ps vs l (acc ++ [x]) s y K) ∧ (W.isType x s = false →
      (W.isTuple x s = true ∨ W.isList x s = true → Behind (R x s) y fun t s => (W.isTuple x s = true → ReplAt W R ps vs l (acc ++ [t]) s y K) ∧ (W.isTuple x s = false → Made (W.newList (W.items t s) s) fun u s => ReplAt W R ps vs l (acc ++ [u]) s y K)) ∧
      (¬(W.isTuple x s = true ∨ W.isList x s = true) → UnpackedAt W x s y fun u s => ValueAt W ps vs x s y fun v s => (u = false → ReplAt W R ps vs l (acc ++ [v]) s y K) ∧ (u = true →
        (W.isTuple v s = false → y = (.error (.new "TypeError" s!"expected __typing_subst__ of {W.tname x s} objects to return a tuple, not {W.tname v s}"), s)) ∧ (W.isTuple v s = true → ReplAt W R ps vs l (acc ++ W.items v s) s y K))))
/-- With the parameters ps, of which there is one at least -/
def SubsWith [DecidableEq O] (W : World O E S) (self : O) (R : O × O → S → Res E S O → Prop) (a : O × O) (ps : List O) (s : S) (y : Res E S O) : Prop :=
  UnpackAt W a.2 s y fun i s => PrepAt W self ps i s y fun i s => GivenAt W i s fun vs =>
    (ps.length < vs.length → Ask (W.repr self s) y fun r s => y = (.error (.new "TypeError" s!"Too many arguments for {r}; actual {vs.length}, expected {ps.length}"), s)) ∧
    (vs.length < ps.length → Ask (W.repr self s) y fun r s => y = (.error (.new "TypeError" s!"Too few arguments for {r}; actual {vs.length}, expected {ps.length}"), s)) ∧
    (vs.length = ps.length → SeqAt W a.1 s y fun l s => ReplAt W (fun x => R (x, i)) ps vs l [] s y fun r s => Made (W.newTuple r s) fun t s => y = (.ok t, s))
def SubsAt [DecidableEq O] (W : World O E S) (self parameters : O) (R : O × O → S → Res E S O → Prop) (a : O × O) (s : S) (y : Res E S O) : Prop :=
  (W.items parameters s = [] → Ask (W.repr self s) y fun r s => y = (.error (.new "TypeError" s!"{r} is not a generic class"), s)) ∧ (W.items parameters s ≠ [] → SubsWith W self R a (W.items parameters s) s y)

/-! ### The type -/
/-- The fields of a new alias: arguments that are no tuple become a tuple of one. -/
def SetAt (W : World O E S) (o a : O) (s : S) (K : Ga O → S → Prop) : Prop := (W.isTuple a s = true → K ⟨o, a, none, false, W.hasVector o s⟩ s) ∧ (W.isTuple a s = false → Made (W.newTuple [a] s) fun t s => K ⟨o, t, none, false, W.hasVector o s⟩ s)
/-- A new types.GenericAlias -/
def AliasAt (W : World O E S) (o a : O) (starred : Bool) (s : S) (K : O → S → Prop) : Prop := SetAt W o a s fun g s => Made (W.newAlias W.aliasType { g with starred := starred } s) K
/-- The parameters are looked for once; an exception leaves them to be looked for the next time. -/
def ParamsAt [DecidableEq O] (W : World O E S) (a : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := Opt (W.alias a s).params (Behind (Rec (MakeAt W) (0, (W.alias a s).args) s) y fun p s => K p (W.putParams a p s)) fun p => K p s
/-- __orig_class__ is set on the new object; AttributeError and TypeError of this are dropped. -/
def OrigAt (W : World O E S) (obj self : O) (s : S) (y : Res E S O) : Prop := Try (W.setAttr obj "__orig_class__" self s)
  (fun e s => (W.matches_ e "AttributeError" = true ∨ W.matches_ e "TypeError" = true → y = (.ok obj, s)) ∧ (¬(W.matches_ e "AttributeError" = true ∨ W.matches_ e "TypeError" = true) → y = (.error (.out e), s))) fun _ s => y = (.ok obj, s)
/-- The names of l that the list d does not contain are put at its end, one after the other. -/
def DirAt (W : World O E S) (d : O) : List String → S → Res E S O → Prop
  | [], s, y => y = (.ok d, s)
  | n :: l, s, y => Made (W.str n s) fun e s => Ask (W.contains d e s) y fun r s => (r = true → DirAt W d l s y) ∧ (r = false → DirAt W d l (W.append d e s) y)
/-- One object is equal to itself; else `==` is asked. -/
def Equal (W : World O E S) (a b : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop := (a = b → K true s) ∧ (a ≠ b → Ask (W.eq a b s) y K)
def EqAt (W : World O E S) (a b : O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := ((W.alias a s).starred ≠ (W.alias b s).starred → K (W.ofBool false) s) ∧ ((W.alias a s).starred = (W.alias b s).starred →
  Equal W (W.alias a s).origin (W.alias b s).origin s y fun r s => (r = false → K (W.ofBool false) s) ∧ (r = true → Ask (W.richEq (W.alias a s).args (W.alias b s).args s) y K))
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  typeRepr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p s y, TextAt W p s y (fun t s => y = (.ok t, s)) ↔ Gives (F.typeRepr W p) s y
  reprList : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) p acc s y, ItemsAt W p (W.items p s).length 0 s y (fun ts s => y = (.ok (acc ++ "[" ++ commas ts ++ "]"), s)) ↔ Gives (F.reprList W p acc) s y
  repr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a s y, TextAt W (W.alias a s).origin s y (fun o s1 => ArgsAt W (W.items (W.alias a s).args s) s1 y fun ts s2 =>
    y = (.ok ((if (W.alias a s).starred = true then "*" else "") ++ o ++ "[" ++ (if ts = [] then "()" else commas ts) ++ "]"), s2)) ↔ Gives (F.repr W a) s y
  /-- The number of the first place with this very object, among the first len places; -1 when there is none -/
  tupleIndex : ∀ {O : Type} [DecidableEq O] (b : Buf O) len x, ((∀ k, k < len → b[k]? ≠ some (some x)) → F.tupleIndex b len x = -1) ∧ ∀ k : Nat, k < len → b[k]? = some (some x) → (∀ j, j < k → b[j]? ≠ some (some x)) → F.tupleIndex b len x = k
  tupleAdd : ∀ {O : Type} [DecidableEq O] (b : Buf O) len x, ((∀ k, k < len → b[k]? ≠ some (some x)) → F.tupleAdd b len x = (b.set len (some x), 1)) ∧ ((∃ k, k < len ∧ b[k]? = some (some x)) → F.tupleAdd b len x = (b, 0))
  /-- A tuple with this many free places behind the place at, one of which the items of src replace -/
  tupleExtend : ∀ {O : Type} (l : List O) (n : Nat) src, F.tupleExtend (l.map some ++ List.replicate (n + 1) none) l.length src = some ((l ++ src).map some ++ List.replicate n none, l.length + src.length)
  makeParams : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) d a s y, Rec (MakeAt W) (d, a) s y ↔ Gives (F.makeParams W d a) s y
  subsTvars : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x ps vs s y, ps.length = vs.length → (TvarsAt W ps vs x s y (fun r s => y = (.ok r, s)) ↔ Gives (F.subsTvars W x ps vs) s y)
  isUnpacked : ∀ {O E S : Type} (W : World O E S) x s y, UnpackedAt W x s y (fun r s => y = (.ok r, s)) ↔ Gives (F.isUnpacked W x) s y
  unpackedArgs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, TupleArgsAt W x s y (fun r s => y = (.ok r, s)) ↔ Gives (F.unpackedArgs W x) s y
  unpackArgs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s y, UnpackAt W x s y (fun r s => y = (.ok r, s)) ↔ Gives (F.unpackArgs W x) s y
  subs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) self a ps i s y, Rec (SubsAt W self ps) (a, i) s y ↔ Gives (F.subs W self a ps i) s y
  getitem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a i s y, ParamsAt W a s y (fun p s => Behind (Rec (SubsAt W a p) ((W.alias a s).args, i) s) y fun n s => AliasAt W (W.alias a s).origin n (W.alias a s).starred s fun r s => y = (.ok r, s)) ↔ Gives (F.getitem W a i) s y
  hash : ∀ {O E S : Type} (W : World O E S) a s y, Ask (W.hash (W.alias a s).origin s) y (fun h s => Ask (W.hash (W.alias a s).args s) y fun k s => y = (.ok (BitVec.ofInt 64 h ^^^ BitVec.ofInt 64 k).toInt, s)) ↔ Gives (F.hash W a) s y
  origClass : ∀ {O E S : Type} (W : World O E S) o a s y, OrigAt W o a s y ↔ Gives (F.origClass W o a) s y
  call : ∀ {O E S : Type} (W : World O E S) a args k s y, Ask (W.callKw (W.alias a s).origin args k s) y (fun o s => OrigAt W o a s y) ↔ Gives (F.call W a args k) s y
  vectorcall : ∀ {O E S : Type} (W : World O E S) a args n k s y, Ask (W.callVec (W.alias a s).origin args n k s) y (fun o s => OrigAt W o a s y) ↔ Gives (F.vectorcall W a args n k) s y
  getattro : ∀ {O E S : Type} (W : World O E S) a n s y, let own := W.isStr n s = false ∨ W.text n s ∈ ["__bases__", "__copy__", "__deepcopy__", "__class__", "__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__", "__mro_entries__", "__reduce_ex__", "__reduce__"]
    ((own → Ask (W.generic a n s) y fun r s => y = (.ok r, s)) ∧ (¬own → Ask (W.getAttr (W.alias a s).origin n s) y fun r s => y = (.ok r, s))) ↔ Gives (F.getattro W a n) s y
  compare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b c s y, ((¬(W.isAlias b s = true ∧ (c = .eq ∨ c = .ne)) → y = (.ok W.notImpl, s)) ∧
    (W.isAlias b s = true → c = .eq → EqAt W a b s y fun r s => y = (.ok r, s)) ∧ (W.isAlias b s = true → c = .ne → EqAt W a b s y fun r s => (r = W.ofBool true → y = (.ok (W.ofBool false), s)) ∧ (r ≠ W.ofBool true → y = (.ok (W.ofBool true), s)))) ↔ Gives (F.compare W a b c) s y
  mroEntries : ∀ {O E S : Type} (W : World O E S) a b s y, Made (W.newTuple [(W.alias a s).origin] s) (fun r s => y = (.ok r, s)) ↔ Gives (F.mroEntries W a b) s y
  instancecheck : ∀ {O E S : Type} (W : World O E S) a x s y, y = (.error (.new "TypeError" "isinstance() argument 2 cannot be a parameterized generic"), s) ↔ Gives (F.instancecheck W a x) s y
  subclasscheck : ∀ {O E S : Type} (W : World O E S) a x s y, y = (.error (.new "TypeError" "issubclass() argument 2 cannot be a parameterized generic"), s) ↔ Gives (F.subclasscheck W a x) s y
  /-- (type, (origin, args)); for a starred one (next, (an iterator over a new alias that is not starred,)) -/
  reduce : ∀ {O E S : Type} (W : World O E S) a s y, (((W.alias a s).starred = false → Made (W.newTuple [(W.alias a s).origin, (W.alias a s).args] s) fun u s1 => Made (W.newTuple [W.typeOf a s, u] s1) fun r s => y = (.ok r, s)) ∧
    ((W.alias a s).starred = true → AliasAt W (W.alias a s).origin (W.alias a s).args false s fun t s => Made (W.newIter t s) fun i s => Ask (W.builtin "next" s) y fun n s => Made (W.newTuple [i] s) fun u s => Made (W.newTuple [n, u] s) fun r s => y = (.ok r, s))) ↔ Gives (F.reduce W a) s y
  dir : ∀ {O E S : Type} (W : World O E S) a s y, Ask (W.dir (W.alias a s).origin s) y (fun d s => DirAt W d ["__class__", "__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__", "__mro_entries__", "__reduce_ex__", "__reduce__"] s y) ↔ Gives (F.dir W a) s y
  paramsHeld : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a s y, ParamsAt W a s y (fun p s => y = (.ok p, s)) ↔ Gives (F.paramsHeld W a) s y
  parameters : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a s y, ParamsAt W a s y (fun p s => y = (.ok p, s)) ↔ Gives (F.parameters W a) s y
  tupleArgs : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a s y, (((W.alias a s).starred = true ∧ (W.alias a s).origin = W.tupleType → y = (.ok (W.alias a s).args, s)) ∧ (¬((W.alias a s).starred = true ∧ (W.alias a s).origin = W.tupleType) → y = (.ok W.none, s))) ↔ Gives (F.tupleArgs W a) s y
  setup : ∀ {O E S : Type} (W : World O E S) o a s y, SetAt W o a s (fun g s => y = (.ok g, s)) ↔ Gives (F.setup W o a) s y
  new : ∀ {O E S : Type} (W : World O E S) t a k s y, ((k ≠ [] → y = (.error (.new "TypeError" "GenericAlias() takes no keyword arguments"), s)) ∧ (k = [] → (a.length ≠ 2 → y = (.error (.new "TypeError" s!"GenericAlias expected 2 arguments, got {a.length}"), s)) ∧
    ∀ o b, a = [o, b] → SetAt W o b s fun g s => Made (W.newAlias t g s) fun r s => y = (.ok r, s))) ↔ Gives (F.new W t a k) s y
  generic : ∀ {O E S : Type} (W : World O E S) o a s y, AliasAt W o a false s (fun r s => y = (.ok r, s)) ↔ Gives (F.generic W o a) s y
  /-- The iterator is empty behind the first call, which gives a new alias that is starred. -/
  iternext : ∀ {O E S : Type} (W : World O E S) i s y, Opt (W.iter i s) (y = (.error (.new "StopIteration" ""), W.putIter i none s)) (fun a => ∀ s1, s1 = W.putIter i none s → AliasAt W (W.alias a s1).origin (W.alias a s1).args true s1 fun r s => y = (.ok r, s)) ↔ Gives (F.iternext W i) s y
  /-- (iter, (alias,)), and (iter, ((),)) for one that is empty -/
  iterReduce : ∀ {O E S : Type} (W : World O E S) i s y, Ask (W.builtin "iter" s) y (fun f s => Opt (W.iter i s) (Made (W.newTuple [] s) fun e s => Made (W.newTuple [e] s) fun u s => Made (W.newTuple [f, u] s) fun r s => y = (.ok r, s))
    fun a => Made (W.newTuple [a] s) fun u s => Made (W.newTuple [f, u] s) fun r s => y = (.ok r, s)) ↔ Gives (F.iterReduce W i) s y
  iter : ∀ {O E S : Type} (W : World O E S) a s y, Made (W.newIter a s) (fun r s => y = (.ok r, s)) ↔ Gives (F.iter W a) s y
  dealloc : ∀ {O E S : Type} (W : World O E S) a s y, (∀ s1 r, s1 = W.clearWeak a s → r = W.alias a s1 → Opt r.params (y = (.ok (), W.free a (W.drop r.args (W.drop r.origin s1)))) fun p => y = (.ok (), W.free a (W.drop p (W.drop r.args (W.drop r.origin s1))))) ↔ Gives (F.dealloc W a) s y
end PyLean.CoreLibs.Gal
