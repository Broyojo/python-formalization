import PyLean.CoreLibs.Uni.Model

/-! What each function of Objects/unionobject.c gives, for each state and each outside (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Uni

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt

structure Fns where
  hash : ∀ {O E S : Type}, World O E S → O → L E S Int
  equal : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S Bool
  compare : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → Cmp → L E S O
  init : ∀ {O : Type}, Bool → Ub O
  addUnchecked : ∀ {O E S : Type} [DecidableEq O], World O E S → Ub O → O → L E S (Ub O)
  addSingle : ∀ {O E S : Type} [DecidableEq O], World O E S → Ub O → O → L E S (Ub O)
  addTuple : ∀ {O E S : Type} [DecidableEq O], World O E S → Ub O → O → L E S (Ub O)
  unionable : ∀ {O E S : Type} [DecidableEq O], World O E S → O → S → Bool
  typeOr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  repr : ∀ {O E S : Type}, World O E S → O → L E S String
  initParams : ∀ {O E S : Type}, World O E S → O → L E S Unit
  getitem : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  parameters : ∀ {O E S : Type}, World O E S → O → L E S O
  name : ∀ {O E S : Type}, World O E S → O → L E S O
  origin : ∀ {O E S : Type}, World O E S → O → L E S O
  nbOr : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  getattro : ∀ {O E S : Type}, World O E S → O → O → L E S O
  args : ∀ {O E S : Type}, World O E S → O → L E S O
  callTyping : ∀ {O E S : Type}, World O E S → String → List O → L E S O
  typeCheck : ∀ {O E S : Type} [DecidableEq O], World O E S → O → String → L E S O
  fromTuple : ∀ {O E S : Type} [DecidableEq O], World O E S → O → L E S O
  classGetitem : ∀ {O E S : Type} [DecidableEq O], World O E S → O → O → L E S O
  mroEntries : ∀ {O E S : Type}, World O E S → O → O → L E S O
  make : ∀ {O E S : Type}, World O E S → Ub O → L E S O
  dealloc : ∀ {O E S : Type}, World O E S → O → L E S Unit
def fns : Fns where
  hash := hash_
  equal := equal_
  compare := compare_
  init := init_
  addUnchecked := addUnchecked_
  addSingle := addSingle_
  addTuple := addTuple_
  unionable := unionable_
  typeOr := typeOr_
  repr := repr_
  initParams := initParams_
  getitem := getitem_
  parameters := parameters_
  name := name_
  origin := origin_
  nbOr := nbOr_
  getattro := getattro_
  args := args_
  callTyping := callTyping_
  typeCheck := typeCheck_
  fromTuple := fromTuple_
  classGetitem := classGetitem_
  mroEntries := mroEntries_
  make := make_
  dealloc := dealloc_

section
variable {O E S α β : Type}
/-- One object is equal to itself; else `==` is asked. -/
def SameAt (W : World O E S) (a b : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop := (a = b → K true s) ∧ (a ≠ b → Ask (W.eq a b s) y K)
/-- x is looked for among the items, from the first on, and each item is asked for `==` with x; the first that is equal ends the search. -/
def HasAt (W : World O E S) (x : O) : List O → S → Res E S β → (Bool → S → Prop) → Prop
  | [], s, _, K => K false s
  | a :: l, s, y, K => SameAt W a x s y fun r s => (r = true → K true s) ∧ (r = false → HasAt W x l s y K)
/-- Each of these is looked for among m; the first that is not there ends it. -/
def AllAt (W : World O E S) (m : List O) : List O → S → Res E S β → (Bool → S → Prop) → Prop
  | [], s, _, K => K true s
  | x :: l, s, y, K => HasAt W x m s y fun r s => (r = true → AllAt W m l s y K) ∧ (r = false → K false s)
def EqualAt (W : World O E S) (a b : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop :=
  SameAt W (W.union a s).hashable (W.union b s).hashable s y fun r s => (r = false → K false s) ∧ (r = true →
    ((W.union a s).unhashable = none → (W.union b s).unhashable = none → K true s) ∧ (∀ t, (W.union a s).unhashable = some t → (W.union b s).unhashable = none → K false s) ∧ (∀ t, (W.union a s).unhashable = none → (W.union b s).unhashable = some t → K false s) ∧
    ∀ t u, (W.union a s).unhashable = some t → (W.union b s).unhashable = some u → ((W.items t s).length ≠ (W.items u s).length → K false s) ∧ ((W.items t s).length = (W.items u s).length →
      AllAt W (W.items u s) (W.items t s) s y fun r s1 => (r = false → K false s1) ∧ (r = true → AllAt W (W.items t s) (W.items u s) s1 y K)))
/-- The hash of each of these is asked in turn, until one raises. -/
def HashesAt (W : World O E S) : List O → S → Res E S β → (S → Prop) → Prop
  | [], s, _, K => K s
  | a :: l, s, y, K => Ask (W.hash a s) y fun _ s => HashesAt W l s y K
/-- An argument that has a hash goes into the set and to the end of the arguments, unless the set has an equal one; one whose hash raises goes to the others that have none, unless an equal one is there. -/
def AddAt (W : World O E S) (b : Ub O) (x : O) (s : S) (y : Res E S β) (K : Ub O → S → Prop) : Prop :=
  Try (W.hash x s) (fun _ s => Opt b.unhashable (K ⟨b.args ++ [x], b.hashable, some [x], b.checked⟩ s) fun l => HasAt W x l s y fun r s => (r = true → K b s) ∧ (r = false → K ⟨b.args ++ [x], b.hashable, some (l ++ [x]), b.checked⟩ s))
    fun _ s => Ask (W.setHas b.hashable x s) y fun r s => (r = true → K b s) ∧ (r = false → Ask (W.setAdd b.hashable x s) y fun h s => K ⟨b.args ++ [x], h, b.unhashable, b.checked⟩ s)
/-- None, a class, a sentinel, types.GenericAlias, a union or a type alias -/
def Unionable (W : World O E S) (x : O) (s : S) : Prop := x = W.none ∨ W.isType x s = true ∨ W.isSentinel x s = true ∨ W.isAlias x s = true ∨ W.isUnion x s = true ∨ W.isTypeAlias x s = true
/-- typing.NAME is looked up and called with these arguments. -/
def TypingAt (W : World O E S) (name : String) (args : List O) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := Ask (W.imp "typing" s) y fun m s => Ask (W.getAttrString m name s) y fun f s => Ask (W.call f args s) y K
def CheckAt (W : World O E S) (x : O) (msg : String) (s : S) (y : Res E S β) (K : O → S → Prop) : Prop := (x = W.none → K W.noneType s) ∧ (x ≠ W.none → (Unionable W x s → K x s) ∧ (¬Unionable W x s → ∀ m s1, W.str msg s = (m, s1) → TypingAt W "_type_check" [x, m] s1 y K))
/-- One turn: the first of what is still to come. The arguments of a union come in its place; None stands for its class; any other one is checked, when this is asked for, and added. -/
def AddTurn (W : World O E S) (st : Ub O × List O) (s : S) (x : Res E S ((Ub O × List O) ⊕ Ub O)) : Prop :=
  (st.2 = [] → x = (.ok (.inr st.1), s)) ∧ ∀ a l, st.2 = a :: l → (a ≠ W.none → W.isUnion a s = true → x = (.ok (.inl (st.1, W.items (W.union a s).args s ++ l)), s)) ∧ (a = W.none ∨ W.isUnion a s = false →
    ∀ a', (a = W.none → a' = W.noneType) → (a ≠ W.none → a' = a) → (st.1.checked = true → CheckAt W a' "Union[arg, ...]: each arg must be a type." s x fun t s => AddAt W st.1 t s x fun b s => x = (.ok (.inl (b, l)), s)) ∧
      (st.1.checked = false → AddAt W st.1 a' s x fun b s => x = (.ok (.inl (b, l)), s)))
def AddsAt (W : World O E S) (b : Ub O) (l : List O) (s : S) (y : Res E S β) (K : Ub O → S → Prop) : Prop := Behind (Runs (AddTurn W) (b, l) s) y K
def MakeAt (W : World O E S) (b : Ub O) (s : S) (y : Res E S O) : Prop := (b.args = [] → y = (.error (.new "TypeError" "Cannot take a Union of no types."), s)) ∧ (∀ x, b.args = [x] → y = (.ok x, s)) ∧
  (1 < b.args.length → ∀ t s1 h s2, W.newTuple b.args s = (t, s1) → W.newFrozen b.hashable s1 = (h, s2) → Opt b.unhashable (y = (.ok (W.newUnion ⟨t, h, none, none⟩ s2).1, (W.newUnion ⟨t, h, none, none⟩ s2).2))
    fun l => ∀ u s3, W.newTuple l s2 = (u, s3) → y = (.ok (W.newUnion ⟨t, h, some u, none⟩ s3).1, (W.newUnion ⟨t, h, some u, none⟩ s3).2))
def FromAt (W : World O E S) (args : O) (s : S) (y : Res E S O) : Prop := (W.isTuple args s = true → AddsAt W ⟨[], [], none, true⟩ (W.items args s) s y fun b s => MakeAt W b s y) ∧
  (W.isTuple args s = false → AddsAt W ⟨[], [], none, true⟩ [args] s y fun b s => MakeAt W b s y)
/-- The parameters are made once; an exception leaves them to be made the next time. -/
def ParamsAt (W : World O E S) (u : O) (s : S) (y : Res E S β) (K : S → Prop) : Prop := Opt (W.union u s).params (Ask (W.makeParams (W.union u s).args s) y fun p s => K (W.putParams u p s)) fun _ => K s
/-- The texts of the arguments in turn -/
def TextsAt (W : World O E S) : List O → S → Res E S β → (List String → S → Prop) → Prop
  | [], s, _, K => K [] s
  | a :: l, s, y, K => Ask (W.typeRepr a s) y fun t s => TextsAt W l s y fun ts s => K (t :: ts) s
def joined : List String → String | [] => "" | [t] => t | t :: l => t ++ " | " ++ joined l
def DropAt (W : World O E S) (o : Option O) (s : S) (K : S → Prop) : Prop := Opt o (K s) fun x => K (W.drop x s)
end

/-- One field for each function -/
structure Law (F : Fns) : Prop where
  /-- One that has arguments without a hash raises always: the exception of the first of them whose hash raises, or TypeError when none does now. -/
  hash : ∀ {O E S : Type} (W : World O E S) u s y, Opt (W.union u s).unhashable (Ask (W.hash (W.union u s).hashable s) y fun h s => y = (.ok h, s))
    (fun t => HashesAt W (W.items t s) s y fun s1 => y = (.error (.new "TypeError" s!"union contains {(W.items t s).length} unhashable elements"), s1)) ↔ Gives (F.hash W u) s y
  equal : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b s y, EqualAt W a b s y (fun r s => y = (.ok r, s)) ↔ Gives (F.equal W a b) s y
  compare : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b c s y, ((¬(W.isUnion b s = true ∧ (c = .eq ∨ c = .ne)) → y = (.ok W.notImpl, s)) ∧
    (W.isUnion b s = true ∧ (c = .eq ∨ c = .ne) → EqualAt W a b s y fun r s => (c = .eq → y = (.ok (W.ofBool r), s)) ∧ (c = .ne → y = (.ok (W.ofBool (!r)), s)))) ↔ Gives (F.compare W a b c) s y
  init : ∀ {O : Type} c, F.init (O := O) c = ⟨[], [], none, c⟩
  addUnchecked : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) b x s y, AddAt W b x s y (fun b s => y = (.ok b, s)) ↔ Gives (F.addUnchecked W b x) s y
  addSingle : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) b x s y, AddsAt W b [x] s y (fun b s => y = (.ok b, s)) ↔ Gives (F.addSingle W b x) s y
  addTuple : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) b t s y, AddsAt W b (W.items t s) s y (fun b s => y = (.ok b, s)) ↔ Gives (F.addTuple W b t) s y
  unionable : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x s, F.unionable W x s = true ↔ x = W.none ∨ W.isType x s = true ∨ W.isSentinel x s = true ∨ W.isAlias x s = true ∨ W.isUnion x s = true ∨ W.isTypeAlias x s = true
  /-- The arguments are not checked by typing: they are of the right kinds already. -/
  typeOr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b s y, ((¬(Unionable W a s ∧ Unionable W b s) → y = (.ok W.notImpl, s)) ∧ (Unionable W a s ∧ Unionable W b s →
    AddsAt W ⟨[], [], none, false⟩ [a] s y fun u s => AddsAt W u [b] s y fun u s => MakeAt W u s y)) ↔ Gives (F.typeOr W a b) s y
  repr : ∀ {O E S : Type} (W : World O E S) u s y, TextsAt W (W.items (W.union u s).args s) s y (fun ts s => y = (.ok (joined ts), s)) ↔ Gives (F.repr W u) s y
  initParams : ∀ {O E S : Type} (W : World O E S) u s y, ParamsAt W u s y (fun s => y = (.ok (), s)) ↔ Gives (F.initParams W u) s y
  getitem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) u i s y, ParamsAt W u s y (fun s => Ask (W.subs u (W.union u s).args ((W.union u s).params.getD W.none) i s) y fun t s => FromAt W t s y) ↔ Gives (F.getitem W u i) s y
  parameters : ∀ {O E S : Type} (W : World O E S) u s y, ParamsAt W u s y (fun s => y = (.ok ((W.union u s).params.getD W.none), s)) ↔ Gives (F.parameters W u) s y
  name : ∀ {O E S : Type} (W : World O E S) u s y, y = (.ok (W.str "Union" s).1, (W.str "Union" s).2) ↔ Gives (F.name W u) s y
  origin : ∀ {O E S : Type} (W : World O E S) u s y, y = (.ok W.unionType, s) ↔ Gives (F.origin W u) s y
  nbOr : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) a b s y, AddsAt W ⟨[], [], none, true⟩ [a] s y (fun u s => AddsAt W u [b] s y fun u s => MakeAt W u s y) ↔ Gives (F.nbOr W a b) s y
  getattro : ∀ {O E S : Type} (W : World O E S) u n s y, ((W.isStr n s = true ∧ W.text n s = "__module__" → Ask (W.getAttr W.unionType n s) y fun r s => y = (.ok r, s)) ∧
    (¬(W.isStr n s = true ∧ W.text n s = "__module__") → Ask (W.generic u n s) y fun r s => y = (.ok r, s))) ↔ Gives (F.getattro W u n) s y
  args : ∀ {O E S : Type} (W : World O E S) u s y, y = (.ok (W.union u s).args, s) ↔ Gives (F.args W u) s y
  callTyping : ∀ {O E S : Type} (W : World O E S) n a s y, TypingAt W n a s y (fun r s => y = (.ok r, s)) ↔ Gives (F.callTyping W n a) s y
  typeCheck : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) x m s y, CheckAt W x m s y (fun r s => y = (.ok r, s)) ↔ Gives (F.typeCheck W x m) s y
  fromTuple : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) t s y, FromAt W t s y ↔ Gives (F.fromTuple W t) s y
  classGetitem : ∀ {O E S : Type} [DecidableEq O] (W : World O E S) c t s y, FromAt W t s y ↔ Gives (F.classGetitem W c t) s y
  mroEntries : ∀ {O E S : Type} (W : World O E S) u a s y, Ask (W.repr u s) y (fun r s => y = (.error (.new "TypeError" s!"Cannot subclass {r}"), s)) ↔ Gives (F.mroEntries W u a) s y
  make : ∀ {O E S : Type} (W : World O E S) b s y, MakeAt W b s y ↔ Gives (F.make W b) s y
  dealloc : ∀ {O E S : Type} (W : World O E S) u s y, (∀ s1 r, s1 = W.clearWeak u s → r = W.union u s1 → DropAt W r.unhashable (W.drop r.hashable (W.drop r.args s1)) fun s => DropAt W r.params s fun s => y = (.ok (), W.free u s)) ↔ Gives (F.dealloc W u) s y
end PyLean.CoreLibs.Uni
