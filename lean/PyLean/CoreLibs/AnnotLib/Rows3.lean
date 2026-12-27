import PyLean.CoreLibs.AnnotLib.Rows2

/-! What the registry names for Lib/annotationlib.py, third part: the methods of `_Stringifier` that make a new one. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)
open PyLean.CoreLibs.TypingMod (iteE viaE)

variable (E : Env)

/-! ### `__make_new` -/

/-- `s` with `next_id` = `n` in the `_StringifierDict` of the object `i`, and nothing else changed. -/
def numbered (s : St) (i n : Nat) : St := s.setSd (s.dictOf i) { s.sd (s.dictOf i) with nextId := n }
/-- The dictionaries `after` are those `before`, but the number `k` has one more object, `new`, at the end of `stringifiers`. -/
def Registered (before after : List SD) (k new : Nat) : Prop := after.length = before.length ∧ ∀ j d, before[j]? = some d → (j = k → after[j]? = some { d with made := d.made ++ [new] }) ∧ (j ≠ k → after[j]? = some d)
/-- What a new stringifier made from `self` = `i` is: a new object with the tree `node`; `__globals__`, `__owner__`, `__forward_is_class__` and `__stringifier_dict__` of `self`; as `__extra_names__` the dict of the names of `self` and then the new ones, and None for no names; `__forward_is_argument__` is False, and `__arg__`, `__forward_module__`, `__code__`, `__cell__` and `__resolved_str_cache__` are None. It is appended to `stringifiers` of the dict, and no other object changes. -/
def MadeIs (s : St) (i : Nat) (node : A) (names : Option Names) (r : R V × St) : Prop := ∃ f : Fr, r.1 = .ok (.st s.frs.length) ∧ r.2.frs = s.frs ++ [f] ∧ Registered s.sds r.2.sds (s.dictOf i) s.frs.length ∧
  f.isRef = false ∧ f.node = .ast node ∧ f.globals = (s.fr i).globals ∧ f.owner = (s.fr i).owner ∧ f.isClass = (s.fr i).isClass ∧ f.sd = (s.fr i).sd ∧
  (∀ d, d = upd [] ((s.fr i).extra.getD [] ++ names.getD []) → (d = [] → f.extra = none) ∧ (d ≠ [] → f.extra = some d)) ∧
  f.isArg = .k (.bool false) ∧ f.arg = none ∧ f.module = .k .none ∧ f.code = none ∧ f.cell = .none ∧ f.cache = none
theorem registered_iff (b a : List SD) (k new : Nat) (d0 : SD) : Registered b a k new ↔ a = b.set k { b.getD k d0 with made := (b.getD k d0).made ++ [new] } := by
  unfold Registered; constructor
  · rintro ⟨h1, h2⟩; apply List.ext_getElem?; intro j
    cases hj : b[j]? with
    | none => rw [List.getElem?_eq_none_iff] at hj; rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simpa using hj)]
    | some d =>
      by_cases h : j = k
      · subst h; rw [(h2 j d hj).1 rfl]; have := (List.getElem?_eq_some_iff.1 hj).1; rw [List.getElem?_set_self this]; simp [List.getD, hj]
      · rw [(h2 j d hj).2 h, List.getElem?_set_ne (Ne.symm h), hj]
  · rintro rfl; refine ⟨by simp, fun j d hj => ⟨fun h => ?_, fun h => ?_⟩⟩
    · subst h; have := (List.getElem?_eq_some_iff.1 hj).1; rw [List.getElem?_set_self this]; simp [List.getD, hj]
    · rw [List.getElem?_set_ne (Ne.symm h), hj]
theorem merged (a b : Option Names) : updO (updO [] a) b = upd [] (a.getD [] ++ b.getD []) := by
  unfold updO upd; cases a <;> cases b <;> simp [List.foldl_append]
theorem madeE (s : St) (i : Nat) (node : A) (names : Option Names) (r : R V × St) : MadeIs s i node names r ↔ r = makeNew i node names s := by
  unfold MadeIs makeNew; dsimp only; rw [merged]; constructor
  · rintro ⟨f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
    rw [registered_iff _ _ _ _ ⟨[], [], none, none, .k .none, [], 1, 1⟩] at h3
    have hx : f.extra = if upd [] ((s.fr i).extra.getD [] ++ names.getD []) = [] then none else some (upd [] ((s.fr i).extra.getD [] ++ names.getD [])) := by
      by_cases h : upd [] ((s.fr i).extra.getD [] ++ names.getD []) = []
      · rw [if_pos h]; exact (h10 _ rfl).1 h
      · rw [if_neg h]; exact (h10 _ rfl).2 h
    obtain ⟨r1, ⟨r2, r3⟩⟩ := r; obtain ⟨a, b, c, d, e, f, g, h, j, k, l, m, n⟩ := f; dsimp only at *; subst_vars; rfl
  · rintro rfl
    refine ⟨_, rfl, rfl, (registered_iff _ _ _ _ ⟨[], [], none, none, .k .none, [], 1, 1⟩).2 rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun d hd => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    subst hd; exact ⟨fun h => if_pos h, fun h => if_neg h⟩

/-! ### Operators -/

/-- `f` is run with the conversion of the values, given by its rules, for `self` = `i`: with the format and the `next_id` of its `_StringifierDict`. An exception passes; and else `k` holds of the result. In both cases `next_id` has counted on. -/
def Converted {α β : Type} (s : St) (i : Nat) (f : (V → M Nat (A × Option Names)) → M Nat α) (r : R β × St) (k : α → St → Prop) : Prop :=
  ∀ g, ConvRules E s (s.sd (s.dictOf i)).format g → (∀ e n, f g (s.sd (s.dictOf i)).nextId = (.error e, n) → r = (.error e, numbered s i n)) ∧ ∀ a n, f g (s.sd (s.dictOf i)).nextId = (.ok a, n) → k a (numbered s i n)
theorem converted_iff {α : Type} (s : St) (i : Nat) (f : (V → M Nat (A × Option Names)) → M Nat α) (h : A → α → A) (x : α → Option Names) (r : R V × St) :
    Converted E s i f r (fun a s' => MadeIs s' i (h (treeOf (s.fr i)) a) (x a) r) ↔ r = (within i (fun s fmt => f (conv E s fmt)) >>= fun a => treeM i >>= fun t => makeNew i (h t a) (x a) : M St V) s := by
  unfold Converted; simp only [show ∀ g, ConvRules E s (s.sd (s.dictOf i)).format g ↔ g = conv E s (s.sd (s.dictOf i)).format from convIs E s _, forall_eq, madeE]
  rw [bind_eq, show within i (fun s fmt => f (conv E s fmt)) s = ((f (conv E s (s.sd (s.dictOf i)).format) (s.sd (s.dictOf i)).nextId).1, numbered s i (f (conv E s (s.sd (s.dictOf i)).format) (s.sd (s.dictOf i)).nextId).2) from rfl]
  rcases f (conv E s (s.sd (s.dictOf i)).format) (s.sd (s.dictOf i)).nextId with ⟨e | a, n⟩
  · constructor
    · intro k; exact k.1 e n rfl
    · intro k; exact ⟨fun e' n' h => by cases h; exact k, fun a n' h => by cases h⟩
  · constructor
    · intro k; exact k.2 a n rfl
    · intro k; exact ⟨fun e' n' h => (by cases h), fun a n' h => by cases h; exact k⟩
/-- The state, `self` and the operand. -/
abbrev OpIn := St × Nat × V
/-- `self OP other`: a new stringifier with the BinOp of the tree of `self`, `op`, and the tree of the converted operand, and with its names. -/
def BinopIs (op : String) (i : OpIn) (r : R V × St) : Prop := Converted E i.1 i.2.1 (fun g => g i.2.2) r fun x s' => MadeIs s' i.2.1 (.node "BinOp" [treeOf (i.1.fr i.2.1), .node op [], x.1]) x.2 r
/-- `other OP self`: the operand is the left one. -/
def RbinopIs (op : String) (i : OpIn) (r : R V × St) : Prop := Converted E i.1 i.2.1 (fun g => g i.2.2) r fun x s' => MadeIs s' i.2.1 (.node "BinOp" [x.1, .node op [], treeOf (i.1.fr i.2.1)]) x.2 r
/-- `self OP other` for a comparison: a Compare with one operator, so it is no bool. -/
def CompareIs (op : String) (i : OpIn) (r : R V × St) : Prop := Converted E i.1 i.2.1 (fun g => g i.2.2) r fun x s' => MadeIs s' i.2.1 (.node "Compare" [treeOf (i.1.fr i.2.1), .seq [.node op []], .seq [x.1]]) x.2 r
theorem binopE (op) : OnlyP (BinopIs E op) (fun i => binop E op i.2.1 i.2.2 i.1) := fun i r => converted_iff E i.1 i.2.1 (fun g => g i.2.2) (fun t x => aBin t op x.1) (·.2) r
theorem rbinopE (op) : OnlyP (RbinopIs E op) (fun i => rbinop E op i.2.1 i.2.2 i.1) := fun i r => converted_iff E i.1 i.2.1 (fun g => g i.2.2) (fun t x => aBin x.1 op t) (·.2) r
theorem compareE (op) : OnlyP (CompareIs E op) (fun i => compare E op i.2.1 i.2.2 i.1) := fun i r => converted_iff E i.1 i.2.1 (fun g => g i.2.2) (fun t x => aCmp t op x.1) (·.2) r
/-- `OP self`: the UnaryOp of the tree of `self`; the names are those of `self`. -/
def UnopIs (op : String) (i : St × Nat) (r : R V × St) : Prop := MadeIs i.1 i.2 (.node "UnaryOp" [.node op [], treeOf (i.1.fr i.2)]) none r
theorem unopE (op) : OnlyP (UnopIs op) (fun i => unop op i.2 i.1) := fun i r => madeE i.1 i.2 _ none r
/-- `self.attr`, for a name that the class and its slots do not have: the Attribute of the tree of `self`. -/
def GetattrIs (i : St × Nat × PStr) (r : R V × St) : Prop := MadeIs i.1 i.2.1 (.node "Attribute" [treeOf (i.1.fr i.2.1), .id i.2.2, .node "Load" []]) none r
theorem getattrE : OnlyP GetattrIs (fun i => getAttr i.2.1 i.2.2 i.1) := fun i r => madeE i.1 i.2.1 _ none r
/-- `iter(self)` gives exactly one item: a new stringifier with the Starred tree of `self`. -/
def IterIs (i : St × Nat) (r : R (List V) × St) : Prop := ∀ m, MadeIs i.1 i.2 (.node "Starred" [treeOf (i.1.fr i.2), .node "Load" []]) none m → ∃ x, m.1 = .ok x ∧ r = (.ok [x], m.2)
theorem iterE : OnlyP IterIs (fun i => iter i.2 i.1) := fun i r => by
  unfold IterIs; simp only [madeE, forall_eq]
  exact ⟨fun ⟨x, h, k⟩ => by cases h; exact k, fun k => ⟨_, rfl, k⟩⟩
/-- `self[index]`. For the name `__classdict__` a KeyError, and nothing changes. Or else a new stringifier with the Subscript of the tree of `self` with the converted index; for a tuple this is the Tuple of its converted items, where a slice is a Slice, with all their names. -/
def GetitemIs (i : OpIn) (r : R V × St) : Prop := let (s, n, other) := i
  ((s.fr n).node = .name (cs "__classdict__") → r = (.error ("KeyError", []), s)) ∧ ((s.fr n).node ≠ .name (cs "__classdict__") →
    ∀ h : (V → M Nat (A × Option Names)) → V → M Nat (A × Option Names), (∀ g, ConvRules E s (s.sd (s.dictOf n)).format g → ∀ v k, ConvGIs E s (s.sd (s.dictOf n)).format (v, k) (h g v k)) →
    (∀ l, other = .tup l → Converted E s n (fun g => seqM (h g) l) r fun bs s' => MadeIs s' n (.node "Subscript" [treeOf (s.fr n), .node "Tuple" [.seq (bs.map (·.1)), .node "Load" []], .node "Load" []]) (some (namesOf bs)) r) ∧
    ((∀ l, other ≠ .tup l) → Converted E s n (fun g => h g other) r fun x s' => MadeIs s' n (.node "Subscript" [treeOf (s.fr n), x.1, .node "Load" []]) x.2 r))
theorem converted_congr {α β : Type} (s : St) (i : Nat) (f f' : (V → M Nat (A × Option Names)) → M Nat α) (r : R β × St) (k) (h : ∀ g, ConvRules E s (s.sd (s.dictOf i)).format g → f g = f' g) : Converted E s i f r k ↔ Converted E s i f' r k :=
  forall_congr' fun g => ⟨fun a hg => by rw [← h g hg]; exact a hg, fun a hg => by rw [h g hg]; exact a hg⟩
/-- `__convert_to_ast_getitem` with a given conversion of the rest. -/
def convGw (g : V → M Nat (A × Option Names)) : V → M Nat (A × Option Names)
  | .slice a b c => do
    let c1 := fun (v : V) => (if v = .k .none then pure (.nul, none) else g v : M Nat (A × Option Names))
    let x ← c1 a; let y ← c1 b; let z ← c1 c; pure (aSlice x.1 y.1 z.1, some (namesOf [x, y, z]))
  | v => g v
theorem convGw_eq (s : St) (fmt : Nat) : convGw (conv E s fmt) = convG E s fmt := by funext v; unfold convGw convG; cases v <;> rfl
theorem getitemE : OnlyP (GetitemIs E) (fun i => getItem E i.2.1 i.2.2 i.1) := by
  rintro ⟨s, n, other⟩ r; unfold GetitemIs getItem; dsimp only
  by_cases hc : (s.fr n).node = .name (cs "__classdict__")
  · rw [if_pos hc]; exact ⟨fun k => k.1 hc, fun k => ⟨fun _ => k, fun h => absurd hc h⟩⟩
  rw [if_neg hc]
  have hg : ∀ g, ConvRules E s (s.sd (s.dictOf n)).format g → ∀ h : (V → M Nat (A × Option Names)) → V → M Nat (A × Option Names), (∀ g, ConvRules E s (s.sd (s.dictOf n)).format g → ∀ v k, ConvGIs E s (s.sd (s.dictOf n)).format (v, k) (h g v k)) → h g = convGw g := fun g hr h hh => by
    have := (convIs E s _ g).1 hr; rw [this, convGw_eq]; funext v k; exact (convGE E s _ (v, k) _).1 (hh _ (conv_rules E s _) v k)
  have hw : ∀ g, ConvRules E s (s.sd (s.dictOf n)).format g → ∀ v k, ConvGIs E s (s.sd (s.dictOf n)).format (v, k) (convGw g v k) := fun g hr v k => by
    have := (convIs E s _ g).1 hr; rw [this, convGw_eq]; exact (convGE E s _ (v, k) _).2 rfl
  by_cases ht : ∃ l, other = .tup l
  · obtain ⟨l, rfl⟩ := ht
    have key := converted_iff E s n (fun g => seqM (convGw g) l) (fun t bs => aSub t (aTup (trees bs))) (fun bs => some (namesOf bs)) r
    have e : (within n (fun s fmt => seqM (convGw (conv E s fmt)) l) >>= fun a => treeM n >>= fun t => makeNew n (aSub t (aTup (trees a))) (some (namesOf a)) : M St V) = ((within n (fun s fmt => seqM (convG E s fmt) l) >>= fun r => pure (aTup (trees r), some (namesOf r))) >>= fun r => treeM n >>= fun t => makeNew n (aSub t r.1) r.2) := by
      simp only [convGw_eq, bindA, pureB]
    rw [e] at key
    constructor
    · intro k; exact key.1 (((k.2 hc convGw hw).1 l rfl))
    · intro k; refine ⟨fun h => absurd h hc, fun _ h hh => ⟨fun l' e => ?_, fun h => absurd rfl (h _)⟩⟩; cases e
      exact (converted_congr E s n _ _ r _ fun g hr => by rw [hg g hr h hh]).2 (key.2 k)
  · have hn : ∀ l, other ≠ .tup l := fun l e => ht ⟨l, e⟩
    have key := converted_iff E s n (fun g => convGw g other) (fun t x => aSub t x.1) (·.2) r
    simp only [convGw_eq] at key
    have e : getIdx E n other = within n fun s fmt => convG E s fmt other := by unfold getIdx; cases other <;> first | rfl | exact absurd rfl (hn _)
    rw [e]
    constructor
    · intro k; exact key.1 (((k.2 hc convGw hw).2 hn))
    · intro k; refine ⟨fun h => absurd h hc, fun _ h hh => ⟨fun l' e => absurd e (hn _), fun _ => ?_⟩⟩
      exact (converted_congr E s n _ _ r _ fun g hr => by rw [hg g hr h hh]).2 (key.2 k)
abbrev CallIn := St × Nat × List V × List (PStr × V)
/-- `self(*args, **kwargs)`: the values of all arguments are converted in their order, the positional ones first; the Call has the tree of `self`, the trees of the positional arguments, and a keyword node for each keyword argument in its order; the names are those of all arguments. -/
def CallIs (i : CallIn) (r : R V × St) : Prop := let (s, n, args, kwargs) := i
  Converted E s n (fun g => seqM g (args ++ kwargs.map (·.2))) r fun bs s' => ∀ pos kws, bs = pos ++ kws → pos.length = args.length →
    MadeIs s' n (.node "Call" [treeOf (s.fr n), .seq (pos.map (·.1)), .seq (List.zipWith (fun k (x : A × Option Names) => .node "keyword" [.id k, x.1]) (kwargs.map (·.1)) kws)]) (some (namesOf bs)) r
theorem seqM_append {σ α β : Type} (f : α → M σ β) (m : List α) : ∀ l, seqM f (l ++ m) = (seqM f l >>= fun r => seqM f m >>= fun q => pure (r ++ q))
  | [] => by show seqM f m = (pure [] >>= _); rw [pureB]; funext s; rw [bind_eq]; rcases seqM f m s with ⟨_ | _, _⟩ <;> rfl
  | a :: l => by show (f a >>= fun x => seqM f (l ++ m) >>= fun r => pure (x :: r)) = ((f a >>= fun x => seqM f l >>= fun r => pure (x :: r)) >>= _); rw [seqM_append f m l]; simp only [bindA, pureB]; rfl
theorem seqM_map {σ α β γ : Type} (f : α → M σ β) (g : γ → α) : ∀ l, seqM f (l.map g) = seqM (fun x => f (g x)) l
  | [] => rfl
  | a :: l => by show (f (g a) >>= fun x => seqM f (l.map g) >>= fun r => pure (x :: r)) = _; rw [seqM_map f g l]; rfl
theorem run_len {σ α β : Type} (f : α → M σ β) {l s bs s'} (h : Run f l s bs s') : bs.length = l.length := by induction h with | nil => rfl | cons _ _ ih => simp [ih]
theorem callE : OnlyP (CallIs E) (fun i => call E i.2.1 i.2.2.1 i.2.2.2 i.1) := by
  rintro ⟨s, n, args, kwargs⟩ r; unfold CallIs; dsimp only
  have key := converted_iff E s n (fun g => seqM g args >>= fun r => seqM (fun p : PStr × V => g p.2) kwargs >>= fun q => pure (r, q)) (fun t p => aCall t (trees p.1) ((kwargs.zip p.2).map fun p => aKw p.1.1 p.2.1)) (fun p => some (namesOf (p.1 ++ p.2))) r
  refine Iff.trans ?_ key
  unfold Converted; refine forall_congr' fun g => imp_congr_right fun _ => ?_
  dsimp only; rw [seqM_append, seqM_map]; generalize (s.sd (s.dictOf n)).nextId = m
  rw [bind_eq, bind_eq]; rcases h1 : seqM g args m with ⟨e | a, m1⟩ <;> dsimp only
  · exact ⟨fun k => ⟨fun e' n' h => by cases h; exact k.1 _ _ rfl, fun a n h => by cases h⟩, fun k => ⟨fun e' n' h => by cases h; exact k.1 _ _ rfl, fun a n h => by cases h⟩⟩
  rw [bind_eq, bind_eq]; rcases h2 : seqM (fun p : PStr × V => g p.2) kwargs m1 with ⟨e | b, m2⟩ <;> dsimp only
  · exact ⟨fun k => ⟨fun e' n' h => by cases h; exact k.1 _ _ rfl, fun a n h => by cases h⟩, fun k => ⟨fun e' n' h => by cases h; exact k.1 _ _ rfl, fun a n h => by cases h⟩⟩
  have hl : a.length = args.length := run_len g ((run_seq g _ _ _ _).2 h1)
  have hz : ∀ (k : List (PStr × V)) (b : List (A × Option Names)), List.zipWith (fun k (x : A × Option Names) => A.node "keyword" [.id k, x.1]) (k.map (·.1)) b = (k.zip b).map fun p => aKw p.1.1 p.2.1 := fun k b => by
    rw [List.zipWith_map_left, List.zip, List.map_zipWith]
  constructor
  · intro k; refine ⟨fun e n h => (by cases h), fun p n h => ?_⟩; cases h
    have := k.2 _ _ rfl a b rfl hl; rw [hz] at this; exact this
  · intro k; refine ⟨fun e n h => (by cases h), fun p n h => ?_⟩; cases h; intro pos kws h3 h4
    obtain ⟨rfl, rfl⟩ := List.append_inj h3 (by rw [hl, h4])
    have := k.2 _ _ rfl; rw [hz]; exact this

/-! ### Wrong functions -/

/-- Wrong ways to make a stringifier: it is not registered; it has no names; it has another owner; the names of a Name are not in a tree. -/
def unreg {β : Type} (s : St) (r : β × St) : β × St := (r.1, { r.2 with sds := s.sds })
def last {β : Type} (f : Fr → Fr) (r : β × St) : β × St := (r.1, { r.2 with frs := r.2.frs.dropLast ++ (r.2.frs.getLast?.map f).toList })
def noNames {β : Type} (r : β × St) : β × St := last (fun f => { f with extra := none }) r
def noOwner {β : Type} (r : β × St) : β × St := last (fun f => { f with owner := none }) r
instance {β : Type} [DecidableEq β] : DecidableEq (β × St) := inferInstance
/-- Wrong for each: not registered in `stringifiers`; without the names; without the owner. Then for each its own: the operands of a binary operator or a comparison exchanged; the wrong operator; the operand as a constant; the attribute without its base; two items, or no item, for the iteration; `__classdict__` as any name; a tuple as an index converted as a value, so that a slice in it is an object; the keywords as positional arguments; the keywords converted first. -/
theorem makeWrong : (∀ op ∈ ["Add", "BitOr", "Pow"], ∀ S f, (S = BinopIs E0 op ∧ f = fun (i : OpIn) => binop E0 op i.2.1 i.2.2 i.1) ∨ (S = RbinopIs E0 op ∧ f = fun (i : OpIn) => rbinop E0 op i.2.1 i.2.2 i.1) ∨ (S = CompareIs E0 op ∧ f = fun (i : OpIn) => compare E0 op i.2.1 i.2.2 i.1) →
      ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => noNames (f i)) ∧ ¬ OnlyP S (fun i => noOwner (f i))) ∧
    ¬ OnlyP (BinopIs E0 "Add") (fun i => rbinop E0 "Add" i.2.1 i.2.2 i.1) ∧ ¬ OnlyP (RbinopIs E0 "Add") (fun i => binop E0 "Add" i.2.1 i.2.2 i.1) ∧ ¬ OnlyP (BinopIs E0 "Add") (fun i => binop E0 "Sub" i.2.1 i.2.2 i.1) ∧ ¬ OnlyP (CompareIs E0 "Lt") (fun i => binop E0 "Lt" i.2.1 i.2.2 i.1) ∧
    (let S := UnopIs "USub"; let f := fun (i : St × Nat) => unop "USub" i.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => noNames (f i)) ∧ ¬ OnlyP S (fun i => unop "UAdd" i.2 i.1)) ∧
    (let S := GetattrIs; let f := fun (i : St × Nat × PStr) => getAttr i.2.1 i.2.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => noNames (f i)) ∧ ¬ OnlyP S (fun i => makeNew i.2.1 (aName i.2.2) none i.1)) ∧
    (let S := IterIs; let f := fun (i : St × Nat) => iter i.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => (.ok [], (f i).2)) ∧ ¬ OnlyP S (fun i => (.ok [.st i.2], i.1))) ∧
    (let S := GetitemIs E0; let f := fun (i : OpIn) => getItem E0 i.2.1 i.2.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => noNames (f i)) ∧ ¬ OnlyP S (fun i => (within i.2.1 (fun s fmt => convG E0 s fmt i.2.2) >>= fun x => makeNew i.2.1 (aSub (treeOf (i.1.fr i.2.1)) x.1) x.2 : M St V) i.1)) ∧
    (let S := CallIs E0; let f := fun (i : CallIn) => call E0 i.2.1 i.2.2.1 i.2.2.2 i.1; ¬ OnlyP S (fun i => unreg i.1 (f i)) ∧ ¬ OnlyP S (fun i => noNames (f i)) ∧ ¬ OnlyP S (fun (s, n, a, k) => f (s, n, a ++ k.map (·.2), [])) ∧ ¬ OnlyP S (fun (s, n, a, k) => f (s, n, a, k.reverse))) := by
  refine ⟨fun op hop S f h => ?_, notOnlyP (binopE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (rbinopE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (binopE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (compareE E0 _) (s0, 0, .k .none) (by decide +kernel),
    ⟨notOnlyP (unopE _) (s0, 0) (by decide +kernel), notOnlyP (unopE _) (s0, 1) (by decide +kernel), notOnlyP (unopE _) (s0, 0) (by decide +kernel)⟩, ⟨notOnlyP getattrE (s0, 0, []) (by decide +kernel), notOnlyP getattrE (s0, 1, []) (by decide +kernel), notOnlyP getattrE (s0, 0, []) (by decide +kernel)⟩,
    ⟨notOnlyP iterE (s0, 0) (by decide +kernel), notOnlyP iterE (s0, 0) (by decide +kernel), notOnlyP iterE (s0, 0) (by decide +kernel)⟩,
    ⟨notOnlyP (getitemE E0) (s0, 0, .k .none) (by decide +kernel), notOnlyP (getitemE E0) (s0, 1, .k .none) (by decide +kernel), notOnlyP (getitemE E0) (s0, 3, .k .none) (by decide +kernel)⟩,
    notOnlyP (callE E0) (s0, 0, [], []) (by decide +kernel), notOnlyP (callE E0) (s0, 1, [], []) (by decide +kernel), notOnlyP (callE E0) (s0, 0, [], [([], .k .none)]) (by decide +kernel), notOnlyP (callE E0) (s0, 0, [], [([], .k .none), ([97], .k .none)]) (by decide +kernel)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨notOnlyP (binopE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (binopE E0 _) (s0, 1, .k .none) (by decide +kernel), notOnlyP (binopE E0 _) (s0, 1, .k .none) (by decide +kernel)⟩
    | exact ⟨notOnlyP (rbinopE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (rbinopE E0 _) (s0, 1, .k .none) (by decide +kernel), notOnlyP (rbinopE E0 _) (s0, 1, .k .none) (by decide +kernel)⟩
    | exact ⟨notOnlyP (compareE E0 _) (s0, 0, .k .none) (by decide +kernel), notOnlyP (compareE E0 _) (s0, 1, .k .none) (by decide +kernel), notOnlyP (compareE E0 _) (s0, 1, .k .none) (by decide +kernel)⟩
def MakeRow : Prop := (∀ E, (∀ op, OnlyP (BinopIs E op) (fun i => binop E op i.2.1 i.2.2 i.1) ∧ OnlyP (RbinopIs E op) (fun i => rbinop E op i.2.1 i.2.2 i.1) ∧ OnlyP (CompareIs E op) (fun i => compare E op i.2.1 i.2.2 i.1) ∧ OnlyP (UnopIs op) (fun i => unop op i.2 i.1)) ∧
  OnlyP GetattrIs (fun i => getAttr i.2.1 i.2.2 i.1) ∧ OnlyP IterIs (fun i => iter i.2 i.1) ∧ OnlyP (GetitemIs E) (fun i => getItem E i.2.1 i.2.2 i.1) ∧ OnlyP (CallIs E) (fun i => call E i.2.1 i.2.2.1 i.2.2.2 i.1)) ∧ (type_of% makeWrong)
theorem makeRow_proven : MakeRow := ⟨fun E => ⟨fun op => ⟨binopE E op, rbinopE E op, compareE E op, unopE op⟩, getattrE, iterE, getitemE E, callE E⟩, makeWrong⟩
end PyLean.CoreLibs.AnnotLib
