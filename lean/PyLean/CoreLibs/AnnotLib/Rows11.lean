import PyLean.CoreLibs.AnnotLib.Rows10

/-! What the registry names for Lib/annotationlib.py, eleventh part: `ForwardRef.__eq__`, `__hash__`, `__or__`, `__ror__`, `__repr__`, `__init_subclass__`, and `_ExtraNameFixer.__init__`. -/

namespace PyLean.CoreLibs.AnnotLib

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable {τ : Type} (W : RefWorld τ)

/-! ### Order of names -/

theorem leS_total : ∀ a b : PStr, leS a b = true ∨ leS b a = true
  | [], b => .inl (by cases b <;> rfl)
  | _ :: _, [] => .inr rfl
  | a :: l, b :: m => by
    have := leS_total l m; unfold leS; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact .inl (.inl h)
    · subst h; rcases this with h | h
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, h⟩)
    · exact .inr (.inl h)
theorem leS_trans : ∀ a b c : PStr, leS a b = true → leS b c = true → leS a c = true
  | [], _, c => fun _ _ => by cases c <;> rfl
  | _ :: _, [], _ => fun h _ => by cases h
  | _ :: _, _ :: _, [] => fun _ h => by cases h
  | a :: l, b :: m, c :: k => by
    have := leS_trans l m k; unfold leS; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
    · exact .inl (Nat.lt_trans h h')
    · exact .inl h
    · exact .inl h'
    · exact .inr ⟨rfl, this h h'⟩
theorem ins_perm {β : Type} (p : PStr × β) : ∀ l, (ins p l).Perm (p :: l)
  | [] => .refl _
  | q :: l => by
    unfold ins; split
    · exact .refl _
    · exact ((ins_perm p l).cons q).trans (.swap p q l)
theorem ins_sorted {β : Type} (p : PStr × β) : ∀ l : List (PStr × β), l.Pairwise (fun a b => leS a.1 b.1 = true) → (ins p l).Pairwise (fun a b => leS a.1 b.1 = true)
  | [], _ => by unfold ins; simp
  | q :: l, h => by
    rw [List.pairwise_cons] at h; unfold ins; split
    · rename_i hp; rw [List.pairwise_cons]; refine ⟨fun x hx => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact leS_trans _ _ _ hp (h.1 x hx)
    · rename_i hp; rw [List.pairwise_cons]; refine ⟨fun x hx => ?_, ins_sorted p l h.2⟩
      rcases List.mem_cons.1 ((ins_perm p l).mem_iff.1 hx) with rfl | hx
      · exact (leS_total _ _).resolve_left hp
      · exact h.1 x hx
/-- `sortN l` has the pairs of `l`, in the order of the names. -/
def SortLaw : Prop := ∀ (β : Type) (l : List (PStr × β)), (sortN l).Perm l ∧ (sortN l).Pairwise fun a b => leS a.1 b.1 = true
theorem sortLaw : SortLaw := fun β l => by
  unfold sortN; induction l with
  | nil => exact ⟨.refl _, .nil⟩
  | cons p l ih => exact ⟨(ins_perm p _).trans (ih.1.cons p), ins_sorted p _ ih.2⟩

/-! ### `__eq__` -/

/-- `a and b and …`: the first value that is false, and what comes after it is not evaluated; or else the last one. -/
def allM : List (M (St × τ) V) → M (St × τ) V
  | [] => pure (boolV true)
  | [m] => m
  | m :: l => m >>= fun x s => if W.truthy x s = true then allM l s else (.ok x, s)
/-- The same for tests. -/
def allB : List (M (St × τ) Bool) → M (St × τ) Bool
  | [] => pure true
  | m :: l => m >>= fun b => if b = true then allB l else pure false
/-- Two items of a tuple of pairs are equal: the names are the same, and the values are the same object or `==` says it. -/
def itemEq (p q : PStr × V) : M (St × τ) Bool := if p.1 ≠ q.1 then pure false else if W.same p.2 q.2 = true then pure true else W.eq p.2 q.2 >>= fun x s => (.ok (W.truthy x s), s)
theorem pairsEq_cons (n m : PStr) (v w : V) (l k : Names) : pairsEq W ((n, v) :: l) ((m, w) :: k) = if n ≠ m then pure false else if W.same v w then pairsEq W l k else W.eq v w >>= fun e s => if W.truthy e s then pairsEq W l k s else (.ok false, s) := by
  conv => lhs; unfold pairsEq
theorem bindW {σ : Type} (m : M σ V) (t : V → σ → Bool) (k : M σ Bool) : (m >>= (fun e s => if t e s = true then k s else (.ok false, s) : V → M σ Bool)) = ((m >>= (fun x s => (.ok (t x s), s) : V → M σ Bool)) >>= fun b => if b = true then k else pure false) := by
  funext s; rcases h : m s with ⟨_ | x, s'⟩
  · exact (bind_err h).trans (bind_err (bind_err h)).symm
  · have h2 : (m >>= (fun x s => (.ok (t x s), s) : V → M σ Bool)) s = (.ok (t x s'), s') := bind_ok h
    refine (bind_ok h).trans (Eq.trans ?_ (bind_ok h2).symm); cases t x s' <;> rfl
theorem pairs_all : ∀ a b : Names, pairsEq W a b = allB ((a.zip b).map (fun p => itemEq W p.1 p.2) ++ [pure (decide (a.length = b.length))])
  | [], [] => by unfold pairsEq; rfl
  | [], q :: b => by unfold pairsEq; rfl
  | p :: a, [] => by unfold pairsEq; rfl
  | (n, v) :: a, (m, w) :: b => by
    have ih := pairs_all a b
    show _ = (itemEq W (n, v) (m, w) >>= fun x => if x = true then allB ((a.zip b).map (fun p => itemEq W p.1 p.2) ++ [pure (decide (a.length + 1 = b.length + 1))]) else pure false)
    have hl : decide (a.length + 1 = b.length + 1) = decide (a.length = b.length) := by simp
    rw [hl, ← ih, pairsEq_cons]; unfold itemEq; dsimp only
    by_cases h : n = m
    · subst h; simp only [ne_eq, not_true_eq_false, if_false]; by_cases h2 : W.same v w = true
      · simp only [h2, if_true]; rfl
      · simp only [h2, Bool.false_eq_true, if_false]; exact bindW (W.eq v w) W.truthy (pairsEq W a b)
    · simp only [ne_eq, h, not_false_eq_true, if_true]; rfl
/-- Two dicts of cells are equal: the same number of names, and each name of the one has the same cell in the other. Anything else is equal if it is the same object: None, or one cell. -/
def SameCell (c d : Cell) : Prop := (∃ l m, c = .dict l ∧ d = .dict m ∧ l.length = m.length ∧ ∀ p ∈ l, m.lookup p.1 = some p.2) ∨ (c = d ∧ ∀ l, c ≠ .dict l)
theorem cellEq_iff (c d : Cell) : cellEq c d = true ↔ SameCell c d := by
  unfold SameCell; cases c <;> cases d <;> simp [cellEq]
/-- The last comparison: None for no names; two tuples of pairs in the order of the names, item by item, and then the lengths; a tuple is not equal to None. -/
def ExtraEqIs (a b : Option Names) (m : M (St × τ) V) : Prop := let k := fun (n : Option Names) => n.getD []
  (k a = [] ∧ k b = [] → m = pure (boolV true)) ∧ (¬ (k a = [] ↔ k b = []) → m = pure (boolV false)) ∧
  (k a ≠ [] ∧ k b ≠ [] → m = (allB (((sortN (k a)).zip (sortN (k b))).map (fun p => itemEq W p.1 p.2) ++ [pure (decide ((sortN (k a)).length = (sortN (k b)).length))]) >>= fun b => pure (boolV b)))
/-- `ref == other`. NotImplemented for what is no ForwardRef. Or else the texts of both, which can store them, and then seven comparisons with `and`: the texts; the modules with `==`; the globals are the same object; the class flags with `==`; the cells; the owners with `==`; the extra names. The result is the value of the first comparison that is false, which is not always a bool, or that of the last. `is_argument`, the code, the tree and the stored text do not count. -/
def EqIs (i : Nat × V × (St × τ)) (r : R (Option V) × (St × τ)) : Prop := let (i, other, s) := i
  ((∀ j, other = .st j → (s.1.fr j).isRef = false) → r = (.ok none, s)) ∧ ∀ j, other = .st j → (s.1.fr j).isRef = true → ∀ o, ArgIs W i s o → Then o r fun t s1 => ∀ o, ArgIs W j s1 o → Then o r fun u s2 => let f := s2.1.fr i; let g := s2.1.fr j
    ∀ b, (b = true ↔ SameCell f.cell g.cell) → ∀ m, ExtraEqIs W f.extra g.extra m →
      Then (allM W [pure (boolV (decide (t = u))), W.eq f.module g.module, pure (boolV (decide (f.globals = g.globals))), W.eq f.isClass g.isClass, pure (boolV b), W.eq (ownV f.owner) (ownV g.owner), m] s2) r fun x s3 => r = (.ok (some x), s3)
def extraM (a b : Option Names) : M (St × τ) V := match extraKey a, extraKey b with
  | none, none => pure (boolV true)
  | some a, some b => do let r ← pairsEq W a b; pure (boolV r)
  | _, _ => pure (boolV false)
theorem extraEqC (a b : Option Names) (m : M (St × τ) V) : ExtraEqIs W a b m ↔ m = extraM W a b := by
  unfold ExtraEqIs extraM extraKey; dsimp only
  by_cases ha : a.getD [] = [] <;> by_cases hb : b.getD [] = [] <;> simp [ha, hb, pairs_all]
/-- The two truth values. -/
def BoolLaw : Prop := ∀ b s, W.truthy (boolV b) s = b
theorem eqRefE (hb : BoolLaw W) : OnlyP (EqIs W) (fun i => eqRef W i.1 i.2.1 i.2.2) := by
  rintro ⟨i, other, s⟩ r; unfold EqIs; dsimp only
  by_cases h : ∃ j, other = .st j ∧ (s.1.fr j).isRef = true
  · obtain ⟨j, rfl, hj⟩ := h
    have h0 : (∀ j', V.st j = .st j' → (s.1.fr j').isRef = false) ↔ False := ⟨fun h => Bool.false_ne_true ((h j rfl).symm.trans hj), False.elim⟩
    simp only [h0, false_implies, true_and, V.st.injEq, forall_eq', hj, Bool.true_eq_false, reduceCtorEq, false_implies, true_and, forall_const]
    have ht : ∀ (P : Prop) [Decidable P] (k : M (St × τ) V), ((pure (boolV (decide P)) : M (St × τ) V) >>= fun x s => if W.truthy x s = true then k s else (.ok x, s)) = if ¬ P then pure (boolV false) else k := by
      intro P _ k; funext s; show (if W.truthy (boolV (decide P)) s = true then k s else (.ok (boolV (decide P)), s)) = _
      rw [hb]; by_cases h : P <;> simp [h]; rfl
    have hc : ∀ (c : Bool) (k : M (St × τ) V), ((pure (boolV c) : M (St × τ) V) >>= fun x s => if W.truthy x s = true then k s else (.ok x, s)) = if ¬ c = true then pure (boolV false) else k := by
      intro c k; have := ht (c = true) k; rwa [show decide (c = true) = c by cases c <;> rfl] at this
    have e : eqRef W i (.st j) s = (argOf W i >>= fun t => argOf W j >>= fun u => fun s2 => (allM W [pure (boolV (decide (t = u))), W.eq (s2.1.fr i).module (s2.1.fr j).module, pure (boolV (decide ((s2.1.fr i).globals = (s2.1.fr j).globals))), W.eq (s2.1.fr i).isClass (s2.1.fr j).isClass, pure (boolV (cellEq (s2.1.fr i).cell (s2.1.fr j).cell)), W.eq (ownV (s2.1.fr i).owner) (ownV (s2.1.fr j).owner), extraM W (s2.1.fr i).extra (s2.1.fr j).extra] >>= fun x => pure (some x)) s2) s := by
      unfold eqRef; dsimp only; rw [if_pos hj]; refine congrFun (congrArg _ (funext fun t => congrArg _ (funext fun u => funext fun s2 => ?_))) s
      unfold allM allM allM allM allM allM allM; rw [ht, ht, hc]; rfl
    rw [e, via (argC W i s) fun o => Then o r _]; refine thenC (argOf W i) _ s r _ fun t s1 => ?_
    rw [via (argC W j s1) fun o => Then o r _]; refine thenC (argOf W j) _ s1 r _ fun u s2 => ?_
    have hs : ∀ b : Bool, (b = true ↔ SameCell (s2.1.fr i).cell (s2.1.fr j).cell) ↔ b = cellEq (s2.1.fr i).cell (s2.1.fr j).cell := by
      intro b; rw [← cellEq_iff]; cases b <;> cases cellEq (s2.1.fr i).cell (s2.1.fr j).cell <;> simp
    simp only [hs, forall_eq, extraEqC]
    exact thenC (allM W _) _ s2 r _ fun _ _ => Iff.rfl
  · have h1 : ∀ j, other = .st j → (s.1.fr j).isRef = false := fun j e => Bool.eq_false_iff.2 fun hj => h ⟨j, e, hj⟩
    have e : eqRef W i other s = (.ok none, s) := by
      unfold eqRef; split
      · rename_i j; rw [h1 j rfl]; rfl
      · rfl
    rw [e]; exact ⟨fun k => k.1 h1, fun k => ⟨fun _ => k, fun j e hj => absurd ((h1 j e).symm.trans hj) Bool.false_ne_true⟩⟩

/-! ### `__hash__`, `|`, repr -/

/-- `hash(ref)`: the hash of a tuple of the text, which can be stored by this, the module, the identity of the globals, the class flag, the cell, the owner and the extra names. A dict of cells counts by its pairs of name and identity, in the order of the names, and a single cell or None by its identity; the extra names count by their pairs in the order of the names, and as None if there are none. The four slots that `__eq__` does not look at do not count here. -/
def HashRefIs (i : Nat × (St × τ)) (r : R Int × (St × τ)) : Prop := ∀ o, ArgIs W i.1 i.2 o → Then o r fun t s => let f := s.1.fr i.1
  ∀ c, ((∀ l, f.cell = .dict l → c = .dict (sortN l)) ∧ ((∀ l, f.cell ≠ .dict l) → c = f.cell)) → ∀ x, ((f.extra.getD [] = [] → x = none) ∧ (¬ f.extra.getD [] = [] → x = some (sortN (f.extra.getD [])))) →
    r = W.hash { text := t, module := f.module, globals := f.globals, isClass := f.isClass, cell := c, owner := f.owner, extra := x } s
theorem hashRefE : OnlyP (HashRefIs W) (fun i => hashRef W i.1 i.2) := by
  rintro ⟨i, s⟩ r; unfold HashRefIs; dsimp only
  rw [via (argC W i s) fun o => Then o r _]; refine thenC (argOf W i) _ s r _ fun t s => ?_
  have h1 : ∀ c, ((∀ l, (s.1.fr i).cell = .dict l → c = .dict (sortN l)) ∧ ((∀ l, (s.1.fr i).cell ≠ .dict l) → c = (s.1.fr i).cell)) ↔ c = cellKey (s.1.fr i).cell := by
    intro c; cases (s.1.fr i).cell <;> simp [cellKey]
  have h2 : ∀ x, (((s.1.fr i).extra.getD [] = [] → x = none) ∧ (¬ (s.1.fr i).extra.getD [] = [] → x = some (sortN ((s.1.fr i).extra.getD [])))) ↔ x = extraKey (s.1.fr i).extra := fun x => iteC Iff.rfl Iff.rfl
  rw [via h1 fun c => ∀ x, _ → r = _, via h2 fun x => r = _]; exact Iff.rfl
/-- `ref | other` and `other | ref`: `types.UnionType[…]` with the two in this order, for every `other`; its outcome is the outcome. -/
def OrIs (left : Bool) (i : Nat × V × (St × τ)) (r : R V × (St × τ)) : Prop := (left = true → r = W.union (.st i.1) i.2.1 i.2.2) ∧ (left = false → r = W.union i.2.1 (.st i.1) i.2.2)
theorem orE : OnlyP (OrIs W true) (fun i => orRef W i.1 i.2.1 i.2.2) ∧ OnlyP (OrIs W false) (fun i => rorRef W i.1 i.2.1 i.2.2) :=
  ⟨fun i r => by unfold OrIs; simp; exact Iff.rfl, fun i r => by unfold OrIs; simp; exact Iff.rfl⟩
/-- `repr(ref)`: `ForwardRef(`, the repr of the resolved text, and then what differs from the default: `, module=` with its repr if it is not None, `, is_class=True` if the flag is true, `, owner=` with its repr if it is not None; and `)`. The parts are made in the order module, flag, owner, text. -/
def ReprRefIs (i : Nat × (St × τ)) (r : R PStr × (St × τ)) : Prop := let (i, s) := i
  ∀ o : R PStr × (St × τ), (((s.1.fr i).module ≠ .k .none → Then (W.repr (s.1.fr i).module s) o fun t s1 => o = (.ok (cs ", module=" ++ t), s1)) ∧ (¬ (s.1.fr i).module ≠ .k .none → o = (.ok [], s))) → Then o r fun a s1 => let f := s1.1.fr i
    ∀ b, ((W.truthy f.isClass s1 = true → b = cs ", is_class=True") ∧ (¬ W.truthy f.isClass s1 = true → b = [])) →
    ∀ o : R PStr × (St × τ), ((f.owner = none → o = (.ok [], s1)) ∧ ∀ w, f.owner = some w → Then (W.repr (.obj w) s1) o fun t s2 => o = (.ok (cs ", owner=" ++ t), s2)) → Then o r fun c s2 =>
      ∀ o, ResolvedIs W i s2 o → Then o r fun t s3 => Then (W.repr (.k (.str t)) s3) r fun t s4 => r = (.ok (cs "ForwardRef(" ++ t ++ a ++ b ++ c ++ cs ")"), s4)
def modPart (f : Fr) : M (St × τ) PStr := if f.module ≠ .k .none then W.repr f.module >>= fun t => pure (cs ", module=" ++ t) else pure []
def ownPart (f : Fr) : M (St × τ) PStr := match f.owner with | none => pure [] | some o => W.repr (.obj o) >>= fun t => pure (cs ", owner=" ++ t)
theorem reprRefE : OnlyP (ReprRefIs W) (fun i => reprRef W i.1 i.2) := by
  rintro ⟨i, s⟩ r; unfold ReprRefIs; dsimp only
  have e : reprRef W i s = (modPart W (s.1.fr i) >>= fun a => fun s1 => (ownPart W (s1.1.fr i) >>= fun c => resolvedStr W i >>= fun t => W.repr (.k (.str t)) >>= fun t => pure (cs "ForwardRef(" ++ t ++ a ++ (if W.truthy (s1.1.fr i).isClass s1 = true then cs ", is_class=True" else []) ++ c ++ cs ")")) s1) s := by
    unfold reprRef; refine congrArg (fun k => (modPart W (s.1.fr i) >>= k) s) (funext fun a => funext fun s1 => ?_)
    show ((match (s1.1.fr i).owner with | some o => _ | none => _ : M (St × τ) PStr) >>= _) s1 = _; unfold ownPart; cases (s1.1.fr i).owner <;> rfl
  have h1 : ∀ o : R PStr × (St × τ), (((s.1.fr i).module ≠ .k .none → Then (W.repr (s.1.fr i).module s) o fun t s1 => o = (.ok (cs ", module=" ++ t), s1)) ∧ (¬ (s.1.fr i).module ≠ .k .none → o = (.ok [], s))) ↔ o = modPart W (s.1.fr i) s := by
    intro o; unfold modPart; rw [iteApp]; exact iteC (thenC (W.repr (s.1.fr i).module) _ s o _ fun _ _ => Iff.rfl) Iff.rfl
  rw [e, via h1 fun o => Then o r _]; refine thenC (modPart W _) _ s r _ fun a s1 => ?_
  have h2 : ∀ b, ((W.truthy (s1.1.fr i).isClass s1 = true → b = cs ", is_class=True") ∧ (¬ W.truthy (s1.1.fr i).isClass s1 = true → b = [])) ↔ b = if W.truthy (s1.1.fr i).isClass s1 = true then cs ", is_class=True" else [] := fun b => iteC Iff.rfl Iff.rfl
  have h3 : ∀ o : R PStr × (St × τ), (((s1.1.fr i).owner = none → o = (.ok [], s1)) ∧ ∀ w, (s1.1.fr i).owner = some w → Then (W.repr (.obj w) s1) o fun t s2 => o = (.ok (cs ", owner=" ++ t), s2)) ↔ o = ownPart W (s1.1.fr i) s1 := by
    intro o; unfold ownPart; cases (s1.1.fr i).owner with
    | none => simp; exact Iff.rfl
    | some w => simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']; exact thenC (W.repr (.obj w)) _ s1 o _ fun _ _ => Iff.rfl
  rw [via h2 fun b => ∀ o, _ → Then o r _, via h3 fun o => Then o r _]; refine thenC (ownPart W _) _ s1 r _ fun c s2 => ?_
  rw [via (resolvedC W i s2) fun o => Then o r _]; exact thenC (resolvedStr W i) _ s2 r _ fun t s3 => thenC (W.repr (.k (.str t))) _ s3 r _ fun _ _ => Iff.rfl
/-- `__init_subclass__`: every argument, the same TypeError; no argument is looked at and nothing changes. -/
def SubIs {σ α : Type} (i : List V × List (PStr × V) × σ) (r : R α × σ) : Prop := r = (.error ("TypeError", cs "Cannot subclass ForwardRef"), i.2.2)
theorem subE {σ α : Type} : OnlyP (SubIs (σ := σ) (α := α)) (fun i => initSubclass i.1 i.2.1 i.2.2) := fun _ _ => Iff.rfl
/-- `_ExtraNameFixer(names)`: an object with one attribute, `extra_names`, the dict that was given, itself. -/
def FixerIs (names : Names) (r : List (String × Names)) : Prop := r = [("extra_names", names)]
theorem fixerE : OnlyP FixerIs initFixer := fun _ _ => Iff.rfl
end PyLean.CoreLibs.AnnotLib
