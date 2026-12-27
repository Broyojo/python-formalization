import PyLean.CoreLibs.TypingMod.Rows18
import PyLean.CoreLibs.TypingMod.Proto

/-! What the registry names for Lib/typing.py, nineteenth part: protocols. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

theorem iteC {α : Type} {P A B : Prop} [Decidable P] {a b r : α} (h1 : A ↔ r = a) (h2 : B ↔ r = b) : ((P → A) ∧ (¬ P → B)) ↔ r = if P then a else b := by rw [h1, h2]; exact iteE P a b r
theorem afterC {α β : Type} {m : R α} {r : R β} {f : α → R β} {k : α → Prop} (h : ∀ a, k a ↔ r = f a) : After m r k ↔ r = (do let a ← m; f a) := (after_congr h).trans (after_iff m r f)
/-- A loop that ends with the outcome of the first item for which `St` gives one, and with `d` if there is none. -/
def FirstOf {α β : Type} (St : α → Option β → Prop) (l : List α) (d r : β) : Prop := ((∀ x ∈ l, St x none) → r = d) ∧ ∀ u x w b, l = u ++ x :: w → (∀ y ∈ u, St y none) → St x (some b) → r = b
theorem firstOf {α β : Type} {St : α → Option β → Prop} {f : α → Option β} (h : OnlyP St f) (l : List α) (d r : β) : FirstOf St l d r ↔ r = (l.findSome? f).getD d := by
  have h1 : ∀ x o, St x o ↔ o = f x := fun x o => h x o
  unfold FirstOf; simp only [h1]; constructor
  · rintro ⟨a, b⟩
    cases hf : l.findSome? f with
    | none => exact a fun x hx => ((List.findSome?_eq_none_iff.1 hf) x hx).symm
    | some v => obtain ⟨p, x, q, e, h2, h3⟩ := split_of_findSome f l v hf; exact b p x q v e (fun y hy => (h2 y hy).symm) h3.symm
  · rintro rfl; refine ⟨fun k => ?_, fun u x w b e k1 k2 => ?_⟩
    · rw [List.findSome?_eq_none_iff.2 fun x hx => (k x hx).symm]; rfl
    · subst e; rw [List.findSome?_append, List.findSome?_eq_none_iff.2 fun x hx => (k1 x hx).symm, List.findSome?_cons, ← k2]; rfl
abbrev TE (s : String) : Er := ("TypeError", cs s)

/-! ### The helpers -/

/-- The annotations of a class: `__annotations__`, or, after an Exception, those of annotationlib as forward references. -/
def AnnosIs (b : PB) (r : R (List PStr)) : Prop := (∀ l, b.ann = .ok l → r = .ok l) ∧ (∀ e, b.ann = .error (true, e) → r = b.fwd) ∧ ∀ e, b.ann = .error (false, e) → r = .error e
theorem annosE : OnlyP AnnosIs PB.annos := by
  rintro ⟨n, d, a, f⟩ r; unfold AnnosIs PB.annos; dsimp only
  rcases a with ⟨_ | _, e⟩ | l <;> simp
/-- The first exception of a class passes. Else a set: a name is in it exactly if a class of the MRO that is not the last and is not called Protocol or Generic has it in `__dict__` or in its annotations, it does not start with `_abc_`, and it is none of the excluded ones. -/
def AttrsOk (mro : List PB) (r : R (List PStr)) : Prop :=
  let Skip := fun (b : PB) => b.name = cs "Protocol" ∨ b.name = cs "Generic"
  (∀ u b w e, mro.dropLast = u ++ b :: w → (∀ c ∈ u, ¬ Skip c → ∃ l, c.annos = .ok l) → ¬ Skip b → b.annos = .error e → r = .error e) ∧
  ((∀ b ∈ mro.dropLast, ¬ Skip b → ∃ l, b.annos = .ok l) → ∃ s, r = .ok s ∧ s.Nodup ∧ ∀ a, a ∈ s ↔ (∃ b ∈ mro.dropLast, ¬ Skip b ∧ (a ∈ b.dict.map (·.1) ∨ ∃ l, b.annos = .ok l ∧ a ∈ l)) ∧ ¬ (cs "_abc_") <+: a ∧ a ∉ excluded.map cs)
theorem mem_member (a : PStr) : isMember a = true ↔ ¬ (cs "_abc_") <+: a ∧ a ∉ excluded.map cs := by
  unfold isMember; rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', ← Bool.not_eq_true, ← Bool.not_eq_true, List.isPrefixOf_iff_prefix, List.contains_iff_mem]
theorem mapM_ok {α β : Type} (f : α → R β) : ∀ l : List α, (∀ x ∈ l, ∃ y, f x = .ok y) → ∃ ys, l.mapM f = .ok ys ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ l, f x = .ok y
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨y, hy⟩ := h a (.head _); obtain ⟨ys, h1, h2⟩ := mapM_ok f l fun x hx => h x (.tail _ hx)
    refine ⟨y :: ys, by rw [List.mapM_cons, hy, h1]; rfl, fun z => ?_⟩
    rw [List.mem_cons, h2]; constructor
    · rintro (rfl | ⟨x, hx, e⟩)
      · exact ⟨a, .head _, hy⟩
      · exact ⟨x, .tail _ hx, e⟩
    · rintro ⟨x, hx, e⟩; rcases List.mem_cons.1 hx with rfl | hx
      · rw [hy] at e; cases e; exact .inl rfl
      · exact .inr ⟨x, hx, e⟩
theorem mapM_err {α β : Type} (f : α → R β) (b : α) (e : Er) (w : List α) (hb : f b = .error e) : ∀ u : List α, (∀ x ∈ u, ∃ y, f x = .ok y) → (u ++ b :: w).mapM f = .error e
  | [], _ => by rw [List.nil_append, List.mapM_cons, hb]; rfl
  | a :: u, h => by obtain ⟨y, hy⟩ := h a (.head _); rw [List.cons_append, List.mapM_cons, hy, mapM_err f b e w hb u fun x hx => h x (.tail _ hx)]; rfl
theorem attrsOk (mro : List PB) : AttrsOk mro (protocolAttrs mro) := by
  unfold AttrsOk protocolAttrs; dsimp only
  have hs : ∀ b : PB, (b.name = cs "Protocol" ∨ b.name = cs "Generic") → b.members = .ok [] := fun b h => by unfold PB.members; rw [if_pos h]
  have hn : ∀ (b : PB) l, ¬ (b.name = cs "Protocol" ∨ b.name = cs "Generic") → b.annos = .ok l → b.members = .ok ((b.dict.map (·.1) ++ l).filter isMember) := fun b l h k => by unfold PB.members; rw [if_neg h, k]; rfl
  have ho : ∀ b : PB, (¬ (b.name = cs "Protocol" ∨ b.name = cs "Generic") → ∃ l, b.annos = .ok l) → ∃ l, b.members = .ok l := fun b h => by
    by_cases k : b.name = cs "Protocol" ∨ b.name = cs "Generic"
    · exact ⟨_, hs b k⟩
    · obtain ⟨l, hl⟩ := h k; exact ⟨_, hn b l k hl⟩
  refine ⟨fun u b w e h1 h2 h3 h4 => ?_, fun h => ?_⟩
  · rw [h1, mapM_err PB.members b e w (by unfold PB.members; rw [if_neg h3, h4]; rfl) u fun x hx => ho x (h2 x hx)]; rfl
  · obtain ⟨ys, h1, h2⟩ := mapM_ok PB.members mro.dropLast fun x hx => ho x (h x hx)
    refine ⟨_, by rw [h1]; rfl, nodup_eraseDups' _ _ (Nat.le_refl _), fun a => ?_⟩
    rw [List.mem_eraseDups, List.mem_flatten, ← mem_member]; constructor
    · rintro ⟨l, hl, ha⟩; obtain ⟨b, hb, e⟩ := (h2 l).1 hl
      by_cases k : b.name = cs "Protocol" ∨ b.name = cs "Generic"
      · rw [hs b k] at e; cases e; cases ha
      · obtain ⟨m, hm⟩ := h b hb k; rw [hn b m k hm] at e; cases e
        obtain ⟨h3, h4⟩ := List.mem_filter.1 ha
        exact ⟨⟨b, hb, k, (List.mem_append.1 h3).imp id fun h => ⟨m, hm, h⟩⟩, h4⟩
    · rintro ⟨⟨b, hb, k, h3⟩, h4⟩; obtain ⟨m, hm⟩ := h b hb k
      refine ⟨_, (h2 _).2 ⟨b, hb, hn b m k hm⟩, List.mem_filter.2 ⟨List.mem_append.2 (h3.imp id fun ⟨l, h5, h6⟩ => ?_), h4⟩⟩
      rw [hm] at h5; cases h5; exact h6
/-- A TypeError for a protocol; nothing for a class whose `__init__` is another one. Else the first `__init__` in the MRO that is not this function, or `object.__init__`, is assigned to the class and called with the arguments. -/
def NoInitIs (i : NI × List Ob × Kw) (r : Option Nat × R Unit) : Prop :=
  (i.1.prot = true → r = (none, .error (TE "Protocols cannot be instantiated"))) ∧ (¬ i.1.prot = true → (i.1.init ≠ 0 → r = (none, .ok ())) ∧ (¬ i.1.init ≠ 0 →
    ∀ n, FirstOf (fun x o => (∀ m, x = some m → m ≠ 0 → o = some m) ∧ (x = none ∨ x = some 0 → o = none)) i.1.mro 1 n → r = (some n, i.1.call n i.2.1 i.2.2)))
theorem noInitE : OnlyP NoInitIs (fun i => noInit i.1 i.2.1 i.2.2) := by
  rintro ⟨c, a, k⟩ r; unfold NoInitIs noInit
  refine iteC Iff.rfl (iteC Iff.rfl ?_)
  have h : OnlyP (fun (x : Option Nat) o => (∀ m, x = some m → m ≠ 0 → o = some m) ∧ (x = none ∨ x = some 0 → o = none)) realInit := by
    intro x o; unfold realInit; cases x with
    | none => simp
    | some n => by_cases e : n = 0 <;> simp [e]
  simp only [firstOf h, forall_eq]
/-- The name of the module of the frame `depth + 1`, or the default for None and for "". If the function for this is missing, `__name__` of the globals of that frame, or the default; None if this is missing or there is no such frame. -/
def CallerIs (i : (Nat → R (Option PStr)) × (Nat → R (Option PStr)) × Nat × PStr) (r : R (Option PStr)) : Prop :=
  (∀ n, i.1 (i.2.2.1 + 1) = .ok n → (n = none ∨ n = some [] → r = .ok (some i.2.2.2)) ∧ (¬ (n = none ∨ n = some []) → r = .ok n)) ∧
  ∀ e, i.1 (i.2.2.1 + 1) = .error e → (e.1 = "AttributeError" → (∀ n, i.2.1 (i.2.2.1 + 1) = .ok n → r = .ok (some (n.getD i.2.2.2))) ∧ ∀ e, i.2.1 (i.2.2.1 + 1) = .error e → (e.1 = "AttributeError" ∨ e.1 = "ValueError" → r = .ok none) ∧ (¬ (e.1 = "AttributeError" ∨ e.1 = "ValueError") → r = .error e)) ∧ (¬ e.1 = "AttributeError" → r = .error e)
theorem callerE : OnlyP CallerIs (fun i => callerF i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨m, f, d, x⟩ r; unfold CallerIs callerF; dsimp only
  cases m (d + 1) with
  | ok n => simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]; rw [iteE]; split <;> rfl
  | error e =>
    simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]
    refine iteC ?_ Iff.rfl
    cases f (d + 1) with
    | ok n => simp
    | error e => simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]; exact iteE ..
/-- `_allow_reckless_class_checks(depth)` passes its depth on, and is true exactly for these three modules and None. The other: a cached value is given; else the import, whose value is cached and whose exception is not. The last: a TypeError exactly if the argument is no class. -/
def SmallIs : Prop := (∀ c d r, After (c d) r (fun n => ∃ b, r = .ok b ∧ (b = true ↔ n = some (cs "abc") ∨ n = some (cs "_py_abc") ∨ n = some (cs "functools") ∨ n = none)) ↔ r = reckless c d) ∧
  (∀ x i, lazyLoad (some x) i = (.ok x, some x)) ∧ (∀ x, lazyLoad none (.ok x) = (.ok x, some x)) ∧ (∀ e, lazyLoad none (.error e) = (.error e, none)) ∧
  (∀ t r, ((t = false → r = .error (TE "issubclass() arg 1 must be a class")) ∧ (t = true → r = .ok ())) ↔ r = arg1 t)
theorem smallIs : SmallIs := by
  refine ⟨fun c d r => afterC fun n => ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun t r => by cases t <;> simp [arg1, tErr]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨b, rfl, h⟩; exact congrArg _ (by rw [Bool.eq_iff_iff, h]; simp)
  · rintro rfl; exact ⟨_, rfl, by simp⟩

/-! ### `_ProtocolMeta` -/

abbrev Sup := PStr → List Bs → Kw → Kw → R Ob
/-- With a base Protocol, but for the class Protocol itself, the first base that is neither object nor Generic nor in the list of allowed classes nor a protocol is a TypeError. Else the call of ABCMeta with the same arguments. -/
def MetaNewIs (sup : Sup) (i : PStr × List Bs × Kw × Kw) (r : R Ob) : Prop :=
  let s := sup i.1 i.2.1 i.2.2.1 i.2.2.2
  ((i.1 = cs "Protocol" ∧ i.2.1.map (·.isG) = [true]) → r = s) ∧ (¬ (i.1 = cs "Protocol" ∧ i.2.1.map (·.isG) = [true]) → ((∃ b ∈ i.2.1, b.isP = true) →
    FirstOf (fun b o => let Good := b.plain = true ∨ (∃ p ∈ allowlist, cs p.1 = b.module ∧ b.name ∈ p.2.map cs) ∨ b.prot = true; (Good → o = none) ∧ (¬ Good → ∃ x, o = some x ∧ After b.rep x fun t => x = .error ("TypeError", cs "Protocols can only inherit from other protocols, got " ++ t))) i.2.1 s r) ∧
    (¬ (∃ b ∈ i.2.1, b.isP = true) → r = s))
theorem metaNewE (sup : Sup) : OnlyP (MetaNewIs sup) (fun i => metaNew sup i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨n, bs, ns, kw⟩ r; unfold MetaNewIs metaNew; dsimp only
  have hs : (∃ b ∈ bs, b.isP = true) ↔ bs.any (·.isP) = true := by simp
  rw [hs]; refine iteC Iff.rfl (iteC (firstOf ?_ _ _ _) Iff.rfl)
  intro b o; unfold badBase; dsimp only
  have ha : (∃ p ∈ allowlist, cs p.1 = b.module ∧ b.name ∈ p.2.map cs) ↔ allowed b.module b.name = true := by unfold allowed; rw [List.any_eq_true]; simp only [decide_eq_true_eq]
  rw [ha]; refine iteC Iff.rfl ?_
  constructor
  · rintro ⟨x, rfl, h⟩; exact congrArg some ((after_iff _ _ _).1 h)
  · rintro rfl; exact ⟨_, rfl, (after_iff _ _ _).2 rfl⟩
/-- `super().__init__`, then for a protocol `__protocol_attrs__` is what `_get_protocol_attrs` gives; for another class nothing is assigned. -/
def MetaInitIs (i : R Unit × Bool × R (List PStr)) (r : R (Option (List PStr))) : Prop := After i.1 r fun _ => (i.2.1 = true → After i.2.2 r fun l => r = .ok (some l)) ∧ (¬ i.2.1 = true → r = .ok none)
theorem metaInitE : OnlyP MetaInitIs (fun i => metaInit i.1 i.2.1 i.2.2) := fun _ _ => afterC fun _ => iteC (after_iff _ _ _) Iff.rfl
/-- The DeprecationWarning for a protocol that has only inherited `_is_runtime_protocol`. -/
def DeprIs (c : PC) (r : R Unit) : Prop := (c.inherited = true → After c.rep r fun t => r = c.warn (t ++ cs " isn't explicitly decorated with @runtime_checkable but it is used in issubclass() or isinstance(). Instance and class checks can only be used with @runtime_checkable protocols. This will raise a TypeError in Python 3.20.")) ∧ (¬ c.inherited = true → r = .ok ())
theorem deprE : OnlyP DeprIs PC.deprecated := fun _ _ => iteC (after_iff _ _ _) Iff.rfl
/-- `issubclass(other, cls)`. For Protocol that of `type`. For a class that is no protocol, and for a protocol if the caller is one of the allowed modules, that of ABCMeta. Else: a TypeError if the protocol is not runtime-checkable; the warning; a TypeError with the sorted members that are no methods, if there are any and the class has the hook of a protocol; that of ABCMeta. Before each of the two TypeErrors an `other` that is no class is another TypeError. -/
def SubIs (E : Env) (i : PC × Bool) (r : R Bool) : Prop := let c := i.1
  (c.isP = true → r = c.ty) ∧ (¬ c.isP = true → (¬ c.prot = true → r = c.abc) ∧ (¬ ¬ c.prot = true → After c.reck r fun a => (a = true → r = c.abc) ∧ (¬ a = true →
    (¬ c.runtime = true → After (arg1 i.2) r fun _ => r = .error (TE "Instance and class checks can only be used with @runtime_checkable protocols")) ∧ (¬ ¬ c.runtime = true → ∀ d, DeprIs c d → After d r fun _ =>
      (c.nonCallable ≠ [] ∧ c.hook = true → After (arg1 i.2) r fun _ => r = .error ("TypeError", cs "Protocols with non-method members don't support issubclass(). Non-method members: " ++ joinS ((sorted c.nonCallable).map E.sRep) ++ cs ".")) ∧
      (¬ (c.nonCallable ≠ [] ∧ c.hook = true) → r = c.abc)))))
theorem subE (E : Env) : OnlyP (SubIs E) (fun i => subCheck E i.1 i.2) := by
  rintro ⟨c, t⟩ r; unfold SubIs subCheck; dsimp only
  refine iteC Iff.rfl (iteC Iff.rfl (afterC fun a => iteC Iff.rfl (iteC (after_iff _ _ _) ?_)))
  exact (viaE deprE c (fun d => After d r _)).trans (afterC fun _ => iteC (after_iff _ _ _) Iff.rfl)
/-- What `sorted` gives has the same items, none after a greater one. -/
theorem sortedIs (l : List PStr) : (sorted l).Perm l ∧ (sorted l).Pairwise (fun a b => ¬ b < a) := by
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b : PStr => !(decide (b < a))) (fun a b c h1 h2 => ?_) (fun a b => ?_) l
  · exact this.imp fun h => by simpa using h
  · simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt] at *; exact List.le_trans h1 h2
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.not_lt]; exact List.le_total a b
/-- `isinstance(x, cls)`. For Protocol that of `type`; for a class that is no protocol that of ABCMeta. A protocol that is not runtime-checkable is a TypeError, unless the caller is one of the allowed modules. Then the warning; true if ABCMeta says so; else false exactly if the first member without a value has none by an AttributeError, or is None and is a method; any other exception of `getattr_static` passes. -/
def InstIs (i : PC × List (PStr × R Bool)) (r : R Bool) : Prop := let c := i.1
  let Checks := ∀ d, DeprIs c d → After d r fun _ => After c.abc r fun a => (a = true → r = .ok true) ∧ (¬ a = true → FirstOf (fun m o => (∀ e, m.2 = .error e → (e.1 = "AttributeError" → o = some (.ok false)) ∧ (¬ e.1 = "AttributeError" → o = some (.error e))) ∧
    ∀ z, m.2 = .ok z → (z = true ∧ m.1 ∉ c.nonCallable → o = some (.ok false)) ∧ (¬ (z = true ∧ m.1 ∉ c.nonCallable) → o = none)) i.2 (.ok true) r)
  (c.isP = true → r = c.ty) ∧ (¬ c.isP = true → (¬ c.prot = true → r = c.abc) ∧ (¬ ¬ c.prot = true → (c.runtime = true → Checks) ∧ (¬ c.runtime = true → After c.reck r fun a => (a = true → Checks) ∧ (¬ a = true → r = .error (TE "Instance and class checks can only be used with @runtime_checkable protocols")))))
theorem instE : OnlyP InstIs (fun i => instCheck i.1 i.2) := by
  rintro ⟨c, l⟩ r; unfold InstIs instCheck; dsimp only
  have hm : OnlyP (fun (m : PStr × R Bool) o => (∀ e, m.2 = .error e → (e.1 = "AttributeError" → o = some (.ok false)) ∧ (¬ e.1 = "AttributeError" → o = some (.error e))) ∧
      ∀ z, m.2 = .ok z → (z = true ∧ m.1 ∉ c.nonCallable → o = some (.ok false)) ∧ (¬ (z = true ∧ m.1 ∉ c.nonCallable) → o = none)) (missing c.nonCallable) := by
    rintro ⟨n, v⟩ o; unfold missing; dsimp only; cases v with
    | error e => simp only [Except.error.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, and_true]; exact iteE ..
    | ok z => simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]; exact iteE ..
  have hc := (viaE deprE c (fun d => After d r fun _ => After c.abc r fun a => (a = true → r = .ok true) ∧ (¬ a = true → FirstOf _ l (.ok true) r))).trans (afterC fun _ => afterC fun _ => iteC Iff.rfl (firstOf hm l (.ok true) r))
  exact iteC Iff.rfl (iteC Iff.rfl (iteC hc (afterC fun _ => iteC hc Iff.rfl)))

/-! ### `_proto_hook`, `__init_subclass__`, `runtime_checkable` -/

/-- NotImplemented for a class without its own true `_is_protocol`. Else for each member the first class of the MRO of `other` decides that has it in its `__dict__`, or, if `other` is a protocol, in its annotations; NotImplemented for a member that is None there or that no class has; an exception of the annotations passes; and True if all members are found. -/
def HookIs (i : Bool × List PStr × Bool × List PB) (r : R (Option Bool)) : Prop := (¬ i.1 = true → r = .ok none) ∧ (¬ ¬ i.1 = true →
  FirstOf (fun a (o : Option (R (Option Bool))) => ∀ f : R Bool, FirstOf (fun (b : PB) (q : Option (R Bool)) => (∀ z, b.at a = some z → q = some (.ok (!z))) ∧ (b.at a = none → (i.2.2.1 = true → (∀ e, b.annos = .error e → q = some (.error e)) ∧ ∀ l, b.annos = .ok l → (a ∈ l → q = some (.ok true)) ∧ (¬ a ∈ l → q = none)) ∧ (¬ i.2.2.1 = true → q = none))) i.2.2.2 (.ok false) f →
    (∀ e, f = .error e → o = some (.error e)) ∧ (f = .ok true → o = none) ∧ (f = .ok false → o = some (.ok none))) i.2.1 (.ok (some true)) r)
theorem hookE : OnlyP HookIs (fun i => protoHook i.1 i.2.1 i.2.2.1 i.2.2.2) := by
  rintro ⟨own, as, sub, mro⟩ r; unfold HookIs protoHook; dsimp only
  refine iteC Iff.rfl (firstOf ?_ _ _ _)
  intro a o; unfold found
  have hl : OnlyP (fun (b : PB) (q : Option (R Bool)) => (∀ z, b.at a = some z → q = some (.ok (!z))) ∧ (b.at a = none → (sub = true → (∀ e, b.annos = .error e → q = some (.error e)) ∧ ∀ l, b.annos = .ok l → (a ∈ l → q = some (.ok true)) ∧ (¬ a ∈ l → q = none)) ∧ (¬ sub = true → q = none))) (found1 sub a) := by
    intro b q; unfold found1; dsimp only; cases b.at a with
    | some z => simp
    | none =>
      simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]
      refine iteC ?_ Iff.rfl; cases b.annos with
      | error e => simp
      | ok l => simp only [Except.ok.injEq, forall_eq', reduceCtorEq, false_implies, implies_true, true_and]; exact iteE ..
  simp only [firstOf hl, forall_eq]
  rcases (mro.findSome? (found1 sub a)).getD (.ok false) with e | _ | _ <;> simp
/-- After `super().__init_subclass__`: `_is_protocol` is assigned, that Protocol is a base, unless the class has a true one of its own; the class is a protocol if one of the two is true. A protocol with a true `_is_runtime_protocol` gets the mark of an inherited one; a class without its own `__subclasshook__` gets `_proto_hook`; a protocol with the `__init__` of Protocol gets the one that refuses. -/
def InitSubIs (i : R Unit × Bool × Bool × Bool × Bool × Bool) (r : R Sets) : Prop := let (sup, own, base, runtime, hasHook, init) := i
  After sup r fun _ => ∃ s, r = .ok s ∧ (own = true → s.prot = none) ∧ (own = false → s.prot = some base) ∧ (s.inherited = true ↔ (own = true ∨ base = true) ∧ runtime = true) ∧ (s.hook = true ↔ hasHook = false) ∧ (s.init = true ↔ (own = true ∨ base = true) ∧ init = true)
theorem initSubE : OnlyP InitSubIs (fun i => protoInitSub i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2) := by
  rintro ⟨sup, own, base, runtime, hasHook, init⟩ r; unfold InitSubIs protoInitSub; dsimp only
  refine afterC fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨a, b, c, d⟩, rfl, h1, h2, h3, h4, h5⟩; dsimp only at *
    cases own <;> cases base <;> cases runtime <;> cases hasHook <;> cases init <;> simp_all [pure, Except.pure]
  · rintro rfl; refine ⟨_, rfl, ?_⟩; cases own <;> cases base <;> cases runtime <;> cases hasHook <;> cases init <;> simp
abbrev RcIn := Bool × Bool × R PStr × Bool × List (PStr × Except Exc Bool)
/-- A TypeError for a class that is not a protocol of Generic, and nothing is assigned. Else `_is_runtime_protocol` is True, a mark of an inherited one becomes False, and `__non_callable_proto_members__` has the members that are not callable. An Exception for a member is a TypeError with its name, and any other exception passes; both leave the members before it in the set. -/
def RcIs (E : Env) (i : RcIn) (r : Rc × Option Er) : Prop := let (generic, prot, rep, marked, ms) := i
  (¬ generic = true ∨ ¬ prot = true → r.1 = {} ∧ (∀ t, rep = .ok t → r.2 = some ("TypeError", cs "@runtime_checkable can be only applied to protocol classes, got " ++ t)) ∧ ∀ e, rep = .error e → r.2 = some e) ∧
  (¬ (¬ generic = true ∨ ¬ prot = true) → ∀ u w, ms = u ++ w → (∀ m ∈ u, ∃ b, m.2 = .ok b) → let s : Rc := ⟨true, if marked then some false else none, some ((u.filter fun m => m.2 = .ok false).map (·.1))⟩
    (w = [] → r = (s, none)) ∧ ∀ a x v, w = (a, .error x) :: v → r = (s, some (if x.1 then ("TypeError", cs "Failed to determine whether protocol member " ++ E.sRep a ++ cs " is a method member") else x.2)))
theorem rcE (E : Env) : OnlyP (RcIs E) (fun i => runtimeCheckable E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := by
  rintro ⟨g, p, rep, k, ms⟩ ⟨r, e⟩; unfold RcIs runtimeCheckable; dsimp only
  refine iteC (by cases rep <;> simp) ?_
  have hok : ∀ m : PStr × Except Exc Bool, (∃ b, m.2 = .ok b) ↔ failed E m = none := by rintro ⟨a, ⟨_ | _, x⟩ | b⟩ <;> simp [failed]
  have hsp : ∃ u w, ms = u ++ w ∧ (∀ m ∈ u, failed E m = none) ∧ (w = [] ∨ ∃ a x v, w = (a, .error x) :: v) := by
    clear r e
    induction ms with
    | nil => exact ⟨[], [], rfl, by simp, .inl rfl⟩
    | cons m ms ih =>
      obtain ⟨a, x | b⟩ := m
      · exact ⟨[], _, rfl, by simp, .inr ⟨a, x, ms, rfl⟩⟩
      · obtain ⟨u, w, h1, h2, h3⟩ := ih
        exact ⟨(a, .ok b) :: u, w, by rw [h1]; rfl, List.forall_mem_cons.2 ⟨rfl, h2⟩, h3⟩
  have hv : ∀ u w, ms = u ++ w → (∀ m ∈ u, failed E m = none) → (w = [] ∨ ∃ a x v, w = (a, .error x) :: v) → (ms.takeWhile fun m => (failed E m).isNone) = u ∧ ms.findSome? (failed E) = w.head?.bind (failed E) := by
    rintro u w rfl h h2
    have h3 : ∀ m ∈ u, (failed E m).isNone = true := fun m hm => by rw [h m hm]; rfl
    rw [List.takeWhile_append_of_pos h3, List.findSome?_append, List.findSome?_eq_none_iff.2 h]
    rcases h2 with rfl | ⟨a, ⟨_ | _, x⟩, v, rfl⟩ <;> simp [failed, List.findSome?_cons]
  simp only [hok]
  constructor
  · intro h; obtain ⟨u, w, h1, h2, h3⟩ := hsp; obtain ⟨h4, h5⟩ := hv u w h1 h2 h3; have h6 := h u w h1 h2
    rw [h4, h5]; rcases h3 with rfl | ⟨a, ⟨_ | _, x⟩, v, rfl⟩
    · exact h6.1 rfl
    · exact h6.2 a _ v rfl
    · exact h6.2 a _ v rfl
  · intro h u w h1 h2; refine ⟨fun h3 => ?_, fun a x v h3 => ?_⟩
    · obtain ⟨h4, h5⟩ := hv u w h1 h2 (.inl h3); rw [h, h4, h5, h3]; rfl
    · obtain ⟨h4, h5⟩ := hv u w h1 h2 (.inr ⟨a, x, v, h3⟩); rw [h, h4, h5, h3]; obtain ⟨_ | _, x⟩ := x <;> rfl

/-! ### Wrong functions -/

theorem attrs_same (mro : List PB) (r r' : R (List PStr)) (h : AttrsOk mro r) (h' : AttrsOk mro r') (k : ∀ b ∈ mro.dropLast, ∃ l, b.annos = .ok l) (s s' : List PStr) (e : r = .ok s) (e' : r' = .ok s') (a : PStr) : a ∈ s ↔ a ∈ s' := by
  obtain ⟨t, h1, -, h2⟩ := h.2 fun b hb _ => k b hb
  obtain ⟨t', h3, -, h4⟩ := h'.2 fun b hb _ => k b hb
  rw [e] at h1; cases h1; rw [e'] at h3; cases h3; rw [h2, h4]
theorem notAttrs {g : List PB → R (List PStr)} (mro : List PB) (k : ∀ b ∈ mro.dropLast, ∃ l, b.annos = .ok l) (a : PStr) (s s' : List PStr) (e : g mro = .ok s) (e' : protocolAttrs mro = .ok s') (h : ¬ (a ∈ s ↔ a ∈ s')) : ¬ ∀ m, AttrsOk m (g m) :=
  fun x => h (attrs_same mro _ _ (x mro) (attrsOk mro) k s s' e e' a)
def b0 (n : String) (d : List (String × Bool)) (a : List String) : PB := ⟨cs n, d.map fun p => (cs p.1, p.2), .ok (a.map cs), .ok []⟩
theorem b0_ok (n d a) : ∀ b ∈ [b0 n d a], ∃ l, b.annos = .ok l := by rintro b hb; rw [List.mem_singleton.1 hb]; exact ⟨_, rfl⟩
def obB : PB := b0 "object" [("__eq__", false)] []
def ni : NI := ⟨false, 0, [some 0, none, some 5, some 6], fun n _ _ => if n = 5 then .error ("X", []) else .ok ()⟩
def kE (s : String) : Nat → R (Option PStr) := fun n => if n = 0 then .ok (some (cs "q")) else .error (s, [])
/-- Wrong for `_get_protocol_attrs`: object too; no annotations; `__init__` and others are members. For `_no_init_or_replace_init`: a protocol is not refused; the first class of the MRO with an `__init__`, which may be this function; nothing is assigned; another `__init__` is called again. For `_caller`: the frame `depth`; an empty name is kept; a missing function is an exception. For the others: the depth is not passed on; None is not allowed; only `abc`; no cache; the exception is cached; every argument is accepted, or none. -/
def HelpWrong : Prop :=
  (let N := fun (g : List PB → R (List PStr)) => ¬ ∀ m, AttrsOk m (g m); N (fun m => protocolAttrs (m ++ m.getLast?.toList)) ∧ N (fun m => protocolAttrs (m.map fun b => { b with ann := .ok [] })) ∧ N (fun m => do pure (← m.dropLast.mapM fun b => do pure (b.dict.map (·.1) ++ (← b.annos))).flatten.eraseDups)) ∧
  (let S := NoInitIs; let f := fun (i : NI × List Ob × Kw) => noInit i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => f ({ i.1 with prot := false }, i.2)) ∧ ¬ OnlyP S (fun i => if i.1.prot ∨ i.1.init ≠ 0 then f i else let n := (i.1.mro.findSome? id).getD 1; (some n, i.1.call n i.2.1 i.2.2)) ∧ ¬ OnlyP S (fun i => (none, (f i).2)) ∧ ¬ OnlyP S (fun i => f ({ i.1 with init := 0 }, i.2))) ∧
  (let S := CallerIs; ¬ OnlyP S (fun i => if i.2.2.1 = 0 then .ok none else callerF i.1 i.2.1 (i.2.2.1 - 1) i.2.2.2) ∧ ¬ OnlyP S (fun i => match i.1 (i.2.2.1 + 1) with | .ok n => .ok (some (n.getD i.2.2.2)) | .error _ => callerF i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ OnlyP S (fun i => do pure (some ((← i.1 (i.2.2.1 + 1)).getD i.2.2.2)))) ∧
  ¬ (∀ c d, reckless c d = reckless c 0) ∧ ¬ (∀ c d, reckless c d = do pure ((← c d).isSome && (← reckless c d))) ∧ ¬ (∀ c d, reckless c d = do pure (decide ((← c d) = some (cs "abc")))) ∧
  ¬ (∀ c i, (lazyLoad c i).1 = i) ∧ ¬ (∀ c i, (lazyLoad c i).2 = c) ∧ ¬ (∀ c i, (lazyLoad c i).2.isSome = true) ∧ ¬ (∀ t, arg1 t = .ok ()) ∧ ¬ (∀ t, arg1 t = .error (TE "issubclass() arg 1 must be a class")) ∧ ¬ (∀ t, arg1 t = arg1 (!t))
theorem helpWrong : HelpWrong :=
  ⟨⟨notAttrs [b0 "P" [] [], obB] (b0_ok _ _ _) (cs "__eq__") [cs "__eq__"] [] (by decide +kernel) (by decide +kernel) (by decide +kernel), notAttrs [b0 "P" [] ["a"], obB] (b0_ok _ _ _) (cs "a") [] [cs "a"] (by decide +kernel) (by decide +kernel) (by decide +kernel),
    notAttrs [b0 "P" [("__init__", false)] [], obB] (b0_ok _ _ _) (cs "__init__") [cs "__init__"] [] (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩,
   ⟨notOnlyP noInitE ({ ni with prot := true }, [], []) (by decide +kernel), notOnlyP noInitE (ni, [], []) (by decide +kernel), notOnlyP noInitE (ni, [], []) (by decide +kernel), notOnlyP noInitE ({ ni with init := 3 }, [], []) (by decide +kernel)⟩,
   ⟨notOnlyP callerE (kE "ValueError", kE "", 0, []) (by decide +kernel), notOnlyP callerE (fun _ => .ok (some []), kE "", 0, cs "d") (by decide +kernel), notOnlyP callerE (kE "AttributeError", kE "ValueError", 0, []) (by decide +kernel)⟩,
   fun h => absurd (h (kE "V") 1) (by decide +kernel), fun h => absurd (h (fun _ => .ok none) 1) (by decide +kernel), fun h => absurd (h (fun _ => .ok none) 1) (by decide +kernel),
   fun h => absurd (h (some intT) (.ok strT)) (by decide +kernel), fun h => absurd (h none (.ok strT)) (by decide +kernel), fun h => absurd (h none (.error ("X", []))) (by decide +kernel), fun h => absurd (h false) (by decide +kernel), fun h => absurd (h true) (by decide +kernel), fun h => absurd (h true) (by decide +kernel)⟩
def HelpRow : Prop := (∀ b r, AnnosIs b r ↔ r = b.annos) ∧ (∀ mro, AttrsOk mro (protocolAttrs mro)) ∧ OnlyP NoInitIs (fun i => noInit i.1 i.2.1 i.2.2) ∧ OnlyP CallerIs (fun i => callerF i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ SmallIs ∧ HelpWrong
theorem helpRow_proven : HelpRow := ⟨annosE, attrsOk, noInitE, callerE, smallIs, helpWrong⟩

def bP : Bs := ⟨cs "Protocol", cs "typing", false, true, false, true, .ok (cs "P")⟩
def bB (m n : String) : Bs := ⟨cs n, cs m, false, false, false, false, .ok (cs "B")⟩
def supX : Sup := fun n _ _ k => .ok (.tup [.str n, .str (k.map (·.1)).flatten])
/-- A runtime-checkable protocol with methods only, called from elsewhere; ABCMeta says no and `type` yes. -/
def pc : PC := ⟨false, true, true, false, [], true, .ok (cs "P"), .ok false, fun _ => .error ("W", []), .ok true, .ok false⟩
def mA : PStr × R Bool := (cs "a", .ok true)
/-- Wrong for `__new__`: any base; only the first base; no list of allowed classes; the keywords are dropped. For `__init__`: the members of every class; never; before `super().__init__`. For `issubclass`: Protocol like the others; the allowed modules too are refused; no TypeError without `@runtime_checkable`; no warning; no TypeError for members that are no methods; the check of `other` left out. For isinstance: Protocol like the others; the allowed modules are refused; no warning; None counts for a method; None does not count for another member; every exception of getattr_static is a missing member. -/
def MetaWrong : Prop :=
  (let S := MetaNewIs supX; let f := fun (i : PStr × List Bs × Kw × Kw) => metaNew supX i.1 i.2.1 i.2.2.1 i.2.2.2; ¬ OnlyP S (fun i => supX i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.take 1, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.map fun b => { b with module := [] }, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, []))) ∧
  (let S := MetaInitIs; let f := fun (i : R Unit × Bool × R (List PStr)) => metaInit i.1 i.2.1 i.2.2; ¬ OnlyP S (fun i => f (i.1, true, i.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, false, i.2.2)) ∧ ¬ OnlyP S (fun i => f (.ok (), i.2))) ∧
  (let S := SubIs E0; let f := fun (i : PC × Bool) => subCheck E0 i.1 i.2; let W := fun (g : PC → PC) => ¬ OnlyP S (fun i => f (g i.1, i.2));
    W (fun c => { c with isP := false }) ∧ W (fun c => { c with reck := .ok false }) ∧ W (fun c => { c with runtime := true }) ∧ W (fun c => { c with inherited := false }) ∧ W (fun c => { c with nonCallable := [] }) ∧ ¬ OnlyP S (fun i => f (i.1, true))) ∧
  (let S := InstIs; let f := fun (i : PC × List (PStr × R Bool)) => instCheck i.1 i.2; let W := fun (g : PC → PC) => ¬ OnlyP S (fun i => f (g i.1, i.2));
    W (fun c => { c with isP := false }) ∧ W (fun c => { c with reck := .ok false }) ∧ W (fun c => { c with inherited := false }) ∧ ¬ OnlyP S (fun i => f ({ i.1 with nonCallable := i.2.map (·.1) }, i.2)) ∧ W (fun c => { c with nonCallable := [] }) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.map fun m => (m.1, match m.2 with | .error _ => .error ("AttributeError", []) | r => r))))
theorem metaWrong : MetaWrong :=
  ⟨⟨notOnlyP (metaNewE supX) ([], [bP, bB "m" "B"], [], []) (by decide +kernel), notOnlyP (metaNewE supX) ([], [bP, bB "m" "B"], [], []) (by decide +kernel), notOnlyP (metaNewE supX) ([], [bP, bB "io" "Reader"], [], []) (by decide +kernel), notOnlyP (metaNewE supX) ([], [], [], [(cs "k", .none)]) (by decide +kernel)⟩,
   ⟨notOnlyP metaInitE (.ok (), false, .ok []) (by decide +kernel), notOnlyP metaInitE (.ok (), true, .ok []) (by decide +kernel), notOnlyP metaInitE (.error ("X", []), true, .ok []) (by decide +kernel)⟩,
   ⟨notOnlyP (subE E0) ({ pc with isP := true }, true) (by decide +kernel), notOnlyP (subE E0) ({ pc with reck := .ok true, runtime := false }, true) (by decide +kernel), notOnlyP (subE E0) ({ pc with runtime := false }, true) (by decide +kernel), notOnlyP (subE E0) ({ pc with inherited := true }, true) (by decide +kernel),
    notOnlyP (subE E0) ({ pc with nonCallable := [cs "a"] }, true) (by decide +kernel), notOnlyP (subE E0) ({ pc with runtime := false }, false) (by decide +kernel)⟩,
   notOnlyP instE ({ pc with isP := true, abc := .ok false, ty := .ok true, prot := false }, []) (by decide +kernel), notOnlyP instE ({ pc with reck := .ok true, runtime := false }, []) (by decide +kernel), notOnlyP instE ({ pc with inherited := true }, []) (by decide +kernel),
   notOnlyP instE (pc, [mA]) (by decide +kernel), notOnlyP instE ({ pc with nonCallable := [cs "a"] }, [mA]) (by decide +kernel), notOnlyP instE (pc, [(cs "a", .error ("X", []))]) (by decide +kernel)⟩
def MetaRow : Prop := (∀ sup, OnlyP (MetaNewIs sup) (fun i => metaNew sup i.1 i.2.1 i.2.2.1 i.2.2.2)) ∧ OnlyP MetaInitIs (fun i => metaInit i.1 i.2.1 i.2.2) ∧ (∀ E, OnlyP (SubIs E) (fun i => subCheck E i.1 i.2)) ∧ OnlyP InstIs (fun i => instCheck i.1 i.2) ∧
  (∀ l, (sorted l).Perm l ∧ (sorted l).Pairwise (fun a b => ¬ b < a)) ∧ MetaWrong
theorem metaRow_proven : MetaRow := ⟨metaNewE, metaInitE, subE, instE, sortedIs, metaWrong⟩

abbrev ISin := R Unit × Bool × Bool × Bool × Bool × Bool
def initSubF (i : ISin) : R Sets := protoInitSub i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
def cA : List PStr := [cs "a"]
/-- Wrong for the hook: a class without its own `_is_protocol` too; the annotations never read, or read for every class; None is a member; one member is enough. For `__init_subclass__`: its own `_is_protocol` replaced; a mark for every protocol; an own hook replaced; every `__init__` replaced. For `runtime_checkable`: every class; the mark stays; all members; the exception of the member passes. -/
def HookWrong : Prop :=
  (let S := HookIs; let f := fun (i : Bool × List PStr × Bool × List PB) => protoHook i.1 i.2.1 i.2.2.1 i.2.2.2; ¬ OnlyP S (fun i => f (true, i.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, false, i.2.2.2)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, true, i.2.2.2)) ∧
    ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.1, i.2.2.2.map fun b => { b with dict := b.dict.map fun p => (p.1, false) })) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1.take 1, i.2.2))) ∧
  (let S := InitSubIs; let f := initSubF; ¬ OnlyP S (fun i => f (i.1, false, i.2.2)) ∧ ¬ OnlyP S (fun (a, b, c, _, d) => f (a, b, c, true, d)) ∧ ¬ OnlyP S (fun (a, b, c, d, _, e) => f (a, b, c, d, false, e)) ∧ ¬ OnlyP S (fun (a, b, c, d, e, _) => f (a, b, c, d, e, true))) ∧
  (let S := RcIs E0; let f := fun (i : RcIn) => runtimeCheckable E0 i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2; ¬ OnlyP S (fun i => f (true, true, i.2.2)) ∧ ¬ OnlyP S (fun (a, b, c, _, e) => f (a, b, c, false, e)) ∧ ¬ OnlyP S (fun (a, b, c, d, e) => f (a, b, c, d, e.map fun m => (m.1, m.2.map fun _ => false))) ∧
    ¬ OnlyP S (fun (a, b, c, d, e) => f (a, b, c, d, e.map fun m => (m.1, m.2.mapError fun x => (false, x.2)))))
theorem hookWrong : HookWrong :=
  ⟨⟨notOnlyP hookE (false, [], false, []) (by decide +kernel), notOnlyP hookE (true, cA, true, [b0 "C" [] ["a"]]) (by decide +kernel), notOnlyP hookE (true, cA, false, [b0 "C" [] ["a"]]) (by decide +kernel), notOnlyP hookE (true, cA, false, [b0 "C" [("a", true)] []]) (by decide +kernel), notOnlyP hookE (true, [cs "a", cs "b"], false, [b0 "C" [("a", false)] []]) (by decide +kernel)⟩,
   ⟨notOnlyP initSubE (.ok (), true, false, false, false, false) (by decide +kernel), notOnlyP initSubE (.ok (), true, false, false, false, false) (by decide +kernel), notOnlyP initSubE (.ok (), true, false, false, true, false) (by decide +kernel), notOnlyP initSubE (.ok (), true, false, false, false, false) (by decide +kernel)⟩,
   notOnlyP (rcE E0) (true, false, .ok [], false, []) (by decide +kernel), notOnlyP (rcE E0) (true, true, .ok [], true, []) (by decide +kernel), notOnlyP (rcE E0) (true, true, .ok [], false, [(cs "a", .ok true)]) (by decide +kernel), notOnlyP (rcE E0) (true, true, .ok [], false, [(cs "a", .error (true, "X", []))]) (by decide +kernel)⟩
def HookRow : Prop := OnlyP HookIs (fun i => protoHook i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ OnlyP InitSubIs initSubF ∧ (∀ E, OnlyP (RcIs E) (fun i => runtimeCheckable E i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)) ∧ HookWrong
theorem hookRow_proven : HookRow := ⟨hookE, initSubE, rcE, hookWrong⟩
end PyLean.CoreLibs.TypingMod
