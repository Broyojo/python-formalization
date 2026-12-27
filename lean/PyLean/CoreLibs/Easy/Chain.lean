import PyLean.CoreLibs.Easy.Core

/-! Bodies of two or three steps: a lookup and then a call, `len()`, another lookup; an item of `self`; generators. Each statement holds of one function only. -/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

section
variable {ω : Type} (W : World ω)
/-- After the lookup of `n` on `o`: an exception of it is the outcome `R`, with the state as the lookup left it; for a value, `k` holds. -/
def After {β : Type} (o : Val) (n : String) (s : St ω) (R : Res ω β) (k : Val → St ω → Prop) : Prop := ∃ r, Reads W o n s r ∧ Then r R k
theorem after_iff {β : Type} (o : Val) (n : String) (s : St ω) (R : Res ω β) (k : Val → St ω → Prop) : After W o n s R k ↔ Then (getA W o n s) R k :=
  ⟨fun ⟨r, h, g⟩ => reads_eq h ▸ g, fun g => ⟨_, reads_getA W o n s, g⟩⟩
theorem reads_iff (o : Val) (n : String) (s : St ω) (r : Res ω Val) : Reads W o n s r ↔ r = getA W o n s := ⟨reads_eq, fun h => h ▸ reads_getA W o n s⟩
/-- `'%s' % o`: a str is itself. -/
def text : Val → M ω String
  | .str t => pure t
  | o => W.str o
/-- `o == 1`. The other constants are not equal to 1. -/
def isOne : Val → M ω Val
  | .int n => pure (.bool (decide (n = 1)))
  | .bool b => pure (.bool b)
  | .ref k => W.eqInt (.ref k) 1
  | .glob g => W.eqInt (.glob g) 1
  | _ => pure (.bool false)
end
/-- `'%#x' % n`. -/
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- `return self.n(*a)`. -/
def CallsAttr (f : Body) (n : String) (a : List Val) : Prop := ∀ (ω : Type) (W : World ω) self args s R, R = f ω W self args s ↔ After W self n s R fun m s => R = W.call m a s
/-- `return await self.n(*a)`. -/
def AwaitsAttr (f : Body) (n : String) (a : List Val) : Prop := ∀ (ω : Type) (W : World ω) self args s R,
  R = f ω W self args s ↔ After W self n s R fun m s => Then (W.call m a s) R fun c s => R = W.await c s
/-- `return len(self.n)`. -/
def LenOf (f : Body) (n : String) : Prop := ∀ (ω : Type) (W : World ω) self args s R, R = f ω W self args s ↔ After W self n s R fun m s => Then (W.len m s) R fun k s => R = (.ok (.int k), s)
/-- `return self.n.m`. -/
def TwoReads (f : Body) (n m : String) : Prop := ∀ (ω : Type) (W : World ω) self args s R, R = f ω W self args s ↔ After W self n s R fun v s => Reads W v m s R
/-- `return self[i]`. -/
def ItemOf (f : Body) (i : Nat) : Prop := ∀ (ω : Type) (W : World ω) self args s, f ω W self args s = W.item self i s
/-- `return self.__class__, self.n`: the pair of the two objects, in this order of the lookups. -/
def ClassAnd (f : Body) (n : String) : Prop := ∀ (ω : Type) (W : World ω) self args s R,
  R = f ω W self args s ↔ After W self "__class__" s R fun c s => After W self n s R fun v s => R = (.ok (.tuple [c, v]), s)
/-- `self.n = <a new object o>`: the object is made first. -/
def SetsNew (f : Body) (n : String) (o : Obj) : Prop := ∀ (ω : Type) (W : World ω) self args s, Stores W self n (.ref s.next) (s.add o) (f ω W self args s)
theorem sets_new (n : String) (o : Obj) : SetsNew (fun _ W self _ => do let d ← alloc o; setA W self n d; pure .none) n o := fun _ W self _ s => stores_setA W self n (.ref s.next) (s.add o)

theorem calls_attr (n : String) (a : List Val) : CallsAttr (fun _ W self _ => do let m ← getA W self n; W.call m a) n a := by
  intro ω W self args s R; rw [← then_last]; simp only [then_bind, after_iff]; simp only [then_last]
theorem awaits_attr (n : String) (a : List Val) : AwaitsAttr (fun _ W self _ => do let m ← getA W self n; let c ← W.call m a; W.await c) n a := by
  intro ω W self args s R; rw [← then_last]; simp only [then_bind, after_iff]; simp only [then_last]
theorem len_of (n : String) : LenOf (fun _ W self _ => do let m ← getA W self n; let k ← W.len m; pure (.int k)) n := by
  intro ω W self args s R; rw [← then_last]; simp only [then_bind, then_pure, after_iff]
theorem two_reads (n m : String) : TwoReads (fun _ W self _ => do let v ← getA W self n; getA W v m) n m := by
  intro ω W self args s R; rw [← then_last]; simp only [then_bind, after_iff, reads_iff]; simp only [then_last]
theorem class_and (n : String) : ClassAnd (fun _ W self _ => do let c ← getA W self "__class__"; let v ← getA W self n; pure (.tuple [c, v])) n := by
  intro ω W self args s R; rw [← then_last]; simp only [then_bind, then_pure, after_iff]

/-! ### Generators -/

/-- Where a generator is: not started, in a `yield from` over the iterator `it`, after its only `yield`, at its end. -/
inductive Phase where | start | «from» (it : Val) | paused | done
/-- One `next()` of a generator: the value that it yields, none at its end, or an exception; and where it is then. -/
abbrev Gen := (ω : Type) → World ω → Val → Phase → St ω → (Except Exc (Option Val) × Phase) × St ω
/-- `yield` alone: None once, then the end; nothing else happens. -/
def YieldsNone (g : Gen) : Prop := ∀ (ω : Type) (W : World ω) self s, ∃ p, g ω W self .start s = ((.ok (some .none), p), s) ∧ g ω W self p s = ((.ok none, .done), s) ∧
  g ω W self .done s = ((.ok none, .done), s)
/-- Nothing is yielded: the first `next()` is the end, and so is every other one. -/
def YieldsNothing (g : Gen) : Prop := ∀ (ω : Type) (W : World ω) self s, g ω W self .start s = ((.ok none, .done), s) ∧ g ω W self .done s = ((.ok none, .done), s)
/-- `yield from self.n`: the first `next()` looks up `n`, calls iter() of it, and gives what `next()` of that iterator gives; each later one is a `next()` of the
same iterator. After an exception or the end the generator is at its end. -/
def YieldsFrom (g : Gen) (n : String) : Prop := ∀ (ω : Type) (W : World ω) self s,
  (∀ e s1, Reads W self n s (.error e, s1) → g ω W self .start s = ((.error e, .done), s1)) ∧
  (∀ m s1 e s2, Reads W self n s (.ok m, s1) → W.iter m s1 = (.error e, s2) → g ω W self .start s = ((.error e, .done), s2)) ∧
  (∀ m s1 it s2, Reads W self n s (.ok m, s1) → W.iter m s1 = (.ok it, s2) → g ω W self .start s = g ω W self (.from it) s2) ∧
  (∀ it e s1, W.next it s = (.error e, s1) → g ω W self (.from it) s = ((.error e, .done), s1)) ∧
  (∀ it s1, W.next it s = (.ok none, s1) → g ω W self (.from it) s = ((.ok none, .done), s1)) ∧
  (∀ it v s1, W.next it s = (.ok (some v), s1) → g ω W self (.from it) s = ((.ok (some v), .from it), s1)) ∧
  g ω W self .done s = ((.ok none, .done), s)
def genNone : Gen := fun _ _ _ p s => match p with
  | .start => ((.ok (some .none), .paused), s)
  | _ => ((.ok none, .done), s)
def genNothing : Gen := fun _ _ _ _ s => ((.ok none, .done), s)
def advance {ω : Type} (W : World ω) (it : Val) (s : St ω) : (Except Exc (Option Val) × Phase) × St ω := match W.next it s with
  | (.error e, s) => ((.error e, .done), s)
  | (.ok none, s) => ((.ok none, .done), s)
  | (.ok (some v), s) => ((.ok (some v), .from it), s)
def genFrom (n : String) : Gen := fun _ W self p s => match p with
  | .start => (match (do let m ← getA W self n; W.iter m : M _ Val) s with
    | (.error e, s) => ((.error e, .done), s)
    | (.ok it, s) => advance W it s)
  | .from it => advance W it s
  | _ => ((.ok none, .done), s)
theorem yields_none : YieldsNone genNone := fun _ _ _ _ => ⟨.paused, rfl, rfl, rfl⟩
theorem yields_nothing : YieldsNothing genNothing := fun _ _ _ _ => ⟨rfl, rfl⟩
theorem yields_from (n : String) : YieldsFrom (genFrom n) n := by
  intro ω W self s
  refine ⟨fun e s1 h => ?_, fun m s1 e s2 h g => ?_, fun m s1 it s2 h g => ?_, fun it e s1 h => ?_, fun it s1 h => ?_, fun it v s1 h => ?_, rfl⟩
  · unfold genFrom; simp only [bind_run, ← reads_eq h]
  · unfold genFrom; simp only [bind_run, ← reads_eq h, g]
  · unfold genFrom; simp only [bind_run, ← reads_eq h, g]
  all_goals unfold genFrom; simp only [advance, h]

/-! ### Wrong functions -/

/-- An outside where every call gives a value of its own. -/
def W1 : World Unit := { W0 with
  call := fun _ a s => (.ok (.tuple a), s), await := fun o s => (.ok (.tuple [o, o]), s), len := fun _ s => (.ok 7, s), item := fun _ i s => (.ok (.int i), s) }
/-- Refuted: a call without the argument None; no await; the object in place of its length; the first object in place of its attribute; another item; the attribute
without the class; no new object; a generator that yields nothing or None, for the other one. -/
def ChainPins : Prop := ∀ n m : String,
  ¬ CallsAttr (fun _ W self _ => do let f ← getA W self n; W.call f []) n [.none] ∧ ¬ AwaitsAttr (fun _ W self _ => do let f ← getA W self n; W.call f [.none]) n [.none] ∧
  ¬ LenOf (fun _ W self _ => getA W self n) n ∧ ¬ TwoReads (fun _ W self _ => getA W self n) n m ∧ (∀ i j, i ≠ j → ¬ ItemOf (fun _ W self _ => W.item self i) j) ∧
  ¬ ClassAnd (fun _ W self _ => getA W self n) n ∧ (∀ o, ¬ SetsNew (fun _ W self _ => do setA W self n .none; pure .none) n o) ∧ ¬ YieldsNone genNothing ∧ ¬ YieldsNothing genNone
theorem one_eq (n : String) (s : St Unit) (h : s = two n n) : getA W1 (.ref 0) n s = (.ok (.int 1), s) := by subst h; simp [getA, two]
theorem chainPins : ChainPins := by
  intro n m
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun i j e h => ?_, fun h => ?_, fun o h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (h Unit W1 (.ref 0) [] (two n n) _).1 rfl
    rw [after_iff, one_eq n _ rfl, then_ok] at this; dsimp only at this; rw [bind_run, one_eq n _ rfl] at this
    have := congrArg Prod.fst this; simp [W1] at this
  · have := (h Unit W1 (.ref 0) [] (two n n) _).1 rfl
    rw [after_iff, one_eq n _ rfl, then_ok] at this; dsimp only at this; rw [bind_run, one_eq n _ rfl] at this
    have := (then_ok _ _ _ _).1 this
    have := congrArg Prod.fst this; simp [W1] at this
  · have := (h Unit W1 (.ref 0) [] (two n n) _).1 rfl
    rw [after_iff, one_eq n _ rfl, then_ok] at this
    have : getA W1 (.ref 0) n (two n n) = (.ok (.int (7 : Nat)), two n n) := (then_ok 7 _ _ _).1 this
    have := congrArg Prod.fst ((one_eq n _ rfl).symm.trans this); simp at this
  · have := (h Unit W1 (.ref 0) [] (two n n) _).1 rfl
    rw [after_iff, one_eq n _ rfl, then_ok] at this
    have := congrArg Prod.fst ((one_eq n _ rfl).symm.trans (this.other (by intro k e; cases e))); simp [W1, W0] at this
  · have := congrArg Prod.fst (h Unit W1 .none [] none0)
    simp [W1] at this; exact e (by exact_mod_cast this)
  · have := (h Unit W1 (.ref 0) [] { two n n with heap := fun _ => ⟨"C", [(n, .value (.int 1)), ("__class__", .value (.int 1))], []⟩ } _).1 rfl
    have g : ∀ k, k = n ∨ k = "__class__" → getA W1 (.ref 0) k { two n n with heap := fun _ => ⟨"C", [(n, .value (.int 1)), ("__class__", .value (.int 1))], []⟩ } =
        (.ok (.int 1), { two n n with heap := fun _ => ⟨"C", [(n, .value (.int 1)), ("__class__", .value (.int 1))], []⟩ }) := by
      intro k hk
      by_cases e : k = n
      · subst e; simp [getA]
      · have e1 : k = "__class__" := hk.resolve_left e
        have : (k == n) = false := by simpa using e
        simp only [getA, List.lookup_cons, this]; subst e1; simp
    rw [after_iff, g _ (.inr rfl), then_ok, after_iff, g _ (.inl rfl), then_ok] at this
    have := congrArg Prod.fst ((g _ (.inl rfl)).symm.trans this); simp at this
  · obtain ⟨s', e, -, h1, -⟩ := (h Unit W1 (.ref 0) [] none0).plain 0 rfl (by intro c; simp [none0, St.add])
    have : (5 : Nat) = s'.next := congrArg (fun p => p.2.next) e
    rw [h1] at this; exact absurd this (by change ¬ (5 : Nat) = 6; decide)
  · obtain ⟨p, e, -⟩ := h Unit W1 .none none0
    have := congrArg (fun p => p.1.1) e; simp [genNothing] at this
  · have := congrArg (fun p => p.1.1) (h Unit W1 .none none0).1; simp [genNone] at this
end PyLean.CoreLibs.Easy
