import PyLean.CoreLibs.Cli.Steps

/-!
Small functions: a body that gives a constant, raises a fixed exception, gives `self`, or reads or sets one attribute.

The state has all objects with all their attributes, and `ext`, everything else. What is not in the source of a body (a property
or `__getattr__` of a subclass, a call of an object, `len()` of one) is a function of `World`: it may give any value or exception
and change the whole state. The arguments of a body are bound: `args` has the value of each parameter that was given, without `self`.
-/

namespace PyLean.CoreLibs.Easy

open PyLean PyLean.CoreLibs.Cli

/-- A value: a constant, an object with its number, or a class or object that a module has under a name. -/
inductive Val where
  | none | bool (b : Bool) | int (n : Int) | str (s : String) | bytes (l : List Nat) | tuple (l : List Val) | ref (n : Nat) | glob (name : String)
  deriving Repr
/-- An exception: its class and its `args`. -/
structure Exc where
  cls : String
  args : List Val := []
  deriving Repr
/-- What the lookup of a name on an object finds: a value, or something that runs code (a property, `__getattr__`). -/
inductive Slot where | value (v : Val) | code (c : Nat)
  deriving Repr
/-- An object: the name of its class, what is found for each name, and its items if it is a sequence. A name that is not in `attrs` is not found. -/
structure Obj where
  cls : String
  attrs : List (String × Slot)
  items : List Val := []
  deriving Repr
structure St (ω : Type) where
  heap : Nat → Obj
  next : Nat
  ext : ω
abbrev Res (ω α : Type) := Except Exc α × St ω
/-- Python code: from a state to a value or an exception, and the state after it. -/
abbrev M (ω α : Type) := XM Exc (St ω) α
structure World (ω : Type) where
  /-- The code `c` of an attribute of `o` runs, for a lookup and for an assignment. -/
  run : Nat → Val → M ω Val
  store : Nat → Val → Val → M ω Unit
  /-- `o.name` and `o.name = v` for a value that is no object of the state. -/
  attr : Val → String → M ω Val
  setattr : Val → String → Val → M ω Unit
  /-- `o(*args)`, `await o`, `len(o)`, `o[i]`, `iter(o)`, `next(o)` (none at the end), `o == n` for an object `o`, `'%s' % o`, `id(o)`. -/
  call : Val → List Val → M ω Val
  await : Val → M ω Val
  len : Val → M ω Nat
  item : Val → Nat → M ω Val
  iter : Val → M ω Val
  next : Val → M ω (Option Val)
  eqInt : Val → Int → M ω Val
  str : Val → M ω String
  id : Val → Nat
/-- A body: from `self` and the other arguments to a value or an exception, and the state after it. -/
abbrev Body := (ω : Type) → World ω → Val → List Val → M ω Val

def noAttr (cls name : String) : Exc := ⟨"AttributeError", [.str ("'" ++ cls ++ "' object has no attribute '" ++ name ++ "'")]⟩
/-- `o.name`. -/
def getA {ω : Type} (W : World ω) (o : Val) (name : String) : M ω Val := fun s => match o with
  | .ref r => match (s.heap r).attrs.lookup name with
    | some (.value v) => (.ok v, s)
    | some (.code c) => W.run c o s
    | none => (.error (noAttr (s.heap r).cls name), s)
  | o => W.attr o name s
/-- `d[k] = v` of the dict of an object: a new name goes to the end. -/
def put (k : String) (v : Slot) : List (String × Slot) → List (String × Slot)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k', v) :: l else (k', v') :: put k v l
/-- The state with the attribute `name` of the object `r` set to `v`. -/
def St.set {ω : Type} (s : St ω) (r : Nat) (name : String) (v : Val) : St ω :=
  { s with heap := fun k => if k = r then { s.heap r with attrs := put name (.value v) (s.heap r).attrs } else s.heap k }
/-- `o.name = v`. -/
def setA {ω : Type} (W : World ω) (o : Val) (name : String) (v : Val) : M ω Unit := fun s => match o with
  | .ref r => match (s.heap r).attrs.lookup name with
    | some (.code c) => W.store c o v s
    | _ => (.ok (), s.set r name v)
  | o => W.setattr o name v s
/-- A new object. -/
def St.add {ω : Type} (s : St ω) (o : Obj) : St ω := { s with heap := fun k => if k = s.next then o else s.heap k, next := s.next + 1 }
def alloc {ω : Type} (o : Obj) : M ω Val := fun s => (.ok (.ref s.next), s.add o)
def throw {ω α : Type} (cls : String) (args : List Val := []) : M ω α := raise ⟨cls, args⟩

/-! ### What the statements say -/

/-- The value or exception is `r`, for every `self`, all arguments and every state, which stays as it is. -/
def Gives (f : Body) (r : Except Exc Val) : Prop := ∀ (ω : Type) (W : World ω) (self : Val) (args : List Val) (s : St ω), f ω W self args s = (r, s)
/-- The body gives `self` itself, and nothing changes. -/
def GivesSelf (f : Body) : Prop := ∀ (ω : Type) (W : World ω) (self : Val) (args : List Val) (s : St ω), f ω W self args s = (.ok self, s)
/-- `r` is the outcome of the lookup of `name` on `o`: the value there, the same object; an AttributeError with the class and the name if there is none; what the
code of a property or `__getattr__` does, exceptions and changes too. In the first two cases nothing changes. -/
structure Reads {ω : Type} (W : World ω) (o : Val) (name : String) (s : St ω) (r : Res ω Val) : Prop where
  value : ∀ k v, o = .ref k → (s.heap k).attrs.lookup name = some (.value v) → r = (.ok v, s)
  missing : ∀ k, o = .ref k → (s.heap k).attrs.lookup name = none →
    r = (.error ⟨"AttributeError", [.str ("'" ++ (s.heap k).cls ++ "' object has no attribute '" ++ name ++ "'")]⟩, s)
  code : ∀ k c, o = .ref k → (s.heap k).attrs.lookup name = some (.code c) → r = W.run c o s
  other : (∀ k, o ≠ .ref k) → r = W.attr o name s
/-- The body is the lookup of `name` on `self` and no more; the other arguments are not looked at. -/
def GivesAttr (f : Body) (name : String) : Prop := ∀ (ω : Type) (W : World ω) (self : Val) (args : List Val) (s : St ω), Reads W self name s (f ω W self args s)
/-- `r` is the outcome of `o.name = v` as the last statement: None, and `name` of `o` is `v`, that object itself, and nothing else has changed; or what the code of
a property does. -/
structure Stores {ω : Type} (W : World ω) (o : Val) (name : String) (v : Val) (s : St ω) (r : Res ω Val) : Prop where
  plain : ∀ k, o = .ref k → (∀ c, (s.heap k).attrs.lookup name ≠ some (.code c)) → ∃ s', r = (.ok .none, s') ∧ s'.ext = s.ext ∧ s'.next = s.next ∧
    (∀ j, j ≠ k → s'.heap j = s.heap j) ∧ (s'.heap k).cls = (s.heap k).cls ∧ (s'.heap k).items = (s.heap k).items ∧
    (s'.heap k).attrs.lookup name = some (.value v) ∧ ∀ n, n ≠ name → (s'.heap k).attrs.lookup n = (s.heap k).attrs.lookup n
  code : ∀ k c, o = .ref k → (s.heap k).attrs.lookup name = some (.code c) → r = ((W.store c o v s).1.map fun _ => .none, (W.store c o v s).2)
  other : (∀ k, o ≠ .ref k) → r = ((W.setattr o name v s).1.map fun _ => .none, (W.setattr o name v s).2)
/-- The body sets `name` of `self` to `v args`. -/
def SetsAttr (f : Body) (name : String) (v : List Val → Val) : Prop :=
  ∀ (ω : Type) (W : World ω) (self : Val) (args : List Val) (s : St ω), Stores W self name (v args) s (f ω W self args s)
/-- The body gives a new object `o self`, which has a number of its own, and changes nothing else. -/
def GivesNew (f : Body) (o : Val → Obj) : Prop := ∀ (ω : Type) (W : World ω) (self : Val) (args : List Val) (s : St ω), ∃ s', f ω W self args s = (.ok (.ref s.next), s') ∧
  s'.heap s.next = o self ∧ (∀ j, j ≠ s.next → s'.heap j = s.heap j) ∧ s'.next = s.next + 1 ∧ s'.ext = s.ext

theorem gives_pure (v : Val) : Gives (fun _ _ _ _ => pure v) (.ok v) := fun _ _ _ _ _ => rfl
theorem gives_throw (c : String) (a : List Val) : Gives (fun _ _ _ _ => throw c a) (.error ⟨c, a⟩) := fun _ _ _ _ _ => rfl
theorem gives_self : GivesSelf fun _ _ self _ => pure self := fun _ _ _ _ _ => rfl
theorem reads_getA {ω : Type} (W : World ω) (o : Val) (n : String) (s : St ω) : Reads W o n s (getA W o n s) := by
  constructor
  · rintro k v rfl h; simp only [getA, h]
  · rintro k rfl h; simp only [getA, h]; rfl
  · rintro k c rfl h; simp only [getA, h]
  · intro h; cases o <;> first | rfl | exact absurd rfl (h _)
theorem gives_attr (n : String) : GivesAttr (fun _ W self _ => getA W self n) n := fun _ W self _ s => reads_getA W self n s
theorem lookup_put (k n : String) (v : Slot) : ∀ l : List (String × Slot), (put k v l).lookup n = if n = k then some v else l.lookup n
  | [] => by
    unfold put; rw [List.lookup_cons]
    by_cases h : n = k
    · simp [h]
    · have : (n == k) = false := by simpa using h
      rw [this, if_neg h]
  | (a, b) :: l => by
    unfold put
    by_cases h : a = k
    · subst h; simp only [ite_true, List.lookup_cons]
      by_cases g : n = a
      · simp [g]
      · have : (n == a) = false := by simpa using g
        rw [this, if_neg g]
    · simp only [h, ite_false, List.lookup_cons]
      by_cases g : n = a
      · have : ¬ n = k := fun e => h (g ▸ e)
        simp only [g, beq_self_eq_true]; rw [if_neg (g ▸ this)]
      · have : (n == a) = false := by simpa using g
        rw [this]; exact lookup_put k n v l
theorem stores_setA {ω : Type} (W : World ω) (o : Val) (n : String) (v : Val) (s : St ω) : Stores W o n v s ((setA W o n v >>= fun _ => pure .none) s) := by
  constructor
  · rintro k rfl h
    refine ⟨s.set k n v, ?_, rfl, rfl, fun j hj => if_neg hj, ?_, ?_, ?_, fun m hm => ?_⟩
    · rw [bind_run]; unfold setA
      cases q : (s.heap k).attrs.lookup n with
      | none => simp only [q]; rfl
      | some x => cases x with
        | value _ => simp only [q]; rfl
        | code c => exact absurd q (h c)
    all_goals simp only [St.set, ite_true]
    · rw [lookup_put, if_pos rfl]
    · rw [lookup_put, if_neg hm]
  · rintro k c rfl h
    rw [bind_run]; simp only [setA, h]
    rcases W.store c (.ref k) v s with ⟨_ | _, _⟩ <;> rfl
  · intro h
    have : setA W o n v s = W.setattr o n v s := by cases o <;> first | rfl | exact absurd rfl (h _)
    rw [bind_run, this]
    rcases W.setattr o n v s with ⟨_ | _, _⟩ <;> rfl
theorem sets_attr (n : String) (v : List Val → Val) : SetsAttr (fun _ W self args => do setA W self n (v args); pure .none) n v := fun _ W self args s => stores_setA W self n (v args) s
theorem gives_new (o : Val → Obj) : GivesNew (fun _ _ self _ => alloc (o self)) o := fun _ _ self _ s =>
  ⟨s.add (o self), rfl, by simp [St.add], fun j hj => by simp [St.add, hj], rfl, rfl⟩

/-! ### Each statement has one function, and wrong ones are refuted -/

/-- An outside where nothing is there. -/
def W0 : World Unit where
  run _ _ s := (.error ⟨"E", []⟩, s)
  store _ _ _ s := (.error ⟨"E", []⟩, s)
  attr _ _ s := (.error ⟨"E", []⟩, s)
  setattr _ _ _ s := (.error ⟨"E", []⟩, s)
  call _ _ s := (.error ⟨"E", []⟩, s)
  await _ s := (.error ⟨"E", []⟩, s)
  len _ s := (.error ⟨"E", []⟩, s)
  item _ _ s := (.error ⟨"E", []⟩, s)
  iter _ s := (.error ⟨"E", []⟩, s)
  next _ s := (.error ⟨"E", []⟩, s)
  eqInt _ _ s := (.error ⟨"E", []⟩, s)
  str _ s := (.error ⟨"E", []⟩, s)
  id _ := 0
/-- Objects that all have the attributes `n`, with 1, and `m`, with 2. -/
def two (n m : String) : St Unit := { heap := fun _ => ⟨"C", [(n, .value (.int 1)), (m, .value (.int 2))], []⟩, next := 5, ext := () }
def none0 : St Unit := { heap := fun _ => ⟨"C", [], []⟩, next := 5, ext := () }
theorem reads_eq {ω : Type} {W : World ω} {o : Val} {n : String} {s : St ω} {r : Res ω Val} (h : Reads W o n s r) : r = getA W o n s := by
  cases o with
  | ref k =>
    cases q : (s.heap k).attrs.lookup n with
    | none => rw [h.missing k rfl q]; simp only [getA, q]; rfl
    | some x => cases x with
      | value v => rw [h.value k v rfl q]; simp only [getA, q]
      | code c => rw [h.code k c rfl q]; simp only [getA, q]
  | _ => exact h.other (by intro k e; cases e)
/-- Which functions the statements leave out. A constant: every other value, every other exception, a function that changes the state (here: that makes a new
object, or sets an attribute first), one that gives `self`, one that reads an attribute. `self`: a constant, a new object. A lookup: every other name, a constant,
`self`, and a default in place of the AttributeError. An assignment: another name, another value, and no assignment. -/
def Pins : Prop :=
  (∀ f r r', Gives f r → Gives f r' → r = r') ∧
  (∀ (r : Except Exc Val) (n : String) (v : Val), ¬ Gives (fun _ _ _ _ => do let _ ← alloc ⟨"C", [], []⟩; fun s => (r, s)) r ∧
    ¬ Gives (fun _ W self _ => do setA W self n v; fun s => (r, s)) r ∧ ¬ Gives (fun _ _ self _ => pure self) r ∧ ¬ Gives (fun _ W self _ => getA W self n) r) ∧
  (∀ (v : Val) (o : Val → Obj), ¬ GivesSelf (fun _ _ _ _ => pure v) ∧ ¬ GivesSelf (fun _ _ self _ => alloc (o self))) ∧
  (∀ f n m, GivesAttr f n → GivesAttr f m → n = m) ∧
  (∀ (n : String) (r : Except Exc Val) (d : Val), ¬ GivesAttr (fun _ _ _ _ s => (r, s)) n ∧ ¬ GivesAttr (fun _ _ self _ => pure self) n ∧
    ¬ GivesAttr (fun _ W self _ s => match getA W self n s with | (.error _, s) => (.ok d, s) | r => r) n) ∧
  (∀ f n m v v', SetsAttr f n v → SetsAttr f m v' → n = m ∧ v = v') ∧ (∀ n v, ¬ SetsAttr (fun _ _ _ _ => pure .none) n v) ∧
  ∀ (f : Body) (o : Val → Obj) (r : Except Exc Val), GivesNew f o → ¬ Gives f r ∧ ¬ GivesSelf f
theorem pins : Pins := by
  refine ⟨fun f r r' h h' => ?_, fun r n v => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun v o => ⟨fun h => ?_, fun h => ?_⟩, fun f n m h h' => ?_,
    fun n r d => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun f n m v v' h h' => ?_, fun n v h => ?_, fun f o r h => ⟨fun g => ?_, fun g => ?_⟩⟩
  · exact congrArg Prod.fst ((h Unit W0 .none [] none0).symm.trans (h' Unit W0 .none [] none0))
  · have : (6 : Nat) = 5 := congrArg (fun p => p.2.next) (h Unit W0 .none [] none0)
    exact absurd this (by decide)
  · have : (put n (.value v) []).lookup n = none := congrArg (fun p => (p.2.heap 0).attrs.lookup n) (h Unit W0 (.ref 0) [] none0)
    rw [lookup_put, if_pos rfl] at this; cases this
  · have h1 := congrArg Prod.fst (h Unit W0 .none [] none0)
    have h2 := congrArg Prod.fst (h Unit W0 (.int 0) [] none0)
    have := h1.trans h2.symm
    simp [pure_run] at this
  · have h1 := congrArg Prod.fst (h Unit W0 (.ref 0) [] (two n "q"))
    have h2 := congrArg Prod.fst (h Unit W0 (.ref 0) [] none0)
    have := h1.trans h2.symm
    simp [getA, two, none0] at this
  · have h1 := congrArg Prod.fst (h Unit W0 .none [] none0)
    have h2 := congrArg Prod.fst (h Unit W0 (.int 0) [] none0)
    simp only [pure_run, Except.ok.injEq] at h1 h2; rw [h1] at h2; cases h2
  · have h1 := congrArg Prod.fst (h Unit W0 .none [] none0)
    simp [alloc] at h1
  · by_cases e : n = m
    · exact e
    · have h1 := (h Unit W0 (.ref 0) [] (two n m)).value 0 (.int 1) rfl (by simp [two])
      have h2 := (h' Unit W0 (.ref 0) [] (two n m)).value 0 (.int 2) rfl (by
        have : (m == n) = false := by simpa using fun x : m = n => e x.symm
        simp [two, List.lookup_cons, this])
      have := congrArg Prod.fst (h1.symm.trans h2); simp at this
  · have h1 := (h Unit W0 (.ref 0) [] (two n "q")).value 0 (.int 1) rfl (by simp [two])
    have h2 := (h Unit W0 (.ref 0) [] none0).missing 0 rfl rfl
    have e1 : r = _ := congrArg Prod.fst h1
    have e2 : r = _ := congrArg Prod.fst h2
    rw [e1] at e2; simp at e2
  · have h1 := (h Unit W0 (.ref 0) [] (two n "q")).value 0 (.int 1) rfl (by simp [two])
    have := congrArg Prod.fst h1; simp [pure_run] at this
  · have h1 := (h Unit W0 (.ref 0) [] none0).missing 0 rfl rfl
    have := congrArg Prod.fst h1; simp [getA, none0] at this
  · have key : ∀ (n : String) v a, SetsAttr f n v → ((f Unit W0 (.ref 0) a none0).2.heap 0).attrs.lookup n = some (.value (v a)) ∧
        ∀ k, k ≠ n → ((f Unit W0 (.ref 0) a none0).2.heap 0).attrs.lookup k = none := by
      intro n v a h
      obtain ⟨s', e, -, -, -, -, -, h1, h2⟩ := (h Unit W0 (.ref 0) a none0).plain 0 rfl (by intro c; simp [none0])
      rw [e]; exact ⟨h1, fun k hk => (h2 k hk).trans rfl⟩
    have e : n = m := by
      by_cases e : n = m
      · exact e
      · have h1 := (key n v [] h).1; rw [(key m v' [] h').2 n e] at h1; cases h1
    subst e
    refine ⟨rfl, funext fun a => ?_⟩
    have h1 := (key n v a h).1; rw [(key n v' a h').1] at h1; simpa using h1.symm
  · obtain ⟨s', e, -, -, -, -, -, h1, -⟩ := (h Unit W0 (.ref 0) [] none0).plain 0 rfl (by intro c; simp [none0])
    have : s' = none0 := (congrArg Prod.snd e).symm
    rw [this] at h1; simp [none0] at h1
  · obtain ⟨s', e, -, -, h1, -⟩ := h Unit W0 .none [] none0
    have := (congrArg Prod.snd ((g Unit W0 .none [] none0).symm.trans e)); simp only at this; rw [← this] at h1; simp at h1
  · obtain ⟨s', e, -⟩ := h Unit W0 .none [] none0
    have := congrArg Prod.fst ((g Unit W0 .none [] none0).symm.trans e); simp at this
end PyLean.CoreLibs.Easy
