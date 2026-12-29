import PyLean.TextLibs.Ut.Asserts

/-! Lib/unittest/case.py: assertIsInstance to assertNotHasAttr, assertRegex, assertNotRegex, assertStartsWith and its three likes (:1353-1422, 1459-1558), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- `for x in l: if <test>: d = x; break` -/
def firstWhere (test : V → M Bool) : List V → V → M V
  | [], d => return d
  | x :: l, d => do if (← test x) = true then return x else firstWhere test l d
/-- K gets the first of l for which the test says yes, or d. Test says what the test gives. -/
def FirstWhere {β : Type} (Test : V → S → (Bool → S → Prop) → Prop) (y : R β) (K : V → S → Prop) : List V → V → S → Prop
  | [], d, s => K d s
  | x :: l, d, s => Test x s fun b s => (b = true → K x s) ∧ (¬b = true → FirstWhere Test y K l d s)
theorem firstWhere_iff {β : Type} {Test : V → S → (Bool → S → Prop) → Prop} {test : V → M Bool} {w} {y : R β} {K} {k : V → S → R β} (ht : ∀ x s (K : Bool → S → Prop) (k : Bool → S → R β), (∀ b s, K b s ↔ y = k b s) → (Test x s K ↔ y = Then (test x w s) k))
    (h : ∀ v s, K v s ↔ y = k v s) : ∀ l d s, FirstWhere Test y K l d s ↔ y = Then (firstWhere test l d w s) k
  | [], _, _ => h _ _
  | x :: l, d, s => by
    unfold FirstWhere firstWhere; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok]
    exact ht _ _ _ _ fun _ _ => if_iff (h _ _) (firstWhere_iff ht h l _ _)
/-- `bool(f(a, b))` for a function of the outside -/
def askM (f : String) (a b : V) : M Bool := do truthM (← call f [a, b])
def Ask {β : Type} (f : String) (a b : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := On (w.ask f [a, b] s) y fun r s => Truth r w s y K
theorem ask_iff {β : Type} {f a b w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : Ask f a b w s y K ↔ y = Then (askM f a b w s) k := by unfold Ask askM; rw [bind_run, then_then]; exact on_iff fun _ _ => truth_iff h
def membersOf (v : V) : List V := v.members.getD []

/-- `f'{safe_repr(v)}'` -/
def safeF (v : V) : M T := do shown (← call "safe_repr" [v])
def SafeF {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : T → S → Prop) : Prop := On (w.ask "safe_repr" [v] s) y fun r s => Shown r w s y K
theorem safeF_iff {β : Type} {v w s} {y : R β} {K} {k : T → S → R β} (h : ∀ t s, K t s ↔ y = k t s) : SafeF v w s y K ↔ y = Then (safeF v w s) k := by unfold safeF SafeF; rw [bind_run, then_then]; exact on_iff fun _ _ => shown_iff h

/-! ### assertIsInstance, assertNotIsInstance (:1353-1372) -/
def assertIsInstanceU (o c msg : V) : M V := do
  if (← askM "isinstance" o c) = true then return .none
  else do let a ← safeF o; let b ← reprM c; failWith msg (a ++ (cs (if isTuple c = true then " is not an instance of any of " else " is not an instance of ") ++ b))
def assertNotIsInstanceU (o c msg : V) : M V := do
  if (← askM "isinstance" o c) = false then return .none
  else do
    let c ← (if isTuple c = true then firstWhere (askM "isinstance" o) (membersOf c) c else return c : M V)
    let a ← safeF o; let b ← reprM c; failWith msg (a ++ (cs " is an instance of " ++ b))
def AssertIsInstanceAt (o c msg : V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" o c w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true → SafeF o w s y fun a s => Repr c w s y fun b s =>
  (isTuple c = true → FailWith msg (a ++ (cs " is not an instance of any of " ++ b)) w s y) ∧ (¬isTuple c = true → FailWith msg (a ++ (cs " is not an instance of " ++ b)) w s y))
theorem assertIsInstance_iff {a b m w s y} : AssertIsInstanceAt a b m w s y ↔ y = assertIsInstanceU a b m w s := by
  unfold assertIsInstanceU AssertIsInstanceAt; simp only [bind_run, ite_run, pure_run]
  refine ask_iff fun _ _ => if_iff Iff.rfl (safeF_iff fun _ _ => repr_iff fun _ _ => ?_)
  by_cases h : isTuple b = true
  · rw [if_pos h]; exact ⟨fun l => failWith_iff.1 (l.1 h), fun l => ⟨fun _ => failWith_iff.2 l, fun q => absurd h q⟩⟩
  · rw [if_neg h]; exact ⟨fun l => failWith_iff.1 (l.2 h), fun l => ⟨fun q => absurd q h, fun _ => failWith_iff.2 l⟩⟩
/-- Of a tuple the first member that fits is told, and the whole tuple when none does. -/
def Narrowed (Test : V → S → (Bool → S → Prop) → Prop) (c : V) (y : R V) (s : S) (K : V → S → Prop) : Prop := (isTuple c = true → FirstWhere Test y K (membersOf c) c s) ∧ (¬isTuple c = true → K c s)
def AssertNotIsInstanceAt (o c msg : V) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" o c w s y fun b s => (b = false → y = (.ok .none, s)) ∧ (¬b = false →
  Narrowed (fun x s K => Ask "isinstance" o x w s y K) c y s fun c s => SafeF o w s y fun a s => Repr c w s y fun b s => FailWith msg (a ++ (cs " is an instance of " ++ b)) w s y)
theorem assertNotIsInstance_iff {a b m w s y} : AssertNotIsInstanceAt a b m w s y ↔ y = assertNotIsInstanceU a b m w s := by
  unfold assertNotIsInstanceU AssertNotIsInstanceAt Narrowed; simp only [bind_run, ite_run, pure_run, then_ite, then_ok]
  have e : ∀ c s, (SafeF a w s y fun a s => Repr c w s y fun b s => FailWith m (a ++ (cs " is an instance of " ++ b)) w s y) ↔ _ := fun c s => safeF_iff fun _ _ => repr_iff fun _ _ => failWith_iff
  exact ask_iff fun _ _ => if_iff Iff.rfl (if_iff (firstWhere_iff (Test := fun x s K => Ask "isinstance" a x w s y K) (test := askM "isinstance" a) (fun _ _ _ _ => ask_iff) e _ _ _) (e _ _))

/-! ### assertIsSubclass, assertNotIsSubclass (:1374-1402) -/
/-- What the except clause does: a failure if cls is no class; the TypeError goes on, also if fail gives an answer. -/
def noClass (c msg : V) (e : X) : M V := do
  if (← askM "isinstance" c (cls "type")) = false then do let _ ← failWith msg ((← reprM c) ++ cs " is not a class"); raise e else raise e
def assertIsSubclassU (c d msg : V) : M V := do
  match ← tryE (askM "issubclass" c d) ["TypeError"] with
  | .inl e => noClass c msg e
  | .inr true => return .none
  | .inr false => do let a ← reprM c; let b ← reprM d; failWith msg (a ++ (cs (if isTuple d = true then " is not a subclass of any of " else " is not a subclass of ") ++ b))
def assertNotIsSubclassU (c d msg : V) : M V := do
  match ← tryE (askM "issubclass" c d) ["TypeError"] with
  | .inl e => noClass c msg e
  | .inr false => return .none
  | .inr true => do
    let d ← (if isTuple d = true then firstWhere (askM "issubclass" c) (membersOf d) d else return d : M V)
    let a ← reprM c; let b ← reprM d; failWith msg (a ++ (cs " is a subclass of " ++ b))
/-- x is what `bool(f(a, b))` gives, with nothing behind it. -/
def Answer (f : String) (a b : V) (w : World) (s : S) (x : R Bool) : Prop := Ask f a b w s x fun r s => x = (.ok r, s)
theorem answer_iff {f a b w s x} : Answer f a b w s x ↔ x = askM f a b w s := by
  have := ask_iff (f := f) (a := a) (b := b) (w := w) (s := s) (y := x) (K := fun r s => x = (.ok r, s)) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
/-- The failure, and what comes behind it when it gives an answer -/
def FailThen {β : Type} (msg : V) (std : T) (w : World) (s : S) (y : R β) (K : S → Prop) : Prop := On (w.ask "self._formatMessage" [msg, .str std] s) y fun m s => On (w.ask "self.fail" [m] s) y fun _ s => K s
theorem failThen_iff {β : Type} {m t w s} {y : R β} {K} {k : V → S → R β} (h : ∀ s, K s ↔ y = k .none s) : FailThen m t w s y K ↔ y = Then (failWith m t w s) k := by
  unfold FailThen failWith; simp only [bind_run, then_then, pure_run, then_ok]; exact on_iff fun _ _ => on_iff fun _ _ => h _
def NoClass (c msg : V) (e : X) (w : World) (s : S) (y : R V) : Prop := Ask "isinstance" c (.meth (cs "type")) w s y fun b s => (b = false → Repr c w s y fun t s => FailThen msg (t ++ cs " is not a class") w s y fun s => y = (.error e, s)) ∧ (¬b = false → y = (.error e, s))
theorem noClass_iff {c m e w s y} : NoClass c m e w s y ↔ y = noClass c m e w s := by
  unfold noClass NoClass; simp only [bind_run, ite_run, then_then, raise_run]; exact ask_iff fun _ _ => if_iff (repr_iff fun _ _ => failThen_iff fun _ => Iff.rfl) Iff.rfl
def AssertIsSubclassAt (c d msg : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Answer "issubclass" c d w s x → Or x ["TypeError"] y (fun e s => NoClass c msg e w s y) fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true →
  Repr c w s y fun a s => Repr d w s y fun b s => (isTuple d = true → FailWith msg (a ++ (cs " is not a subclass of any of " ++ b)) w s y) ∧ (¬isTuple d = true → FailWith msg (a ++ (cs " is not a subclass of " ++ b)) w s y))
theorem assertIsSubclass_iff {c d m w s y} : AssertIsSubclassAt c d m w s y ↔ y = assertIsSubclassU c d m w s := by
  unfold assertIsSubclassU AssertIsSubclassAt; rw [bind_run, tryE_run]
  refine (one_iff fun _ => answer_iff).trans (or_iff (fun _ _ => noClass_iff) fun r s => ?_)
  cases r with
  | true => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  | false =>
    have : (Repr c w s y fun a s => Repr d w s y fun b s => (isTuple d = true → FailWith m (a ++ (cs " is not a subclass of any of " ++ b)) w s y) ∧ (¬isTuple d = true → FailWith m (a ++ (cs " is not a subclass of " ++ b)) w s y)) ↔
        y = (do let a ← reprM c; let b ← reprM d; failWith m (a ++ (cs (if isTuple d = true then " is not a subclass of any of " else " is not a subclass of ") ++ b)) : M V) w s := by
      simp only [bind_run]; refine repr_iff fun _ _ => repr_iff fun _ _ => ?_
      by_cases h : isTuple d = true
      · rw [if_pos h]; exact ⟨fun l => failWith_iff.1 (l.1 h), fun l => ⟨fun _ => failWith_iff.2 l, fun q => absurd h q⟩⟩
      · rw [if_neg h]; exact ⟨fun l => failWith_iff.1 (l.2 h), fun l => ⟨fun q => absurd q h, fun _ => failWith_iff.2 l⟩⟩
    exact ⟨fun l => this.1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => this.2 l⟩⟩
def AssertNotIsSubclassAt (c d msg : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, Answer "issubclass" c d w s x → Or x ["TypeError"] y (fun e s => NoClass c msg e w s y) fun r s => (r = false → y = (.ok .none, s)) ∧ (¬r = false →
  Narrowed (fun x s K => Ask "issubclass" c x w s y K) d y s fun d s => Repr c w s y fun a s => Repr d w s y fun b s => FailWith msg (a ++ (cs " is a subclass of " ++ b)) w s y)
theorem assertNotIsSubclass_iff {c d m w s y} : AssertNotIsSubclassAt c d m w s y ↔ y = assertNotIsSubclassU c d m w s := by
  unfold assertNotIsSubclassU AssertNotIsSubclassAt; rw [bind_run, tryE_run]
  refine (one_iff fun _ => answer_iff).trans (or_iff (fun _ _ => noClass_iff) fun r s => ?_)
  cases r with
  | false => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  | true =>
    have e : ∀ d s, (Repr c w s y fun a s => Repr d w s y fun b s => FailWith m (a ++ (cs " is a subclass of " ++ b)) w s y) ↔ _ := fun d s => repr_iff fun _ _ => repr_iff fun _ _ => failWith_iff
    have : (Narrowed (fun x s K => Ask "issubclass" c x w s y K) d y s fun d s => Repr c w s y fun a s => Repr d w s y fun b s => FailWith m (a ++ (cs " is a subclass of " ++ b)) w s y) ↔
        y = (do
          let d ← (if isTuple d = true then firstWhere (askM "issubclass" c) (membersOf d) d else return d : M V)
          let a ← reprM c; let b ← reprM d; failWith m (a ++ (cs " is a subclass of " ++ b)) : M V) w s := by
      unfold Narrowed; simp only [bind_run, ite_run, then_ite, pure_run, then_ok]; exact if_iff (firstWhere_iff (Test := fun x s K => Ask "issubclass" c x w s y K) (test := askM "issubclass" c) (fun _ _ _ _ => ask_iff) e _ _ _) (e _ _)
    exact ⟨fun l => this.1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => this.2 l⟩⟩

/-! ### assertHasAttr, assertNotHasAttr (:1404-1422) -/
def hasLike (want : Bool) (word : String) (o n msg : V) : M V := do
  if (← askM "hasattr" o n) = want then return .none
  else do
    let t ← (do
      if (← askM "isinstance" o (cls "ModuleType")) = true then return cs "module " ++ (← reprM (← readP o "__name__"))
      else if (← askM "isinstance" o (cls "type")) = true then return cs "type object " ++ (← reprM (← readP o "__name__"))
      else return (← reprM (← readP (← call "type" [o]) "__name__")) ++ cs " object" : M T)
    failWith msg (t ++ (cs word ++ (← reprM n)))
def assertHasAttrU := hasLike true " has no attribute "
def assertNotHasAttrU := hasLike false " has unexpected attribute "
def HasLikeAt (want : Bool) (word : String) (o n msg : V) (w : World) (s : S) (y : R V) : Prop := Ask "hasattr" o n w s y fun b s => (b = want → y = (.ok .none, s)) ∧ (¬b = want →
  let Rest (t : T) (s : S) : Prop := Repr n w s y fun n s => FailWith msg (t ++ (cs word ++ n)) w s y
  Ask "isinstance" o (.meth (cs "ModuleType")) w s y fun b s => (b = true → ReadP o "__name__" w s y fun r s => Repr r w s y fun r s => Rest (cs "module " ++ r) s) ∧ (¬b = true →
    Ask "isinstance" o (.meth (cs "type")) w s y fun b s => (b = true → ReadP o "__name__" w s y fun r s => Repr r w s y fun r s => Rest (cs "type object " ++ r) s) ∧ (¬b = true →
      On (w.ask "type" [o] s) y fun k s => ReadP k "__name__" w s y fun r s => Repr r w s y fun r s => Rest (r ++ cs " object") s)))
theorem hasLike_iff {a t o n m w s y} : HasLikeAt a t o n m w s y ↔ y = hasLike a t o n m w s := by
  unfold hasLike HasLikeAt; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, cls]
  have e : ∀ t' s, (Repr n w s y fun n s => FailWith m (t' ++ (cs t ++ n)) w s y) ↔ _ := fun _ _ => repr_iff fun _ _ => failWith_iff
  exact ask_iff fun _ _ => if_iff Iff.rfl (ask_iff fun _ _ => if_iff (readP_iff fun _ _ => repr_iff fun _ _ => e _ _) (ask_iff fun _ _ => if_iff (readP_iff fun _ _ => repr_iff fun _ _ => e _ _) (on_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => e _ _)))

/-! ### assertRegex, assertNotRegex (:1459-1483) -/
/-- `(str, bytes)` -/
def textTypes : V := V.list [cls "str", cls "bytes"]
def emptyRegex : X := builtinX "AssertionError" [] (cs "expected_regex must not be empty.")
def assertRegexU (c : T) (t rx msg : V) : M V := do
  let rx ← (do
    if (← askM "isinstance" rx textTypes) = true then do if (← truthM rx) = true then call "re.compile" [rx] else raise emptyRegex
    else return rx : M V)
  if (← truthM (← callV (← readP rx "search") [t])) = true then return .none
  else do let p ← reprM (← readP rx "pattern"); let t ← reprM t; raiseWith c msg (cs "Regex didn't match: " ++ (p ++ (cs " not found in " ++ t)))
/-- `t[i:j]` with 0 <= i <= j <= len(t), as a match gives them; an object is asked. -/
def slice (t i j : V) : M V := match t with
  | .str t => match i, j with
    | .int i, .int j => if 0 ≤ i ∧ i ≤ j ∧ j ≤ t.length then return .str ((t.drop i.toNat).take (j.toNat - i.toNat)) else raise badShape
    | _, _ => raise badShape
  | t => if plain t = true then raise (subX t) else call "[:]" [t, i, j]
def assertNotRegexU (c : T) (t rx msg : V) : M V := do
  let rx ← (do if (← askM "isinstance" rx textTypes) = true then call "re.compile" [rx] else return rx : M V)
  let m ← callV (← readP rx "search") [t]
  if (← truthM m) = true then do
    let i ← callV (← readP m "start")
    let j ← callV (← readP m "end")
    let a ← reprM (← slice t i j)
    let p ← reprM (← readP rx "pattern")
    let t ← reprM t
    raiseWith c msg (cs "Regex matched: " ++ (a ++ (cs " matches " ++ (p ++ (cs " in " ++ t)))))
  else return .none
def AssertRegexAt (c : T) (t rx msg : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (rx : V) (s : S) : Prop := ReadP rx "search" w s y fun f s => Called f [t] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
    ReadP rx "pattern" w s y fun p s => Repr p w s y fun p s => Repr t w s y fun t s => RaiseWith c msg (cs "Regex didn't match: " ++ (p ++ (cs " not found in " ++ t))) w s y)
  Ask "isinstance" rx (V.list [.meth (cs "str"), .meth (cs "bytes")]) w s y fun b s => (b = true → Truth rx w s y fun b s => (b = true → On (w.ask "re.compile" [rx] s) y Rest) ∧ (¬b = true → y = (.error (builtinX "AssertionError" [] (cs "expected_regex must not be empty.")), s))) ∧ (¬b = true → Rest rx s)
theorem assertRegex_iff {c t rx m w s y} : AssertRegexAt c t rx m w s y ↔ y = assertRegexU c t rx m w s := by
  unfold assertRegexU AssertRegexAt; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run, raise_run, then_error]
  have e : ∀ rx s, (ReadP rx "search" w s y fun f s => Called f [t] [] w s y fun r s => Truth r w s y fun b s => (b = true → y = (.ok .none, s)) ∧ (¬b = true →
    ReadP rx "pattern" w s y fun p s => Repr p w s y fun p s => Repr t w s y fun t s => RaiseWith c m (cs "Regex didn't match: " ++ (p ++ (cs " not found in " ++ t))) w s y)) ↔ _ := fun _ _ =>
      readP_iff fun _ _ => called_iff fun _ _ => truth_iff fun _ _ => if_iff Iff.rfl (readP_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => raiseWith_iff)
  exact ask_iff fun _ _ => if_iff (truth_iff fun _ _ => if_iff (on_iff fun _ _ => e _ _) Iff.rfl) (e _ _)
/-- r is the piece of the text from i to j; of another object it is asked. -/
def Slice {β : Type} (t i j : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := match t with
  | .str t => match i, j with
    | .int i, .int j => (0 ≤ i ∧ i ≤ j ∧ j ≤ t.length → ∀ a r b, t = a ++ (r ++ b) → (a.length : Int) = i → (a.length + r.length : Int) = j → K (.str r) s) ∧ (¬(0 ≤ i ∧ i ≤ j ∧ j ≤ t.length) → y = (.error badShape, s))
    | _, _ => y = (.error badShape, s)
  | t => (plain t = true → y = (.error (subX t), s)) ∧ (¬plain t = true → On (w.ask "[:]" [t, i, j] s) y K)
theorem slice_iff {β : Type} {t i j w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Slice t i j w s y K ↔ y = Then (slice t i j w s) k := by
  have gen : ∀ t : V, ((plain t = true → y = (.error (subX t), s)) ∧ (¬plain t = true → On (w.ask "[:]" [t, i, j] s) y K)) ↔ y = Then ((if plain t = true then raise (subX t) else call "[:]" [t, i, j] : M V) w s) k := fun t => by
    rw [ite_run, then_ite]; exact if_iff Iff.rfl (on_iff h)
  cases t with
  | str t =>
    cases i with
    | int i => cases j with
      | int j =>
        show ((0 ≤ i ∧ i ≤ j ∧ j ≤ t.length → ∀ a r b, t = a ++ (r ++ b) → (a.length : Int) = i → (a.length + r.length : Int) = j → K (.str r) s) ∧ (¬(0 ≤ i ∧ i ≤ j ∧ j ≤ t.length) → y = (.error badShape, s))) ↔
          y = Then ((if 0 ≤ i ∧ i ≤ j ∧ j ≤ t.length then return .str ((t.drop i.toNat).take (j.toNat - i.toNat)) else raise badShape : M V) w s) k
        rw [ite_run, then_ite]
        refine if_iff2 (fun q => ?_) fun _ => Iff.rfl
        constructor
        · intro l
          refine (h _ _).1 (l (t.take i.toNat) _ ((t.drop i.toNat).drop (j.toNat - i.toNat)) ?_ ?_ ?_)
          · rw [List.take_append_drop, List.take_append_drop]
          · rw [List.length_take]; omega
          · rw [List.length_take, List.length_take, List.length_drop]; omega
        · rintro l a r b rfl h1 h2
          have e1 : i.toNat = a.length := by omega
          have e2 : j.toNat - i.toNat = r.length := by omega
          rw [e1, List.drop_left, ← e1, e2, List.take_left] at l
          exact (h _ _).2 l
      | _ => exact Iff.rfl
    | _ => cases j <;> exact Iff.rfl
  | _ => exact gen _
def AssertNotRegexAt (c : T) (t rx msg : V) (w : World) (s : S) (y : R V) : Prop :=
  let Rest (rx : V) (s : S) : Prop := ReadP rx "search" w s y fun f s => Called f [t] [] w s y fun m s => Truth m w s y fun b s => (b = true → ReadP m "start" w s y fun f s => Called f [] [] w s y fun i s => ReadP m "end" w s y fun f s => Called f [] [] w s y fun j s =>
    Slice t i j w s y fun a s => Repr a w s y fun a s => ReadP rx "pattern" w s y fun p s => Repr p w s y fun p s => Repr t w s y fun t s => RaiseWith c msg (cs "Regex matched: " ++ (a ++ (cs " matches " ++ (p ++ (cs " in " ++ t))))) w s y) ∧ (¬b = true → y = (.ok .none, s))
  Ask "isinstance" rx (V.list [.meth (cs "str"), .meth (cs "bytes")]) w s y fun b s => (b = true → On (w.ask "re.compile" [rx] s) y Rest) ∧ (¬b = true → Rest rx s)
theorem assertNotRegex_iff {c t rx m w s y} : AssertNotRegexAt c t rx m w s y ↔ y = assertNotRegexU c t rx m w s := by
  unfold assertNotRegexU AssertNotRegexAt; simp only [bind_run, ite_run, then_then, then_ite, pure_run, then_ok, ask_run]
  have e : ∀ rx s, (ReadP rx "search" w s y fun f s => Called f [t] [] w s y fun m' s => Truth m' w s y fun b s => (b = true → ReadP m' "start" w s y fun f s => Called f [] [] w s y fun i s => ReadP m' "end" w s y fun f s => Called f [] [] w s y fun j s =>
    Slice t i j w s y fun a s => Repr a w s y fun a s => ReadP rx "pattern" w s y fun p s => Repr p w s y fun p s => Repr t w s y fun t s => RaiseWith c m (cs "Regex matched: " ++ (a ++ (cs " matches " ++ (p ++ (cs " in " ++ t))))) w s y) ∧ (¬b = true → y = (.ok .none, s))) ↔ _ := fun _ _ =>
      readP_iff fun _ _ => called_iff fun _ _ => truth_iff fun _ _ => if_iff (readP_iff fun _ _ => called_iff fun _ _ => readP_iff fun _ _ => called_iff fun _ _ => slice_iff fun _ _ => repr_iff fun _ _ => readP_iff fun _ _ => repr_iff fun _ _ => repr_iff fun _ _ => raiseWith_iff) Iff.rfl
  exact ask_iff fun _ _ => if_iff (on_iff fun _ _ => e _ _) (e _ _)

/-! ### _tail_type_check, assertStartsWith, assertNotStartsWith, assertEndsWith, assertNotEndsWith (:1485-1558) -/
/-- `(bytes, bytearray)` -/
def byteTypes : V := V.list [cls "bytes", cls "bytearray"]
def tailCheck (s' msg : V) : List V → M V
  | [] => return .none
  | t :: l => do
    if (← askM "isinstance" t (cls "str")) = true then do
      if (← askM "isinstance" s' (cls "str")) = true then tailCheck s' msg l
      else do let n ← shown (← readP (← call "type" [s']) "__name__"); let _ ← failWith msg (cs "Expected str, not " ++ n); tailCheck s' msg l
    else if (← askM "isinstance" t byteTypes) = true then do
      if (← askM "isinstance" s' byteTypes) = true then tailCheck s' msg l
      else do let n ← shown (← readP (← call "type" [s']) "__name__"); let _ ← failWith msg (cs "Expected bytes, not " ++ n); tailCheck s' msg l
    else tailCheck s' msg l
def tailTypeCheck (s' tails msg : V) : M V := tailCheck s' msg (if isTuple tails = true then membersOf tails else [tails])
/-- The failure that names the type of v -/
def Expected (v msg : V) (word : String) (w : World) (s : S) (y : R V) (K : S → Prop) : Prop := On (w.ask "type" [v] s) y fun k s => ReadP k "__name__" w s y fun n s => Shown n w s y fun n s => FailThen msg (cs word ++ n) w s y K
def TailCheck (s' msg : V) (w : World) (y : R V) : List V → S → Prop
  | [], s => y = (.ok .none, s)
  | t :: l, s => Ask "isinstance" t (.meth (cs "str")) w s y fun b s =>
    (b = true → Ask "isinstance" s' (.meth (cs "str")) w s y fun b s => (b = true → TailCheck s' msg w y l s) ∧ (¬b = true → Expected s' msg "Expected str, not " w s y fun s => TailCheck s' msg w y l s)) ∧
    (¬b = true → Ask "isinstance" t (V.list [.meth (cs "bytes"), .meth (cs "bytearray")]) w s y fun b s =>
      (b = true → Ask "isinstance" s' (V.list [.meth (cs "bytes"), .meth (cs "bytearray")]) w s y fun b s => (b = true → TailCheck s' msg w y l s) ∧ (¬b = true → Expected s' msg "Expected bytes, not " w s y fun s => TailCheck s' msg w y l s)) ∧ (¬b = true → TailCheck s' msg w y l s))
theorem tailCheck_iff {v m w y} : ∀ l s, TailCheck v m w y l s ↔ y = tailCheck v m l w s
  | [], _ => Iff.rfl
  | t :: l, s => by
    unfold TailCheck tailCheck Expected; simp only [bind_run, ite_run, then_then, ask_run, cls, byteTypes]
    exact ask_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff (tailCheck_iff l _) (on_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => failThen_iff fun _ => tailCheck_iff l _))
      (ask_iff fun _ _ => if_iff (ask_iff fun _ _ => if_iff (tailCheck_iff l _) (on_iff fun _ _ => readP_iff fun _ _ => shown_iff fun _ _ => failThen_iff fun _ => tailCheck_iff l _)) (tailCheck_iff l _))
def TailTypeCheckAt (s' tails msg : V) (w : World) (s : S) (y : R V) : Prop := (isTuple tails = true → TailCheck s' msg w y (membersOf tails) s) ∧ (¬isTuple tails = true → TailCheck s' msg w y [tails] s)
theorem tailTypeCheck_iff {v t m w s y} : TailTypeCheckAt v t m w s y ↔ y = tailTypeCheck v t m w s := by
  unfold TailTypeCheckAt tailTypeCheck
  by_cases h : isTuple t = true
  · rw [if_pos h]; exact ⟨fun l => (tailCheck_iff _ _).1 (l.1 h), fun l => ⟨fun _ => (tailCheck_iff _ _).2 l, fun q => absurd h q⟩⟩
  · rw [if_neg h]; exact ⟨fun l => (tailCheck_iff _ _).1 (l.2 h), fun l => ⟨fun q => absurd q h, fun _ => (tailCheck_iff _ _).2 l⟩⟩
/-- n is startswith or endswith. -/
def edge (n : String) (t q : T) : Bool := if n = "startswith" then q.isPrefixOf t else q.isSuffixOf t
/-- The name of the type of a value; an object, a class and a new object have none here. -/
def kindOf : V → Option T
  | .nil | .cons _ _ => some (cs "tuple")
  | .dict (.dict _) => some (cs "list")
  | .dict .nil | .dict (.cons (.cons _ _) _) => some (cs "dict")
  | v => if plain v = true then some (typeName v) else none
def firstArgX (n : String) (k : T) : X := typeX (cs n ++ (cs " first arg must be str or a tuple of str, not " ++ k))
def tupleArgX (n : String) (k : T) : X := typeX (cs "tuple for " ++ (cs n ++ (cs " must only contain str, not " ++ k)))
/-- A TypeError that names the type of p -/
def kindX {α : Type} (f : T → X) (p : V) : M α := match kindOf p with | some k => raise (f k) | none => raise badShape
def KindX {β : Type} (f : T → X) (p : V) (s : S) (y : R β) : Prop := (∀ k, kindOf p = some k → y = (.error (f k), s)) ∧ (kindOf p = none → y = (.error badShape, s))
theorem kindX_iff {α β : Type} {f p w s} {y : R β} {k : α → S → R β} : KindX f p s y ↔ y = Then (kindX f p w s) k := by
  unfold KindX kindX; cases kindOf p with
  | none => exact ⟨fun l => l.2 rfl, fun l => ⟨fun _ q => (by cases q), fun _ => l⟩⟩
  | some k => exact ⟨fun l => l.1 k rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
/-- `t.startswith((q, ...))` for a text t: up to the first that fits -/
def edgeAny (n : String) (t : T) : V → M Bool
  | .cons (.str q) l => if edge n t q = true then return true else edgeAny n t l
  | .cons p _ => kindX (tupleArgX n) p
  | _ => return false
/-- o.n for a method of str: a value of another built-in type has none, an object is asked. -/
def readK (o : V) (n : String) : M V := match kindOf o with | some k => raise (noField k n) | none => readA o n
def ReadK {β : Type} (o : V) (n : String) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ k, kindOf o = some k → y = (.error (noField k n), s)) ∧ (kindOf o = none → Read o n w s y K)
theorem readK_iff {β : Type} {o n w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : ReadK o n w s y K ↔ y = Then (readK o n w s) k := by
  unfold ReadK readK; cases kindOf o with
  | none => exact ⟨fun l => (on_iff h).1 (l.2 rfl), fun l => ⟨fun _ q => (by cases q), fun _ => (on_iff h).2 l⟩⟩
  | some c => exact ⟨fun l => l.1 c rfl, fun l => ⟨fun _ q => (by cases q; exact l), fun q => by cases q⟩⟩
/-- `bool(s.startswith(p))`: a text does it itself, another object is asked. -/
def edgeM (n : String) (s' p : V) : M Bool := match s' with
  | .str t => match p with
    | .str q => return edge n t q
    | p => if isTuple p = true then edgeAny n t p else kindX (firstArgX n) p
  | s' => do truthM (← callV (← readK s' n) [p])
/-- t begins with q, or ends with it. -/
def Edge (n : String) (t q : T) : Prop := (n = "startswith" → ∃ r, q ++ r = t) ∧ (¬n = "startswith" → ∃ r, r ++ q = t)
theorem edge_iff {n t q} : Edge n t q ↔ edge n t q = true := by
  unfold Edge edge; by_cases h : n = "startswith"
  · rw [if_pos h, List.isPrefixOf_iff_prefix]; exact ⟨fun l => l.1 h, fun l => ⟨fun _ => l, fun q => absurd h q⟩⟩
  · rw [if_neg h, List.isSuffixOf_iff_suffix]; exact ⟨fun l => l.2 h, fun l => ⟨fun q => absurd q h, fun _ => l⟩⟩
def EdgeAny {β : Type} (n : String) (t : T) (s : S) (y : R β) (K : Bool → S → Prop) : V → Prop
  | .cons (.str q) l => (Edge n t q → K true s) ∧ (¬Edge n t q → EdgeAny n t s y K l)
  | .cons p _ => KindX (tupleArgX n) p s y
  | _ => K false s
def EdgeAt {β : Type} (n : String) (s' p : V) (w : World) (s : S) (y : R β) (K : Bool → S → Prop) : Prop := match s' with
  | .str t => match p with
    | .str q => (Edge n t q → K true s) ∧ (¬Edge n t q → K false s)
    | p => (isTuple p = true → EdgeAny n t s y K p) ∧ (¬isTuple p = true → KindX (firstArgX n) p s y)
  | s' => ReadK s' n w s y fun f s => Called f [p] [] w s y fun r s => Truth r w s y K
theorem edgeAny_iff {β : Type} {n t w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : ∀ p, EdgeAny n t s y K p ↔ y = Then (edgeAny n t p w s) k
  | .cons (.str q) l => by
    unfold EdgeAny edgeAny; rw [ite_run, then_ite, edge_iff]; exact if_iff (h _ _) (edgeAny_iff h l)
  | .cons .none _ | .cons (.bool _) _ | .cons (.int _) _ | .cons (.obj _) _ | .cons (.meth _) _ | .cons .nil _ | .cons (.cons _ _) _ | .cons (.dict _) _ => by unfold EdgeAny edgeAny; exact kindX_iff
  | .none | .bool _ | .int _ | .str _ | .obj _ | .meth _ | .nil | .dict _ => h _ _
theorem edgeAt_iff {β : Type} {n v p w s} {y : R β} {K} {k : Bool → S → R β} (h : ∀ b s, K b s ↔ y = k b s) : EdgeAt n v p w s y K ↔ y = Then (edgeM n v p w s) k := by
  have ob : ∀ v, (ReadK v n w s y fun f s => Called f [p] [] w s y fun r s => Truth r w s y K) ↔ y = Then ((do truthM (← callV (← readK v n) [p]) : M Bool) w s) k := fun v => by
    simp only [bind_run, then_then]; exact readK_iff fun _ _ => called_iff fun _ _ => truth_iff h
  cases v with
  | str t =>
    have gen : ∀ p, ((isTuple p = true → EdgeAny n t s y K p) ∧ (¬isTuple p = true → KindX (firstArgX n) p s y)) ↔
        y = Then ((if isTuple p = true then edgeAny n t p else kindX (firstArgX n) p : M Bool) w s) k := fun p => by
      simp only [ite_run, then_ite]; exact if_iff (edgeAny_iff h p) kindX_iff
    cases p with
    | str q =>
      show ((Edge n t q → K true s) ∧ (¬Edge n t q → K false s)) ↔ y = k (edge n t q) s
      rw [edge_iff]; cases edge n t q with
      | true => exact ⟨fun l => (h _ _).1 (l.1 rfl), fun l => ⟨fun _ => (h _ _).2 l, fun q => absurd rfl q⟩⟩
      | false => exact ⟨fun l => (h _ _).1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => (h _ _).2 l⟩⟩
    | _ => exact gen _
  | _ => exact ob _
def edgeLike (n verb : String) (s' p msg : V) : M V := do
  match ← tryE (edgeM n s' p) ["AttributeError", "TypeError"] with
  | .inl e => do let _ ← call "self._tail_type_check" [s', p, msg]; raise e
  | .inr true => return .none
  | .inr false => do
    let a ← call "safe_repr" [s'] [(cs "short", .bool true)]
    let b ← call "safe_repr" [p]
    let a ← shown a; let b ← shown b
    failWith msg (a ++ (cs (if isTuple p = true then " doesn't " ++ verb ++ " with any of " else " doesn't " ++ verb ++ " with ") ++ b))
def notEdgeLike (n verb : String) (s' p msg : V) : M V := do
  match ← tryE (edgeM n s' p) ["AttributeError", "TypeError"] with
  | .inl e => do let _ ← call "self._tail_type_check" [s', p, msg]; raise e
  | .inr false => return .none
  | .inr true => do
    let p ← (if isTuple p = true then firstWhere (edgeM n s') (membersOf p) p else return p : M V)
    let a ← call "safe_repr" [s'] [(cs "short", .bool true)]
    let b ← call "safe_repr" [p]
    let a ← shown a; let b ← shown b
    failWith msg (a ++ (cs (" " ++ verb ++ "s with ") ++ b))
def assertStartsWithU := edgeLike "startswith" "start"
def assertEndsWithU := edgeLike "endswith" "end"
def assertNotStartsWithU := notEdgeLike "startswith" "start"
def assertNotEndsWithU := notEdgeLike "endswith" "end"
def EdgeAnswer (n : String) (s' p : V) (w : World) (s : S) (x : R Bool) : Prop := EdgeAt n s' p w s x fun r s => x = (.ok r, s)
theorem edgeAnswer_iff {n v p w s x} : EdgeAnswer n v p w s x ↔ x = edgeM n v p w s := by
  have := edgeAt_iff (n := n) (v := v) (p := p) (w := w) (s := s) (y := x) (K := fun r s => x = (.ok r, s)) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl
  rwa [then_pure] at this
/-- The two texts, and the failure with mid between them -/
def EdgeFail (s' p : V) (mid : String) (msg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "safe_repr" [s'] s [(cs "short", .bool true)]) y fun a s => On (w.ask "safe_repr" [p] s) y fun b s => Shown a w s y fun a s => Shown b w s y fun b s => FailWith msg (a ++ (cs mid ++ b)) w s y
theorem edgeFail_iff {v p t m w s y} : EdgeFail v p t m w s y ↔ y = (do
    let a ← call "safe_repr" [v] [(cs "short", .bool true)]
    let b ← call "safe_repr" [p]
    let a ← shown a; let b ← shown b
    failWith m (a ++ (cs t ++ b)) : M V) w s := by
  unfold EdgeFail; simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => shown_iff fun _ _ => shown_iff fun _ _ => failWith_iff
/-- An AttributeError or TypeError goes to _tail_type_check first, and goes on if this gives an answer. -/
def EdgeError (s' p msg : V) (e : X) (w : World) (s : S) (y : R V) : Prop := On (w.ask "self._tail_type_check" [s', p, msg] s) y fun _ s => y = (.error e, s)
def EdgeLikeAt (n one any : String) (s' p msg : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, EdgeAnswer n s' p w s x → Or x ["AttributeError", "TypeError"] y (fun e s => EdgeError s' p msg e w s y) fun r s => (r = true → y = (.ok .none, s)) ∧ (¬r = true →
  (isTuple p = true → EdgeFail s' p any msg w s y) ∧ (¬isTuple p = true → EdgeFail s' p one msg w s y))
def NotEdgeLikeAt (n mid : String) (s' p msg : V) (w : World) (s : S) (y : R V) : Prop := ∀ x, EdgeAnswer n s' p w s x → Or x ["AttributeError", "TypeError"] y (fun e s => EdgeError s' p msg e w s y) fun r s => (r = false → y = (.ok .none, s)) ∧ (¬r = false →
  Narrowed (fun x s K => EdgeAt n s' x w s y K) p y s fun p s => EdgeFail s' p mid msg w s y)
theorem edgeError_iff {v p m e w s y} : EdgeError v p m e w s y ↔ y = (do let _ ← call "self._tail_type_check" [v, p, m]; raise e : M V) w s := by unfold EdgeError; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
theorem edgeLike_iff {n v p m w s y verb} : EdgeLikeAt n (" doesn't " ++ verb ++ " with ") (" doesn't " ++ verb ++ " with any of ") v p m w s y ↔ y = edgeLike n verb v p m w s := by
  unfold edgeLike EdgeLikeAt; rw [bind_run, tryE_run]
  refine (one_iff fun _ => edgeAnswer_iff).trans (or_iff (fun _ _ => edgeError_iff) fun r s => ?_)
  cases r with
  | true => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  | false =>
    refine ⟨fun l => ?_, fun l => ⟨fun q => (by cases q), fun _ => ?_⟩⟩
    · have l := l.2 (by decide); by_cases h : isTuple p = true
      · have := edgeFail_iff.1 (l.1 h); simp only [if_pos h]; exact this
      · have := edgeFail_iff.1 (l.2 h); simp only [if_neg h]; exact this
    · by_cases h : isTuple p = true
      · simp only [if_pos h] at l; exact ⟨fun _ => edgeFail_iff.2 l, fun q => absurd h q⟩
      · simp only [if_neg h] at l; exact ⟨fun q => absurd q h, fun _ => edgeFail_iff.2 l⟩
theorem notEdgeLike_iff {n v p m w s y verb} : NotEdgeLikeAt n (" " ++ verb ++ "s with ") v p m w s y ↔ y = notEdgeLike n verb v p m w s := by
  unfold notEdgeLike NotEdgeLikeAt; rw [bind_run, tryE_run]
  refine (one_iff fun _ => edgeAnswer_iff).trans (or_iff (fun _ _ => edgeError_iff) fun r s => ?_)
  cases r with
  | false => exact ⟨fun l => l.1 rfl, fun l => ⟨fun _ => l, fun q => absurd rfl q⟩⟩
  | true =>
    have : (Narrowed (fun x s K => EdgeAt n v x w s y K) p y s fun p s => EdgeFail v p (" " ++ verb ++ "s with ") m w s y) ↔ y = (do
        let p ← (if isTuple p = true then firstWhere (edgeM n v) (membersOf p) p else return p : M V)
        (do
          let a ← call "safe_repr" [v] [(cs "short", .bool true)]
          let b ← call "safe_repr" [p]
          let a ← shown a; let b ← shown b
          failWith m (a ++ (cs (" " ++ verb ++ "s with ") ++ b)) : M V) : M V) w s := by
      rw [bind_run, ite_run, then_ite, pure_run, then_ok]
      exact if_iff (firstWhere_iff (Test := fun x s K => EdgeAt n v x w s y K) (test := edgeM n v) (fun _ _ _ _ => edgeAt_iff) (fun _ _ => edgeFail_iff) _ _ _) edgeFail_iff
    exact ⟨fun l => this.1 (l.2 (by decide)), fun l => ⟨fun q => (by cases q), fun _ => this.2 l⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut
