import PyLean.CoreLibs.Reprlib.Spec

/-!
`recursive_repr` of Lib/reprlib.py:9-36, CPython 3.15.2, with its three functions as objects. A function that the module makes has an address in
the heap, and so has each `repr_running`; a `def` and a `set()` give the next free address. So "returns the wrapper" is an equality of
addresses, and two decorations have two sets because the addresses differ.
-/

namespace PyLean.CoreLibs.Reprlib.Recur

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then Stops raise bind_run pure_run raise_run)

/-- An object: one of the program, None, `()`, or a function of the heap. -/
inductive Obj (ω : Type) where
  | ext (w : ω) | none | empty | fn (n : Nat)
  deriving DecidableEq

/-- A function of the heap, with the variables it closes over. -/
inductive Code (ω : Type) where
  /-- `decorating_function`. -/
  | decorating (fill : Obj ω)
  /-- `wrapper`; `running` is the address of its `repr_running`. -/
  | wrapper (fill : Obj ω) (running : Nat) (user : Obj ω)
  deriving DecidableEq

structure Heap (ω : Type) where
  funs : List (Code ω)
  sets : List Keys
  deriving DecidableEq

/-- What the program does; each operation may change everything and raise. -/
structure Ops (σ ω : Type) where
  /-- `get_ident()`. -/
  ident : σ → Nat
  id : Obj ω → Nat
  /-- `user_function(self)`, and any call of an object that is not a function of the heap. -/
  call : Obj ω → Obj ω → EM (σ × Heap ω) (Obj ω)
  /-- `getattr(o, name[, default])`. -/
  attr : Obj ω → String → Option (Obj ω) → EM (σ × Heap ω) (Obj ω)
  setattr : Obj ω → String → Obj ω → EM (σ × Heap ω) Unit

section
variable {σ ω : Type}

/-- The heap with the set `k` changed by `f`. -/
def Heap.on (h : Heap ω) (k : Nat) (f : Keys → Keys) : Heap ω := { h with sets := h.sets.modify k f }

/-- `recursive_repr(fillvalue)`, :9-36: the new `decorating_function` is returned. -/
def make (fill : Obj ω) : EM (σ × Heap ω) (Obj ω) := fun (s, h) =>
  (.ok (.fn h.funs.length), s, { h with funs := h.funs ++ [.decorating fill] })

variable (O : Ops σ ω)

/-- `decorating_function(user_function)`, :12-34. -/
def decorating (fill user : Obj ω) : EM (σ × Heap ω) (Obj ω) := fun (s, h) =>
  let running := h.sets.length
  let w : Obj ω := .fn h.funs.length
  (do decorate (O.attr user) (O.setattr w) .none .empty user
      pure w : EM (σ × Heap ω) (Obj ω)) (s, { funs := h.funs ++ [.wrapper fill running user], sets := h.sets ++ [[]] })

/-- `wrapper(self)`, :15-24. -/
def wrapped (fill : Obj ω) (running : Nat) (user self : Obj ω) : EM (σ × Heap ω) (Obj ω) := fun (s, h) =>
  let key := (O.id self, O.ident s)
  if key ∈ (h.sets[running]?).getD [] then (.ok fill, s, h)
  else
    match O.call user self (s, h.on running (key :: ·)) with
    | (r, s, h) => (r, s, h.on running (·.filter (· ≠ key)))

/-- `f(x)`. -/
def call (f x : Obj ω) : EM (σ × Heap ω) (Obj ω) := fun s =>
  match f with
  | .fn n =>
    match s.2.funs[n]? with
    | some (.decorating fill) => decorating O fill x s
    | some (.wrapper fill k user) => wrapped O fill k user x s
    | none => O.call f x s
  | _ => O.call f x s

/-! ### The exact outcome -/

/-- A new function object, which is returned; nothing else changes. -/
def MakeIs (fill : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : Prop :=
  r.1 = .ok (.fn s.2.funs.length) ∧ r.2.1 = s.1 ∧ r.2.2.funs = s.2.funs ++ [.decorating fill] ∧ r.2.2.sets = s.2.sets

/-- A new set and a new wrapper around `user` that uses it; the attributes, in a row, any of which may raise; then the wrapper. -/
def DecoratingIs (fill user : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : Prop :=
  ∃ u, DecorateIs (O.attr user) (O.setattr (.fn s.2.funs.length)) .none .empty user
      (s.1, ⟨s.2.funs ++ [.wrapper fill s.2.sets.length user], s.2.sets ++ [[]]⟩) u ∧
    Then u r fun _ s' => r = (.ok (.fn s.2.funs.length), s')

/-- The fill value if the pair of the object and the thread is in the wrapper's own set; else the outcome of the user function, a value or an
exception, run with the pair in that set, and in the end the pair taken out of it. -/
def WrappedIs (fill : Obj ω) (k : Nat) (user self : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : Prop :=
  let key := (O.id self, O.ident s.1)
  let inside := key ∈ (s.2.sets[k]?).getD []
  (inside → r = (.ok fill, s)) ∧
  (¬ inside → ∃ v s' h', O.call user self (s.1, ⟨s.2.funs, s.2.sets.modify k (key :: ·)⟩) = (v, s', h') ∧
    r = (v, s', ⟨h'.funs, h'.sets.modify k (·.filter fun p => ¬ (p.1 = O.id self ∧ p.2 = O.ident s.1))⟩))

def CallIs (f x : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : Prop :=
  (∀ n fill, f = .fn n → s.2.funs[n]? = some (.decorating fill) → DecoratingIs O fill x s r) ∧
  (∀ n fill k user, f = .fn n → s.2.funs[n]? = some (.wrapper fill k user) → WrappedIs O fill k user x s r) ∧
  ((∀ n, f = .fn n → s.2.funs[n]? = none) → r = O.call f x s)

theorem make_iff (fill : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : MakeIs fill s r ↔ r = make fill s := by
  rcases s with ⟨s, f, t⟩
  rcases r with ⟨a, b, c, d⟩
  simp [MakeIs, make]

theorem decorating_iff (fill user : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) :
    DecoratingIs O fill user s r ↔ r = decorating O fill user s := by
  unfold DecoratingIs decorating
  simp only [decorate_iff, exists_eq_left]
  exact then_iff fun _ _ => Iff.rfl

theorem wrapped_iff (fill : Obj ω) (k : Nat) (user self : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) :
    WrappedIs O fill k user self s r ↔ r = wrapped O fill k user self s := by
  rcases s with ⟨s, h⟩
  unfold WrappedIs
  dsimp only
  by_cases c : (O.id self, O.ident s) ∈ (h.sets[k]?).getD []
  · have e : wrapped O fill k user self (s, h) = (.ok fill, s, h) := ite_eq_left c
    rw [e]
    exact ⟨fun g => g.1 c, fun g => ⟨fun _ => g, fun h => absurd c h⟩⟩
  · have e : (fun l : Keys => l.filter fun p => decide (¬ (p.1 = O.id self ∧ p.2 = O.ident s))) =
        fun l : Keys => l.filter fun p => decide (p ≠ (O.id self, O.ident s)) := by
      funext l; congr 1
    rw [e]
    rcases q : O.call user self (s, h.on k ((O.id self, O.ident s) :: ·)) with ⟨v, s', h'⟩
    have e : wrapped O fill k user self (s, h) = (v, s', h'.on k (·.filter (· ≠ (O.id self, O.ident s)))) :=
      (ite_eq_right c).trans (congrArg (fun t : Py (Obj ω) × σ × Heap ω => (t.1, t.2.1, t.2.2.on k (·.filter (· ≠ (O.id self, O.ident s))))) q)
    rw [e]
    constructor
    · intro g
      obtain ⟨_, _, _, h1, h2⟩ := g.2 c
      cases q.symm.trans h1; exact h2
    · intro g
      exact ⟨fun h => absurd h c, fun _ => ⟨_, _, _, q, g⟩⟩

theorem call_iff (f x : Obj ω) (s : σ × Heap ω) (r : Py (Obj ω) × σ × Heap ω) : CallIs O f x s r ↔ r = call O f x s := by
  unfold CallIs
  rcases f with w | _ | _ | n
  case fn =>
    rcases h : s.2.funs[n]? with _ | ⟨fill⟩ | ⟨fill, k, user⟩
    · have c : call O (.fn n) x s = O.call (.fn n) x s := by simp only [call, h]
      rw [c]
      refine ⟨fun g => g.2.2 fun m e => by cases e; exact h, fun g => ⟨fun m _ e c => ?_, fun m _ _ _ e c => ?_, fun _ => g⟩⟩ <;>
        (cases e; rw [h] at c; cases c)
    · have c : call O (.fn n) x s = decorating O fill x s := by simp only [call, h]
      rw [c]
      refine ⟨fun g => (decorating_iff O fill x s r).1 (g.1 n fill rfl h), fun g => ⟨fun m _ e c => ?_, fun m _ _ _ e c => ?_, fun c => ?_⟩⟩
      · cases e; rw [h] at c; cases c; exact (decorating_iff O fill x s r).2 g
      · cases e; rw [h] at c; cases c
      · have c := c n rfl; rw [h] at c; cases c
    · have c : call O (.fn n) x s = wrapped O fill k user x s := by simp only [call, h]
      rw [c]
      refine ⟨fun g => (wrapped_iff O fill k user x s r).1 (g.2.1 n fill k user rfl h), fun g => ⟨fun m _ e c => ?_, fun m _ _ _ e c => ?_, fun c => ?_⟩⟩
      · cases e; rw [h] at c; cases c
      · cases e; rw [h] at c; cases c; exact (wrapped_iff O fill k user x s r).2 g
      · have c := c n rfl; rw [h] at c; cases c
  all_goals exact ⟨fun g => g.2.2 (by intro _ h; cases h), fun g => ⟨(by rintro _ _ h; cases h), (by rintro _ _ _ _ h; cases h), fun _ => g⟩⟩
end

/-! ### Wrong functions -/

/-- `recursive_repr` and what calls of its functions do. -/
structure Impl where
  make : {σ ω : Type} → Obj ω → EM (σ × Heap ω) (Obj ω)
  call : {σ ω : Type} → Ops σ ω → Obj ω → Obj ω → EM (σ × Heap ω) (Obj ω)

def Is (I : Impl) : Prop := ∀ (σ ω : Type) (s : σ × Heap ω) r, (∀ fill, MakeIs fill s r ↔ r = I.make fill s) ∧
  ∀ (O : Ops σ ω) f x, CallIs O f x s r ↔ r = I.call O f x s

def source : Impl := ⟨make, call⟩

namespace Wrong
/-- `recursive_repr` returns None. -/
def noReturn : Impl := { source with make := fun fill s => match make fill s with | (_, s) => (.ok .none, s) }
/-- `call` with another `decorating_function`. -/
def withDec (d : {σ ω : Type} → Ops σ ω → Obj ω → Obj ω → EM (σ × Heap ω) (Obj ω)) : Impl :=
  { source with call := fun O f x s =>
      match f with
      | .fn n => match s.2.funs[n]? with
        | some (.decorating fill) => d O fill x s
        | _ => call O f x s
      | _ => call O f x s }
/-- The decorator returns the function that it was given, or None. -/
def returnsUser : Impl := withDec fun O fill user s => match decorating O fill user s with | (.ok _, s) => (.ok user, s) | r => r
def returnsNone : Impl := withDec fun O fill user s => match decorating O fill user s with | (.ok _, s) => (.ok .none, s) | r => r
/-- One `repr_running` for all functions. -/
def sharedSet : Impl := withDec fun O fill user (s, h) =>
  let w : Obj _ := .fn h.funs.length
  (do decorate (O.attr user) (O.setattr w) .none .empty user; pure w : EM (_ × Heap _) (Obj _)) (s, ⟨h.funs ++ [Code.wrapper fill 0 user], if h.sets = [] then [[]] else h.sets⟩)
/-- An attribute without its default; an attribute left out. -/
def noDefault : Impl := withDec fun O => decorating { O with attr := fun o n _ => O.attr o n none }
def noAttr (n : String) : Impl := withDec fun O => decorating { O with setattr := fun o m v => if m = n then pure () else O.setattr o m v }
/-- `call` with another `wrapper`. -/
def withWrap (d : {σ ω : Type} → Ops σ ω → Obj ω → Nat → Obj ω → Obj ω → EM (σ × Heap ω) (Obj ω)) : Impl :=
  { source with call := fun O f x s =>
      match f with
      | .fn n => match s.2.funs[n]? with
        | some (.wrapper fill k user) => d O fill k user x s
        | _ => call O f x s
      | _ => call O f x s }
def unguarded : Impl := withWrap fun O _ _ user self => O.call user self
def anyThread : Impl := withWrap fun O => wrapped { O with ident := fun _ => 0 }
/-- After an exception the pair stays. -/
def noFinally : Impl := withWrap fun O fill k user self s =>
  match wrapped O fill k user self s with
  | (.error e, s', h) => (.error e, s', h.on k ((O.id self, O.ident s.1) :: ·))
  | r => r

/-- A program: thread 7; the state is the list of attributes set, newest first; the object 0 has no `__annotate__`; the function 1 raises. -/
def demo : Ops (List String) Nat where
  ident := fun _ => 7
  id := fun | .ext n => n | .fn n => 100 + n | _ => 50
  call := fun f _ => match f with | .ext 1 => raise (.valueError "u") | _ => pure (.ext 9)
  attr := fun _ n d => match d with | some d => pure d | none => if n = "__annotate__" then raise (.valueError n) else pure (.ext 3)
  setattr := fun _ n _ (s, h) => (.ok (), n :: s, h)
end Wrong

/-- The three functions of `recursive_repr`: their outcome, no other function has it, and wrong functions do not. -/
def RecursiveRow : Prop := Is source ∧ ¬ Is Wrong.noReturn ∧ ¬ Is Wrong.returnsUser ∧ ¬ Is Wrong.returnsNone ∧ ¬ Is Wrong.sharedSet ∧
  ¬ Is Wrong.noDefault ∧ ¬ Is (Wrong.noAttr "__wrapped__") ∧ ¬ Is (Wrong.noAttr "__doc__") ∧ ¬ Is Wrong.unguarded ∧ ¬ Is Wrong.anyThread ∧
  ¬ Is Wrong.noFinally

theorem is_source : Is source := fun _ _ s r => ⟨fun fill => make_iff fill s r, fun O f x => call_iff O f x s r⟩

theorem recursiveRow_proven : RecursiveRow :=
  have no {I : Impl} (x : Obj Nat) (s : List String × Heap Nat) (ne : I.call Wrong.demo (.fn 0) x s ≠ call Wrong.demo (.fn 0) x s) : ¬ Is I :=
    fun h => ne ((call_iff Wrong.demo (.fn 0) x s _).1 (((h _ _ s _).2 Wrong.demo (.fn 0) x).2 rfl))
  ⟨is_source,
    fun h => absurd ((make_iff (ω := Nat) .none ((), ⟨[], []⟩) _).1 (((h _ _ _ _).1 .none).2 rfl)) (by decide +kernel),
    no (.ext 0) ([], ⟨[.decorating .none], []⟩) (by decide +kernel), no (.ext 0) ([], ⟨[.decorating .none], []⟩) (by decide +kernel),
    no (.ext 0) ([], ⟨[.decorating .none], [[]]⟩) (by decide +kernel), no (.ext 0) ([], ⟨[.decorating .none], []⟩) (by decide +kernel),
    no (.ext 0) ([], ⟨[.decorating .none], []⟩) (by decide +kernel), no (.ext 0) ([], ⟨[.decorating .none], []⟩) (by decide +kernel),
    no (.ext 5) ([], ⟨[.wrapper .none 0 (.ext 0)], [[(5, 7)]]⟩) (by decide +kernel),
    no (.ext 5) ([], ⟨[.wrapper .none 0 (.ext 0)], [[(5, 0)]]⟩) (by decide +kernel),
    no (.ext 5) ([], ⟨[.wrapper .none 0 (.ext 1)], [[]]⟩) (by decide +kernel)⟩

/-! ### Each decoration for itself -/

/-- `recursive_repr(a)(f)` and `recursive_repr(b)(g)`, one after the other, by a program whose attribute reads and writes do not raise and
leave the heap alone, as those of functions do. Both calls return new functions, two different ones, and what these are: wrappers around `f` with
the fill value `a` and around `g` with `b`, each with an empty set of its own. So while `f` runs for `x`, the wrapper of `f` gives `a` for `x`,
and the wrapper of `g` does call `g(x)`. -/
def OwnSetLaw : Prop := ∀ (σ ω : Type) (O : Ops σ ω) (a b f g x : Obj ω) (s : σ) (h : Heap ω),
  (∀ o n d s, ∃ v s', O.attr o n d s = (.ok v, s', s.2)) → (∀ o n v s, ∃ s', O.setattr o n v s = (.ok (), s', s.2)) →
  ∃ (w v : Nat) (i j : Nat) (s' : σ) (h' : Heap ω),
    (do let d ← make a; let w ← call O d f; let d ← make b; let v ← call O d g; pure (w, v)) (s, h) = (.ok (.fn w, .fn v), s', h') ∧
    w ≠ v ∧ i ≠ j ∧ h.funs.length ≤ w ∧ h.funs.length ≤ v ∧ h.sets.length ≤ i ∧ h.sets.length ≤ j ∧
    h'.funs[w]? = some (.wrapper a i f) ∧ h'.funs[v]? = some (.wrapper b j g) ∧ h'.sets[i]? = some [] ∧ h'.sets[j]? = some [] ∧
    (let running := (s', h'.on i ((O.id x, O.ident s') :: ·))
     call O (.fn w) x running = (.ok a, running) ∧
     (call O (.fn v) x running).1 = (O.call g x (s', running.2.on j ((O.id x, O.ident s') :: ·))).1)

theorem decorate_ok {σ ω : Type} (O : Ops σ ω) (h1 : ∀ o n d s, ∃ v s', O.attr o n d s = (.ok v, s', s.2))
    (h2 : ∀ o n v s, ∃ s', O.setattr o n v s = (.ok (), s', s.2)) (user w a b c : Obj ω) (s : σ × Heap ω) :
    ∃ s', decorate (O.attr user) (O.setattr w) a b c s = (.ok (), s', s.2) := by
  unfold decorate
  have step : ∀ (n : String) (d : Option (Obj ω)) (k : EM (σ × Heap ω) Unit), (∀ s : σ × Heap ω, ∃ s', k s = (.ok (), s', s.2)) →
      ∀ s : σ × Heap ω, ∃ s', (do let v ← O.attr user n d; O.setattr w n v; k : EM (σ × Heap ω) Unit) s = (.ok (), s', s.2) := by
    intro n d k hk s
    obtain ⟨v, s1, e1⟩ := h1 user n d s
    obtain ⟨s2, e2⟩ := h2 w n v (s1, s.2)
    obtain ⟨s3, e3⟩ := hk (s2, s.2)
    exact ⟨s3, by rw [bind_run, e1]; dsimp only; rw [bind_run, e2]; exact e3⟩
  exact step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (step _ _ _ (h2 w _ c)))))) s

theorem decorating_ok {σ ω : Type} (O : Ops σ ω) (h1 : ∀ o n d s, ∃ v s', O.attr o n d s = (.ok v, s', s.2))
    (h2 : ∀ o n v s, ∃ s', O.setattr o n v s = (.ok (), s', s.2)) (fill user : Obj ω) (s : σ) (h : Heap ω) :
    ∃ s', decorating O fill user (s, h) = (.ok (.fn h.funs.length), s', ⟨h.funs ++ [.wrapper fill h.sets.length user], h.sets ++ [[]]⟩) := by
  unfold decorating
  dsimp only
  obtain ⟨s', e⟩ := decorate_ok O h1 h2 user (.fn h.funs.length) .none .empty user (s, ⟨h.funs ++ [.wrapper fill h.sets.length user], h.sets ++ [[]]⟩)
  exact ⟨s', by rw [bind_run, e]; rfl⟩

theorem ownSetLaw_proven : OwnSetLaw := by
  intro σ ω O a b f g x s h h1 h2
  obtain ⟨s1, e1⟩ := decorating_ok O h1 h2 a f s { h with funs := h.funs ++ [.decorating a] }
  obtain ⟨s2, e2⟩ := decorating_ok O h1 h2 b g s1
    ⟨h.funs ++ [Code.decorating a] ++ [Code.wrapper a h.sets.length f] ++ [Code.decorating b], h.sets ++ [[]]⟩
  refine ⟨h.funs.length + 1, h.funs.length + 3, h.sets.length, h.sets.length + 1, s2,
    ⟨h.funs ++ [Code.decorating a] ++ [Code.wrapper a h.sets.length f] ++ [Code.decorating b] ++ [Code.wrapper b (h.sets.length + 1) g], h.sets ++ [[]] ++ [[]]⟩,
    ?_, by omega, by omega, by omega, by omega, by omega, by omega, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · have c1 : call O (.fn h.funs.length) f (s, { h with funs := h.funs ++ [.decorating a] }) =
        decorating O a f (s, { h with funs := h.funs ++ [.decorating a] }) := by simp [call]
    have c2 : call O (.fn (h.funs.length + 2)) g (s1, ⟨h.funs ++ [Code.decorating a] ++ [Code.wrapper a h.sets.length f] ++ [Code.decorating b], h.sets ++ [[]]⟩) =
        decorating O b g (s1, ⟨h.funs ++ [Code.decorating a] ++ [Code.wrapper a h.sets.length f] ++ [Code.decorating b], h.sets ++ [[]]⟩) := by simp [call]
    have l : (h.funs ++ [Code.decorating a] ++ [Code.wrapper a h.sets.length f]).length = h.funs.length + 2 := by simp
    rw [bind_run]
    have m : make a (s, h) = (.ok (.fn h.funs.length), s, { h with funs := h.funs ++ [Code.decorating a] }) := rfl
    rw [m]
    dsimp only
    rw [bind_run, c1, e1]
    dsimp only
    rw [bind_run]
    simp only [make]
    rw [l, bind_run, c2, e2]
    simp [pure_run]
  · simp [call, wrapped, Heap.on]
  · simp [call, wrapped, Heap.on, List.getElem?_modify, List.getElem?_append]

end PyLean.CoreLibs.Reprlib.Recur
