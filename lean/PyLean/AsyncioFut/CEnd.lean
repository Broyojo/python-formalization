import PyLean.Core

/-! # The end of a C future or task, and of the module (`Modules/_asynciomodule.c:1782-1797, 2986-3007, 4237-4276`): the effects that Python code can see -/

namespace PyLean.AsyncioFut.CEnd

/-- An object whose last reference is gone, and the rest of the world `X`. `strong` counts the references that code outside holds; `weak` are the weak references with their callbacks (none without one), in the order of the list of the object. -/
structure St (X C : Type) where
  strong : Nat
  finalized : Bool
  registered : Bool
  weak : List (Option C)
  fields : Bool
  freed : Bool
  ext : X
deriving DecidableEq
/-- What runs outside: the finalizer (`FutureObj_finalize`, `TaskObj_finalize`; it calls the handler of the loop, which may do anything with the object); a callback, which sees whether the object is still registered and whether a weak reference to it is alive; the release of what the fields hold -/
structure Env (X C : Type) where
  finalize : St X C → St X C
  callback : C → (registered alive : Bool) → X → X
  release : X → X
variable {X C : Type}

/-! ## The bodies -/

/-- `PyObject_CallFinalizerFromDealloc` (`Objects/object.c:579-633`): the finalizer runs once in the life of an object; true if there is a reference to the object after it -/
def callFinalizer (V : Env X C) (s : St X C) : St X C × Bool :=
  let s := if s.finalized then s else { V.finalize s with finalized := true }
  (s, s.strong ≠ 0)
/-- `PyObject_ClearWeakRefs` (`Objects/weakrefobject.c:1036-1117`): all references are cleared, then the callbacks are called -/
def clearWeak (V : Env X C) (s : St X C) : St X C :=
  let cbs := s.weak
  let s := { s with weak := [] }
  cbs.foldl (fun s c => match c with | none => s | some c => { s with ext := V.callback c s.registered (!s.weak.isEmpty) s.ext }) s
def clearFields (V : Env X C) (s : St X C) : St X C := { s with fields := false, ext := V.release s.ext }
/-- `FutureObj_dealloc` (`:1782-1797`) -/
def futureDealloc (V : Env X C) (s : St X C) : St X C :=
  let r := callFinalizer V s
  if r.2 then r.1 else { clearFields V (clearWeak V r.1) with freed := true }
/-- `TaskObj_dealloc` (`:2986-3007`) -/
def taskDealloc (V : Env X C) (s : St X C) : St X C :=
  let r := callFinalizer V s
  if r.2 then r.1 else { clearFields V (clearWeak V { r.1 with registered := false }) with freed := true }

/-! ## What they do -/

/-- The callbacks one after the other, each with the object dead for weak references and with `reg` for the register -/
inductive Calls (V : Env X C) (reg : Bool) : List (Option C) → X → X → Prop
  | nil {x} : Calls V reg [] x x
  | skip {l x y} (h : Calls V reg l x y) : Calls V reg (none :: l) x y
  | call {c l x y} (h : Calls V reg l (V.callback c reg false x) y) : Calls V reg (some c :: l) x y
/-- What is left when the object goes: no weak reference, no field, not registered if it is a task; the world after the callbacks and the release of the fields, in this order -/
def Gone (V : Env X C) (task : Bool) (s s' : St X C) : Prop :=
  s'.freed = true ∧ s'.weak = [] ∧ s'.fields = false ∧ s'.strong = 0 ∧ s'.finalized = true ∧ (s'.registered = if task then false else s.registered) ∧
    ∃ x, Calls V (if task then false else s.registered) s.weak s.ext x ∧ s'.ext = V.release x
/-- **The law**: the finalizer runs first and once in the life of the object, on the object as it is: still registered, its weak references alive. If it leaves a reference to the object, this is all: the object stays as the finalizer left it, registered, with its weak references and no callback called. If not, or if the finalizer has run before, the object is `Gone`. -/
def DeallocIs (task : Bool) (F : Env X C → St X C → St X C) : Prop := ∀ (V : Env X C) (s : St X C), s.strong = 0 →
  (s.finalized = false → (V.finalize s).strong ≠ 0 → F V s = { V.finalize s with finalized := true }) ∧
  (s.finalized = false → (V.finalize s).strong = 0 → Gone V task { V.finalize s with finalized := true } (F V s)) ∧
  (s.finalized = true → Gone V task s (F V s))

theorem fold_is (V : Env X C) : ∀ (l : List (Option C)) (s : St X C), s.weak = [] →
    ∃ x, Calls V s.registered l s.ext x ∧ l.foldl (fun s c => match c with | none => s | some c => { s with ext := V.callback c s.registered (!s.weak.isEmpty) s.ext }) s = { s with ext := x }
  | [], s, _ => ⟨_, .nil, rfl⟩
  | none :: l, s, h => by obtain ⟨x, h1, h2⟩ := fold_is V l s h; exact ⟨x, .skip h1, h2⟩
  | some c :: l, s, h => by
    obtain ⟨x, h1, h2⟩ := fold_is V l { s with ext := V.callback c s.registered (!s.weak.isEmpty) s.ext } h
    rw [h] at h1
    exact ⟨x, .call h1, by rw [List.foldl_cons]; exact h2⟩
theorem gone_is (V : Env X C) (task : Bool) (s : St X C) (h : s.strong = 0) (hf : s.finalized = true) :
    Gone V task s { clearFields V (clearWeak V (if task then { s with registered := false } else s)) with freed := true } := by
  cases task with
  | true =>
    obtain ⟨x, h1, h2⟩ := fold_is V s.weak { s with registered := false, weak := [] } rfl
    simp only [if_true]
    unfold clearWeak; dsimp only; rw [h2]
    exact ⟨rfl, rfl, rfl, h, hf, rfl, x, h1, rfl⟩
  | false =>
    obtain ⟨x, h1, h2⟩ := fold_is V s.weak { s with weak := [] } rfl
    simp only [Bool.false_eq_true, if_false]
    unfold clearWeak; dsimp only; rw [h2]
    exact ⟨rfl, rfl, rfl, h, hf, rfl, x, h1, rfl⟩
theorem dealloc_is (task : Bool) : DeallocIs (X := X) (C := C) task (if task then taskDealloc else futureDealloc) := by
  intro V s hs
  have key : ∀ s : St X C, (if task then taskDealloc else futureDealloc) V s = if (callFinalizer V s).2 then (callFinalizer V s).1 else { clearFields V (clearWeak V (if task then { (callFinalizer V s).1 with registered := false } else (callFinalizer V s).1)) with freed := true } := by
    intro s; cases task <;> rfl
  rw [key]
  refine ⟨fun h h1 => ?_, fun h h1 => ?_, fun h => ?_⟩
  · have : callFinalizer V s = ({ V.finalize s with finalized := true }, true) := by unfold callFinalizer; simp [h, h1]
    rw [this]; rfl
  · have : callFinalizer V s = ({ V.finalize s with finalized := true }, false) := by unfold callFinalizer; simp [h, h1]
    rw [this]; exact gone_is V task _ h1 rfl
  · have : callFinalizer V s = (s, false) := by unfold callFinalizer; simp [h, hs]
    rw [this]; exact gone_is V task _ hs h
theorem calls_det {V : Env X C} {r : Bool} {l : List (Option C)} {x y z : X} (h : Calls V r l x y) (h' : Calls V r l x z) : y = z := by
  induction h with
  | nil => cases h'; rfl
  | skip _ ih => cases h' with | skip h' => exact ih h'
  | call _ ih => cases h' with | call h' => exact ih h'
theorem gone_det {V : Env X C} {task : Bool} {s a b : St X C} (h : Gone V task s a) (h' : Gone V task s b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, x, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, y, b7, b8⟩ := h'
  obtain rfl := calls_det a7 b7
  cases a; cases b; simp_all
/-- The law leaves nothing open. -/
theorem dealloc_det {task : Bool} {F G : Env X C → St X C → St X C} (hF : DeallocIs task F) (hG : DeallocIs task G) (V : Env X C) (s : St X C) (hs : s.strong = 0) : F V s = G V s := by
  obtain ⟨a, b, c⟩ := hF V s hs
  obtain ⟨a', b', c'⟩ := hG V s hs
  cases h : s.finalized with
  | true => exact gone_det (c h) (c' h)
  | false =>
    by_cases h1 : (V.finalize s).strong = 0
    · exact gone_det (b h h1) (b' h h1)
    · rw [a h h1, a' h h1]

/-! ## The module: `module_clear` (`:4237-4270`), `module_free` (`:4273-4276`) -/

/-- What the C code reaches: the references of the state of one module, in the order of `:4241-4261` (none for NULL), its counter of names, and the running loop and task of each thread -/
structure Mod where
  refs : List (Option Nat)
  counter : Nat
  loop : Nat → Option Nat
  task : Nat → Option Nat
/-- `me` is the thread that runs; the result 0 -/
def moduleClear (me : Nat) (m : Mod) : Mod × Int :=
  ({ m with refs := m.refs.map fun _ => none, loop := fun t => if t = me then none else m.loop t, task := fun t => if t = me then none else m.task t }, 0)
def moduleFree (me : Nat) (m : Mod) : Mod := (moduleClear me m).1
/-- Every reference of the state is dropped, the counter stays; and the running loop and the current task of this thread are gone, whichever module of `_asyncio` set them, while those of other threads stay. -/
def ClearIs (F : Nat → Mod → Mod × Int) (G : Nat → Mod → Mod) : Prop := ∀ me m,
  (F me m).2 = 0 ∧ G me m = (F me m).1 ∧ (F me m).1.refs.length = m.refs.length ∧ (∀ r ∈ (F me m).1.refs, r = none) ∧ (F me m).1.counter = m.counter ∧
    (F me m).1.loop me = none ∧ (F me m).1.task me = none ∧ ∀ t, t ≠ me → (F me m).1.loop t = m.loop t ∧ (F me m).1.task t = m.task t
theorem clear_is : ClearIs moduleClear moduleFree := fun me m => ⟨rfl, rfl, by simp [moduleClear], by simp [moduleClear], rfl, by simp [moduleClear], by simp [moduleClear], fun t h => by simp [moduleClear, h]⟩

/-! ## Wrong functions -/

abbrev S0 := St (List (Nat × Bool)) Nat
/-- The finalizer notes whether the object is registered; it keeps a reference if `keep`. A callback notes the same, and the release of the fields notes 9. -/
def V0 (keep : Bool) : Env (List (Nat × Bool)) Nat := ⟨fun s => { s with strong := if keep then 1 else 0, ext := s.ext ++ [(100, s.registered)] }, fun c r a x => x ++ [(c, r || a)], fun x => x ++ [(9, false)]⟩
def s0 (fin : Bool) : S0 := ⟨0, fin, true, [some 1, none, some 2], true, false, []⟩
abbrev F0 := Env (List (Nat × Bool)) Nat → S0 → S0
instance : DecidableEq S0 := inferInstanceAs (DecidableEq (St (List (Nat × Bool)) Nat))
theorem wrong_of {F : F0} (task keep fin : Bool) (h : F (V0 keep) (s0 fin) ≠ (if task then taskDealloc else futureDealloc) (V0 keep) (s0 fin)) : ¬DeallocIs task F :=
  fun hF => h (by rw [dealloc_det hF (dealloc_is task) _ _ rfl])
/-- The task leaves the register before the finalizer. -/
def wEarly : F0 := fun V s => taskDealloc V { s with registered := false }
/-- It leaves the register after the callbacks. -/
def wLate : F0 := fun V s => { futureDealloc V s with registered := (taskDealloc V s).registered }
/-- The finalizer runs each time. -/
def wTwice : F0 := fun V s => taskDealloc V { s with finalized := false }
/-- Weak references are cleared before the finalizer. -/
def wWeak : F0 := fun V s => taskDealloc V (clearWeak V s)
/-- An object that the finalizer keeps leaves the register. -/
def wKept : F0 := fun V s => { taskDealloc V s with registered := false }
/-- The fields are released before the callbacks. -/
def wFields : F0 := fun V s => let r := callFinalizer V s; if r.2 then r.1 else { clearWeak V (clearFields V { r.1 with registered := false }) with freed := true }
/-- A future that the finalizer keeps is freed. -/
def wFree : F0 := fun V s => { clearFields V (clearWeak V (callFinalizer V s).1) with freed := true }
/-- The loop of the thread stays. -/
def wLoop (me : Nat) (m : Mod) : Mod × Int := ({ (moduleClear me m).1 with loop := m.loop }, 0)
/-- The loops of all threads go. -/
def wAll (me : Nat) (m : Mod) : Mod × Int := ({ (moduleClear me m).1 with loop := fun _ => none, task := fun _ => none }, 0)
/-- The first reference is forgotten. -/
def wFirst (me : Nat) (m : Mod) : Mod × Int := ({ (moduleClear me m).1 with refs := m.refs.head?.toList ++ m.refs.tail.map fun _ => none }, 0)
def EndWrong : Prop := ¬DeallocIs true wEarly ∧ ¬DeallocIs true wLate ∧ ¬DeallocIs true wTwice ∧ ¬DeallocIs true wWeak ∧ ¬DeallocIs true wKept ∧ ¬DeallocIs true wFields ∧ ¬DeallocIs false wFree ∧
  (∀ G, ¬ClearIs wLoop G) ∧ (∀ G, ¬ClearIs wAll G) ∧ ∀ G, ¬ClearIs wFirst G
theorem endWrong_proven : EndWrong :=
  ⟨wrong_of true false false (by decide), wrong_of true false false (by decide), wrong_of true false true (by decide), wrong_of true false false (by decide), wrong_of true true false (by decide), wrong_of true false false (by decide), wrong_of false true false (by decide),
   fun G h => absurd (h 0 ⟨[], 0, fun _ => some 1, fun _ => none⟩).2.2.2.2.2.1 (by decide), fun G h => absurd ((h 0 ⟨[], 0, fun _ => some 1, fun _ => none⟩).2.2.2.2.2.2.2 1 (by decide)).1 (by decide),
   fun G h => absurd ((h 0 ⟨[some 3], 0, fun _ => none, fun _ => none⟩).2.2.2.1 (some 3) (by decide)) (by decide)⟩

/-- The entry -/
def End : Prop := (∀ X C : Type, DeallocIs (X := X) (C := C) false futureDealloc ∧ DeallocIs (X := X) (C := C) true taskDealloc ∧
    ∀ (task : Bool) (F G : Env X C → St X C → St X C), DeallocIs task F → DeallocIs task G → ∀ V s, s.strong = 0 → F V s = G V s) ∧ ClearIs moduleClear moduleFree
theorem end_proven : End := ⟨fun _ _ => ⟨dealloc_is false, dealloc_is true, fun _ _ _ hF hG V s hs => dealloc_det hF hG V s hs⟩, clear_is⟩

end PyLean.AsyncioFut.CEnd
