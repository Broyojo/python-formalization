import PyLean.Core

/-!
Making cells: `PyCell_New` and `cell_new` (`Objects/cellobject.c`, CPython 3.15.2) on a heap.

A cell is an address, and the heap gives for every address in use what `ob_ref` holds: `none` for `NULL`, or a pointer to an object.
Pointers are of any type `α`, and equality on it is identity, so a stored value is that very object. The allocator is any function of
the heap that gives an address not in use, or fails.

`CellNewSpec` and `PyCellNewSpec` are statements about any function; the end of the file refutes them for wrong ones.
-/

namespace PyLean.Bytecode.CellObj

open PyLean

abbrev Heap (α : Type) := Nat → Option (Option α)

/-- `PyObject_GC_New`: `none` is `NULL` with a `MemoryError`. That an address is not in use is what an allocator is for. -/
structure Alloc (α : Type) where
  pick : Heap α → Option Nat
  fresh : ∀ h a, pick h = some a → h a = none

def Heap.set {α : Type} (h : Heap α) (a : Nat) (c : Option α) : Heap α := fun x => if x = a then some c else h x

/-- `PyErr_NoMemory`. -/
def noMemory : PyExc := .named "MemoryError" ""

/-- `PyCell_New`, Objects/cellobject.c:11-22; `obj = none` is `NULL`. -/
def pyCellNew {α : Type} (w : Alloc α) (obj : Option α) (h : Heap α) : Py Nat × Heap α :=
  match w.pick h with
  | none => (.error noMemory, h)
  | some op => (.ok op, h.set op obj)

/-- `_PyArg_NoKeywords`, Python/getargs.c:2943-2959, for `NULL` (`none`) or an exact dict of this size. -/
def noKeywords (funcname : String) (kwargs : Option Nat) : Py Unit :=
  match kwargs with
  | none => .ok ()
  | some n => if n = 0 then .ok () else .error (.typeError s!"{funcname}() takes no keyword arguments")

/-- `PyArg_UnpackTuple(args, name, 0, 1, &obj)`, Python/getargs.c:2898-2917, with the texts of `_PyArg_CheckPositional`
(:2835-2877). -/
def unpackUpTo1 {α : Type} (name : String) (args : List α) : Py (Option α) :=
  if args.length > 1 then .error (.typeError s!"{name} expected at most 1 argument, got {args.length}")
  else .ok args.head?

/-- `cell_new`, Objects/cellobject.c:37-53. `type` is not used. -/
def cellNew {α : Type} (w : Alloc α) (args : List α) (kwargs : Option Nat) (h : Heap α) : Py Nat × Heap α :=
  match noKeywords "cell" kwargs with
  | .error e => (.error e, h)
  | .ok () =>
    match unpackUpTo1 "cell" args with
    | .error e => (.error e, h)
    | .ok obj => pyCellNew w obj h

/-! ### The statements -/

abbrev PyCellNewFn := ∀ {α : Type}, Alloc α → Option α → Heap α → Py Nat × Heap α

/-- With no memory, a `MemoryError` and nothing changed. Otherwise a cell at the address the allocator gave, where there was no cell
before, which holds `obj`, `NULL` included; every other cell is as it was. -/
def PyCellNewSpec (F : PyCellNewFn) : Prop :=
  ∀ (α : Type) (w : Alloc α) (obj : Option α) (h : Heap α),
    (w.pick h = none → F w obj h = (.error (.named "MemoryError" ""), h)) ∧
    (∀ a, w.pick h = some a → ∃ h', F w obj h = (.ok a, h') ∧ h a = none ∧ h' a = some obj ∧ ∀ x, x ≠ a → h' x = h x)

/-- So two calls give two cells, and a write to one is not seen in the other. -/
def PyCellNewTwice (F : PyCellNewFn) : Prop :=
  ∀ (α : Type) (w : Alloc α) (x y : Option α) (h h1 h2 : Heap α) (a b : Nat),
    F w x h = (.ok a, h1) → F w y h1 = (.ok b, h2) → a ≠ b ∧ h2 a = some x ∧ h2 b = some y ∧ ∀ v, h2.set b v a = some x

def PyCellNewAny : Prop := PyCellNewSpec @pyCellNew ∧ PyCellNewTwice @pyCellNew

abbrev CellNewFn := ∀ {α : Type}, Alloc α → List α → Option Nat → Heap α → Py Nat × Heap α

/-- `cell(*args, **kwargs)`: keywords are refused first, then more than one argument, and nothing is made; otherwise the result is
that of `PyCell_New` on the argument, or on `NULL` when there is none. -/
def CellNewSpec (F : CellNewFn) : Prop :=
  ∀ (α : Type) (w : Alloc α) (args : List α) (kwargs : Option Nat) (h : Heap α),
    (∀ n, kwargs = some n → n ≠ 0 → F w args kwargs h = (.error (.typeError "cell() takes no keyword arguments"), h)) ∧
    ((kwargs = none ∨ kwargs = some 0) →
      (2 ≤ args.length → F w args kwargs h = (.error (.typeError ("cell expected at most 1 argument, got " ++ toString args.length)), h)) ∧
      (args = [] → F w args kwargs h = pyCellNew w none h) ∧
      (∀ x, args = [x] → F w args kwargs h = pyCellNew w (some x) h))

def CellNewAny : Prop := CellNewSpec @cellNew

theorem pyCellNewAny_proven : PyCellNewAny := by
  refine ⟨fun α w obj h => ⟨fun e => ?_, fun a e => ⟨h.set a obj, ?_, w.fresh h a e, ?_, fun x hx => ?_⟩⟩, ?_⟩
  · simp only [pyCellNew, e, noMemory]
  · simp only [pyCellNew, e]
  · simp [Heap.set]
  · simp [Heap.set, hx]
  · intro α w x y h h1 h2 a b e1 e2
    unfold pyCellNew at e1 e2
    split at e1
    · simp at e1
    · split at e2
      · simp at e2
      · rename_i b' hb
        simp only [Prod.mk.injEq, Except.ok.injEq] at e1 e2
        rw [← e1.2] at hb e2
        have hne := w.fresh _ _ hb
        have : a ≠ b := by rw [← e1.1, ← e2.1]; rintro rfl; simp [Heap.set] at hne
        rw [← e2.2, ← e2.1, e1.1]
        rw [← e2.1] at this
        refine ⟨this, ?_, ?_, fun v => ?_⟩ <;> simp [Heap.set, this]

theorem cellNewAny_proven : CellNewAny := by
  intro α w args kwargs h
  refine ⟨fun n e hn => ?_, fun hk => ?_⟩
  · subst e
    simp only [cellNew, noKeywords, if_neg hn]
    rfl
  · have : noKeywords "cell" kwargs = .ok () := by rcases hk with rfl | rfl <;> rfl
    simp only [cellNew, this]
    refine ⟨fun hl => ?_, fun e => ?_, fun x e => ?_⟩
    · have : args.length > 1 := hl
      simp only [unpackUpTo1, if_pos this]
      rfl
    · subst e; rfl
    · subst e; rfl

theorem pyCellNew_unique {F : PyCellNewFn} (hF : PyCellNewSpec F) {α : Type} (w : Alloc α) (obj : Option α) (h : Heap α) :
    F w obj h = pyCellNew w obj h := by
  cases e : w.pick h with
  | none => refine ((hF α w obj h).1 e).trans ?_; simp only [pyCellNew, e, noMemory]
  | some a =>
    obtain ⟨h', e1, _, e2, e3⟩ := (hF α w obj h).2 a e
    have : h' = h.set a obj := by
      funext x
      by_cases hx : x = a
      · subst hx; simp [Heap.set, e2]
      · simp [Heap.set, hx, e3 x hx]
    refine e1.trans ?_
    simp only [pyCellNew, e, this]

theorem cellNew_unique {F : CellNewFn} (hF : CellNewSpec F) {α : Type} (w : Alloc α) (args : List α) (kwargs : Option Nat) (h : Heap α) :
    F w args kwargs h = cellNew w args kwargs h := by
  have f := hF α w args kwargs h
  have g := cellNewAny_proven α w args kwargs h
  have key : kwargs = none ∨ kwargs = some 0 → F w args kwargs h = cellNew w args kwargs h := by
    intro hk
    have f := f.2 hk
    have g := g.2 hk
    match args, f, g with
    | [], f, g => exact (f.2.1 rfl).trans (g.2.1 rfl).symm
    | [x], f, g => exact (f.2.2 x rfl).trans (g.2.2 x rfl).symm
    | a :: b :: r, f, g => exact (f.1 (by simp)).trans (g.1 (by simp)).symm
  match kwargs, f, g, key with
  | none, _, _, key => exact key (.inl rfl)
  | some 0, _, _, key => exact key (.inr rfl)
  | some (n + 1), f, g, _ => exact (f.1 (n + 1) rfl (by omega)).trans (g.1 (n + 1) rfl (by omega)).symm

/-! ### Wrong functions -/

namespace Wrong

/-- One cell for every call, at address 0. -/
def shared : PyCellNewFn := fun _ obj h => (.ok 0, h.set 0 obj)
/-- `NULL` is not stored: there is no cell. -/
def nullLost : PyCellNewFn := fun w obj h =>
  match obj with | none => (.ok ((w.pick h).getD 0), h) | obj => pyCellNew w obj h
/-- The value is not kept. -/
def alwaysEmpty : PyCellNewFn := fun w _ h => pyCellNew w none h
/-- No memory gives a cell nonetheless. -/
def noError : PyCellNewFn := fun w obj h => match w.pick h with | none => (.ok 0, h) | _ => pyCellNew w obj h

/-- The count is looked at before the keywords. -/
def countFirst : CellNewFn := fun w args kwargs h =>
  if args.length > 1 then cellNew w args none h else cellNew w args kwargs h
/-- Any exception. -/
def anyError : CellNewFn := fun w args kwargs h =>
  match cellNew w args kwargs h with | (.error _, h) => (.error (.valueError ""), h) | r => r
/-- More arguments are ignored. -/
def firstOnly : CellNewFn := fun w args kwargs h => cellNew w (args.take 1) kwargs h
/-- `cell()` holds the empty tuple of its arguments: `cell()` is refused. -/
def needsOne : CellNewFn := fun w args kwargs h =>
  if args.isEmpty then (.error (.typeError "cell expected 1 argument, got 0"), h) else cellNew w args kwargs h
/-- An empty dict of keywords is refused like any other. -/
def emptyKw : CellNewFn := fun w args kwargs h =>
  if kwargs = some 0 then (.error (.typeError "cell() takes no keyword arguments"), h) else cellNew w args kwargs h

/-- The first two addresses, while they are free. -/
def two : Alloc Nat where
  pick h := if h 1 = none then some 1 else if h 2 = none then some 2 else none
  fresh h a e := by
    split at e
    · rename_i h1; simp only [Option.some.injEq] at e; subst e; exact h1
    · split at e
      · rename_i h2; simp only [Option.some.injEq] at e; subst e; exact h2
      · cases e

def e0 : Heap Nat := fun _ => none
def full : Alloc Nat := ⟨fun _ => none, fun _ _ e => nomatch e⟩

/-- The outcome, and what is at address 1. -/
def seen (r : Py Nat × Heap Nat) : Py Nat × Option (Option Nat) := (r.1, r.2 1)

theorem not_shared : ¬ PyCellNewSpec @shared := fun h => by
  have := congrArg seen (pyCellNew_unique h two (some 5) e0); revert this; decide
theorem not_nullLost : ¬ PyCellNewSpec @nullLost := fun h => by
  have := congrArg seen (pyCellNew_unique h two none e0); revert this; decide
theorem not_alwaysEmpty : ¬ PyCellNewSpec @alwaysEmpty := fun h => by
  have := congrArg seen (pyCellNew_unique h two (some 5) e0); revert this; decide
theorem not_noError : ¬ PyCellNewSpec @noError := fun h => by
  have := congrArg seen (pyCellNew_unique h full (some 5) e0); revert this; decide

theorem not_countFirst : ¬ CellNewSpec @countFirst := fun h => by
  have := congrArg seen (cellNew_unique h two [5, 6] (some 1) e0); revert this; decide
theorem not_anyError : ¬ CellNewSpec @anyError := fun h => by
  have := congrArg seen (cellNew_unique h two [5, 6] none e0); revert this; decide
theorem not_firstOnly : ¬ CellNewSpec @firstOnly := fun h => by
  have := congrArg seen (cellNew_unique h two [5, 6] none e0); revert this; decide
theorem not_needsOne : ¬ CellNewSpec @needsOne := fun h => by
  have := congrArg seen (cellNew_unique h two [] none e0); revert this; decide
theorem not_emptyKw : ¬ CellNewSpec @emptyKw := fun h => by
  have := congrArg seen (cellNew_unique h two [5] (some 0) e0); revert this; decide

end Wrong

end PyLean.Bytecode.CellObj
