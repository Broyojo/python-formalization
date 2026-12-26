import PyLean.TypeObj.ObjProto

/-!
Two small parts of `Objects/object.c` (3.15.2) with a visible result: `PyUnstable_IsImmortal`
(`sys._is_immortal`, Python/sysmodule.c:1050-1053) and the pair `PyRefTracer_SetTracer`,
`PyRefTracer_GetTracer`. Scope: a 64-bit build with the GIL.
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

/-! ## Immortal objects -/

/-- `op->ob_refcnt`, the low 32 bits of the first word of an object, as a `uint32_t`; `ob_overflow`
and `ob_flags` are above it (Include/object.h:127-146). -/
def obRefcnt (word : Int) : Int := word % 2 ^ 32

/-- `_Py_CAST(int32_t, x)`. -/
def castInt32 (x : Int) : Int := (x + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- `PyUnstable_IsImmortal`, Objects/object.c:3489-3495, with `_Py_IsImmortal`
(Include/refcount.h:126-136), on the first word of the object. -/
def pyIsImmortal (word : Int) : Bool := castInt32 (obRefcnt word) < 0

/-- `_Py_IMMORTAL_INITIAL_REFCNT`, Include/refcount.h:47. -/
def immortalInitial : Int := 3 * 2 ^ 30

/-- Storing `n` in `op->ob_refcnt` leaves the upper half of the word. -/
def setRefcnt (word n : Int) : Int := word - obRefcnt word + n

/-- `Py_INCREF`, Include/refcount.h:285-292. -/
def incref (word : Int) : Int :=
  if obRefcnt word ≥ immortalInitial then word else setRefcnt word (obRefcnt word + 1)

/-- `Py_DECREF`, Include/refcount.h:414-427, of an object that is not freed by it. -/
def decref (word : Int) : Int :=
  if pyIsImmortal word then word else setRefcnt word (obRefcnt word - 1)

inductive RefOp where
  | inc
  | dec

def RefOp.run (word : Int) : RefOp → Int
  | .inc => incref word
  | .dec => decref word

/-- `PyUnstable_IsImmortal(op)` for every value of the word that holds the reference count: true
exactly when the 32-bit count is at least 2^31 (`_Py_IMMORTAL_MINIMUM_REFCNT`), whatever the
overflow and flag bits above it are. An object that is immortal stays so under every sequence of
`Py_INCREF` and `Py_DECREF`; an object with a count of `c < 2^31` becomes immortal after exactly
`2^31 - c` more references. -/
def IsImmortalSpec (F : Int → Bool) : Prop :=
  (∀ hi c : Int, 0 ≤ c → c < 2 ^ 32 → (F (hi * 2 ^ 32 + c) = true ↔ 2 ^ 31 ≤ c)) ∧
  (∀ (word : Int) (ops : List RefOp), F word = true → F (ops.foldl RefOp.run word) = true) ∧
  (∀ (hi c : Int) (k : Nat), 0 ≤ c → c < 2 ^ 31 → c + k ≤ 2 ^ 31 →
    (F ((List.replicate k RefOp.inc).foldl RefOp.run (hi * 2 ^ 32 + c)) = true ↔ c + k = 2 ^ 31))

def IsImmortalAny : Prop := IsImmortalSpec pyIsImmortal

theorem incref_mod (word : Int) :
    (word % 2 ^ 32 ≥ 3 * 2 ^ 30 → incref word = word) ∧
    (word % 2 ^ 32 < 3 * 2 ^ 30 → incref word = word + 1) := by
  constructor <;> intro h
  · exact ite_eq_left h
  · have : incref word = word - word % 2 ^ 32 + (word % 2 ^ 32 + 1) := ite_eq_right (Int.not_le.mpr h)
    omega

theorem pyIsImmortal_iff (word : Int) : pyIsImmortal word = true ↔ 2 ^ 31 ≤ word % 2 ^ 32 := by
  unfold pyIsImmortal castInt32 obRefcnt
  rw [decide_eq_true_iff]
  omega

theorem isImmortal_run (word : Int) (o : RefOp) (h : pyIsImmortal word = true) :
    pyIsImmortal (o.run word) = true := by
  cases o with
  | inc =>
    rw [pyIsImmortal_iff] at h ⊢
    simp only [RefOp.run]
    by_cases c : word % 2 ^ 32 ≥ 3 * 2 ^ 30
    · rw [(incref_mod word).1 c]; exact h
    · rw [(incref_mod word).2 (by omega)]; omega
  | dec => simp only [RefOp.run, decref, h, ite_true]

theorem isImmortalAny_proven : IsImmortalAny := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi c h0 h1; rw [pyIsImmortal_iff]; omega
  · intro word ops h
    induction ops generalizing word with
    | nil => exact h
    | cons o ops ih => exact ih _ (isImmortal_run word o h)
  · intro hi c k h0 h1 h2
    have : ∀ (k : Nat) (c : Int), 0 ≤ c → c < 2 ^ 31 → c + k ≤ 2 ^ 31 →
        (List.replicate k RefOp.inc).foldl RefOp.run (hi * 2 ^ 32 + c) = hi * 2 ^ 32 + (c + k) := by
      intro k
      induction k with
      | zero => intro c _ _ _; simp
      | succ k ih =>
        intro c h0 h1 h2
        have e : RefOp.run (hi * 2 ^ 32 + c) .inc = hi * 2 ^ 32 + (c + 1) := by
          simp only [RefOp.run]
          rw [(incref_mod _).2 (by omega)]; omega
        rw [List.replicate_succ, List.foldl_cons, e]
        by_cases h3 : c + 1 < 2 ^ 31
        · rw [ih (c + 1) (by omega) h3 (by omega)]; omega
        · have : k = 0 := by omega
          subst this; simp
    rw [this k c h0 h1 h2, pyIsImmortal_iff]
    omega

theorem isImmortal_unique {F : Int → Bool} (h : IsImmortalSpec F) (word : Int) : F word = pyIsImmortal word := by
  have e : word / 2 ^ 32 * 2 ^ 32 + word % 2 ^ 32 = word := by omega
  have a := h.1 (word / 2 ^ 32) (word % 2 ^ 32) (by omega) (by omega)
  rw [e, ← pyIsImmortal_iff] at a
  exact Bool.eq_iff_iff.mpr a

/-! ## The reference tracer -/

/-- The interpreter as the tracer sees it: `_PyRuntime.ref_tracer` (a function pointer or `NULL`,
and a data pointer) and everything else. -/
structure TState (σ : Type) where
  func : Option Nat
  data : Int
  rest : σ
  deriving Repr, DecidableEq

/-- `PyRefTracer_TRACKER_REMOVED`, Include/cpython/object.h:490. -/
def trackerRemoved : Nat := 2

section
variable {σ α : Type}

/-- `PyRefTracer_SetTracer`, Objects/object.c:3412-3427. `call f event data` runs the tracer
function `f` on a `NULL` object; it may do anything, and `some x` is an exception that is set
afterwards (`PyErr_Occurred`; none is set before, as for every call into Python). The first
result is the return value. -/
def setTracer (call : Nat → Nat → Int → TState σ → TState σ × Option (Exn α))
    (s : TState σ) (tracer : Option Nat) (data : Int) : Int × Option (Exn α) × TState σ :=
  match s.func with
  | some f =>
    match call f trackerRemoved s.data s with
    | (s, some x) => (-1, some x, s)
    | (s, none) => (0, none, { s with func := tracer, data := data })
  | none => (0, none, { s with func := tracer, data := data })

/-- `PyRefTracer_GetTracer`, Objects/object.c:3429-3435: the function, and what is stored through
the argument (`wants`: it is not `NULL`). -/
def getTracer (s : TState σ) (wants : Bool) : Option Nat × Option Int :=
  (s.func, if wants then some s.data else none)

end

/-- `PyRefTracer_SetTracer(tracer, data)` and `PyRefTracer_GetTracer(&data)`. `Get` returns the
installed function and stores its data, or stores nothing through a `NULL` pointer. `Set` calls
the function installed before, if any, once, with the event "tracker removed" and its own data;
when that leaves an exception, `Set` returns -1 and installs nothing; else it returns 0 and `Get`
then gives the new function and data (`NULL` removes the tracer), whatever the old function did,
and nothing else changes. -/
def TracerSpec
    (set : ∀ {σ α : Type}, (Nat → Nat → Int → TState σ → TState σ × Option (Exn α)) → TState σ →
      Option Nat → Int → Int × Option (Exn α) × TState σ)
    (get : ∀ {σ : Type}, TState σ → Bool → Option Nat × Option Int) : Prop :=
  (∀ (σ : Type) (f : Option Nat) (d : Int) (r : σ),
    get ⟨f, d, r⟩ true = (f, some d) ∧ get ⟨f, d, r⟩ false = (f, none)) ∧
  ∀ (σ α : Type) (call : Nat → Nat → Int → TState σ → TState σ × Option (Exn α)) (s : TState σ)
    (tracer : Option Nat) (data : Int),
    (s.func = none → set call s tracer data = (0, none, ⟨tracer, data, s.rest⟩)) ∧
    (∀ f, s.func = some f →
      (∀ s1 x, call f 2 s.data s = (s1, some x) → set call s tracer data = (-1, some x, s1)) ∧
      (∀ s1, call f 2 s.data s = (s1, none) → set call s tracer data = (0, none, ⟨tracer, data, s1.rest⟩)))

def TracerPair : Prop := TracerSpec setTracer getTracer

theorem tracerPair_proven : TracerPair := by
  refine ⟨fun σ f d r => ⟨rfl, rfl⟩, fun σ α call s tracer data => ⟨fun h => ?_, fun f h => ⟨fun s1 x h1 => ?_, fun s1 h1 => ?_⟩⟩⟩
  · simp [setTracer, h]
  · simp [setTracer, h, trackerRemoved, h1]
  · simp [setTracer, h, trackerRemoved, h1]

/-! ## Wrong functions -/

namespace Wrong

/-- The whole 64-bit word is compared, as `ob_refcnt >= _Py_IMMORTAL_MINIMUM_REFCNT` would. -/
def immWord (word : Int) : Bool := word ≥ 2 ^ 31
/-- The initial count is taken for the minimum. -/
def immInitial (word : Int) : Bool := word % 2 ^ 32 ≥ immortalInitial
/-- The flag bits are asked (`_Py_IsStaticImmortal`). -/
def immFlags (word : Int) : Bool := word / 2 ^ 48 % 8 ≥ 4

theorem not_immWord : ¬ IsImmortalSpec immWord := fun h => by
  have := (h.1 1 5 (by decide) (by decide)).1 (by decide); revert this; decide
theorem not_immInitial : ¬ IsImmortalSpec immInitial := fun h => by
  have := (h.1 0 (2 ^ 31) (by decide) (by decide)).2 (by decide); revert this; decide
theorem not_immFlags : ¬ IsImmortalSpec immFlags := fun h => by
  have := (h.1 0 (2 ^ 31) (by decide) (by decide)).2 (by decide); revert this; decide

section
variable {σ α : Type}

/-- The data is stored through the pointer without a check. -/
def getAlways (s : TState σ) (_ : Bool) : Option Nat × Option Int := (s.func, some s.data)
/-- The data comes only with a tracer. -/
def getIfSet (s : TState σ) (wants : Bool) : Option Nat × Option Int :=
  (s.func, if wants && s.func.isSome then some s.data else none)
/-- `NULL` always. -/
def getNull (_ : TState σ) (_ : Bool) : Option Nat × Option Int := (none, none)

/-- The old tracer is not told. -/
def setSilent (_ : Nat → Nat → Int → TState σ → TState σ × Option (Exn α)) (s : TState σ)
    (t : Option Nat) (d : Int) : Int × Option (Exn α) × TState σ :=
  (0, none, { s with func := t, data := d })
/-- The exception does not keep the old tracer. -/
def setAnyway (call : Nat → Nat → Int → TState σ → TState σ × Option (Exn α)) (s : TState σ)
    (t : Option Nat) (d : Int) : Int × Option (Exn α) × TState σ :=
  match setTracer call s t d with
  | (r, x, s) => (r, x, { s with func := t, data := d })
/-- The old tracer gets the new data. -/
def setNewData (call : Nat → Nat → Int → TState σ → TState σ × Option (Exn α)) (s : TState σ)
    (t : Option Nat) (d : Int) : Int × Option (Exn α) × TState σ :=
  setTracer (fun f e _ s => call f e d s) s t d
end

theorem not_getAlways : ¬ TracerSpec setTracer getAlways := fun h => by
  have := (h.1 Unit none 5 ()).2; revert this; decide
theorem not_getIfSet : ¬ TracerSpec setTracer getIfSet := fun h => by
  have := (h.1 Unit none 5 ()).1; revert this; decide
theorem not_getNull : ¬ TracerSpec setTracer getNull := fun h => by
  have := (h.1 Unit (some 1) 5 ()).1; revert this; decide

def boom' : Exn Nat := { cls := "ValueError", msg := "boom" }
def logCall (x : Option (Exn Nat)) (_ _ : Nat) (d : Int) (s : TState Int) : TState Int × Option (Exn Nat) :=
  ({ s with rest := d }, x)

theorem not_setSilent : ¬ TracerSpec setSilent getTracer := fun h => by
  have := ((h.2 Int Nat (logCall none) ⟨some 1, 5, 0⟩ none 6).2 1 rfl).2 _ rfl; revert this; decide
theorem not_setAnyway : ¬ TracerSpec setAnyway getTracer := fun h => by
  have := ((h.2 Int Nat (logCall (some boom')) ⟨some 1, 5, 0⟩ none 6).2 1 rfl).1 _ _ rfl; revert this; decide
theorem not_setNewData : ¬ TracerSpec setNewData getTracer := fun h => by
  have := ((h.2 Int Nat (logCall none) ⟨some 1, 5, 0⟩ none 6).2 1 rfl).2 _ rfl; revert this; decide

end Wrong

end PyLean.TypeObj.ObjProto
