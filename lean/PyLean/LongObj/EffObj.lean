import PyLean.Core

/-!
C code that calls user code, as programs over the state that user code can see. A slot, `PyErr_WarnEx` or an allocation is
any function of the state: it can raise any exception, change anything, and answer differently the next time. Exceptions
are of any type `ε`, objects of any type `α`.

`Then (step) R k` is how the specifications follow an outcome `R`: an exception of the step is `R`, with the state the step
left, and after a value the rest `k` holds.
-/

namespace PyLean.EffObj

open PyLean

/-- A step of C code: a value or an exception, and the state it leaves in both cases. -/
def SM (σ ε α : Type) := σ → Except ε α × σ

section
variable {σ ε α β γ : Type}

instance : Monad (SM σ ε) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s => match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s

def raise (e : ε) : SM σ ε α := fun s => (.error e, s)

/-- An allocation: it changes nothing and can fail. -/
def alloc (oom : σ → Option ε) : SM σ ε Unit := fun s => match oom s with
  | some e => (.error e, s)
  | none => (.ok (), s)

theorem pure_run (a : α) (s : σ) : (pure a : SM σ ε α) s = (.ok a, s) := rfl
theorem raise_run (e : ε) (s : σ) : (raise e : SM σ ε α) s = (.error e, s) := rfl
theorem bind_run (m : SM σ ε α) (f : α → SM σ ε β) (s : σ) : (m >>= f) s = match m s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => f a s := rfl
theorem bind_assoc' (m : SM σ ε α) (f : α → SM σ ε β) (g : β → SM σ ε γ) : (m >>= f) >>= g = m >>= fun a => f a >>= g := by
  funext s; simp only [bind_run]; rcases m s with ⟨_ | _, _⟩ <;> rfl
theorem pure_bind' (a : α) (f : α → SM σ ε β) : (pure a : SM σ ε α) >>= f = f a := rfl
theorem raise_bind (e : ε) (f : α → SM σ ε β) : (raise e : SM σ ε α) >>= f = raise e := rfl
theorem ite_bind (c : Prop) [Decidable c] (a b : SM σ ε α) (f : α → SM σ ε β) :
    (if c then a else b) >>= f = if c then a >>= f else b >>= f := by split <;> rfl

def Then (r : Except ε α × σ) (R : Except ε β × σ) (k : α → σ → Prop) : Prop :=
  (∀ e s, r = (.error e, s) → R = (.error e, s)) ∧ ∀ a s, r = (.ok a, s) → k a s

theorem then_step {m : SM σ ε α} {f : α → SM σ ε β} {s : σ} {R : Except ε β × σ} {k : α → σ → Prop}
    (hR : R = (m >>= f) s) (h : ∀ a s', R = f a s' → k a s') : Then (m s) R k := by
  subst hR
  refine ⟨fun e s' he => ?_, fun a s' ha => h a s' ?_⟩ <;> rw [bind_run, ‹m s = _›]

theorem then_det {r : Except ε α × σ} {R R' : Except ε β × σ} {k k' : α → σ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hm : r with ⟨e | a, s⟩
  · rw [h.1 e s hm, h'.1 e s hm]
  · exact hk a s (h.2 a s hm) (h'.2 a s hm)

end

/-- At most `n` bytes of UTF-8 and no part of a character, as `PyUnicode_FromFormat` cuts `%.<n>s`. -/
def cut : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cut (n - c.utf8Size) cs else []

/-- `%.200s`. -/
def cut200 (s : String) : String := String.ofList (cut 200 s.toList)

/-- What the C code asks of objects and of the interpreter. -/
structure ObjWorld (σ α ε : Type) where
  /-- `PyErr_SetString`: a new exception of the class with the message. -/
  new : String → String → ε
  /-- `Py_TYPE(o)->tp_name`, and the `%T` of a format. -/
  tpName : α → String
  fqName : α → String
  /-- The value of an `int`, an instance of a subclass included (`PyLong_Check`), and `PyLong_CheckExact`. -/
  longVal : α → Option Int
  exactInt : α → Bool
  /-- `Py_TYPE(o)->tp_as_number->nb_index`, if there is one. -/
  indexSlot : α → Option (SM σ ε α)
  /-- `PyErr_WarnEx(category, text, stack_level)`: what the filters and `warnings.showwarning` do, an exception included. -/
  warn : String → String → Int → SM σ ε Unit
  /-- The `MemoryError` when `_PyLong_Copy` fails. -/
  copyOom : σ → Option ε

section
variable {σ α ε β : Type}

/-- `_PyNumber_Index(item)`, Objects/abstract.c:1409-1449: the object and its value. -/
def numberIndexO (W : ObjWorld σ α ε) (item : α) : SM σ ε (α × Int) :=
  match W.longVal item with
  | some i => pure (item, i)
  | none =>
    match W.indexSlot item with
    | none => raise (W.new "TypeError" s!"'{cut200 (W.tpName item)}' object cannot be interpreted as an integer")
    | some f => do
      let r ← f
      match W.longVal r with
      | none => raise (W.new "TypeError" s!"{W.fqName item}.__index__() must return an int, not {W.fqName r}")
      | some i =>
        if W.exactInt r then pure (r, i)
        else do
          W.warn "DeprecationWarning" (s!"{W.fqName item}.__index__() must return an int, not {W.fqName r}.  " ++
            "The ability to return an instance of a strict subclass of int " ++
            "is deprecated, and may be removed in a future version of Python.") 1
          pure (r, i)

/-- `PyNumber_Index(item)`, Objects/abstract.c:1455-1463: an exact int, here its value. -/
def numberIndex (W : ObjWorld σ α ε) (item : α) : SM σ ε Int := do
  let (r, i) ← numberIndexO W item
  if W.exactInt r then pure i
  else do
    alloc W.copyOom
    pure i

/-- `o` as an index: an int as it is, without running anything; another object by its `__index__`, called once, whose
result must be an int, with a `DeprecationWarning` for an instance of a strict subclass; and a `TypeError` for an object
without one. -/
def IndexOThen (W : ObjWorld σ α ε) (o : α) (s : σ) (R : Except ε β × σ) (k : α → Int → σ → Prop) : Prop :=
  (∀ i, W.longVal o = some i → k o i s) ∧
  (W.longVal o = none →
    (W.indexSlot o = none →
      R = (.error (W.new "TypeError" ("'" ++ cut200 (W.tpName o) ++ "' object cannot be interpreted as an integer")), s)) ∧
    ∀ f, W.indexSlot o = some f → Then (f s) R fun r s =>
      (W.longVal r = none →
        R = (.error (W.new "TypeError" (W.fqName o ++ ".__index__() must return an int, not " ++ W.fqName r)), s)) ∧
      ∀ i, W.longVal r = some i →
        (W.exactInt r = true → k r i s) ∧
        (W.exactInt r = false →
          Then (W.warn "DeprecationWarning" (W.fqName o ++ ".__index__() must return an int, not " ++ W.fqName r ++
            ".  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python.")
            1 s) R fun _ s => k r i s))

/-- The same, and an instance of a subclass of `int` is copied to an exact int, which can fail. -/
def IndexThen (W : ObjWorld σ α ε) (o : α) (s : σ) (R : Except ε β × σ) (k : Int → σ → Prop) : Prop :=
  IndexOThen W o s R fun r i s =>
    (W.exactInt r = true → k i s) ∧
    (W.exactInt r = false → (∀ e, W.copyOom s = some e → R = (.error e, s)) ∧ (W.copyOom s = none → k i s))

theorem indexO_step {W : ObjWorld σ α ε} {o : α} {f : α × Int → SM σ ε β} {s : σ} {R : Except ε β × σ}
    {k : α → Int → σ → Prop} (hR : R = (numberIndexO W o >>= f) s) (h : ∀ r i s', R = f (r, i) s' → k r i s') :
    IndexOThen W o s R k := by
  refine ⟨fun i hi => h _ _ _ ?_, fun hi => ⟨fun hx => ?_, fun g hg => ?_⟩⟩
  · rw [hR]; simp only [numberIndexO, hi]; rfl
  · rw [hR]; simp only [numberIndexO, hi, hx, raise_bind, raise_run]
    simp [toString, String.append_assoc]
  · simp only [numberIndexO, hi, hg, bind_assoc'] at hR
    refine then_step hR fun r s hR => ⟨fun hr => ?_, fun i hr => ⟨fun hx => h _ _ _ ?_, fun hx => ?_⟩⟩
    · rw [hR]; simp only [hr, raise_bind, raise_run]
      simp [toString, String.append_assoc]
    · rw [hR]; simp only [hr, hx, ite_true]; rfl
    · simp only [hr, hx, Bool.false_eq_true, ite_false, bind_assoc', pure_bind'] at hR
      have e : ∀ a b : String, (s!"{a}.__index__() must return an int, not {b}.  " ++
            "The ability to return an instance of a strict subclass of int " ++
            "is deprecated, and may be removed in a future version of Python.") =
          a ++ ".__index__() must return an int, not " ++ b ++
            ".  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python." := by
        intro a b
        rw [← String.toList_inj]; simp [toString]
      rw [e] at hR
      exact then_step hR fun _ s hR => h _ _ _ hR

theorem indexO_det {W : ObjWorld σ α ε} {o : α} {s : σ} {R R' : Except ε β × σ} {k k' : α → Int → σ → Prop}
    (h : IndexOThen W o s R k) (h' : IndexOThen W o s R' k') (hk : ∀ r i s, k r i s → k' r i s → R = R') : R = R' := by
  cases hi : W.longVal o with
  | some i => exact hk _ _ _ (h.1 i hi) (h'.1 i hi)
  | none =>
    cases hg : W.indexSlot o with
    | none => rw [(h.2 hi).1 hg, (h'.2 hi).1 hg]
    | some g =>
      refine then_det ((h.2 hi).2 g hg) ((h'.2 hi).2 g hg) fun r s a b => ?_
      cases hr : W.longVal r with
      | none => rw [a.1 hr, b.1 hr]
      | some i =>
        cases hx : W.exactInt r with
        | true => exact hk _ _ _ ((a.2 i hr).1 hx) ((b.2 i hr).1 hx)
        | false => exact then_det ((a.2 i hr).2 hx) ((b.2 i hr).2 hx) fun _ s a b => hk _ _ _ a b

theorem index_step {W : ObjWorld σ α ε} {o : α} {f : Int → SM σ ε β} {s : σ} {R : Except ε β × σ}
    {k : Int → σ → Prop} (hR : R = (numberIndex W o >>= f) s) (h : ∀ i s', R = f i s' → k i s') : IndexThen W o s R k := by
  simp only [numberIndex, bind_assoc'] at hR
  refine indexO_step hR fun r i s hR => ⟨fun hx => h _ _ ?_, fun hx => ⟨fun e he => ?_, fun he => h _ _ ?_⟩⟩
  · rw [hR]; simp only [hx, ite_true]; rfl
  · rw [hR]; simp only [hx, Bool.false_eq_true, ite_false, bind_run, alloc, he]
  · rw [hR]; simp only [hx, Bool.false_eq_true, ite_false, bind_run, alloc, he, pure_run]

theorem index_det {W : ObjWorld σ α ε} {o : α} {s : σ} {R R' : Except ε β × σ} {k k' : Int → σ → Prop}
    (h : IndexThen W o s R k) (h' : IndexThen W o s R' k') (hk : ∀ i s, k i s → k' i s → R = R') : R = R' := by
  refine indexO_det h h' fun r i s a b => ?_
  cases hx : W.exactInt r with
  | true => exact hk _ _ (a.1 hx) (b.1 hx)
  | false =>
    cases he : W.copyOom s with
    | some e => rw [(a.2 hx).1 e he, (b.2 hx).1 e he]
    | none => exact hk _ _ ((a.2 hx).2 he) ((b.2 hx).2 he)

end

end PyLean.EffObj
