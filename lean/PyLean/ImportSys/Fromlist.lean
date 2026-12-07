import PyLean.ImportSys.Algebra

/-! `_handle_fromlist`, `Lib/importlib/_bootstrap.py:1392-1426`. -/

namespace PyLean.ImportSys

/-- `f'{module.__name__}.{x}'`, `:1411`. -/
def fromName (h : Heap) (m : Nat) (s : String) : String := (h.mod m).name.fmt ++ "." ++ s

/-- The rule of `:1414-1424`: a `ModuleNotFoundError` whose `name` is the submodule asked for is
ignored, unless `sys.modules` now holds `None` for it. -/
def Swallowed (e : Exc) (fn : String) (h : Heap) : Prop :=
  e.cls = "ModuleNotFoundError" ∧ e.name = some fn ∧ h.get? fn ≠ some none

instance (e : Exc) (fn : String) (h : Heap) : Decidable (Swallowed e fn h) := by
  unfold Swallowed; infer_instance

theorem fromlistLoop_has (imp : ImportFn) (m : Nat) (rc : Bool) (star : M Unit) (s : String)
    (xs : List Val) (h : Heap) (hs : s ≠ "*") (hh : (h.mod m).has s = true) :
    fromlistLoop imp m rc star (.str s :: xs) h = fromlistLoop imp m rc star xs h := by
  have hs' : (s == "*") = false := by simpa using hs
  simp only [fromlistLoop, hs', Bool.false_eq_true, if_false]
  rw [getH_bind]; simp [hh]

theorem fromlistLoop_imp (imp : ImportFn) (m : Nat) (rc : Bool) (star : M Unit) (s : String)
    (xs : List Val) (h h1 : Heap) (w1 : List Warn) (v : Except Exc (Option Nat)) (hs : s ≠ "*")
    (hh : (h.mod m).has s = false) (hr : imp (fromName h m s) h = ⟨h1, w1, v⟩) :
    fromlistLoop imp m rc star (.str s :: xs) h =
      (match v with
       | .ok _ => ⟨(fromlistLoop imp m rc star xs h1).heap, w1 ++ (fromlistLoop imp m rc star xs h1).warns,
                  (fromlistLoop imp m rc star xs h1).val⟩
       | .error e =>
         if Swallowed e (fromName h m s) h1 then
           ⟨(fromlistLoop imp m rc star xs h1).heap, w1 ++ (fromlistLoop imp m rc star xs h1).warns,
            (fromlistLoop imp m rc star xs h1).val⟩
         else ⟨h1, w1, .error e⟩) := by
  have hs' : (s == "*") = false := by simpa using hs
  simp only [fromlistLoop, hs', Bool.false_eq_true, if_false]
  rw [getH_bind]
  simp only [hh, Bool.not_false, if_true]
  rw [getH_bind, bind_apply]
  simp only [fromName] at hr
  cases v with
  | ok a => simp [catchM, discard_apply, hr]
  | error e =>
    simp only [catchM, discard_apply, hr]
    rw [getH_bind]
    by_cases hsw : Swallowed e (fromName h m s) h1
    · have hsw' := hsw
      simp only [Swallowed, fromName] at hsw'
      obtain ⟨h1', h2', h3'⟩ := hsw'
      simp [h1', h2', h3', hsw]
    · rw [if_neg hsw]
      simp only [Swallowed, fromName] at hsw
      by_cases c1 : e.cls = "ModuleNotFoundError"
      · by_cases c2 : e.name = some ((h.mod m).name.fmt ++ "." ++ s)
        · have c3 : h1.get? ((h.mod m).name.fmt ++ "." ++ s) = some none :=
            Classical.byContradiction fun hc => hsw ⟨c1, c2, hc⟩
          simp [c1, c2, c3]
        · simp [c2]
      · simp [c1]

theorem handleFromlist_eq (imp : ImportFn) (m : Nat) (fl : List Val) (rc : Bool) :
    handleFromlist imp m fl rc =
      ((if rc then fromlistLoop imp m true (pure ()) fl
        else fromlistLoop imp m false (do
          match ((← getH).mod m).all with
          | some all => fromlistLoop imp m true (pure ()) all
          | none => pure ()) fl) >>= fun _ => pure m) := by
  cases rc <;> rfl

/-- `_handle_fromlist(module, fromlist, import_, recursive=rc)`, `_bootstrap.py:1392-1426`, item
by item, for any fallible `import_` callback: it returns `module` itself; a str item the module
already has is passed over without importing; a missing one is imported as the submodule
`f'{module.__name__}.{x}'`, and an exception from that import propagates, except the
`ModuleNotFoundError` for exactly that submodule while `sys.modules` holds no `None` for it, which
is ignored; a non-str item raises `TypeError` naming the `from list` (or `NAME.__all__` when
recursive) before anything else happens; `'*'` imports the names of `__all__` (recursively) when
the module has one and `recursive` is false, and is otherwise passed over. -/
def HandleFromlistImports : Prop :=
  ∀ (imp : ImportFn) (m : Nat) (h : Heap),
    (∀ rc, handleFromlist imp m [] rc h = ⟨h, [], .ok m⟩) ∧
    (∀ rc s xs, s ≠ "*" → (h.mod m).has s = true →
      handleFromlist imp m (.str s :: xs) rc h = handleFromlist imp m xs rc h) ∧
    (∀ rc s xs (r : Res (Option Nat)), s ≠ "*" → (h.mod m).has s = false →
      imp (fromName h m s) h = r →
      (∀ a, r.val = .ok a →
        handleFromlist imp m (.str s :: xs) rc h =
          ⟨(handleFromlist imp m xs rc r.heap).heap,
           r.warns ++ (handleFromlist imp m xs rc r.heap).warns,
           (handleFromlist imp m xs rc r.heap).val⟩) ∧
      (∀ e, r.val = .error e → Swallowed e (fromName h m s) r.heap →
        handleFromlist imp m (.str s :: xs) rc h =
          ⟨(handleFromlist imp m xs rc r.heap).heap,
           r.warns ++ (handleFromlist imp m xs rc r.heap).warns,
           (handleFromlist imp m xs rc r.heap).val⟩) ∧
      (∀ e, r.val = .error e → ¬ Swallowed e (fromName h m s) r.heap →
        handleFromlist imp m (.str s :: xs) rc h = ⟨r.heap, r.warns, .error e⟩)) ∧
    (∀ x xs, (∀ s, x ≠ .str s) →
      handleFromlist imp m (x :: xs) false h =
        ⟨h, [], .error (.typeError s!"Item in ``from list'' must be str, not {x.typeName}")⟩ ∧
      (∀ n, (h.mod m).name = .str n → handleFromlist imp m (x :: xs) true h =
        ⟨h, [], .error (.typeError s!"Item in {n}.__all__ must be str, not {x.typeName}")⟩)) ∧
    (∀ xs l, (h.mod m).all = some l → handleFromlist imp m (.str "*" :: xs) false h =
      (handleFromlist imp m l true >>= fun _ => handleFromlist imp m xs false) h) ∧
    (∀ xs, (h.mod m).all = none →
      handleFromlist imp m (.str "*" :: xs) false h = handleFromlist imp m xs false h) ∧
    (∀ xs, handleFromlist imp m (.str "*" :: xs) true h = handleFromlist imp m xs true h)

theorem bind_prefix {α β : Type} (x y : M α) (f : α → M β) (h h1 : Heap) (w1 : List Warn)
    (hx : x h = ⟨(y h1).heap, w1 ++ (y h1).warns, (y h1).val⟩) :
    (x >>= f) h = ⟨((y >>= f) h1).heap, w1 ++ ((y >>= f) h1).warns, ((y >>= f) h1).val⟩ := by
  rw [bind_apply, bind_apply, hx]
  rcases y h1 with ⟨H, W, V⟩
  cases V <;> simp [List.append_assoc]

theorem fromlistLoop_nonstr (imp : ImportFn) (m : Nat) (star : M Unit) (x : Val) (xs : List Val)
    (h : Heap) (hx : ∀ s, x ≠ .str s) :
    fromlistLoop imp m false star (x :: xs) h =
      ⟨h, [], .error (.typeError s!"Item in ``from list'' must be str, not {x.typeName}")⟩ ∧
    (∀ n, (h.mod m).name = .str n → fromlistLoop imp m true star (x :: xs) h =
      ⟨h, [], .error (.typeError s!"Item in {n}.__all__ must be str, not {x.typeName}")⟩) := by
  cases x with
  | str s => exact absurd rfl (hx s)
  | _ => exact ⟨by simp [fromlistLoop, getH_bind],
      fun n hn => by simp [fromlistLoop, getH_bind, hn]⟩

theorem handleFromlistImports_proven : HandleFromlistImports := by
  intro imp m h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rc; cases rc <;> simp [handleFromlist, fromlistLoop, bind_apply]
  · intro rc s xs hs hh
    rw [handleFromlist_eq, handleFromlist_eq]
    cases rc <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
      rw [bind_apply, bind_apply, fromlistLoop_has _ _ _ _ _ _ _ hs hh]
  · intro rc s xs r hs hh hr
    rcases r with ⟨h1, w1, v⟩
    have key := fun rc' star' => fromlistLoop_imp imp m rc' star' s xs h h1 w1 v hs hh hr
    refine ⟨fun a ha => ?_, fun e he hsw => ?_, fun e he hsw => ?_⟩
    · simp only at ha; subst ha
      rw [handleFromlist_eq, handleFromlist_eq]
      cases rc <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        exact bind_prefix _ _ _ h h1 w1 (by rw [key])
    · simp only at he; subst he
      rw [handleFromlist_eq, handleFromlist_eq]
      cases rc <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        exact bind_prefix _ _ _ h h1 w1 (by rw [key]; simp [hsw])
    · simp only at he; subst he
      rw [handleFromlist_eq]
      cases rc <;> simp only [if_true, Bool.false_eq_true, if_false] <;>
        exact bind_err (by rw [key]; simp [hsw])
  · intro x xs hx
    obtain ⟨h1, h2⟩ := fromlistLoop_nonstr imp m (do
          match ((← getH).mod m).all with
          | some all => fromlistLoop imp m true (pure ()) all
          | none => pure ()) x xs h hx
    refine ⟨?_, fun n hn => ?_⟩
    · rw [handleFromlist_eq]; simp only [Bool.false_eq_true, if_false]; exact bind_err h1
    · rw [handleFromlist_eq]; simp only [if_true]
      exact bind_err ((fromlistLoop_nonstr imp m (pure ()) x xs h hx).2 n hn)
  · intro xs l hl
    rw [handleFromlist_eq, handleFromlist_eq, handleFromlist_eq]
    simp only [Bool.false_eq_true, if_false, if_true]
    simp only [fromlistLoop, beq_self_eq_true, if_true]
    rw [bind_assoc', bind_assoc', bind_assoc', getH_bind, hl]
    simp only [bind_assoc', pure_bind]
  · intro xs hl
    rw [handleFromlist_eq, handleFromlist_eq]
    simp only [Bool.false_eq_true, if_false]
    simp only [fromlistLoop, beq_self_eq_true, if_true]
    rw [bind_assoc', bind_assoc', getH_bind, hl]
    simp only [pure_bind]
  · intro xs
    rw [handleFromlist_eq, handleFromlist_eq]
    simp only [if_true]
    simp only [fromlistLoop, beq_self_eq_true, if_true]
    rw [bind_assoc', pure_bind]

end PyLean.ImportSys
