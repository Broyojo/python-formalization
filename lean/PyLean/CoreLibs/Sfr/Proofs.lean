import PyLean.CoreLibs.Sfr.Laws

/-! Sfr: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Sfr
open PyLean.CoreLibs.Flp (T cs)

section
variable {O Fr S : Type} (W : World O Fr S)
theorem firstComplete_is : ∀ l : List Fr, (firstComplete_ W l).head? = (complete W l).head? ∧ ∀ f r, firstComplete_ W l = f :: r → complete W l = f :: complete W r
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | g :: l => by
    have ih := firstComplete_is l
    cases h : W.incomplete g with
    | true => simpa [firstComplete_, complete, h] using ih
    | false => simp [firstComplete_, complete, h]
theorem walk_is : ∀ (n : Nat) (l : List Fr), (walk_ W (n + 1) l).head? = (complete W l.tail)[n]?
  | n, [] => by simp [walk_, complete]
  | n, g :: l => by
    have k := firstComplete_is W l
    rw [walk_, List.tail_cons]
    cases h : firstComplete_ W l with
    | nil =>
      have : (complete W l).head? = none := by rw [← k.1, h]; rfl
      rw [List.head?_eq_none_iff.1 this]; rfl
    | cons f r =>
      rw [k.2 f r h]
      cases n with
      | zero => rfl
      | succ n => exact walk_is n (f :: r)
theorem skip_is : ∀ (l : List Fr) (d : Int), (skip_ W l d).head? = (complete W l)[d.toNat]?
  | [], d => by simp [skip_, complete]
  | g :: l, d => by
    unfold skip_
    cases h : W.incomplete g with
    | true => simpa [complete, h] using skip_is l d
    | false =>
      have c : complete W (g :: l) = g :: complete W l := by simp [complete, h]
      rw [c, if_neg (by decide)]
      by_cases p : d > 0
      · rw [if_pos p, skip_is l (d - 1), show d.toNat = (d - 1).toNat + 1 by omega]; rfl
      · rw [if_neg p, show d.toNat = 0 by omega]; rfl
/-- The two functions by the frame that was found -/
def framed_ (frame : Option Fr) (s : St O S) : Option O × St O S := match frame with
  | none => (none, { s with exc := some (W.valueError (cs "call stack is not deep enough") s.out) })
  | some frame => match W.frameObject frame s with
    | (none, s) => (none, s)
    | (some pyFrame, s) => if (W.auditObject (cs "sys._getframe") (cs "(O)") pyFrame s).1 < 0 then (none, (W.auditObject (cs "sys._getframe") (cs "(O)") pyFrame s).2) else (some pyFrame, (W.auditObject (cs "sys._getframe") (cs "(O)") pyFrame s).2)
theorem getframe_eq (depth : Int) (s : St O S) : getframe_ W depth s = framed_ W (walk_ W depth.toNat (W.stack s.out)).head? s := by
  unfold getframe_ framed_
  cases walk_ W depth.toNat (W.stack s.out) <;> rfl
theorem framed_is (frame : Option Fr) (s : St O S) (r : Option O × St O S) :
    ((frame = none → r = (none, { s with exc := some (W.valueError (cs "call stack is not deep enough") s.out) })) ∧
    ∀ f, frame = some f → let o := W.frameObject f s
      (o.1 = none → r = (none, o.2)) ∧
      ∀ v, o.1 = some v → let a := W.auditObject (cs "sys._getframe") (cs "(O)") v o.2
        (a.1 < 0 → r = (none, a.2)) ∧ (0 ≤ a.1 → r = (some v, a.2))) ↔ r = framed_ W frame s := by
  cases frame with
  | none => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  | some f =>
    simp only [framed_]
    refine ⟨fun h => ?_, fun h => ⟨fun q => by (cases q), fun g q => ?_⟩⟩
    · have h := h.2 f rfl
      try simp only at h
      revert h
      rcases W.frameObject f s with ⟨_ | v, t⟩
      · intro h
        exact h.1 rfl
      · intro h
        have h := h.2 v rfl
        try simp only at h ⊢
        split <;> rename_i n
        · exact h.1 n
        · exact h.2 (by omega)
    · cases q
      try simp only at h ⊢
      revert h
      rcases W.frameObject f s with ⟨_ | v, t⟩
      · intro h
        exact ⟨fun _ => h, fun _ q => by cases q⟩
      · intro h
        refine ⟨fun q => by (cases q), fun _ q => ?_⟩
        cases q
        try simp only at h ⊢
        split at h <;> rename_i n
        · exact ⟨fun _ => h, fun p => by omega⟩
        · exact ⟨fun p => absurd p n, fun _ => h⟩
theorem found_is (depth : Int) (s : St O S) (frame : Option Fr) (a : depth ≤ 0 → frame = (W.stack s.out).head?) (b : ∀ n : Nat, depth = n + 1 → frame = (complete W (W.stack s.out).tail)[n]?) : frame = (walk_ W depth.toNat (W.stack s.out)).head? := by
  by_cases p : depth ≤ 0
  · rw [show depth.toNat = 0 by omega, a p, walk_]
  · rw [b (depth.toNat - 1) (by omega), ← walk_is, show depth.toNat - 1 + 1 = depth.toNat by omega]
def named_ (func : Option O) (s : St O S) : Option O × St O S := match func with
  | none => (some W.nothing, s)
  | some f => match W.getModule f s with
    | (none, s) => (some W.nothing, { s with exc := none })
    | (some m, s) => (some m, s)
theorem moduleName_eq (depth : Int) (s : St O S) : moduleName_ W depth s = let a := W.auditInt (cs "sys._getframemodulename") (cs "i") depth s
    if a.1 < 0 then (none, a.2) else named_ W ((complete W (W.stack a.2.out))[depth.toNat]?.bind W.funcobj) a.2 := by
  simp only [moduleName_, ← skip_is]
  split
  · rfl
  · cases skip_ W (W.stack (W.auditInt (cs "sys._getframemodulename") (cs "i") depth s).2.out) depth with
    | nil => rfl
    | cons f l =>
      simp only [List.head?_cons, Option.bind_some, named_]
      cases W.funcobj f <;> rfl
theorem named_is (func : Option O) (s : St O S) (r : Option O × St O S) : ((func = none → r = (some W.nothing, s)) ∧
      ∀ f, func = some f → let m := W.getModule f s
        (m.1 = none → r = (some W.nothing, { m.2 with exc := none })) ∧ ∀ v, m.1 = some v → r = (some v, m.2)) ↔ r = named_ W func s := by
  cases func with
  | none => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  | some f =>
    simp only [named_]
    refine ⟨fun h => ?_, fun h => ⟨fun q => by (cases q), fun g q => ?_⟩⟩
    · have h := h.2 f rfl
      try simp only at h
      revert h
      rcases W.getModule f s with ⟨_ | v, t⟩
      · intro h
        exact h.1 rfl
      · intro h
        exact h.2 v rfl
    · cases q
      try simp only at h ⊢
      revert h
      rcases W.getModule f s with ⟨_ | v, t⟩
      · intro h
        exact ⟨fun _ => h, fun _ q => by cases q⟩
      · intro h
        exact ⟨fun q => by (cases q), fun _ q => by cases q; exact h⟩
theorem moduleName_is (depth : Int) (s : St O S) (r : Option O × St O S) : (let a := W.auditInt (cs "sys._getframemodulename") (cs "i") depth s
    (a.1 < 0 → r = (none, a.2)) ∧
    (0 ≤ a.1 → ∀ func, func = (complete W (W.stack a.2.out))[depth.toNat]?.bind W.funcobj →
      (func = none → r = (some W.nothing, a.2)) ∧
      ∀ f, func = some f → let m := W.getModule f a.2
        (m.1 = none → r = (some W.nothing, { m.2 with exc := none })) ∧ ∀ v, m.1 = some v → r = (some v, m.2))) ↔ r = moduleName_ W depth s := by
  rw [moduleName_eq]
  simp only
  split <;> rename_i n
  · exact ⟨fun h => h.1 n, fun h => ⟨fun _ => h, fun p => by omega⟩⟩
  · exact ⟨fun h => (named_is W _ _ r).1 (h.2 (by omega) _ rfl), fun h => ⟨fun p => absurd p n, fun _ _ e => e ▸ (named_is W _ _ r).2 h⟩⟩
end

theorem law : Law fns where
  getframe W depth s frame a b := (framed_is W frame s _).2 (by rw [found_is W depth s frame a b]; exact getframe_eq W depth s)
  currentFrames _ _ := rfl
  currentExceptions _ _ := rfl
  callTracing _ _ _ _ := rfl
  moduleName W depth s := (moduleName_is W depth s _).2 rfl

section
variable {F : Fns} (q : Law F) {O Fr S : Type} (W : World O Fr S)
include q
theorem getframe_det depth s : F.getframe W depth s = getframe_ W depth s := by
  have k := q.getframe W depth s (walk_ W depth.toNat (W.stack s.out)).head? (fun p => by rw [show depth.toNat = 0 by omega, walk_]) fun n e => by rw [e, ← walk_is]; rfl
  exact ((framed_is W _ s _).1 k).trans (getframe_eq W depth s).symm
theorem moduleName_det depth s : F.moduleName W depth s = moduleName_ W depth s := (moduleName_is W depth s _).1 (q.moduleName W depth s)
end
end PyLean.CoreLibs.Sfr
