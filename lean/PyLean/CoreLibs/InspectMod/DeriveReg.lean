import PyLean.CoreLibs.InspectMod.DeriveRows

/-! What the registry names for DeriveRows.lean, with wrong functions, and the law of bound methods. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

/-- `def f(a, /, b=7, *, c=8) -> 5` with the annotation 6 of `b`. -/
def src1 : Src Nat := { po := [cs "a"], pk := [cs "b"], va := none, kwo := [cs "c"], vk := none, rest := [], defaults := [7], kwdefaults := [(cs "c", 8)], anns := [(cs "b", 6), (cs "return", 5)] }
theorem src1_good : src1.Good := ⟨by decide +kernel, by unfold Name; decide +kernel, by decide⟩
theorem notFrom (f : Fun Nat → Bool → Except (Exc Nat) (Sig Nat)) (h : (match f src1.fn false with | .ok s => decide (s.params = src1.params ∧ s.ret = some 5) | .error _ => false) = false) : ¬ IsFromFunction f := fun h' => by
  rw [h' src1 src1_good false] at h; simp at h; exact h (by decide +kernel)
/-- Wrong: every positional parameter can be named; the defaults belong to the first parameters; without the annotations; without the defaults of keyword-only parameters. -/
theorem fromWrong : ¬ IsFromFunction (U := Nat) (fun g => fromFunction { g with nposonly := 0 }) ∧
    ¬ IsFromFunction (U := Nat) (fun g d => (fromFunction { g with defaults := [] } d).map fun s => { s with params := s.params.mapIdx fun i p => match g.defaults[i]? with | some d => { p with dflt := some d } | none => p }) ∧
    ¬ IsFromFunction (U := Nat) (fun g => fromFunction { g with anns := [] }) ∧ ¬ IsFromFunction (U := Nat) (fun g => fromFunction { g with kwdefaults := [] }) :=
  ⟨notFrom _ (by decide +kernel), notFrom _ (by decide +kernel), notFrom _ (by decide +kernel), notFrom _ (by decide +kernel)⟩
def FromFunctionRow : Prop := (∀ U : Type, IsFromFunction (U := U) fromFunction) ∧ (type_of% fromWrong)
theorem fromFunctionRow_proven : FromFunctionRow := ⟨fun _ => fromFunction_is, fromWrong⟩

def sig1 : Sig Nat := ⟨src1.params, some 5⟩
def outRaise (e : Exc Nat) : M Sm Nat (Sig Nat) := fun s => (.error e, s)
instance : DecidableEq (Out (Exc Nat) Sm (Full Nat)) := inferInstanceAs (DecidableEq (Except (Exc Nat) (Full Nat) × Sm))
/-- Wrong: without the positional-only parameters; the defaults of keyword-only ones among the others; the annotation of the result last. Wrong for an exception: it passes; those that are no `Exception` are changed too. -/
theorem fullWrong : ¬ IsFull (U := Nat) (fun s => { fullOf s with args := (fullOf s).args.tail }) ∧ ¬ IsFull (U := Nat) (fun s => { fullOf s with defaults := (dflts s.params).map (·.2) }) ∧
    ¬ IsFull (U := Nat) (fun s => { fullOf s with anns := (fullOf s).anns.reverse }) ∧
    ¬ Only (FullArgIs (fun e => e != .user 1) (outRaise (.user 2))) (fun _ => do let g ← outRaise (.user 2); pure (fullOf g)) ∧
    ¬ Only (FullArgIs (fun e => e != .user 1) (outRaise (.user 1))) (fun _ => fullArgSpec (fun _ => true) (outRaise (.user 1))) := by
  have k : ∀ f : Sig Nat → Full Nat, f sig1 ≠ fullOf sig1 → ¬ IsFull f := fun f h h' => h ((h' sig1 (by decide +kernel) (by decide +kernel)).trans (fullOf_is sig1 (by decide +kernel) (by decide +kernel)).symm)
  exact ⟨k _ (by decide +kernel), k _ (by decide +kernel), k _ (by decide +kernel), notOnly (fullArgE _ _) () {} (by decide +kernel), notOnly (fullArgE _ _) () {} (by decide +kernel)⟩
def FullRow : Prop := (∀ U : Type, IsFull (U := U) fullOf) ∧ (∀ (ω U : Type) (h : Exc U → Bool) (sig : M ω U (Sig U)), Only (FullArgIs h sig) (fun _ => fullArgSpec h sig)) ∧ (type_of% fullWrong)
theorem fullRow_proven : FullRow := ⟨fun _ => fullOf_is, fun _ _ h sig => fullArgE h sig, fullWrong⟩

/-- Wrong: `*args` is taken away; the first parameter stays; keyword-only parameters are taken away; no parameters is no error. -/
theorem boundWrong : ¬ IsBound (U := Nat) (fun s => .ok ⟨s.params.tail, s.ret⟩) ∧ ¬ IsBound (U := Nat) .ok ∧ ¬ IsBound (U := Nat) (fun s => match s.params with | p :: ps => if p.kind = .kwOnly then .ok ⟨ps, s.ret⟩ else boundMethod s | [] => boundMethod s) ∧
    ¬ IsBound (U := Nat) (fun s => if s.params = [] then .ok s else boundMethod s) := by
  have k : ∀ (f : Sig Nat → Except (Exc Nat) (Sig Nat)) (s : Sig Nat), build none s.params .posOnly false [] [] = .ok s.params →
      (match f s, boundMethod s with | .ok a, .ok b => decide (a.params = b.params) | .error _, .error _ => true | _, _ => false) = false → ¬ IsBound f := fun f s hb h h' => by
    have hf : Fine s.params := by
      rcases (build_iff s.params none _).2 hb.symm with ⟨_, _, _, _, _, _, _, h⟩ | h
      · simp at h
      · exact h.1
    rw [h' s hf, ← boundMethod_is s hf] at h
    cases hm : boundMethod s <;> rw [hm] at h <;> simp at h
  exact ⟨k _ ⟨[pr "a" .varPos], none⟩ rfl (by decide +kernel), k _ ⟨[pr "a"], none⟩ rfl (by decide +kernel), k _ ⟨[pr "a" .kwOnly], none⟩ rfl (by decide +kernel), k _ ⟨[], none⟩ rfl (by decide +kernel)⟩
def BoundRow : Prop :=
  (∀ U : Type, IsBound (U := U) boundMethod) ∧
  (∀ (U : Type) (part : Bool) (p : Param U) (ps : List (Param U)) (v : U) (as : List U) (kw : List (PStr × U)), plain p → has p.name kw = false →
    call part (p :: ps) (v :: as) kw = (call part ps as kw).map ((p.name, .given (.one v)) :: ·)) ∧ (type_of% boundWrong)
theorem boundRow_proven : BoundRow := ⟨fun _ => boundMethod_is, fun _ => bound_call, boundWrong⟩
/-- The signature of a bound method takes exactly the calls that the method takes: those of the function with the object in front. -/
def BoundTakes : Prop := ∀ (U : Type) (p : Param U) (ps : List (Param U)) (v : U) (as : List U) (kw : List (PStr × U)), plain p → Valid (p :: ps) → (kw.map (·.1)).Nodup →
  (call false (p :: ps) (v :: as) kw).isSome = (call false ps as kw).isSome
/-- False: `def f(self, **kw)`, and the method called with `self=2`. -/
theorem boundTakes_refuted : ¬ BoundTakes := fun h =>
  absurd (h Nat (pr "self") [pr "kw" .varKw] 1 [] [(cs "self", 2)] (by decide) ⟨by simp [pr, Kind.num], by decide, by simp [pr]⟩ (by decide)) (by decide +kernel)
end PyLean.CoreLibs.InspectMod
