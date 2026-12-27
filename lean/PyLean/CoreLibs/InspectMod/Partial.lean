import PyLean.CoreLibs.InspectMod.DeriveReg

/-! Lib/inspect.py, CPython 3.15.2: what `_signature_get_partial`, :1956-2044, gives. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type} [DecidableEq U]
/-- What becomes of the parameters: those that stay in their place, and those that go to the end; none for the failed assertion. A parameter that has a value by position is gone, or is positional-only and without a default if the value is the placeholder.
A parameter that has a value by name keeps it as its default. From the first positional-or-keyword one of these on (`t`), all are keyword-only, in their order, and `*args` is gone. -/
def parts (ph : U) (kw : List (PStr × U)) (ar : Args U) : Bool → List (Param U) → Option (List (Param U) × List (Param U))
  | _, [] => some ([], [])
  | t, p :: ps =>
    let v := ar.lookup p.name
    if v.isSome = true ∧ (p.kind = .posOnly ∨ p.kind = .posKw ∧ has p.name kw = false) then
      (parts ph kw ar t ps).map fun r => if v = some (.one ph) then ({ p with kind := .posOnly, dflt := none, id := 0 } :: r.1, r.2) else r
    else
      let q := if v.isSome = true ∧ (p.kind = .posKw ∨ p.kind = .kwOnly) then { p with dflt := v.bind one?, id := 0 } else p
      let t := t || (v.isSome && decide (p.kind = .posKw))
      if t = false then (parts ph kw ar t ps).map fun r => (q :: r.1, r.2)
      else match p.kind with
        | .posOnly => none
        | .posKw => (parts ph kw ar t ps).map fun r => (r.1, { q with kind := .kwOnly, id := 0 } :: r.2)
        | .varPos => parts ph kw ar t ps
        | _ => (parts ph kw ar t ps).map fun r => (r.1, q :: r.2)
/-- A ValueError if `bind_partial` refuses the arguments; else the signature with the parameters that stay and then those that go to the end, which is checked like any other. The names of the parameters are different, as in every Signature. -/
def IsPartial (f : U → PStr → Sig U → List U → List (PStr × U) → List U → Except (Exc U) (Sig U)) : Prop := ∀ ph text s args kw extra, (s.params.map (·.name)).Nodup →
  f ph text s args kw extra = match bind true s.params (extra ++ args) kw with
    | .error _ => .error (.py "ValueError" (cs "partial object " ++ text ++ cs " has incorrect arguments"))
    | .ok ar => match parts ph kw ar false s.params with
      | none => .error (.py "AssertionError" [])
      | some r => withParams s (r.1 ++ r.2)
def nm (p : Param U) : PStr × Param U := (p.name, p)
section
variable (n : PStr) (p q : Param U) (A B : PD U) (hA : n ∉ A.map (·.1)) (hB : n ∉ B.map (·.1))
include hA
omit [DecidableEq U] in
theorem mid_lookup : (A ++ (n, p) :: B).lookup n = some p := by rw [lookup_append hA]; simp
omit [DecidableEq U] in
theorem mid_put : put n q (A ++ (n, p) :: B) = A ++ (n, q) :: B := by
  induction A with
  | nil => simp [put]
  | cons a A ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hA
    rw [List.cons_append, put, if_neg (fun e => hA.1 e.symm), ih hA.2]; rfl
include hB
omit [DecidableEq U] in
theorem mid_del : del n (A ++ (n, p) :: B) = A ++ B := by
  have a : del n A = A := del_none (lookup_none.2 hA)
  have b : del n B = B := del_none (lookup_none.2 hB)
  unfold del at a b ⊢
  rw [List.filter_append, List.filter_cons, if_neg (by simp), a, b]
omit [DecidableEq U] in
theorem mid_end : moveEnd n (A ++ (n, p) :: B) = A ++ B ++ [(n, p)] := by
  unfold moveEnd; rw [mid_lookup n p A B hA]; dsimp only; rw [mid_del n p A B hA hB]
end
/-- The dictionary is at each point: what stayed, the parameters to come, what went to the end. -/
theorem loop_parts (ph : U) (kw : List (PStr × U)) (ar : Args U) : ∀ (ps : List (Param U)) (A B : PD U) (t : Bool), (ps.map (·.name)).Nodup → (∀ n ∈ ps.map (·.name), n ∉ A.map (·.1)) → (∀ n ∈ ps.map (·.name), n ∉ B.map (·.1)) →
    partialLoop ph kw ar ps (A ++ (ps.map nm ++ B)) t = match parts ph kw ar t ps with
      | none => .error (.py "AssertionError" [])
      | some r => .ok (A ++ r.1.map nm ++ (B ++ r.2.map nm))
  | [], A, B, t, _, _, _ => by simp [partialLoop, parts]
  | p :: ps, A, B, t, hn, hA, hB => by
    simp only [List.map_cons, List.nodup_cons] at hn
    have a0 : p.name ∉ A.map (·.1) := hA _ (by simp)
    have b0 : p.name ∉ (ps.map nm ++ B).map (·.1) := by
      rw [List.map_append, List.mem_append, List.map_map]; exact fun h => h.elim hn.1 (hB _ (by simp))
    have hA' : ∀ n ∈ ps.map (·.name), n ∉ A.map (·.1) := fun n h => hA n (List.mem_cons_of_mem _ h)
    have hB' : ∀ n ∈ ps.map (·.name), n ∉ B.map (·.1) := fun n h => hB n (List.mem_cons_of_mem _ h)
    -- the three ways on: gone, stays as `q`, goes to the end as `q`
    have gone : ∀ t, partialLoop ph kw ar ps (A ++ (ps.map nm ++ B)) t = _ := fun t => loop_parts ph kw ar ps A B t hn.2 hA' hB'
    have stay : ∀ (q : Param U) t, q.name = p.name → partialLoop ph kw ar ps (A ++ (p.name, q) :: (ps.map nm ++ B)) t = match (parts ph kw ar t ps).map fun r => (q :: r.1, r.2) with
        | none => .error (.py "AssertionError" [])
        | some r => .ok (A ++ r.1.map nm ++ (B ++ r.2.map nm)) := fun q t hq => by
      have h := loop_parts ph kw ar ps (A ++ [(p.name, q)]) B t hn.2 (fun n h => by
        rw [List.map_append, List.mem_append]
        exact fun h2 => h2.elim (hA' n h) fun h2 => hn.1 (by simp at h2; rw [← h2]; exact h)) hB'
      rw [List.append_assoc, List.singleton_append] at h
      rw [h]; cases parts ph kw ar t ps <;> simp [nm, hq]
    have last : ∀ (q : Param U) t, q.name = p.name → partialLoop ph kw ar ps (A ++ (ps.map nm ++ B) ++ [(p.name, q)]) t = match (parts ph kw ar t ps).map fun r => (r.1, q :: r.2) with
        | none => .error (.py "AssertionError" [])
        | some r => .ok (A ++ r.1.map nm ++ (B ++ r.2.map nm)) := fun q t hq => by
      have h := loop_parts ph kw ar ps A (B ++ [(p.name, q)]) t hn.2 hA' (fun n h => by
        rw [List.map_append, List.mem_append]
        exact fun h2 => h2.elim (hB' n h) fun h2 => hn.1 (by simp at h2; rw [← h2]; exact h))
      rw [show A ++ (ps.map nm ++ B) ++ [(p.name, q)] = A ++ (ps.map nm ++ (B ++ [(p.name, q)])) by simp, h]
      cases parts ph kw ar t ps <;> simp [nm, hq]
    have ml := fun q => mid_lookup p.name q A (ps.map nm ++ B) a0
    have mp := fun q q' => mid_put p.name q q' A (ps.map nm ++ B) a0
    have md := fun q => mid_del p.name q A (ps.map nm ++ B) a0 b0
    have me := fun q => mid_end p.name q A (ps.map nm ++ B) a0 b0
    simp only [List.append_assoc] at gone stay last
    have e0 : A ++ ((p :: ps).map nm ++ B) = A ++ (p.name, p) :: (ps.map nm ++ B) := rfl
    rw [e0]; unfold partialLoop parts
    cases hv : ar.lookup p.name with
    | none =>
      cases t <;> cases hk : p.kind <;> simp [moved, hk, ml, mp, md, me, List.append_assoc, gone, stay, last]
    | some v =>
      cases t <;> cases hk : p.kind <;> cases hh : has p.name kw <;> by_cases hp : v = .one ph <;> simp [moved, hk, hh, hp, ml, mp, md, me, List.append_assoc, gone, stay, last, one?] <;> cases parts ph kw ar _ ps <;> simp
theorem partial_is : IsPartial (U := U) getPartial := fun ph text s args kw extra hn => by
  unfold getPartial
  cases bind true s.params (extra ++ args) kw with
  | error _ => rfl
  | ok ar =>
    dsimp only
    have h := loop_parts ph kw ar s.params [] [] false hn (by simp) (by simp)
    rw [List.nil_append, List.append_nil] at h
    rw [show (s.params.map fun p => (p.name, p)) = s.params.map nm from rfl, h]
    cases parts ph kw ar false s.params with
    | none => rfl
    | some r => dsimp only; congr 1; simp [nm, List.map_append, Function.comp_def]
end
/-- `def f(a, b, *args, c, **kw)` with the default 7 of `b`. -/
def psig : Sig Nat := ⟨[pr "a", pr "b" .posKw (some 7), pr "args" .varPos, pr "c" .kwOnly, pr "kw" .varKw], none⟩
def shown (r : Except (Exc Nat) (Sig Nat)) : Option (List (Param Nat)) := match r with | .ok s => some s.params | .error _ => none
/-- `partial(f, 1)`, `partial(f, a=1)`, `partial(f, Placeholder)` with 99 for the placeholder, `partial(f, c=1)`, `partial(f, 1, a=1)`. -/
theorem partialCases : shown (getPartial 99 [] psig [1] [] []) = some psig.params.tail ∧
    shown (getPartial 99 [] psig [] [(cs "a", 1)] []) = some [pr "a" .kwOnly (some 1), pr "b" .kwOnly (some 7), pr "c" .kwOnly, pr "kw" .varKw] ∧ shown (getPartial 99 [] psig [99] [] []) = some (pr "a" .posOnly :: psig.params.tail) ∧
    shown (getPartial 99 [] psig [] [(cs "c", 1)] []) = some [pr "a", pr "b" .posKw (some 7), pr "args" .varPos, pr "c" .kwOnly (some 1), pr "kw" .varKw] ∧ shown (getPartial 99 [] psig [1] [(cs "a", 1)] []) = none := by decide +kernel
theorem notPartial {f : Nat → PStr → Sig Nat → List Nat → List (PStr × Nat) → List Nat → Except (Exc Nat) (Sig Nat)} (args : List Nat) (kw : List (PStr × Nat)) (extra : List Nat) (h : shown (f 99 [] psig args kw extra) ≠ shown (getPartial 99 [] psig args kw extra)) : ¬ IsPartial f :=
  fun h' => h (by rw [h' 99 [] psig args kw extra (by decide +kernel), ← partial_is 99 [] psig args kw extra (by decide +kernel)])
/-- Wrong: an argument that is given by name goes away; the parameters behind it keep their kind; the placeholder counts as a value; the default of a placeholder stays; the arguments in front (`extra_args`) are left out; refused arguments change nothing. -/
theorem partialWrong : ¬ IsPartial (U := Nat) (fun ph text s args kw extra => (getPartial ph text s args kw extra).map fun g => ⟨g.params.filter fun p => !has p.name kw, g.ret⟩) ∧
    ¬ IsPartial (U := Nat) (fun ph text s args kw extra => (getPartial ph text s args kw extra).map fun g => ⟨g.params.map fun p => if has p.name kw then p else (s.params.find? (·.name = p.name)).getD p, g.ret⟩) ∧
    ¬ IsPartial (U := Nat) (fun ph text s args kw extra => getPartial (ph + 1) text s args kw extra) ∧
    ¬ IsPartial (U := Nat) (fun ph text s args kw extra => (getPartial ph text s args kw extra).map fun g => ⟨g.params.map fun p => if p.kind = .posOnly then { p with dflt := ((s.params.find? (·.name = p.name)).bind (·.dflt)) } else p, g.ret⟩) ∧
    ¬ IsPartial (U := Nat) (fun ph text s args kw _ => getPartial ph text s args kw []) ∧ ¬ IsPartial (U := Nat) (fun ph text s args kw extra => match getPartial ph text s args kw extra with | .ok g => .ok g | .error _ => .ok s) :=
  ⟨notPartial [] [(cs "a", 1)] [] (by decide +kernel), notPartial [] [(cs "a", 1)] [] (by decide +kernel), notPartial [99] [] [] (by decide +kernel), notPartial [99, 99] [] [] (by decide +kernel), notPartial [] [] [1] (by decide +kernel), notPartial [1] [(cs "a", 1)] [] (by decide +kernel)⟩
def PartialRow : Prop := (∀ (U : Type) (_ : DecidableEq U), IsPartial (U := U) getPartial) ∧ (type_of% partialCases) ∧ (type_of% partialWrong)
theorem partialRow_proven : PartialRow := ⟨fun _ _ => partial_is, partialCases, partialWrong⟩
end PyLean.CoreLibs.InspectMod
