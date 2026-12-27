import PyLean.TextLibs.Zm.ToolSpec

/-! Laws of an archive that is written: one writer at a time, and which members it has after `writestr`. They run the mirrored bodies in any world. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zm

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Zf
open PyLean.TextLibs.Wv (B low self_ set_ lift within)

/-! ### What a step cannot change -/

/-- Whatever the outcome is, the state after `m` stands in the relation `Q` to the one before. -/
def Inv {S α : Type} (Q : S → S → Prop) (m : M S α) : Prop := ∀ s, Q s (m s).2
class Rel {S : Type} (Q : S → S → Prop) : Prop where
  refl : ∀ s, Q s s
  trans : ∀ {a b c}, Q a b → Q b c → Q a c
section
variable {S α β : Type} {Q : S → S → Prop} [Rel Q]
theorem inv_bind {m : M S α} {f : α → M S β} (h : Inv Q m) (h' : ∀ a, Inv Q (f a)) : Inv Q (m >>= f) := by
  intro s; rw [bind_run]
  have := h s
  rcases hm : m s with ⟨e | a, s'⟩ <;> rw [hm] at this
  · exact this
  · exact Rel.trans this (h' a s')
theorem inv_pure (a : α) : Inv Q (pure a : M S α) := fun s => Rel.refl s
theorem inv_raise (e : PyExc) : Inv Q (raise e : M S α) := fun s => Rel.refl s
theorem inv_ite {c : Prop} [Decidable c] {a b : M S α} (h : Inv Q a) (h' : Inv Q b) : Inv Q (if c then a else b) := by split <;> assumption
theorem inv_finally {m : M S α} {f : M S Unit} (h : Inv Q m) (h' : Inv Q f) : Inv Q (finallyX m f) := by
  intro s; unfold finallyX
  have := h s
  rcases hm : m s with ⟨r, s'⟩; rw [hm] at this
  have h2 := h' s'
  dsimp only
  rcases hf : f s' with ⟨e | a, s''⟩ <;> rw [hf] at h2 <;> exact Rel.trans this h2
theorem ok_bind {m : M S α} {f : α → M S β} {s t : S} {b : β} (h : (m >>= f) s = (.ok b, t)) : ∃ a s', m s = (.ok a, s') ∧ f a s' = (.ok b, t) := by
  rw [bind_run] at h
  rcases hm : m s with ⟨e | a, s'⟩ <;> rw [hm] at h
  · cases h
  · exact ⟨a, s', rfl, h⟩
end
section
variable {U O P Mt α β : Type}
/-- The same members under the same names; every entry that exists keeps its name. -/
def Same (z z' : Zip) : Prop := z'.files = z.files ∧ z'.names = z.names ∧ (∀ r, (z'.obj r).name = (z.obj r).name) ∧ z.objs.length = z'.objs.length
def QZ (s s' : Zip × U) : Prop := Same s.1 s'.1
instance : Rel (QZ (U := U)) := ⟨fun _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩, fun h h' => ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun r => (h'.2.2.1 r).trans (h.2.2.1 r), h.2.2.2.trans h'.2.2.2⟩⟩
theorem inv_low (m : M U α) : Inv (QZ (U := U)) (low m) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_lift (x : Py α) : Inv (QZ (U := U)) (lift x) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_self : Inv (QZ (U := U)) (self_ : Z U Zip) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_set (f : Zip → Zip) (h : ∀ z, Same z (f z)) : Inv (QZ (U := U)) (set_ f) := fun s => h s.1
theorem obj_modify (z : Zip) (r q : Nat) (f : Info → Info) (h : ∀ i, (f i).name = i.name) : (({ z with objs := z.objs.modify r f } : Zip).obj q).name = (z.obj q).name := by
  simp only [Zip.obj, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hq : r = q
  · subst hq; cases z.objs[r]? <;> simp [h]
  · simp [hq]
theorem obj_set (z : Zip) (r q : Nat) (i : Info) (h : i.name = (z.obj r).name) : (({ z with objs := z.objs.set r i } : Zip).obj q).name = (z.obj q).name := by
  simp only [Zip.obj, List.getD_eq_getElem?_getD, List.getElem?_set] at *
  by_cases hq : r = q
  · subst hq
    by_cases hl : r < z.objs.length
    · simp [hl, h]
    · simp [hl]
  · simp [hq]
theorem inv_setObj (r : Nat) (f : Info → Info) (h : ∀ i, (f i).name = i.name) : Inv (QZ (U := U)) (setObj r f) := fun s => ⟨rfl, rfl, fun q => obj_modify s.1 r q f h, (List.length_modify ..).symm⟩
/-- `FileHeader` keeps the name -/
def QI (s s' : Info × U) : Prop := s'.1.name = s.1.name
instance : Rel (QI (U := U)) := ⟨fun _ => rfl, fun h h' => Eq.trans h' h⟩
theorem inv_header (b : Option Bool) : Inv (QI (U := U)) (fileHeader b) := by
  have hs : Inv (QI (U := U)) (self_ : M (Info × U) Info) := fun _ => rfl
  have hl : ∀ {α : Type} (x : Py α), Inv (QI (U := U)) (Wv.lift x) := fun _ _ => rfl
  have ht : ∀ f : Info → Info, (∀ i, (f i).name = i.name) → Inv (QI (U := U)) (set_ f) := fun f h s => h s.1
  unfold fileHeader
  repeat' first
    | refine inv_bind (hs) fun _ => ?_
    | refine inv_bind (hl _) fun _ => ?_
    | refine inv_bind (ht _ fun _ => rfl) fun _ => ?_
    | exact inv_pure _
theorem inv_onObj (r : Nat) (m : M (Info × U) α) (h : Inv QI m) : Inv (QZ (U := U)) (onObj r m) := fun s => ⟨rfl, rfl, fun q => obj_set s.1 r q _ (h (s.1.obj r, s.2)), (List.length_set ..).symm⟩
variable (W : ZW U O P Mt)
theorem inv_fpWrite (d : B) : Inv (QZ (U := U)) (fpWrite W d) := by
  intro s; unfold fpWrite onSelf; rw [bind_run]; dsimp only [self_]
  rcases s.1.fp with _ | _ | _ <;> exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_fpTell : Inv (QZ (U := U)) (fpTell W) := by
  intro s; unfold fpTell onSelf; rw [bind_run]; dsimp only [self_]
  rcases s.1.fp with _ | _ | _ <;> exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_fpSeek (p : Int) (w : Option Int) : Inv (QZ (U := U)) (fpSeek W p w) := by
  intro s; unfold fpSeek onSelf; rw [bind_run]; dsimp only [self_]
  rcases s.1.fp with _ | _ | _ <;> exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
theorem inv_check (r : Nat) : Inv (QZ (U := U)) (writecheck W r) := by
  unfold writecheck room
  repeat' first
    | refine inv_bind inv_self fun _ => ?_
    | refine inv_bind (inv_low _) fun _ => ?_
    | refine inv_bind (inv_lift _) fun _ => ?_
    | refine inv_bind (inv_raise _) fun _ => ?_
    | exact inv_raise _
    | exact inv_pure _
    | refine inv_ite ?_ ?_
    | split
    | dsimp only

/-! ### The writer -/

/-- What a writer's step cannot change: which entry it writes and the members it knows, the name, whether it is closed, and in the archive the same as above. -/
def QW (s s' : Wr O × (Zip × U)) : Prop := (s'.1.ref = s.1.ref ∧ s'.1.closed = s.1.closed ∧ s'.1.files = s.1.files ∧ s'.1.names = s.1.names ∧ s'.1.info.name = s.1.info.name) ∧ QZ s.2 s'.2
instance : Rel (QW (U := U) (O := O)) := ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, Rel.refl _⟩,
  fun h h' => ⟨⟨h'.1.1.trans h.1.1, h'.1.2.1.trans h.1.2.1, h'.1.2.2.1.trans h.1.2.2.1, h'.1.2.2.2.1.trans h.1.2.2.2.1, h'.1.2.2.2.2.trans h.1.2.2.2.2⟩, Rel.trans h.2 h'.2⟩⟩
theorem winv_low (m : M (Zip × U) α) (h : Inv QZ m) : Inv (QW (U := U) (O := O)) (low m) := fun s => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, h s.2⟩
theorem winv_self : Inv (QW (U := U) (O := O)) self_ := fun s => Rel.refl s
theorem winv_lift (x : Py α) : Inv (QW (U := U) (O := O)) (Wv.lift x) := fun s => Rel.refl s
theorem winv_set (f : Wr O → Wr O) (h : ∀ z, (f z).ref = z.ref ∧ (f z).closed = z.closed ∧ (f z).files = z.files ∧ (f z).names = z.names ∧ (f z).info.name = z.info.name) : Inv (QW (U := U) (O := O)) (set_ f) := fun s => ⟨h s.1, Rel.refl _⟩
theorem winv_file : Inv (QW (U := U) (O := O)) wrFile := fun s => Rel.refl s
theorem winv_onFp (n : String) (f : Nat → M (Zip × U) α) (h : ∀ p, Inv QZ (f p)) : Inv (QW (U := U) (O := O)) (onFp n f) := by
  unfold onFp
  refine inv_bind winv_file fun p => ?_
  split
  · exact inv_raise _
  · exact winv_low _ (h _)
theorem winv_entry (m : M (Info × (Zip × U)) α) (h : Inv QI m) (h' : ∀ s, (m s).2.2 = s.2) : Inv (QW (U := U) (O := O)) (onEntry m) := by
  intro s
  refine ⟨⟨rfl, rfl, rfl, rfl, h (s.1.info, s.2)⟩, ?_⟩
  show QZ s.2 (m (s.1.info, s.2)).2.2
  rw [h']; exact Rel.refl _
/-- `FileHeader` does nothing outside -/
theorem header_out {V : Type} (b : Option Bool) (s : Info × V) : (fileHeader b s).2.2 = s.2 := by
  have : Inv (fun s s' : Info × V => s'.2 = s.2) (fileHeader b) := by
    haveI : Rel (fun s s' : Info × V => s'.2 = s.2) := ⟨fun _ => rfl, fun h h' => Eq.trans h' h⟩
    unfold fileHeader
    repeat' first
      | refine inv_bind (fun _ => rfl) fun _ => ?_
      | exact inv_pure _
  exact this s
local macro "steps" : tactic => `(tactic| repeat' first
    | refine inv_bind winv_self fun _ => ?_
    | refine inv_bind winv_file fun _ => ?_
    | refine inv_bind (winv_lift _) fun _ => ?_
    | refine inv_bind (inv_raise _) fun _ => ?_
    | refine inv_bind (winv_set _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    | exact winv_set _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact inv_raise _
    | exact inv_pure _
    | exact winv_onFp _ _ fun _ => inv_fpWrite W _
    | exact winv_onFp _ _ fun _ => inv_fpTell W
    | exact winv_onFp _ _ fun _ => inv_fpSeek W _ _
    | exact winv_low _ (inv_low _)
    | exact winv_low _ (inv_fpWrite W _)
    | exact winv_low _ (inv_fpTell W)
    | exact winv_low _ (inv_fpSeek W _ _)
    | exact winv_entry _ (inv_header _) (header_out _)
    | refine inv_bind ?_ fun _ => ?_
    | refine inv_ite ?_ ?_
    | split
    | dsimp only)
theorem inv_write (d : Py B) : Inv (QW (U := U)) (wrWrite (wrOf W) d) := by unfold wrWrite wrOf; steps
theorem inv_finish : Inv (QW (U := U)) (wrFinish (wrOf W)) := by unfold wrFinish wrOf; steps
theorem inv_limits : Inv (QW (U := U) (O := O)) wrLimits := by unfold wrLimits; steps
theorem inv_start : Inv (QW (U := U)) (setStart (wrOf W)) := by unfold setStart wrOf; steps
theorem inv_head : Inv (QW (U := U)) (wrHeader (wrOf W)) := by
  unfold wrHeader
  refine inv_bind winv_self fun z => inv_ite ?_ ?_
  · refine inv_bind winv_file fun p => ?_
    cases p with
    | none => exact inv_bind (inv_raise _) fun _ => inv_start W
    | some p => exact inv_bind (winv_lift _) fun d => inv_bind (winv_low _ (inv_fpWrite W _)) fun _ => inv_start W
  · refine inv_bind (inv_start W) fun _ => ?_
    have rest : Inv (QW (U := U)) (do
        let h ← onEntry (fileHeader (some z.zip64))
        onFp "write" fun p => (wrOf W).write p h
        let y ← self_
        onFp "seek" fun p => (wrOf W).seek p y.startDir : M (Wr O × (Zip × U)) Unit) :=
      inv_bind (winv_entry _ (inv_header _) (header_out _)) fun h => inv_bind (winv_onFp _ _ fun _ => inv_fpWrite W _) fun _ => inv_bind winv_self fun _ => winv_onFp _ _ fun _ => inv_fpSeek W _ _
    cases z.info.headerOffset with
    | none => exact inv_bind (inv_raise _) fun _ => rest
    | some o => exact inv_bind (winv_onFp _ _ fun _ => inv_fpSeek W _ _) fun _ => rest
theorem set_ok {C V : Type} {f : C → C} {s s' : C × V} {x : Unit} (h : set_ f s = (.ok x, s')) : s' = (f s.1, s.2) := by cases h; rfl
/-- A writer that has been closed without an exception has made its entry a member. -/
theorem close_ok {w w' : Wr O} {s s' : Zip × U} (hc : w.closed = false) (h : onArch (wrClose (wrOf W)) (w, s) = (.ok (), w', s')) :
    s'.1.files = s.1.files ++ [w.ref] ∧ s'.1.names = putName s.1.names (s.1.obj w.ref).name w.ref ∧ (∀ q, (s'.1.obj q).name = (s.1.obj q).name) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false := by
  unfold onArch at h
  rcases hr : wrClose (wrOf W) (load w s.1, s) with ⟨r, w1, s1⟩
  rw [hr] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, rfl⟩ := h
  unfold wrClose at hr
  obtain ⟨z0, s0, h0, hr⟩ := ok_bind hr
  cases h0
  rw [if_neg (by simp [load, hc])] at hr
  unfold finallyX at hr
  rcases hb : (do
      set_ fun y : Wr O => { y with closed := true }
      wrFinish (wrOf W)
      wrLimits
      wrHeader (wrOf W)
      set_ fun y => { y with files := y.files ++ [y.ref] }
      set_ fun y => { y with names := putName y.names y.info.name y.ref } : M (Wr O × (Zip × U)) Unit) (load w s.1, s) with ⟨r, s2⟩
  rw [hb] at hr
  dsimp only [set_] at hr
  cases hr
  obtain ⟨_, a1, h1, hb⟩ := ok_bind hb
  have i1 := set_ok h1
  obtain ⟨_, a2, h2, hb⟩ := ok_bind hb
  have i2 := inv_finish W a1; rw [h2] at i2
  obtain ⟨_, a3, h3, hb⟩ := ok_bind hb
  have i3 := inv_limits (U := U) (O := O) a2; rw [h3] at i3
  obtain ⟨_, a4, h4, hb⟩ := ok_bind hb
  have i4 := inv_head W a3; rw [h4] at i4
  obtain ⟨_, a5, h5, hb⟩ := ok_bind hb
  have i5 := set_ok h5
  have i6 := set_ok hb
  have i := Rel.trans (Rel.trans i2 i3) i4
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, q1, q2, q3, q4⟩ := i
  subst i6 i5 i1
  dsimp only [load, store] at *
  refine ⟨?_, ?_, fun q => ?_, ?_, rfl⟩
  · rw [r1, r3]
  · rw [r1, r4, r5]
  · refine (obj_set a4.2.1 a4.1.ref q a4.1.info ?_).trans (q3 q)
    rw [r5, r1]; exact (q3 w.ref).symm
  · rw [List.length_set]; exact q4.symm
end
end PyLean.TextLibs.Zm
