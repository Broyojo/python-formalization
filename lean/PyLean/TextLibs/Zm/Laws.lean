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
/-- The same members under the same names, and the same file; every entry that exists keeps its name. -/
def Same (z z' : Zip) : Prop := z'.files = z.files ∧ z'.names = z.names ∧ (∀ r, (z'.obj r).name = (z.obj r).name) ∧ z.objs.length = z'.objs.length ∧ z'.fp.map FpO.id = z.fp.map FpO.id
def QZ (s s' : Zip × U) : Prop := Same s.1 s'.1
instance : Rel (QZ (U := U)) := ⟨fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩, fun h h' => ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun r => (h'.2.2.1 r).trans (h.2.2.1 r), h.2.2.2.1.trans h'.2.2.2.1, h'.2.2.2.2.trans h.2.2.2.2⟩⟩
theorem inv_low (m : M U α) : Inv (QZ (U := U)) (low m) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
theorem inv_lift (x : Py α) : Inv (QZ (U := U)) (lift x) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
theorem inv_self : Inv (QZ (U := U)) (self_ : Z U Zip) := fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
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
theorem inv_setObj (r : Nat) (f : Info → Info) (h : ∀ i, (f i).name = i.name) : Inv (QZ (U := U)) (setObj r f) := fun s => ⟨rfl, rfl, fun q => obj_modify s.1 r q f h, (List.length_modify ..).symm, rfl⟩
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
theorem inv_onObj (r : Nat) (m : M (Info × U) α) (h : Inv QI m) : Inv (QZ (U := U)) (onObj r m) := fun s => ⟨rfl, rfl, fun q => obj_set s.1 r q _ (h (s.1.obj r, s.2)), (List.length_set ..).symm, rfl⟩
variable (W : ZW U O P Mt)
theorem inv_tl (n : String) (f : Nat → M U α) (g : M (Tl × U) α) (h : ∀ t, (g t).2.1.fp = t.1.fp) : Inv (QZ (U := U)) (onSelf n f g) := by
  intro s; unfold onSelf; rw [bind_run]; dsimp only [self_]
  rcases hf : s.1.fp with _ | _ | t
  · exact Rel.refl _
  · exact ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, fun _ => rfl, rfl, ?_⟩
    rw [hf]; exact congrArg some (h (t, s.2))
theorem inv_fpWrite (d : B) : Inv (QZ (U := U)) (fpWrite W d) := by
  unfold fpWrite; refine inv_tl _ _ _ fun t => ?_
  unfold tlWrite
  simp only [bind_run, low, set_, pure_run, self_]
  rcases W.write t.1.fp d t.2 with ⟨_ | _, _⟩ <;> rfl
theorem inv_fpTell : Inv (QZ (U := U)) (fpTell W) := by
  unfold fpTell; exact inv_tl _ _ _ fun t => rfl
theorem inv_fpSeek (p : Int) (w : Option Int) : Inv (QZ (U := U)) (fpSeek W p w) := by
  unfold fpSeek; exact inv_tl _ _ _ fun t => rfl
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
    s'.1.files = s.1.files ++ [w.ref] ∧ s'.1.names = putName s.1.names (s.1.obj w.ref).name w.ref ∧ (∀ q, (s'.1.obj q).name = (s.1.obj q).name) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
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
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, q1, q2, q3, q4, q5⟩ := i
  subst i6 i5 i1
  dsimp only [load, store] at *
  refine ⟨?_, ?_, fun q => ?_, ?_, rfl, q5⟩
  · rw [r1, r3]
  · rw [r1, r4, r5]
  · refine (obj_set a4.2.1 a4.1.ref q a4.1.info ?_).trans (q3 q)
    rw [r5, r1]; exact (q3 w.ref).symm
  · rw [List.length_set]; exact q4.symm

theorem inv_make (c : Int) (l : Option Int) : Inv (QZ (U := U)) (getCompressor (wrOf W).mods (wrOf W).make c l) := by
  unfold getCompressor
  repeat' first
    | exact inv_pure _
    | exact inv_raise _
    | refine inv_bind (inv_low _) fun _ => ?_
    | refine inv_bind (fun _ => Rel.refl _) fun _ => ?_
    | refine inv_ite ?_ ?_
    | split
/-- What holds of every value that `m` can give -/
def Post {S α : Type} (P : α → Prop) (m : M S α) : Prop := ∀ s a s', m s = (.ok a, s') → P a
theorem post_bind {S α β : Type} {P : β → Prop} {m : M S α} {f : α → M S β} (h : ∀ a, Post P (f a)) : Post P (m >>= f) := by
  intro s b t e; obtain ⟨a, s', -, e⟩ := ok_bind e; exact h a s' b t e
theorem post_ite {S α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : M S α} (h : Post P a) (h' : Post P b) : Post P (if c then a else b) := by split <;> assumption
theorem post_raise {S α : Type} {P : α → Prop} (e : PyExc) : Post P (raise e : M S α) := by intro s a s' h; cases h
/-- A new writer has the entry that it was given, and is open; the archive keeps its members. -/
theorem wrInit_ok (a : Nat × Arch) (b : Nat × Info) (z6 : Bool) (s : Wr O × (Zip × U)) : (wrInit (wrOf W) a b z6 s).2.1.ref = b.1 ∧ (wrInit (wrOf W) a b z6 s).2.1.closed = s.1.closed ∧ QZ s.2 (wrInit (wrOf W) a b z6 s).2.2 := by
  have q := inv_make W b.2.ctype b.2.level s.2
  unfold wrInit
  simp only [bind_run, set_, self_, low]
  rcases h : getCompressor (wrOf W).mods (wrOf W).make b.2.ctype b.2.level s.2 with ⟨e | c, s'⟩ <;> rw [h] at q <;> exact ⟨rfl, rfl, q⟩
theorem inv_new (a : Nat × Arch) (b : Nat × Info) (z6 : Bool) : Inv (QZ (U := U)) (within ({ info := {} } : Wr O) (wrInit (wrOf W) a b z6)) := by
  intro s
  have q := (wrInit_ok W a b z6 (({ info := {} } : Wr O), s)).2.2
  unfold within
  rcases h : wrInit (wrOf W) a b z6 (({ info := {} } : Wr O), s) with ⟨e | c, s'⟩ <;> rw [h] at q <;> exact q
theorem post_new (a : Nat × Arch) (b : Nat × Info) (z6 : Bool) : Post (fun x : Unit × Wr O => x.2.ref = b.1 ∧ x.2.closed = false) (within ({ info := {} } : Wr O) (wrInit (wrOf W) a b z6)) := by
  intro s x s' h
  have q := wrInit_ok W a b z6 (({ info := {} } : Wr O), s)
  unfold within at h
  rcases h' : wrInit (wrOf W) a b z6 (({ info := {} } : Wr O), s) with ⟨e | c, w, t⟩ <;> rw [h'] at q h
  · cases h
  · cases h; exact ⟨q.1, q.2.1⟩
theorem ready_same (r : Nat) : Inv (QZ (U := U)) (ready r) := by
  unfold ready
  repeat' first
    | refine inv_bind inv_self fun _ => ?_
    | exact inv_setObj _ _ fun _ => rfl
    | refine inv_bind (inv_setObj _ _ fun _ => rfl) fun _ => ?_
    | exact inv_pure _
    | refine inv_ite ?_ ?_
theorem start_same (r : Nat) (x : Bool) : Inv (QZ (U := U)) (startEntry W r x) := by
  unfold startEntry
  refine inv_bind (inv_fpTell W) fun p => inv_bind (inv_setObj _ _ fun _ => rfl) fun _ => inv_bind (inv_check W _) fun _ => inv_bind (inv_set _ fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩) fun _ => ?_
  exact inv_bind (inv_onObj _ _ (inv_header _)) fun h => inv_bind (inv_fpWrite W _) fun _ => inv_bind (inv_set _ fun _ => ⟨rfl, rfl, fun _ => rfl, rfl, rfl⟩) fun _ => inv_bind inv_self fun z => inv_bind (inv_new W _ _ _) fun _ => inv_pure _
theorem start_ref (r : Nat) (x : Bool) : Post (fun w : Wr O => w.ref = r ∧ w.closed = false) (startEntry W r x) := by
  unfold startEntry
  refine post_bind fun _ => post_bind fun _ => post_bind fun _ => post_bind fun _ => post_bind fun _ => post_bind fun _ => post_bind fun _ => post_bind fun z => ?_
  intro s w s' h
  obtain ⟨a, t, h1, h⟩ := ok_bind h
  have := post_new W _ _ _ _ _ _ h1
  cases h; exact this
/-- `_open_to_write` changes no member. -/
theorem open_same (r : Nat) (f : Bool) : Inv (QZ (U := U)) (openWrite W r f) := by
  unfold openWrite
  have h1 : ∀ x : Bool, Inv (QZ (U := U)) (startEntry W r x) := start_same W r
  repeat' first
    | with_reducible exact h1 _
    | with_reducible refine inv_bind inv_self fun _ => ?_
    | with_reducible refine inv_bind (ready_same _) fun _ => ?_
    | with_reducible refine inv_bind (inv_fpSeek W _ _) fun _ => ?_
    | with_reducible refine inv_bind (inv_raise _) fun _ => ?_
    | with_reducible refine inv_bind (inv_lift _) fun _ => ?_
    | with_reducible refine inv_bind (inv_pure _) fun _ => ?_
    | with_reducible refine inv_ite ?_ ?_
theorem open_ref (r : Nat) (f : Bool) : Post (fun w : Wr O => w.ref = r ∧ w.closed = false) (openWrite W r f) := by
  unfold openWrite
  repeat' first
    | exact start_ref W r _
    | refine post_bind fun _ => ?_
    | refine post_ite ?_ ?_
/-- What the body of a `with` on a writer must keep -/
def QV (s s' : Wr O × (Zip × U)) : Prop := s'.1.ref = s.1.ref ∧ s'.1.closed = s.1.closed ∧ QZ s.2 s'.2
instance : Rel (QV (U := U) (O := O)) := ⟨fun _ => ⟨rfl, rfl, Rel.refl _⟩, fun h h' => ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, Rel.trans h.2.2 h'.2.2⟩⟩
/-- One writer from `open` to `close`, without an exception: its entry is a member, behind the others. -/
theorem writer_ok {r : Nat} {body : M (Wr O × (Zip × U)) α} (hb : Inv QV body) {a : α} {s s' : Zip × U} (h : withWriter W r body s = (.ok a, s')) :
    s'.1.files = s.1.files ++ [r] ∧ s'.1.names = putName s.1.names (s.1.obj r).name r ∧ (∀ q, (s'.1.obj q).name = (s.1.obj q).name) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
  unfold withWriter at h
  obtain ⟨w, s1, h1, h⟩ := ok_bind h
  obtain ⟨hr, hc⟩ := open_ref W r false _ _ _ h1
  have i1 := open_same W r false s; rw [h1] at i1
  obtain ⟨⟨b, w3⟩, s3, h2, h⟩ := ok_bind h
  cases h
  unfold within at h2
  unfold finallyX at h2
  have i2 := hb (w, s1)
  rcases hx : body (w, s1) with ⟨rb, w2, s2⟩
  rw [hx] at h2 i2
  dsimp only at h2
  rcases hy : onArch (wrClose (wrOf W)) (w2, s2) with ⟨rc, w4, s4⟩
  rw [hy] at h2
  rcases rc with e | ⟨⟩
  · cases h2
  · rcases rb with e | b'
    · cases h2
    · cases h2
      obtain ⟨r1, r2, q⟩ := i2
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := close_ok W (r2.trans hc) hy
      obtain ⟨q1, q2, q3, q4, q5⟩ : Same s.1 s2.1 := Rel.trans (Q := QZ (U := U)) i1 q
      rw [r1, hr] at c1 c2
      exact ⟨by rw [c1, q1], by rw [c2, q2, q3], fun q => (c3 q).trans (q3 q), c4.trans q4.symm, c5, c6.trans q5⟩

/-! ### The laws -/

theorem lookup_put (d : List (T × Nat)) (k m : T) (v : Nat) : (putName d k v).lookup m = if m = k then some v else d.lookup m := by
  have ha : ∀ d : List (T × Nat), d.any (·.1 == k) = false → (d ++ [(k, v)]).lookup m = if m = k then some v else d.lookup m := by
    intro d
    induction d with
    | nil =>
      intro _
      by_cases h : m = k
      · simp [List.lookup, h]
      · have : (m == k) = false := by simpa using h
        simp [List.lookup, h, this]
    | cons p d ih =>
      intro h
      obtain ⟨a, b⟩ := p
      simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
      by_cases hm : m = a
      · subst hm; simp [List.lookup, h.1]
      · have : (m == a) = false := by simpa using hm
        simp only [List.cons_append, List.lookup, this, ih h.2]
  have hb : ∀ d : List (T × Nat), d.any (·.1 == k) = true → (d.map fun p => if p.1 = k then (k, v) else p).lookup m = if m = k then some v else d.lookup m := by
    intro d
    induction d with
    | nil => intro h; simp at h
    | cons p d ih =>
      intro h
      obtain ⟨a, b⟩ := p
      by_cases hk : a = k
      · subst hk
        by_cases hm : m = a
        · subst hm; simp [List.lookup]
        · have hf : (m == a) = false := by simpa using hm
          simp only [List.map_cons, if_true, List.lookup, hf, if_neg hm]
          by_cases hd : d.any (·.1 == a) = true
          · rw [ih hd, if_neg hm]
          · have : (d.map fun p => if p.1 = a then (a, v) else p) = d := by
              refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id d)
              rw [if_neg fun h => hd (List.any_eq_true.2 ⟨p, hp, by simpa using h⟩)]; rfl
            rw [this]
      · have hd : d.any (·.1 == k) = true := by simpa [hk] using h
        simp only [List.map_cons, if_neg hk, List.lookup]
        by_cases hm : m = a
        · subst hm; simp [hk]
        · have hf : (m == a) = false := by simpa using hm
          simp only [hf]; exact ih hd
  unfold putName
  by_cases h : d.any (·.1 == k) = true
  · rw [if_pos h]; exact hb d h
  · rw [if_neg h]; exact ha d (Bool.eq_false_iff.2 h)
/-- Every member is an entry that exists. -/
def Sound (z : Zip) : Prop := ∀ q ∈ z.files, q < z.objs.length
def namesOf (z : Zip) : List T := z.files.map fun q => (z.obj q).name
/-- `f` is `writestr`. If it raises nothing, in whatever world: there is one member more, at the end, which is the entry that was given, or for a name a new one with the name as `ZipInfo` cleans it. The others keep their place and name, also one of the same name; `getinfo` gives the new one for its name, and for any other name what it gave before;
and the archive has the same file and is not being written any more. -/
def MemberLaw (f : ∀ {U O P Mt : Type}, ZW U O P Mt → T ⊕ Nat → T ⊕ B → Option Int → Option Int → Z U Unit) : Prop :=
  ∀ (U O P Mt : Type) (W : ZW U O P Mt) t d c l (s s' : Zip × U), Sound s.1 → (∀ q, t = .inr q → q < s.1.objs.length) → f W t d c l s = (.ok (), s') →
    let r := match t with | .inr q => q | .inl _ => s.1.objs.length
    let n := match t with | .inr q => (s.1.obj q).name | .inl n => sanitize W.os n
    Sound s'.1 ∧ s'.1.files = s.1.files ++ [r] ∧ (namelist s').1 = .ok (namesOf s.1 ++ [n]) ∧ (getinfo n s').1 = .ok r ∧ (∀ m, m ≠ n → (getinfo m s').1 = (getinfo m s).1) ∧ s'.1.objs.length = (match t with | .inr _ => s.1.objs.length | .inl _ => s.1.objs.length + 1) ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id
variable (W : ZW U O P Mt)
theorem getinfo_one (m : T) (s : Zip × U) : (getinfo m s).1 = match s.1.names.lookup m with | some r => .ok r | none => .error (.keyError (str (cs "There is no item named " ++ PyLean.UnicodeObj.unicodeRepr m ++ cs " in the archive"))) := by
  unfold getinfo; rw [bind_run]; dsimp only [self_]; cases s.1.names.lookup m <;> rfl
theorem new_name {o : Os} {n : T} {u u' : U} {i : Info} (h : newInfo o n u = (.ok i, u')) : i.name = sanitize o n := by
  have h1 : (newInfo o n u).1.map (·.name) = .ok (sanitize o n) := by
    unfold newInfo; rw [bind_run]; unfold within initInfo; cases hw : o.win <;> simp [bind_run, set_, pure_run, hw, Except.map]
  rw [h] at h1; simpa [Except.map] using h1
theorem for_name (D : DateW U Mt) (c : Int) (l : Option Int) (s : Info × U) : (forArchive D c l s).2.1.name = s.1.name := by
  have hl : ∀ {α : Type} (m : M U α), Inv (QI (U := U)) (low m) := fun _ _ => rfl
  have hs : Inv (QI (U := U)) (self_ : M (Info × U) Info) := fun _ => rfl
  have ht : ∀ f : Info → Info, (∀ i, (f i).name = i.name) → Inv (QI (U := U)) (set_ f) := fun f h s => h s.1
  have : Inv (QI (U := U)) (forArchive D c l) := by
    unfold forArchive
    repeat' first
      | exact ht _ fun _ => rfl
      | refine inv_bind (ht _ fun _ => rfl) fun _ => ?_
      | refine inv_bind (hl _) fun _ => ?_
      | refine inv_bind hs fun _ => ?_
      | refine inv_ite ?_ ?_
      | exact inv_pure _
  exact this s
theorem at_ok {r : Nat} {d : B} {c l : Option Int} {s s' : Zip × U} (h : writestrAt W r d c l s = (.ok (), s')) :
    s'.1.files = s.1.files ++ [r] ∧ s'.1.names = putName s.1.names (s.1.obj r).name r ∧ (∀ q, (s'.1.obj q).name = (s.1.obj q).name) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
  unfold writestrAt at h
  have hw : Inv (QZ (U := U)) (canWrite "." : Z U Unit) := by
    unfold canWrite
    repeat' first
      | exact inv_pure _
      | exact inv_raise _
      | refine inv_bind inv_self fun _ => ?_
      | refine inv_bind (inv_raise _) fun _ => ?_
      | refine inv_ite ?_ ?_
  obtain ⟨_, s1, h1, h⟩ := ok_bind h
  have i1 := hw s; rw [h1] at i1
  have fin : ∀ s2 : Zip × U, QZ s s2 → (do
      setObj r fun i => { i with fsize := d.length }
      withLock W (withWriter W r do let _ ← onArch (wrWrite (wrOf W) (.ok d))) : Z U Unit) s2 = (.ok (), s') →
      s'.1.files = s.1.files ++ [r] ∧ s'.1.names = putName s.1.names (s.1.obj r).name r ∧ (∀ q, (s'.1.obj q).name = (s.1.obj q).name) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
    intro s2 i2 h
    obtain ⟨_, s3, h3, h⟩ := ok_bind h
    have i3 := inv_setObj (U := U) r (fun i => { i with fsize := d.length }) (fun _ => rfl) s2; rw [h3] at i3
    unfold withLock at h
    obtain ⟨_, s4, h4, h⟩ := ok_bind h
    have i4 := inv_low (U := U) W.enter s3; rw [h4] at i4
    unfold finallyX at h
    rcases hx : withWriter W r (do let _ ← onArch (wrWrite (wrOf W) (.ok d))) s4 with ⟨x, s5⟩
    rw [hx] at h; dsimp only at h
    have i6 := inv_low (U := U) W.exit s5
    rcases hy : low W.exit s5 with ⟨e | _, s6⟩ <;> rw [hy] at h i6
    · cases h
    · rcases x with e | ⟨⟩
      · cases h
      · cases h
        have hbody : Inv (QV (U := U) (O := O)) (do let _ ← onArch (wrWrite (wrOf W) (.ok d))) := by
          refine inv_bind ?_ fun _ => inv_pure _
          intro x
          have q := inv_write W (.ok d) (load x.1 x.2.1, x.2)
          unfold onArch
          rcases hr : wrWrite (wrOf W) (.ok d) (load x.1 x.2.1, x.2) with ⟨a, w1, t⟩
          rw [hr] at q
          obtain ⟨⟨r1, r2, r3, r4, r5⟩, q1, q2, q3, q4, q5⟩ := q
          dsimp only [load] at r1 r2 r3 r4 r5
          have q1' : t.1.files = x.2.1.files := q1
          have q2' : t.1.names = x.2.1.names := q2
          have q3' : ∀ q, (t.1.obj q).name = (x.2.1.obj q).name := q3
          have eobj : (store w1 t.1).objs = t.1.objs.set w1.ref w1.info := rfl
          have hi : w1.info.name = (t.1.obj w1.ref).name := by rw [r5, r1]; exact (q3' x.1.ref).symm
          exact ⟨r1, r2, r3, r4, fun q => (obj_set t.1 w1.ref q w1.info hi).trans (q3' q), q4.trans (by show _ = (t.1.objs.set w1.ref w1.info).length; rw [List.length_set]), q5⟩
        obtain ⟨c1, c2, c3, c4, c5, c6⟩ := writer_ok W hbody hx
        obtain ⟨q1, q2, q3, q4, q5⟩ : Same s.1 s4.1 := Rel.trans (Q := QZ (U := U)) (Rel.trans i2 i3) i4
        obtain ⟨p1, p2, p3, p4, p5⟩ := i6
        have hw' : s'.1.writing = s5.1.writing := by
          have := congrArg (fun x => x.2.1.writing) hy; exact this.symm
        refine ⟨by rw [p1, c1, q1], by rw [p2, c2, q2, q3], fun q => (p3 q).trans ((c3 q).trans (q3 q)), p4.symm.trans (c4.trans q4.symm), hw'.trans c5, p5.trans (c6.trans q5)⟩
  have hset : ∀ (f : Info → Info), (∀ i, (f i).name = i.name) → ∀ {t t' : Zip × U}, QZ s t → setObj r f t = (.ok (), t') → QZ s t' := by
    intro f hf t t' q e
    have i := inv_setObj (U := U) r f hf t; rw [e] at i; exact Rel.trans q i
  rcases c with _ | c <;> rcases l with _ | l <;> dsimp only at h
  · exact fin _ i1 h
  · obtain ⟨_, s3, h3, h⟩ := ok_bind h
    have e := hset (fun i => { i with level := some l }) (fun _ => rfl) i1 h3
    exact fin _ e h
  · obtain ⟨_, s2, h2, h⟩ := ok_bind h
    have e := hset (fun i => { i with ctype := c }) (fun _ => rfl) i1 h2
    exact fin _ e h
  · obtain ⟨_, s2, h2, h⟩ := ok_bind h
    have e := hset (fun i => { i with ctype := c }) (fun _ => rfl) i1 h2
    obtain ⟨_, s3, h3, h⟩ := ok_bind h
    have e := hset (fun i => { i with level := some l }) (fun _ => rfl) e h3
    exact fin _ e h
theorem names_same {z z' : Zip} (hf : ∀ q ∈ z.files, (z'.obj q).name = (z.obj q).name) : (z.files.map fun q => (z'.obj q).name) = namesOf z := List.map_congr_left hf
theorem member_law : MemberLaw writestr := by
  intro U O P Mt W t d c l s s' hs hq h
  have old : ∀ (q : Nat) (b : B), q < s.1.objs.length → writestrAt W q b c l s = (.ok (), s') →
      Sound s'.1 ∧ s'.1.files = s.1.files ++ [q] ∧ (namelist s').1 = .ok (namesOf s.1 ++ [(s.1.obj q).name]) ∧ (getinfo (s.1.obj q).name s').1 = .ok q ∧ (∀ m, m ≠ (s.1.obj q).name → (getinfo m s').1 = (getinfo m s).1) ∧ s'.1.objs.length = s.1.objs.length ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
    intro q b hlt h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := at_ok W h
    refine ⟨?_, h1, ?_, ?_, ?_, h4, h5, h6⟩
    · intro p hp; rw [h1, List.mem_append, List.mem_singleton] at hp; rw [h4]
      rcases hp with hp | rfl
      · exact hs p hp
      · exact hlt
    · show Except.ok (s'.1.files.map fun q => (s'.1.obj q).name) = _
      rw [h1, List.map_append, names_same fun q _ => h3 q, List.map_singleton, h3]
    · rw [getinfo_one, h2, lookup_put, if_pos rfl]
    · intro m hm; rw [getinfo_one, getinfo_one, h2, lookup_put, if_neg hm]
  have new : ∀ (n : T) (b : B), (do let r ← freshInfo W n; writestrAt W r b c l : Z U Unit) s = (.ok (), s') →
      Sound s'.1 ∧ s'.1.files = s.1.files ++ [s.1.objs.length] ∧ (namelist s').1 = .ok (namesOf s.1 ++ [sanitize W.os n]) ∧ (getinfo (sanitize W.os n) s').1 = .ok s.1.objs.length ∧ (∀ m, m ≠ sanitize W.os n → (getinfo m s').1 = (getinfo m s).1) ∧ s'.1.objs.length = s.1.objs.length + 1 ∧ s'.1.writing = false ∧ s'.1.fp.map FpO.id = s.1.fp.map FpO.id := by
    intro n b h
    obtain ⟨r, s2, h2, h⟩ := ok_bind h
    have fr : ∃ i u, i.name = sanitize W.os n ∧ r = s.1.objs.length ∧ s2 = ({ s.1 with objs := s.1.objs ++ [i] }, u) := by
      unfold freshInfo at h2
      obtain ⟨i, t1, e1, h2⟩ := ok_bind h2
      obtain ⟨z, t2, e2, h2⟩ := ok_bind h2
      cases e2
      obtain ⟨⟨⟨⟩, j⟩, t3, e3, h2⟩ := ok_bind h2
      unfold low at e1 e3
      simp only [Prod.mk.injEq] at e1 e3
      obtain ⟨e1, rfl⟩ := e1
      obtain ⟨e3, rfl⟩ := e3
      have n1 : i.name = sanitize W.os n := new_name (Prod.ext e1 rfl)
      have n2 : j.name = i.name := by
        have q := for_name W.date s.1.compression s.1.level (i, (newInfo W.os n s.2).2)
        unfold within at e3
        dsimp only at e3
        rcases hx : forArchive W.date s.1.compression s.1.level (i, (newInfo W.os n s.2).2) with ⟨e | a, k, u⟩ <;> rw [hx] at e3 q
        · cases e3
        · cases e3; exact q
      cases h2
      exact ⟨j, _, n2.trans n1, rfl, rfl⟩
    obtain ⟨i, u, hn, rfl, rfl⟩ := fr
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := at_ok W h
    have o1 : ({ s.1 with objs := s.1.objs ++ [i] } : Zip).obj s.1.objs.length = i := by simp [Zip.obj]
    have o2 : ∀ q ∈ s.1.files, ({ s.1 with objs := s.1.objs ++ [i] } : Zip).obj q = s.1.obj q := by
      intro q hq; have := hs q hq; simp [Zip.obj, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    dsimp only at h1 h2 h3 h4
    rw [o1, hn] at h2
    have hl : s'.1.objs.length = s.1.objs.length + 1 := by rw [h4]; simp
    refine ⟨?_, h1, ?_, ?_, ?_, hl, h5, h6⟩
    · intro p hp; rw [h1, List.mem_append, List.mem_singleton] at hp; rw [hl]
      rcases hp with hp | rfl
      · exact Nat.lt_succ_of_lt (hs p hp)
      · exact Nat.lt_succ_self _
    · show Except.ok (s'.1.files.map fun q => (s'.1.obj q).name) = _
      rw [h1, List.map_append, names_same fun q hq => by rw [h3 q, o2 q hq], List.map_singleton, h3, o1, hn]
    · rw [getinfo_one, h2, lookup_put, if_pos rfl]
    · intro m hm; rw [getinfo_one, getinfo_one, h2, lookup_put, if_neg hm]
  unfold writestr at h
  rcases d with d | d <;> rcases t with n | q <;> dsimp only at h
  · obtain ⟨b, s1, h1, h⟩ := ok_bind h
    cases hb : encUtf8 d <;> rw [hb] at h1 <;> cases h1
    exact new n _ h
  · obtain ⟨b, s1, h1, h⟩ := ok_bind h
    cases hb : encUtf8 d <;> rw [hb] at h1 <;> cases h1
    exact old q _ (hq q rfl) h
  · exact new n d h
  · exact old q d (hq q rfl) h

/-! ### One writer at a time -/

/-- `m` raises `e` and calls nothing; the archive is as it was. -/
def Refused {S α : Type} (m : M S α) (e : PyExc) (s : S) : Prop := m s = (.error e, s)
/-- `m` raises `e`, and the archive has at most entries more that are no members of it. -/
def Turned (m : Z U α) (e : PyExc) (s : Zip × U) : Prop := (m s).1 = .error e ∧ ∃ l, (m s).2.1 = { s.1 with objs := s.1.objs ++ l }
def twoWriters : PyExc := .valueError "Can't write to the ZIP file while there is another write handle open on it. Close the first handle before opening another."
/-- While a writer is open (`_writing`, and there is a file): `close` and with it `__exit__` and `__del__`, `open` of an entry in either mode, `writestr` of an entry, `mkdir` of an entry that is a directory and `write` raise ValueError with the text of each, call nothing and change nothing. `writestr` and `open(name, 'w')` of a name do the same but for the new entry, which nobody has. For the modes 'w' of `open` the option force_zip64 is off, or the archive allows 64-bit records; the clock may raise first in `writestr` of a name. -/
def BusyLaw (cl : ∀ {U O P Mt : Type}, ZW U O P Mt → Z U Unit) : Prop := ∀ (U O P Mt : Type) (W : ZW U O P Mt) (s : Zip × U), s.1.writing = true → s.1.fp ≠ none →
  Refused (cl W) (.valueError "Can't close the ZIP file while there is an open writing handle on it. Close the writing handle before closing the zip.") s ∧
  (∀ r p, Refused (openR W (.info r) p) busyRead s) ∧
  (∀ r f, (f = true → s.1.allow64 = true) → Refused (openWrite W r f) twoWriters s) ∧
  (∀ n f, (f = true → s.1.allow64 = true) → Turned (zOpen W (.name n) (cs "w") .none_ f) twoWriters s) ∧
  (∀ r (d : B) c l, Refused (writestr W (.inr r) (.inr d) c l) (busyWrite ".") s) ∧
  (∀ n (d : B) c l, Turned (writestr W (.inl n) (.inr d) c l) (busyWrite ".") s ∨ ∃ e, (freshInfo W n s).1 = .error e ∧ (writestr W (.inl n) (.inr d) c l s).1 = .error e ∧ (writestr W (.inl n) (.inr d) c l s).2.1 = s.1) ∧
  (∀ r m, isDir W.os (s.1.obj r) = true → Refused (zMkdir W (.info r) m) (busyWrite ".") s) ∧
  ∀ fuel file a c l, Refused (zWrite W fuel file a c l) (busyWrite "") s
/-- `close` of a writer that is open, whatever happens in it: after it the archive is not being written, and has the same file, so that `writestr`, `mkdir` and `write` are not refused; a second `close` of the writer does nothing. -/
def FreeLaw (cl : ∀ {U O : Type}, WrW U O → Y U O Unit) : Prop := ∀ (U O P Mt : Type) (W : ZW U O P Mt) (w : Wr O) (s : Zip × U), w.closed = false → 
  let s' := (onArch (cl (wrOf W)) (w, s)).2
  s'.2.1.writing = false ∧ s'.2.1.fp.map FpO.id = s.1.fp.map FpO.id ∧ (s.1.fp ≠ none → ∀ dot, canWrite dot s'.2 = (.ok (), s'.2)) ∧ s'.1.closed = true ∧ (cl (wrOf W) s').1 = .ok () ∧ (cl (wrOf W) s').2 = s'
theorem can_busy (dot : String) (s : Zip × U) (hw : s.1.writing = true) (hf : s.1.fp ≠ none) : canWrite dot s = (.error (busyWrite dot), s) := by
  unfold canWrite; simp [bind_run, self_, hw, hf, raise, pure_run]
theorem can_free (dot : String) (s : Zip × U) (hw : s.1.writing = false) (hf : s.1.fp ≠ none) : canWrite dot s = (.ok (), s) := by
  unfold canWrite; simp [bind_run, self_, hw, hf, raise, pure_run]
theorem self_bind {C V β : Type} {f : C → M (C × V) β} (s : C × V) : (self_ >>= f) s = f s.1 s := rfl
theorem pure_bind' {S α β : Type} {a : α} {f : α → M S β} (s : S) : ((pure a : M S α) >>= f) s = f a s := rfl
theorem new_ok (o : Os) (n : T) (u : U) : ∃ i, newInfo o n u = (.ok i, u) := by
  unfold newInfo; rw [bind_run]; unfold within initInfo; cases hw : o.win <;> simp [bind_run, set_, pure_run, hw]
theorem err_bind {S α β : Type} {m : M S α} {f : α → M S β} {s t : S} {e : PyExc} (h : m s = (.error e, t)) : (m >>= f) s = (.error e, t) := by rw [bind_run, h]
theorem ok_step {S α β : Type} {m : M S α} {f : α → M S β} {s t : S} {a : α} (h : m s = (.ok a, t)) : (m >>= f) s = f a t := by rw [bind_run, h]
theorem write_busy (r : Nat) (f : Bool) (s : Zip × U) (hw : s.1.writing = true) (h : f = true → s.1.allow64 = true) : openWrite W r f s = (.error twoWriters, s) := by
  unfold openWrite
  rw [self_bind]
  have : ¬(f = true ∧ s.1.allow64 = false) := by rintro ⟨a, b⟩; rw [h a] at b; cases b
  dsimp only
  rw [if_neg this, if_pos hw]; exact err_bind rfl
theorem at_busy (r : Nat) (d : B) (c l : Option Int) (s : Zip × U) (hw : s.1.writing = true) (hf : s.1.fp ≠ none) : writestrAt W r d c l s = (.error (busyWrite "."), s) := by
  unfold writestrAt; exact err_bind (can_busy "." s hw hf)
theorem busy_law : BusyLaw zClose := by
  intro U O P Mt W s hw hf
  refine ⟨?_, ?_, fun r f h => write_busy W r f s hw h, ?_, ?_, ?_, ?_, ?_⟩
  · show zClose W s = _
    unfold zClose
    rw [self_bind]; dsimp only
    rw [if_neg hf, if_pos hw]; exact err_bind rfl
  · intro r p; unfold Refused openR
    rw [self_bind]; dsimp only
    rw [if_neg hf, pure_bind', self_bind, if_pos hw]; exact err_bind rfl
  · intro n f h
    unfold Turned zOpen
    rw [if_neg (by decide)]; dsimp only
    rw [if_neg (by simp [Pwd.truth]), if_neg (by decide), self_bind, if_neg hf]
    obtain ⟨i, hi⟩ := new_ok W.os n s.2
    have hl : (low (newInfo W.os n) : Z U Info) s = (.ok i, s) := by unfold low; rw [hi]
    rw [ok_step hl, self_bind]
    have hb := write_busy W s.1.objs.length f ({ s.1 with objs := s.1.objs ++ [{ i with ctype := s.1.compression, level := s.1.level }] }, s.2) hw h
    refine ⟨?_, [{ i with ctype := s.1.compression, level := s.1.level }], ?_⟩
    · exact congrArg Prod.fst (err_bind (f := fun w => pure (Handle.wr w)) hb)
    · exact congrArg (fun x => x.2.1) (err_bind (f := fun w => pure (Handle.wr w)) hb)
  · intro r d c l; exact at_busy W r d c l s hw hf
  · intro n d c l
    unfold writestr; dsimp only
    show Turned (do let r ← freshInfo W n; writestrAt W r d c l) _ s ∨ _
    obtain ⟨i, hi⟩ := new_ok W.os n s.2
    have hl : (low (newInfo W.os n) : Z U Info) s = (.ok i, s) := by unfold low; rw [hi]
    rcases hx : within i (forArchive W.date s.1.compression s.1.level) s.2 with ⟨e | ⟨⟨⟩, j⟩, u⟩
    · have hf' : freshInfo W n s = (.error e, s.1, u) := by
        unfold freshInfo; rw [ok_step hl, self_bind]; refine err_bind ?_; unfold low; rw [hx]
      refine .inr ⟨e, by rw [hf'], ?_, ?_⟩
      · exact congrArg Prod.fst (err_bind (f := fun r => writestrAt W r d c l) hf')
      · exact congrArg (fun x => x.2.1) (err_bind (f := fun r => writestrAt W r d c l) hf')
    · have hf' : freshInfo W n s = (.ok s.1.objs.length, { s.1 with objs := s.1.objs ++ [j] }, u) := by
        unfold freshInfo; rw [ok_step hl, self_bind]; refine (ok_step (t := (s.1, u)) (a := ((), j)) ?_).trans rfl; unfold low; rw [hx]
      have hb := at_busy W s.1.objs.length d c l ({ s.1 with objs := s.1.objs ++ [j] }, u) hw hf
      refine .inl ⟨?_, [j], ?_⟩
      · rw [ok_step hf', hb]
      · rw [ok_step hf', hb]
  · intro r m h; unfold Refused zMkdir; dsimp only
    rw [self_bind, if_neg (by rw [h]; decide)]
    rw [pure_bind']; unfold mkdirAt; exact err_bind (can_busy "." s hw hf)
  · intro fuel file a c l; exact err_bind (can_busy "" s hw hf)
/-- What each step of a writer's `close` keeps -/
def QF (s s' : Wr O × (Zip × U)) : Prop := s'.1.closed = s.1.closed ∧ s'.2.1.fp.map FpO.id = s.2.1.fp.map FpO.id
instance : Rel (QF (U := U) (O := O)) := ⟨fun _ => ⟨rfl, rfl⟩, fun h h' => ⟨h'.1.trans h.1, h'.2.trans h.2⟩⟩
theorem QW.toF {m : M (Wr O × (Zip × U)) α} (h : Inv QW m) : Inv QF m := fun s => ⟨(h s).1.2.1, (h s).2.2.2.2.2⟩
theorem free_law : FreeLaw wrClose := by
  intro U O P Mt W w s hc
  have hin : Inv (QF (U := U) (O := O)) (do
      wrFinish (wrOf W)
      wrLimits
      wrHeader (wrOf W)
      set_ fun y => { y with files := y.files ++ [y.ref] }
      set_ fun y => { y with names := putName y.names y.info.name y.ref }) :=
    inv_bind (QW.toF (inv_finish W)) fun _ => inv_bind (QW.toF inv_limits) fun _ => inv_bind (QW.toF (inv_head W)) fun _ => inv_bind (fun _ => ⟨rfl, rfl⟩) fun _ => fun _ => ⟨rfl, rfl⟩
  have key : (wrClose (wrOf W) (load w s.1, s)).2.1.closed = true ∧ (wrClose (wrOf W) (load w s.1, s)).2.1.writing = false ∧ (wrClose (wrOf W) (load w s.1, s)).2.2.1.fp.map FpO.id = s.1.fp.map FpO.id := by
    unfold wrClose
    rw [self_bind, if_neg (by simp [load, hc])]
    unfold finallyX
    have q := hin ({ load w s.1 with closed := true }, s)
    rw [bind_run]
    dsimp only [set_] at q ⊢
    generalize (do
      wrFinish (wrOf W)
      wrLimits
      wrHeader (wrOf W)
      (fun s => (Except.ok (), ({ s.1 with files := s.1.files ++ [s.1.ref] } : Wr O), s.2) : M (Wr O × (Zip × U)) Unit)
      (fun s => (Except.ok (), ({ s.1 with names := putName s.1.names s.1.info.name s.1.ref } : Wr O), s.2) : M (Wr O × (Zip × U)) Unit) : M (Wr O × (Zip × U)) Unit) ({ load w s.1 with closed := true }, s) = x at q ⊢
    rcases x with ⟨r, w2, t⟩
    exact ⟨q.1, rfl, q.2⟩
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k2, k3, fun hf dot => can_free dot _ k2 ?_, k1, ?_⟩
  · intro h
    have h' : (wrClose (wrOf W) (load w s.1, s)).2.2.1.fp = none := h
    rw [h'] at k3
    cases hz : s.1.fp with
    | none => exact hf hz
    | some x => rw [hz] at k3; cases k3
  · have : ∀ x : Wr O × (Zip × U), x.1.closed = true → wrClose (wrOf W) x = (.ok (), x) := by
      intro x hx; unfold wrClose; rw [self_bind, if_pos hx]; rfl
    exact Prod.ext_iff.1 (this (onArch (wrClose (wrOf W)) (w, s)).2 k1)
end
end PyLean.TextLibs.Zm
