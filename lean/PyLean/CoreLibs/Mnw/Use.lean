import PyLean.CoreLibs.Mnw.Proofs

/-! The laws leave one answer: a function that has the law gives what the mirror gives, for every argument and state. -/

namespace PyLean.CoreLibs.Mnw
open PyLean.CoreLibs.Flp (Exc T cs)

variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
omit [DecidableEq O] in
theorem defInit_det (d : Nat) (s : St O S) : F.defInit d s = defInit_ d s := by
  by_cases h : (s.heads d).index = 0
  · obtain ⟨g, a, b, c⟩ := (q.defInit d s).2 h; obtain ⟨g', a', b', c'⟩ := (law.defInit d s).2 h
    have : g = g' := by
      funext x; by_cases k : x = d
      · rw [k, b, b']
      · rw [c x k, c' x k]
    rw [a, this]; exact a'.symm
  · exact ((q.defInit d s).1 h).trans ((law.defInit d s).1 h).symm
theorem dictWatcher_det (m : Bool) (d : O) (n : Option O) (s : St O S) : F.dictWatcher W m d n s = dictWatcher_ W m d n s := by
  rcases Classical.em (m = true ∧ ∃ v, n = some v ∧ W.isLazy v = true) with h | h
  · obtain ⟨g, a, b, c⟩ := (q.dictWatcher W m d n s).1 h; obtain ⟨g', a', b', c'⟩ := (law.dictWatcher W m d n s).1 h
    have : g = g' := by
      funext x; by_cases k : x = d
      · rw [k, b, b']
      · rw [c x k, c' x k]
    rw [a, this]; exact a'.symm
  · exact ((q.dictWatcher W m d n s).2 h).trans ((law.dictWatcher W m d n s).2 h).symm
omit [DecidableEq O] in
theorem initWatcher_det (f : Nat) (s : St O S) : F.initWatcher f s = initWatcher_ f s := by
  obtain ⟨l, a, b, c, d⟩ := q.initWatcher f s; obtain ⟨l', a', b', c', d'⟩ := law.initWatcher f s
  have : l = l' := by
    apply List.ext_getElem?; intro i
    by_cases h : i = 2
    · subst h; by_cases k : 2 < s.watchers.length
      · rw [c k, c' k]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [d i h, d' i h]
  rw [a, this]; exact a'.symm
theorem trackModule_det (m : O) (s : St O S) : F.trackModule m s = trackModule_ m s := by
  obtain ⟨g, h, a, b, c, d⟩ := q.trackModule m s; obtain ⟨g', h', a', b', c', d'⟩ := law.trackModule m s
  have x : g = g' := funext fun x => Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.2 ((d x k).trans (d' x k).symm)
  have y : h = h' := by
    funext x; by_cases k : x = m
    · rw [k, b, b']
    · rw [c x k, c' x k]
  rw [a, x, y]; exact a'.symm
theorem newNotrack_det (mt : O) (s : St O S) : F.newNotrack W mt s = newNotrack_ W mt s := (q.newNotrack W mt s).trans (law.newNotrack W mt s).symm
theorem newModule_det (mt : O) (s : St O S) : F.newModule W mt s = newModule_ W mt s := by
  rw [q.newModule, newNotrack_det q]; simp only [trackModule_det q]; exact (law.newModule W mt s).symm
theorem newObject_det (n : O) (s : St O S) : F.newObject W n s = newObject_ W n s := by
  rw [q.newObject, newNotrack_det q]; simp only [trackModule_det q]; exact (law.newObject W n s).symm
theorem new_det (n : Nat) (s : St O S) : F.new W n s = new_ W n s := by
  rw [q.new]; simp only [newObject_det q]; exact (law.new W n s).symm
theorem copyMembers_det (m : O) (d : Def) (s : St O S) : F.copyMembers m d s = copyMembers_ m d s := (q.copyMembers m d s).trans (law.copyMembers m d s).symm
theorem createInitialized_det (p : Nat) (v : Int) (s : St O S) : F.createInitialized W p v s = createInitialized_ W p v s := by
  rw [q.createInitialized, defInit_det q]; simp only [new_det q]; exact (law.createInitialized W p v s).symm
theorem create2_det (p : Nat) (v : Int) (s : St O S) : F.create2 W p v s = create2_ W p v s := by
  cases h : W.initialized with
  | true => rw [(q.create2 W p v s).1 h, createInitialized_det q]; exact ((law.create2 W p v s).1 h).symm
  | false => exact ((q.create2 W p v s).2 h).trans ((law.create2 W p v s).2 h).symm
theorem fromSlotsLaw_det (src : Src) (spec : O) (v : Int) (original : Option Nat) (s : St O S) : FromSlots F W src spec v original s = FromSlots fns W src spec v original s := by
  unfold FromSlots; simp only [newObject_det q]; rfl
theorem fromSlots_det (a : Nat) (spec : O) (v : Int) (original : Option Nat) (s : St O S) (h : a ≠ 0 ∧ original = none ∨ a = 0 ∧ original ≠ none) : F.fromSlots W a spec v original s = fromSlots_ W a spec v original s := by
  rcases h with ⟨h, rfl⟩ | ⟨rfl, h⟩
  · rw [(q.fromSlots W spec v s).1 a h, fromSlotsLaw_det q]; exact ((law.fromSlots W spec v s).1 a h).symm
  · cases original with
    | none => exact absurd rfl h
    | some p => rw [(q.fromSlots W spec v s).2 p, fromSlotsLaw_det q]; exact ((law.fromSlots W spec v s).2 p).symm
theorem fromDef_det (p : Nat) (spec : O) (v : Int) (s : St O S) : F.fromDef W p spec v s = fromDef_ W p spec v s := by
  rw [q.fromDef, fromSlotsLaw_det q, defInit_det q]; exact (law.fromDef W p spec v s).symm
theorem fromArray_det (a : Nat) (spec : O) (s : St O S) : F.fromArray W a spec s = fromArray_ W a spec s := by
  by_cases h : a = 0
  · exact ((q.fromArray W a spec s).1 h).trans ((law.fromArray W a spec s).1 h).symm
  · rw [(q.fromArray W a spec s).2 h, fromSlotsLaw_det q]; exact ((law.fromArray W a spec s).2 h).symm
theorem dealloc_det (v : Int) (m : O) (s : St O S) : F.dealloc W v m s = dealloc_ W v m s := by
  obtain ⟨t, a, b, c, d⟩ := q.dealloc W v m s; obtain ⟨t', a', b', c', d'⟩ := law.dealloc W v m s
  have : t = t' := by
    by_cases h : v = 0
    · rw [b (.inl h), b' (.inl h)]
    · cases k : (s.mods m).name with
      | none => rw [b (.inr k), b' (.inr k)]
      | some n => rw [a n h k, a' n h k]
  subst t'
  by_cases h : Ready ((W.clearWeak m t).mods m) ((W.clearWeak m t).mods m).free
  · rw [c h]; exact (c' h).symm
  · rw [d h]; exact (d' h).symm
theorem traverse_det (m : O) (s : St O S) : F.traverse W m s = traverse_ W m s := by
  obtain ⟨r, t, a, b, c, d⟩ := q.traverse W m s; obtain ⟨r', t', a', b', c', d'⟩ := law.traverse W m s
  have : r = r' ∧ t = t' := by
    by_cases h : Ready (s.mods m) (s.mods m).traverse
    · exact Prod.mk.inj ((a h).symm.trans (a' h))
    · obtain ⟨x, y⟩ := b h; obtain ⟨x', y'⟩ := b' h; exact ⟨x.trans x'.symm, y.trans y'.symm⟩
  obtain ⟨rfl, rfl⟩ := this
  by_cases h : r = 0
  · cases k : (t.mods m).dict with
    | none => rw [(d h).2 k]; exact ((d' h).2 k).symm
    | some x => rw [(d h).1 x k]; exact ((d' h).1 x k).symm
  · rw [c h]; exact (c' h).symm
end PyLean.CoreLibs.Mnw
