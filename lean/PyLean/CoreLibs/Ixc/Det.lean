import PyLean.CoreLibs.Ixc.Proofs

/-! The laws of Ixc leave one answer for each function: what a function that has them gives is what the one of import.c gives. -/

namespace PyLean.CoreLibs.Ixc
open PyLean.CoreLibs.Flp (T cs)
variable {F : Fns} {O S : Type}

theorem acquire_det (q : Law F) (s : St O S) : F.acquire s = acquire_ s := q.acquire s
theorem release_det (q : Law F) (s : St O S) : F.release s = release_ s := q.release s
theorem alloc_det (q : Law F) (W : World O S) (s : St O S) : F.alloc W s = alloc_ W s := by
  cases h : W.memory .value s.out with
  | true => rw [(q.alloc W s).1 h]; exact ((law.alloc W s).1 h).symm
  | false => rw [(q.alloc W s).2 h]; exact ((law.alloc W s).2 h).symm
theorem index_det (q : Law F) (v : Val O) : F.index v = index_ v := q.index v
theorem fixup_det (q : Law F) (v : Val O) (s : St O S) : F.fixup v s = fixup_ v s := by
  cases h : v.mDict with
  | none => rw [(rebased_iff _ _ _ _).1 ((q.fixup v s).1 h)]; simp [fixup_, h]
  | some x => obtain ⟨c, i⟩ := x; rw [(rebased_iff _ _ _ _).1 ((q.fixup v s).2 c i h)]; simp [fixup_, h]
theorem restore_det (q : Law F) (d : Nat) (b : Base O) (s : St O S) : F.restore d b s = restore_ d b s := (rebased_iff _ _ _ _).1 (q.restore d b s)
theorem delDef_det (q : Law F) (v : Val O) (s : St O S) : F.delDef v s = delDef_ v s := (rebased_iff _ _ _ _).1 (q.delDef v s)
theorem initDict_det (q : Law F) (W : World O S) (v : Val O) (d : Option O) (s : St O S) : F.initDict W v d s = initDict_ W v d s := by
  cases d with
  | none => exact (q.initDict W v s).1
  | some d => cases h : (W.copyDict d s).1 with
    | none => rw [((q.initDict W v s).2 d).1 h]; exact (((law.initDict W v s).2 d).1 h).symm
    | some x => rw [((q.initDict W v s).2 d).2 x h]; exact (((law.initDict W v s).2 d).2 x h).symm
theorem delDict_det (q : Law F) (v : Val O) : F.delDict v = delDict_ v := q.delDict v
theorem core_det [DecidableEq O] (q : Law F) (W : World O S) (name path : O) (s : S) : F.core W name path s = core_ W name path s := by
  have a := q.core W name path s
  have b := law.core W name path s
  by_cases h : path = name
  · cases g : W.isText name (cs "sys") with
    | true => rw [a.1 h g]; exact (b.1 h g).symm
    | false => cases k : W.isText name (cs "builtins") with
      | true => rw [a.2.1 h g k]; exact (b.2.1 h g k).symm
      | false => rw [a.2.2 (.inr ⟨g, k⟩)]; exact (b.2.2 (.inr ⟨g, k⟩)).symm
  · rw [a.2.2 (.inl h)]; exact (b.2.2 (.inl h)).symm
theorem isCore_det [DecidableEq O] (q : Law F) (W : World O S) (name path : O) : F.isCore W name path = isCore_ W name path := by
  have a := q.isCore W name path
  have b := law.isCore W name path
  by_cases h : path = name ∧ (W.isText name (cs "sys") = true ∨ W.isText name (cs "builtins") = true)
  · rw [a.1 h]; exact (b.1 h).symm
  · have g : path ≠ name ∨ W.isText name (cs "sys") = false ∧ W.isText name (cs "builtins") = false := by
      by_cases k : path = name
      · right; constructor <;> (rw [Bool.eq_false_iff]; intro m; exact h ⟨k, by simp [m]⟩)
      · exact .inl k
    rw [a.2 g]; exact (b.2 g).symm
theorem getDict_det [DecidableEq O] (q : Law F) (W : World O S) (v : Val O) (name path : O) (s : St O S) : F.getDict W v name path s = getDict_ W v name path s := by
  by_cases h : v.origin = 1
  · rw [(q.getDict W v name path s).1 h, core_det q]; simp [getDict_, h]
  · rw [(q.getDict W v name path s).2 h]; simp [getDict_, h]
theorem delValue_det (q : Law F) (v : Option (Val O)) (s : St O S) : F.delValue v s = delValue_ v s := by
  cases v with
  | none => exact (q.delValue s).1
  | some v => rw [(q.delValue s).2 v, delDef_det q]; rfl
theorem kind_det (q : Law F) (W : World O S) (d : Option Nat) (check : Bool) (s : St O S) : F.kind W d check s = kind_ W d check s := by
  cases d with
  | none => exact (q.kind W check s).1
  | some d =>
    have a := (q.kind W check s).2 d
    have b := (law.kind W check s).2 d
    cases h : W.hasSlots d s.out with
    | true => rw [a.1 h]; exact (b.1 h).symm
    | false =>
      by_cases g : check = true ∧ W.size d s.out = -1 ∨ (s.base d).mInit ≠ none
      · rw [(a.2 h).1 g]; exact ((b.2 h).1 g).symm
      · have k : check = false ∨ W.size d s.out ≠ -1 := by cases check <;> simp_all
        have m : (s.base d).mInit = none := by simp_all
        rw [(a.2 h).2 k m]; exact ((b.2 h).2 k m).symm
theorem hash_det (q : Law F) (W : World O S) (k : List Nat) : F.hash W k = hash_ W k := q.hash W k
theorem compare_det (q : Law F) (a b : List Nat) : F.compare' a b = compare_ a b := by
  by_cases h : a = b
  · rw [(q.compare' a b).1 h]; simp [compare_, h]
  · rw [(q.compare' a b).2 h]; simp [compare_, h]
theorem nextMatch_det (q : Law F) (d : Nat) (v m : Option (Val O)) : F.nextMatch d v m = nextMatch_ d v m := by
  cases v with
  | none => exact (q.nextMatch d m).1
  | some v =>
    by_cases h : v.definition = d
    · rw [((q.nextMatch d m).2 v).1 h]; simp [nextMatch_, h]
    · rw [((q.nextMatch d m).2 v).2 h]; simp [nextMatch_, h]
theorem findDef_det (q : Law F) (d : Nat) (t : Table O) : F.findDef d t = findDef_ d t := by
  by_cases h : ∀ x ∈ t, ∀ v, x.2 = some v → v.definition ≠ 0
  · exact ((q.findDef d t).1 h).trans ((law.findDef d t).1 h).symm
  · have : ∃ (front : Table O) (k : List Nat) (v : Val O) (back : Table O), t = front ++ (k, some v) :: back ∧ (∀ x ∈ front, ∀ w, x.2 = some w → w.definition ≠ 0) ∧ v.definition = 0 := by
      induction t with
      | nil => simp at h
      | cons x t ih =>
        obtain ⟨k, v⟩ := x
        by_cases g : ∀ w, v = some w → w.definition ≠ 0
        · obtain ⟨f, k', w, b, p, r, e⟩ := ih (fun n => h (by intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact g; exact n y hy))
          exact ⟨(k, v) :: f, k', w, b, by simp [p], by intro y hy; rcases List.mem_cons.mp hy with rfl | hy; exact g; exact r y hy, e⟩
        · simp only [Classical.not_forall, ne_eq, Classical.not_not] at g
          obtain ⟨w, rfl, e⟩ := g
          exact ⟨[], k, w, t, rfl, by simp, e⟩
    obtain ⟨f, k, v, b, p, r, e⟩ := this
    exact ((q.findDef d t).2 f k v b p r e).trans ((law.findDef d t).2 f k v b p r e).symm
theorem init_det (q : Law F) (W : World O S) (s : St O S) : F.init W s = init_ W s := by
  cases h : W.memory .table s.out with
  | true => rw [(q.init W s).1 h]; simp [init_, h]
  | false => rw [(q.init W s).2 h]; simp [init_, h]
theorem keys_det (q : Law F) (W : World O S) : (F.key W : O → O → Nat → St O S → _) = key_ W := by funext a b sep s; exact key_det W (q.key W a b sep s)
theorem find_det (q : Law F) (W : World O S) (wants : Bool) (path name : O) (s : St O S) : F.find W wants path name s = find_ W wants path name s := by
  have h := q.find W wants path name s
  rw [keys_det q] at h; exact (find_iff W wants path name s _).1 h
theorem get_det (q : Law F) (W : World O S) (path name : O) (s : St O S) : F.get W path name s = get_ W path name s := by
  have h := q.get W path name s
  rw [keys_det q] at h; exact (get_iff W path name s _).1 h
theorem set_det (q : Law F) (W : World O S) (path name : O) (d : Nat) (mInit : Option Nat) (mIndex : Int) (mDict : Option O) (origin : Nat) (s : St O S) : F.set W path name d mInit mIndex mDict origin s = set_ W path name d mInit mIndex mDict origin s := by
  have h := q.set W path name d mInit mIndex mDict origin s
  rw [keys_det q] at h; exact (set_iff W path name d mInit mIndex mDict origin s _).1 h
theorem delete_det (q : Law F) (W : World O S) (path name : O) (s : St O S) : F.delete W path name s = delete_ W path name s := by
  have h := q.delete W path name s
  have e : (fun v (s : St O S) => F.delDef v s) = delDef_ := by funext v s; exact delDef_det q v s
  rw [keys_det q] at h
  simp only [delDef_det q] at h
  exact (delete_iff W path name s _).1 h
theorem clearAll_det (q : Law F) (s : St O S) : F.clearAll s = clearAll_ s := by
  cases h : s.table with
  | none => rw [(q.clearAll s).1 h]; simp [clearAll_, h]
  | some t =>
    obtain ⟨u, e, u1, u2, u3, u4, u5⟩ := (q.clearAll s).2 t h
    obtain ⟨w, f, w1, w2, w3, w4, w5⟩ := (law.clearAll s).2 t h
    rw [e]; refine Eq.trans ?_ f.symm
    congr 1
    have b : u.base = w.base := by
      funext d
      by_cases g : ∃ x ∈ t, ∃ v, x.2 = some v ∧ v.definition = d
      · rw [(u5 d).1 g, (w5 d).1 g]
      · rw [(u5 d).2 fun x m v p r => g ⟨x, m, v, p, r⟩, (w5 d).2 fun x m v p r => g ⟨x, m, v, p, r⟩]
    cases u; cases w; simp_all
end PyLean.CoreLibs.Ixc
