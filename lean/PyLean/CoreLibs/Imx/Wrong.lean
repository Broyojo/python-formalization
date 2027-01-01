import PyLean.CoreLibs.Imx.Proofs

/-! Functions that the laws of Imx refuse, each with one change: one call in a small world has another answer, or leaves another state, than the law does. -/

namespace PyLean.CoreLibs.Imx.Wrong
open PyLean.CoreLibs.Flp (T cs)
set_option synthInstance.maxSize 1000

/-- 0 is None, 1 to 9 are modules, 10 and more other objects. The definitions are 1, 2 and 3; 3 has slots; the module m comes from the definition m. -/
def W0 (newList : Option Nat := none) (append : Nat → Option Nat := fun _ => none) (setSlice : Option Nat := none) : World Nat Nat where
  nothing := 0
  slots d := d = 3
  newList := newList
  append := append
  setSlice := setSlice
  isModule o := 1 ≤ o ∧ o < 10
  defOf o := if o < 9 then some o else none
def s0 (modules : Option (List Nat) := some [0, 1, 0]) (one two : Int := 1) : St Nat Nat := ⟨none, modules, 7, fun d => if d = 1 then one else if d = 2 then two else 3, fun d => some (d + 20), []⟩
/-- The state with the definitions 1, 2 and 3 alone -/
structure V where
  exc : Option (Exc Nat)
  modules : Option (List Nat)
  last : Int
  index : List Int
  copy : List (Option Nat)
  unraisable : List (Option (Exc Nat) × T)
  deriving DecidableEq
def see (s : St Nat Nat) : V := ⟨s.exc, s.modules, s.last, [1, 2, 3].map s.index, [1, 2, 3].map s.copy, s.unraisable⟩
def sees {A : Type} (r : A × St Nat Nat) : A × V := (r.1, see r.2)
def seen (r : Res Int Nat Nat) : Option Int × T × T × Option Nat × V := match r with | .val a s => (some a, ([] : T), ([] : T), (none : Option Nat), see s) | .fatal f t o s => (none, f, t, o, see s)
/-- A module that is added is found, and is not found after it is removed; the list grows when it must. -/
theorem add_use : sees (set_ (W0) 5 4 (s0)) = (0, ⟨none, some [0, 1, 0, 0, 0, 4], 7, [1, 1, 3], [some 21, some 22, some 23], []⟩) ∧ seen (add_ (W0) 4 (some 1) (s0 none 2)) = (some 0, [], [], none, ⟨none, some [0, 0, 4], 7, [2, 1, 3], [some 21, some 22, some 23], []⟩) ∧
    (find_ (W0) 1 (s0)).1 = some 1 ∧ seen (remove_ (W0) 1 (s0)) = (some 0, [], [], none, ⟨none, some [0, 0, 0], 7, [1, 1, 3], [some 21, some 22, some 23], []⟩) ∧ see (clear_ (W0) (s0)) = ⟨none, some [], 7, [1, 1, 3], [none, some 22, some 23], []⟩ := by decide +kernel

/-! ### The index: the old one is given, it goes up by 2, it stays; 0, the last index, one more; the first index stays, each definition gets it, the last index is set too -/
theorem next_wrong1 : ¬Law { fns with next := fun s => (s.last, { s with last := s.last + 1 }) } := fun q => absurd (congrArg Prod.fst (next_det q (s0))) (by decide +kernel)
theorem next_wrong2 : ¬Law { fns with next := fun s => (s.last + 1, { s with last := s.last + 2 }) } := fun q => absurd (congrArg sees (next_det q (s0))) (by decide +kernel)
theorem next_wrong3 : ¬Law { fns with next := fun s => (s.last + 1, s) } := fun q => absurd (congrArg sees (next_det q (s0))) (by decide +kernel)
theorem getIndex_wrong1 : ¬Law { fns with getIndex := fun _ _ => 0 } := fun q => absurd (getIndex_det q 1 (s0)) (by decide +kernel)
theorem getIndex_wrong2 : ¬Law { fns with getIndex := fun _ s => s.last } := fun q => absurd (getIndex_det q 1 (s0)) (by decide +kernel)
theorem getIndex_wrong3 : ¬Law { fns with getIndex := fun d s => s.index d + 1 } := fun q => absurd (getIndex_det q 1 (s0)) (by decide +kernel)
theorem setIndex_wrong1 : ¬Law { fns with setIndex := fun d i s => if s.index d = 0 then setIndex_ d i s else s } := fun q => absurd (congrArg see (setIndex_det q 1 4 (s0))) (by decide +kernel)
theorem setIndex_wrong2 : ¬Law { fns with setIndex := fun _ i s => { s with index := fun _ => i } } := fun q => absurd (congrArg see (setIndex_det q 1 4 (s0))) (by decide +kernel)
theorem setIndex_wrong3 : ¬Law { fns with setIndex := fun d i s => { setIndex_ d i s with last := i } } := fun q => absurd (congrArg see (setIndex_det q 1 4 (s0))) (by decide +kernel)

/-! ### _modules_by_index_check(): 0 is an index, the length is one, the list is looked at first -/
theorem check_wrong1 : ¬Law { fns with check := fun i s => if i = 0 then none else check_ i s } := fun q => absurd (check_det q 0 (s0)) (by decide +kernel)
theorem check_wrong2 : ¬Law { fns with check := fun i s => check_ (if i = ((s.modules.getD []).length : Int) then i - 1 else i) s } := fun q => absurd (check_det q 3 (s0)) (by decide +kernel)
theorem check_wrong3 : ¬Law { fns with check := fun i s => if s.modules.isNone then some (cs "Interpreters module-list not accessible.") else check_ i s } := fun q => absurd (check_det q 0 (s0 none)) (by decide +kernel)
/-! ### _modules_by_index_get(): None is a module, the one in front of it, the first place counts -/
theorem get_wrong1 : ¬Law { fns with get := fun W i s => if (check_ i s).isSome then none else (s.modules.getD [])[i.toNat]? } := fun q => absurd (get_det q (W0) 2 (s0)) (by decide +kernel)
theorem get_wrong2 : ¬Law { fns with get := fun W i => get_ W (i - 1) } := fun q => absurd (get_det q (W0) 1 (s0)) (by decide +kernel)
theorem get_wrong3 : ¬Law { fns with get := fun W i s => if i = 0 then (s.modules.getD [])[0]? else get_ W i s } := fun q => absurd (get_det q (W0) 0 (s0)) (by decide +kernel)
/-! ### _modules_by_index_set(): the list does not grow, it is filled with the module, a failure of an append leaves the list as it was, no exception for an index below 0 -/
theorem set_wrong1 : ¬Law { fns with set := fun W i m s => setItem_ (s.modules.getD []) i m s } := fun q => absurd (congrArg sees (set_det q (W0) 4 5 (s0))) (by decide +kernel)
theorem set_wrong2 : ¬Law { fns with set := fun W i m => set_ { W with nothing := m } i m } := fun q => absurd (congrArg sees (set_det q (W0) 4 5 (s0))) (by decide +kernel)
theorem set_wrong3 : ¬Law { fns with set := fun W i m s => let r := set_ W i m s; (r.1, if r.1 = -1 then { r.2 with modules := s.modules } else r.2) } := fun q => absurd (congrArg sees (set_det q (W0 none fun n => if n = 4 then some 30 else none) 5 5 (s0))) (by decide +kernel)
theorem set_wrong4 : ¬Law { fns with set := fun W i m s => if i < 0 then (-1, s) else set_ W i m s } := fun q => absurd (congrArg sees (set_det q (W0) (-1) 5 (s0))) (by decide +kernel)
/-! ### _modules_by_index_clear_one(): -1 for a wrong index, the place is taken out of the list, the function that called it is named -/
theorem clearOne_wrong1 : ¬Law { fns with clearOne := fun W i s => match clearOne_ W i s with | .fatal _ _ _ s => .val (-1) s | r => r } := fun q => absurd (congrArg seen (clearOne_det q (W0) 0 (s0))) (by decide +kernel)
theorem clearOne_wrong2 : ¬Law { fns with clearOne := fun W i s => match clearOne_ W i s with | .val a _ => .val a { s with modules := s.modules.map fun l => l.eraseIdx i.toNat } | r => r } := fun q => absurd (congrArg seen (clearOne_det q (W0) 1 (s0))) (by decide +kernel)
theorem clearOne_wrong3 : ¬Law { fns with clearOne := fun W i s => match clearOne_ W i s with | .fatal _ t o s => .fatal (cs "PyState_RemoveModule") t o s | r => r } := fun q => absurd (congrArg seen (clearOne_det q (W0) 0 (s0))) (by decide +kernel)
/-! ### PyState_FindModule(): slots are not looked at, an exception for a module that is not there, the definition with the next index -/
theorem find_wrong1 : ¬Law { fns with find := fun W d s => (get_ W (s.index d) s, s) } := fun q => absurd (congrArg Prod.fst (find_det q (W0) 3 (s0 (some [0, 1, 0, 6])))) (by decide +kernel)
theorem find_wrong2 : ¬Law { fns with find := fun W d s => let r := find_ W d s; (r.1, if r.1 = none then { s with exc := some (.told .systemError (cs "no module")) } else s) } := fun q => absurd (congrArg sees (find_det q (W0) 3 (s0))) (by decide +kernel)
theorem find_wrong3 : ¬Law { fns with find := fun W d s => if W.slots d then (none, s) else (get_ W (s.index d + 1) s, s) } := fun q => absurd (congrArg Prod.fst (find_det q (W0) 1 (s0))) (by decide +kernel)
/-! ### _PyState_AddModule(): it ends the process for NULL or for a module that is there, slots are not looked at, another text; the same for PyState_AddModule() the other way round -/
theorem addOld_wrong1 : ¬Law { fns with addOld := fun W m d s => match d with | none => (-1, { s with exc := some (.told .systemError (cs "module definition is NULL")) }) | d => addOld_ W m d s } := fun q => absurd (congrArg sees (addOld_det q (W0) 4 none (s0))) (by decide +kernel)
theorem addOld_wrong2 : ¬Law { fns with addOld := fun W => addOld_ { W with slots := fun _ => false } } := fun q => absurd (congrArg sees (addOld_det q (W0) 4 (some 3) (s0))) (by decide +kernel)
theorem addOld_wrong3 : ¬Law { fns with addOld := fun W m d s => let r := addOld_ W m d s; match r.2.exc with | some (.told .systemError _) => (r.1, { r.2 with exc := some (.told .systemError (cs "PyState_RemoveModule called on module with slots")) }) | _ => r } := fun q => absurd (congrArg sees (addOld_det q (W0) 4 (some 3) (s0))) (by decide +kernel)
theorem nat1 (m : Option (List Nat)) (d : Option Nat) : ∀ x, d = some x → 0 ≤ (s0 m).index x := by
  intro x _
  dsimp only [s0]
  split
  · decide
  · split <;> decide
theorem add_wrong1 : ¬Law { fns with add := fun W m d s => let r := addOld_ W m d s; .val r.1 r.2 } := fun q => absurd (congrArg seen (add_det q (W0) 1 (some 1) (s0) (nat1 _ _))) (by decide +kernel)
theorem add_wrong2 : ¬Law { fns with add := fun W m d s => match d with | none => .val (-1) s | d => add_ W m d s } := fun q => absurd (congrArg seen (add_det q (W0) 1 none (s0) (nat1 _ _))) (by decide +kernel)
/-- Another module at the place ends the process too. -/
theorem add_wrong3 : ¬Law { fns with add := fun W m d s => match d with | some x => if (get_ W (s.index x) s).isSome then .fatal (cs "PyState_AddModule") (cs "module %p already added") (some m) s else add_ W m d s | none => add_ W m d s } := fun q => absurd (congrArg seen (add_det q (W0) 5 (some 1) (s0) (nat1 _ _))) (by decide +kernel)
/-! ### PyState_RemoveModule(): slots are not looked at, a place that is None is an error, the text of the other function -/
theorem remove_wrong1 : ¬Law { fns with remove := fun W => remove_ { W with slots := fun _ => false } } := fun q => absurd (congrArg seen (remove_det q (W0) 3 (s0))) (by decide +kernel)
theorem remove_wrong2 : ¬Law { fns with remove := fun W d s => if W.slots d then remove_ W d s else .val (-1) s } := fun q => absurd (congrArg seen (remove_det q (W0) 1 (s0))) (by decide +kernel)
theorem remove_wrong3 : ¬Law { fns with remove := fun W d s => match remove_ W d s with | .val a t => .val a (if t.exc.isSome then { t with exc := some (.told .systemError (cs "PyState_AddModule called on module with slots")) } else t) | r => r } := fun q => absurd (congrArg seen (remove_det q (W0) 3 (s0))) (by decide +kernel)
/-! ### _PyImport_ClearModulesByIndex(): the saved copies stay, the list is NULL then, the exception stays, each saved copy goes -/
theorem clear_wrong1 : ¬Law { fns with clear := fun W => clear_ { W with isModule := fun _ => false } } := fun q => absurd (congrArg see (clear_det q (W0) (s0))) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun W s => { clear_ W s with modules := none } } := fun q => absurd (congrArg see (clear_det q (W0) (s0))) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun W s => { clear_ W s with exc := W.setSlice.map .other } } := fun q => absurd (congrArg see (clear_det q (W0 none (fun _ => none) (some 30)) (s0))) (by decide +kernel)
theorem clear_wrong4 : ¬Law { fns with clear := fun W s => { clear_ W s with copy := fun _ => none } } := fun q => absurd (congrArg see (clear_det q (W0) (s0))) (by decide +kernel)
end PyLean.CoreLibs.Imx.Wrong
