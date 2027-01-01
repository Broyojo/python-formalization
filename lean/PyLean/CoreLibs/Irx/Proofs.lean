import PyLean.CoreLibs.Irx.Laws

/-! The functions of Irx do what the laws say, and a function that obeys the laws gives the same answers. -/

namespace PyLean.CoreLibs.Irx
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Ixc (Val Base)

section
variable {O S : Type} {W : World O S}
theorem then_iff {A : Type} {c : Option A × St O S} {fails : St O S → Prop} {next : A → St O S → Prop} :
    Then c fails next ↔ match c with | (none, s) => fails s | (some a, s) => next a s := by
  unfold Then; rcases c with ⟨_ | a, s⟩ <;> simp
theorem works_iff {c : Int × St O S} {fails next : St O S → Prop} : Works c fails next ↔ if c.1 < 0 then fails c.2 else next c.2 := by
  unfold Works
  by_cases h : c.1 < 0
  · have : ¬0 ≤ c.1 := by omega
    simp [h, this]
  · have : 0 ≤ c.1 := by omega
    simp [h, this]
theorem cleared_iff {s u : St O S} : Cleared s u ↔ u = s.clear := by
  unfold Cleared St.clear
  constructor
  · rintro ⟨a, b, c, d, e⟩
    cases u; cases s; simp only at a b c d e; subst c d e
    congr 1; funext n; by_cases h : n = (‹Thread›).id <;> simp_all
  · rintro rfl; simp +contextual
theorem current_iff {t : Thread} {s u : St O S} : Current t s u ↔ u = { s with thread := t } := by
  unfold Current
  constructor
  · rintro ⟨a, b, c, d⟩; cases u; cases s; simp_all
  · rintro rfl; simp
theorem switchTo_iff {t : Thread} {s : St O S} {r} : SwitchTo W t s r ↔ r = switchTo_ W t s := by
  unfold SwitchTo switchTo_ swap
  simp only [then_iff, current_iff, forall_eq]
  by_cases h : t.interp = W.main
  · simp [h]
  · rcases W.newThread W.main 5 s with ⟨_ | n, u⟩ <;> simp [h]
theorem switchBack_iff {t m : Thread} {o : Option O} {s r : St O S} : SwitchBack W t m o s r ↔ r = switchBack_ W t m o s := by
  unfold SwitchBack switchBack_ swap St.cur
  simp only [cleared_iff, current_iff, forall_eq]
  rcases s.exc s.thread.id with _ | e
  · rcases o with _ | o <;> simp
  · rcases h : W.isMemoryError e <;> rcases o with _ | o <;> simp [h]
theorem update_iff {t : Thread} {path name : O} {d : Nat} {u : Option (Update O)} {s : St O S} {r} : UpdateSays W t path name d u s r ↔ r = update_ W t path name d u s := by
  unfold UpdateSays update_
  by_cases h : t.interp = W.main ∨ W.size d s.out = -1
  · have k : ¬(t.interp ≠ W.main ∧ W.size d s.out ≠ -1) := by rintro ⟨a, b⟩; exact h.elim a b
    rcases u with _ | ⟨_ | f, i, _ | x, o, g⟩ <;> simp_all
  · have k := not_or.1 h
    simp [k.1, k.2]
theorem finish_iff {t : Thread} {mod : O} {v : Val O} {name : O} {modules : Option O} {s : St O S} {r} : FinishSays W t mod v name modules s r ↔ r = finish_ W t mod v name modules s := by
  unfold FinishSays finish_
  simp only [works_iff]
  rcases W.num (.indexSet t.interp v.mIndex mod) s with ⟨a, u⟩
  by_cases h : a < 0
  · simp [h]
  · rcases modules with _ | m
    · simp [h]
    · by_cases k : (W.num (.setItem m name mod) u).1 < 0 <;> simp [h, k]
theorem placed_iff {t : Thread} {v : Val O} {modules name mod : O} {s : St O S} {r} : Placed W t v modules name mod s r ↔ r = some (reloaded W t v modules name mod s) := by
  unfold Placed reloaded
  simp only [works_iff]
  by_cases h : (W.num (.indexSet t.interp v.mIndex mod) s).1 < 0 <;> simp [h]
theorem filed_iff {mod f : O} {s : St O S} {next : St O S → Prop} : Filed W mod f s next ↔ next (setFile W mod f s) := by
  unfold Filed setFile
  simp only [works_iff, cleared_iff, forall_eq]
  by_cases h : (W.num (.addObject mod (cs "__file__") f) s).1 < 0 <;> simp [h]
theorem reload_iff {t : Thread} {v : Val O} {info : Info O} {s : St O S} {r} : ReloadSays W t v info s r ↔ r = reload_ W t v info s := by
  unfold ReloadSays reload_
  simp only [works_iff, then_iff, placed_iff, filed_iff]
  generalize W.utf8 info.name s = n
  rcases W.num (.allowed n.1) n.2 with ⟨a, s⟩
  by_cases h : a < 0
  · simp [h]
  simp only [h, ite_false]
  by_cases k : W.size v.definition s.out = -1
  · simp only [k, ne_eq, not_true_eq_false, false_imp_iff, and_true, forall_const, ite_true]
    rcases W.cachedDict v info.name info.path s with _ | c
    · simp
    · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
      rcases W.call (.addModule t info.name) s with ⟨_ | m, s⟩
      · simp
      · dsimp only
        rcases W.call (.moduleDict m) s with ⟨_ | d, s⟩
        · simp
        · dsimp only; split <;> simp
  · simp only [k, ne_eq, not_false_eq_true, false_imp_iff, true_and, forall_const, ite_false]
    rcases (s.base v.definition).mInit with _ | p
    · simp
    · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
      rcases W.runInit p info s with ⟨e | d | ⟨m, d⟩, s⟩
      · simp
      · simp
      · simp only [reduceCtorEq, false_imp_iff, implies_true, true_and, Ran.single.injEq, and_imp, forall_apply_eq_imp_iff, forall_eq']
        rcases info.filename with _ | f
        · simp only [reduceCtorEq, false_imp_iff, implies_true, and_true, forall_const]
          split <;> simp_all
        · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
          split <;> simp_all
theorem made_iff {slots : Nat} {spec : O} {u : St O S} {r : Option O × St O S} :
    (Then (W.call (.fromSlots slots spec) u) (fun s => r = (none, s)) fun mod s =>
      (W.isModule mod = false ∨ W.hasToken mod s.out = true → r = (some mod, s)) ∧ (W.isModule mod = true → W.hasToken mod s.out = false → r = (some mod, W.eff (.setToken mod slots) s))) ↔
    r = match W.call (.fromSlots slots spec) u with
      | (none, s) => (none, s)
      | (some mod, s) => (some mod, if W.isModule mod = true ∧ W.hasToken mod s.out = false then W.eff (.setToken mod slots) s else s) := by
  rw [then_iff]
  rcases W.call (.fromSlots slots spec) u with ⟨_ | m, s⟩
  · simp
  · rcases h : W.isModule m <;> rcases k : W.hasToken m s.out <;> simp [h, k]
theorem modexport_iff {x : Nat} {info : Info O} {spec : O} {s : St O S} {r} : ModexportSays W x info spec s r ↔ r = modexport_ W x info spec s := by
  unfold ModexportSays modexport_ St.cur
  simp only [made_iff]
  rcases W.export' x s with ⟨_ | l, s⟩
  · by_cases h : s.exc s.thread.id = none <;> simp [h]
  · by_cases h : s.exc s.thread.id = none
    · rcases hc : W.call (.fromSlots l spec) s with ⟨_ | m, u⟩ <;> simp [h, hc]
    · rcases hc : W.call (.fromSlots l spec) (W.eff (.format .systemError (cs "module export hook for module %R raised unreported exception") info.name) s) with ⟨_ | m, u⟩ <;> simp [h, hc]
theorem find_iff {t : Thread} {info : Info O} {s : St O S} {r} : FindSays fns W t info s r ↔ r = find_ W t info s := by
  show FindSays _ W t info s r ↔ _
  unfold FindSays find_
  simp only [then_iff, works_iff]
  rcases W.cacheGet info.path info.name s with ⟨_ | v, s⟩
  · simp
  dsimp only
  generalize W.utf8 info.name s = n
  rcases W.num (.allowed n.1) n.2 with ⟨a, s⟩
  by_cases h : a < 0
  · simp [h]
  simp only [h, ite_false, fns]
  rcases reload_ W t v info s with _ | ⟨_ | m, s⟩
  · simp
  · simp
  · by_cases k : W.verbose t.interp s.out = 0 <;> simp [k]
theorem added_iff {t m : Thread} {p0 : Nat} {info : Info O} {mod : O} {d : Nat} {s : St O S} {r} : Added fns W t m p0 info mod d s r ↔ r = added W t m p0 info mod d s := by
  unfold Added added
  simp only [works_iff, fns]
  by_cases k : W.size d s.out = -1
  · simp only [k, ne_eq, not_true_eq_false, false_imp_iff, and_true, forall_const, ite_true]
    rcases update_ W m info.path info.name d (some ⟨none, (s.base d).mIndex, (W.call (.moduleDict mod) s).1, info.origin, false⟩) (W.call (.moduleDict mod) s).2 with _ | ⟨c, s⟩
    · simp
    · by_cases h : m.id = t.id
      · simp only [reduceCtorEq, h, not_true_eq_false, false_imp_iff, and_true, true_and, Option.some.injEq, forall_eq', forall_const, ite_false]
        split
        · simp
        · rcases c with _ | v
          · simp
          · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
            split <;> simp
      · simp only [reduceCtorEq, h, not_false_eq_true, false_imp_iff, true_and, Option.some.injEq, forall_eq', forall_const, ite_true]
        split
        · simp
        · rcases c with _ | v <;> simp
  · simp only [k, ne_eq, not_false_eq_true, false_imp_iff, true_and, forall_const, ite_false]
    rcases update_ W m info.path info.name d (some ⟨some p0, (s.base d).mIndex, none, info.origin, false⟩) s with _ | ⟨c, s⟩
    · simp
    · by_cases h : m.id = t.id
      · simp only [reduceCtorEq, h, not_true_eq_false, false_imp_iff, and_true, true_and, Option.some.injEq, forall_eq', forall_const, ite_false]
        split
        · simp
        · rcases c with _ | v
          · simp
          · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
            split <;> simp
      · simp only [reduceCtorEq, h, not_false_eq_true, false_imp_iff, true_and, Option.some.injEq, forall_eq', forall_const, ite_true]
        split
        · simp
        · rcases c with _ | v <;> simp
theorem run_iff {t : Thread} {p0 : Nat} {info : Info O} {spec modules : O} {s : St O S} {r} : RunSays fns W t p0 info spec s r ↔ r = run_ W t p0 info spec modules s := by
  unfold RunSays run_ Single filed
  simp only [then_iff, added_iff, filed_iff]
  simp only [fns]
  rcases switchTo_ W t s with ⟨_ | m, s⟩
  · simp
  dsimp only
  rcases W.runInit p0 info s with ⟨e | d | ⟨mod, d⟩, s⟩
  · by_cases h : m.id = t.id <;> simp [h]
  · by_cases h : m.id = t.id <;> simp [h]
  · rcases hf : info.filename with _ | f
    · simp
    · by_cases h : m.id = t.id
      · simp [h]
      · rcases hc : W.call (.copy f) s with ⟨_ | c, s⟩ <;> simp [h, hc]
theorem gone_iff {name path : O} {s : St O S} {r : Int × St O S} :
    (Then (fns.switchTo W s.thread s) (fun s => r = (-1, s)) fun m u =>
      (m.id = s.thread.id → r = (0, W.eff (.cacheDelete path name) u)) ∧ (m.id ≠ s.thread.id → r = (0, fns.switchBack W s.thread m none (W.eff (.cacheDelete path name) u)))) ↔ r = gone W name path s := by
  unfold gone
  simp only [then_iff, fns]
  rcases switchTo_ W s.thread s with ⟨_ | m, u⟩
  · simp
  · by_cases h : m.id = s.thread.id <;> simp [h]
theorem clear_iff {interp : Nat} {name path : O} {s : St O S} {r} : ClearSays fns W interp name path s r ↔ r = clearSingle_ W interp name path s := by
  unfold ClearSays clearSingle_ St.cur
  simp only [works_iff]
  rcases W.cacheGet path name s with ⟨_ | v, s⟩
  · by_cases h : s.exc s.thread.id = none <;> simp [h]
  · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq', gone_iff]
    constructor
    · intro q
      have q := q { s with base := fun n => if n = v.definition then ⟨none, 0, none⟩ else s.base n } (by simp) (by intro n h; simp [h]) rfl rfl rfl
      dsimp only at q ⊢
      rcases h : W.indexOk interp v.mIndex s.out
      · simp only [Bool.false_eq_true, ite_false, Int.lt_irrefl]; exact q.1 h
      · have q := q.2 h
        simp only [ite_true]
        split at q
        · rename_i g; simp only [g, ite_true]; exact q
        · rename_i g; simp only [g, ite_false]; exact q
    · intro q u u1 u2 u3 u4 u5
      have e : u = { s with base := fun n => if n = v.definition then ⟨none, 0, none⟩ else s.base n } := by
        cases u; cases s; simp only at u1 u2 u3 u4 u5; subst u3 u4 u5; congr 1; funext n
        by_cases h : n = v.definition
        · subst h; simp [u1]
        · simp [h, u2 n h]
      subst e
      dsimp only at q ⊢
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [h, Bool.false_eq_true, ite_false, Int.lt_irrefl] at q; exact q
      · simp only [h, ite_true] at q
        split
        · rename_i g; simp only [g, ite_true] at q; exact q
        · rename_i g; simp only [g, ite_false] at q; exact q
theorem fixup_iff {t : Thread} {mod : O} {name : List Nat} {modules : Option O} {s : St O S} {r} : FixupSays fns W t mod name modules s r ↔ r = fixup_ W t mod name modules s := by
  show FixupSays _ W t mod name modules s r ↔ _
  unfold FixupSays fixup_
  simp only [then_iff, works_iff, fns]
  rcases W.call (.internText name) s with ⟨_ | n, s⟩
  · simp
  dsimp only
  rcases W.defOf mod s.out with _ | d
  · simp
  simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
  rcases W.cacheGet n n s with ⟨_ | v, s⟩
  · dsimp only
    rcases update_ W t n n d (some ⟨none, (s.base d).mIndex, none, 1, false⟩) s with _ | ⟨_ | v, s⟩
    · simp
    · simp
    · simp only [reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, forall_eq']
      split <;> simp
  · dsimp only; split <;> simp
end

theorem law : Law fns where
  switchTo _ _ _ := switchTo_iff.2 rfl
  switchBack _ _ _ _ _ := switchBack_iff.2 rfl
  update _ _ _ _ _ _ _ := update_iff.2 rfl
  finish _ _ _ _ _ _ _ := finish_iff.2 rfl
  reload _ _ _ _ _ := reload_iff.2 rfl
  find _ _ _ _ := find_iff.2 rfl
  modexport _ _ _ _ _ := modexport_iff.2 rfl
  run _ _ _ _ _ modules _ := (run_iff (modules := modules)).2 rfl
  clearSingle _ _ _ _ _ := clear_iff.2 rfl
  clearExtension W name filename s := by
    show ((clearSingle_ W _ _ _ _).1 < 0 → clearExtension_ W _ _ _ = _) ∧ (0 ≤ (clearSingle_ W _ _ _ _).1 → clearExtension_ W _ _ _ = _)
    unfold clearExtension_
    refine ⟨fun h => by simp [h]; rfl, fun h => ?_⟩
    have : ¬(clearSingle_ W s.thread.interp name filename s).1 < 0 := by omega
    simp [this]; rfl
  fixup _ _ _ _ _ _ := fixup_iff.2 rfl

/-! A function with the laws gives the same answers. -/
section
variable {F : Fns} {O S : Type} (q : Law F) (W : World O S)
include q
theorem switchTo_det (t : Thread) (s : St O S) : F.switchTo W t s = switchTo_ W t s := switchTo_iff.1 (q.switchTo W t s)
theorem switchBack_det (t m : Thread) (o : Option O) (s : St O S) : F.switchBack W t m o s = switchBack_ W t m o s := switchBack_iff.1 (q.switchBack W t m o s)
theorem update_det (t : Thread) (path name : O) (d : Nat) (u : Option (Update O)) (s : St O S) : F.update W t path name d u s = update_ W t path name d u s := update_iff.1 (q.update W t path name d u s)
theorem finish_det (t : Thread) (mod : O) (v : Val O) (name : O) (modules : Option O) (s : St O S) : F.finish W t mod v name modules s = finish_ W t mod v name modules s := finish_iff.1 (q.finish W t mod v name modules s)
theorem reload_det (t : Thread) (v : Val O) (info : Info O) (s : St O S) : F.reload W t v info s = reload_ W t v info s := reload_iff.1 (q.reload W t v info s)
theorem modexport_det (x : Nat) (info : Info O) (spec : O) (s : St O S) : F.modexport W x info spec s = modexport_ W x info spec s := modexport_iff.1 (q.modexport W x info spec s)
theorem find_det (t : Thread) (info : Info O) (s : St O S) : F.find W t info s = find_ W t info s := by
  have h := q.find W t info s
  unfold FindSays at h; simp only [reload_det q W] at h
  exact find_iff.1 h
theorem run_det (t : Thread) (p0 : Nat) (info : Info O) (spec modules : O) (s : St O S) : F.run W t p0 info spec modules s = run_ W t p0 info spec modules s := by
  have h := q.run W t p0 info spec modules s
  unfold RunSays Single Added at h; simp only [reload_det q W, switchTo_det q W, switchBack_det q W, finish_det q W, update_det q W] at h
  exact (run_iff (modules := modules)).1 h
theorem clearSingle_det (interp : Nat) (name path : O) (s : St O S) : F.clearSingle W interp name path s = clearSingle_ W interp name path s := by
  have h := q.clearSingle W interp name path s
  unfold ClearSays at h; simp only [switchTo_det q W, switchBack_det q W] at h
  exact clear_iff.1 h
theorem clearExtension_det (name filename : O) (s : St O S) : F.clearExtension W name filename s = clearExtension_ W name filename s := by
  have h := q.clearExtension W name filename s
  have g := law.clearExtension W name filename s
  simp only [clearSingle_det q W] at h
  by_cases k : (clearSingle_ W s.thread.interp name filename s).1 < 0
  · rw [h.1 k]; exact (g.1 k).symm
  · have k : 0 ≤ (clearSingle_ W s.thread.interp name filename s).1 := by omega
    rw [h.2 k]; exact (g.2 k).symm
theorem fixup_det (t : Thread) (mod : O) (name : List Nat) (modules : Option O) (s : St O S) : F.fixup W t mod name modules s = fixup_ W t mod name modules s := by
  have h := q.fixup W t mod name modules s
  unfold FixupSays at h; simp only [finish_det q W, update_det q W] at h
  exact fixup_iff.1 h
end
end PyLean.CoreLibs.Irx
