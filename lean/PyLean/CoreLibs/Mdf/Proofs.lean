import PyLean.CoreLibs.Mdf.Laws
import PyLean.CoreLibs.Frm.Use

/-! The laws of Mdf hold for the functions as they are written, and leave one answer. -/

namespace PyLean.CoreLibs.Mdf
open PyLean.CoreLibs.Flp (Exc T cs and_pow)

variable {O S : Type} [DecidableEq O]
section
variable (W : World O S)
theorem ran_ok (m f : O) (s : St O S) (ret : Int) (exc : Option (Exc O)) (s' : St O S) (h : W.call f m s = ((ret, exc), s')) : Ran W m ret exc s' (runExec_ W m f s) := by
  unfold runExec_; rw [h]
  refine ⟨fun a b => by simp [a, b], fun e a b => by simp [a, b], fun a b => ?_, fun e a b => ⟨fun e' s2 c => by simp [a, b, c], fun t s2 c => by simp [a, b, c]⟩⟩
  simp only [a, b, ne_eq, not_false_eq_true, if_true, after]
  rcases W.repr m s' with ⟨_ | _, _⟩ <;> rfl
theorem ran_det {m : O} {ret : Int} {exc : Option (Exc O)} {s : St O S} {y y' : Res O S Unit} (h : Ran W m ret exc s y) (h' : Ran W m ret exc s y') : y = y' := by
  obtain ⟨a, b, c, d⟩ := h; obtain ⟨a', b', c', d'⟩ := h'
  by_cases r : ret = 0 <;> cases x : exc with
  | none => first | exact (a r x).trans (a' r x).symm | exact (c r x).trans (c' r x).symm
  | some e =>
    first
    | exact (b e r x).trans (b' e r x).symm
    | (rcases z : W.repr m s with ⟨_ | _, s'⟩
       · exact ((d e r x).1 _ _ z).trans ((d' e r x).1 _ _ z).symm
       · exact ((d e r x).2 _ _ z).trans ((d' e r x).2 _ _ z).symm)
theorem alloc_ok (m : O) (s : St O S) : allocState_ W m s = if W.isModule m = true then (.ok (), allocated m s) else (.error (.plain (expected W m)), s) := by
  unfold allocState_ allocated
  cases W.isModule m
  · rfl
  · by_cases a : 0 ≤ (s.mods m).size <;> by_cases b : (s.mods m).state = none <;> simp [a, b, St.on]
theorem running_ok (m : O) : ∀ (l : List (Slot O)) (s : St O S), Running (runExec_ W m) l s (execLoop_ W m l s) := by
  intro l; induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; cases a with
    | invalid e => rfl
    | other => exact ih s
    | exec f => exact ⟨fun e s' h => by simp only [execLoop_, h], fun s' h => by simp only [execLoop_, h]; exact ih s'⟩
theorem running_det {run : O → St O S → Res O S Unit} : ∀ (l : List (Slot O)) (s : St O S) {y y' : Res O S Unit}, Running run l s y → Running run l s y' → y = y' := by
  intro l; induction l with
  | nil => intro s y y' h h'; exact h.trans h'.symm
  | cons a l ih => intro s y y' h h'; cases a with
    | invalid e => exact Eq.trans h (Eq.symm h')
    | other => exact ih s h h'
    | exec f =>
      rcases z : run f s with ⟨_ | _, s'⟩
      · exact (h.1 _ _ z).trans (h'.1 _ _ z).symm
      · exact ih s' (h.2 _ z) (h'.2 _ z)
theorem bits (n : Nat) : (n &&& 0x10 ≠ 0 ∨ n &&& 0x20 ≠ 0) ↔ (n.testBit 4 = true ∨ n.testBit 5 = true) := or_congr (and_pow n 4) (and_pow n 5)
theorem adding_ok (m name : O) : ∀ (l : List (Meth O)) (s : St O S), Adding W m name l s (addMethods_ W m name l s) := by
  intro l; induction l with
  | nil => intro s; rfl
  | cons d l ih =>
    intro s; unfold addMethods_ Adding; simp only [bits]
    refine ⟨fun h => by rw [if_pos h]; rfl, fun a b => ?_⟩
    rw [if_neg (by simp [a, b])]
    refine ⟨fun e s' h => by rw [h], fun f s1 h => ⟨fun e s' k => by rw [h]; simp only [k], fun s' k => ?_⟩⟩
    rw [h]; simp only [k]; exact ih s'
theorem adding_det {m name : O} : ∀ (l : List (Meth O)) (s : St O S) {y y' : Res O S Unit}, Adding W m name l s y → Adding W m name l s y' → y = y' := by
  intro l; induction l with
  | nil => intro s y y' h h'; exact h.trans h'.symm
  | cons d l ih =>
    intro s y y' h h'
    by_cases c : d.flags.testBit 4 = true ∨ d.flags.testBit 5 = true
    · exact (h.1 c).trans (h'.1 c).symm
    · have a : d.flags.testBit 4 = false := by simpa using fun x => c (.inl x)
      have b : d.flags.testBit 5 = false := by simpa using fun x => c (.inr x)
      have h := h.2 a b; have h' := h'.2 a b
      rcases z : W.newFunction d m name s with ⟨_ | f, s1⟩
      · exact (h.1 _ _ z).trans (h'.1 _ _ z).symm
      · have h := h.2 _ _ z; have h' := h'.2 _ _ z
        rcases z : W.setAttr m d.name f s1 with ⟨_ | _, s2⟩
        · exact (h.1 _ _ z).trans (h'.1 _ _ z).symm
        · exact ih s2 (h.2 _ z) (h'.2 _ z)
theorem strcpy_ok : ∀ b : List Nat, strcpy_ b = b.takeWhile (· ≠ 0) ++ [0] := by
  intro b; induction b with
  | nil => rfl
  | cons a b ih => cases a with
    | zero => rfl
    | succ n => simp [strcpy_, ih]
theorem under_iff (k : O) : (char_ W k 0 = '_' ∧ char_ W k 1 ≠ '_') ↔ Under W k := by
  unfold char_ Under
  match W.text k with
  | [] => simp
  | [c] => simp; exact ⟨fun h => ⟨[], ⟨h, rfl⟩, by simp⟩, fun ⟨_, h, _⟩ => h.1⟩
  | c :: c' :: l => simp; exact ⟨fun h => ⟨c' :: l, ⟨h.1, rfl⟩, by simpa using h.2⟩, fun ⟨_, ⟨h, e⟩, n⟩ => ⟨h, by subst e; simpa using n⟩⟩
theorem loop_ok (v : Int) (mark : String) (p : O → Bool) : ∀ d : List (O × O), clearLoop_ W v mark p d =
    (d.map fun q => if q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ p q.1 = true then (q.1, W.none) else q, (d.filter fun q => decide (q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ p q.1 = true)).map (·.1),
     ((d.filter fun q => decide (q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ p q.1 = true)).map (·.1)).flatMap (said W v mark)) := by
  intro d; induction d with
  | nil => rfl
  | cons q d ih =>
    obtain ⟨k, w⟩ := q
    simp only [clearLoop_, ih]
    by_cases a : w ≠ W.none ∧ W.isStr k = true
    · by_cases b : p k = true
      · have c : w ≠ W.none ∧ W.isStr k = true ∧ p k = true := ⟨a.1, a.2, b⟩
        rw [if_pos a, if_pos b, List.map_cons, List.filter_cons_of_pos (by simpa using c), if_pos c]
        simp only [List.map_cons, List.flatMap_cons]
        congr 3
        unfold said; by_cases x : 1 < v
        · have x' : v > 1 := x
          rw [if_pos x']; cases W.utf8 k <;> simp [x, Except.toOption]
        · have x' : ¬v > 1 := x
          rw [if_neg x', if_neg fun h => x h.1]
      · have c : ¬(w ≠ W.none ∧ W.isStr k = true ∧ p k = true) := fun h => b h.2.2
        rw [if_pos a, if_neg b, List.map_cons, List.filter_cons_of_neg (by simpa using c), if_neg c]
    · have c : ¬(w ≠ W.none ∧ W.isStr k = true ∧ p k = true) := fun h => a ⟨h.1, h.2.1⟩
      rw [if_neg a, List.map_cons, List.filter_cons_of_neg (by simpa using c), if_neg c]
theorem builtins_not_under (k : O) (h : W.text k = cs "__builtins__") : ¬Under W k := fun ⟨l, a, b⟩ => by
  rw [h] at a; have : l = cs "_builtins__" := by simpa [cs] using a.symm
  subst this; exact b rfl
theorem clearDict_ok (v : Int) (d : List (O × O)) : clearDict_ W v d = cleared W v d := by
  unfold clearDict_ cleared; dsimp only
  have p1 : ∀ q : O × O, (q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ char_ W q.1 0 = '_' ∧ char_ W q.1 1 ≠ '_') ↔ Taken W q ∧ Under W q.1 := fun q => by
    rw [under_iff]
    exact ⟨fun h => ⟨⟨h.2.1, h.1, fun x => builtins_not_under W _ x h.2.2⟩, h.2.2⟩, fun h => ⟨h.1.2.1, h.1.1, h.2⟩⟩
  have p2 : ∀ k : O, (char_ W k 0 ≠ '_' ∨ W.text k ≠ cs "__builtins__") ↔ W.text k ≠ cs "__builtins__" := fun k =>
    ⟨fun h x => h.elim (fun y => y (by unfold char_; rw [x]; rfl)) fun y => y x, .inr⟩
  rw [loop_ok, loop_ok]
  simp only [decide_eq_true_eq, p1, p2]
  have q2 : ∀ q : O × O, let r := if Taken W q ∧ Under W q.1 then (q.1, W.none) else q
      (r.2 ≠ W.none ∧ W.isStr r.1 = true ∧ W.text r.1 ≠ cs "__builtins__") ↔ Taken W q ∧ ¬Under W q.1 := fun q => by
    dsimp only; by_cases h : Taken W q ∧ Under W q.1
    · rw [if_pos h]; simp [h.2]
    · rw [if_neg h]; exact ⟨fun x => ⟨⟨x.2.1, x.1, x.2.2⟩, fun u => h ⟨⟨x.2.1, x.1, x.2.2⟩, u⟩⟩, fun x => ⟨x.1.2.1, x.1.1, x.1.2.2⟩⟩
  have f2 : ((d.map fun q => if Taken W q ∧ Under W q.1 then (q.1, W.none) else q).filter fun q => decide (q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ W.text q.1 ≠ cs "__builtins__")).map (·.1) = (d.filter fun q => decide (Taken W q ∧ ¬Under W q.1)).map (·.1) := by
    rw [List.filter_map, List.map_map]
    have : (fun q : O × O => decide (q.2 ≠ W.none ∧ W.isStr q.1 = true ∧ W.text q.1 ≠ cs "__builtins__")) ∘ (fun q => if Taken W q ∧ Under W q.1 then (q.1, W.none) else q) = fun q => decide (Taken W q ∧ ¬Under W q.1) := funext fun q => decide_eq_decide.2 (q2 q)
    rw [this]; congr 1; funext q; simp only [Function.comp]; split <;> rfl
  rw [f2, List.map_map]
  congr 1
  apply List.map_congr_left; intro q _
  simp only [Function.comp, q2 q]
  by_cases t : Taken W q <;> by_cases u : Under W q.1 <;> simp [t, u]
end

theorem law : Law fns where
  isExtension W m s := by
    show isExtension_ W m s = true ↔ _
    unfold isExtension_
    cases W.isModule m <;> cases (s.mods m).exec <;> cases (s.mods m).tokenIsDef <;> cases (s.mods m).token <;> simp
  getStateSize W m s := by show getStateSize_ W m s = _; unfold getStateSize_; cases W.isModule m <;> rfl
  getTokenGC W m s := by show getTokenGC_ W m s = _; unfold getTokenGC_; cases W.isModule m <;> rfl
  getToken W m s := by show getToken_ W m s = _; unfold getToken_; cases W.isModule m <;> rfl
  getDef W m s := by show getDef_ W m s = _; unfold getDef_; cases W.isModule m <;> rfl
  getStateGC W m s := by show getStateGC_ W m s = _; unfold getStateGC_; cases W.isModule m <;> rfl
  getState W m s := by show getState_ W m s = _; unfold getState_; cases W.isModule m <;> rfl
  runExec W m f s ret exc s' h := ran_ok W m f s ret exc s' h
  allocState W m s := alloc_ok W m s
  execDef W m d s := by
    show (_ → execDef_ W m d s = _) ∧ (_ → (_ → execDef_ W m d s = _) ∧ ∀ l, _ → Running (runExec_ W m) l _ (execDef_ W m d s))
    unfold execDef_; rw [alloc_ok]
    refine ⟨fun h => by simp [h], fun h => ⟨fun k => by simp [h, k], fun l k => ?_⟩⟩
    simp only [h, if_true, k]; exact running_ok W m l _
  exec W m s := by
    show (_ → exec_ W m s = _) ∧ (_ → (∀ f, _ → exec_ W m s = runExec_ W m f _) ∧ (_ → (∀ d, _ → _ → exec_ W m s = execDef_ W m d s) ∧ (_ → exec_ W m s = _)))
    have e : ((allocated m s).mods m).exec = (s.mods m).exec := by unfold allocated; split <;> simp [St.on]
    have t : defOf_ m (allocated m s) = defOf_ m s := by unfold defOf_ allocated; split <;> simp [St.on]
    have twice : ((allocated m s).mods m).state = none → ¬0 ≤ ((allocated m s).mods m).size := by unfold allocated; split <;> simp_all [St.on]
    unfold exec_; rw [alloc_ok]
    refine ⟨fun h => by simp [h], fun h => ⟨fun f k => by simp [h, e, k], fun k => ⟨fun d a b => ?_, fun a => ?_⟩⟩⟩
    · have : defOf_ m s = some d := by simp [defOf_, a, b]
      simp only [h, if_true, e, k, t, this]
      unfold execDef_; rw [alloc_ok, alloc_ok]; simp only [h, if_true]
      have : allocated m (allocated m s) = allocated m s := by
        conv => lhs; unfold allocated
        exact if_neg fun x => twice x.1 x.2
      rw [this]
    · have : defOf_ m s = none := by unfold defOf_; rcases a with a | a <;> simp [a]
      simp only [h, if_true, e, k, t, this]
  checkApi W name v s := by
    show (_ → checkApi_ W name v s = _) ∧ (_ → _ → checkApi_ W name v s = _)
    unfold checkApi_
    refine ⟨fun h => if_neg fun x => h.elim x.1 x.2, fun a b => ?_⟩
    rw [if_pos ⟨a, b⟩]
    have : cs ": This Python has API version " ++ int 1013 ++ cs ", module " = cs ": This Python has API version 1013, module " := by decide
    simp only [List.append_assoc] at this ⊢
    rw [← this]; simp only [List.append_assoc]
    unfold lift after; split <;> simp_all
  addMethods W m name l s := adding_ok W m name l s
  addFunctions W m l s := by show addFunctions_ W m l s = _; unfold addFunctions_ after; rcases W.nameObject m s with ⟨_ | _, _⟩ <;> rfl
  filename W m maxlen s := by
    show filename_ W m maxlen s = _
    unfold filename_ after; rcases W.filenameObject m s with ⟨_ | o, s'⟩
    · rfl
    · dsimp only; split
      · rfl
      · cases W.utf8 o with
        | error e => rfl
        | ok b =>
          dsimp only; rw [strcpy_ok]
          by_cases h : (b.length : Int) ≤ maxlen
          · rw [if_pos h, if_neg (by omega)]
          · rw [if_neg h, if_pos (by omega)]; rfl
  clearDict W v d := clearDict_ok W v d
  clear W v m s := by
    show (_ → clear_ W v m s = _) ∧ ∀ d, _ → clear_ W v m s = _
    unfold clear_; exact ⟨fun h => by rw [h], fun d h => by rw [h]; rfl⟩
  tpClear W m s := by
    show (_ → tpClear_ W m s = _) ∧ ∀ f, _ → ∀ res exc s1, _ → _
    refine ⟨fun h => ?_, fun f h res exc s1 k => ?_⟩
    · unfold tpClear_; cases c : (s.mods m).clear with
      | none => rfl
      | some f =>
        have : ¬((s.mods m).size ≤ 0 ∨ (s.mods m).state ≠ none) := fun x => h f ⟨c, fun y => x.elim (fun z => by omega) fun z => z y.2⟩
        simp only [this, if_false]
    · have g : (s.mods m).size ≤ 0 ∨ (s.mods m).state ≠ none := by
        by_cases z : (s.mods m).state = none
        · exact .inl (Int.not_lt.1 fun x => h.2 ⟨x, z⟩)
        · exact .inr z
      have e : tpClear_ W m s = _ := rfl
      dsimp only
      constructor <;> intro r <;> show tpClear_ W m s = _ <;> unfold tpClear_ <;> simp only [h.1, g, if_true, k, r, ne_eq, not_true_eq_false, not_false_eq_true, if_false] <;> cases exc <;> first | rfl | (cases (s1.mods m).name <;> rfl)

variable {F : Fns} (q : Law F)
include q
section
variable (W : World O S) (m : O) (s : St O S)
theorem isExtension_det : F.isExtension W m s = isExtension_ W m s := Frm.bool_eq (q.isExtension W m s) (law.isExtension W m s)
theorem runExec_det (f : O) : F.runExec W m f s = runExec_ W m f s := by
  rcases h : W.call f m s with ⟨⟨ret, exc⟩, s'⟩
  exact ran_det W (q.runExec W m f s ret exc s' h) (law.runExec W m f s ret exc s' h)
theorem execDef_det (d : O) : F.execDef W m d s = execDef_ W m d s := by
  obtain ⟨a, b⟩ := q.execDef W m d s; obtain ⟨a', b'⟩ := law.execDef W m d s
  cases h : W.isModule m
  · exact (a h).trans (a' h).symm
  · cases k : W.slots d with
    | none => exact ((b h).1 k).trans ((b' h).1 k).symm
    | some l =>
      have x := (b h).2 l k
      have : F.runExec W m = runExec_ W m := by funext f s; exact runExec_det q W m s f
      rw [this] at x; exact running_det l _ x ((b' h).2 l k)
theorem exec_det : F.exec W m s = exec_ W m s := by
  obtain ⟨a, b⟩ := q.exec W m s; obtain ⟨a', b'⟩ := law.exec W m s
  cases h : W.isModule m
  · exact (a h).trans (a' h).symm
  · cases k : (s.mods m).exec with
    | some f => exact ((b h).1 f k).trans ((runExec_det q W m _ f).trans ((b' h).1 f k).symm)
    | none =>
      have b := (b h).2 k; have b' := (b' h).2 k
      cases x : (s.mods m).tokenIsDef
      · exact (b.2 (.inl x)).trans (b'.2 (.inl x)).symm
      · cases y : (s.mods m).token with
        | none => exact (b.2 (.inr y)).trans (b'.2 (.inr y)).symm
        | some d => exact (b.1 d x y).trans ((execDef_det q W m s d).trans (b'.1 d x y).symm)
theorem checkApi_det (name : T) (v : Int) : F.checkApi W name v s = checkApi_ W name v s := by
  obtain ⟨a, b⟩ := q.checkApi W name v s; obtain ⟨a', b'⟩ := law.checkApi W name v s
  by_cases h : v = 1013 ∨ v = 3
  · exact (a h).trans (a' h).symm
  · exact (b (fun x => h (.inl x)) fun x => h (.inr x)).trans (b' (fun x => h (.inl x)) fun x => h (.inr x)).symm
theorem addMethods_det (name : O) (l : List (Meth O)) : F.addMethods W m name l s = addMethods_ W m name l s := adding_det W l s (q.addMethods W m name l s) (law.addMethods W m name l s)
theorem addFunctions_det (l : List (Meth O)) : F.addFunctions W m l s = addFunctions_ W m l s := by
  rw [q.addFunctions]; refine Eq.trans ?_ (law.addFunctions W m l s).symm
  congr; funext n s; exact addMethods_det q W m s n l
theorem clear_det (v : Int) : F.clear W v m s = clear_ W v m s := by
  obtain ⟨a, b⟩ := q.clear W v m s; obtain ⟨a', b'⟩ := law.clear W v m s
  cases h : (s.mods m).dict with
  | none => exact (a h).trans (a' h).symm
  | some d =>
    refine (b d h).trans (Eq.trans ?_ (b' d h).symm)
    rw [q.clearDict, law.clearDict]
theorem tpClear_det : F.tpClear W m s = tpClear_ W m s := by
  obtain ⟨a, b⟩ := q.tpClear W m s; obtain ⟨a', b'⟩ := law.tpClear W m s
  refine (Classical.em (∃ f, Asked (s.mods m) f)).elim (fun ⟨f, h⟩ => ?_) fun h => (a fun f x => h ⟨f, x⟩).trans (a' fun f x => h ⟨f, x⟩).symm
  rcases k : W.call f m s with ⟨⟨ret, exc⟩, s1⟩
  have b := b f h ret exc s1 k; have b' := b' f h ret exc s1 k
  by_cases r : ret = 0
  · exact (b.2 r).trans (b'.2 r).symm
  · exact (b.1 r).trans (b'.1 r).symm
end
end PyLean.CoreLibs.Mdf
