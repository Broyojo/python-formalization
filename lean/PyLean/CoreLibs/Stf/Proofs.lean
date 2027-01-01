import PyLean.CoreLibs.Stf.Laws

/-! Stf: the functions as they are written have the laws, and the laws leave one answer. -/

namespace PyLean.CoreLibs.Stf
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- None for NULL, as the mirror has it -/
def orNone (o : Option O) : O := match o with
  | none => W.nothing
  | some a => a
theorem orNone_is (o : Option O) : OrNone W o (orNone W o) := by
  cases o with
  | none => exact ⟨fun _ h => (by cases h), fun _ => rfl⟩
  | some a => exact ⟨fun _ h => by (cases h; rfl), fun h => by cases h⟩
theorem orNone_eq {o : Option O} {v : O} (h : OrNone W o v) : v = orNone W o := by
  cases o with
  | none => exact h.2 rfl
  | some a => exact h.1 a rfl
theorem done_is (c : Int × S) (r : Option O × S) : Done W c r ↔ r = if c.1 < 0 then (none, c.2) else (some W.nothing, c.2) := by
  unfold Done
  by_cases n : c.1 < 0
  · rw [if_pos n]; exact ⟨fun h => h.1 n, fun h => ⟨fun _ => h, fun p => by omega⟩⟩
  · rw [if_neg n]; exact ⟨fun h => h.2 (by omega), fun h => ⟨fun p => absurd p n, fun _ => h⟩⟩
theorem sets_is (set : Func → Option O → S → Int × S) (func : Func) (f : O) (s : S) (r : Option O × S) : Sets W set func f s r ↔
    r = if f = W.nothing then (if (set .null none s).1 < 0 then (none, (set .null none s).2) else (some W.nothing, (set .null none s).2)) else (if (set func (some f) s).1 < 0 then (none, (set func (some f) s).2) else (some W.nothing, (set func (some f) s).2)) := by
  unfold Sets
  simp only [done_is]
  by_cases z : f = W.nothing
  · rw [if_pos z]; exact ⟨fun h => h.1 z, fun h => ⟨fun _ => h, fun n => absurd z n⟩⟩
  · rw [if_neg z]; exact ⟨fun h => h.2 z, fun h => ⟨fun n => absurd n z, fun _ => h⟩⟩
/-- The answer of a setter of a hook, as the mirror has it -/
def set_ (f : Option O → S → Int × S) (o : Option O) (s : S) : Int × S := match o with
  | none => (0, s)
  | some h => if h ≠ W.nothing then f (some h) s else f none s
theorem after_is (f : Option O → S → Int × S) (o : Option O) (s : S) (failed next : S → Prop) : After W f o s failed next ↔ if (set_ W f o s).1 < 0 then failed (set_ W f o s).2 else next (set_ W f o s).2 := by
  have on : ∀ c : Int × S, ((c.1 < 0 → failed c.2) ∧ (0 ≤ c.1 → next c.2)) ↔ if c.1 < 0 then failed c.2 else next c.2 := fun c => by
    by_cases n : c.1 < 0
    · rw [if_pos n]; exact ⟨fun h => h.1 n, fun h => ⟨fun _ => h, fun p => by omega⟩⟩
    · rw [if_neg n]; exact ⟨fun h => h.2 (by omega), fun h => ⟨fun p => absurd p n, fun _ => h⟩⟩
  unfold After
  simp only [on]
  cases o with
  | none => exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ q => by cases q⟩⟩
  | some h =>
    by_cases z : h = W.nothing
    · simp only [set_, if_neg (show ¬h ≠ W.nothing from fun n => n z)]
      exact ⟨fun k => (k.2 h rfl).1 z, fun k => ⟨fun q => by (cases q), fun _ q => by cases q; exact ⟨fun _ => k, fun n => absurd z n⟩⟩⟩
    · simp only [set_, if_pos (show h ≠ W.nothing from z)]
      exact ⟨fun k => (k.2 h rfl).2 z, fun k => ⟨fun q => by (cases q), fun _ q => by cases q; exact ⟨fun n => absurd n z, fun _ => k⟩⟩⟩
/-- The object that is no hook -/
def bad_ (o : Option O) : Option O := match o with
  | none => none
  | some f => if f ≠ W.nothing then (if W.callable f = false then some f else none) else none
theorem bad_is (o : Option O) (f : O) : Bad W o f ↔ bad_ W o = some f := by
  cases o with
  | none => exact ⟨fun h => by (cases h.1), fun h => by cases h⟩
  | some g =>
    simp only [Bad, bad_]
    by_cases z : g = W.nothing
    · rw [if_neg (fun n => n z)]; exact ⟨fun h => by (have y := h.1; cases y; exact absurd z h.2.1), fun h => by cases h⟩
    · rw [if_pos z]
      cases c : W.callable g with
      | false => rw [if_pos rfl]; exact ⟨fun h => h.1, fun h => by cases h; exact ⟨rfl, z, c⟩⟩
      | true => rw [if_neg (by decide)]; exact ⟨fun h => by (have y := h.1; cases y; have y := h.2.2; rw [c] at y; cases y), fun h => by cases h⟩
theorem setHooks_eq (args : O) (kw : Option O) (s : S) : setHooks_ W args kw s = match W.parse args kw (cs "|OO") hookNames s with
    | (none, s) => (none, s)
    | (some (firstiter, finalizer), s) => match bad_ W finalizer with
      | some f => (none, W.typeError (cs "callable finalizer expected, got ") f s)
      | none => match bad_ W firstiter with
        | some f => (none, W.typeError (cs "callable firstiter expected, got ") f s)
        | none => if (set_ W W.setFinalizer finalizer s).1 < 0 then (none, (set_ W W.setFinalizer finalizer s).2) else
          if (set_ W W.setFirstiter firstiter (set_ W W.setFinalizer finalizer s).2).1 < 0 then (none, (W.setFinalizer (W.finalizer s) (set_ W W.setFirstiter firstiter (set_ W W.setFinalizer finalizer s).2).2).2)
          else (some W.nothing, (set_ W W.setFirstiter firstiter (set_ W W.setFinalizer finalizer s).2).2) := rfl
/-- The law of set_asyncgen_hooks() for one answer r -/
def HooksLaw (args : O) (kw : Option O) (s : S) (r : Option O × S) : Prop :=
    let p := W.parse args kw (cs "|OO") [cs "firstiter", cs "finalizer"] s
    (p.1 = none → r = (none, p.2)) ∧
    ∀ firstiter finalizer, p.1 = some (firstiter, finalizer) →
      (∀ f, Bad W finalizer f → r = (none, W.typeError (cs "callable finalizer expected, got ") f p.2)) ∧
      ((∀ f, ¬Bad W finalizer f) →
        (∀ f, Bad W firstiter f → r = (none, W.typeError (cs "callable firstiter expected, got ") f p.2)) ∧
        ((∀ f, ¬Bad W firstiter f) →
          After W W.setFinalizer finalizer p.2 (fun t => r = (none, t)) fun t =>
          After W W.setFirstiter firstiter t (fun u => r = (none, (W.setFinalizer (W.finalizer p.2) u).2)) fun u => r = (some W.nothing, u)))
theorem setHooks_is (args : O) (kw : Option O) (s : S) (r : Option O × S) : HooksLaw W args kw s r ↔ r = setHooks_ W args kw s := by
  rw [setHooks_eq]
  unfold HooksLaw
  simp only [bad_is, after_is, hookNames]
  rcases W.parse args kw (cs "|OO") [cs "firstiter", cs "finalizer"] s with ⟨_ | ⟨a, b⟩, t⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun _ _ q => by cases q⟩⟩
  · refine ⟨fun h => ?_, fun h => ⟨fun q => by (cases q), fun _ _ q => ?_⟩⟩
    · have h := h.2 a b rfl
      simp only
      cases x : bad_ W b with
      | some f => exact h.1 f x
      | none =>
        have h := h.2 (fun f => by rw [x]; exact fun q => by cases q)
        cases y : bad_ W a with
        | some f => exact h.1 f y
        | none =>
          have h := h.2 (fun f => by rw [y]; exact fun q => by cases q)
          simp only
          split <;> rename_i n
          · rw [if_pos n] at h; exact h
          · rw [if_neg n] at h
            split <;> rename_i m
            · rw [if_pos m] at h; exact h
            · rw [if_neg m] at h; exact h
    · cases q
      simp only at h
      cases x : bad_ W b with
      | some f =>
        rw [x] at h
        exact ⟨fun _ q => by (cases q; exact h), fun n => absurd rfl (n f)⟩
      | none =>
        rw [x] at h
        refine ⟨fun _ q => by (cases q), fun _ => ?_⟩
        cases y : bad_ W a with
        | some f =>
          rw [y] at h
          exact ⟨fun _ q => by (cases q; exact h), fun n => absurd rfl (n f)⟩
        | none =>
          rw [y] at h
          refine ⟨fun _ q => by (cases q), fun _ => ?_⟩
          simp only at h
          split <;> rename_i n
          · rw [if_pos n] at h; exact h
          · rw [if_neg n] at h
            split <;> rename_i m
            · rw [if_pos m] at h; exact h
            · rw [if_neg m] at h; exact h
theorem traced_is (frame : O) (c : Option O × S) (r : Int × S) : Traced W frame c r ↔ r = match c with
    | (none, s) => (-1, W.setFTrace frame none (W.setTrace .null none s).2)
    | (some v, s) => if v ≠ W.nothing then (0, W.setFTrace frame (some v) s) else (0, s) := by
  unfold Traced
  rcases c with ⟨_ | v, s⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun q => by (cases q), fun _ q => by cases q⟩⟩
  · by_cases z : v = W.nothing
    · subst z
      rw [show (match ((some W.nothing, s) : Option O × S) with | (none, s) => (-1, W.setFTrace frame none (W.setTrace .null none s).2) | (some v, s) => if v ≠ W.nothing then ((0 : Int), W.setFTrace frame (some v) s) else (0, s)) = (0, s) from if_neg (fun n => n rfl)]
      exact ⟨fun h => h.2.1 rfl, fun h => ⟨fun q => by (cases q), fun _ => h, fun _ q n => by cases q; exact absurd rfl n⟩⟩
    · simp only [if_pos (show v ≠ W.nothing from z)]
      exact ⟨fun h => h.2.2 v rfl z, fun h => ⟨fun q => by (cases q), fun q => by (cases q; exact absurd rfl z), fun _ q _ => by cases q; exact h⟩⟩
theorem trace_eq (self frame : O) (what : Fin 8) (arg : Option O) (s : S) : trace_ W self frame what arg s = match (if what = 0 then some self else W.fTrace frame s) with
    | none => (0, s)
    | some c => match call_ W c frame what arg s with
      | (none, s) => (-1, W.setFTrace frame none (W.setTrace .null none s).2)
      | (some v, s) => if v ≠ W.nothing then (0, W.setFTrace frame (some v) s) else (0, s) := rfl
theorem trace_is (self frame : O) (what : Fin 8) (arg : Option O) (s : S) (r : Int × S) :
    ((what = 0 → Traced W frame (call_ W self frame what arg s) r) ∧
    (what ≠ 0 → (W.fTrace frame s = none → r = (0, s)) ∧ ∀ c, W.fTrace frame s = some c → Traced W frame (call_ W c frame what arg s) r)) ↔ r = trace_ W self frame what arg s := by
  rw [trace_eq]
  simp only [traced_is]
  by_cases z : what = 0
  · rw [if_pos z]; exact ⟨fun h => h.1 z, fun h => ⟨fun _ => h, fun n => absurd z n⟩⟩
  · rw [if_neg z]
    cases f : W.fTrace frame s with
    | none => exact ⟨fun h => (h.2 z).1 rfl, fun h => ⟨fun n => absurd n z, fun _ => ⟨fun _ => h, fun _ q => by cases q⟩⟩⟩
    | some c => exact ⟨fun h => (h.2 z).2 c rfl, fun h => ⟨fun n => absurd n z, fun _ => ⟨fun q => by (cases q), fun _ q => by cases q; exact h⟩⟩⟩
theorem profile_is (self frame : O) (what : Fin 8) (arg : Option O) (s : S) (r : Int × S) : let c := call_ W self frame what arg s
    ((c.1 = none → r = (-1, (W.setProfile .null none c.2).2)) ∧ (c.1 ≠ none → r = (0, c.2))) ↔ r = profile_ W self frame what arg s := by
  simp only [profile_]
  rcases call_ W self frame what arg s with ⟨_ | v, t⟩
  · exact ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun n => absurd rfl n⟩⟩
  · exact ⟨fun h => h.2 (fun q => by cases q), fun h => ⟨fun q => by (cases q), fun _ => h⟩⟩
theorem settraceAll_eq (f : O) (s : S) : settraceAll_ W f s = if f = W.nothing then (if (W.setTraceAll .null none s).1 < 0 then (none, (W.setTraceAll .null none s).2) else (some W.nothing, (W.setTraceAll .null none s).2)) else (if (W.setTraceAll .trace (some f) s).1 < 0 then (none, (W.setTraceAll .trace (some f) s).2) else (some W.nothing, (W.setTraceAll .trace (some f) s).2)) := by
  unfold settraceAll_
  by_cases z : f = W.nothing <;> simp [z]
theorem setprofileAll_eq (f : O) (s : S) : setprofileAll_ W f s = if f = W.nothing then (if (W.setProfileAll .null none s).1 < 0 then (none, (W.setProfileAll .null none s).2) else (some W.nothing, (W.setProfileAll .null none s).2)) else (if (W.setProfileAll .profile (some f) s).1 < 0 then (none, (W.setProfileAll .profile (some f) s).2) else (some W.nothing, (W.setProfileAll .profile (some f) s).2)) := by
  unfold setprofileAll_
  by_cases z : f = W.nothing <;> simp [z]
end

theorem law : Law fns where
  call W callback frame arg s v h e m := by
    rw [orNone_eq W h]
    simp only [events, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  profile W self frame what arg s := (profile_is W self frame what arg s _).2 rfl
  trace W self frame what arg s := (trace_is W self frame what arg s _).2 rfl
  settrace W f s := (sets_is W _ _ f s _).2 rfl
  settraceAll W f s := (sets_is W _ _ f s _).2 (settraceAll_eq W f s)
  gettrace W s v h := by rw [orNone_eq W h]; simp only [fns, gettrace_, orNone]; cases W.traceObj s <;> rfl
  setprofile W f s := (sets_is W _ _ f s _).2 rfl
  setprofileAll W f s := (sets_is W _ _ f s _).2 (setprofileAll_eq W f s)
  getprofile W s v h := by rw [orNone_eq W h]; simp only [fns, getprofile_, orNone]; cases W.profileObj s <;> rfl
  setHooks W args kw s := (setHooks_is W args kw s _).2 rfl
  getHooks W s a b ha hb := by
    rw [orNone_eq W ha, orNone_eq W hb]
    simp only [fns, getHooks_]
    rcases W.newHooks s with ⟨_ | h, t⟩
    · exact ⟨fun _ => rfl, fun _ q => by cases q⟩
    · exact ⟨fun q => by (cases q), fun _ q => by cases q; rfl⟩

section
variable {F : Fns} (q : Law F) {O S : Type} [DecidableEq O] (W : World O S)
include q
theorem call_det callback frame what arg s : F.call W callback frame what arg s = call_ W callback frame what arg s := by
  have a := fun e m => (q.call W callback frame arg s _ (orNone_is W arg) e m).trans (law.call W callback frame arg s _ (orNone_is W arg) e m).symm
  have b : ∀ w : Fin 8, (w, (events.getD w.val (0, [])).2) ∈ events := by decide
  exact a _ (b what)
theorem profile_det self frame what arg s : F.profile W self frame what arg s = profile_ W self frame what arg s := (profile_is W self frame what arg s _).1 (by simpa only [call_det q] using q.profile W self frame what arg s)
theorem trace_det self frame what arg s : F.trace W self frame what arg s = trace_ W self frame what arg s := (trace_is W self frame what arg s _).1 (by simpa only [call_det q] using q.trace W self frame what arg s)
theorem settrace_det f s : F.settrace W f s = settrace_ W f s := ((sets_is W _ _ f s _).1 (q.settrace W f s)).trans ((sets_is W _ _ f s _).1 (law.settrace W f s)).symm
theorem settraceAll_det f s : F.settraceAll W f s = settraceAll_ W f s := ((sets_is W _ _ f s _).1 (q.settraceAll W f s)).trans ((sets_is W _ _ f s _).1 (law.settraceAll W f s)).symm
theorem setprofile_det f s : F.setprofile W f s = setprofile_ W f s := ((sets_is W _ _ f s _).1 (q.setprofile W f s)).trans ((sets_is W _ _ f s _).1 (law.setprofile W f s)).symm
theorem setprofileAll_det f s : F.setprofileAll W f s = setprofileAll_ W f s := ((sets_is W _ _ f s _).1 (q.setprofileAll W f s)).trans ((sets_is W _ _ f s _).1 (law.setprofileAll W f s)).symm
theorem gettrace_det s : F.gettrace W s = gettrace_ W s := (q.gettrace W s _ (orNone_is W _)).trans (law.gettrace W s _ (orNone_is W _)).symm
theorem getprofile_det s : F.getprofile W s = getprofile_ W s := (q.getprofile W s _ (orNone_is W _)).trans (law.getprofile W s _ (orNone_is W _)).symm
theorem setHooks_det args kw s : F.setHooks W args kw s = setHooks_ W args kw s := (setHooks_is W args kw s _).1 (q.setHooks W args kw s)
theorem getHooks_det s : F.getHooks W s = getHooks_ W s := by
  have a := q.getHooks W s _ _ (orNone_is W _) (orNone_is W _)
  have b := law.getHooks W s _ _ (orNone_is W _) (orNone_is W _)
  cases n : (W.newHooks s).1 with
  | none => exact (a.1 n).trans (b.1 n).symm
  | some h => exact (a.2 h n).trans (b.2 h n).symm
end
end PyLean.CoreLibs.Stf
