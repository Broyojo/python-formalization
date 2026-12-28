import PyLean.CoreLibs.ProfMod.Clock
import PyLean.CoreLibs.ProfMod.Run

/-! Lib/profile.py: the order of effects of a run, of the reports, of `_Utils`, and of calibration. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
variable {ω : Type} (W : World ω)

/-- The dispatcher that `__init__` has chosen for this clock is set as the profile function, `m` runs, and it is taken away, also after an exception; one of taking it away wins. -/
inductive Under {α : Type} (m : Prof → ω → R α × (Prof × ω)) (s : Prof) (w : ω) : R α → Prof → ω → Prop
  | notSet (e v) : W.setprofile (some s.clock.hook) w = (some e, v) → Under m s w (.error e) s v
  | ran (v r s' u x) : W.setprofile (some s.clock.hook) w = (none, v) → m s v = (r, (s', u)) → W.setprofile none u = (none, x) → Under m s w r s' x
  | notOff (v r s' u e x) : W.setprofile (some s.clock.hook) w = (none, v) → m s v = (r, (s', u)) → W.setprofile none u = (some e, x) → Under m s w (.error e) s' x
theorem under_way {α : Type} (m : Prof → ω → R α × (Prof × ω)) (s w) : Under W m s w (profiled W m s w).1 (profiled W m s w).2.1 (profiled W m s w).2.2 := by
  unfold profiled
  rcases h1 : W.setprofile (some s.clock.hook) w with ⟨_ | e, v⟩ <;> dsimp only
  · rcases h2 : m s v with ⟨r, s', u⟩; dsimp only
    rcases h3 : W.setprofile none u with ⟨_ | e, x⟩ <;> dsimp only
    · exact .ran _ _ _ _ _ h1 h2 h3
    · exact .notOff _ _ _ _ _ _ h1 h2 h3
  · exact .notSet _ _ h1
theorem under_eq {α : Type} {m : Prof → ω → R α × (Prof × ω)} {s w r s' v} (h : Under W m s w r s' v) : profiled W m s w = (r, (s', v)) := by
  unfold profiled
  cases h with
  | notSet e _ h => rw [h]
  | ran v _ _ u _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
  | notOff v r _ u e _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [h2]
/-- `runctx`: the command names the bottom frame if it is the only one; then it is executed with these dicts under the profile function. The answer is the profiler itself. -/
inductive RunctxWay (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref → Prof → ω → Prop
  | noCmd (e s') : CmdWay cmd s (.error e) s' → RunctxWay cmd g l s w (.error e) s' w
  | ran (s₁ r s' v) : CmdWay cmd s (.ok ()) s₁ → Under W (W.exec cmd g l) s₁ w r s' v → RunctxWay cmd g l s w (r.map fun _ => .self) s' v
/-- `runcall`: the repr of the function names the bottom frame; then it is called with all arguments, and its answer comes back. -/
inductive RuncallWay (func : Nat) (args : List Ref) (kw : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref → Prof → ω → Prop
  | noRepr (e v) : W.reprFunc func w = (.error e, v) → RuncallWay func args kw s w (.error e) s v
  | noCmd (t v e s') : W.reprFunc func w = (.ok t, v) → CmdWay t s (.error e) s' → RuncallWay func args kw s w (.error e) s' v
  | ran (t v s₁ r s' u) : W.reprFunc func w = (.ok t, v) → CmdWay t s (.ok ()) s₁ → Under W (W.call func args kw) s₁ v r s' u → RuncallWay func args kw s w r s' u
theorem runctx_way {s : Prof} (hi : Inv s) (cmd g l w) : RunctxWay W cmd g l s w (runctx W cmd g l s w).1 (runctx W cmd g l s w).2.1 (runctx W cmd g l s w).2.2 := by
  unfold runctx
  have h := cmd_way hi cmd
  rcases h1 : setCmd cmd s with ⟨e | _, s₁⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · exact .noCmd _ _ h
  · exact .ran _ _ _ _ h (under_way ..)
theorem runctx_eq {s : Prof} (hi : Inv s) {cmd g l w r s' v} (h : RunctxWay W cmd g l s w r s' v) : runctx W cmd g l s w = (r, (s', v)) := by
  unfold runctx
  cases h with
  | noCmd e _ h => rw [cmd_eq hi h]
  | ran s₁ _ _ _ h h1 => rw [cmd_eq hi h]; dsimp only; rw [under_eq W h1]
theorem runcall_way {s : Prof} (hi : Inv s) (func args kw w) : RuncallWay W func args kw s w (runcall W func args kw s w).1 (runcall W func args kw s w).2.1 (runcall W func args kw s w).2.2 := by
  unfold runcall
  rcases h0 : W.reprFunc func w with ⟨e | t, v⟩ <;> dsimp only
  · exact .noRepr _ _ h0
  · have h := cmd_way hi t
    rcases h1 : setCmd t s with ⟨e | _, s₁⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
    · exact .noCmd _ _ _ _ h0 h
    · exact .ran _ _ _ _ _ _ h0 h (under_way ..)
theorem runcall_eq {s : Prof} (hi : Inv s) {func args kw w r s' v} (h : RuncallWay W func args kw s w r s' v) : runcall W func args kw s w = (r, (s', v)) := by
  unfold runcall
  cases h with
  | noRepr e _ h => rw [h]
  | noCmd t _ e _ h h1 => rw [h]; dsimp only; rw [cmd_eq hi h1]
  | ran t v s₁ _ _ _ h h1 h2 => rw [h]; dsimp only; rw [cmd_eq hi h1]; exact under_eq W h2

/-! ### Reports -/

/-- `dump_stats`: the file is opened first; then `create_stats`, and its stats are written; the file is closed in any case, and an exception of closing wins. `C` says what `create_stats` does. -/
inductive Written {σ : Type} (H : Holder σ ω) (C : σ → ω → R Unit → σ → ω → Prop) (f : Nat) (s : σ) (w : ω) : R Unit → σ → ω → Prop
  | noStats (e s' v) : C s w (.error e) s' v → Written H C f s w (.error e) s' v
  | dumped (s' v st r u) : C s w (.ok ()) s' v → H.get s' = some st → H.ps.dump f st v = (r, u) → Written H C f s w r s' u
inductive DumpWay {σ : Type} (H : Holder σ ω) (C : σ → ω → R Unit → σ → ω → Prop) (file : Txt) (s : σ) (w : ω) : R Unit → σ → ω → Prop
  | noFile (e v) : H.ps.opens file true w = (.error e, v) → DumpWay H C file s w (.error e) s v
  | closed (f v r s' u x) : H.ps.opens file true w = (.ok f, v) → Written H C f s v r s' u → H.ps.close f u = (none, x) → DumpWay H C file s w r s' x
  | notClosed (f v r s' u e x) : H.ps.opens file true w = (.ok f, v) → Written H C f s v r s' u → H.ps.close f u = (some e, x) → DumpWay H C file s w (.error e) s' x
/-- `C` holds of `create_stats` for the object `s` and of nothing else, and there are stats after a success. -/
structure Makes {σ : Type} (H : Holder σ ω) (C : σ → ω → R Unit → σ → ω → Prop) (s : σ) : Prop where
  way : ∀ w, C s w (H.create s w).1 (H.create s w).2.1 (H.create s w).2.2
  eq : ∀ {w r s' v}, C s w r s' v → H.create s w = (r, (s', v))
  has : ∀ {w s' v}, C s w (.ok ()) s' v → ∃ st, H.get s' = some st
section
variable {σ : Type} {H : Holder σ ω} {C : σ → ω → R Unit → σ → ω → Prop} {s : σ}
theorem written_way (hc : Makes H C s) (f w) : Written H C f s w (bodyG H f (s, w)).1 (bodyG H f (s, w)).2.1 (bodyG H f (s, w)).2.2 := by
  unfold bodyG
  have h := hc.way w
  dsimp only
  rcases h1 : H.create s w with ⟨e | _, s', v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · exact .noStats _ _ _ h
  · obtain ⟨st, hs⟩ := hc.has h
    rw [hs]; exact .dumped _ _ st _ _ h hs rfl
theorem written_eq (hc : Makes H C s) {f w r s' v} (h : Written H C f s w r s' v) : bodyG H f (s, w) = (r, (s', v)) := by
  unfold bodyG; dsimp only
  cases h with
  | noStats e _ _ h => rw [hc.eq h]
  | dumped _ v st _ _ h h1 h2 => rw [hc.eq h]; dsimp only; rw [h1]; unfold liftG; dsimp only [Option.getD]; rw [h2]
theorem dump_unfold (H : Holder σ ω) (file s) (w : ω) : dumpG H file s w = match H.ps.opens file true w with
    | (.error e, v) => (.error e, (s, v))
    | (.ok f, v) => match H.ps.close f (bodyG H f (s, v)).2.2 with
      | (none, x) => ((bodyG H f (s, v)).1, ((bodyG H f (s, v)).2.1, x))
      | (some e, x) => (.error e, ((bodyG H f (s, v)).2.1, x)) := by
  unfold dumpG withFile
  rw [show (liftG H).opens file true (s, w) = ((H.ps.opens file true w).1, (s, (H.ps.opens file true w).2)) from rfl]
  rcases H.ps.opens file true w with ⟨e | f, v⟩ <;> dsimp only
  rw [show (liftG H).close f (bodyG H f (s, v)).2 = ((H.ps.close f (bodyG H f (s, v)).2.2).1, ((bodyG H f (s, v)).2.1, (H.ps.close f (bodyG H f (s, v)).2.2).2)) from rfl]
  rcases H.ps.close f (bodyG H f (s, v)).2.2 with ⟨_ | e, x⟩ <;> rfl
theorem dump_way (hc : Makes H C s) (file w) : DumpWay H C file s w (dumpG H file s w).1 (dumpG H file s w).2.1 (dumpG H file s w).2.2 := by
  rw [dump_unfold]
  rcases h1 : H.ps.opens file true w with ⟨e | f, v⟩ <;> dsimp only
  · exact .noFile _ _ h1
  · have h := written_way hc f v
    rcases h2 : H.ps.close f (bodyG H f (s, v)).2.2 with ⟨_ | e, x⟩ <;> dsimp only
    · exact .closed _ _ _ _ _ _ h1 h h2
    · exact .notClosed _ _ _ _ _ _ _ h1 h h2
theorem dump_eq (hc : Makes H C s) {file w r s' v} (h : DumpWay H C file s w r s' v) : dumpG H file s w = (r, (s', v)) := by
  rw [dump_unfold]
  cases h with
  | noFile e _ h => rw [h]
  | closed f v _ _ u _ h h1 h2 => rw [h]; dsimp only; rw [written_eq hc h1]; dsimp only; rw [h2]
  | notClosed f v r _ u e _ h h1 h2 => rw [h]; dsimp only; rw [written_eq hc h1]; dsimp only; rw [h2]
end
theorem makes {s : Prof} (hi : Inv s) : Makes (holder W) (CreateWay W.T) s where
  way w := create_way W.T hi w
  eq h := create_eq W.T hi h
  has h := by cases h with | done s₁ _ _ h h1 => subst h1; exact ⟨_, rfl⟩

/-- What the object `Stats(self)` holds when it has asked the profiler: `create_stats` is called, and the stats go over to the new object; the profiler keeps an empty dict. -/
inductive Taken {σ : Type} (H : Holder σ ω) (C : σ → ω → R Unit → σ → ω → Prop) (s : σ) (w : ω) : R Stats → σ → ω → Prop
  | raised (e s' v) : C s w (.error e) s' v → Taken H C s w (.error e) s' v
  | taken (s₁ st v) : C s w (.ok ()) s₁ v → H.get s₁ = some st → Taken H C s w (.ok st) (H.put s₁ []) v
/-- The totals over the stats -/
def fresh (st : Stats) : PstatsMod.Obj × R Unit := topLevelStats { ({} : PstatsMod.Obj) with stats := st }
/-- `print_stats`: the stats are taken; then `strip_dirs`, `sort_stats` with the items of a tuple or with the one argument, and `print_stats` on `sys.stdout`, as pstats has them. The first exception goes out. -/
inductive ReportWay {σ : Type} (H : Holder σ ω) (C : σ → ω → R Unit → σ → ω → Prop) (X : Outside) (sort : SortArg) (s : σ) (w : ω) : R Unit → σ → ω → Prop
  | raised (e s' v) : Taken H C s w (.error e) s' v → ReportWay H C X sort s w (.error e) s' v
  /-- a name that cannot be made: the ValueError of the constructor, after its line -/
  | noNames (st s' v o e y u) : Taken H C s w (.ok st) s' v → fresh st = (o, .error e) → Sent (H.ps.write 0) [tx "Invalid timing data ", tx "\n"] v y u → ReportWay H C X sort s w (outcome y (.error e)) s' u
  | noStrip (st s' v o₀ o e) : Taken H C s w (.ok st) s' v → fresh st = (o₀, .ok ()) → stripDirs o₀ = (o, .error e) → ReportWay H C X sort s w (.error e) s' v
  | noSort (st s' v o₀ o o' e) : Taken H C s w (.ok st) s' v → fresh st = (o₀, .ok ()) → stripDirs o₀ = (o, .ok ()) → sortStats sortDefault o sort.fields = (o', .error e) → ReportWay H C X sort s w (.error e) s' v
  | printed (st s' v o₀ o o' r o'' u) : Taken H C s w (.ok st) s' v → fresh st = (o₀, .ok ()) → stripDirs o₀ = (o, .ok ()) → sortStats sortDefault o sort.fields = (o', .ok ()) →
      PstatsMod.printStats (H.ps.write 0) X [] (o', v) = (r, (o'', u)) → ReportWay H C X sort s w r s' u
/-! What is printed is written to the world alone. -/
/-- A computation of pstats that runs beside the profiler -/
def Beside {σ α : Type} (a : P (σ × ω) α) (b : P ω α) : Prop := ∀ o p w, a (o, (p, w)) = ((b (o, w)).1, ((b (o, w)).2.1, (p, (b (o, w)).2.2)))
section
variable {σ : Type} {H : Holder σ ω}
variable {α β : Type}
theorem b_pure (a : α) : Beside (ω := ω) (σ := σ) (pure a) (pure a) := fun _ _ _ => rfl
theorem b_self : Beside (ω := ω) (σ := σ) self self := fun _ _ _ => rfl
theorem b_set (o : PstatsMod.Obj) : Beside (ω := ω) (σ := σ) (setSelf o) (setSelf o) := fun _ _ _ => rfl
theorem b_raise (e : Exc) : Beside (ω := ω) (σ := σ) (raise e : P _ α) (raise e) := fun _ _ _ => rfl
theorem b_bind {a : P (σ × ω) α} {b : P ω α} {f : α → P (σ × ω) β} {g : α → P ω β} (h : Beside a b) (h' : ∀ x, Beside (f x) (g x)) : Beside (a >>= f) (b >>= g) := by
  intro o p w
  rw [bind_at, bind_at, h o p w]
  rcases b (o, w) with ⟨e | x, o', v⟩
  · rfl
  · exact h' x o' p v
theorem b_lift (r : R α) : Beside (ω := ω) (σ := σ) (PstatsMod.lift r) (PstatsMod.lift r) := fun _ _ _ => rfl
theorem b_ite {c : Prop} [Decidable c] {a a' : P (σ × ω) α} {b b' : P ω α} (h : Beside a b) (h' : Beside a' b') : Beside (if c then a else a') (if c then b else b') := by split <;> assumption
theorem b_wr (t : Txt) : Beside (wr ((liftG H).write 0) t) (wr (H.ps.write 0) t) := by
  intro o p w
  unfold wr liftG; dsimp only
  rcases H.ps.write 0 t w with ⟨_ | e, v⟩ <;> rfl
theorem b_wrs (l : List Txt) : Beside (wrs ((liftG H).write 0) l) (wrs (H.ps.write 0) l) := by
  induction l with
  | nil => exact b_pure _
  | cons t l ih => exact b_bind (b_wr t) fun _ => ih
theorem b_pr (l : List Txt) (fin : Txt) : Beside (pr ((liftG H).write 0) l fin) (pr (H.ps.write 0) l fin) := b_wrs _
theorem b_prR (l : List (R Txt)) : Beside (prR ((liftG H).write 0) l) (prR (H.ps.write 0) l) := by
  induction l with
  | nil => exact b_pure _
  | cons t l ih => exact b_bind (b_lift t) fun t => b_bind (b_wr t) fun _ => ih
theorem b_each {γ : Type} (l : List γ) {f : γ → P (σ × ω) Unit} {g : γ → P ω Unit} (h : ∀ x, Beside (f x) (g x)) : Beside (each l f) (each l g) := by
  induction l with
  | nil => exact b_pure _
  | cons t l ih => exact b_bind (h t) fun _ => ih
end
end PyLean.CoreLibs.ProfMod
