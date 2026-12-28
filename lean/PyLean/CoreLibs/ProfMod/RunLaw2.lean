import PyLean.CoreLibs.ProfMod.RunLaw

/-! Lib/profile.py: `print_stats`, `_Utils`, `calibrate`. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
variable {ω : Type} (W : World ω)

/-! ### print_stats -/

section
variable {σ : Type} {H : Holder σ ω} {C : σ → ω → R Unit → σ → ω → Prop}
theorem b_match_entry (f : Func) : Beside (ω := ω) (σ := σ) (entryOf f) (entryOf f) := by
  refine b_bind b_self fun o => ?_
  cases o.stats.get f
  · exact b_raise _
  · exact b_pure _
theorem b_list (X : Outside) (sel) : Beside (getPrintList ((liftG H).write 0) X sel) (getPrintList (H.ps.write 0) X sel) := by
  refine b_bind b_self fun o => b_bind (b_lift _) fun r => ?_
  split
  · exact b_pure _
  · exact b_bind (b_pr _ _) fun _ => b_bind (b_lift _) fun _ => b_pure _
theorem b_title : Beside (printTitle ((liftG H).write 0)) (printTitle (H.ps.write 0)) := by
  refine b_bind b_self fun o => ?_
  split <;> exact b_bind (b_pr _ _) fun _ => b_pr _ _
theorem b_line (f : Func) : Beside (printLine ((liftG H).write 0) f) (printLine (H.ps.write 0) f) := by
  refine b_bind (b_match_entry f) fun e => ?_
  exact b_bind (b_lift _) fun _ => b_bind (b_pr _ _) fun _ => b_bind (b_pr _ _) fun _ => b_bind (b_lift _) fun _ => b_bind (b_pr _ _) fun _ => b_bind (b_pr _ _) fun _ => b_bind (b_lift _) fun _ =>
    b_bind (b_pr _ _) fun _ => b_bind (b_lift _) fun _ => b_pr _ _
theorem b_head (o : PstatsMod.Obj) : Beside (printHead ((liftG H).write 0) o) (printHead (H.ps.write 0) o) := by
  refine b_bind (b_each _ fun t => b_pr _ _) fun _ => b_bind (b_ite (b_pr _ _) (b_pure _)) fun _ => b_bind (b_each _ fun t => b_pr _ _) fun _ => b_bind (b_prR _) fun _ =>
    b_bind (b_ite (b_bind (b_lift _) fun _ => b_pr _ _) (b_pure _)) fun _ => b_bind (b_pr _ _) fun _ => b_pr _ _
theorem b_stats (X : Outside) (sel) : Beside (PstatsMod.printStats ((liftG H).write 0) X sel) (PstatsMod.printStats (H.ps.write 0) X sel) := by
  refine b_bind b_self fun o => b_bind (b_head o) fun _ => b_bind (b_list X sel) fun r => ?_
  split
  · exact b_pure _
  · exact b_bind b_title fun _ => b_bind (b_each _ fun f => b_line f) fun _ => b_bind (b_pr _ _) fun _ => b_pr _ _
/-- What the constructor does with stats that it has taken -/
def after (H : Holder σ ω) (st : Stats) (s : σ) (w : ω) : R (PstatsMod.Obj × Nat) × (σ × ω) := match fresh st with
  | (o, .ok _) => (.ok (o, 0), (s, w))
  | (_, .error x) => match wrs (H.ps.write 0) (piece [tx "Invalid timing data "]) ({}, w) with
    | (.ok _, w) => (.error x, (s, w.2))
    | (.error x, w) => (.error x, (s, w.2))
/-- What `Stats(self)` does -/
theorem new_stats (H : Holder σ ω) (s : σ) (w : ω) : newStats (liftG H) false [.arg (.profile 0)] none (s, w) = match H.create s w with
    | (.error e, s) => (.error e, s)
    | (.ok _, (s₁, v)) => match H.get s₁ with
      | none => (.error (.raised (tx "AttributeError") (tx "stats")), (s₁, v))
      | some st => after H st (H.put s₁ []) v := by
  unfold newStats streamOf; dsimp only [Item.asArg]
  unfold init loadStats; dsimp only
  rw [show (liftG H).create 0 (s, w) = match H.create s w with | (.ok _, s) => (none, s) | (.error e, s) => (some e, s) from rfl]
  rcases H.create s w with ⟨e | _, s₁, v⟩ <;> dsimp only
  rw [show (liftG H).getStats 0 (s₁, v) = (match H.get s₁ with | some st => .ok (st.map fun p => .entry p.1 p.2) | none => .error (.raised (tx "AttributeError") (tx "stats")), (s₁, v)) from rfl]
  rcases H.get s₁ with _ | st <;> dsimp only
  rw [show (liftG H).clear 0 (s₁, v) = (none, (H.put s₁ [], v)) from rfl]; dsimp only
  unfold finish; dsimp only; rw [entries_good]; dsimp only
  unfold after fresh
  rcases topLevelStats { ({} : PstatsMod.Obj) with stats := st } with ⟨o, e | _⟩ <;> dsimp only
  case ok => rfl
  rw [show (tx "Invalid timing data " ++ ([] : List Txt).getLast?.getD []) = tx "Invalid timing data " by simp, piece, b_wrs _ _ (H.put s₁ []) v]
  rcases wrs (H.ps.write 0) _ (({} : PstatsMod.Obj), v) with ⟨e' | _, o', u⟩ <;> rfl
theorem taken_way {s : σ} (hi : Makes H C s) (w) : ∃ r s' v, Taken H C s w r s' v ∧ newStats (liftG H) false [.arg (.profile 0)] none (s, w) = (match r with | .error e => (.error e, (s', v)) | .ok st => after H st s' v) := by
  rw [new_stats]
  have h := hi.way w
  rcases h1 : H.create s w with ⟨e | _, s₁, v⟩ <;> rw [h1] at h <;> dsimp only at h ⊢
  · exact ⟨_, _, _, .raised _ _ _ h, rfl⟩
  · obtain ⟨st, hs⟩ := hi.has h
    rw [hs]; exact ⟨_, _, _, .taken _ st _ h hs, rfl⟩
theorem taken_fun {s : σ} (hi : Makes H C s) {w r s' v r' s'' v'} (h : Taken H C s w r s' v) (h' : Taken H C s w r' s'' v') : r = r' ∧ s' = s'' ∧ v = v' := by
  cases h with
  | raised _ _ _ a => cases h' with
    | raised _ _ _ b => have := (hi.eq a).symm.trans (hi.eq b); cases this; exact ⟨rfl, rfl, rfl⟩
    | taken _ _ _ b => have := (hi.eq a).symm.trans (hi.eq b); cases this
  | taken _ _ _ a c => cases h' with
    | raised _ _ _ b => have := (hi.eq a).symm.trans (hi.eq b); cases this
    | taken _ _ _ b d => have := (hi.eq a).symm.trans (hi.eq b); cases this; rw [c] at d; cases d; exact ⟨rfl, rfl, rfl⟩
theorem report_way {s : σ} (hi : Makes H C s) (X sort w) : ReportWay H C X sort s w (printG H X sort s w).1 (printG H X sort s w).2.1 (printG H X sort s w).2.2 := by
  obtain ⟨r, s', v, h1, h2⟩ := taken_way hi w
  unfold printG; dsimp only
  rw [h2]
  cases r with
  | error e => exact .raised _ _ _ h1
  | ok st =>
    dsimp only; unfold after
    rcases h0 : fresh st with ⟨o₀, e | _⟩ <;> dsimp only
    · obtain ⟨y, u, h3⟩ := sent_total (H.ps.write 0) [tx "Invalid timing data ", tx "\n"] v
      have h4 := ReportWay.noNames (H := H) (C := C) (X := X) (sort := sort) (s := s) (w := w) _ _ _ _ _ _ _ h1 h0 h3
      rw [show piece [tx "Invalid timing data "] = [tx "Invalid timing data ", tx "\n"] from rfl, wrs_sent h3]
      cases y <;> exact h4
    · rcases h3 : stripDirs o₀ with ⟨o, e | _⟩ <;> dsimp only
      · exact .noStrip _ _ _ _ _ _ h1 h0 h3
      · rcases h4 : sortStats sortDefault o sort.fields with ⟨o', e | _⟩ <;> dsimp only
        · exact .noSort _ _ _ _ _ _ _ h1 h0 h3 h4
        · rw [b_stats X [] o' s' v]
          exact .printed _ _ _ _ _ _ _ _ _ h1 h0 h3 h4 rfl
theorem report_eq {s : σ} (hi : Makes H C s) {X sort w r s' v} (h : ReportWay H C X sort s w r s' v) : printG H X sort s w = (r, (s', v)) := by
  obtain ⟨r₀, s₀, v₀, h1, h2⟩ := taken_way hi w
  unfold printG; dsimp only
  rw [h2]
  cases h with
  | raised _ _ _ g => obtain ⟨rfl, rfl, rfl⟩ := taken_fun hi h1 g; rfl
  | noNames _ _ _ _ _ y _ g g0 g1 =>
    obtain ⟨rfl, rfl, rfl⟩ := taken_fun hi h1 g; dsimp only; unfold after; rw [g0]; dsimp only
    rw [show piece [tx "Invalid timing data "] = [tx "Invalid timing data ", tx "\n"] from rfl, wrs_sent g1]; cases y <;> rfl
  | noStrip _ _ _ _ _ _ g g0 g1 => obtain ⟨rfl, rfl, rfl⟩ := taken_fun hi h1 g; dsimp only; unfold after; rw [g0]; dsimp only; rw [g1]
  | noSort _ _ _ _ _ _ _ g g0 g1 g2 => obtain ⟨rfl, rfl, rfl⟩ := taken_fun hi h1 g; dsimp only; unfold after; rw [g0]; dsimp only; rw [g1]; dsimp only; rw [g2]
  | printed _ _ _ _ _ _ _ _ _ g g0 g1 g2 g3 => obtain ⟨rfl, rfl, rfl⟩ := taken_fun hi h1 g; dsimp only; unfold after; rw [g0]; dsimp only; rw [g1]; dsimp only; rw [g2]; dsimp only; rw [b_stats X [], g3]

end

/-! ### `_Utils` -/

variable (C : Cls ω)
/-- `_show`: the file gets the stats if there is a name (also an empty one), else they are printed. -/
inductive Shown (prof : Nat) (sort : SortArg) (w : ω) : Option Txt → R Unit → ω → Prop
  | file (f r v) : C.dump prof f w = (r, v) → Shown prof sort w (some f) r v
  | print (r v) : C.print prof sort w = (r, v) → Shown prof sort w none r v
/-- A new profiler; the statement; and `_show`, also after an exception. A SystemExit of the statement is dropped, any other goes out after `_show`; one of `_show` wins. -/
inductive UtilsWay (go : Nat → ω → R Unit × ω) (file : Option Txt) (sort : SortArg) (w : ω) : R Unit → ω → Prop
  | noObject (e v) : C.new w = (.error e, v) → UtilsWay go file sort w (.error e) v
  | notShown (p v r u e x) : C.new w = (.ok p, v) → go p v = (r, u) → Shown C p sort u file (.error e) x → UtilsWay go file sort w (.error e) x
  | ran (p v u x) : C.new w = (.ok p, v) → go p v = (.ok (), u) → Shown C p sort u file (.ok ()) x → UtilsWay go file sort w (.ok ()) x
  | exit (p v e u x) : C.new w = (.ok p, v) → go p v = (.error e, u) → C.isExit e = true → Shown C p sort u file (.ok ()) x → UtilsWay go file sort w (.ok ()) x
  | raised (p v e u x) : C.new w = (.ok p, v) → go p v = (.error e, u) → C.isExit e = false → Shown C p sort u file (.ok ()) x → UtilsWay go file sort w (.error e) x
theorem shown_way (p sort file) (w : ω) : Shown C p sort w file (utilsShow C p file sort w).1 (utilsShow C p file sort w).2 := by
  cases file
  · exact .print _ _ rfl
  · exact .file _ _ _ rfl
theorem shown_eq {p sort file} {w : ω} {r v} (h : Shown C p sort w file r v) : utilsShow C p file sort w = (r, v) := by cases h <;> assumption
theorem utils_way (go file sort) (w : ω) : UtilsWay C go file sort w (utilsBody C go file sort w).1 (utilsBody C go file sort w).2 := by
  unfold utilsBody
  rcases h1 : C.new w with ⟨e | p, v⟩ <;> dsimp only
  · exact .noObject _ _ h1
  · rcases h2 : go p v with ⟨r, u⟩; dsimp only
    have h3 := shown_way C p sort file u
    rcases h4 : utilsShow C p file sort u with ⟨e | _, x⟩ <;> rw [h4] at h3 <;> dsimp only at h3 ⊢
    · exact .notShown _ _ _ _ _ _ h1 h2 h3
    · rcases r with e | _ <;> dsimp only
      · rcases h5 : C.isExit e with _ | _
        · exact .raised _ _ _ _ _ h1 h2 h5 h3
        · exact .exit _ _ _ _ _ h1 h2 h5 h3
      · exact .ran _ _ _ _ h1 h2 h3
theorem utils_eq {go file sort} {w : ω} {r v} (h : UtilsWay C go file sort w r v) : utilsBody C go file sort w = (r, v) := by
  unfold utilsBody
  cases h with
  | noObject e _ h => rw [h]
  | notShown p v r u e _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [shown_eq C h2]
  | ran p v u _ h h1 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [shown_eq C h2]
  | exit p v e u _ h h1 h3 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [shown_eq C h2, h3]; rfl
  | raised p v e u _ h h1 h3 h2 => rw [h]; dsimp only; rw [h1]; dsimp only; rw [shown_eq C h2, h3]; rfl

/-! ### Calibration -/

/-- First `A`; if it has a value, `K` with it, else its exception goes out. -/
inductive Then {α β : Type} (A : ω → R α → ω → Prop) (K : α → ω → R β → ω → Prop) (w : ω) : R β → ω → Prop
  | stop (e v) : A w (.error e) v → Then A K w (.error e) v
  | go (a u r v) : A w (.ok a) u → K a u r v → Then A K w r v
theorem then_way {α β : Type} {A : ω → R α → ω → Prop} {K : α → ω → R β → ω → Prop} {m : IO' ω α} {k : α → IO' ω β} (w) (h : A w (m w).1 (m w).2) (h' : ∀ a u, A w (.ok a) u → K a u (k a u).1 (k a u).2) :
    Then A K w (andThen m k w).1 (andThen m k w).2 := by
  unfold andThen
  rcases h1 : m w with ⟨e | a, v⟩ <;> rw [h1] at h
  · exact .stop _ _ h
  · exact .go _ _ _ _ h (h' _ _ h)
theorem then_eq {α β : Type} {A : ω → R α → ω → Prop} {K : α → ω → R β → ω → Prop} {m : IO' ω α} {k : α → IO' ω β} {w r v} (h : Then A K w r v) (hm : ∀ r v, A w r v → m w = (r, v))
    (hk : ∀ a u r v, A w (.ok a) u → K a u r v → k a u = (r, v)) : andThen m k w = (r, v) := by
  unfold andThen
  cases h with
  | stop e _ h => rw [hm _ _ h]
  | go a u _ _ h h1 => rw [hm _ _ h]; exact hk _ _ _ _ h h1
/-- `if verbose: print(text, x)` -/
inductive Says (text : String) (x : Num) (w : ω) : Bool → R Unit → ω → Prop
  | quiet : Says text x w false (.ok ()) w
  | said (o v) : Sent (W.ps.write 0) [tx text, tx " ", W.num x, tx "\n"] w o v → Says text x w true (outcome o (.ok ())) v
theorem says_way (text x verbose w) : Says W text x w verbose (telling W verbose text x w).1 (telling W verbose text x w).2 := by
  cases verbose with
  | false => exact .quiet
  | true =>
    obtain ⟨o, v, h⟩ := sent_total (W.ps.write 0) [tx text, tx " ", W.num x, tx "\n"] w
    have : telling W true text x w = (outcome o (.ok ()), v) := by
      unfold telling tell; rw [if_pos rfl, show piece [tx text, W.num x] = [tx text, tx " ", W.num x, tx "\n"] from rfl, wrs_sent h]; cases o <;> rfl
    rw [this]; exact .said _ _ h
theorem says_eq {text x verbose w r v} (h : Says W text x w verbose r v) : telling W verbose text x w = (r, v) := by
  cases h with
  | quiet => rfl
  | said o _ h => unfold telling tell; rw [if_pos rfl, show piece [tx text, W.num x] = [tx text, tx " ", W.num x, tx "\n"] from rfl, wrs_sent h]; cases o <;> rfl
/-- The entries of functions with the names f and f1, of any file -/
def Mine (l : Dict Func Timing) : List Timing := (l.filter fun p => decide (p.1.name = tx "f" ∨ p.1.name = tx "f1")).map (·.2)
theorem tally_mine (l : Dict Func Timing) : tally l = ((Mine l).foldl (fun n e => n.add (.i e.cc)) (.f (F64.ofInt 0)), (Mine l).foldl (fun n e => n.add e.tt) (.f (F64.ofInt 0))) := by
  unfold tally
  have : ∀ (l : Dict Func Timing) (z : Num × Num), l.foldl (fun r p => if p.1.name = tx "f" ∨ p.1.name = tx "f1" then (r.1.add (.i p.2.cc), r.2.add p.2.tt) else r) z =
      ((Mine l).foldl (fun n e => n.add (.i e.cc)) z.1, (Mine l).foldl (fun n e => n.add e.tt) z.2) := by
    intro l
    induction l with
    | nil => intro z; rfl
    | cons p l ih =>
      intro z
      rw [List.foldl_cons, ih]
      by_cases h : p.1.name = tx "f" ∨ p.1.name = tx "f1"
      · simp [Mine, h]
      · simp [Mine, h]
  exact this l (.f (F64.ofInt 0), .f (F64.ofInt 0))
/-- The end: the count must be `m + 1`; the answer is ((reported - without) / 2) / count, all in floats. A count that is right but 0 (`m` = -1) is a ZeroDivisionError. -/
inductive MeanWay (m : Int) (verbose : Bool) (plain total reported : Num) (w : ω) : R Num → ω → Prop
  | wrong : total.val ≠ (0, ((m + 1 : Int) : Rat)) → MeanWay m verbose plain total reported w (.error (.raised (tx "ValueError") (tx "internal error: total calls = " ++ dec total.toF.truncInt))) w
  | zero : total.val = (0, ((m + 1 : Int) : Rat)) → m = -1 → MeanWay m verbose plain total reported w (.error (.raised (tx "ZeroDivisionError") (tx "division by zero"))) w
  | mean (x r v) : total.val = (0, ((m + 1 : Int) : Rat)) → m ≠ -1 → x = .f (F64.div (F64.div (reported.sub plain).toF (F64.ofInt 2)) total.toF) →
      Says W "mean stopwatch overhead per profile event =" x w verbose r v → MeanWay m verbose plain total reported w (r.map fun _ => x) v
/-- `_calibrate_inner`, in order: `f(m)` once; the clock of this object; `f(m)`; the clock; a line if `verbose`; a new Profile with the class's own clock and bias; the clock; its `runctx('f(m)', ...)`; the clock; and lines with the time with a profiler, the own times of f and f1 added up, and the number of their calls. The first exception ends it. -/
def InnerWay (cls : Num) (m : Int) (verbose : Bool) (s : Prof) : ω → R Num → ω → Prop :=
  let work : ω → R Unit → ω → Prop := fun w r v => W.work m w = (r, v)
  let time := Gets W.T s.clock
  Then work fun _ => Then time fun t0 => Then work fun _ => Then time fun t1 => Then (fun w => Says W "elapsed time without profiling =" (t1.sub t0) w verbose) fun _ =>
  Then (NewWay W.T cls .off none) fun p => Then time fun t2 =>
  Then (fun w r v => ∃ x p', RunctxWay W (tx "f(m)") W.globals W.locals p w x p' v ∧ r = x.map fun _ => p') fun p' => Then time fun t3 =>
  Then (fun w => Says W "elapsed time with profiling =" (t3.sub t2) w verbose) fun _ =>
  let total := (Mine p'.timings).foldl (fun n e => n.add (.i e.cc)) (.f (F64.ofInt 0))
  let reported := (Mine p'.timings).foldl (fun n e => n.add e.tt) (.f (F64.ofInt 0))
  Then (fun w => Says W "'CPU seconds' profiler reported =" reported w verbose) fun _ => Then (fun w => Says W "total # calls =" total w verbose) fun _ => MeanWay W m verbose (t1.sub t0) total reported
/-- `calibrate`: only for the class itself. This object is as before in the end. -/
inductive CalibrateWay (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : Bool → R Num → Prof → ω → Prop
  | sub : CalibrateWay cls m verbose s w false (.error (.typeError (tx "Subclasses must override .calibrate()."))) s w
  | done (r v) : InnerWay W cls m verbose s w r v → CalibrateWay cls m verbose s w true r s v
theorem num_val (n : Int) : (Num.i n).val = (0, (n : Rat)) := rfl
theorem mean_way (m verbose plain total reported) (w : ω) (k : IO' ω Num) (hk : k = fun w =>
    if total.val ≠ (Num.i (m + 1)).val then (.error (.raised (tx "ValueError") (tx "internal error: total calls = " ++ intText total.toF)), w) else
    if total.val = (0, 0) then (.error (.raised (tx "ZeroDivisionError") (tx "division by zero")), w) else
    let mean := Num.f (F64.div (F64.div (reported.sub plain).toF (F64.ofInt 2)) total.toF)
    andThen (telling W verbose "mean stopwatch overhead per profile event =" mean) (fun _ w => (.ok mean, w)) w) :
    MeanWay W m verbose plain total reported w (k w).1 (k w).2 ∧ ∀ r v, MeanWay W m verbose plain total reported w r v → k w = (r, v) := by
  subst hk
  have hz : ∀ n : Int, total.val = (0, ((n + 1 : Int) : Rat)) → (total.val = (0, 0) ↔ n = -1) := by
    intro n h; rw [h]
    constructor
    · intro h; have := congrArg Prod.snd h; dsimp only at this
      have : n + 1 = 0 := by exact_mod_cast this
      omega
    · rintro rfl; rfl
  constructor
  · dsimp only; rw [num_val]
    by_cases h : total.val = (0, ((m + 1 : Int) : Rat))
    · rw [if_neg (by simp [h])]
      by_cases h1 : m = -1
      · rw [if_pos ((hz m h).2 h1)]; exact .zero h h1
      · rw [if_neg (fun h2 => h1 ((hz m h).1 h2))]
        have h3 := says_way W "mean stopwatch overhead per profile event =" (Num.f (F64.div (F64.div (reported.sub plain).toF (F64.ofInt 2)) total.toF)) verbose w
        unfold andThen
        have := MeanWay.mean _ _ _ h h1 rfl h3
        rcases h4 : telling W verbose "mean stopwatch overhead per profile event =" (Num.f (F64.div (F64.div (reported.sub plain).toF (F64.ofInt 2)) total.toF)) w with ⟨e | _, v⟩ <;> rw [h4] at this <;> exact this
    · rw [if_pos h]; exact .wrong h
  · intro r v h; dsimp only; rw [num_val]
    cases h with
    | wrong h => rw [if_pos h]; rfl
    | zero h h1 => rw [if_neg (by simp [h]), if_pos ((hz m h).2 h1)]
    | mean x r _ h h1 h2 h3 =>
      subst h2
      rw [if_neg (by simp [h]), if_neg (fun h2 => h1 ((hz m h).1 h2))]
      unfold andThen; rw [says_eq W h3]; cases r <;> rfl
theorem inner_way (cls m verbose s) (w : ω) : InnerWay W cls m verbose s w (calibrateInner W cls m verbose s w).1 (calibrateInner W cls m verbose s w).2 := by
  unfold calibrateInner InnerWay; dsimp only
  refine then_way w rfl fun _ u _ => then_way u (gets_way ..) fun t0 u _ => then_way u rfl fun _ u _ => then_way u (gets_way ..) fun t1 u _ => then_way u (says_way ..) fun _ u _ =>
    then_way u (new_way ..) fun p u hp => then_way u (gets_way ..) fun t2 u _ => then_way u ?_ fun p' u _ => then_way u (gets_way ..) fun t3 u _ => then_way u (says_way ..) fun _ u _ => ?_
  · have h := runctx_way W (new_inv W.T hp) (tx "f(m)") W.globals W.locals u
    rcases h1 : runctx W (tx "f(m)") W.globals W.locals p u with ⟨e | _, p', v⟩ <;> rw [h1] at h <;> exact ⟨_, _, h, rfl⟩
  · rw [tally_mine]
    exact then_way u (says_way ..) fun _ u _ => then_way u (says_way ..) fun _ u _ => (mean_way W m verbose _ _ _ u _ rfl).1
theorem inner_eq {cls m verbose s} {w : ω} {r v} (h : InnerWay W cls m verbose s w r v) : calibrateInner W cls m verbose s w = (r, v) := by
  unfold InnerWay at h; dsimp only at h
  unfold calibrateInner; dsimp only
  refine then_eq h (fun _ _ h => h) fun _ u _ _ _ h => then_eq h (fun _ _ h => gets_eq W.T h) fun t0 u _ _ _ h => then_eq h (fun _ _ h => h) fun _ u _ _ _ h => then_eq h (fun _ _ h => gets_eq W.T h) fun t1 u _ _ _ h =>
    then_eq h (fun _ _ h => says_eq W h) fun _ u _ _ _ h => then_eq h (fun _ _ h => new_eq' W.T h) fun p u _ _ hp h => then_eq h (fun _ _ h => gets_eq W.T h) fun t2 u _ _ _ h => then_eq h ?_ fun p' u _ _ _ h =>
    then_eq h (fun _ _ h => gets_eq W.T h) fun t3 u _ _ _ h => then_eq h (fun _ _ h => says_eq W h) fun _ u _ _ _ h => ?_
  · rintro r v ⟨x, p', h, rfl⟩
    rw [runctx_eq W (new_inv W.T hp) h]; cases x <;> rfl
  · rw [tally_mine]
    exact then_eq h (fun _ _ h => says_eq W h) fun _ u _ _ _ h => then_eq h (fun _ _ h => says_eq W h) fun _ u _ _ _ h => (mean_way W m verbose _ _ _ u _ rfl).2 _ _ h
theorem inner_bias (cls m verbose s b) (w : ω) : calibrateInner W cls m verbose { s with bias := b } w = calibrateInner W cls m verbose s w := rfl
theorem calibrate_way (exact cls m verbose s) (w : ω) : CalibrateWay W cls m verbose s w exact (calibrate W exact cls m verbose s w).1 (calibrate W exact cls m verbose s w).2.1 (calibrate W exact cls m verbose s w).2.2 := by
  cases exact with
  | false => exact .sub
  | true => unfold calibrate; rw [if_neg (by decide)]; dsimp only; rw [inner_bias]; exact .done _ _ (inner_way ..)
theorem calibrate_eq {exact cls m verbose s} {w : ω} {r s' v} (h : CalibrateWay W cls m verbose s w exact r s' v) : calibrate W exact cls m verbose s w = (r, (s', v)) := by
  cases h with
  | sub => rfl
  | done _ _ h => unfold calibrate; rw [if_neg (by decide)]; dsimp only; rw [inner_bias, inner_eq W h]
end PyLean.CoreLibs.ProfMod
