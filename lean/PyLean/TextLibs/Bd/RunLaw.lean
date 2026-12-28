import PyLean.TextLibs.Bd.Run
import PyLean.TextLibs.Bd.StepWrong

/-! The laws for Bd/Run.lean, and the wrong functions they exclude -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### A new Bdb -/
/-- For the lists of the class as they are: the Bdb has all their places among its breaks, and nothing else is set. -/
def InitLaw (p : Option (List T) → T → W → R Unit) : Prop := ∀ (skip : Option (List T)) (be : T) (w : W), Cls w →
  (be ≠ cs "settrace" → be ≠ cs "monitoring" → p skip be w = (.error ⟨"ValueError", [.s (cs "Invalid backend '" ++ be ++ cs "'")]⟩, w)) ∧
  (be = cs "settrace" ∨ be = cs "monitoring" → ∃ b s m, p skip be w = (.ok (), { w with skip := s, mon := m, breaks := b, cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none }) ∧
    (skip = none → s = []) ∧ (∀ x, skip = some x → s = x) ∧ (m = true ↔ be = cs "monitoring") ∧ Own { w with breaks := b })
theorem initLaw_proven : InitLaw mkBdb := by
  intro skip be w C
  have hs : (skip = none → skip.getD [] = []) ∧ (∀ x, skip = some x → skip.getD [] = x) := ⟨fun h => by rw [h]; rfl, fun x h => by rw [h]; rfl⟩
  have key : ∀ m, ∃ b, loadBreaks { w with skip := skip.getD [], breaks := [], cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none, mon := m } = { w with skip := skip.getD [], mon := m, breaks := b, cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none } ∧ Own { w with breaks := b } := fun m => by
    obtain ⟨b, e, O⟩ := loadLaw_proven { w with skip := skip.getD [], breaks := [], cache := [], saved := [], returning := none, opcodes := false, enter := none, cmdf := none, cmdl := none, mon := m } ⟨C.next, C.zero, C.num, C.keys, C.list⟩ rfl
    exact ⟨b, e, O.keep rfl rfl rfl rfl rfl rfl⟩
  unfold mkBdb
  refine ⟨fun h1 h2 => by dsimp only; rw [if_neg h2, if_neg h1]; rfl, fun h => ?_⟩
  dsimp only
  by_cases h2 : be = cs "monitoring"
  · obtain ⟨b, e, O⟩ := key true
    exact ⟨b, _, true, by rw [if_pos h2]; exact congrArg (Prod.mk _) e, hs.1, hs.2, by simp [h2], O⟩
  · obtain ⟨b, e, O⟩ := key false
    exact ⟨b, _, false, by rw [if_neg h2, if_pos (h.resolve_right h2)]; exact congrArg (Prod.mk _) e, hs.1, hs.2, by simp [h2], O⟩

/-! ### set_trace -/
theorem up_congr {w w' : W} {o g} (h : ∀ f, (w'.fr f).back = (w.fr f).back) : Up w' o g ↔ Up w o g := ⟨fun u => u.same fun x => (h x).symm, fun u => u.same h⟩
theorem traceUp_ok : ∀ (n : Nat) (o : Option Nat) (w : W), Older w → fuel o ≤ n → ∃ F s b, traceUp n o w = { w with fr := F, saved := s, bot := b } ∧ (o = none → b = w.bot) ∧
    (o ≠ none → ∃ r, b = some r ∧ Up w o r ∧ (w.fr r).back = none) ∧
    ∀ g, (Up w o g → F g = { w.fr g with trace := true, lns := true } ∧ dget g s = some ((w.fr g).lns, (w.fr g).ops)) ∧ (¬Up w o g → F g = w.fr g ∧ dget g s = dget g w.saved)
  | n, none, w, _, _ => by
    have : traceUp n none w = w := by cases n <;> rfl
    rw [this]; exact ⟨w.fr, w.saved, w.bot, rfl, fun _ => rfl, fun h => absurd rfl h, fun g => ⟨fun h => h.none.elim, fun _ => ⟨rfl, rfl⟩⟩⟩
  | 0, some f, w, _, h => by simp [fuel] at h
  | n + 1, some f, w, O, h => by
    let w2 : W := { w with fr := fun g => if g = f then { w.fr g with trace := true, lns := true } else w.fr g, bot := some f, saved := dset f ((w.fr f).lns, (w.fr f).ops) w.saved }
    have st : traceUp (n + 1) (some f) w = traceUp n (w.fr f).back w2 := by
      conv => lhs; unfold traceUp
      dsimp only
      have e : (({ ({ w.setFr f (fun x => { x with trace := true }) with bot := some f } : W) with saved := dset f (((w.setFr f fun x => { x with trace := true }).fr f).lns, ((w.setFr f fun x => { x with trace := true }).fr f).ops) w.saved } : W).setFr f fun x => { x with lns := true }) = w2 := by
        show _ = ({ w with fr := _, bot := some f, saved := _ } : W)
        unfold W.setFr; congr 1
        · dsimp only [updN]; rw [if_pos rfl]
        · funext g; unfold updN; by_cases h2 : g = f <;> simp [h2]
      have e3 : (w2.fr f).back = (w.fr f).back := by show (if f = f then _ else _ : Fr).back = _; rw [if_pos rfl]
      exact (congrArg (fun x : W => traceUp n (x.fr f).back x) e).trans (by rw [e3])
    have hbk : ∀ g, (w2.fr g).back = (w.fr g).back := fun g => by show (if g = f then _ else _ : Fr).back = _; split <;> rfl
    have O2 : Older w2 := fun a b h => O a b (by rw [← hbk]; exact h)
    obtain ⟨F, s, b, e, h1, h2, H⟩ := traceUp_ok n (w.fr f).back w2 O2 (fuel_back O h)
    refine ⟨F, s, b, by rw [st, e], fun h => (by cases h), fun _ => ?_, fun g => ?_⟩
    · cases hb : (w.fr f).back with
      | none => exact ⟨f, h1 hb, .here f, hb⟩
      | some c =>
        obtain ⟨r, e1, u, e2⟩ := h2 (by rw [hb]; simp)
        exact ⟨r, e1, .back _ _ ((up_congr hbk).1 u), by rw [← hbk]; exact e2⟩
    · have H := H g
      rw [up_congr hbk] at H
      rw [up_iff]
      have nf : Up w (w.fr f).back g → g ≠ f := fun u hg => by
        subst hg
        cases hb : (w.fr g).back with
        | none => rw [hb] at u; exact u.none
        | some c => rw [hb] at u; have := u.lt O c rfl; have := O g c hb; omega
      by_cases hu : Up w (w.fr f).back g
      · have hg := nf hu
        have fg : w2.fr g = w.fr g := if_neg hg
        refine ⟨fun _ => ?_, fun h => absurd (.inr hu) h⟩
        rw [← fg]; exact H.1 hu
      · have H := H.2 hu
        by_cases hg : g = f
        · subst hg
          refine ⟨fun _ => ⟨H.1.trans (if_pos rfl), H.2.trans ?_⟩, fun h => absurd (.inl rfl) h⟩
          show dget g (dset g _ w.saved) = _; rw [dget_dset, if_pos rfl]
        · refine ⟨fun h => absurd h (by rintro (h | h); exact hg h; exact hu h), fun _ => ⟨H.1.trans (if_neg hg), H.2.trans ?_⟩⟩
          show dget g (dset f _ w.saved) = _; rw [dget_dset, if_neg hg]
/-- Up to a frame without a caller: all callers -/
theorem till_all {w : W} {r : Nat} (hr : (w.fr r).back = none) {o g} : Till w (some r) o g ↔ Up w o g := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · induction u with
    | here f => exact .here f
    | back f g _ _ ih => exact .back f g ih
  · induction u with
    | here f => exact .here f
    | back f g u ih =>
      refine .back f g (fun e => ?_) ih
      cases e; rw [hr] at u; exact u.none
/-- In an event (enterframe is set) nothing. Else, from the given frame, or the caller, up through all callers: each gets the trace function, f_trace_lines and f_trace_opcodes, and what these two were is kept; the oldest one is the bottom frame. The debugger stops at the next opcode, and the interpreter traces. -/
def TraceNowLaw (p : Option Nat → Option Nat → W → W) : Prop := ∀ (cur frame : Option Nat) (w : W), Older w →
  (w.enter ≠ none → p cur frame w = w) ∧
  (w.enter = none → ∀ f, (frame = some f ∨ frame = none ∧ cur = some f) → ∃ F s r, p cur frame w = turned (some .dispatch) { w with stopf := none, retf := none, quitting := false, stopl := 0, cmdf := none, cmdl := none, opcodes := true, fr := F, saved := s, bot := some r } ∧
    Up w (some f) r ∧ (w.fr r).back = none ∧
    ∀ g, (Up w (some f) g → F g = { w.fr g with trace := true, lns := true, ops := true } ∧ dget g s = some ((w.fr g).lns, (w.fr g).ops)) ∧ (¬Up w (some f) g → F g = w.fr g ∧ dget g s = dget g w.saved))
theorem reset_at {w : W} (h : w.enter = none) : reset w = { w with bot := none, stopf := none, retf := none, quitting := false, stopl := 0, cmdf := none, cmdl := none, opcodes := false } := by
  unfold reset setStop setTraceOpcodes
  dsimp only
  by_cases ho : false = w.opcodes
  · rw [if_neg (by simp [← ho])]; simp [← ho]
  · rw [if_pos ho, h]; rfl
theorem pick {cur frame : Option Nat} {f : Nat} : (frame = some f ∨ frame = none ∧ cur = some f) → orCaller cur frame = some f := by
  intro hf; rcases hf with rfl | ⟨rfl, rfl⟩ <;> rfl
theorem traceNowLaw_proven : TraceNowLaw setTrace := by
  intro cur frame w O
  refine ⟨fun h => by unfold setTrace; rw [if_pos h], fun h f hf => ?_⟩
  have hfr := pick hf
  unfold setTrace; rw [if_neg (by simp [h])]; dsimp only; rw [hfr, stop_eq, reset_at (w := turned none w) h]
  let w1 : W := { turned none w with bot := none, stopf := none, retf := none, quitting := false, stopl := 0, cmdf := none, cmdl := none, opcodes := false, enter := some f }
  obtain ⟨F, s, b, e, _, h2, H⟩ := traceUp_ok (fuel (some f)) (some f) w1 O (Nat.le_refl _)
  obtain ⟨r, rfl, ur, hr⟩ := h2 (by simp)
  have e : traceUp (fuel (some f)) (some f) w1 = { w1 with fr := F, saved := s, bot := some r } := e
  show ∃ F s r, startTrace { setStepinstr (traceUp (fuel (some f)) (some f) w1) with enter := none } = _ ∧ _
  rw [e]
  let w3 : W := { w1 with fr := F, saved := s, bot := some r, opcodes := true }
  have hbk : ∀ g, (w3.fr g).back = (w.fr g).back := fun g => by
    show (F g).back = _
    by_cases hu : Up w1 (some f) g
    · rw [((H g).1 hu).1]; rfl
    · rw [((H g).2 hu).1]; rfl
  have O3 : Older w3 := fun a b h => O a b (by rw [← hbk]; exact h)
  have es : setStepinstr { w1 with fr := F, saved := s, bot := some r } = opsFrames true (fuel (some f)) (some f) w3 := by
    unfold setStepinstr setStop setTraceOpcodes; rw [if_pos (show true ≠ false by decide)]
  obtain ⟨G, e4, K⟩ := opsFrames_ok true (fuel (some f)) (some f) w3 O3 (Nat.le_refl _)
  refine ⟨G, s, r, ?_, (up_congr (w' := w1) (w := w) fun _ => rfl).1 ur, hr, fun g => ?_⟩
  · rw [es, e4, start_eq]
    show (turned (some .dispatch) { turned none w with enter := none, stopf := none, retf := none, quitting := false, stopl := 0, cmdf := none, cmdl := none, opcodes := true, fr := G, saved := s, bot := some r } : W) = _
    rw [show (none : Option Nat) = w.enter from h.symm]; unfold turned; dsimp only; cases w.mon <;> rfl
  · have t : Till w3 w3.bot (some f) g ↔ Up w (some f) g := (till_all (by rw [hbk]; exact hr)).trans (up_congr hbk)
    have u : Up w1 (some f) g ↔ Up w (some f) g := up_congr fun _ => rfl
    have K := K g; have H := H g
    rw [t] at K; rw [u] at H
    refine ⟨fun h => ⟨(K.1 h).trans ?_, (H.1 h).2⟩, fun h => ⟨(K.2 h).trans (H.2 h).1, (H.2 h).2⟩⟩
    show ({ F g with ops := true } : Fr) = _; rw [(H.1 h).1]; rfl

/-! ### run, runeval, runcall -/
/-- The program runs traced, after reset, from the state that this leaves. At the end, however it ends, quitting is on and the tracing off. BdbQuit counts as an end; another exception goes on. -/
def Ends {α β : Type} (r : R α) (v : Option α → β) (out : R β) : Prop := match r with
  | (.ok a, w) => out = (.ok (v (some a)), turned none { w with quitting := true })
  | (.error e, w) => (e.cls = "BdbQuit" → out = (.ok (v none), turned none { w with quitting := true })) ∧ (e.cls ≠ "BdbQuit" → out = (.error e, turned none { w with quitting := true }))
/-- The namespaces: globals is by default that of `__main__`, and locals is globals. -/
def Spaces (g l : Option Nat) (x y : Nat) : Prop := (g = none ∧ x = 0 ∨ g = some x) ∧ (l = none ∧ y = x ∨ l = some y)
theorem spaces_total (g l : Option Nat) : ∃ x y, Spaces g l x y := by
  cases g <;> cases l
  · exact ⟨0, 0, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, _, .inl ⟨rfl, rfl⟩, .inr rfl⟩
  · exact ⟨_, _, .inr rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, .inr rfl, .inr rfl⟩
def RunLaw (rs : W → W) (ru rc : Cmd Nat → Option Nat → Option Nat → W → R Unit) (re : (Nat → Nat → W → R Nat) → Option Nat → Option Nat → W → R (Option Nat)) (rl : (Args → W → R Nat) → Args → W → R (Option Nat)) : Prop := ∀ w, Older w →
  Stops { w with bot := none } (rs w) none none 0 false none none ∧
  (∀ e g l, ru (.bad e) g l w = (.error e, rs w) ∧ rc (.bad e) g l w = (.error e, rs w)) ∧
  (∀ p g l x y, Spaces g l x y → Ends (p x y (turned (some .dispatch) (rs w))) (fun _ => ()) (ru (.code p) g l w) ∧ Ends (p x y (turned (some .dispatch) (rs w))) (fun _ => ()) (rc (.code p) g l w) ∧ Ends (p x y (turned (some .dispatch) (rs w))) id (re p g l w)) ∧
  ∀ p a, Ends (p a (turned (some .dispatch) (rs w))) id (rl p a w)
theorem guarded_ok {α : Type} (p : W → R α) (w : W) : Ends (p w) id (guarded p w) := by
  unfold guarded Ends
  cases h : p w with
  | mk r w1 => cases r with
    | ok a => dsimp only; rw [stop_eq]; rfl
    | error e => exact ⟨fun h => by dsimp only; rw [if_pos h, stop_eq]; rfl, fun h => by dsimp only; rw [if_neg h, stop_eq]⟩
theorem spaces_eq {g l x y} (h : Spaces g l x y) : spaceOr 0 g = x ∧ spaceOr x l = y := by
  obtain ⟨h1, h2⟩ := h
  rcases h1 with ⟨rfl, rfl⟩ | rfl <;> rcases h2 with ⟨rfl, rfl⟩ | rfl <;> exact ⟨rfl, rfl⟩
theorem run_code {p : Nat → Nat → W → R Nat} {g l x y w} (h : Spaces g l x y) : Ends (p x y (turned (some .dispatch) (reset w))) (fun _ => ()) (runCmd (.code p) g l w) := by
  obtain ⟨h1, h2⟩ := spaces_eq h
  rw [← start_eq]; unfold runCmd; dsimp only; rw [h1, h2]
  have := guarded_ok (p x y) (startTrace (reset w))
  revert this
  show Ends (p x y (startTrace (reset w))) _ _ → Ends (p x y (startTrace (reset w))) _ _
  generalize guarded (p x y) (startTrace (reset w)) = z
  generalize p x y (startTrace (reset w)) = q
  obtain ⟨q, w1⟩ := q
  cases q with
  | ok a => intro h; rw [show z = _ from h]; exact rfl
  | error e => intro h; exact ⟨fun k => by rw [h.1 k]; rfl, fun k => by rw [h.2 k]; rfl⟩
theorem runLaw_proven : RunLaw reset runCmd runctx runeval runcall := by
  refine fun w O => ⟨setStop_ok (w := { w with bot := none }) O .., fun e g l => ⟨rfl, rfl⟩, fun p g l x y h => ⟨run_code h, run_code h, ?_⟩, fun p a => by rw [← start_eq]; exact guarded_ok (p a) _⟩
  obtain ⟨h1, h2⟩ := spaces_eq h
  rw [← start_eq]; unfold runeval; dsimp only; rw [h1, h2]; exact guarded_ok (p x y) _
/-- start_trace and stop_trace. The monitoring backend: only the tracer learns of it, and it is given trace_dispatch. The other: only sys.settrace, with trace_dispatch and with None. -/
def SwitchLaw (a b : W → W) : Prop := ∀ w, (w.mon = true → a w = { w with tool := some .dispatch } ∧ b w = { w with tool := none }) ∧ (w.mon = false → a w = { w with on := some .dispatch } ∧ b w = { w with on := none })
theorem switchLaw_proven : SwitchLaw startTrace stopTrace := fun w => ⟨fun h => by simp [startTrace, stopTrace, h], fun h => by simp [startTrace, stopTrace, h]⟩
/-- sys.settrace for both backends -/
theorem switch_wrong1 : ¬SwitchLaw (fun w => { w with on := some .dispatch }) (fun w => { w with on := none }) := fun L => by have := congrArg W.tool ((L { mon := true }).1 rfl).1; revert this; decide
/-- the tracer stays when the tracing ends -/
theorem switch_wrong2 : ¬SwitchLaw startTrace (fun w => { w with on := none }) := fun L => by have := congrArg W.tool ((L { mon := true, tool := some .dispatch }).1 rfl).2; revert this; decide
/-- another method is given -/
theorem switch_wrong3 : ¬SwitchLaw (fun w => if w.mon = true then { w with tool := some .line } else { w with on := some .line }) stopTrace := fun L => by have := congrArg W.on ((L {}).2 rfl).1; revert this; decide

/-! ### Wrong functions -/
def isBad (r : Except E Unit) : Bool := match r with | .error e => decide (e = ⟨"ValueError", [.s (cs "Invalid backend 'x'")]⟩) | .ok _ => false
theorem initT {p} (L : InitLaw p) : linesOf (p none (cs "settrace") { wA with breaks := [], skip := [cs "a"] }).2 fA ≠ [] ∧ (p none (cs "settrace") { wA with breaks := [], skip := [cs "a"] }).2.skip = [] ∧ isBad (p none (cs "x") start).1 = true := by
  obtain ⟨b, s, m, e, h1, _, _, O⟩ := (L none (cs "settrace") { wA with breaks := [], skip := [cs "a"] } ⟨own_A.1.cls.next, own_A.1.cls.zero, own_A.1.cls.num, own_A.1.cls.keys, own_A.1.cls.list⟩).2 (.inl rfl)
  refine ⟨fun h => ?_, by rw [e]; exact h1 rfl, (congrArg (fun r : R Unit => isBad r.1) ((L none (cs "x") start own_start.cls).1 (by decide) (by decide))).trans ?_⟩
  · rw [e] at h
    have := (O.mem fA 1).2 (show atKey wA (fA, 1) ≠ [] by decide +kernel)
    rw [show (dget fA b).getD [] = [] from h] at this; cases this
  · decide +kernel
/-- a new Bdb does not know the breakpoints that there are -/
theorem init_wrong1 : ¬InitLaw fun s b w => match mkBdb s b w with | (r, x) => (r, { x with breaks := [] }) := fun L => (initT L).1 (by decide +kernel)
/-- the skip patterns of before stay -/
theorem init_wrong2 : ¬InitLaw fun s b w => match mkBdb s b w with | (r, x) => (r, { x with skip := w.skip }) := fun L => by have := (initT L).2.1; revert this; decide +kernel
/-- each backend is taken -/
theorem init_wrong3 : ¬InitLaw fun s b w => mkBdb s (if b = cs "monitoring" then b else cs "settrace") w := fun L => by have := (initT L).2.2; revert this; decide +kernel
/-- Not in an event; the frames have no trace function, opcodes of frame 1 are traced -/
def wN : W := { start with enter := none, bot := none, fr := fun f => if f = 1 then { start.fr f with ops := true, lns := false } else start.fr f }
theorem older_N : Older wN := fun f g h => older_start f g (by
  have : (wN.fr f).back = (start.fr f).back := by show (if f = 1 then _ else _ : Fr).back = _; split <;> rfl
  rw [← this]; exact h)
theorem nowT {p} (L : TraceNowLaw p) : framesOf (p (some 2) (some 1) wN) = [(true, true, true), (true, true, true), (false, true, false)] ∧ (p (some 2) (some 1) wN).bot = some 0 ∧ dget 1 (p (some 2) (some 1) wN).saved = some (false, true) ∧ (p (some 2) (some 1) wN).on = some .dispatch ∧ (p none (some 1) start).stopl = 0 ∧ (p none (some 1) { start with quitting := true }).quitting = true := by
  obtain ⟨F, s, r, e, u, hr, H⟩ := (L (some 2) (some 1) wN older_N).2 rfl 1 (.inl rfl)
  have u0 : Up wN (some 1) 0 := .back _ _ (.here 0)
  have n2 : ¬Up wN (some 1) 2 := fun u => by have := u.lt older_N 1 rfl; omega
  have f0 := ((H 0).1 u0).1; have f1 := (H 1).1 (.here 1); have f2 := ((H 2).2 n2).1
  have r0 : r = 0 := by
    have := u.lt older_N 1 rfl
    match r, this with
    | 0, _ => rfl
    | 1, _ => exact absurd hr (by decide)
  have a := (L none (some 1) start older_start).1 (by decide)
  have b := (L none (some 1) { start with quitting := true } older_start).1 (by decide)
  refine ⟨?_, by rw [e, r0]; rfl, by rw [e]; exact f1.2.trans (by decide), by rw [e]; rfl, by rw [a]; rfl, by rw [b]⟩
  rw [e]; show [((F 0).trace, (F 0).lns, (F 0).ops), ((F 1).trace, (F 1).lns, (F 1).ops), ((F 2).trace, (F 2).lns, (F 2).ops)] = _
  rw [f0, f1.1, f2]; decide +kernel
/-- in an event too -/
theorem now_wrong1 : ¬TraceNowLaw fun c f w => setTrace c f { w with enter := none } := fun L => by have := (nowT L).2.2.2.2.2; revert this; decide +kernel
/-- the frame only, not its callers -/
theorem now_wrong2 : ¬TraceNowLaw fun c f w => match setTrace c f w with | x => { x with fr := fun g => if some g = f then x.fr g else w.fr g } := fun L => by have := (nowT L).1; revert this; decide +kernel
/-- what f_trace_lines was is not kept -/
theorem now_wrong3 : ¬TraceNowLaw fun c f w => { setTrace c f w with saved := w.saved } := fun L => by have := (nowT L).2.2.1; revert this; decide +kernel
/-- the given frame is the bottom one -/
theorem now_wrong4 : ¬TraceNowLaw fun c f w => { setTrace c f w with bot := f } := fun L => by have := (nowT L).2.1; revert this; decide +kernel
/-- the caller, though a frame is given -/
theorem now_wrong5 : ¬TraceNowLaw fun c _ w => setTrace c none w := fun L => by have := (nowT L).1; revert this; decide +kernel
/-- Programs: one that tells its namespaces, BdbQuit, KeyError -/
def pNs (x y : Nat) (w : W) : R Nat := (.ok (10 * x + y), w)
def pRaise (c : String) (_ _ : Nat) (w : W) : R Nat := (.error ⟨c, []⟩, w)
/-- Whether something calls the debugger -/
def running (w : W) : Bool := if w.mon = true then w.tool.isSome else w.on.isSome
theorem run_off (w : W) : running (turned none w) = false := by unfold running turned; dsimp only; cases w.mon <;> rfl
def endOf {α : Type} (r : R α) : Option α × String × Bool × Bool := (match r.1 with | .ok a => some a | .error _ => none, match r.1 with | .ok _ => "" | .error e => e.cls, r.2.quitting, running r.2)
theorem runT {rs ru rc re rl} (L : RunLaw rs ru rc re rl) : endOf (re pNs (some 3) none start) = (some (some 33), "", true, false) ∧ endOf (re (pRaise "BdbQuit") none none start) = (some none, "", true, false) ∧ endOf (rl (fun _ => pRaise "KeyError" 0 0) {} start) = (none, "KeyError", true, false) ∧ endOf (ru (.code (pRaise "BdbQuit")) none none start) = (some (), "", true, false) ∧ endOf (rc (.code (pRaise "KeyError")) none none start) = (none, "KeyError", true, false) := by
  have h := L start older_start
  have a := (h.2.2.1 pNs (some 3) none 3 3 ⟨.inr rfl, .inl ⟨rfl, rfl⟩⟩).2.2
  have b := h.2.2.1 (pRaise "BdbQuit") none none 0 0 ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  have c := h.2.2.1 (pRaise "KeyError") none none 0 0 ⟨.inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  have d := h.2.2.2 (fun _ => pRaise "KeyError" 0 0) {}
  refine ⟨by rw [show re pNs (some 3) none start = _ from a]; exact (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (run_off _)))), by rw [b.2.2.1 rfl]; exact (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (run_off _)))), by rw [d.2 (by decide)]; exact (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (run_off _)))), by rw [b.1.1 rfl]; exact (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (run_off _)))), by rw [c.2.1.2 (by decide)]; exact (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (run_off _))))⟩
/-- BdbQuit goes on -/
theorem run_wrong1 : ¬RunLaw reset runCmd runctx runeval fun p a w => bnd (p a (startTrace (reset w))) fun v w => (.ok (some v), stopTrace { w with quitting := true }) := fun L => by have := (runT L).2.2.1; revert this; decide +kernel
/-- func does not get the named arguments -/
theorem run_wrong6 : ¬RunLaw reset runCmd runctx runeval fun p a w => runcall p { a with kwds := [] } w := fun L => by
  have := (L start older_start).2.2.2 (fun a w => (.ok a.kwds.length, w)) { kwds := [(cs "x", 1)] }
  have := congrArg endOf (show _ = _ from this); revert this; decide +kernel
/-- nor the others -/
theorem run_wrong7 : ¬RunLaw reset runCmd runctx runeval fun p a w => runcall p {} w := fun L => by
  have := (L start older_start).2.2.2 (fun a w => (.ok a.args.length, w)) { args := [1] }
  have := congrArg endOf (show _ = _ from this); revert this; decide +kernel
/-- locals is by default the namespace of `__main__` -/
theorem run_wrong2 : ¬RunLaw reset runCmd runctx (fun p g l => runeval p g (some (l.getD 0))) runcall := fun L => by have := (runT L).1; revert this; decide +kernel
/-- quitting is off at the end -/
theorem run_wrong3 : ¬RunLaw reset (fun c g l w => match runCmd c g l w with | (r, x) => (r, { x with quitting := false })) runctx runeval runcall := fun L => by have := (runT L).2.2.2.1; revert this; decide +kernel
/-- each exception ends the run quietly -/
theorem run_wrong4 : ¬RunLaw reset runCmd (fun c g l w => (.ok (), (runCmd c g l w).2)) runeval runcall := fun L => by have := (runT L).2.2.2.2; revert this; decide +kernel
/-- the bottom frame stays -/
theorem run_wrong5 : ¬RunLaw (fun w => { reset w with bot := w.bot }) (fun c g l w => runCmd c g l w) runctx runeval runcall := fun L => by
  have S := (L start older_start).1
  unfold Stops at S; dsimp only at S; rw [if_pos (by rfl)] at S
  have := congrArg W.bot S; revert this; decide +kernel
/-- The statement of the registry -/
def RunHere : Prop := InitLaw mkBdb ∧ SwitchLaw startTrace stopTrace ∧ TraceNowLaw setTrace ∧ RunLaw reset runCmd runctx runeval runcall
theorem runHere : RunHere := ⟨initLaw_proven, switchLaw_proven, traceNowLaw_proven, runLaw_proven⟩
end PyLean.TextLibs.Bd
