import PyLean.TextLibs.Bd.SetLaw
import PyLean.TextLibs.Bd.Step

/-! The commands, the events and the stack of Lib/bdb.py -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-! ### stop_here -/
/-- The module of the frame has a name, and a skip pattern matches it. -/
def Skipped (d : Dbg) (w : W) (m : Option T) : Prop := ∃ n p, m = some n ∧ p ∈ w.skip ∧ d.fnm n p = true
/-- The debugger is stepping everywhere, or f is the frame where it is to stop, and at a line from the given one on; -1 is no line. -/
def Below (d : Dbg) (w : W) (f : Nat) : Prop := ¬Skipped d w (w.fr f).mod ∧ (w.stopf = none ∨ w.stopf = some f ∧ w.stopl ≠ -1 ∧ w.stopl ≤ (w.fr f).line)
def StopLaw (p : Dbg → Nat → W → Bool) (q : Dbg → Option T → W → Bool) : Prop := ∀ d w, (∀ f, p d f w = true ↔ Below d w f) ∧ ∀ m, q d m w = true ↔ Skipped d w m
theorem skipped_iff (d : Dbg) (w : W) (m : Option T) : skipped d m w = true ↔ Skipped d w m := by
  unfold skipped Skipped
  cases m with
  | none => simp
  | some n => simp
theorem stopLaw_proven : StopLaw stopHere skipped := by
  refine fun d w => ⟨fun f => ?_, skipped_iff d w⟩
  unfold stopHere Below
  have hs := skipped_iff d w (w.fr f).mod
  have he : (!w.skip.isEmpty && skipped d (w.fr f).mod w) = skipped d (w.fr f).mod w := by
    cases h : w.skip with
    | nil => unfold skipped; rw [h]; cases (w.fr f).mod <;> simp
    | cons a r => simp
  rw [he]
  by_cases h1 : skipped d (w.fr f).mod w = true
  · simp [h1, hs.1 h1]
  · rw [if_neg h1]
    have h1 : ¬Skipped d w (w.fr f).mod := fun h => h1 (hs.2 h)
    by_cases h2 : w.stopf = some f
    · rw [if_pos h2.symm, h2]; by_cases h3 : w.stopl = -1 <;> simp [h1, h3]
    · rw [if_neg fun e => h2 e.symm]; simp [h1, h2]

/-! ### The commands -/
/-- g is f or a caller of it, not above the frame `stop`. -/
inductive Till (w : W) (stop : Option Nat) : Option Nat → Nat → Prop
  | here (f) : Till w stop (some f) f
  | back (f g) : some f ≠ stop → Till w stop (w.fr f).back g → Till w stop (some f) g
theorem till_iff {w : W} {s} (f g : Nat) : Till w s (some f) g ↔ g = f ∨ some f ≠ s ∧ Till w s (w.fr f).back g :=
  ⟨fun u => by cases u; exact .inl rfl; next a b => exact .inr ⟨a, b⟩, fun h => by rcases h with rfl | ⟨a, b⟩; exact .here _; exact .back _ _ a b⟩
theorem Till.none {w : W} {s g} (u : Till w s none g) : False := by cases u
theorem Till.same {w w' : W} {s} (h : ∀ f, (w'.fr f).back = (w.fr f).back) {o g} (u : Till w s o g) : Till w' s o g := by
  induction u with
  | here f => exact .here f
  | back f g a _ ih => exact .back f g a (by rw [h]; exact ih)
theorem till_congr {w w' : W} {s o g} (h : w'.fr = w.fr) : Till w' s o g ↔ Till w s o g := ⟨fun u => u.same fun x => by rw [h], fun u => u.same fun x => by rw [h]⟩
theorem till_back {w w' : W} {s o g} (h : ∀ f, (w'.fr f).back = (w.fr f).back) : Till w' s o g ↔ Till w s o g := ⟨fun u => u.same fun x => (h x).symm, fun u => u.same h⟩
theorem Till.lt {w : W} (O : Older w) {s o g} (u : Till w s o g) : ∀ f, o = some f → g ≤ f := by
  induction u with
  | here f => intro f' h; cases h; exact Nat.le_refl _
  | back f g a u ih =>
    intro f' h; cases h
    cases hb : (w.fr f).back with
    | none => rw [hb] at u; exact u.none.elim
    | some b => have := ih b hb; have := O f b hb; omega
/-- The frames for which P holds are changed by k, the others are as they were, and nothing else has changed. -/
def Frames (w w' : W) (P : Nat → Prop) (k : Fr → Fr) : Prop := ∃ F, w' = { w with fr := F } ∧ ∀ g, (P g → F g = k (w.fr g)) ∧ (¬P g → F g = w.fr g)
theorem setFr_fr (w : W) (f : Nat) (k : Fr → Fr) (g : Nat) : (w.setFr f k).fr g = if g = f then k (w.fr g) else w.fr g := rfl
theorem fuel_back {w : W} (O : Older w) {f n : Nat} (h : fuel (some f) ≤ n + 1) : fuel (w.fr f).back ≤ n := by
  cases h1 : (w.fr f).back with
  | none => simp [fuel]
  | some b => have := O f b h1; simp only [fuel] at h ⊢; omega
theorem opsFrames_ok (b : Bool) : ∀ (n : Nat) (o : Option Nat) (w : W), Older w → fuel o ≤ n → Frames w (opsFrames b n o w) (Till w w.bot o) fun x => { x with ops := b }
  | n, none, w, _, _ => by
    have : opsFrames b n none w = w := by cases n <;> rfl
    rw [this]; exact ⟨w.fr, rfl, fun g => ⟨fun h => h.none.elim, fun _ => rfl⟩⟩
  | 0, some f, w, _, h => by simp [fuel] at h
  | n + 1, some f, w, O, h => by
    unfold opsFrames
    have hbk : ∀ g, ((w.setFr f fun x => { x with ops := b }).fr g).back = (w.fr g).back := fun g => by rw [setFr_fr]; split <;> rfl
    by_cases hb : some f = w.bot
    · dsimp only
      rw [if_pos (show some f = (w.setFr f fun x => { x with ops := b }).bot from hb)]
      refine ⟨_, rfl, fun g => ?_⟩
      rw [till_iff]; simp only [hb, ne_eq, not_true, false_and, or_false]
      exact ⟨fun h => by subst h; simp [updN], fun h => by simp [updN, h]⟩
    · dsimp only
      rw [if_neg (show ¬some f = (w.setFr f fun x => { x with ops := b }).bot from hb)]
      obtain ⟨F, e, H⟩ := opsFrames_ok b n ((w.setFr f fun x => { x with ops := b }).fr f).back (w.setFr f fun x => { x with ops := b }) (fun a c h => O a c (by rw [← hbk]; exact h)) (by rw [hbk]; exact fuel_back O h)
      rw [e]
      refine ⟨F, rfl, fun g => ?_⟩
      have H := H g
      have u : Till (w.setFr f fun x => { x with ops := b }) (w.setFr f fun x => { x with ops := b }).bot ((w.setFr f fun x => { x with ops := b }).fr f).back g ↔ Till w w.bot (w.fr f).back g := by
        rw [hbk]; exact ⟨fun u => u.same fun x => (hbk x).symm, fun u => u.same hbk⟩
      rw [u, setFr_fr] at H
      rw [till_iff]
      by_cases hu : Till w w.bot (w.fr f).back g
      · refine ⟨fun _ => ?_, fun h => absurd (.inr ⟨hb, hu⟩) h⟩
        rw [H.1 hu]; split <;> rfl
      · rw [H.2 hu]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases h with h | h
          · rw [if_pos h]
          · exact absurd h.2 hu
        · rw [if_neg fun h1 => h (.inl h1)]
/-- The stop information is this; and when tracing of opcodes goes on or off by it, f_trace_opcodes of the frame of the event and its callers, up to the bottom frame. -/
def Stops (w w' : W) (sf rf : Option Nat) (sl : Int) (op : Bool) (cf : Option Nat) (cl : Option Int) : Prop :=
  let w1 := { w with stopf := sf, retf := rf, quitting := false, stopl := sl, cmdf := cf, cmdl := cl, opcodes := op }
  if op = w.opcodes then w' = w1 else Frames w1 w' (Till w w.bot w.enter) fun x => { x with ops := op }
theorem setStop_ok {w : W} (O : Older w) (sf rf : Option Nat) (sl : Int) (op : Bool) (cf : Option Nat) (cl : Option Int) : Stops w (setStop sf rf sl op cf cl w) sf rf sl op cf cl := by
  unfold Stops setStop setTraceOpcodes
  by_cases h : op = w.opcodes
  · simp [h]
  · simp only [h, if_false, ne_eq, not_false_eq_true, if_true]
    obtain ⟨F, e, H⟩ := opsFrames_ok op (fuel w.enter) w.enter { w with stopf := sf, retf := rf, quitting := false, stopl := sl, cmdf := cf, cmdl := cl, opcodes := op } O (Nat.le_refl _)
    refine ⟨F, e, fun g => ?_⟩
    have u : Till { w with stopf := sf, retf := rf, quitting := false, stopl := sl, cmdf := cf, cmdl := cl, opcodes := op } w.bot w.enter g ↔ Till w w.bot w.enter g := till_congr rfl
    have H := H g
    rw [u] at H; exact H
/-- until: from the line after the current one, or from the given one, in this frame, or when it returns. step: everywhere, but not on the same line of the frame of the event. stepinstr: the next opcode. next: in this frame, not on the same line. return: when this frame returns; in its caller then, but not in a generator, which stops there itself. -/
def CommandLaw (un : Nat → Option Int → W → W) (st si : W → W) (nx rt : Nat → W → W) : Prop := ∀ w, Older w →
  (∀ f, Stops w (un f none w) (some f) (some f) ((w.fr f).line + 1) false (some f) (some (w.fr f).line)) ∧
  (∀ f l, Stops w (un f (some l) w) (some f) (some f) l false (some f) (some (w.fr f).line)) ∧
  (w.enter = none → Stops w (st w) none none 0 false none none) ∧ (∀ f, w.enter = some f → Stops w (st w) none none 0 false (some f) (some (w.fr f).line)) ∧
  Stops w (si w) none none 0 true none none ∧
  (∀ f, Stops w (nx f w) (some f) none 0 false (some f) (some (w.fr f).line)) ∧
  (∀ f, (w.fr f).code.gen = true → Stops w (rt f w) (some f) (some f) (-1) false none none) ∧ (∀ f, (w.fr f).code.gen = false → Stops w (rt f w) (w.fr f).back (some f) 0 false none none)
theorem commandLaw_proven : CommandLaw setUntil setStep setStepinstr setNext setReturn := by
  intro w O
  refine ⟨fun f => setStop_ok O .., fun f l => setStop_ok O .., fun h => ?_, fun f h => ?_, setStop_ok O .., fun f => setStop_ok O .., fun f h => ?_, fun f h => ?_⟩
  · unfold setStep; rw [h]; exact setStop_ok O ..
  · unfold setStep; rw [h]; exact setStop_ok O ..
  · unfold setReturn; rw [if_pos h]; exact setStop_ok O ..
  · unfold setReturn; rw [if_neg (by simp [h])]; exact setStop_ok O ..

/-! ### set_continue and set_quit -/
theorem untrace_ok : ∀ (n : Nat) (o : Option Nat) (w : W), Older w → fuel o ≤ n → Frames w (untrace n o w) (fun g => Till w w.bot o g ∧ some g ≠ w.bot) fun x => { x with trace := false }
  | n, none, w, _, _ => by
    have : untrace n none w = w := by cases n <;> rfl
    rw [this]; exact ⟨w.fr, rfl, fun g => ⟨fun h => h.1.none.elim, fun _ => rfl⟩⟩
  | 0, some f, w, _, h => by simp [fuel] at h
  | n + 1, some f, w, O, h => by
    unfold untrace
    have hbk : ∀ g, ((w.setFr f fun x => { x with trace := false }).fr g).back = (w.fr g).back := fun g => by rw [setFr_fr]; split <;> rfl
    by_cases hb : some f = w.bot
    · rw [if_pos hb]
      refine ⟨w.fr, rfl, fun g => ⟨fun h => ?_, fun _ => rfl⟩⟩
      dsimp only at h; rw [till_iff] at h
      rcases h.1 with h1 | h1
      · subst h1; exact absurd hb h.2
      · exact absurd hb h1.1
    · rw [if_neg hb]; dsimp only
      obtain ⟨F, e, H⟩ := untrace_ok n ((w.setFr f fun x => { x with trace := false }).fr f).back (w.setFr f fun x => { x with trace := false }) (fun a c h => O a c (by rw [← hbk]; exact h)) (by rw [hbk]; exact fuel_back O h)
      rw [e]
      refine ⟨F, rfl, fun g => ?_⟩
      have H := H g
      dsimp only at H
      have u : Till (w.setFr f fun x => { x with trace := false }) (w.setFr f fun x => { x with trace := false }).bot ((w.setFr f fun x => { x with trace := false }).fr f).back g ↔ Till w w.bot (w.fr f).back g := by
        rw [hbk]; exact ⟨fun u => u.same fun x => (hbk x).symm, fun u => u.same hbk⟩
      rw [u, setFr_fr] at H
      have H : (Till w w.bot (w.fr f).back g ∧ some g ≠ w.bot → _) ∧ _ := H
      dsimp only; rw [till_iff]
      by_cases hu : Till w w.bot (w.fr f).back g ∧ some g ≠ w.bot
      · refine ⟨fun _ => ?_, fun h => absurd ⟨.inr ⟨hb, hu.1⟩, hu.2⟩ h⟩
        rw [H.1 hu]; split <;> rfl
      · rw [H.2 hu]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rcases h.1 with h1 | h1
          · rw [if_pos h1]
          · exact absurd ⟨h1.2, h.2⟩ hu
        · rw [if_neg]; intro h1; subst h1; exact h ⟨.inl rfl, hb⟩
/-- What set_trace had kept of a frame -/
def back1 (l : List (Nat × Bool × Bool)) (g : Nat) (x : Fr) : Fr := match dget g l with | some (a, b) => { x with lns := a, ops := b } | none => x
theorem restore_ok : ∀ (l : List (Nat × Bool × Bool)) (w : W), (l.map (·.1)).Nodup → ∃ F, restore l w = { w with fr := F } ∧ ∀ g, F g = back1 l g (w.fr g)
  | [], w, _ => ⟨w.fr, rfl, fun _ => rfl⟩
  | (f, a, b) :: r, w, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨F, e, H⟩ := restore_ok r (w.setFr f fun x => { x with lns := a, ops := b }) h.2
    refine ⟨F, by unfold restore; rw [e]; rfl, fun g => ?_⟩
    rw [H, setFr_fr]
    unfold back1
    by_cases hg : g = f
    · subst hg; rw [if_pos rfl, dget_none h.1]; simp [dget]
    · rw [if_neg hg]; conv => rhs; unfold dget
      rw [if_neg fun e => hg e.symm]
/-- The interpreter calls o from now on, or nothing any more: by the tracer with the monitoring backend, whose state alone changes then, and by sys.settrace with the other. -/
def turned (o : Option Meth) (w : W) : W := { w with on := if w.mon = true then w.on else o, tool := if w.mon = true then o else w.tool }
theorem start_eq (w : W) : startTrace w = turned (some .dispatch) w := by unfold startTrace turned; cases h : w.mon <;> simp
theorem stop_eq (w : W) : stopTrace w = turned none w := by unfold stopTrace turned; cases h : w.mon <;> simp
/-- continue: stop nowhere but at breakpoints: the frame to stop in is the bottom one, with the line -1. Without any breaks the tracing ends: the trace function goes from the interpreter and from the frames below the bottom one, from c on, and f_trace_lines and f_trace_opcodes of the frames that set_trace had changed are what they were. quit: nothing is traced, and each later event raises or does nothing. -/
def ContinueLaw (co : Option Nat → W → W) (qu : W → W) : Prop := (∀ (c : Option Nat) (w : W), Older w → (w.saved.map (·.1)).Nodup → ∃ w1, Stops w w1 w.bot none (-1) false none none ∧
    (w.breaks ≠ [] → co c w = w1) ∧ (w.breaks = [] → ∃ F, co c w = { turned none w1 with saved := [], fr := F } ∧
      ∀ g, (Till w w.bot c g ∧ some g ≠ w.bot → F g = back1 w.saved g { w1.fr g with trace := false }) ∧ (¬(Till w w.bot c g ∧ some g ≠ w.bot) → F g = back1 w.saved g (w1.fr g)))) ∧
  ∀ w, qu w = turned none { w with stopf := w.bot, retf := none, quitting := true }
theorem stops_keep {w w' : W} {sf rf sl op cf cl} (S : Stops w w' sf rf sl op cf cl) : w'.breaks = w.breaks ∧ w'.saved = w.saved ∧ w'.bot = w.bot ∧ (∀ g, (w'.fr g).back = (w.fr g).back) := by
  unfold Stops at S
  dsimp only at S
  split at S
  · rw [S]; exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨F, e, H⟩ := S
    rw [e]; refine ⟨rfl, rfl, rfl, fun g => ?_⟩
    show (F g).back = _
    by_cases h : Till w w.bot w.enter g
    · rw [(H g).1 h]
    · rw [(H g).2 h]
theorem continueLaw_proven : ContinueLaw setContinue setQuit := by
  refine ⟨fun c w O nd => ?_, fun _ => stop_eq _⟩
  have S := setStop_ok O w.bot none (-1) false none none
  obtain ⟨h1, h2, h3, h4⟩ := stops_keep S
  refine ⟨_, S, fun h => ?_, fun h => ?_⟩
  · unfold setContinue; dsimp only; rw [h1, if_neg h]
  · unfold setContinue; dsimp only; rw [if_pos (h1.trans h), stop_eq]
    generalize setStop w.bot none (-1) false none none w = w1 at *
    have O1 : Older (turned none w1) := fun a b h => O a b (by rw [← h4]; exact h)
    obtain ⟨F, e, H⟩ := untrace_ok (fuel c) c (turned none w1) O1 (Nat.le_refl _)
    obtain ⟨G, e2, H2⟩ := restore_ok w1.saved { turned none w1 with fr := F } (by rw [h2]; exact nd)
    have e3 : ({ restore (untrace (fuel c) c (turned none w1)).saved (untrace (fuel c) c (turned none w1)) with saved := [] } : W) = { turned none w1 with saved := [], fr := G } := by
      rw [e]; show ({ restore w1.saved { turned none w1 with fr := F } with saved := [] } : W) = _; rw [e2]
    refine ⟨G, e3, fun g => ?_⟩
    have H := H g
    have u : Till (turned none w1) w1.bot c g ↔ Till w w.bot c g := by
      rw [h3]; exact till_back h4
    have H : (Till (turned none w1) w1.bot c g ∧ some g ≠ w1.bot → F g = _) ∧ (¬(Till (turned none w1) w1.bot c g ∧ some g ≠ w1.bot) → F g = _) := H
    rw [u, h3] at H
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [H2, h2]; show back1 w.saved g (F g) = _; rw [H.1 h]; rfl
    · rw [H2, h2]; show back1 w.saved g (F g) = _; rw [H.2 h]; rfl

/-! ### The events -/
/-- The user method for c is called; an exception goes on. Then the events are set going again (monitoring), and BdbQuit comes if the user method, or something in it, has called set_quit. Else the frame goes on being traced. -/
inductive Asks (d : Dbg) (c : Call) (w : W) : R Bool → Prop
  | raises (e w1) : d.user c { w with log := w.log ++ [c] } = (.error e, w1) → Asks d c w (.error e, w1)
  | quits (w1) : d.user c { w with log := w.log ++ [c] } = (.ok (), w1) → w1.quitting = true → Asks d c w (.error ⟨"BdbQuit", []⟩, restartEv w1)
  | goes (w1) : d.user c { w with log := w.log ++ [c] } = (.ok (), w1) → w1.quitting = false → Asks d c w (.ok true, restartEv w1)
def EvLaw (dis res : W → W) : Prop := ∀ w, (w.mon = false → dis w = w ∧ res w = w) ∧ (w.mon = true → dis w = { w with log := w.log ++ [.disable] } ∧ res w = { w with log := w.log ++ [.restart] })
theorem evLaw_proven : EvLaw disableEv restartEv := fun w => ⟨fun h => by simp [disableEv, restartEv, h], fun h => by simp [disableEv, restartEv, h, say]⟩
theorem restart_quit (w : W) : (restartEv w).quitting = w.quitting := by unfold restartEv say; split <;> rfl
theorem asks_ok (d : Dbg) (c : Call) (w : W) : Asks d c w (bnd (d.go c w) fun _ w => ifQuit (restartEv w)) := by
  unfold Dbg.go say
  cases h : d.user c { w with log := w.log ++ [c] } with
  | mk r w1 =>
    cases r with
    | error e => exact .raises e w1 h
    | ok u =>
      dsimp only [bnd]; unfold ifQuit; rw [restart_quit]
      cases hq : w1.quitting with
      | true => exact .quits w1 h hq
      | false => exact .goes w1 h hq
/-- The place where the last step or next command was given -/
def AtCmd (w : W) (f : Nat) : Prop := w.cmdf = some f ∧ w.cmdl = some (w.fr f).line
/-- No stop at this line: the event is switched off for this place (monitoring), unless a breakpoint is there. -/
def Quiet (f : Nat) (w : W) (r : R Bool) : Prop := ∃ w1, Named w w1 ∧ ((w.fr f).line ∈ linesOf w (name w (w.fr f).code.file) → r = (.ok true, w1)) ∧ ((w.fr f).line ∉ linesOf w (name w (w.fr f).code.file) → r = (.ok true, disableEv w1))
/-- A line: when the debugger stops here, or else when a breakpoint does (which counts and may go), the user is asked, but not on the line of the last command. -/
def LineLaw (p : Dbg → Nat → W → R Bool) : Prop := ∀ (d : Dbg) (f : Nat) (w : W),
  (Below d w f → (¬AtCmd w f → Asks d (.line f) w (p d f w)) ∧ (AtCmd w f → Quiet f w (p d f w))) ∧
  (¬Below d w f → match breakHere (d.ev f) d.doClear f w with
    | (.error e, w1) => p d f w = (.error e, w1)
    | (.ok b, w1) => (b = true ∧ ¬AtCmd w1 f → Asks d (.line f) w1 (p d f w)) ∧ (¬(b = true ∧ ¬AtCmd w1 f) → Quiet f w1 (p d f w)))
theorem quiet_ok (f : Nat) (w : W) : Quiet f w (let (b, w) := getBreak (w.fr f).code.file (w.fr f).line w; (.ok true, if b = true then w else disableEv w)) := by
  obtain ⟨hn, N⟩ := canonic_ok (w.fr f).code.file w
  refine ⟨_, N, fun h => ?_, fun h => ?_⟩
  all_goals
    unfold getBreak; dsimp only; rw [hn, N.breaks]
    unfold linesOf at h
    cases hd : dget (name w (w.fr f).code.file) w.breaks with
    | none => rw [hd] at h; simp at h ⊢
    | some ls => rw [hd] at h; simp at h; simp [h]
theorem lineLaw_proven : LineLaw dispatchLine := by
  intro d f w
  have sb := (stopLaw_proven d w).1 f
  refine ⟨fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h => ?_⟩
  · unfold dispatchLine; rw [if_pos (sb.2 h)]; dsimp only [bnd]; rw [if_pos ⟨rfl, h1⟩]; exact asks_ok d _ w
  · unfold dispatchLine; rw [if_pos (sb.2 h)]; dsimp only [bnd]; rw [if_neg fun h2 => h2.2 h1]; exact quiet_ok f w
  · unfold dispatchLine; rw [if_neg fun h1 => h (sb.1 h1)]
    generalize breakHere (d.ev f) d.doClear f w = z
    obtain ⟨z, w1⟩ := z
    cases z with
    | error e => rfl
    | ok b =>
      dsimp only [bnd]
      refine ⟨fun h1 => ?_, fun h1 => ?_⟩
      · unfold AtCmd at h1; rw [if_pos h1]; exact asks_ok d _ w1
      · unfold AtCmd at h1; rw [if_neg h1]; exact quiet_ok f w1
/-- A call: the first one only finds the bottom frame. When the debugger does not stop here and no breakpoint may be in the code, the frame is not traced. A generator is not told of, except when stepping. -/
def CallLaw (p : Dbg → Nat → Option T → W → R Bool) : Prop := ∀ (d : Dbg) (f : Nat) (a : Option T) (w : W),
  (w.bot = none → p d f a w = (.ok true, { w with bot := (w.fr f).back })) ∧
  (w.bot ≠ none → ∃ w1, Named w w1 ∧ (¬(Below d w f ∨ Any w f) → p d f a w = (.ok false, disableEv w1)) ∧
    (Below d w f ∨ Any w f → (w.stopf ≠ none ∧ (w.fr f).code.gen = true → p d f a w = (.ok true, w1)) ∧ (¬(w.stopf ≠ none ∧ (w.fr f).code.gen = true) → Asks d (.call f a) w1 (p d f a w))))
theorem callLaw_proven : CallLaw dispatchCall := by
  intro d f a w
  have sb := (stopLaw_proven d w).1 f
  refine ⟨fun h => by unfold dispatchCall; rw [if_pos h], fun h => ?_⟩
  unfold dispatchCall; rw [if_neg h]
  have key : ∃ s w1, (if stopHere d f w = true then (true, w) else breakAnywhere f w) = (s, w1) ∧ Named w w1 ∧ (s = true ↔ Below d w f ∨ Any w f) := by
    by_cases h1 : Below d w f
    · rw [if_pos (sb.2 h1)]; exact ⟨_, _, rfl, .refl w, by simp [h1]⟩
    · rw [if_neg fun h2 => h1 (sb.1 h2)]
      obtain ⟨b, w1, e, N, hb⟩ := anyLaw_proven.1 f w
      exact ⟨b, w1, e, N, by simp [h1, hb]⟩
  obtain ⟨s, w1, e, N, hs⟩ := key
  rw [e]; dsimp only
  refine ⟨w1, N, fun h1 => ?_, fun h1 => ?_⟩
  · rw [if_pos (by simpa using fun h2 => h1 (hs.1 h2))]
  · rw [if_neg (by simp [hs.2 h1])]
    have e1 : w1.stopf = w.stopf ∧ w1.fr = w.fr := by obtain ⟨c, h, _⟩ := N; rw [h]; exact ⟨rfl, rfl⟩
    rw [e1.1, e1.2]
    have : w.stopf.isSome = true ↔ w.stopf ≠ none := by cases w.stopf <;> simp
    exact ⟨fun h2 => by rw [if_pos ⟨this.2 h2.1, h2.2⟩], fun h2 => by rw [if_neg fun h3 => h2 ⟨this.1 h3.1, h3.2⟩]; exact asks_ok d _ w1⟩
/-- The caller of f is traced from now on, unless it is the bottom frame or has a trace function. -/
def CallerTraced (f : Nat) (w w' : W) : Prop := Frames w w' (fun g => (w.fr f).back = some g ∧ (w.fr g).trace = false ∧ some g ≠ w.bot) fun x => { x with trace := true }
theorem setCaller_ok (f : Nat) (w : W) : CallerTraced f w (setCaller f w) := by
  unfold setCaller CallerTraced
  cases h : (w.fr f).back with
  | none => exact ⟨w.fr, rfl, fun g => ⟨fun h => (by cases h.1), fun _ => rfl⟩⟩
  | some c =>
    dsimp only
    by_cases h1 : (w.fr c).trace = false ∧ some c ≠ w.bot
    · rw [if_pos h1]
      refine ⟨_, rfl, fun g => ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
      · cases h2.1; simp [updN]
      · unfold updN; rw [if_neg]; intro e; subst e; exact h2 ⟨rfl, h1⟩
    · rw [if_neg h1]; exact ⟨w.fr, rfl, fun g => ⟨fun h2 => by cases h2.1; exact absurd h2.2 h1, fun _ => rfl⟩⟩
/-- What follows user_return when nothing was raised: after next or until in this frame the debugger steps; and the caller is traced, unless the command was continue, or return in a generator. -/
def Returned (f : Nat) (w : W) (r : R Bool) : Prop := ∃ w1, (w.stopf = some f ∧ w.stopl ≠ -1 → Stops w w1 none none 0 false none none) ∧ (¬(w.stopf = some f ∧ w.stopl ≠ -1) → w1 = w) ∧
  (w1.stopl = -1 → r = (.ok true, w1)) ∧ (w1.stopl ≠ -1 → ∃ w2, CallerTraced f w1 w2 ∧ r = (.ok true, w2))
/-- A return: nothing, when the debugger does not stop here and waits for no return of this frame. In a generator only when stepping; its caller is traced. Else user_return, with frame_returning set while it runs, whatever it does. -/
def ReturnLaw (p : Dbg → Nat → T → W → R Bool) : Prop := ∀ (d : Dbg) (f : Nat) (v : T) (w : W),
  (¬(Below d w f ∨ w.retf = some f) → p d f v w = (.ok true, w)) ∧
  (Below d w f ∨ w.retf = some f → (w.stopf ≠ none ∧ (w.fr f).code.gen = true → ∃ w1, CallerTraced f w w1 ∧ p d f v w = (.ok true, w1)) ∧
    (¬(w.stopf ≠ none ∧ (w.fr f).code.gen = true) → match d.user (.ret f v) { w with returning := some f, log := w.log ++ [.ret f v] } with
      | (.error e, w1) => p d f v w = (.error e, { w1 with returning := none })
      | (.ok (), w1) => (w1.quitting = true → p d f v w = (.error ⟨"BdbQuit", []⟩, { restartEv w1 with returning := none })) ∧ (w1.quitting = false → Older w1 → Returned f { restartEv w1 with returning := none } (p d f v w))))
theorem ret_tail (f : Nat) (w2 : W) (O2 : Older w2) : Returned f w2 (let w := if w2.stopf = some f ∧ w2.stopl ≠ -1 then setStop none none 0 false none none w2 else w2; (.ok true, if w.stopl ≠ -1 then setCaller f w else w)) := by
  dsimp only
  by_cases h3 : w2.stopf = some f ∧ w2.stopl ≠ -1
  · refine ⟨setStop none none 0 false none none w2, fun _ => setStop_ok O2 .., fun h => absurd h3 h, fun h => ?_, fun h => ⟨_, setCaller_ok f _, ?_⟩⟩
    · rw [if_pos h3, if_neg (by simp [h])]
    · rw [if_pos h3, if_pos h]
  · refine ⟨w2, fun h => absurd h h3, fun _ => rfl, fun h => ?_, fun h => ⟨_, setCaller_ok f _, ?_⟩⟩
    · rw [if_neg h3, if_neg (by simp [h])]
    · rw [if_neg h3, if_pos h]
theorem returnLaw_proven : ReturnLaw dispatchReturn := by
  intro d f v w
  have sb := (stopLaw_proven d w).1 f
  refine ⟨fun h => ?_, fun h => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · unfold dispatchReturn; rw [if_neg (by rw [sb]; exact h)]
  · unfold dispatchReturn; rw [if_pos (by rw [sb]; exact h), if_pos ⟨by cases hs : w.stopf <;> simp_all, h1.2⟩]; exact ⟨_, setCaller_ok f w, rfl⟩
  · unfold dispatchReturn; rw [if_pos (by rw [sb]; exact h), if_neg (fun h2 => h1 ⟨by cases hs : w.stopf <;> simp_all, h2.2⟩)]
    unfold Dbg.go say
    dsimp only
    generalize d.user (.ret f v) { w with returning := some f, log := w.log ++ [.ret f v] } = z
    obtain ⟨z, w1⟩ := z
    cases z with
    | error e => rfl
    | ok u =>
      dsimp only
      have rq := restart_quit w1
      refine ⟨fun hq => by rw [if_pos (rq.trans hq)]; rfl, fun hq O => ?_⟩
      rw [if_neg (by rw [rq, hq]; decide)]
      have hfr : (restartEv w1).fr = w1.fr := by unfold restartEv say; split <;> rfl
      exact ret_tail f { restartEv w1 with returning := none } fun a b h => O a b (by rw [← hfr]; exact h)
/-- An exception: the user is asked where the debugger stops, but not for the StopIteration without a traceback that ends a `yield from`; and, when it waits in another frame, a generator, for the StopIteration or GeneratorExit that ends it. -/
def ExcLaw (p : Dbg → Nat → Exc → W → R Bool) : Prop := ∀ (d : Dbg) (f : Nat) (e : Exc) (w : W),
  let asked := Below d w f ∧ ¬((w.fr f).code.gen = true ∧ e.cls = cs "StopIteration" ∧ e.tb = false) ∨
    ¬Below d w f ∧ (∃ s, w.stopf = some s ∧ s ≠ f ∧ (w.fr s).code.gen = true) ∧ (e.cls = cs "StopIteration" ∨ e.cls = cs "GeneratorExit")
  (asked → Asks d (.exc f e) w (p d f e w)) ∧ (¬asked → p d f e w = (.ok true, w))
theorem excLaw_proven : ExcLaw dispatchExc := by
  intro d f e w
  have sb := (stopLaw_proven d w).1 f
  dsimp only
  unfold dispatchExc
  by_cases h : Below d w f
  · rw [if_pos (sb.2 h)]
    by_cases h1 : (w.fr f).code.gen = true ∧ e.cls = cs "StopIteration" ∧ e.tb = false
    · rw [if_neg fun h2 => h2 h1]
      exact ⟨fun h2 => by rcases h2 with h2 | h2; exact absurd h1 h2.2; exact absurd h h2.1, fun _ => rfl⟩
    · rw [if_pos h1]
      exact ⟨fun _ => asks_ok d _ w, fun h2 => absurd (.inl ⟨h, h1⟩) h2⟩
  · rw [if_neg fun h1 => h (sb.1 h1)]
    cases hs : w.stopf with
    | none => exact ⟨fun h2 => (by rcases h2 with h2 | h2; exact absurd h2.1 h; obtain ⟨s, h3, _⟩ := h2.2.1; cases h3), fun _ => rfl⟩
    | some s =>
      dsimp only
      have key : (s != f && (w.fr s).code.gen && (e.cls == cs "StopIteration" || e.cls == cs "GeneratorExit")) = true ↔ (∃ s', some s = some s' ∧ s' ≠ f ∧ (w.fr s').code.gen = true) ∧ (e.cls = cs "StopIteration" ∨ e.cls = cs "GeneratorExit") := by
        simp [and_assoc]
      by_cases h1 : (s != f && (w.fr s).code.gen && (e.cls == cs "StopIteration" || e.cls == cs "GeneratorExit")) = true
      · rw [if_pos h1]; exact ⟨fun _ => asks_ok d _ w, fun h2 => absurd (.inr ⟨h, key.1 h1⟩) h2⟩
      · rw [if_neg h1]
        exact ⟨fun h2 => by rcases h2 with h2 | h2; exact absurd h2.1 h; exact absurd (key.2 h2.2) h1, fun _ => rfl⟩
def OpcodeLaw (p : Dbg → Nat → W → R Bool) : Prop := ∀ d f w, Asks d (.opcode f) w (p d f w)
theorem opcodeLaw_proven : OpcodeLaw dispatchOpcode := fun d f w => asks_ok d _ w
/-- What the kind of the event leads to -/
def handler (d : Dbg) (f : Nat) (w : W) : Event → R Bool
  | .line => dispatchLine d f w | .call a => dispatchCall d f a w | .ret v => dispatchReturn d f v w | .exc x => dispatchExc d f x w | .opcode => dispatchOpcode d f w | .other => (.ok true, w)
/-- enterframe is the frame while the handler runs. After set_quit nothing runs, and the frame is no longer traced. When the handler returns, enterframe is None; when it raises, it stays. -/
def TraceLaw (p : Dbg → Nat → Event → W → R Bool) : Prop := ∀ (d : Dbg) (f : Nat) (e : Event) (w : W),
  (w.quitting = true → p d f e w = (.ok false, { w with enter := none })) ∧
  (w.quitting = false → match handler d f { w with enter := some f } e with
    | (.ok b, w1) => p d f e w = (.ok b, { w1 with enter := none })
    | (.error x, w1) => p d f e w = (.error x, w1))
theorem traceLaw_proven : TraceLaw traceDispatch := by
  intro d f e w
  refine ⟨fun h => by unfold traceDispatch; dsimp only; rw [if_pos h], fun h => ?_⟩
  unfold traceDispatch; dsimp only; rw [if_neg (by simp [h])]
  cases e with
  | line => dsimp only [handler]; generalize dispatchLine d f _ = z; obtain ⟨z, w1⟩ := z; cases z <;> rfl
  | call a => dsimp only [handler]; generalize dispatchCall d f a _ = z; obtain ⟨z, w1⟩ := z; cases z <;> rfl
  | ret v => dsimp only [handler]; generalize dispatchReturn d f v _ = z; obtain ⟨z, w1⟩ := z; cases z <;> rfl
  | exc x => dsimp only [handler]; generalize dispatchExc d f x _ = z; obtain ⟨z, w1⟩ := z; cases z <;> rfl
  | opcode => dsimp only [handler]; generalize dispatchOpcode d f _ = z; obtain ⟨z, w1⟩ := z; cases z <;> rfl
  | other => rfl
end PyLean.TextLibs.Bd
