import PyLean.TextLibs.Bd.Tracer

/-! Wrong functions for the laws of Bd/Tracer.lean, and the statements of the entries -/

namespace PyLean.TextLibs.Bd.Tr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- The law gives one set of events. -/
theorem loc_only {fr : Nat → Fr} {l : List Nat} {old : Es} {k : Nat} {a b : Es} (x : LocOf fr l old k a) (y : LocOf fr l old k b) : a = b := by
  cases x with
  | set a1 x b1 _ e1 e2 e3 e4 e5 =>
    cases y with
    | set a2 y b2 _ f1 f2 f3 f4 f5 =>
      have xy : x = y := by
        rw [e1] at f1
        rcases List.append_eq_append_iff.1 f1 with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
        · cases c with
          | nil => exact (List.cons.inj h2).1
          | cons z c => have := (List.cons.inj h2).2; exact absurd (e4 y (by rw [this]; simp) f2) f3
        · cases c with
          | nil => exact (List.cons.inj h2).1.symm
          | cons z c => have := (List.cons.inj h2).2; exact absurd (f4 x (by rw [this]; simp) e2) e3
      subst xy
      funext e; have := (e5 e).trans (f5 e).symm
      cases h : a e <;> cases h' : b e <;> simp_all
    | keep h => exact absurd (h x (by rw [e1]; simp) e2) e3
  | keep h =>
    cases y with
    | set a2 y b2 _ f1 f2 f3 f4 f5 => exact absurd (h y (by rw [f1]; simp) f2) f3
    | keep _ => rfl

/-- 0: the event; it has the trace function 5, and so has its caller 1, with the same code and with f_trace_opcodes; 2 has none, and another code. 3 is a frame whose `self` is the tracer. -/
def fs : Nat → Fr
  | 0 => { trace := some ⟨5, true⟩, code := 7, back := some 1 }
  | 1 => { trace := some ⟨5, true⟩, code := 7, ops := true, back := some 2 }
  | 2 => { code := 8 }
  | _ => { code := 9, own := true }
theorem upf : Up fs 0 [0, 1, 2] := .step rfl (.step rfl (.top rfl))
def ours : T := cs "bdbtracer"
/-- The id 0 has the tool with this name and these local events; the other ids have a profiler. -/
def mons (name : Option T) : Nat → Tool := fun i => if i = 0 then { name := name, cb := fun e => some ⟨4, .line, e⟩, loc := fun _ e => e == .line } else { name := some (cs "prof"), cb := fun e => some ⟨9, .call, e⟩ }
def m0 : M := { fr := fs, mon := mons (some ours), id := 0, name := ours, off := true, thread := some 1, on := true, func := some ⟨5, true⟩ }
/-- The id is another tool's, or free -/
def mx : M := { m0 with mon := mons (some (cs "other")) }
def mf : M := { m0 with mon := mons none }
def evs : List Ev := [.start, .resume, .throw, .line, .jump, .ret, .yield, .unwind, .raise, .stop, .instr]
/-- What of a state is looked at -/
structure View where
  tools : List (Option T × List (Option Reg) × List Ev × List (List Ev))
  name : T
  nums : List Nat
  traces : List (Option Fn)
  func : Option Fn
  thread : Option Nat
  off : Bool
  on : Bool
  deriving DecidableEq
def view (m : M) : View :=
  ⟨[0, 1, 2].map fun i => ((m.mon i).name, evs.map (m.mon i).cb, evs.filter (m.mon i).glob, [7, 8, 9].map fun k => evs.filter ((m.mon i).loc k)), m.name, [m.id, m.restarts, m.log.length], [0, 1, 2, 3].map fun x => (m.fr x).trace, m.func, m.thread, m.off, m.on⟩
def isOk {α : Type} : Except E α → Option α | .ok v => some v | .error _ => none

abbrev Upd := Nat → Option Nat → Option Nat → M → M
theorem upd_wrong (p : Upd) (m : M) (hm : m.fr = fs) (back frame : Option Nat) (hf : frame = some 0 ∨ frame = none ∧ back = some 0) (h : view (p 3 back frame m) ≠ view (update 3 back frame m)) : ¬UpdateLaw p := fun L => h (by
  have a := L m 0 _ 3 (by rw [hm]; exact upf) (by decide) back frame hf; have b := updateLaw_proven m 0 _ 3 (by rw [hm]; exact upf) (by decide) back frame hf
  by_cases c : m.tool.name = some m.name
  · obtain ⟨x, x1, x2⟩ := a.2 c; obtain ⟨y, y1, y2⟩ := b.2 c
    have : x = y := by funext k; exact loc_only (x2 k) (y2 k)
    rw [x1, y1, this]
  · rw [a.1 c, b.1 c])
/-- The youngest frame decides -/
theorem update_wrong1 : ¬UpdateLaw (fun n b f m => let g := update n b f m; { g with mon := put 0 { g.mon 0 with loc := ((update 1 b f m).mon 0).loc } g.mon }) := upd_wrong _ m0 rfl none (some 0) (.inl rfl) (by decide +kernel)
/-- Never the opcodes -/
theorem update_wrong2 : ¬UpdateLaw (fun n b f m => let g := update n b f m; { g with mon := put 0 { g.mon 0 with loc := fun k e => (g.mon 0).loc k e && e != .instr } g.mon }) := upd_wrong _ m0 rfl none (some 0) (.inl rfl) (by decide +kernel)
/-- Without a look at the name of the tool -/
theorem update_wrong3 : ¬UpdateLaw (fun n _ f m => walk n f m) := upd_wrong _ mx rfl none (some 0) (.inl rfl) (by decide +kernel)
/-- Code without a trace function loses its events -/
theorem update_wrong4 : ¬UpdateLaw (fun n b f m => update n b f { m with mon := put 0 { m.mon 0 with loc := fun _ => noEs } m.mon }) := upd_wrong _ m0 rfl none (some 0) (.inl rfl) (by decide +kernel)
/-- Without a frame: nothing -/
theorem update_wrong5 : ¬UpdateLaw (fun n b f m => match f with | none => m | some f => update n b (some f) m) := upd_wrong _ m0 rfl (some 0) none (.inr ⟨rfl, rfl⟩) (by decide +kernel)
/-- Without a frame: from the caller of the caller -/
theorem update_wrong6 : ¬UpdateLaw (fun n b f m => match f with | none => update n (b.bind fun b => (m.fr b).back) none m | some f => update n b (some f) m) := fun L => by
  obtain ⟨x, x1, x2⟩ := (L m0 1 [1, 2] 3 (.step rfl (.top rfl)) (by decide) (some 1) none (.inr ⟨rfl, rfl⟩)).2 rfl
  obtain ⟨y, y1, y2⟩ := (updateLaw_proven m0 1 [1, 2] 3 (.step rfl (.top rfl)) (by decide) (some 1) none (.inr ⟨rfl, rfl⟩)).2 rfl
  have : x = y := by funext k; exact loc_only (x2 k) (y2 k)
  have := congrArg view (x1.trans (this ▸ y1.symm)); revert this; decide +kernel
/-- The events are set for another tool id -/
theorem update_wrong7 : ¬UpdateLaw (fun n b f m => let g := update n b f m; { g with mon := put 1 { g.mon 1 with loc := (g.mon 0).loc } m.mon }) := upd_wrong _ m0 rfl none (some 0) (.inl rfl) (by decide +kernel)

abbrev Start := Nat → Nat → Nat → Nat → Fn → M → Except E Unit × M
theorem routed_only {me : Nat} {a b : Ev → Option Reg} (x : Routed me a) (y : Routed me b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := x
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := y
  funext e; cases e <;> simp [*]
theorem start_wrong (p : Start) (m : M) (hm : m.fr = fs) (h : view (p 6 2 3 0 ⟨5, true⟩ m).2 ≠ view (startTrace 6 2 3 0 ⟨5, true⟩ m).2) : ¬StartLaw p := fun L => h (by
  have a := L 6 2 3 0 ⟨5, true⟩ m _ (by rw [hm]; exact upf) (by decide); have b := startLaw_proven 6 2 3 0 ⟨5, true⟩ m _ (by rw [hm]; exact upf) (by decide)
  have go : m.tool.name = none ∨ m.tool.name = some m.name → view (p 6 2 3 0 ⟨5, true⟩ m).2 = view (startTrace 6 2 3 0 ⟨5, true⟩ m).2 := fun c => by
    obtain ⟨q, x, g, x1, x4, x3, x2⟩ := a.2 c; obtain ⟨q', y, g', y1, y4, y3, y2⟩ := b.2 c
    have e1 : x = y := by funext k; exact loc_only (x2 k) (y2 k)
    have e2 : g = g' := by funext e; have := (x3 e).trans (y3 e).symm; cases h : g e <;> cases h' : g' e <;> simp_all
    rw [x1, y1, e1, e2, routed_only x4 y4]
  cases c : m.tool.name with
  | none => exact go (.inl c)
  | some x =>
    by_cases d : x = m.name
    · exact go (.inr (by rw [c, d]))
    · rw [a.1 x c d, b.1 x c d])
/-- With the callbacks g in place of its own -/
def withCb (g : Ev → Option Reg) (r : Except E Unit × M) : Except E Unit × M := (r.1, { r.2 with mon := put 0 { r.2.mon 0 with cb := g } r.2.mon })
/-- The id is taken from another tool -/
theorem start_wrong1 : ¬StartLaw (fun me t n c f m => startTrace me t n c f { m with mon := put 0 { m.mon 0 with name := none } m.mon }) := start_wrong _ mx rfl (by decide +kernel)
/-- The ValueError before the fields are set -/
theorem start_wrong2 : ¬StartLaw (fun me t n c f m => if m.tool.name = some (cs "other") then (.error (err "ValueError" []), m) else startTrace me t n c f m) := start_wrong _ mx rfl (by decide +kernel)
/-- Without clear_tool_id for a tool that is a bdb tracer's -/
theorem start_wrong3 : ¬StartLaw (fun me t n c f m => startTrace me t n c f { m with mon := put 0 { m.mon 0 with name := none } m.mon }) := start_wrong _ m0 rfl (by decide +kernel)
/-- Without update_local_events: the frames that run get no events -/
theorem start_wrong4 : ¬StartLaw (fun me t _ c f m => startTrace me t 0 c f m) := start_wrong _ m0 rfl (by decide +kernel)
/-- StopIteration as a global event -/
theorem start_wrong5 : ¬StartLaw (fun me t n c f m => let r := startTrace me t n c f m; (r.1, setEvents 0 (fun e => globals e || e == .stop) r.2)) := start_wrong _ mf rfl (by decide +kernel)
/-- line_callback for each event -/
theorem start_wrong6 : ¬StartLaw (fun me t n c f m => withCb (fun e => some ⟨me, .line, e⟩) (startTrace me t n c f m)) := start_wrong _ mf rfl (by decide +kernel)
/-- Each wrapper has the event LINE, so that DISABLE is given for raise too -/
theorem start_wrong7 : ¬StartLaw (fun me t n c f m => withCb (fun e => (evMap.lookup e).map fun c => ⟨me, c, .line⟩) (startTrace me t n c f m)) := start_wrong _ mf rfl (by decide +kernel)
/-- The callback for opcodes is left out -/
theorem start_wrong8 : ¬StartLaw (fun me t n c f m => withCb (fun e => if e = .instr then none else (evMap.lookup e).map fun c => ⟨me, c, e⟩) (startTrace me t n c f m)) := start_wrong _ mf rfl (by decide +kernel)

theorem stop_wrong (p : M → M) (m : M) (h : view (p m) ≠ view (stopTrace m)) : ¬StopLaw p := fun L => h (by
  by_cases c : m.tool.name = some m.name
  · rw [(L m).1 c, (stopLaw_proven m).1 c]
  · rw [(L m).2 c, (stopLaw_proven m).2 c])
/-- The id stays taken -/
theorem stop_wrong1 : ¬StopLaw (fun m => clearTool m.id { m with on := false, thread := none }) := stop_wrong _ m0 (by decide +kernel)
/-- The tool of another debugger is freed -/
theorem stop_wrong2 : ¬StopLaw (fun m => freeTool m.id { m with on := false, thread := none }) := stop_wrong _ mx (by decide +kernel)
/-- The function is dropped -/
theorem stop_wrong3 : ¬StopLaw (fun m => { stopTrace m with func := none }) := stop_wrong _ m0 (by decide +kernel)
/-- The tracer stays on when the tool is another one -/
theorem stop_wrong4 : ¬StopLaw (fun m => if m.tool.name ≠ some m.name then m else stopTrace m) := stop_wrong _ mx (by decide +kernel)
/-- restart_events without a look at the name -/
theorem flag_wrong1 : ¬FlagLaw init disableEvent (fun m => { m with restarts := m.restarts + 1 }) := fun L => by
  have := congrArg view ((L mf).2.2.2 (by decide +kernel)); revert this; decide +kernel
/-- A new tracer is on -/
theorem flag_wrong2 : ¬FlagLaw (fun m => { init m with on := true }) disableEvent restart := fun L => by
  have := congrArg view (L m0).1; revert this; decide +kernel
/-- disable_current_event turns the tracer off -/
theorem flag_wrong3 : ¬FlagLaw init (fun m => { m with off := true, on := false }) restart := fun L => by
  have := congrArg view (L m0).2.1; revert this; decide +kernel
/-- PROFILER_ID, which is 2, in place of DEBUGGER_ID -/
theorem flag_wrong4 : ¬FlagLaw (fun m => { init m with id := 2 }) disableEvent restart := fun L => by
  have := congrArg view (L m0).1; revert this; decide +kernel
/-- Another name -/
theorem flag_wrong5 : ¬FlagLaw (fun m => { init m with name := cs "bdb" }) disableEvent restart := fun L => by
  have := congrArg view (L m0).1; revert this; decide +kernel

abbrev Wrap := Nat → Nat → Ev → Nat → (M → Except E Rv × M) → M → Except E Rv × M
def bad : E := ⟨"ValueError", []⟩
theorem wrap_other (p : Wrap) (L : WrapLaw p) (func) : p 3 2 .line 0 func m0 = (.ok .none, m0) := (L 3 2 .line 0 func m0).1 (by decide)
theorem wrap_bad (p : Wrap) (L : WrapLaw p) : ∃ fr, p 3 1 .line 0 (fun m => (.error bad, m)) m0 = (.error bad, { m0 with fr := fr, on := false, thread := none, off := false, mon := put 0 ⟨none, fun _ => none, fun _ => false, fun _ _ => false⟩ m0.mon }) ∧ fr 0 = { fs 0 with trace := none } := by
  obtain ⟨fr, a, b, _⟩ := ((L 3 1 .line 0 (fun m => (.error bad, m)) m0).2 rfl).1 _ _ rfl
  exact ⟨fr, a.trans (by rw [if_pos (show m0.tool.name = some m0.name from rfl)]; rfl), b⟩
/-- What is left of a result: the answer, the flag, whether the tracer is on, the trace function of the frame -/
def brief (r : Except E Rv × M) : Option Rv × Bool × Bool × Option Fn × Option T := (isOk r.1, r.2.off, r.2.on, (r.2.fr 0).trace, r.2.tool.name)
theorem wrap_bad' (p : Wrap) (L : WrapLaw p) : brief (p 3 1 .line 0 (fun m => (.error bad, m)) m0) = (none, false, false, none, none) := by
  obtain ⟨fr, a, b⟩ := wrap_bad p L; rw [a]; unfold brief isOk; dsimp only; rw [b]; rfl
theorem wrap_good (p : Wrap) (L : WrapLaw p) (ev : Ev) : (ev ≠ .throw ∧ ev ≠ .unwind ∧ ev ≠ .raise → isOk (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).1 = some .disable) ∧ (ev = .throw ∨ ev = .unwind ∨ ev = .raise → isOk (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).1 = some .none) ∧
    (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).2.off = false ∧ (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).2.tool.loc 7 .instr = true := by
  obtain ⟨loc, r, a, b, c, d, _⟩ := ((L 3 1 ev 0 (fun m => (.ok .none, m)) m0).2 rfl).2 _ _ _ rfl upf (by decide)
  rw [a]
  refine ⟨fun h => congrArg some (b ⟨rfl, h⟩), fun h => congrArg some (c (.inr h)), rfl, ?_⟩
  have q := loc_only (d ⟨rfl, rfl, _, rfl, rfl⟩ 7) (.set [0] 1 [2] (fun e => locals e || e == .instr) rfl rfl (by decide) (fun y hy => by cases List.mem_singleton.1 hy; decide) fun e => by cases e <;> decide)
  show (put 0 { m0.tool with loc := loc } m0.mon 0).loc 7 .instr = true; rw [put_at]; show loc 7 .instr = true; rw [q]; rfl
/-- The flag is taken back in another thread too -/
theorem wrap_wrong1 : ¬WrapLaw (fun n t ev f func m => let r := wrapper n t ev f func m; (r.1, { r.2 with off := false })) := fun L => by
  have := congrArg brief (wrap_other _ L fun m => (.ok .none, m)); revert this; decide +kernel
/-- The callback runs in every thread -/
theorem wrap_wrong2 : ¬WrapLaw (fun n _ ev f func m => wrapper n 1 ev f func m) := fun L => by
  have := congrArg brief (wrap_other _ L fun m => (.ok .none, m)); revert this; decide +kernel
/-- The exception of a callback is swallowed -/
theorem wrap_wrong3 : ¬WrapLaw (fun n t ev f func m => match wrapper n t ev f func m with | (.error _, g) => (.ok .none, g) | r => r) := fun L => by
  have := wrap_bad' _ L; revert this; decide +kernel
/-- The tracing goes on after an exception -/
theorem wrap_wrong4 : ¬WrapLaw (fun n t ev f func m => match func m with | (.error e, g) => (.error e, { g with off := false }) | _ => wrapper n t ev f func m) := fun L => by
  have := wrap_bad' _ L; revert this; decide +kernel
/-- The frame keeps its trace function after an exception -/
theorem wrap_wrong5 : ¬WrapLaw (fun n t ev f func m => match func m with | (.error e, g) => (.error e, { stopTrace g with off := false }) | _ => wrapper n t ev f func m) := fun L => by
  have := wrap_bad' _ L; revert this; decide +kernel
/-- DISABLE for raise too, which `sys.monitoring` refuses -/
theorem wrap_wrong6 : ¬WrapLaw (fun n t ev f func m => wrapper n t (if ev = .raise then .line else ev) f func m) := fun L => by
  have := (wrap_good _ L .raise).2.1 (.inr (.inr rfl)); revert this; decide +kernel
/-- The flag is used and stays -/
theorem wrap_wrong7 : ¬WrapLaw (fun n t ev f func m => let r := wrapper n t ev f func m; (r.1, { r.2 with off := m.off })) := fun L => by
  have := (wrap_good _ L .line).2.2.1; revert this; decide +kernel
/-- No new look at the frames after a callback -/
theorem wrap_wrong8 : ¬WrapLaw (fun _ t ev f func m => wrapper 0 t ev f func m) := fun L => by
  have := (wrap_good _ L .line).2.2.2; revert this; decide +kernel

/-- offset ≤ start -/
theorem line_wrong1 : ¬LineLaw (fun s o => getLineno s (o - 1)) := fun L => by have := L [(0, some 1)] [] 0 (by decide) (by simp); revert this; decide
/-- The line of the last entry -/
theorem line_wrong2 : ¬LineLaw (fun s _ => s.getLast?.bind (·.2)) := fun L => by have := L [(0, some 1)] [(4, some 2)] 2 (by decide) (by simp); revert this; decide
/-- The line of the first entry behind the offset -/
theorem line_wrong3 : ¬LineLaw (fun s o => (s.find? fun x => o < x.1).bind (·.2)) := fun L => by have := L [(0, some 1)] [(4, some 2)] 2 (by decide) (by simp); revert this; decide

/-- A trace function that writes down what it gets, and gives itself -/
def wA : World := fun g f s a m => (.ok (some g), { m with log := m.log ++ [(g.id, f, s, a)] })
def wN : World := fun g f s a m => (.ok none, { m with log := m.log ++ [(g.id, f, s, a)] })
abbrev Call := World → Cb → Nat → Nat → EvArg → M → Except E Rv × M
def told (r : Except E Rv × M) : Option Rv × List (Nat × Nat × String × TArg) := (isOk r.1, r.2.log)
theorem tells_one {f : Nat} {s : String} {a : TArg} {c : Prop} {r : Except E Rv × M} (t : Tells wA c f s a m0 r) (hc : c) (hf : (m0.fr f).trace = some ⟨5, true⟩) : told r = (some .none, [(5, f, s, a)]) := by
  rw [(t.1 _ hc hf rfl).1 _ _ rfl]; rfl
/-- A jump forward is told as a line -/
theorem event_wrong1 : ¬EventLaw (fun w c f k a m => match c, a with | .jump, .jump _ _ _ => tellIf w (m.fr f).lines f "line" .none m | _, _ => callback w c f k a m) := fun L => by
  have := congrArg told (((L wA 0 7 m0).2.2.2.2.2.1 0 2 []).1 (.inl (by decide))); revert this; decide +kernel
/-- A jump back to another line is told as a line, and the LINE event tells it again -/
theorem event_wrong2 : ¬EventLaw (fun w c f k a m => match c, a with | .jump, .jump i d _ => if d > i then (.ok .disable, m) else tellIf w (m.fr f).lines f "line" .none m | _, _ => callback w c f k a m) := fun L => by
  have := congrArg told (((L wA 0 7 m0).2.2.2.2.2.1 4 0 [(0, some 1), (4, some 2)]).1 (.inr (by decide))); revert this; decide +kernel
def tb0 : Tb := ⟨1, [0, 3]⟩
def tb1 : Tb := ⟨1, [0]⟩
/-- An exception inside the tracer is told -/
theorem event_wrong3 : ¬EventLaw (fun w c f k a m => match c, a with | .exc, .exc x => tellIf w true f "exception" (.triple x.cls x.id x.tb) m | _, _ => callback w c f k a m) := fun L => by
  have := congrArg told ((((L wA 0 7 m0).2.2.2.2.2.2 9 8).2 tb0).2 (.inl (by decide))); revert this; decide +kernel
/-- The third part is None -/
theorem event_wrong9 : ¬EventLaw (fun w c f k a m => match c, a with | .exc, .exc x => (match excCb w f x m with | (r, g) => (r, { g with log := g.log.map fun p => match p with | (a, b, s, .triple c x _) => (a, b, s, .triple c x none) | p => p })) | _, _ => callback w c f k a m) := fun L => by
  have := tells_one (((L wA 0 7 m0).2.2.2.2.2.2 9 8).2 tb1) (by decide) rfl; revert this; decide +kernel
/-- The exception alone, and not a triple -/
theorem event_wrong10 : ¬EventLaw (fun w c f k a m => match c, a with | .exc, .exc x => tellIf w true f "exception" (.val x.id) m | _, _ => callback w c f k a m) := fun L => by
  have := tells_one ((L wA 0 7 m0).2.2.2.2.2.2 9 8).1 trivial rfl; revert this; decide +kernel
/-- The exception where its class should be -/
theorem event_wrong11 : ¬EventLaw (fun w c f k a m => match c, a with | .exc, .exc x => excCb w f { x with cls := x.id } m | _, _ => callback w c f k a m) := fun L => by
  have := tells_one ((L wA 0 7 m0).2.2.2.2.2.2 9 8).1 trivial rfl; revert this; decide +kernel
/-- opcodes without a look at f_trace_opcodes -/
theorem event_wrong4 : ¬EventLaw (fun w c f k a m => if c = .opcode then tellIf w true f "opcode" .none m else callback w c f k a m) := fun L => by
  have := congrArg told ((L wA 0 7 m0).2.2.2.2.1.2 (.inl (by decide))); revert this; decide +kernel
/-- The value is lost for a return -/
theorem event_wrong5 : ¬EventLaw (fun w c f k a m => if c = .ret then callback w .unwind f k .none m else callback w c f k a m) := fun L => by
  have := tells_one ((L wA 0 7 m0).2.1 3) trivial rfl; revert this; decide +kernel
/-- None from the tracer's function takes the trace function away, as with sys.settrace -/
theorem event_wrong6 : ¬EventLaw (fun w c f k a m => match c, m.func with
    | .call, some g => (match w g f "call" .none m with | (.ok none, h) => (.ok .none, h.setFr f fun x => { x with trace := none }) | _ => callback w c f k a m) | _, _ => callback w c f k a m) := fun L => by
  have := congrArg (fun r => (r.2.fr 0).trace) (((L wN 0 7 m0).1 .none ⟨5, true⟩ rfl).2.1 _ rfl); revert this; decide +kernel
/-- An unwind as an exception -/
theorem event_wrong7 : ¬EventLaw (fun w c f k a m => if c = .unwind then tellIf w true f "exception" .none m else callback w c f k a m) := fun L => by
  have := tells_one (L wA 0 7 m0).2.2.1 trivial rfl; revert this; decide +kernel
/-- A frame without lines is told its lines -/
theorem event_wrong8 : ¬EventLaw (fun w c f k a m => if c = .line then tellIf w true f "line" .none m else callback w c f k a m) := fun L => by
  have := congrArg told ((L wA 0 7 { m0 with fr := fun x => { fs x with lines := false } }).2.2.2.1.2 (.inl (by decide))); revert this; decide +kernel

/-! ### The entries -/
def SwitchHere : Prop := FlagLaw init disableEvent restart ∧ StartLaw startTrace ∧ StopLaw stopTrace ∧ UpdateLaw update
theorem switchHere : SwitchHere := ⟨flagLaw_proven, startLaw_proven, stopLaw_proven, updateLaw_proven⟩
def EventsHere : Prop := WrapLaw wrapper ∧ EventLaw callback ∧ LineLaw getLineno ∧ FireLaw fire
theorem eventsHere : EventsHere := ⟨wrapLaw_proven, eventLaw_proven, lineLaw_proven, fireLaw_proven⟩
end PyLean.TextLibs.Bd.Tr
