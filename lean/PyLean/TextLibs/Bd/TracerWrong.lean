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
def m0 : M := { fr := fs, tool := some ours, cb := fun _ => some 4, loc := fun _ e => e == .line, off := true, thread := some 1, on := true, func := some ⟨5, true⟩ }
def evs : List Ev := [.start, .resume, .throw, .line, .jump, .ret, .yield, .unwind, .raise, .stop, .instr]
/-- What of a state is looked at -/
structure View where
  tool : Option String
  cb : List (Option Nat)
  glob : List Ev
  loc : List (List Ev)
  nums : List Nat
  traces : List (Option Fn)
  func : Option Fn
  thread : Option Nat
  off : Bool
  on : Bool
  deriving DecidableEq
def view (m : M) : View :=
  ⟨m.tool, evs.map m.cb, evs.filter m.glob, [7, 8, 9].map fun k => evs.filter (m.loc k), [m.restarts, m.log.length], [0, 1, 2, 3].map fun x => (m.fr x).trace, m.func, m.thread, m.off, m.on⟩
def isOk {α : Type} : Except E α → Option α | .ok v => some v | .error _ => none

theorem upd_wrong (p : Nat → Option Nat → M → M) (m : M) (hm : m.fr = fs) (h : view (p 3 (some 0) m) ≠ view (update 3 (some 0) m)) : ¬UpdateLaw p := fun L => h (by
  have a := L m 0 _ 3 (by rw [hm]; exact upf) (by decide); have b := updateLaw_proven m 0 _ 3 (by rw [hm]; exact upf) (by decide)
  by_cases c : m.tool = some "bdbtracer"
  · obtain ⟨x, x1, x2⟩ := a.2 c; obtain ⟨y, y1, y2⟩ := b.2 c
    have : x = y := by funext k; exact loc_only (x2 k) (y2 k)
    rw [x1, y1, this]
  · rw [a.1 c, b.1 c])
/-- The youngest frame decides -/
theorem update_wrong1 : ¬UpdateLaw (fun n f m => update n f (update 1 f m) |> fun g => { g with loc := (update 1 f m).loc }) := upd_wrong _ m0 rfl (by decide +kernel)
/-- Never the opcodes -/
theorem update_wrong2 : ¬UpdateLaw (fun n f m => let g := update n f m; { g with loc := fun k e => g.loc k e && e != .instr }) := upd_wrong _ m0 rfl (by decide +kernel)
/-- Without a look at the name of the tool -/
theorem update_wrong3 : ¬UpdateLaw walk := upd_wrong _ { m0 with tool := some "other" } rfl (by decide +kernel)
/-- Code without a trace function loses its events -/
theorem update_wrong4 : ¬UpdateLaw (fun n f m => update n f { m with loc := fun _ => noEs }) := upd_wrong _ m0 rfl (by decide +kernel)

abbrev Start := Nat → Nat → Nat → Nat → Fn → M → Except E Unit × M
theorem start_wrong (p : Start) (m : M) (hm : m.fr = fs) (h : view (p 6 2 3 0 ⟨5, true⟩ m).2 ≠ view (startTrace 6 2 3 0 ⟨5, true⟩ m).2) : ¬StartLaw p := fun L => h (by
  have a := L 6 2 3 0 ⟨5, true⟩ m _ (by rw [hm]; exact upf) (by decide); have b := startLaw_proven 6 2 3 0 ⟨5, true⟩ m _ (by rw [hm]; exact upf) (by decide)
  have go : m.tool = none ∨ m.tool = some "bdbtracer" → view (p 6 2 3 0 ⟨5, true⟩ m).2 = view (startTrace 6 2 3 0 ⟨5, true⟩ m).2 := fun c => by
    obtain ⟨x, g, x1, x3, x2⟩ := a.2 c; obtain ⟨y, g', y1, y3, y2⟩ := b.2 c
    have e1 : x = y := by funext k; exact loc_only (x2 k) (y2 k)
    have e2 : g = g' := by funext e; have := (x3 e).trans (y3 e).symm; cases h : g e <;> cases h' : g' e <;> simp_all
    rw [x1, y1, e1, e2]
  cases c : m.tool with
  | none => exact go (.inl c)
  | some x =>
    by_cases d : x = "bdbtracer"
    · exact go (.inr (by rw [c, d]))
    · rw [a.1 x c d, b.1 x c d])
/-- The id is taken from another tool -/
theorem start_wrong1 : ¬StartLaw (fun me t n c f m => startTrace me t n c f { m with tool := none }) := start_wrong _ { m0 with tool := some "other" } rfl (by decide +kernel)
/-- The ValueError before the fields are set -/
theorem start_wrong2 : ¬StartLaw (fun me t n c f m => if m.tool = some "other" then (.error (err "ValueError" []), m) else startTrace me t n c f m) := start_wrong _ { m0 with tool := some "other" } rfl (by decide +kernel)
/-- Without clear_tool_id for a tool that is a bdb tracer's -/
theorem start_wrong3 : ¬StartLaw (fun me t n c f m => startTrace me t n c f { m with tool := none }) := start_wrong _ m0 rfl (by decide +kernel)
/-- Without update_local_events: the frames that run get no events -/
theorem start_wrong4 : ¬StartLaw (fun me t _ c f m => startTrace me t 0 c f m) := start_wrong _ m0 rfl (by decide +kernel)
/-- StopIteration as a global event -/
theorem start_wrong5 : ¬StartLaw (fun me t n c f m => let r := startTrace me t n c f m; (r.1, { r.2 with glob := fun e => globals e || e == .stop })) := start_wrong _ m0 rfl (by decide +kernel)

theorem stop_wrong (p : M → M) (m : M) (h : view (p m) ≠ view (stopTrace m)) : ¬StopLaw p := fun L => h (by
  by_cases c : m.tool = some "bdbtracer"
  · rw [(L m).1 c, (stopLaw_proven m).1 c]
  · rw [(L m).2 c, (stopLaw_proven m).2 c])
/-- The id stays taken -/
theorem stop_wrong1 : ¬StopLaw (fun m => { stopTrace m with tool := m.tool }) := stop_wrong _ m0 (by decide +kernel)
/-- The tool of another debugger is freed -/
theorem stop_wrong2 : ¬StopLaw (fun m => freeTool { m with on := false, thread := none }) := stop_wrong _ { m0 with tool := some "other" } (by decide +kernel)
/-- The function is dropped -/
theorem stop_wrong3 : ¬StopLaw (fun m => { stopTrace m with func := none }) := stop_wrong _ m0 (by decide +kernel)
/-- The tracer stays on when the tool is another one -/
theorem stop_wrong4 : ¬StopLaw (fun m => if m.tool ≠ some ours then m else stopTrace m) := stop_wrong _ { m0 with tool := some "other" } (by decide +kernel)
/-- restart_events without a look at the name -/
theorem flag_wrong1 : ¬FlagLaw init disableEvent (fun m => { m with restarts := m.restarts + 1 }) := fun L => by
  have := congrArg view ((L { m0 with tool := none }).2.2.2 (by decide)); revert this; decide +kernel
/-- A new tracer is on -/
theorem flag_wrong2 : ¬FlagLaw (fun m => { init m with on := true }) disableEvent restart := fun L => by
  have := congrArg view (L m0).1; revert this; decide +kernel
/-- disable_current_event turns the tracer off -/
theorem flag_wrong3 : ¬FlagLaw init (fun m => { m with off := true, on := false }) restart := fun L => by
  have := congrArg view (L m0).2.1; revert this; decide +kernel

abbrev Wrap := Nat → Nat → Ev → Nat → (M → Except E Rv × M) → M → Except E Rv × M
def bad : E := ⟨"ValueError", []⟩
theorem wrap_other (p : Wrap) (L : WrapLaw p) (func) : p 3 2 .line 0 func m0 = (.ok .none, m0) := (L 3 2 .line 0 func m0).1 (by decide)
theorem wrap_bad (p : Wrap) (L : WrapLaw p) : ∃ fr, p 3 1 .line 0 (fun m => (.error bad, m)) m0 = (.error bad, ⟨fr, none, fun _ => none, fun _ => false, fun _ _ => false, 0, some ⟨5, true⟩, false, none, false, []⟩) ∧ fr 0 = { fs 0 with trace := none } := by
  obtain ⟨fr, a, b, _⟩ := ((L 3 1 .line 0 (fun m => (.error bad, m)) m0).2 rfl).1 _ _ rfl
  exact ⟨fr, a.trans (by rw [if_pos (show m0.tool = some "bdbtracer" from rfl)]; rfl), b⟩
/-- What is left of a result: the answer, the flag, whether the tracer is on, the trace function of the frame -/
def brief (r : Except E Rv × M) : Option Rv × Bool × Bool × Option Fn × Option String := (isOk r.1, r.2.off, r.2.on, (r.2.fr 0).trace, r.2.tool)
theorem wrap_bad' (p : Wrap) (L : WrapLaw p) : brief (p 3 1 .line 0 (fun m => (.error bad, m)) m0) = (none, false, false, none, none) := by
  obtain ⟨fr, a, b⟩ := wrap_bad p L; rw [a]; unfold brief isOk; dsimp only; rw [b]
theorem wrap_good (p : Wrap) (L : WrapLaw p) (ev : Ev) : (ev ≠ .throw ∧ ev ≠ .unwind ∧ ev ≠ .raise → isOk (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).1 = some .disable) ∧ (ev = .throw ∨ ev = .unwind ∨ ev = .raise → isOk (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).1 = some .none) ∧
    (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).2.off = false ∧ (p 3 1 ev 0 (fun m => (.ok .none, m)) m0).2.loc 7 .instr = true := by
  obtain ⟨loc, r, a, b, c, d, _⟩ := ((L 3 1 ev 0 (fun m => (.ok .none, m)) m0).2 rfl).2 _ _ _ rfl upf (by decide)
  rw [a]
  refine ⟨fun h => congrArg some (b ⟨rfl, h⟩), fun h => congrArg some (c (.inr h)), rfl, ?_⟩
  have q := loc_only (d ⟨rfl, rfl, _, rfl, rfl⟩ 7) (.set [0] 1 [2] (fun e => locals e || e == .instr) rfl rfl (by decide) (fun y hy => by cases List.mem_singleton.1 hy; decide) fun e => by cases e <;> decide)
  show loc 7 .instr = true; rw [q]; rfl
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
abbrev Call := World → Ev → Nat → Nat → EvArg → M → Except E Rv × M
def told (r : Except E Rv × M) : Option Rv × List (Nat × Nat × String × TArg) := (isOk r.1, r.2.log)
theorem tells_one {f : Nat} {s : String} {a : TArg} {c : Prop} {r : Except E Rv × M} (t : Tells wA c f s a m0 r) (hc : c) (hf : (m0.fr f).trace = some ⟨5, true⟩) : told r = (some .none, [(5, f, s, a)]) := by
  rw [(t.1 _ hc hf rfl).1 _ _ rfl]; rfl
/-- A jump forward is told as a line -/
theorem event_wrong1 : ¬EventLaw (fun w ev f k a m => match ev, a with | .jump, .jump _ _ _ => tellIf w (m.fr f).lines f "line" .none m | _, _ => callback w ev f k a m) := fun L => by
  have := congrArg told (((L wA 0 7 m0).2.2.2.2.2.1 0 2 []).1 (.inl (by decide))); revert this; decide +kernel
/-- A jump back to another line is told as a line, and the LINE event tells it again -/
theorem event_wrong2 : ¬EventLaw (fun w ev f k a m => match ev, a with | .jump, .jump i d _ => if d > i then (.ok .disable, m) else tellIf w (m.fr f).lines f "line" .none m | _, _ => callback w ev f k a m) := fun L => by
  have := congrArg told (((L wA 0 7 m0).2.2.2.2.2.1 4 0 [(0, some 1), (4, some 2)]).1 (.inr (by decide))); revert this; decide +kernel
/-- An exception inside the tracer is told -/
theorem event_wrong3 : ¬EventLaw (fun w ev f k a m => match ev, a with | .raise, .exc x _ => excCb w f x none m | _, _ => callback w ev f k a m) := fun L => by
  have := congrArg told ((((L wA 0 7 m0).2.2.2.2.2.2 .raise (.inl rfl) 9).2 [0, 3]).2 (.inl (by decide))); revert this; decide +kernel
/-- opcodes without a look at f_trace_opcodes -/
theorem event_wrong4 : ¬EventLaw (fun w ev f k a m => if ev = .instr then tellIf w true f "opcode" .none m else callback w ev f k a m) := fun L => by
  have := congrArg told ((L wA 0 7 m0).2.2.2.2.1.2 (.inl (by decide))); revert this; decide +kernel
/-- The value is lost for a yield -/
theorem event_wrong5 : ¬EventLaw (fun w ev f k a m => if ev = .yield then callback w .unwind f k .none m else callback w ev f k a m) := fun L => by
  have := tells_one ((L wA 0 7 m0).2.1 3).2 trivial rfl; revert this; decide +kernel
/-- None from the tracer's function takes the trace function away, as with sys.settrace -/
theorem event_wrong6 : ¬EventLaw (fun w ev f k a m => match route ev, m.func with
    | .call, some g => (match w g f "call" .none m with | (.ok none, h) => (.ok .none, h.setFr f fun x => { x with trace := none }) | _ => callback w ev f k a m) | _, _ => callback w ev f k a m) := fun L => by
  have := congrArg (fun r => (r.2.fr 0).trace) (((L wN 0 7 m0).1 .start (.inl rfl) .none ⟨5, true⟩ rfl).2.1 _ rfl); revert this; decide +kernel
/-- An unwind as an exception -/
theorem event_wrong7 : ¬EventLaw (fun w ev f k a m => if ev = .unwind then tellIf w true f "exception" .none m else callback w ev f k a m) := fun L => by
  have := tells_one (L wA 0 7 m0).2.2.1 trivial rfl; revert this; decide +kernel
/-- A frame without lines is told its lines -/
theorem event_wrong8 : ¬EventLaw (fun w ev f k a m => if ev = .line then tellIf w true f "line" .none m else callback w ev f k a m) := fun L => by
  have := congrArg told ((L wA 0 7 { m0 with fr := fun x => { fs x with lines := false } }).2.2.2.1.2 (.inl (by decide))); revert this; decide +kernel

/-! ### The entries -/
def SwitchHere : Prop := FlagLaw init disableEvent restart ∧ StartLaw startTrace ∧ StopLaw stopTrace ∧ UpdateLaw update
theorem switchHere : SwitchHere := ⟨flagLaw_proven, startLaw_proven, stopLaw_proven, updateLaw_proven⟩
def EventsHere : Prop := WrapLaw wrapper ∧ EventLaw callback ∧ LineLaw getLineno
theorem eventsHere : EventsHere := ⟨wrapLaw_proven, eventLaw_proven, lineLaw_proven⟩
end PyLean.TextLibs.Bd.Tr
