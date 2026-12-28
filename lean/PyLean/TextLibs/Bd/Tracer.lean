import PyLean.TextLibs.Bd.Model

/-!
`_MonitoringTracer` (Lib/bdb.py:23-177): the tracer of `Bdb(backend='monitoring')`.

The state `M` has what the class reads and writes: the tool DEBUGGER_ID of `sys.monitoring`, the frames, and the fields of one tracer. Trace functions are arbitrary: they get the state and may change all of it, and may raise.
-/

namespace PyLean.TextLibs.Bd.Tr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- The events of `sys.monitoring` that the class names -/
inductive Ev | start | resume | throw | line | jump | ret | yield | unwind | raise | stop | instr
  deriving DecidableEq, Repr
/-- The callbacks, `EVENT_CALLBACK_MAP` (:24-36) -/
inductive Cb | call | line | jump | ret | unwind | exc | opcode
  deriving DecidableEq, Repr
def route : Ev → Cb
  | .start => .call | .resume => .call | .throw => .call | .line => .line | .jump => .jump | .ret => .ret | .yield => .ret | .unwind => .unwind | .raise => .exc | .stop => .exc | .instr => .opcode
/-- A set of events -/
abbrev Es := Ev → Bool
/-- `GLOBAL_EVENTS`, `LOCAL_EVENTS` (:38-39) -/
def globals : Es | .start | .resume | .throw | .unwind | .raise => true | _ => false
def locals : Es | .line | .jump | .ret | .yield | .stop => true | _ => false
def noEs : Es := fun _ => false
/-- A callable, by a number, and whether it is true -/
structure Fn where
  id : Nat
  truth : Bool := true
  deriving DecidableEq, Repr
/-- What the class reads and writes of a frame: f_trace, f_trace_lines, f_trace_opcodes, f_code (a number), f_back; `own`: `f_locals.get('self') is self` -/
structure Fr where
  trace : Option Fn := none
  lines : Bool := true
  ops : Bool := false
  code : Nat := 0
  back : Option Nat := none
  own : Bool := false
  deriving DecidableEq, Repr
/-- The third argument of a trace function: None, a returned value, `(type(exc), exc, exc.__traceback__)` -/
inductive TArg | none | val (v : Nat) | exc (x : Nat)
  deriving DecidableEq, Repr
/-- The state. `tool`: the name under which DEBUGGER_ID is in use; `cb`: the tracer whose callback is registered for an event; `glob`, `loc`: the events set, for all code and for each code object; `restarts`: how often restart_events was called. Then the fields of the tracer: `_tracefunc`, `_disable_current_event`, `_tracing_thread`, `_enabled`. `log` is for the trace functions, which may keep there what they have seen; the class has no such field. -/
structure M where
  fr : Nat → Fr
  tool : Option String := none
  cb : Ev → Option Nat := fun _ => none
  glob : Es := noEs
  loc : Nat → Es := fun _ => noEs
  restarts : Nat := 0
  func : Option Fn := none
  off : Bool := false
  thread : Option Nat := none
  on : Bool := false
  log : List (Nat × Nat × String × TArg) := []
/-- What a call of a trace function does: function, frame, event, argument -/
abbrev World := Fn → Nat → String → TArg → M → Except E (Option Fn) × M
/-- What a callback returns: None or `sys.monitoring.DISABLE` -/
inductive Rv | none | disable
  deriving DecidableEq, Repr
def M.setFr (m : M) (f : Nat) (g : Fr → Fr) : M := { m with fr := fun x => if x = f then g (m.fr f) else m.fr x }
def isTrue : Option Fn → Bool | some g => g.truth | none => false

/-! ### `sys.monitoring` for the tool DEBUGGER_ID (0) -/
def clearTool (m : M) : M := { m with cb := fun _ => none, glob := noEs, loc := fun _ => noEs }
def freeTool (m : M) : M := { clearTool m with tool := none }
def setLocal (k : Nat) (es : Es) (m : M) : Except E Unit × M :=
  if m.tool = none then (.error (err "ValueError" (cs "tool 0 is not in use")), m) else (.ok (), { m with loc := fun x => if x = k then es else m.loc x })

/-! ### The methods -/
abbrev ours : String := "bdbtracer"
/-- `__init__` (:40-46); the state of the interpreter is not touched. -/
def init (m : M) : M := { m with func := none, off := false, thread := none, on := false }
/-- The loop of `update_local_events` (:161-168) from the frame on; n is a bound for its passes. -/
def walk : Nat → Option Nat → M → M
  | n + 1, some f, m =>
    walk n (m.fr f).back (if (m.fr f).trace.isSome = true then { m with loc := fun x => if x = (m.fr f).code then (if (m.fr f).ops = true then fun e => locals e || e == .instr else locals) else m.loc x } else m)
  | _, _, m => m
/-- `update_local_events` (:156-168). `set_local_events` does not raise here, since the tool is in use. -/
def update (n : Nat) (frame : Option Nat) (m : M) : M := if m.tool ≠ some ours then m else walk n frame m
/-- `start_trace` (:48-67) of the tracer number me, in the thread t, called from the frame c. The frame of start_trace itself has no trace function. -/
def startTrace (me t n c : Nat) (f : Fn) (m : M) : Except E Unit × M :=
  let m := { m with func := some f, thread := some t }
  let go (m : M) : Except E Unit × M :=
    let m := { m with cb := fun _ => some me }
    let m := update n (some c) m
    let m := { m with glob := globals }
    (.ok (), { m with on := true })
  match m.tool with
  | none => go { m with tool := some ours }
  | some x => if x = ours then go (clearTool m) else (.error (err "ValueError" (cs "Another debugger is using the monitoring tool")), m)
/-- `stop_trace` (:69-76) -/
def stopTrace (m : M) : M :=
  let m := { m with on := false, thread := none }
  if m.tool ≠ some ours then m else freeTool (clearTool m)
/-- `disable_current_event` (:78-79), `restart_events` (:81-83) -/
def disableEvent (m : M) : M := { m with off := true }
def restart (m : M) : M := if m.tool = some ours then { m with restarts := m.restarts + 1 } else m
/-- The wrapper that `callback_wrapper` makes (:89-109), for the event ev in the frame f, in the thread t; func is the callback with its arguments. The wrapper's own frame has no trace function. -/
def wrapper (n t : Nat) (ev : Ev) (f : Nat) (func : M → Except E Rv × M) (m : M) : Except E Rv × M :=
  if m.thread ≠ some t then (.ok .none, m) else
  match func m with
  | (.ok v, m) =>
    let m := if m.on = true ∧ isTrue (m.fr f).trace = true then update n (some f) m else m
    (.ok (if m.off = true ∧ ¬(ev = .throw ∨ ev = .unwind ∨ ev = .raise) then .disable else v), { m with off := false })
  | (.error e, m) =>
    let m := stopTrace m
    let m := m.setFr f fun x => { x with trace := none }
    (.error e, { m with off := false })
/-- A trace function is called for its effect: `frame.f_trace(frame, ..)` as a statement -/
def tell (w : World) (g : Fn) (f : Nat) (s : String) (a : TArg) (m : M) : Except E Rv × M := match w g f s a m with
  | (.ok _, m) => (.ok .none, m)
  | (.error e, m) => (.error e, m)
def tellIf (w : World) (c : Bool) (f : Nat) (s : String) (a : TArg) (m : M) : Except E Rv × M := match (m.fr f).trace with
  | some g => if g.truth = true ∧ c = true then tell w g f s a m else (.ok .none, m)
  | none => (.ok .none, m)
/-- `call_callback` (:113-118); k is the code object of the event -/
def callCb (w : World) (f k : Nat) (m : M) : Except E Rv × M := match m.func with
  | none => (.error (err "TypeError" (cs "'NoneType' object is not callable")), m)
  | some g => match w g f "call" .none m with
    | (.error e, m) => (.error e, m)
    | (.ok none, m) => (.ok .none, m)
    | (.ok (some r), m) =>
      let m := m.setFr f fun x => { x with trace := some r }
      if m.on = true then match setLocal k locals m with
        | (.ok (), m) => (.ok .none, m)
        | (.error e, m) => (.error e, m)
      else (.ok .none, m)
/-- `_get_lineno` (:170-177); `starts` is what `dis.findlinestarts(code)` gives. -/
def lineno (offset : Int) : List (Int × Option Int) → Option Int → Option Int
  | [], last => last
  | (s, l) :: r, last => if offset < s then last else lineno offset r l
def getLineno (starts : List (Int × Option Int)) (offset : Int) : Option Int := lineno offset starts none
/-- `jump_callback` (:132-140) -/
def jumpCb (w : World) (starts : List (Int × Option Int)) (f : Nat) (inst dest : Int) (m : M) : Except E Rv × M :=
  if dest > inst then (.ok .disable, m) else
  if getLineno starts inst ≠ getLineno starts dest then (.ok .disable, m) else
  tellIf w (m.fr f).lines f "line" .none m
/-- `while tb: if ... is self: return` (:145-149) -/
def ownIn (m : M) : List Nat → Bool
  | [] => false
  | x :: r => if (m.fr x).own = true then true else ownIn m r
/-- `exception_callback` (:142-150); tb are the frames of the traceback, none: `__traceback__` is None. -/
def excCb (w : World) (f x : Nat) (tb : Option (List Nat)) (m : M) : Except E Rv × M := match (m.fr f).trace with
  | none => (.ok .none, m)
  | some g => if g.truth = false then (.ok .none, m) else
    if (match tb with | some l => ownIn m l | none => false) = true then (.ok .none, m) else tell w g f "exception" (.exc x) m
/-- The arguments of an event after the code object -/
inductive EvArg | none | val (v : Nat) | jump (inst dest : Int) (starts : List (Int × Option Int)) | exc (x : Nat) (tb : Option (List Nat))
/-- The callback for an event with its arguments. The other pairs do not occur. -/
def callback (w : World) (ev : Ev) (f k : Nat) (a : EvArg) (m : M) : Except E Rv × M := match route ev, a with
  | .call, _ => callCb w f k m
  | .ret, .val v => tellIf w true f "return" (.val v) m
  | .unwind, _ => tellIf w true f "return" .none m
  | .line, _ => tellIf w (m.fr f).lines f "line" .none m
  | .jump, .jump i d s => jumpCb w s f i d m
  | .exc, .exc x tb => excCb w f x tb m
  | .opcode, _ => tellIf w (m.fr f).ops f "opcode" .none m
  | _, _ => (.ok .none, m)
/-- An event in the thread t, as the interpreter gives it to what start_trace has registered -/
def fire (w : World) (n t : Nat) (ev : Ev) (f k : Nat) (a : EvArg) (m : M) : Except E Rv × M := wrapper n t ev f (callback w ev f k a) m

/-! ### The laws -/
/-- l are the frame c, its caller, and so on to the oldest. -/
inductive Up (fr : Nat → Fr) : Nat → List Nat → Prop
  | top {c} : (fr c).back = none → Up fr c [c]
  | step {c p l} : (fr c).back = some p → Up fr p l → Up fr c (c :: l)
/-- The local events of the code object k after a look at the frames l. When frames of l with a trace function run k, the oldest of them decides: line, jump, return, yield and StopIteration, and the opcodes too when it has f_trace_opcodes. When there is none, they are the old ones. -/
inductive LocOf (fr : Nat → Fr) (l : List Nat) (old : Es) (k : Nat) : Es → Prop
  | set (a : List Nat) (x : Nat) (b : List Nat) (new : Es) : l = a ++ x :: b → (fr x).code = k → (fr x).trace ≠ none → (∀ y ∈ b, (fr y).code = k → (fr y).trace = none) →
      (∀ e, new e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ (fr x).ops = true)) → LocOf fr l old k new
  | keep : (∀ y ∈ l, (fr y).code = k → (fr y).trace = none) → LocOf fr l old k old
/-- update_local_events: nothing when the tool is not the one of a bdb tracer; else the local events, by the frames from this one on, and nothing else. -/
def UpdateLaw (p : Nat → Option Nat → M → M) : Prop := ∀ (m : M) (c : Nat) (l : List Nat) (n : Nat), Up m.fr c l → l.length ≤ n →
  (m.tool ≠ some "bdbtracer" → p n (some c) m = m) ∧ (m.tool = some "bdbtracer" → ∃ loc, p n (some c) m = { m with loc := loc } ∧ ∀ k, LocOf m.fr l (m.loc k) k (loc k))
/-- start_trace. When another tool has DEBUGGER_ID: ValueError; the function and the thread are set all the same. Else, whether the id is free or a bdb tracer has it (this one or another, whose callbacks and events all go): the id is taken, this tracer has the callback for each of the eleven events, the global events are start, resume, throw, unwind and raise, the local ones are set for the code of the frames that have a trace function, and the tracer is on. No frame changes. -/
def StartLaw (p : Nat → Nat → Nat → Nat → Fn → M → Except E Unit × M) : Prop := ∀ (me t n c : Nat) (f : Fn) (m : M) (l : List Nat), Up m.fr c l → l.length ≤ n →
  (∀ x, m.tool = some x → x ≠ "bdbtracer" → p me t n c f m = (.error ⟨"ValueError", [.s (cs "Another debugger is using the monitoring tool")]⟩, { m with func := some f, thread := some t })) ∧
  (m.tool = none ∨ m.tool = some "bdbtracer" → ∃ loc glob, p me t n c f m = (.ok (), ⟨m.fr, some "bdbtracer", fun _ => some me, glob, loc, m.restarts, some f, m.off, some t, true, m.log⟩) ∧
    (∀ e, glob e = true ↔ e = .start ∨ e = .resume ∨ e = .throw ∨ e = .unwind ∨ e = .raise) ∧ ∀ k, LocOf m.fr l (if m.tool = none then m.loc k else fun _ => false) k (loc k))
/-- stop_trace: the tracer is off and has no thread; it keeps its function. When a bdb tracer has the id, this one or another, the id is free, with no callback and no event. When not, `sys.monitoring` is left alone. -/
def StopLaw (p : M → M) : Prop := ∀ m : M,
  (m.tool = some "bdbtracer" → p m = ⟨m.fr, none, fun _ => none, fun _ => false, fun _ _ => false, m.restarts, m.func, m.off, none, false, m.log⟩) ∧ (m.tool ≠ some "bdbtracer" → p m = { m with on := false, thread := none })
/-- A new tracer: no function, no thread, not on, no event to disable. disable_current_event sets one flag. restart_events calls that of `sys.monitoring` when a bdb tracer has the id, and else nothing. -/
def FlagLaw (i d r : M → M) : Prop := ∀ m : M,
  i m = ⟨m.fr, m.tool, m.cb, m.glob, m.loc, m.restarts, none, false, none, false, m.log⟩ ∧ d m = { m with off := true } ∧
  (m.tool = some "bdbtracer" → r m = { m with restarts := m.restarts + 1 }) ∧ (m.tool ≠ some "bdbtracer" → r m = m)
/-- The wrapper, for any callback.
In another thread than the one of start_trace: None, and the callback is not called; nothing changes, the flag of disable_current_event neither.
The callback raises: that exception goes on; the tracer is off and has no thread; the frame has no trace function; if a bdb tracer has the id, it is free, with no callback and no event, and if not, `sys.monitoring` is as the callback left it; the flag is off.
Else: when the tracer is on and the frame has a true trace function after the callback, the local events are set anew by the frames from this one on; the answer is DISABLE when the flag was set, except for throw, unwind and raise, which cannot be disabled, and else what the callback gave; the flag is off. -/
def WrapLaw (p : Nat → Nat → Ev → Nat → (M → Except E Rv × M) → M → Except E Rv × M) : Prop := ∀ (n t : Nat) (ev : Ev) (f : Nat) (func : M → Except E Rv × M) (m : M),
  (m.thread ≠ some t → p n t ev f func m = (.ok .none, m)) ∧
  (m.thread = some t → (∀ e g, func m = (.error e, g) → ∃ fr, p n t ev f func m = (.error e, if g.tool = some "bdbtracer" then ⟨fr, none, fun _ => none, fun _ => false, fun _ _ => false, g.restarts, g.func, false, none, false, g.log⟩
        else { g with fr := fr, on := false, thread := none, off := false }) ∧ fr f = { g.fr f with trace := none } ∧ ∀ y, y ≠ f → fr y = g.fr y) ∧
    ∀ v g l, func m = (.ok v, g) → Up g.fr f l → l.length ≤ n → ∃ loc r, p n t ev f func m = (.ok r, { g with loc := loc, off := false }) ∧
      (g.off = true ∧ ev ≠ .throw ∧ ev ≠ .unwind ∧ ev ≠ .raise → r = .disable) ∧ (g.off = false ∨ ev = .throw ∨ ev = .unwind ∨ ev = .raise → r = v) ∧
      (g.on = true ∧ g.tool = some "bdbtracer" ∧ (∃ h, (g.fr f).trace = some h ∧ h.truth = true) → ∀ k, LocOf g.fr l (g.loc k) k (loc k)) ∧
      (g.on = false ∨ g.tool ≠ some "bdbtracer" ∨ (∀ h, (g.fr f).trace = some h → h.truth = false) → loc = g.loc))
/-- One call of the frame's trace function with this event and argument, when c and there is a true one: what it does is all that is done, its exception goes on, and its result is not used. Else nothing. -/
def Tells (w : World) (c : Prop) (f : Nat) (s : String) (a : TArg) (m : M) (r : Except E Rv × M) : Prop :=
  (∀ g, c → (m.fr f).trace = some g → g.truth = true → (∀ v h, w g f s a m = (.ok v, h) → r = (.ok .none, h)) ∧ ∀ e h, w g f s a m = (.error e, h) → r = (.error e, h)) ∧
  (¬c ∨ (∀ g, (m.fr f).trace = some g → g.truth = false) → r = (.ok .none, m))
/-- The line of an offset: the one of the last entry before the first that starts behind it; None when there is no such entry -/
def LineLaw (p : List (Int × Option Int) → Int → Option Int) : Prop := ∀ (a b : List (Int × Option Int)) (o : Int), (∀ x ∈ a, x.1 ≤ o) → (∀ x, b.head? = some x → o < x.1) → p (a ++ b) o = (a.getLast?).bind (·.2)
/-- Which event tells what, for any trace functions, which may change the state.
start, resume, throw: the tracer's function is called with 'call' and None. When it gives None, that is all. When it gives a function, true or not, this becomes the frame's trace function, and when the tracer is on, the code gets the local events, without the opcodes; the tool can be gone by then: ValueError.
return, yield: 'return' with the value. unwind: 'return' with None. line: 'line', when the frame has f_trace_lines. opcode: 'opcode', when it has f_trace_opcodes.
jump: a jump forward, or to another line, is disabled at its place and nothing is told; a jump back on the same line is a 'line', as above.
raise, StopIteration: 'exception' with the exception, but not when the traceback goes through a method of this tracer. -/
def EventLaw (p : World → Ev → Nat → Nat → EvArg → M → Except E Rv × M) : Prop := ∀ (w : World) (f k : Nat) (m : M),
  (∀ ev, ev = .start ∨ ev = .resume ∨ ev = .throw → ∀ a g, m.func = some g →
    (∀ e h, w g f "call" .none m = (.error e, h) → p w ev f k a m = (.error e, h)) ∧ (∀ h, w g f "call" .none m = (.ok none, h) → p w ev f k a m = (.ok .none, h)) ∧
    ∀ r h, w g f "call" .none m = (.ok (some r), h) → ∃ fr, fr f = { h.fr f with trace := some r } ∧ (∀ y, y ≠ f → fr y = h.fr y) ∧
      (h.on = false → p w ev f k a m = (.ok .none, { h with fr := fr })) ∧ (h.on = true → h.tool = none → p w ev f k a m = (.error ⟨"ValueError", [.s (cs "tool 0 is not in use")]⟩, { h with fr := fr })) ∧
      (h.on = true → h.tool ≠ none → ∃ loc, p w ev f k a m = (.ok .none, { h with fr := fr, loc := loc }) ∧ (∀ x, x ≠ k → loc x = h.loc x) ∧ ∀ e, loc k e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop)) ∧
  (∀ v, Tells w True f "return" (.val v) m (p w .ret f k (.val v) m) ∧ Tells w True f "return" (.val v) m (p w .yield f k (.val v) m)) ∧ Tells w True f "return" .none m (p w .unwind f k .none m) ∧
  Tells w ((m.fr f).lines = true) f "line" .none m (p w .line f k .none m) ∧ Tells w ((m.fr f).ops = true) f "opcode" .none m (p w .instr f k .none m) ∧
  (∀ i d s, (i < d ∨ getLineno s i ≠ getLineno s d → p w .jump f k (.jump i d s) m = (.ok .disable, m)) ∧ (d ≤ i → getLineno s i = getLineno s d → Tells w ((m.fr f).lines = true) f "line" .none m (p w .jump f k (.jump i d s) m))) ∧
  ∀ ev, ev = .raise ∨ ev = .stop → ∀ x, Tells w True f "exception" (.exc x) m (p w ev f k (.exc x none) m) ∧ ∀ l, Tells w (∀ y ∈ l, (m.fr y).own = false) f "exception" (.exc x) m (p w ev f k (.exc x (some l)) m)

/-! ### Proofs -/
theorem full (e : Ev) : (locals e || e == .instr) = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ True) := by cases e <;> decide
theorem part (e : Ev) : locals e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ False) := by cases e <;> decide
theorem walk_ok {fr : Nat → Fr} {c : Nat} {l : List Nat} (u : Up fr c l) : ∀ (n : Nat) (m : M), m.fr = fr → l.length ≤ n → ∃ loc, walk n (some c) m = { m with loc := loc } ∧ ∀ k, LocOf fr l (m.loc k) k (loc k) := by
  -- one frame
  have one : ∀ (c : Nat) (m : M), m.fr = fr → ∃ g, (if (m.fr c).trace.isSome = true then { m with loc := fun x => if x = (m.fr c).code then (if (m.fr c).ops = true then fun e => locals e || e == .instr else locals) else m.loc x } else m) = { m with loc := g } ∧
      ∀ k, ((fr c).code = k ∧ (fr c).trace ≠ none ∧ (∀ e, g k e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ (fr c).ops = true))) ∨ (((fr c).code = k → (fr c).trace = none) ∧ g k = m.loc k) := by
    intro c m hm
    rw [hm]
    cases ht : (fr c).trace with
    | none => exact ⟨m.loc, by simp [← hm], fun k => .inr ⟨fun _ => rfl, rfl⟩⟩
    | some x =>
      refine ⟨_, by rw [← hm]; exact if_pos rfl, fun k => ?_⟩
      by_cases hk : (fr c).code = k
      · refine .inl ⟨hk, by simp, fun e => ?_⟩
        rw [hm, if_pos hk.symm]
        cases (fr c).ops
        · rw [if_neg (by decide)]; simpa using part e
        · rw [if_pos rfl]; simpa using full e
      · exact .inr ⟨fun h => absurd h hk, if_neg fun h => hk (by rw [hm] at h; exact h.symm)⟩
  induction u with
  | @top c hb =>
    intro n m hm hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨g, g1, g2⟩ := one c m hm
    refine ⟨g, ?_, fun k => ?_⟩
    · unfold walk; rw [g1, show (m.fr c).back = none by rw [hm]; exact hb]; cases n <;> rfl
    · rcases g2 k with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
      · exact .set [] c [] _ rfl a1 a2 (fun _ h => by cases h) a3
      · rw [a2]; exact .keep fun y hy => by cases List.mem_singleton.1 hy; exact a1
  | @step c p l hb _ ih =>
    intro n m hm hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨g, g1, g2⟩ := one c m hm
    obtain ⟨loc, i1, i2⟩ := ih n { m with loc := g } hm (by simp at hn; omega)
    refine ⟨loc, ?_, fun k => ?_⟩
    · unfold walk; rw [g1, show (m.fr c).back = some p by rw [hm]; exact hb, i1]
    · have := i2 k
      generalize loc k = q at this ⊢
      cases this with
      | set a x b new e1 e2 e3 e4 e5 => exact .set (c :: a) x b _ (by rw [e1]; rfl) e2 e3 e4 e5
      | keep h =>
        show LocOf fr _ _ k (g k)
        rcases g2 k with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
        · exact .set [] c l _ rfl a1 a2 h a3
        · rw [a2]; exact .keep fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact a1; exact h y hy
theorem updateLaw_proven : UpdateLaw update := by
  intro m c l n u hn
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  unfold update; rw [if_neg fun c => c h]
  exact walk_ok u n m rfl hn
theorem startLaw_proven : StartLaw startTrace := by
  intro me t n c f m l u hn
  have G : ∀ e, globals e = true ↔ e = .start ∨ e = .resume ∨ e = .throw ∨ e = .unwind ∨ e = .raise := fun e => by cases e <;> decide
  refine ⟨fun x h1 h2 => ?_, fun h => ?_⟩
  · unfold startTrace; dsimp only; rw [h1]; exact if_neg h2
  · obtain ⟨fr, tool, cb, glob, loc0, restarts, func, off, thread, on, log⟩ := m
    have key : ∀ m0 : M, m0.fr = fr → m0.tool = some ours → ∃ loc, update n (some c) m0 = { m0 with loc := loc } ∧ ∀ k, LocOf fr l (m0.loc k) k (loc k) := fun m0 h1 h2 => by
      subst h1; exact (updateLaw_proven m0 c l n u hn).2 h2
    dsimp only at h ⊢
    rcases h with rfl | rfl
    · obtain ⟨loc, e1, e2⟩ := key ⟨fr, some ours, fun _ => some me, glob, loc0, restarts, some f, off, some t, on, log⟩ rfl rfl
      refine ⟨loc, globals, ?_, G, fun k => by rw [if_pos rfl]; exact e2 k⟩
      unfold startTrace; dsimp only; rw [e1]
    · obtain ⟨loc, e1, e2⟩ := key ⟨fr, some ours, fun _ => some me, noEs, fun _ => noEs, restarts, some f, off, some t, on, log⟩ rfl rfl
      refine ⟨loc, globals, ?_, G, fun k => by rw [if_neg (by decide)]; exact e2 k⟩
      unfold startTrace; dsimp only; rw [if_pos rfl]; unfold clearTool; dsimp only; rw [e1]
theorem stopLaw_proven : StopLaw stopTrace := by
  intro m
  refine ⟨fun h => ?_, fun h => if_pos h⟩
  unfold stopTrace; dsimp only; rw [if_neg fun c => c h]; rfl
theorem flagLaw_proven : FlagLaw init disableEvent restart := fun _ => ⟨rfl, rfl, fun h => if_pos h, fun h => if_neg h⟩
theorem wrapLaw_proven : WrapLaw wrapper := by
  intro n t ev f func m
  refine ⟨fun h => if_pos h, fun h => ⟨fun e g hg => ?_, fun v g l hg u hn => ?_⟩⟩
  · refine ⟨((stopTrace g).setFr f fun x => { x with trace := none }).fr, ?_, ?_, fun y hy => ?_⟩
    · unfold wrapper; rw [if_neg (by simpa using h), hg]; dsimp only
      by_cases c : g.tool = some "bdbtracer"
      · rw [if_pos c, (stopLaw_proven g).1 c]; rfl
      · rw [if_neg c, (stopLaw_proven g).2 c]; rfl
    · show (if f = f then _ else _) = _; rw [if_pos rfl]
      by_cases c : g.tool = some "bdbtracer"
      · rw [(stopLaw_proven g).1 c]
      · rw [(stopLaw_proven g).2 c]
    · show (if y = f then _ else _) = _; rw [if_neg hy]
      by_cases c : g.tool = some "bdbtracer"
      · rw [(stopLaw_proven g).1 c]
      · rw [(stopLaw_proven g).2 c]
  · have U : ∃ loc, (if g.on = true ∧ isTrue (g.fr f).trace = true then update n (some f) g else g) = { g with loc := loc } ∧
        (g.on = true ∧ g.tool = some "bdbtracer" ∧ (∃ h, (g.fr f).trace = some h ∧ h.truth = true) → ∀ k, LocOf g.fr l (g.loc k) k (loc k)) ∧
        (g.on = false ∨ g.tool ≠ some "bdbtracer" ∨ (∀ h, (g.fr f).trace = some h → h.truth = false) → loc = g.loc) := by
      by_cases c : g.on = true ∧ isTrue (g.fr f).trace = true
      · rw [if_pos c]
        by_cases d : g.tool = some "bdbtracer"
        · obtain ⟨loc, e1, e2⟩ := (updateLaw_proven g f l n u hn).2 d
          refine ⟨loc, e1, fun _ => e2, fun x => ?_⟩
          rcases x with x | x | x
          · rw [c.1] at x; cases x
          · exact absurd d x
          · have c2 := c.2; cases ht : (g.fr f).trace with
            | none => rw [ht] at c2; cases c2
            | some q => rw [ht] at c2; have := x q ht; rw [show q.truth = true from c2] at this; cases this
        · exact ⟨g.loc, (updateLaw_proven g f l n u hn).1 d, fun x => absurd x.2.1 d, fun _ => rfl⟩
      · rw [if_neg c]
        exact ⟨g.loc, rfl, fun ⟨x1, _, q, x2, x3⟩ => absurd ⟨x1, by rw [x2]; exact x3⟩ c, fun _ => rfl⟩
    obtain ⟨loc, e1, e2, e3⟩ := U
    refine ⟨loc, if g.off = true ∧ ¬(ev = .throw ∨ ev = .unwind ∨ ev = .raise) then .disable else v, ?_, fun ⟨a, b, c, d⟩ => if_pos ⟨a, by simp [b, c, d]⟩, fun a => if_neg fun ⟨b, c⟩ => ?_, e2, e3⟩
    · unfold wrapper; rw [if_neg (by simpa using h), hg]; dsimp only; rw [e1]
    · rcases a with a | a
      · rw [b] at a; cases a
      · exact c a
theorem tellIf_tells (w : World) (c : Bool) (f : Nat) (s : String) (a : TArg) (m : M) : Tells w (c = true) f s a m (tellIf w c f s a m) := by
  refine ⟨fun g hc hg ht => ?_, fun h => ?_⟩
  · have : tellIf w c f s a m = tell w g f s a m := by unfold tellIf; rw [hg]; exact if_pos ⟨ht, hc⟩
    rw [this]; exact ⟨fun v h e => by unfold tell; rw [e], fun x h e => by unfold tell; rw [e]⟩
  · unfold tellIf
    cases hg : (m.fr f).trace with
    | none => rfl
    | some g => exact if_neg fun ⟨x, y⟩ => by rcases h with h | h; exact h y; rw [h g hg] at x; cases x
theorem lineLaw_proven : LineLaw getLineno := by
  have key : ∀ (a b : List (Int × Option Int)) (o : Int) (last : Option Int), (∀ x ∈ a, x.1 ≤ o) → (∀ x, b.head? = some x → o < x.1) → lineno o (a ++ b) last = match a.getLast? with | some x => x.2 | none => last := by
    intro a; induction a with
    | nil =>
      intro b o last _ hb
      cases b with
      | nil => rfl
      | cons x r => obtain ⟨s, q⟩ := x; exact if_pos (hb (s, q) rfl)
    | cons x r ih =>
      intro b o last ha hb
      obtain ⟨s, q⟩ := x
      have : lineno o ((s, q) :: (r ++ b)) last = lineno o (r ++ b) q := if_neg (by have := ha (s, q) (.head _); dsimp only at this; omega)
      rw [List.cons_append, this, ih b o q (fun x h => ha x (.tail _ h)) hb, List.getLast?_cons]
      cases r.getLast? <;> rfl
  intro a b o ha hb
  unfold getLineno; rw [key a b o none ha hb]
  cases a.getLast? <;> rfl
theorem ownIn_iff (m : M) : ∀ l : List Nat, ownIn m l = false ↔ ∀ y ∈ l, (m.fr y).own = false
  | [] => ⟨fun _ _ h => (by cases h), fun _ => rfl⟩
  | x :: r => by
    unfold ownIn
    cases hx : (m.fr x).own with
    | true => simp [hx]
    | false => simp [hx, ownIn_iff m r]
theorem eventLaw_proven : EventLaw callback := by
  intro w f k m
  have T : ∀ s a, Tells w True f s a m (tellIf w true f s a m) := fun s a => by have := tellIf_tells w true f s a m; simpa [Tells] using this
  refine ⟨fun ev hev a g hg => ?_, fun v => ⟨T _ _, T _ _⟩, T _ _, tellIf_tells .., tellIf_tells .., fun i d s => ⟨fun h => ?_, fun h1 h2 => ?_⟩, fun ev hev x => ?_⟩
  · have : callback w ev f k a m = callCb w f k m := by rcases hev with rfl | rfl | rfl <;> rfl
    rw [this]; unfold callCb; rw [hg]; dsimp only
    refine ⟨fun e h q => by rw [q], fun h q => by rw [q], fun r h q => ?_⟩
    rw [q]; dsimp only
    refine ⟨(h.setFr f fun x => { x with trace := some r }).fr, if_pos rfl, fun y hy => if_neg hy, fun o => ?_, fun o t => ?_, fun o t => ?_⟩
    · exact if_neg (by show ¬h.on = true; rw [o]; decide)
    · refine (if_pos o).trans ?_; unfold setLocal; rw [if_pos (show (h.setFr f fun x => { x with trace := some r }).tool = none from t)]; rfl
    · refine ⟨_, (if_pos o).trans (by unfold setLocal; rw [if_neg (show ¬(h.setFr f fun x => { x with trace := some r }).tool = none from t)]; rfl), fun x hx => if_neg hx, fun e => ?_⟩
      show (if k = k then locals else _) e = true ↔ _
      rw [if_pos rfl]; cases e <;> decide
  · show jumpCb w s f i d m = _
    unfold jumpCb
    by_cases c : d > i
    · rw [if_pos c]
    · rw [if_neg c, if_pos (h.resolve_left fun x => c x)]
  · show Tells w _ f _ _ m (jumpCb w s f i d m)
    unfold jumpCb; rw [if_neg (by omega), if_neg (by simpa using h2)]
    exact tellIf_tells ..
  · have C : ∀ tb, callback w ev f k (.exc x tb) m = excCb w f x tb m := fun tb => by rcases hev with rfl | rfl <;> rfl
    have K : ∀ tb (c : Prop), (c ↔ (match tb with | some l => ownIn m l | none => false) = false) → Tells w c f "exception" (.exc x) m (excCb w f x tb m) := fun tb c hc => by
      unfold excCb
      refine ⟨fun g h1 hg ht => ?_, fun h => ?_⟩
      · rw [hg]; dsimp only; rw [if_neg (by rw [ht]; decide), if_neg (by rw [hc.1 h1]; decide)]
        exact ⟨fun v h e => by unfold tell; rw [e], fun x h e => by unfold tell; rw [e]⟩
      · cases hg : (m.fr f).trace with
        | none => rfl
        | some g =>
          dsimp only
          cases ht : g.truth with
          | false => exact if_pos rfl
          | true =>
            rw [if_neg (by decide)]
            refine if_pos ?_
            rcases h with h | h
            · cases q : (match tb with | some l => ownIn m l | none => false) with
              | true => rfl
              | false => exact absurd (hc.2 q) h
            · rw [h g hg] at ht; cases ht
    exact ⟨by rw [C]; exact K none True (by simp), fun l => by rw [C]; exact K (some l) _ (ownIn_iff m l).symm⟩
end PyLean.TextLibs.Bd.Tr
