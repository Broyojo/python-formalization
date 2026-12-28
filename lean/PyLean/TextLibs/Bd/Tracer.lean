import PyLean.TextLibs.Bd.Model

/-!
`_MonitoringTracer` (Lib/bdb.py:23-177): the tracer of `Bdb(backend='monitoring')`.

The state `M` has what the class reads and writes: the tools of `sys.monitoring`, the frames, and the fields of one tracer. Trace functions are arbitrary: they get the state and may change all of it, and may raise.
-/

namespace PyLean.TextLibs.Bd.Tr

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Bd

/-- The events of `sys.monitoring` that the class names -/
inductive Ev | start | resume | throw | line | jump | ret | yield | unwind | raise | stop | instr
  deriving DecidableEq, Repr
/-- The callbacks, `EVENT_CALLBACK_MAP` (:24-36) -/
inductive Cb | call | line | jump | ret | unwind | exc | opcode
  deriving DecidableEq, Repr
/-- `EVENT_CALLBACK_MAP`, in its order -/
def evMap : List (Ev × Cb) := [(.start, .call), (.resume, .call), (.throw, .call), (.line, .line), (.jump, .jump), (.ret, .ret), (.yield, .ret), (.unwind, .unwind), (.raise, .exc), (.stop, .exc), (.instr, .opcode)]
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
/-- A traceback object, by a number, with the frames of its entries, the outermost first -/
structure Tb where
  id : Nat
  frames : List Nat
  deriving DecidableEq, Repr
/-- An exception: the object and its class, by numbers, and its `__traceback__` at this moment -/
structure Exn where
  id : Nat
  cls : Nat
  tb : Option Tb
  deriving DecidableEq, Repr
/-- The third argument of a trace function: None, a returned value, a triple: a class, an exception, a traceback or None -/
inductive TArg | none | val (v : Nat) | triple (cls : Nat) (exc : Nat) (tb : Option Tb)
  deriving DecidableEq, Repr
/-- What `register_callback` is given: the wrapper that the tracer number `who` has made of its method `func` for the event `ev` -/
structure Reg where
  who : Nat
  func : Cb
  ev : Ev
  deriving DecidableEq, Repr
/-- What `sys.monitoring` has for one tool id: the name under which it is in use, the callbacks, the events set for all code and for each code object -/
structure Tool where
  name : Option T := none
  cb : Ev → Option Reg := fun _ => none
  glob : Es := noEs
  loc : Nat → Es := fun _ => noEs
/-- The state. `mon`: the tools of `sys.monitoring` by their ids; `restarts`: how often restart_events was called. Then the six fields of the tracer: `_tool_id`, `_name`, `_tracefunc`, `_disable_current_event`, `_tracing_thread`, `_enabled`. `log` is for the trace functions, which may keep there what they have seen; the class has no such field. -/
structure M where
  fr : Nat → Fr
  mon : Nat → Tool := fun _ => {}
  restarts : Nat := 0
  id : Nat
  name : T
  func : Option Fn := none
  off : Bool := false
  thread : Option Nat := none
  on : Bool := false
  log : List (Nat × Nat × String × TArg) := []
/-- The tools, with t for the id i -/
def put (i : Nat) (t : Tool) (mon : Nat → Tool) : Nat → Tool := fun x => if x = i then t else mon x
/-- The tool that has the id of this tracer -/
abbrev M.tool (m : M) : Tool := m.mon m.id
/-- What a call of a trace function does: function, frame, event, argument -/
abbrev World := Fn → Nat → String → TArg → M → Except E (Option Fn) × M
/-- What a callback returns: None or `sys.monitoring.DISABLE` -/
inductive Rv | none | disable
  deriving DecidableEq, Repr
def M.setFr (m : M) (f : Nat) (g : Fr → Fr) : M := { m with fr := fun x => if x = f then g (m.fr f) else m.fr x }
def isTrue : Option Fn → Bool | some g => g.truth | none => false

/-! ### `sys.monitoring`: the functions are given an id -/
def DEBUGGER_ID : Nat := 0
def useTool (i : Nat) (name : T) (m : M) : M := { m with mon := put i { m.mon i with name := some name } m.mon }
/-- `clear_tool_id`: the name stays. -/
def clearTool (i : Nat) (m : M) : M := { m with mon := put i { name := (m.mon i).name } m.mon }
def freeTool (i : Nat) (m : M) : M := { m with mon := put i {} m.mon }
def register (i : Nat) (ev : Ev) (r : Reg) (m : M) : M := { m with mon := put i { m.mon i with cb := fun e => if e = ev then some r else (m.mon i).cb e } m.mon }
def setEvents (i : Nat) (es : Es) (m : M) : M := { m with mon := put i { m.mon i with glob := es } m.mon }
def setLocal (i k : Nat) (es : Es) (m : M) : Except E Unit × M :=
  if (m.mon i).name = none then (.error (err "ValueError" (cs "tool " ++ num i ++ cs " is not in use")), m)
  else (.ok (), { m with mon := put i { m.mon i with loc := fun x => if x = k then es else (m.mon i).loc x } m.mon })

/-! ### The methods -/
/-- `__init__` (:40-46), on an object with any fields; the state of the interpreter is not touched. -/
def init (m : M) : M := { m with id := DEBUGGER_ID, name := cs "bdbtracer", func := none, off := false, thread := none, on := false }
/-- The loop of `update_local_events` (:161-168) from the frame on; n is a bound for its passes. `set_local_events` does not raise here, since the tool is in use. -/
def walk : Nat → Option Nat → M → M
  | n + 1, some f, m =>
    walk n (m.fr f).back (if (m.fr f).trace.isSome = true then (setLocal m.id (m.fr f).code (if (m.fr f).ops = true then fun e => locals e || e == .instr else locals) m).2 else m)
  | _, _, m => m
/-- `update_local_events(frame=None)` (:156-168); back is `sys._getframe().f_back`, the frame that calls it. -/
def update (n : Nat) (back : Option Nat) (frame : Option Nat) (m : M) : M :=
  if m.tool.name ≠ some m.name then m else
  let frame := match frame with | none => back | some f => some f
  walk n frame m
/-- `start_trace` (:48-67) of the tracer number me, in the thread t, called from the frame c. It calls update_local_events without a frame; its own frame has no trace function, so that the walk is told to begin at c. -/
def startTrace (me t n c : Nat) (f : Fn) (m : M) : Except E Unit × M :=
  let m := { m with func := some f, thread := some t }
  let go (m : M) : Except E Unit × M :=
    let m := evMap.foldl (fun m p => register m.id p.1 ⟨me, p.2, p.1⟩ m) m
    let m := update n (some c) none m
    let m := setEvents m.id globals m
    (.ok (), { m with on := true })
  match m.tool.name with
  | none => go (useTool m.id m.name m)
  | some x => if x = m.name then go (clearTool m.id m) else (.error (err "ValueError" (cs "Another debugger is using the monitoring tool")), m)
/-- `stop_trace` (:69-76) -/
def stopTrace (m : M) : M :=
  let m := { m with on := false, thread := none }
  if m.tool.name ≠ some m.name then m else freeTool m.id (clearTool m.id m)
/-- `disable_current_event` (:78-79), `restart_events` (:81-83) -/
def disableEvent (m : M) : M := { m with off := true }
def restart (m : M) : M := if m.tool.name = some m.name then { m with restarts := m.restarts + 1 } else m
/-- The wrapper that `callback_wrapper` makes (:89-109), for the event ev in the frame f, in the thread t; func is the callback with its arguments. The call of update_local_events has no frame; the wrapper's own frame has no trace function, and the one before it is f. -/
def wrapper (n t : Nat) (ev : Ev) (f : Nat) (func : M → Except E Rv × M) (m : M) : Except E Rv × M :=
  if m.thread ≠ some t then (.ok .none, m) else
  match func m with
  | (.ok v, m) =>
    let m := if m.on = true ∧ isTrue (m.fr f).trace = true then update n (some f) none m else m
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
      if m.on = true then match setLocal m.id k locals m with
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
/-- `exception_callback` (:142-150) -/
def excCb (w : World) (f : Nat) (x : Exn) (m : M) : Except E Rv × M := match (m.fr f).trace with
  | none => (.ok .none, m)
  | some g => if g.truth = false then (.ok .none, m) else
    if (match x.tb with | some t => ownIn m t.frames | none => false) = true then (.ok .none, m) else tell w g f "exception" (.triple x.cls x.id x.tb) m
/-- The arguments of an event after the code object -/
inductive EvArg | none | val (v : Nat) | jump (inst dest : Int) (starts : List (Int × Option Int)) | exc (x : Exn)
/-- A callback with the arguments of an event. The other pairs do not occur. -/
def callback (w : World) (c : Cb) (f k : Nat) (a : EvArg) (m : M) : Except E Rv × M := match c, a with
  | .call, _ => callCb w f k m
  | .ret, .val v => tellIf w true f "return" (.val v) m
  | .unwind, _ => tellIf w true f "return" .none m
  | .line, _ => tellIf w (m.fr f).lines f "line" .none m
  | .jump, .jump i d s => jumpCb w s f i d m
  | .exc, .exc x => excCb w f x m
  | .opcode, _ => tellIf w (m.fr f).ops f "opcode" .none m
  | _, _ => (.ok .none, m)
/-- An event in the thread t, as the interpreter gives it to what is registered for the tracer's id: the wrapper, for its event, with its callback -/
def fire (w : World) (n t : Nat) (ev : Ev) (f k : Nat) (a : EvArg) (m : M) : Except E Rv × M := match m.tool.cb ev with
  | some r => wrapper n t r.ev f (callback w r.func f k a) m
  | none => (.ok .none, m)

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
/-- update_local_events, with a frame, or without one, when it is the frame that calls: nothing when the tool is not the one of a bdb tracer; else the local events of the tracer's id, by the frames from this one on, and nothing else. -/
def UpdateLaw (p : Nat → Option Nat → Option Nat → M → M) : Prop := ∀ (m : M) (c : Nat) (l : List Nat) (n : Nat), Up m.fr c l → l.length ≤ n → ∀ back frame, frame = some c ∨ frame = none ∧ back = some c →
  (m.tool.name ≠ some m.name → p n back frame m = m) ∧ (m.tool.name = some m.name → ∃ loc, p n back frame m = { m with mon := put m.id { m.tool with loc := loc } m.mon } ∧ ∀ k, LocOf m.fr l (m.tool.loc k) k (loc k))
/-- For each event the wrapper that the tracer me has made of the callback for this event -/
def Routed (me : Nat) (cb : Ev → Option Reg) : Prop :=
  cb .start = some ⟨me, .call, .start⟩ ∧ cb .resume = some ⟨me, .call, .resume⟩ ∧ cb .throw = some ⟨me, .call, .throw⟩ ∧ cb .line = some ⟨me, .line, .line⟩ ∧ cb .jump = some ⟨me, .jump, .jump⟩ ∧ cb .ret = some ⟨me, .ret, .ret⟩ ∧
  cb .yield = some ⟨me, .ret, .yield⟩ ∧ cb .unwind = some ⟨me, .unwind, .unwind⟩ ∧ cb .raise = some ⟨me, .exc, .raise⟩ ∧ cb .stop = some ⟨me, .exc, .stop⟩ ∧ cb .instr = some ⟨me, .opcode, .instr⟩
/-- start_trace. When another tool has the id: ValueError; the function and the thread are set all the same. Else, whether the id is free or a bdb tracer has it (this one or another, whose callbacks and events all go): the id is taken under the tracer's name, each of the eleven events has its own callback of this tracer, the global events are start, resume, throw, unwind and raise, the local ones are set for the code of the frames that have a trace function, and the tracer is on. No frame and no other id changes. -/
def StartLaw (p : Nat → Nat → Nat → Nat → Fn → M → Except E Unit × M) : Prop := ∀ (me t n c : Nat) (f : Fn) (m : M) (l : List Nat), Up m.fr c l → l.length ≤ n →
  (∀ x, m.tool.name = some x → x ≠ m.name → p me t n c f m = (.error ⟨"ValueError", [.s (cs "Another debugger is using the monitoring tool")]⟩, { m with func := some f, thread := some t })) ∧
  (m.tool.name = none ∨ m.tool.name = some m.name → ∃ cb loc glob, p me t n c f m = (.ok (), { m with mon := put m.id ⟨some m.name, cb, glob, loc⟩ m.mon, func := some f, thread := some t, on := true }) ∧ Routed me cb ∧
    (∀ e, glob e = true ↔ e = .start ∨ e = .resume ∨ e = .throw ∨ e = .unwind ∨ e = .raise) ∧ ∀ k, LocOf m.fr l (if m.tool.name = none then m.tool.loc k else fun _ => false) k (loc k))
/-- stop_trace: the tracer is off and has no thread; it keeps its function. When a bdb tracer has the id, this one or another, the id is free, with no callback and no event. When not, `sys.monitoring` is left alone. -/
def StopLaw (p : M → M) : Prop := ∀ m : M,
  (m.tool.name = some m.name → p m = { m with mon := put m.id ⟨none, fun _ => none, fun _ => false, fun _ _ => false⟩ m.mon, thread := none, on := false }) ∧ (m.tool.name ≠ some m.name → p m = { m with on := false, thread := none })
/-- A new tracer: the tool id 0, which is DEBUGGER_ID, the name 'bdbtracer', no function, no event to disable, no thread, not on. disable_current_event sets one flag. restart_events calls that of `sys.monitoring` when a bdb tracer has the id, and else nothing. -/
def FlagLaw (i d r : M → M) : Prop := ∀ m : M,
  i m = ⟨m.fr, m.mon, m.restarts, 0, cs "bdbtracer", none, false, none, false, m.log⟩ ∧ d m = { m with off := true } ∧
  (m.tool.name = some m.name → r m = { m with restarts := m.restarts + 1 }) ∧ (m.tool.name ≠ some m.name → r m = m)
/-- The wrapper, for any callback.
In another thread than the one of start_trace: None, and the callback is not called; nothing changes, the flag of disable_current_event neither.
The callback raises: that exception goes on; the tracer is off and has no thread; the frame has no trace function; if a bdb tracer has the id, it is free, with no callback and no event, and if not, `sys.monitoring` is as the callback left it; the flag is off.
Else: when the tracer is on and the frame has a true trace function after the callback, the local events are set anew by the frames from this one on; the answer is DISABLE when the flag was set, except for throw, unwind and raise, which cannot be disabled, and else what the callback gave; the flag is off. -/
def WrapLaw (p : Nat → Nat → Ev → Nat → (M → Except E Rv × M) → M → Except E Rv × M) : Prop := ∀ (n t : Nat) (ev : Ev) (f : Nat) (func : M → Except E Rv × M) (m : M),
  (m.thread ≠ some t → p n t ev f func m = (.ok .none, m)) ∧
  (m.thread = some t → (∀ e g, func m = (.error e, g) → ∃ fr, p n t ev f func m = (.error e, { g with fr := fr, on := false, thread := none, off := false, mon := if g.tool.name = some g.name then put g.id ⟨none, fun _ => none, fun _ => false, fun _ _ => false⟩ g.mon else g.mon }) ∧ fr f = { g.fr f with trace := none } ∧ ∀ y, y ≠ f → fr y = g.fr y) ∧
    ∀ v g l, func m = (.ok v, g) → Up g.fr f l → l.length ≤ n → ∃ loc r, p n t ev f func m = (.ok r, { g with mon := put g.id { g.tool with loc := loc } g.mon, off := false }) ∧
      (g.off = true ∧ ev ≠ .throw ∧ ev ≠ .unwind ∧ ev ≠ .raise → r = .disable) ∧ (g.off = false ∨ ev = .throw ∨ ev = .unwind ∨ ev = .raise → r = v) ∧
      (g.on = true ∧ g.tool.name = some g.name ∧ (∃ h, (g.fr f).trace = some h ∧ h.truth = true) → ∀ k, LocOf g.fr l (g.tool.loc k) k (loc k)) ∧
      (g.on = false ∨ g.tool.name ≠ some g.name ∨ (∀ h, (g.fr f).trace = some h → h.truth = false) → loc = g.tool.loc))
/-- One call of the frame's trace function with this event and argument, when c and there is a true one: what it does is all that is done, its exception goes on, and its result is not used. Else nothing. -/
def Tells (w : World) (c : Prop) (f : Nat) (s : String) (a : TArg) (m : M) (r : Except E Rv × M) : Prop :=
  (∀ g, c → (m.fr f).trace = some g → g.truth = true → (∀ v h, w g f s a m = (.ok v, h) → r = (.ok .none, h)) ∧ ∀ e h, w g f s a m = (.error e, h) → r = (.error e, h)) ∧
  (¬c ∨ (∀ g, (m.fr f).trace = some g → g.truth = false) → r = (.ok .none, m))
/-- The line of an offset: the one of the last entry before the first that starts behind it; None when there is no such entry -/
def LineLaw (p : List (Int × Option Int) → Int → Option Int) : Prop := ∀ (a b : List (Int × Option Int)) (o : Int), (∀ x ∈ a, x.1 ≤ o) → (∀ x, b.head? = some x → o < x.1) → p (a ++ b) o = (a.getLast?).bind (·.2)
/-- What each callback tells, for any trace functions, which may change the state. Which event has which callback is said by Routed.
call: the tracer's function is called with 'call' and None. When it gives None, that is all. When it gives a function, true or not, this becomes the frame's trace function, and when the tracer is on, the code gets the local events of the tracer's id, without the opcodes; the tool can be gone by then: ValueError.
return: 'return' with the value. unwind: 'return' with None. line: 'line', when the frame has f_trace_lines. opcode: 'opcode', when it has f_trace_opcodes.
jump: a jump forward, or to another line, is disabled at its place and nothing is told; a jump back on the same line is a 'line', as above.
exception: 'exception' with the class of the exception, the exception and its traceback, or None for that, as it is then; but nothing when the traceback has a frame whose `self` is this tracer. -/
def EventLaw (p : World → Cb → Nat → Nat → EvArg → M → Except E Rv × M) : Prop := ∀ (w : World) (f k : Nat) (m : M),
  (∀ a g, m.func = some g →
    (∀ e h, w g f "call" .none m = (.error e, h) → p w .call f k a m = (.error e, h)) ∧ (∀ h, w g f "call" .none m = (.ok none, h) → p w .call f k a m = (.ok .none, h)) ∧
    ∀ r h, w g f "call" .none m = (.ok (some r), h) → ∃ fr, fr f = { h.fr f with trace := some r } ∧ (∀ y, y ≠ f → fr y = h.fr y) ∧
      (h.on = false → p w .call f k a m = (.ok .none, { h with fr := fr })) ∧ (h.on = true → h.tool.name = none → p w .call f k a m = (.error ⟨"ValueError", [.s (cs "tool " ++ num h.id ++ cs " is not in use")]⟩, { h with fr := fr })) ∧
      (h.on = true → h.tool.name ≠ none → ∃ loc, p w .call f k a m = (.ok .none, { h with fr := fr, mon := put h.id { h.tool with loc := loc } h.mon }) ∧ (∀ x, x ≠ k → loc x = h.tool.loc x) ∧ ∀ e, loc k e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop)) ∧
  (∀ v, Tells w True f "return" (.val v) m (p w .ret f k (.val v) m)) ∧ Tells w True f "return" .none m (p w .unwind f k .none m) ∧
  Tells w ((m.fr f).lines = true) f "line" .none m (p w .line f k .none m) ∧ Tells w ((m.fr f).ops = true) f "opcode" .none m (p w .opcode f k .none m) ∧
  (∀ i d s, (i < d ∨ getLineno s i ≠ getLineno s d → p w .jump f k (.jump i d s) m = (.ok .disable, m)) ∧ (d ≤ i → getLineno s i = getLineno s d → Tells w ((m.fr f).lines = true) f "line" .none m (p w .jump f k (.jump i d s) m))) ∧
  ∀ x cls, Tells w True f "exception" (.triple cls x none) m (p w .exc f k (.exc ⟨x, cls, none⟩) m) ∧ ∀ t : Tb, Tells w (∀ y ∈ t.frames, (m.fr y).own = false) f "exception" (.triple cls x (some t)) m (p w .exc f k (.exc ⟨x, cls, some t⟩) m)
/-- An event in any thread, for the tracer me after start_trace: the wrapper of this event runs the callback of this event. -/
def FireLaw (p : World → Nat → Nat → Ev → Nat → Nat → EvArg → M → Except E Rv × M) : Prop := ∀ w n t f k a m me, Routed me m.tool.cb → ∀ ev,
  p w n t ev f k a m = wrapper n t ev f (callback w (match ev with | .start | .resume | .throw => .call | .line => .line | .jump => .jump | .ret | .yield => .ret | .unwind => .unwind | .raise | .stop => .exc | .instr => .opcode) f k a) m

/-! ### Proofs -/
theorem full (e : Ev) : (locals e || e == .instr) = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ True) := by cases e <;> decide
theorem part (e : Ev) : locals e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ False) := by cases e <;> decide
theorem put_at (i : Nat) (a : Tool) (mon : Nat → Tool) : put i a mon i = a := if_pos rfl
theorem put_put (i : Nat) (a b : Tool) (mon : Nat → Tool) : put i a (put i b mon) = put i a mon := by
  funext x; unfold put; by_cases h : x = i <;> simp [h]
theorem put_self (i : Nat) (mon : Nat → Tool) : put i (mon i) mon = mon := by
  funext x; unfold put; by_cases h : x = i <;> simp [h]
theorem put_loc (m : M) : ({ m with mon := put m.id { m.tool with loc := m.tool.loc } m.mon } : M) = m := by
  show ({ m with mon := put m.id (m.mon m.id) m.mon } : M) = m; rw [put_self]
theorem walk_ok {fr : Nat → Fr} {c : Nat} {l : List Nat} (u : Up fr c l) : ∀ (n : Nat) (m : M), m.fr = fr → m.tool.name ≠ none → l.length ≤ n → ∃ loc, walk n (some c) m = { m with mon := put m.id { m.tool with loc := loc } m.mon } ∧ ∀ k, LocOf fr l (m.tool.loc k) k (loc k) := by
  -- one frame
  have one : ∀ (c : Nat) (m : M), m.fr = fr → m.tool.name ≠ none → ∃ g, (if (m.fr c).trace.isSome = true then (setLocal m.id (m.fr c).code (if (m.fr c).ops = true then fun e => locals e || e == .instr else locals) m).2 else m) = { m with mon := put m.id { m.tool with loc := g } m.mon } ∧
      ∀ k, ((fr c).code = k ∧ (fr c).trace ≠ none ∧ (∀ e, g k e = true ↔ e = .line ∨ e = .jump ∨ e = .ret ∨ e = .yield ∨ e = .stop ∨ (e = .instr ∧ (fr c).ops = true))) ∨ (((fr c).code = k → (fr c).trace = none) ∧ g k = m.tool.loc k) := by
    intro c m hm hu
    have hf : m.fr c = fr c := by rw [hm]
    rw [hf]
    cases ht : (fr c).trace with
    | none => exact ⟨m.tool.loc, by rw [put_loc]; exact if_neg (by decide), fun k => .inr ⟨fun _ => rfl, rfl⟩⟩
    | some x =>
      refine ⟨_, (if_pos rfl).trans (by unfold setLocal; rw [if_neg hu]), fun k => ?_⟩
      by_cases hk : (fr c).code = k
      · refine .inl ⟨hk, by simp, fun e => ?_⟩
        rw [if_pos hk.symm]
        cases (fr c).ops
        · rw [if_neg (by decide)]; simpa using part e
        · rw [if_pos rfl]; simpa using full e
      · exact .inr ⟨fun h => absurd h hk, if_neg fun h => hk h.symm⟩
  induction u with
  | @top c hb =>
    intro n m hm hu hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨g, g1, g2⟩ := one c m hm hu
    refine ⟨g, ?_, fun k => ?_⟩
    · unfold walk; rw [g1, show (m.fr c).back = none by rw [hm]; exact hb]; cases n <;> rfl
    · rcases g2 k with ⟨a1, a2, a3⟩ | ⟨a1, a2⟩
      · exact .set [] c [] _ rfl a1 a2 (fun _ h => by cases h) a3
      · rw [a2]; exact .keep fun y hy => by cases List.mem_singleton.1 hy; exact a1
  | @step c p l hb _ ih =>
    intro n m hm hu hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    obtain ⟨g, g1, g2⟩ := one c m hm hu
    have T : ({ m with mon := put m.id { m.tool with loc := g } m.mon } : M).tool = { m.tool with loc := g } := put_at ..
    obtain ⟨loc, i1, i2⟩ := ih n { m with mon := put m.id { m.tool with loc := g } m.mon } hm (by rw [T]; exact hu) (by simp at hn; omega)
    rw [T] at i1 i2
    refine ⟨loc, ?_, fun k => ?_⟩
    · unfold walk; rw [g1, show (m.fr c).back = some p by rw [hm]; exact hb, i1]; dsimp only; rw [put_put]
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
  intro m c l n u hn back frame hf
  refine ⟨fun h => if_pos h, fun h => ?_⟩
  unfold update; rw [if_neg fun c => c h]
  have := walk_ok u n m rfl (by rw [h]; exact fun h => nomatch h) hn
  rcases hf with rfl | ⟨rfl, rfl⟩ <;> exact this
/-- The loop over the map -/
theorem reg_ok (me : Nat) (m : M) : ∃ cb, evMap.foldl (fun m p => register m.id p.1 ⟨me, p.2, p.1⟩ m) m = { m with mon := put m.id { m.tool with cb := cb } m.mon } ∧ Routed me cb := by
  have go : ∀ (l : List (Ev × Cb)) (m : M), l.foldl (fun m p => register m.id p.1 ⟨me, p.2, p.1⟩ m) m = { m with mon := put m.id { m.tool with cb := l.foldl (fun g p e => if e = p.1 then some ⟨me, p.2, p.1⟩ else g e) m.tool.cb } m.mon } := by
    intro l; induction l with
    | nil => intro m; show m = _; exact (by show m = ({ m with mon := put m.id (m.mon m.id) m.mon } : M); rw [put_self])
    | cons p l ih =>
      intro m
      rw [List.foldl_cons, ih]
      unfold register M.tool; dsimp only; rw [put_put, put_at]; rfl
  exact ⟨_, go evMap m, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem startLaw_proven : StartLaw startTrace := by
  intro me t n c f m l u hn
  have G : ∀ e, globals e = true ↔ e = .start ∨ e = .resume ∨ e = .throw ∨ e = .unwind ∨ e = .raise := fun e => by cases e <;> decide
  refine ⟨fun x h1 h2 => ?_, fun h => ?_⟩
  · unfold startTrace; dsimp only; rw [h1]; exact if_neg h2
  · -- from any state in which the tracer has the id
    have key : ∀ m0 : M, m0.fr = m.fr → m0.id = m.id → m0.tool.name = some m0.name → ∃ cb loc glob, (let m := evMap.foldl (fun m p => register m.id p.1 ⟨me, p.2, p.1⟩ m) m0
        let m := update n (some c) none m
        let m := setEvents m.id globals m
        ((.ok (), { m with on := true }) : Except E Unit × M)) = (.ok (), { m0 with mon := put m0.id ⟨some m0.name, cb, glob, loc⟩ m0.mon, on := true }) ∧ Routed me cb ∧
        (∀ e, glob e = true ↔ e = .start ∨ e = .resume ∨ e = .throw ∨ e = .unwind ∨ e = .raise) ∧ ∀ k, LocOf m.fr l (m0.tool.loc k) k (loc k) := by
      intro m0 h1 _ h3
      obtain ⟨cb, e1, e2⟩ := reg_ok me m0
      rw [e1]
      have T : ({ m0 with mon := put m0.id { m0.tool with cb := cb } m0.mon } : M).tool = { m0.tool with cb := cb } := put_at ..
      obtain ⟨loc, e3, e4⟩ := (updateLaw_proven { m0 with mon := put m0.id { m0.tool with cb := cb } m0.mon } c l n (by rw [show ({ m0 with mon := put m0.id { m0.tool with cb := cb } m0.mon } : M).fr = m.fr from h1]; exact u) hn (some c) none (.inr ⟨rfl, rfl⟩)).2 (by rw [T]; exact h3)
      rw [T] at e3 e4
      refine ⟨cb, loc, globals, ?_, e2, G, fun k => by have := e4 k; rwa [show ({ m0 with mon := put m0.id { m0.tool with cb := cb } m0.mon } : M).fr = m.fr from h1] at this⟩
      dsimp only; rw [e3]; unfold setEvents; dsimp only; rw [put_put, put_put, put_at, h3]
    unfold startTrace; dsimp only
    rcases h with h | h
    · rw [h]; dsimp only
      have T : (useTool m.id m.name { m with func := some f, thread := some t }).tool = { m.tool with name := some m.name } := put_at ..
      obtain ⟨cb, loc, glob, e1, e2, e3, e4⟩ := key (useTool m.id m.name { m with func := some f, thread := some t }) rfl rfl (by rw [T]; rfl)
      refine ⟨cb, loc, glob, e1.trans ?_, e2, e3, fun k => by rw [if_pos rfl]; have := e4 k; rwa [T] at this⟩
      unfold useTool; dsimp only; rw [put_put]
    · rw [h]; dsimp only; rw [if_pos rfl]
      have T : (clearTool m.id { m with func := some f, thread := some t }).tool = { name := m.tool.name } := put_at ..
      obtain ⟨cb, loc, glob, e1, e2, e3, e4⟩ := key (clearTool m.id { m with func := some f, thread := some t }) rfl rfl (by rw [T]; exact h)
      refine ⟨cb, loc, glob, e1.trans ?_, e2, e3, fun k => by rw [if_neg (by simp)]; have := e4 k; rwa [T] at this⟩
      unfold clearTool; dsimp only; rw [put_put]
theorem stopLaw_proven : StopLaw stopTrace := by
  intro m
  refine ⟨fun h => ?_, fun h => if_pos h⟩
  unfold stopTrace; dsimp only; rw [if_neg fun c => c h]; unfold freeTool clearTool; dsimp only; rw [put_put]; rfl
theorem flagLaw_proven : FlagLaw init disableEvent restart := fun _ => ⟨rfl, rfl, fun h => if_pos h, fun h => if_neg h⟩
theorem wrapLaw_proven : WrapLaw wrapper := by
  intro n t ev f func m
  refine ⟨fun h => if_pos h, fun h => ⟨fun e g hg => ?_, fun v g l hg u hn => ?_⟩⟩
  · refine ⟨((stopTrace g).setFr f fun x => { x with trace := none }).fr, ?_, ?_, fun y hy => ?_⟩
    · unfold wrapper; rw [if_neg (by simpa using h), hg]; dsimp only
      by_cases c : g.tool.name = some g.name
      · rw [if_pos c, (stopLaw_proven g).1 c]; rfl
      · rw [if_neg c, (stopLaw_proven g).2 c]; rfl
    · show (if f = f then _ else _) = _; rw [if_pos rfl]
      by_cases c : g.tool.name = some g.name
      · rw [(stopLaw_proven g).1 c]
      · rw [(stopLaw_proven g).2 c]
    · show (if y = f then _ else _) = _; rw [if_neg hy]
      by_cases c : g.tool.name = some g.name
      · rw [(stopLaw_proven g).1 c]
      · rw [(stopLaw_proven g).2 c]
  · have U : ∃ loc, (if g.on = true ∧ isTrue (g.fr f).trace = true then update n (some f) none g else g) = { g with mon := put g.id { g.tool with loc := loc } g.mon } ∧
        (g.on = true ∧ g.tool.name = some g.name ∧ (∃ h, (g.fr f).trace = some h ∧ h.truth = true) → ∀ k, LocOf g.fr l (g.tool.loc k) k (loc k)) ∧
        (g.on = false ∨ g.tool.name ≠ some g.name ∨ (∀ h, (g.fr f).trace = some h → h.truth = false) → loc = g.tool.loc) := by
      have L := updateLaw_proven g f l n u hn (some f) none (.inr ⟨rfl, rfl⟩)
      by_cases c : g.on = true ∧ isTrue (g.fr f).trace = true
      · rw [if_pos c]
        by_cases d : g.tool.name = some g.name
        · obtain ⟨loc, e1, e2⟩ := L.2 d
          refine ⟨loc, e1, fun _ => e2, fun x => ?_⟩
          rcases x with x | x | x
          · rw [c.1] at x; cases x
          · exact absurd d x
          · have c2 := c.2; cases ht : (g.fr f).trace with
            | none => rw [ht] at c2; cases c2
            | some q => rw [ht] at c2; have := x q ht; rw [show q.truth = true from c2] at this; cases this
        · exact ⟨g.tool.loc, (L.1 d).trans (put_loc g).symm, fun x => absurd x.2.1 d, fun _ => rfl⟩
      · rw [if_neg c]
        exact ⟨g.tool.loc, (put_loc g).symm, fun ⟨x1, _, q, x2, x3⟩ => absurd ⟨x1, by rw [x2]; exact x3⟩ c, fun _ => rfl⟩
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
  refine ⟨fun a g hg => ?_, fun v => T _ _, T _ _, tellIf_tells .., tellIf_tells .., fun i d s => ⟨fun h => ?_, fun h1 h2 => ?_⟩, fun x cls => ?_⟩
  · show (∀ e h, _ → callCb w f k m = _) ∧ (∀ h, _ → callCb w f k m = _) ∧ ∀ r h, _ → ∃ fr, _ ∧ _ ∧ (_ → callCb w f k m = _) ∧ (_ → _ → callCb w f k m = _) ∧ (_ → _ → ∃ loc, callCb w f k m = _ ∧ _)
    unfold callCb; rw [hg]; dsimp only
    refine ⟨fun e h q => by rw [q], fun h q => by rw [q], fun r h q => ?_⟩
    rw [q]; dsimp only
    refine ⟨(h.setFr f fun x => { x with trace := some r }).fr, if_pos rfl, fun y hy => if_neg hy, fun o => ?_, fun o t => ?_, fun o t => ?_⟩
    · exact if_neg (by show ¬h.on = true; rw [o]; decide)
    · refine (if_pos o).trans ?_; unfold setLocal; rw [if_pos (show ((h.setFr f fun x => { x with trace := some r }).mon (h.setFr f fun x => { x with trace := some r }).id).name = none from t)]; rfl
    · refine ⟨_, (if_pos o).trans (by unfold setLocal; rw [if_neg (show ¬((h.setFr f fun x => { x with trace := some r }).mon (h.setFr f fun x => { x with trace := some r }).id).name = none from t)]; rfl), fun x hx => if_neg hx, fun e => ?_⟩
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
  · have K : ∀ tb (c : Prop), (c ↔ (match tb with | some t => ownIn m t.frames | none => false) = false) → Tells w c f "exception" (.triple cls x tb) m (excCb w f ⟨x, cls, tb⟩ m) := fun tb c hc => by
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
            · cases q : (match tb with | some t => ownIn m t.frames | none => false) with
              | true => rfl
              | false => exact absurd (hc.2 q) h
            · rw [h g hg] at ht; cases ht
    exact ⟨K none True (by simp), fun t => K (some t) _ (ownIn_iff m t.frames).symm⟩
theorem fireLaw_proven : FireLaw fire := by
  intro w n t f k a m me ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ev
  unfold fire
  cases ev with
  | start => rw [h1]
  | resume => rw [h2]
  | throw => rw [h3]
  | line => rw [h4]
  | jump => rw [h5]
  | ret => rw [h6]
  | yield => rw [h7]
  | unwind => rw [h8]
  | raise => rw [h9]
  | stop => rw [h10]
  | instr => rw [h11]
end PyLean.TextLibs.Bd.Tr
