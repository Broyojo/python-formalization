import PyLean.TextLibs.Bd.Model

/-! Lib/bdb.py: the events and the commands -/

namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-- What a debugger brings: fnmatch, the conditions, do_clear and the user methods, which may do anything to the state and may raise -/
structure Dbg where
  fnm : T → T → Bool
  ev : Nat → T → Ans
  doClear : T → W → R Unit
  user : Call → W → R Unit
def say (c : Call) (w : W) : W := { w with log := w.log ++ [c] }
/-- A call of a user method; the log tells of it. -/
def Dbg.go (d : Dbg) (c : Call) (w : W) : R Unit := d.user c (say c w)
/-- `disable_current_event` (:883-886) and `restart_events` (:888-891) -/
def disableEv (w : W) : W := if w.mon = true then say .disable w else w
def restartEv (w : W) : W := if w.mon = true then say .restart w else w
/-- `is_skipped_module` (:422-429) -/
def skipped (d : Dbg) (m : Option T) (w : W) : Bool := match m with | none => false | some m => w.skip.any fun p => d.fnm m p
/-- `stop_here` (:431-444) -/
def stopHere (d : Dbg) (f : Nat) (w : W) : Bool :=
  if !w.skip.isEmpty && skipped d (w.fr f).mod w then false else
  if some f = w.stopf then (if w.stopl = -1 then false else decide (w.stopl ≤ (w.fr f).line)) else w.stopf.isNone
/-- `_set_trace_opcodes` (:524-534): the loop over the frames -/
def opsFrames (b : Bool) : Nat → Option Nat → W → W
  | 0, _, w => w
  | _, none, w => w
  | n + 1, some f, w =>
    let w := w.setFr f fun x => { x with ops := b }
    if some f = w.bot then w else opsFrames b n (w.fr f).back w
def setTraceOpcodes (b : Bool) (w : W) : W := if b ≠ w.opcodes then opsFrames b (fuel w.enter) w.enter { w with opcodes := b } else w
/-- `_set_stopinfo` (:536-554) -/
def setStop (stopf retf : Option Nat) (stopl : Int) (op : Bool) (cmdf : Option Nat) (cmdl : Option Int) (w : W) : W :=
  setTraceOpcodes op { w with stopf := stopf, retf := retf, quitting := false, stopl := stopl, cmdf := cmdf, cmdl := cmdl }
/-- `_set_caller_tracefunc` (:556-564) -/
def setCaller (f : Nat) (w : W) : W := match (w.fr f).back with
  | none => w
  | some c => if (w.fr c).trace = false ∧ some c ≠ w.bot then w.setFr c fun x => { x with trace := true } else w
/-- `set_until` (:569-576), `set_step` (:578-582), `set_stepinstr` (:584-586), `set_next` (:588-590), `set_return` (:592-597) -/
def setUntil (f : Nat) (l : Option Int) (w : W) : W := setStop (some f) (some f) (match l with | none => (w.fr f).line + 1 | some l => l) false (some f) (some (w.fr f).line) w
def setStep (w : W) : W := setStop none none 0 false w.enter (w.enter.map fun f => (w.fr f).line) w
def setStepinstr (w : W) : W := setStop none none 0 true none none w
def setNext (f : Nat) (w : W) : W := setStop (some f) none 0 false (some f) (some (w.fr f).line) w
def setReturn (f : Nat) (w : W) : W := if (w.fr f).code.gen = true then setStop (some f) (some f) (-1) false none none w else setStop (w.fr f).back (some f) 0 false none none w
/-- The loop of set_continue (:636-639) -/
def untrace : Nat → Option Nat → W → W
  | 0, _, w => w
  | _, none, w => w
  | n + 1, some f, w => if some f = w.bot then w else let w := w.setFr f fun x => { x with trace := false }; untrace n (w.fr f).back w
def restore : List (Nat × Bool × Bool) → W → W
  | [], w => w
  | (f, l, o) :: r, w => restore r (w.setFr f fun x => { x with lns := l, ops := o })
/-- `start_trace` (:232-236): the tracer is given trace_dispatch with the monitoring backend, and sys.settrace else. -/
def startTrace (w : W) : W := if w.mon = true then { w with tool := some .dispatch } else { w with on := some .dispatch }
/-- `stop_trace` (:238-242): `monitoring_tracer.stop_trace()`, or `sys.settrace(None)` -/
def stopTrace (w : W) : W := if w.mon = true then { w with tool := none } else { w with on := none }
/-- `set_continue` (:627-645), called from the frame c, or from a user method in the frame c -/
def setContinue (c : Option Nat) (w : W) : W :=
  let w := setStop w.bot none (-1) false none none w
  if w.breaks = [] then
    let w := stopTrace w
    let w := untrace (fuel c) c w
    { restore w.saved w with saved := [] }
  else w
/-- `set_quit` (:647-655) -/
def setQuit (w : W) : W := stopTrace { w with stopf := w.bot, retf := none, quitting := true }

/-- `if self.quitting: raise BdbQuit`, and else the trace function again -/
def ifQuit (w : W) : R Bool := if w.quitting = true then (.error quit, w) else (.ok true, w)
/-- `dispatch_line` (:295-313). The answer says if the trace function is given back, or None. -/
def dispatchLine (d : Dbg) (f : Nat) (w : W) : R Bool :=
  bnd (if stopHere d f w = true then (.ok true, w) else breakHere (d.ev f) d.doClear f w) fun s w =>
  if s = true ∧ ¬(w.cmdf = some f ∧ w.cmdl = some (w.fr f).line) then bnd (d.go (.line f) w) fun _ w => ifQuit (restartEv w)
  else
    let (b, w) := getBreak (w.fr f).code.file (w.fr f).line w
    (.ok true, if b = true then w else disableEv w)
/-- `dispatch_call` (:315-341) -/
def dispatchCall (d : Dbg) (f : Nat) (arg : Option T) (w : W) : R Bool :=
  if w.bot = none then (.ok true, { w with bot := (w.fr f).back }) else
  let (s, w) := if stopHere d f w = true then (true, w) else breakAnywhere f w
  if s = false then (.ok false, disableEv w) else
  if w.stopf.isSome = true ∧ (w.fr f).code.gen = true then (.ok true, w) else
  bnd (d.go (.call f arg) w) fun _ w => ifQuit (restartEv w)
/-- `dispatch_return` (:343-372) -/
def dispatchReturn (d : Dbg) (f : Nat) (v : T) (w : W) : R Bool :=
  if stopHere d f w = true ∨ w.retf = some f then
    if w.stopf.isSome = true ∧ (w.fr f).code.gen = true then (.ok true, setCaller f w) else
    match d.go (.ret f v) { w with returning := some f } with
    | (.error e, w) => (.error e, { w with returning := none })
    | (.ok (), w) =>
      let w := { restartEv w with returning := none }
      if w.quitting = true then (.error quit, w) else
      let w := if w.stopf = some f ∧ w.stopl ≠ -1 then setStop none none 0 false none none w else w
      (.ok true, if w.stopl ≠ -1 then setCaller f w else w)
  else (.ok true, w)
/-- `dispatch_exception` (:374-401) -/
def dispatchExc (d : Dbg) (f : Nat) (e : Exc) (w : W) : R Bool :=
  if stopHere d f w = true then
    if ¬((w.fr f).code.gen = true ∧ e.cls = cs "StopIteration" ∧ e.tb = false) then bnd (d.go (.exc f e) w) fun _ w => ifQuit (restartEv w) else (.ok true, w)
  else if (match w.stopf with | some s => s != f && (w.fr s).code.gen && (e.cls == cs "StopIteration" || e.cls == cs "GeneratorExit") | none => false) = true then
    bnd (d.go (.exc f e) w) fun _ w => ifQuit (restartEv w)
  else (.ok true, w)
/-- `dispatch_opcode` (:403-416) -/
def dispatchOpcode (d : Dbg) (f : Nat) (w : W) : R Bool := bnd (d.go (.opcode f) w) fun _ w => ifQuit (restartEv w)
/-- An event for the trace function -/
inductive Event | line | call (arg : Option T) | ret (v : T) | exc (e : Exc) | opcode | other
/-- `trace_dispatch` (:257-293) in `set_enterframe` (:252-255), which sets the frame back only when nothing is raised. An unknown event is printed. -/
def traceDispatch (d : Dbg) (f : Nat) (e : Event) (w : W) : R Bool :=
  let w := { w with enter := some f }
  match (if w.quitting = true then (.ok false, w) else match e with
    | .line => dispatchLine d f w
    | .call a => dispatchCall d f a w
    | .ret v => dispatchReturn d f v w
    | .exc x => dispatchExc d f x w
    | .opcode => dispatchOpcode d f w
    | .other => (.ok true, w) : R Bool) with
  | (.ok b, w) => (.ok b, { w with enter := none })
  | (.error x, w) => (.error x, w)

/-! ### The stack -/
/-- `get_stack` (:830-851): the loop over the frames, the loop over the traceback, given by its entries (tb_frame, tb_lineno) -/
def upFrames : Nat → Option Nat → W → List (Nat × Int) × Option Nat
  | 0, f, _ => ([], f)
  | _, none, _ => ([], none)
  | n + 1, some f, w => if some f = w.bot then ([(f, (w.fr f).line)], some f) else let (l, e) := upFrames n (w.fr f).back w; ((f, (w.fr f).line) :: l, e)
def getStack (f : Option Nat) (t : List (Nat × Int)) (w : W) : List (Nat × Int) × Nat :=
  let t := match t with | (g, l) :: r => if some g = f then r else (g, l) :: r | [] => []
  let (s, e) := upFrames (fuel f) f w
  let s := s.reverse
  let i := s.length - 1
  let s' := s ++ t
  (s', if e = none then s'.length - 1 else i)
/-- `line.strip()` -/
def strip (t : T) : T := ((t.dropWhile UnicodeObj.isSpace).reverse.dropWhile UnicodeObj.isSpace).reverse
/-- `format_stack_entry` (:853-881); `rv` is reprlib.repr of `__return__` in the locals, if there is one. -/
def formatEntry (f : Nat) (l : Option Int) (rv : Option T) (pre : T) (w : W) : R T :=
  let c := (w.fr f).code
  let (file, w) := canonic c.file w
  bnd (match l with | some l => numE l | none => .ok (cs "None"), w) fun n w =>
  let s := file ++ cs "(" ++ n ++ cs ")"
  let s := s ++ (if c.name ≠ [] then c.name else cs "<lambda>") ++ cs "()"
  let s := match rv with | some r => s ++ cs "->" ++ r | none => s
  (.ok (match l with
    | some l => let line := getline file l w; if line ≠ [] then s ++ pre ++ strip line else s
    | none => s ++ pre ++ cs "Warning: lineno is None"), w)
end PyLean.TextLibs.Bd
