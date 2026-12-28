import PyLean.CoreLibs.PstatsMod.Load

/-!
Lib/profile.py, CPython 3.15.2: the profiler's stack, its handlers, and its dispatchers.

The clock is any function of a world `ω`. Frames are known by identity: a real frame is a number, whose code and `f_back` are what an environment says at the time of the event; a `fake_frame` has them in itself.
-/

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-- `Profile.fake_code` -/
structure FakeCode where
  file : Txt
  line : Int
  name : Txt
  first : Int
  deriving DecidableEq, Repr
/-- `fake_code.__init__`, :359-363 -/
def newFakeCode (file : Txt) (line : Int) (name : Txt) : FakeCode := ⟨file, line, name, 0⟩
/-- `fake_code.__repr__`, :365-366; `repr` of a text is any function. The repr of a line of more than 4300 digits is a ValueError. -/
def reprFakeCode (repr : Txt → Txt) (c : FakeCode) : R Txt := match decR c.line with
  | .error e => .error e
  | .ok n => .ok ([40] ++ repr c.file ++ tx ", " ++ n ++ tx ", " ++ repr c.name ++ [41])

/-- None or a frame -/
inductive Frame where
  | none | real (n : Nat) | fake (id : Nat) (code : FakeCode) (back : Frame)
  deriving DecidableEq, Repr
/-- `fake_frame.__init__`, :369-371 -/
def newFakeFrame (id : Nat) (code : FakeCode) (prior : Frame) : Frame := .fake id code prior
/-- A number for each identity -/
def Frame.key : Frame → Nat | .none => 0 | .real n => 2 * n + 1 | .fake i _ _ => 2 * i + 2
/-- The frames of the program: `f_back` now, and `(co_filename, co_firstlineno, co_name)` -/
structure Env where
  back : Nat → Frame
  code : Nat → Func
def Env.backOf (E : Env) : Frame → Frame | .none => .none | .real n => E.back n | .fake _ _ b => b
def Env.funcOf (E : Env) : Frame → Func | .none => ⟨[], 0, []⟩ | .real n => E.code n | .fake _ c _ => ⟨c.file, c.first, c.name⟩

/-- An element of the parallel stack: `(pt, it, et, fn, frame, parent)` -/
structure Cell where
  pt : Num
  it : Num
  et : Num
  fn : Func
  frame : Frame
  deriving DecidableEq, Repr
/-- `(cc, ns, tt, ct, callers)` -/
structure Timing where
  cc : Int
  ns : Int
  tt : Num
  ct : Num
  callers : Dict Func Int
  deriving DecidableEq, Repr
/-- Which `dispatcher` and `get_time` the timer gives: `time.process_time`, a timer of numbers, of two numbers, of a list of another length -/
inductive Clock where
  | cpu | scalar | two | many
  deriving DecidableEq, Repr
/-- The object. `cur` is the stack, the top first; None is the empty one. `nextId` counts the fake frames. -/
structure Prof where
  timings : Dict Func Timing := []
  cur : List Cell := []
  cmd : Txt := []
  cName : Txt := []
  bias : Num := .i 0
  clock : Clock := .cpu
  t : Num := .i 0
  stats : Option Stats := Option.none
  nextId : Nat := 0
  deriving DecidableEq, Repr
abbrev H := Prof → R Nat × Prof

def noUnpack : Exc := .typeError (tx "cannot unpack non-iterable NoneType object")
def noIndex : Exc := .typeError (tx "'NoneType' object is not subscriptable")

/-- `trace_dispatch_return` for the frame on top, :307-334 -/
def pop (t : Num) : H := fun s =>
  match s.cur with
  | [] => (.error noUnpack, s)
  | c :: rcur =>
    let rit := c.it.add t
    let total := rit.add c.et
    match rcur with
    | [] => (.error noUnpack, s)
    | p :: pcur =>
      let s := { s with cur := { p with it := p.it.add c.pt, et := p.et.add total } :: pcur }
      match s.timings.get c.fn with
      | none => (.error (.keyFunc c.fn.file c.fn.line c.fn.name), s)
      | some e =>
        let r : Num × Int := if e.ns = 0 then (e.ct.add total, e.cc + 1) else (e.ct, e.cc)
        let callers := match e.callers.get p.fn with | some n => e.callers.set p.fn (n + 1) | none => e.callers.set p.fn 1
        (.ok 1, { s with timings := s.timings.set c.fn ⟨r.2, e.ns - 1, e.tt.add rit, r.1, callers⟩ })
/-- `trace_dispatch_return`, :299-334; the call of itself is for the frame on top. -/
def onReturn (E : Env) (frame : Frame) (t : Num) : H := fun s =>
  match s.cur with
  | [] => (.error noIndex, s)
  | c :: _ =>
    if frame = c.frame then pop t s else
    if frame = E.backOf c.frame then match pop (.i 0) s with
      | (.ok _, s) => pop t s
      | r => r
    else (.error (.assertion (tx "Bad return") c.fn.file c.fn.line c.fn.name []), s)
/-- `trace_dispatch_exception`, :258-263 -/
def onException (E : Env) (frame : Frame) (t : Num) : H := fun s =>
  match s.cur with
  | [] => (.error noUnpack, s)
  | c :: rcur => if c.frame ≠ frame ∧ rcur ≠ [] then onReturn E c.frame t s else (.ok 1, { s with cur := { c with it := c.it.add t } :: rcur })
/-- `self.cur = (t, 0, 0, fn, frame, self.cur)` and the entry, :279-286 and :290-297 -/
def push (fn : Func) (frame : Frame) (t : Num) : H := fun s =>
  let s := { s with cur := ⟨t, .i 0, .i 0, fn, frame⟩ :: s.cur }
  match s.timings.get fn with
  | some e => (.ok 1, { s with timings := s.timings.set fn { e with ns := e.ns + 1 } })
  | none => (.ok 1, { s with timings := s.timings.set fn ⟨0, 0, .i 0, .i 0, []⟩ })
/-- `trace_dispatch_call`, :266-286 -/
def onCall (E : Env) (frame : Frame) (t : Num) : H := fun s =>
  let go : H := push (E.funcOf frame) frame t
  match s.cur with
  | [] => go s
  | c :: _ =>
    if E.backOf frame = c.frame then go s else
    match c.frame with
    | .fake .. => go s
    | f =>
      if E.backOf f ≠ E.backOf frame then (.error (.assertion (tx "Bad call") c.fn.file c.fn.line c.fn.name ([f, E.backOf f, frame, E.backOf frame].map Frame.key)), s) else
      match onReturn E f (.i 0) s with
      | (.error e, s) => (.error e, s)
      | (.ok _, s) => match s.cur with
        | [] => go s
        | d :: _ => if E.backOf frame = d.frame then go s else (.error (.assertion (tx "Bad call") d.fn.file d.fn.line d.fn.name []), s)
/-- `trace_dispatch_c_call`, :288-297 -/
def onCCall (frame : Frame) (t : Num) : H := fun s => push ⟨[], 0, s.cName⟩ frame t s

/-- What `sys.setprofile` reports; a C call with `arg.__name__`, or its exception -/
inductive Event where
  | call | exception | ret | cCall (name : R Txt) | cException | cReturn | other (name : Txt)
/-- `self.dispatch[event](self, frame, t)` with the table :337-344 -/
def handle (E : Env) (frame : Frame) (ev : Event) (t : Num) : H := fun s => match ev with
  | .call => onCall E frame t s
  | .exception => onException E frame t s
  | .ret | .cReturn | .cException => onReturn E frame t s
  | .cCall _ => onCCall frame t s
  | .other n => (.error (.keyError (.inl n)), s)

/-- The clocks: `time.process_time`; a timer that gives a number, and one that gives a tuple; and `sum` of a tuple -/
structure Timers (ω : Type) where
  cpu : ω → R Num × ω
  scalar : ω → R Num × ω
  parts : ω → R (List Num) × ω
  sum : List Num → Num
variable {ω : Type} (T : Timers ω)
/-- `timer()` of a timer of numbers -/
def rawTime : Clock → ω → R Num × ω | .cpu => T.cpu | _ => T.scalar
/-- `get_time()`, :163-186 -/
def getTime : Clock → ω → R Num × ω
  | .cpu => T.cpu
  | .scalar => T.scalar
  | _ => fun w => match T.parts w with | (.ok l, w) => (.ok (T.sum l), w) | (.error e, w) => (.error e, w)
/-- `t = timer(); t[0] + t[1]` -/
def twoTime (w : ω) : R Num × ω := match T.parts w with
  | (.ok (a :: b :: _), w) => (.ok (a.add b), w)
  | (.ok _, w) => (.error (.indexError (tx "tuple index out of range")), w)
  | (.error e, w) => (.error e, w)
/-- `timer() / 60.0` -/
def macTime (c : Clock) (w : ω) : R Num × ω := match rawTime T c w with
  | (.ok x, w) => (.ok (.f (F64.div x.toF (F64.ofInt 60))), w)
  | r => r
/-- The body that the four dispatchers share, with the way in which each reads its clock: :192-205, :210-220, :225-235, :239-249 -/
def traceWith (now : ω → R Num × ω) (E : Env) (frame : Frame) (ev : Event) (s : Prof) (w : ω) : R Unit × (Prof × ω) :=
  match now w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok x, w) =>
    let t := (x.sub s.t).sub s.bias
    let named : R Prof := match ev with
      | .cCall (.ok n) => .ok { s with cName := n }
      | .cCall (.error e) => .error e
      | _ => .ok s
    match named with
    | .error e => (.error e, (s, w))
    | .ok s =>
      match handle E frame ev t s with
      | (.error e, s) => (.error e, (s, w))
      | (.ok n, s) => match now w with
        | (.error e, w) => (.error e, (s, w))
        | (.ok y, w) => (.ok (), ({ s with t := if n ≠ 0 then y else y.sub t }, w))
/-- `trace_dispatch`, :192-205 -/
def traceDispatch := traceWith (twoTime T)
/-- `trace_dispatch_i`, :210-220 -/
def traceDispatchI (c : Clock) := traceWith (rawTime T c)
/-- `trace_dispatch_mac`, :225-235 -/
def traceDispatchMac (c : Clock) := traceWith (macTime T c)
/-- `trace_dispatch_l`, :239-249 -/
def traceDispatchL (c : Clock) := traceWith (getTime T c)
/-- The four methods that `self.dispatcher` can be -/
inductive Hook where
  | dispatch | i | mac | l
  deriving DecidableEq, Repr
/-- `self.dispatcher` as `__init__` sets it, :160, :166, :175, :185 -/
def Clock.hook : Clock → Hook | .cpu | .scalar => .i | .two => .dispatch | .many => .l
def Hook.run : Hook → Env → Frame → Event → Prof → ω → R Unit × (Prof × ω)
  | .dispatch, E, frame, ev, s, w => traceDispatch T E frame ev s w
  | .i, E, frame, ev, s, w => traceDispatchI T s.clock E frame ev s w
  | .mac, E, frame, ev, s, w => traceDispatchMac T s.clock E frame ev s w
  | .l, E, frame, ev, s, w => traceDispatchL T s.clock E frame ev s w
/-- `self.dispatcher(frame, event, arg)` -/
def dispatcher (E : Env) (frame : Frame) (ev : Event) (s : Prof) (w : ω) : R Unit × (Prof × ω) := s.clock.hook.run T E frame ev s w

/-- `simulate_call`, :373-380 -/
def simulateCall (name : Txt) : H := fun s =>
  let back := match s.cur with | [] => Frame.none | c :: _ => c.frame
  let frame := newFakeFrame s.nextId (newFakeCode (tx "profile") 0 name) back
  onCall ⟨fun _ => .none, fun _ => ⟨[], 0, []⟩⟩ frame (.i 0) { s with nextId := s.nextId + 1 }
/-- `set_cmd`, :353-356 -/
def setCmd (cmd : Txt) (s : Prof) : R Unit × Prof := match s.cur with
  | [] => (.error noIndex, s)
  | _ :: _ :: _ => (.ok (), s)
  | _ => match simulateCall cmd { s with cmd := cmd } with
    | (.ok _, s) => (.ok (), s)
    | (.error e, s) => (.error e, s)
/-- The loop of `simulate_cmd_complete`, :388-392: at most as many turns as the stack has elements -/
def completeLoop : Nat → Num → Prof → R Num × Prof
  | 0, t, s => (.ok t, s)
  | n + 1, t, s => match s.cur with
    | [] => (.error noIndex, s)
    | [_] => (.ok t, s)
    | c :: _ => match onReturn ⟨fun _ => .none, fun _ => ⟨[], 0, []⟩⟩ c.frame t s with
      | (.error e, s) => (.error e, s)
      | (.ok _, s) => completeLoop n (.i 0) s
/-- `simulate_cmd_complete`, :385-393 -/
def cmdComplete (s : Prof) (w : ω) : R Unit × (Prof × ω) :=
  match getTime T s.clock w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok x, w) => match completeLoop (s.cur.length + 1) (x.sub s.t) s with
    | (.error e, s) => (.error e, (s, w))
    | (.ok t, s) => match getTime T s.clock w with
      | (.error e, w) => (.error e, (s, w))
      | (.ok y, w) => (.ok (), ({ s with t := y.sub t }, w))
/-- `snapshot_stats`, :411-418 -/
def snapshot (s : Prof) : Prof :=
  { s with stats := some (s.timings.foldl (fun st p => st.set p.1
      ⟨p.2.cc, p.2.callers.foldl (fun nc q => nc + q.2) 0, p.2.tt, p.2.ct, p.2.callers.map fun q => (q.1, .calls q.2)⟩) []) }
/-- `create_stats`, :407-409 -/
def createStats (s : Prof) (w : ω) : R Unit × (Prof × ω) := match cmdComplete T s w with
  | (.ok _, (s, w)) => (.ok (), (snapshot s, w))
  | r => r
/-- The argument `timer`: false, a function that gives numbers, or one that gives tuples -/
inductive TimerArg where
  | off | scalar | parts
  deriving DecidableEq, Repr
/-- `Profile.__init__`, :153-188; `cls` is the `bias` of the class. -/
def newProfile (cls : Num) (timer : TimerArg) (bias : Option Num) (w : ω) : R Prof × ω :=
  let s : Prof := { bias := bias.getD cls }
  let finish (s : Prof) (w : ω) : R Prof × ω := match getTime T s.clock w with
    | (.error e, w) => (.error e, w)
    | (.ok x, w) => match simulateCall (tx "profiler") { s with t := x } with
      | (.ok _, s) => (.ok s, w)
      | (.error e, _) => (.error e, w)
  match timer with
  | .off => finish { s with clock := .cpu } w
  | .scalar => match T.scalar w with
    | (.error e, w) => (.error e, w)
    | (.ok _, w) => finish { s with clock := .scalar } w
  | .parts => match T.parts w with
    | (.error e, w) => (.error e, w)
    | (.ok l, w) => finish { s with clock := if l.length = 2 then .two else .many } w
end PyLean.CoreLibs.ProfMod
