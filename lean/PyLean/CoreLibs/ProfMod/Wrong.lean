import PyLean.CoreLibs.PstatsMod.All
import PyLean.CoreLibs.ProfMod.Total
import PyLean.CoreLibs.ProfMod.RunLaw2

/-! Lib/profile.py: the laws of the methods, that each has one solution, and wrong functions that each refuses. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod

/-! ### The laws, for all functions -/

def ReturnLaw (f : Env → Frame → Num → H) : Prop := ∀ E frame t s, Inv s → ReturnWay E frame t s (f E frame t s).1 (f E frame t s).2
def ExceptionLaw (f : Env → Frame → Num → H) : Prop := ∀ E frame t s, Inv s → ExceptionWay frame t s (f E frame t s).1 (f E frame t s).2
def CallLaw (f : Env → Frame → Num → H) : Prop := ∀ E frame t s, Inv s → CallWay E frame t s (f E frame t s).1 (f E frame t s).2
def CCallLaw (f : Frame → Num → H) : Prop := ∀ frame t s, Inv s → CCallWay frame t s (f frame t s).1 (f frame t s).2
/-- An event keeps the invariant, whether it ends well or not. -/
def KeepsLaw (f : Env → Frame → Event → Num → H) : Prop := ∀ E frame ev t s, Inv s → Handled E frame t s ev (f E frame ev t s).1 (f E frame ev t s).2 ∧ Inv (f E frame ev t s).2
abbrev Disp := ∀ {ω : Type}, Timers ω → Clock → Env → Frame → Event → Prof → ω → R Unit × (Prof × ω)
/-- A dispatcher that reads its clock in the way `how`; `.all` only for a timer of tuples -/
def DispatchLaw (how : How) (f : Disp) : Prop := ∀ (ω : Type) (T : Timers ω) c E frame ev s w, Inv s → (how = .all → c = .two ∨ c = .many) →
  TraceWay (fun w r v => Reads T (decide (c = .cpu)) w how r v) E frame ev s w (f T c E frame ev s w).1 (f T c E frame ev s w).2.1 (f T c E frame ev s w).2.2 ∧ Inv (f T c E frame ev s w).2.1
def SimLaw (f : Txt → H) : Prop := ∀ name s, Inv s → SimWay name s (f name s).1 (f name s).2
def CmdLaw (f : Txt → Prof → R Unit × Prof) : Prop := ∀ cmd s, Inv s → CmdWay cmd s (f cmd s).1 (f cmd s).2
def CompleteLaw (f : ∀ {ω : Type}, Timers ω → Prof → ω → R Unit × (Prof × ω)) : Prop := ∀ (ω : Type) (T : Timers ω) s w, Inv s → CompleteWay T s w (f T s w).1 (f T s w).2.1 (f T s w).2.2
def CreateLaw (f : ∀ {ω : Type}, Timers ω → Prof → ω → R Unit × (Prof × ω)) : Prop := ∀ (ω : Type) (T : Timers ω) s w, Inv s → CreateWay T s w (f T s w).1 (f T s w).2.1 (f T s w).2.2
def NewLaw (f : ∀ {ω : Type}, Timers ω → Num → TimerArg → Option Num → ω → R Prof × ω) : Prop := ∀ (ω : Type) (T : Timers ω) cls timer bias w,
  NewWay T cls timer bias w (f T cls timer bias w).1 (f T cls timer bias w).2 ∧ ∀ s, (f T cls timer bias w).1 = .ok s → Inv s
def RunctxLaw (f : ∀ {ω : Type}, World ω → Txt → Nat → Nat → Prof → ω → R Ref × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) cmd g l s w, Inv s → RunctxWay W cmd g l s w (f W cmd g l s w).1 (f W cmd g l s w).2.1 (f W cmd g l s w).2.2
/-- `run`: `runctx` with the dict of `__main__` for both -/
def RunLaw (f : ∀ {ω : Type}, World ω → Txt → Prof → ω → R Ref × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) cmd s w, Inv s → RunctxWay W cmd W.main W.main s w (f W cmd s w).1 (f W cmd s w).2.1 (f W cmd s w).2.2
def RuncallLaw (f : ∀ {ω : Type}, World ω → Nat → List Ref → List (Txt × Ref) → Prof → ω → R Ref × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) func args kw s w, Inv s →
  RuncallWay W func args kw s w (f W func args kw s w).1 (f W func args kw s w).2.1 (f W func args kw s w).2.2
def ReportLaw (f : ∀ {ω : Type}, World ω → Outside → SortArg → Prof → ω → R Unit × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) X sort s w, Inv s → ReportWay (holder W) (CreateWay W.T) X sort s w (f W X sort s w).1 (f W X sort s w).2.1 (f W X sort s w).2.2
def DumpStatsLaw (f : ∀ {ω : Type}, World ω → Txt → Prof → ω → R Unit × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) file s w, Inv s → DumpWay (holder W) (CreateWay W.T) file s w (f W file s w).1 (f W file s w).2.1 (f W file s w).2.2
def ShowLaw (f : ∀ {ω : Type}, Cls ω → Nat → Option Txt → SortArg → ω → R Unit × ω) : Prop := ∀ (ω : Type) (C : Cls ω) p file sort w, Shown C p sort w file (f C p file sort w).1 (f C p file sort w).2
def UtilsRunLaw (f : ∀ {ω : Type}, Cls ω → Txt → Option Txt → SortArg → ω → R Unit × ω) : Prop := ∀ (ω : Type) (C : Cls ω) t file sort w, UtilsWay C (fun p => C.run p t) file sort w (f C t file sort w).1 (f C t file sort w).2
def UtilsRunctxLaw (f : ∀ {ω : Type}, Cls ω → Txt → Nat → Nat → Option Txt → SortArg → ω → R Unit × ω) : Prop := ∀ (ω : Type) (C : Cls ω) t g l file sort w,
  UtilsWay C (fun p => C.runctx p t g l) file sort w (f C t g l file sort w).1 (f C t g l file sort w).2
/-- The defaults of the functions of the module: no file, and the sort -1 -/
def DefaultsLaw (run : ∀ {ω : Type}, Cls ω → Txt → ω → R Unit × ω) (runctx : ∀ {ω : Type}, Cls ω → Txt → Nat → Nat → ω → R Unit × ω) : Prop := ∀ (ω : Type) (C : Cls ω) t g l w,
  UtilsWay C (fun p => C.run p t) none (.one (.int false (-1))) w (run C t w).1 (run C t w).2 ∧ UtilsWay C (fun p => C.runctx p t g l) none (.one (.int false (-1))) w (runctx C t g l w).1 (runctx C t g l w).2
def CalibrateLaw (f : ∀ {ω : Type}, World ω → Bool → Num → Int → Bool → Prof → ω → R Num × (Prof × ω)) : Prop := ∀ (ω : Type) (W : World ω) exact cls m verbose s w,
  CalibrateWay W cls m verbose s w exact (f W exact cls m verbose s w).1 (f W exact cls m verbose s w).2.1 (f W exact cls m verbose s w).2.2
def InnerLaw (f : ∀ {ω : Type}, World ω → Num → Int → Bool → Prof → ω → R Num × ω) : Prop := ∀ (ω : Type) (W : World ω) cls m verbose s w, InnerWay W cls m verbose s w (f W cls m verbose s w).1 (f W cls m verbose s w).2
/-- The made-up code: the three arguments, and 0 as the first line whatever the line is; the frame holds the two arguments; the repr is that of the triple, a ValueError if the line has more than 4300 digits. -/
def FakeLaw (code : Txt → Int → Txt → FakeCode) (frame : Nat → FakeCode → Frame → Frame) (repr : (Txt → Txt) → FakeCode → R Txt) : Prop :=
  (∀ a n b, (code a n b).file = a ∧ (code a n b).line = n ∧ (code a n b).name = b ∧ (code a n b).first = 0) ∧
  (∀ E i c b, Env.backOf E (frame i c b) = b ∧ Env.funcOf E (frame i c b) = ⟨c.file, c.first, c.name⟩ ∧ Frame.key (frame i c b) = 2 * i + 2) ∧
  ∀ r c, (¬Long c.line → repr r c = .ok (tx "(" ++ r c.file ++ tx ", " ++ dec c.line ++ tx ", " ++ r c.name ++ tx ")")) ∧ (Long c.line → repr r c = .error tooLong)
/-- `_Utils.__init__`, :57-58 -/
def utilsInit {V : Type} (self : Dict Txt V) (profiler : V) : Dict Txt V := self.set (tx "profiler") profiler

theorem return_law : ReturnLaw onReturn := fun E frame t s hi => return_way hi E frame t
theorem exception_law : ExceptionLaw onException := fun E frame t s hi => exception_way hi E frame t
theorem call_law : CallLaw onCall := fun E frame t s hi => call_way hi E frame t
theorem cCall_law : CCallLaw onCCall := fun frame t s _ => cCall_way s frame t
theorem keeps_law : KeepsLaw handle := fun E frame ev t s hi => ⟨handle_way hi E frame ev t, handled_inv hi (handle_way hi E frame ev t)⟩
theorem dispatch_law (how : How) : DispatchLaw how fun T c => traceWith (how.now T c) := fun ω T c E frame ev s w hi hc =>
  have h := trace_way (rd := fun w r v => Reads T (decide (c = .cpu)) w how r v) (fun w => reads_way T c how hc w) hi E frame ev w
  ⟨h, trace_inv hi h⟩
theorem sim_law : SimLaw simulateCall := fun name s hi => sim_way hi name
theorem cmd_law : CmdLaw setCmd := fun cmd s hi => cmd_way hi cmd
theorem complete_law : CompleteLaw @cmdComplete := fun ω T s w hi => complete_way T hi w
theorem create_law : CreateLaw @createStats := fun ω T s w hi => create_way T hi w
theorem new_law : NewLaw @newProfile := fun ω T cls timer bias w => ⟨new_way .., fun s h => new_inv (T := T) (by have := new_way T cls timer bias w; rw [h] at this; exact this)⟩
theorem runctx_law : RunctxLaw @runctx := fun ω W cmd g l s w hi => runctx_way W hi cmd g l w
theorem run_law : RunLaw @run := fun ω W cmd s w hi => runctx_way W hi cmd _ _ w
theorem runcall_law : RuncallLaw @runcall := fun ω W func args kw s w hi => runcall_way W hi func args kw w
theorem report_law : ReportLaw @printStats := fun ω W X sort s w hi => report_way (makes W hi) X sort w
theorem dump_law : DumpStatsLaw @dumpStats := fun ω W file s w hi => dump_way (makes W hi) file w
theorem show_law : ShowLaw @utilsShow := fun ω C p file sort w => shown_way C p sort file w
theorem utilsRun_law : UtilsRunLaw @utilsRun := fun ω C t file sort w => utils_way C _ file sort w
theorem utilsRunctx_law : UtilsRunctxLaw @utilsRunctx := fun ω C t g l file sort w => utils_way C _ file sort w
theorem moduleRun_law : UtilsRunLaw fun C t file sort => moduleRun C t file sort := fun ω C t file sort w => utils_way C _ file sort w
theorem moduleRunctx_law : UtilsRunctxLaw fun C t g l file sort => moduleRunctx C t g l file sort := fun ω C t g l file sort w => utils_way C _ file sort w
theorem defaults_law : DefaultsLaw (fun C t => moduleRun C t) (fun C t g l => moduleRunctx C t g l) := fun ω C t g l w => ⟨utils_way C _ none _ w, utils_way C _ none _ w⟩
theorem calibrate_law : CalibrateLaw @calibrate := fun ω W exact cls m verbose s w => calibrate_way W exact cls m verbose s w
theorem inner_law : InnerLaw @calibrateInner := fun ω W cls m verbose s w => inner_way W cls m verbose s w
theorem fake_law : FakeLaw newFakeCode newFakeFrame reprFakeCode := ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun r c => ⟨fun h => by unfold reprFakeCode decR; rw [if_neg h]; rfl, fun h => by unfold reprFakeCode decR; rw [if_pos h]⟩⟩

/-! ### Wrong handlers -/

theorem inv_of {s : Prof} (h : s.timings.keys.Nodup ∧ (∀ p ∈ s.timings, p.2.callers.keys.Nodup ∧ p.2.ns + 1 = onStack p.1 s.cur) ∧ ∀ c ∈ s.cur, c.fn ∈ s.timings.keys) : Inv s :=
  ⟨h.1, fun f e he => (h.2.1 _ ((get_mem h.1).1 he)).1, h.2.2, fun f e he => (h.2.1 _ ((get_mem h.1).1 he)).2⟩
/-- Frames 0 and 3 run `f`, 1 and 2 run `g`; 0 is called from outside, 1 and 2 by 0, and 3 by 1. -/
def E0 : Env := ⟨fun n => if n = 1 ∨ n = 2 then .real 0 else if n = 3 then .real 1 else .none, fun n => if n = 0 ∨ n = 3 then ⟨tx "a", 1, tx "f"⟩ else ⟨tx "a", 5, tx "g"⟩⟩
def p0 : Prof := { timings := [(⟨tx "profile", 0, tx "profiler"⟩, ⟨0, 0, .i 0, .i 0, []⟩)], cur := [⟨.i 0, .i 0, .i 0, ⟨tx "profile", 0, tx "profiler"⟩, .fake 0 ⟨tx "profile", 0, tx "profiler", 0⟩ .none⟩], nextId := 1, clock := .scalar }
def pA : Prof := (onCall E0 (.real 0) (.i 5) p0).2
def pB : Prof := (onCall E0 (.real 1) (.i 7) pA).2
def pC : Prof := (onCall E0 (.real 3) (.i 11) pB).2
theorem i0 : Inv p0 := inv_of (by decide +kernel)
theorem iA : Inv pA := inv_of (by decide +kernel)
theorem iB : Inv pB := inv_of (by decide +kernel)
theorem iC : Inv pC := inv_of (by decide +kernel)

theorem return_one {f} (h : ReturnLaw f) {s} (hi : Inv s) (E frame t) : f E frame t s = onReturn E frame t s := (return_eq hi (h E frame t s hi)).symm
theorem exception_one {f} (h : ExceptionLaw f) {s} (hi : Inv s) (E frame t) : f E frame t s = onException E frame t s := (exception_eq hi (h E frame t s hi)).symm
theorem call_one {f} (h : CallLaw f) {s} (hi : Inv s) (E frame t) : f E frame t s = onCall E frame t s := (call_eq hi (h E frame t s hi)).symm
theorem cCall_one {f} (h : CCallLaw f) {s} (hi : Inv s) (frame t) : f frame t s = onCCall frame t s := (cCall_eq hi (h frame t s hi)).symm
/-- A recursive call counts at once: `ns` is not looked at. -/
def wRt1 (E : Env) (frame : Frame) (t : Num) : H := fun s => let s₀ := { s with timings := s.timings.map fun p => (p.1, { p.2 with ns := 0 }) }; onReturn E frame t s₀
/-- The time goes to the frame that was left without a return. -/
def wRt2 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with
  | c :: _ => if frame ≠ c.frame ∧ frame = E.backOf c.frame then (match pop t s with | (.ok _, s) => pop (.i 0) s | r => r) else onReturn E frame t s
  | [] => onReturn E frame t s
/-- Only the frame on top returns. -/
def wRt3 (E : Env) (frame : Frame) (t : Num) : H := pop t
/-- The parent gets the own time only. -/
def wRt4 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with | c :: l => onReturn E frame t { s with cur := { c with et := .i 0 } :: l } | [] => onReturn E frame t s
/-- The time is always for the frame on top. -/
def wEx1 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with | [] => onException E frame t s | c :: l => (.ok 1, { s with cur := { c with it := c.it.add t } :: l })
/-- The bottom frame returns too. -/
def wEx2 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with | [c] => if c.frame = frame then onException E frame t s else pop t s | _ => onException E frame t s
/-- The time is lost. -/
def wEx3 (E : Env) (frame : Frame) (t : Num) : H := onException E frame (.i 0)
/-- What was left is not noticed. -/
def wCa1 (E : Env) (frame : Frame) (t : Num) : H := push (E.funcOf frame) frame t
/-- `ns` stays. -/
def wCa2 (E : Env) (frame : Frame) (t : Num) : H := fun s => let r := onCall E frame t s; (r.1, { r.2 with timings := r.2.timings.map fun p => (p.1, { p.2 with ns := ((s.timings.get p.1).map (·.ns)).getD 0 }) })
/-- A fake frame is asked for its caller too. -/
def wCa3 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with | c :: _ => if E.backOf frame ≠ c.frame ∧ E.backOf c.frame ≠ E.backOf frame then (.error noUnpack, s) else onCall E frame t s | [] => onCall E frame t s
/-- What was left gets the time. -/
def wCa4 (E : Env) (frame : Frame) (t : Num) : H := fun s => match s.cur with | c :: _ => if E.backOf frame ≠ c.frame ∧ E.backOf c.frame = E.backOf frame then (match pop t s with | (.ok _, s) => onCall E frame (.i 0) s | r => r) else onCall E frame t s | [] => onCall E frame t s
/-- The name of the calling function -/
def wCc1 (frame : Frame) (t : Num) : H := push (E0.funcOf frame) frame t
def wCc2 (frame : Frame) (t : Num) : H := fun s => push ⟨tx "~", 0, s.cName⟩ frame t s
def wCc3 (frame : Frame) (t : Num) : H := fun s => push ⟨[], 0, s.cName⟩ frame (.i 0) s
theorem wRt1_no : ¬ReturnLaw wRt1 := fun h => absurd (return_one h iC E0 (.real 3) (.i 2)) (by decide +kernel)
theorem wRt2_no : ¬ReturnLaw wRt2 := fun h => absurd (return_one h iB E0 (.real 0) (.i 2)) (by decide +kernel)
theorem wRt3_no : ¬ReturnLaw wRt3 := fun h => absurd (return_one h iB E0 (.real 0) (.i 2)) (by decide +kernel)
theorem wRt4_no : ¬ReturnLaw wRt4 := fun h => absurd (return_one h (popped_inv iC (pop_popped iC (.i 1) (by rfl)).choose_spec.2) E0 (.real 1) (.i 2)) (by
  have : (pop_popped iC (.i 1) (by rfl)).choose = (pop (.i 1) pC).2 := (congrArg Prod.snd (pop_popped iC (.i 1) (by rfl)).choose_spec.1).symm
  rw [this]; decide +kernel)
theorem wEx1_no : ¬ExceptionLaw wEx1 := fun h => absurd (exception_one h iB E0 (.real 0) (.i 2)) (by decide +kernel)
theorem wEx2_no : ¬ExceptionLaw wEx2 := fun h => absurd (exception_one h i0 E0 (.real 0) (.i 2)) (by decide +kernel)
theorem wEx3_no : ¬ExceptionLaw wEx3 := fun h => absurd (exception_one h iB E0 (.real 1) (.i 2)) (by decide +kernel)
theorem wCa1_no : ¬CallLaw wCa1 := fun h => absurd (call_one h iB E0 (.real 2) (.i 2)) (by decide +kernel)
theorem wCa2_no : ¬CallLaw wCa2 := fun h => absurd (call_one h iB E0 (.real 3) (.i 2)) (by decide +kernel)
theorem wCa3_no : ¬CallLaw wCa3 := fun h => absurd (call_one h i0 ⟨fun _ => .real 9, E0.code⟩ (.real 0) (.i 2)) (by decide +kernel)
theorem wCa4_no : ¬CallLaw wCa4 := fun h => absurd (call_one h iB E0 (.real 2) (.i 2)) (by decide +kernel)
theorem wCc1_no : ¬CCallLaw wCc1 := fun h => absurd (cCall_one h iB (.real 1) (.i 2)) (by decide +kernel)
theorem wCc2_no : ¬CCallLaw wCc2 := fun h => absurd (cCall_one h iB (.real 1) (.i 2)) (by decide +kernel)
theorem wCc3_no : ¬CCallLaw wCc3 := fun h => absurd (cCall_one h iB (.real 1) (.i 2)) (by decide +kernel)
/-- With what is made up for a frame that was left also charged, time is counted twice. -/
def wTo1 (E : Env) (frame : Frame) (ev : Event) (t : Num) : H := match ev with
  | .ret => fun s => match s.cur with | c :: _ => if frame ≠ c.frame then (match pop t s with | (.ok _, s) => pop t s | r => r) else pop t s | [] => pop t s
  | ev => handle E frame ev t
theorem wTo1_no : ¬TotalLaw wTo1 := fun h => absurd (h E0 (.real 0) .ret (.i 2) pB _ _ ⟨by decide +kernel, fun f e he => (show ∀ p ∈ pB.timings, isI p.2.tt ∧ isI p.2.ct by decide +kernel) _ ((get_mem iB.keys).1 he)⟩ trivial rfl).2 (by decide +kernel)
def wTo2 (E : Env) (frame : Frame) (ev : Event) (t : Num) : H := match ev with | .exception => fun s => (.ok 1, s) | ev => handle E frame ev t
theorem wTo2_no : ¬TotalLaw wTo2 := fun h => absurd (h E0 (.real 1) .exception (.i 2) pB _ _ ⟨by decide +kernel, fun f e he => (show ∀ p ∈ pB.timings, isI p.2.tt ∧ isI p.2.ct by decide +kernel) _ ((get_mem iB.keys).1 he)⟩ trivial rfl).2 (by decide +kernel)
def wTo3 (E : Env) (frame : Frame) (ev : Event) (t : Num) : H := match ev with | .call => fun s => push (E.funcOf frame) frame (.i 0) s | ev => handle E frame ev t
theorem wTo3_no : ¬TotalLaw wTo3 := fun h => absurd (h E0 (.real 3) .call (.i 2) pB _ _ ⟨by decide +kernel, fun f e he => (show ∀ p ∈ pB.timings, isI p.2.tt ∧ isI p.2.ct by decide +kernel) _ ((get_mem iB.keys).1 he)⟩ trivial rfl).2 (by decide +kernel)
end PyLean.CoreLibs.ProfMod
