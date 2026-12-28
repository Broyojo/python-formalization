import PyLean.TextLibs.Bd.Wrong

/-! Wrong commands and events, which the laws for Lib/bdb.py exclude, and what is not true of the real ones -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Bd

open PyLean PyLean.CoreLibs.Cli

/-- A debugger that keeps going, one that quits, one that raises -/
def dGo : Dbg := { fnm := fun a b => a == b, ev := fun _ _ => .yes, doClear := doClear0, user := user0 }
def dQuit : Dbg := { dGo with user := fun _ w => (.ok (), setQuit w) }
def dBoom : Dbg := { dGo with user := fun _ w => (.error ⟨"KeyError", []⟩, w) }

/-! ### stop_here: the law leaves one function -/
theorem stop_only {p q} (L : StopLaw p q) (d f w) : p d f w = stopHere d f w := by
  have a := (L d w).1 f; have b := (stopLaw_proven d w).1 f
  cases h1 : p d f w <;> cases h2 : stopHere d f w <;> simp_all
theorem wrongStop {p} (d f w) (h : (p d f w == stopHere d f w) = false) : ¬StopLaw p skipped := fun L => by rw [stop_only L] at h; simp at h
/-- the line is not looked at -/
theorem stop_wrong1 : ¬StopLaw (fun d f w => stopHere d f { w with stopl := 0 }) skipped := wrongStop dGo 2 { start with stopf := some 2, stopl := 9 } (by decide +kernel)
/-- only after the line -/
theorem stop_wrong2 : ¬StopLaw (fun d f w => stopHere d f { w with stopl := w.stopl + 1 }) skipped := wrongStop dGo 2 { start with stopf := some 2, stopl := 2 } (by decide +kernel)
/-- skip is not looked at -/
theorem stop_wrong3 : ¬StopLaw (fun d f w => stopHere d f { w with skip := [] }) skipped := wrongStop dGo 2 ({ start with skip := [cs "m"] }.setFr 2 fun x => { x with mod := some (cs "m") }) (by decide +kernel)
/-- in the callers too -/
theorem stop_wrong4 : ¬StopLaw (fun d f w => stopHere d f w || w.stopf == (w.fr f).back) skipped := wrongStop dGo 2 { start with stopf := some 1 } (by decide +kernel)

/-! ### The commands -/
structure StopInfo where
  (sf rf : Option Nat) (sl : Int) (q : Bool) (cf : Option Nat) (cl : Option Int) (op : Bool)
  deriving DecidableEq
def stopOf (w : W) : StopInfo := ⟨w.stopf, w.retf, w.stopl, w.quitting, w.cmdf, w.cmdl, w.opcodes⟩
theorem stopsT {w w' sf rf sl cf cl} (S : Stops w w' sf rf sl false cf cl) (h : w.opcodes = false) : stopOf w' = ⟨sf, rf, sl, false, cf, cl, false⟩ := by
  unfold Stops at S; dsimp only at S; rw [if_pos h.symm] at S; rw [S]; rfl
theorem cmd_wrong1 : ¬CommandLaw (fun f l w => setUntil f (some ((l.getD (w.fr f).line))) w) setStep setStepinstr setNext setReturn := fun L => by
  have := stopsT ((L start older_start).1 2) rfl; exact absurd this (by decide +kernel)
/-- step may stop on the same line -/
theorem cmd_wrong2 : ¬CommandLaw setUntil (setStop none none 0 false none none) setStepinstr setNext setReturn := fun L => by
  have := stopsT ((L start older_start).2.2.2.1 2 rfl) rfl; exact absurd this (by decide +kernel)
/-- next stops in the frames below too -/
theorem cmd_wrong3 : ¬CommandLaw setUntil setStep setStepinstr (fun f w => setStop none none 0 false (some f) (some (w.fr f).line) w) setReturn := fun L => by
  have := stopsT ((L start older_start).2.2.2.2.2.1 2) rfl; exact absurd this (by decide +kernel)
/-- return stops in the frame itself -/
theorem cmd_wrong4 : ¬CommandLaw setUntil setStep setStepinstr setNext (fun f w => setStop (some f) (some f) 0 false none none w) := fun L => by
  have := stopsT ((L start older_start).2.2.2.2.2.2.2 2 rfl) rfl; exact absurd this (by decide +kernel)
/-- stepinstr leaves f_trace_opcodes as it is -/
theorem cmd_wrong5 : ¬CommandLaw setUntil setStep (fun w => { setStepinstr w with fr := w.fr }) setNext setReturn := fun L => by
  have S := (L start older_start).2.2.2.2.1
  unfold Stops at S; dsimp only at S; rw [if_neg (by decide)] at S
  obtain ⟨F, e, H⟩ := S
  have h1 := (H 2).1 (.here 2)
  have : F = start.fr := (congrArg W.fr e).symm
  rw [this] at h1; have := congrArg Fr.ops h1; revert this; decide
def wT : W := { start with fr := fun f => { start.fr f with trace := true }, saved := [(1, false, true)] }
theorem older_T : Older wT := fun f g h => older_start f g h
/-- The frames 0, 1, 2: is there a trace function, are lines and opcodes traced -/
def framesOf (w : W) : List (Bool × Bool × Bool) := [0, 1, 2].map fun f => ((w.fr f).trace, (w.fr f).lns, (w.fr f).ops)
def contT (w : W) : Bool := decide (framesOf w = [(true, true, false), (false, false, true), (false, true, false)]) && w.on.isNone && w.saved.isEmpty && w.stopl == -1 && w.stopf == some 0
theorem contT_ok {co qu} (L : ContinueLaw co qu) : contT (co (some 2) wT) = true := by
  obtain ⟨w1, S, _, h⟩ := L.1 (some 2) wT older_T (by decide)
  obtain ⟨F, e, H⟩ := h rfl
  unfold Stops at S; dsimp only at S; rw [if_pos (by decide)] at S
  subst S
  have t2 : Till wT wT.bot (some 2) 2 := .here 2
  have t1 : Till wT wT.bot (some 2) 1 := .back _ _ (by decide) (.here 1)
  have f2 := (H 2).1 ⟨t2, by decide⟩; have f1 := (H 1).1 ⟨t1, by decide⟩; have f0 := (H 0).2 fun h => h.2 rfl
  have fo : framesOf (co (some 2) wT) = [(true, true, false), (false, false, true), (false, true, false)] := by
    rw [e]; show [((F 0).trace, (F 0).lns, (F 0).ops), ((F 1).trace, (F 1).lns, (F 1).ops), ((F 2).trace, (F 2).lns, (F 2).ops)] = _
    rw [f0, f1, f2]; decide +kernel
  unfold contT; rw [fo, e]
  exact (show (decide (([(true, true, false), (false, false, true), (false, true, false)] : List (Bool × Bool × Bool)) = [(true, true, false), (false, false, true), (false, true, false)]) && !false && ([] : List (Nat × Bool × Bool)).isEmpty && ((-1 : Int) == -1) && (wT.bot == some 0)) = true by decide +kernel)
theorem wrongCont {co} (h : contT (co (some 2) wT) = false) : ¬ContinueLaw co setQuit := fun L => by rw [contT_ok L] at h; cases h
/-- the frames keep their trace function -/
theorem cont_wrong1 : ¬ContinueLaw (fun c w => { setContinue c w with fr := w.fr }) setQuit := wrongCont (by decide +kernel)
/-- the bottom frame loses its own too -/
theorem cont_wrong2 : ¬ContinueLaw (fun c w => { setContinue c { w with bot := none } with bot := w.bot, stopf := w.bot }) setQuit := wrongCont (by decide +kernel)
/-- the tracing goes on -/
theorem cont_wrong3 : ¬ContinueLaw (fun c w => { setContinue c w with on := w.on }) setQuit := wrongCont (by decide +kernel)
theorem quit_wrong1 : ¬ContinueLaw setContinue (fun w => { w with quitting := true }) := fun L => by
  have := congrArg W.on (L.2 start); revert this; decide

/-! ### The events: `Asks` leaves one outcome -/
theorem asks_only {d c w r} (h : Asks d c w r) : r = bnd (d.go c w) fun _ w => ifQuit (restartEv w) := by
  have : d.go c w = d.user c { w with log := w.log ++ [c] } := rfl
  rw [this]
  cases h with
  | raises e w1 h => rw [h]; rfl
  | quits w1 h q => rw [h]; dsimp only [bnd]; unfold ifQuit; rw [restart_quit, if_pos q]; rfl
  | goes w1 h q => rw [h]; dsimp only [bnd]; unfold ifQuit; rw [restart_quit, if_neg (by simp [q])]
def outOf (r : R Bool) : Option Bool × String × List Call := (match r.1 with | .ok b => some b | .error _ => none, match r.1 with | .ok _ => "" | .error e => e.cls, r.2.log)
/-- Stepping, on another line than that of the command -/
theorem below2 (d : Dbg) : Below d start 2 := ⟨fun ⟨n, p, h, _⟩ => (by cases h), .inl rfl⟩
theorem lineT {p} (L : LineLaw p) (d : Dbg) : p d 2 start = bnd (d.go (.line 2) start) fun _ w => ifQuit (restartEv w) := asks_only (((L d 2 start).1 (below2 d)).1 fun h => by cases h.1)
def wC : W := { start with cmdf := some 2, cmdl := some 2 }
theorem lineT2 {p} (L : LineLaw p) : (p dGo 2 wC).2.log = [] := by
  obtain ⟨w1, N, _, h⟩ := ((L dGo 2 wC).1 ⟨fun ⟨n, p, h, _⟩ => (by cases h), .inl rfl⟩).2 ⟨rfl, rfl⟩
  rw [h (by decide +kernel)]
  obtain ⟨c, rfl, _⟩ := N; rfl
/-- on the line of the command too -/
theorem line_wrong1 : ¬LineLaw fun d f w => dispatchLine d f { w with cmdf := none } := fun L => by have := lineT2 L; revert this; decide +kernel
/-- quitting is seen at the next event only -/
theorem line_wrong2 : ¬LineLaw fun d f w => match dispatchLine d f w with | (.error ⟨"BdbQuit", _⟩, w) => (.ok true, w) | r => r := fun L => by
  have := congrArg outOf (lineT L dQuit); revert this; decide +kernel
/-- the user is not asked -/
theorem line_wrong3 : ¬LineLaw fun d f w => (.ok true, w) := fun L => by have := congrArg outOf (lineT L dGo); revert this; decide +kernel
/-- what a user method raises is lost -/
theorem line_wrong4 : ¬LineLaw fun d f w => match dispatchLine d f w with | (.error _, w) => (.error quit, w) | r => r := fun L => by
  have := congrArg outOf (lineT L dBoom); revert this; decide +kernel
theorem opcode_wrong1 : ¬OpcodeLaw fun d f w => dispatchLine d f w := fun L => by have := congrArg outOf (asks_only (L dGo 2 start)); revert this; decide +kernel
theorem opcode_wrong2 : ¬OpcodeLaw fun d f w => (d.go (.opcode f) w).1 |> fun _ => (.ok true, (d.go (.opcode f) w).2) := fun L => by have := congrArg outOf (asks_only (L dQuit 2 start)); revert this; decide +kernel
theorem opcode_wrong3 : ¬OpcodeLaw fun d f w => if stopHere d f w = true then dispatchOpcode d f w else (.ok true, w) := fun L => by
  have := congrArg outOf (asks_only (L dGo 2 { start with stopf := some 1 })); revert this; decide +kernel
/-- the first call is told to the user -/
theorem call_wrong1 : ¬CallLaw fun d f a w => dispatchCall d f a { w with bot := some (w.bot.getD 0) } := fun L => by
  have := (L dGo 2 none { start with bot := none }).1 rfl
  have := congrArg outOf this; revert this; decide +kernel
theorem not_any : ¬(Below dGo { start with stopf := some 1 } 2 ∨ Any { start with stopf := some 1 } 2) := by
  rintro (h | ⟨l, h, _⟩)
  · rcases h.2 with h | h
    · cases h
    · cases h.1
  · cases h
/-- a frame where nothing can happen is traced -/
theorem call_wrong2 : ¬CallLaw fun d f a w => match dispatchCall d f a w with | (.ok _, w) => (.ok true, w) | r => r := fun L => by
  obtain ⟨w1, _, h, _⟩ := (L dGo 2 none { start with stopf := some 1 }).2 (by decide)
  have t := congrArg (fun r : R Bool => (outOf r).1) (h not_any)
  have t : (outOf (match dispatchCall dGo 2 none { start with stopf := some 1 } with | (.ok _, w) => ((.ok true, w) : R Bool) | r => r)).1 = some false := t
  revert t; decide +kernel
/-- generators are told of always -/
theorem call_wrong3 : ¬CallLaw fun d f a w => match dispatchCall d f a w with | (.ok b, w') => if stopHere d f w = true ∧ w'.log = [] then d.go (.call f a) w' |> fun r => (.ok b, r.2) else (.ok b, w') | r => r := fun L => by
  have B : Below dGo ({ start with stopf := some 2 }.setFr 2 fun x => { x with code := { codeA with gen := true } }) 2 := ⟨fun ⟨n, p, h, _⟩ => (by cases h), .inr ⟨rfl, by decide, by decide⟩⟩
  obtain ⟨w1, N, _, h⟩ := (L dGo 2 none ({ start with stopf := some 2 }.setFr 2 fun x => { x with code := { codeA with gen := true } })).2 (by decide)
  have := congrArg (fun r : R Bool => r.2.log) ((h (.inl B)).1 ⟨by decide, rfl⟩)
  have hl : w1.log = [] := by obtain ⟨c, rfl, _⟩ := N; rfl
  dsimp only at this; rw [hl] at this; revert this; decide +kernel
def retOf (r : R Bool) : Option Nat × Option Nat × Bool × List Call := (r.2.stopf, r.2.returning, (r.2.fr 1).trace, r.2.log)
/-- Frame 2 returns after a `next` in it. -/
theorem retT {p} (L : ReturnLaw p) : retOf (p dGo 2 (cs "v") { start with stopf := some 2 }) = (none, none, true, [.ret 2 (cs "v")]) := by
  have B : Below dGo { start with stopf := some 2 } 2 := ⟨fun ⟨n, p, h, _⟩ => (by cases h), .inr ⟨rfl, by decide, by decide⟩⟩
  have h := ((L dGo 2 (cs "v") { start with stopf := some 2 }).2 (.inl B)).2 fun h => by have := h.2; revert this; decide +kernel
  obtain ⟨w1, h1, _, _, h2⟩ := h.2 rfl fun a b h => older_start a b h
  have S := h1 ⟨rfl, by decide⟩
  unfold Stops at S; dsimp only at S; rw [if_pos (by rfl)] at S
  subst S
  obtain ⟨w2, ⟨F, e, H⟩, e2⟩ := h2 (by decide)
  have f1 := (H 1).1 ⟨rfl, rfl, by decide⟩
  rw [e2, e]; unfold retOf; dsimp only; rw [f1]; rfl
theorem wrongRet {p} (h : decide (retOf (p dGo 2 (cs "v") { start with stopf := some 2 }) = (none, none, true, [.ret 2 (cs "v")])) = false) : ¬ReturnLaw p := fun L => by rw [retT L] at h; simp at h
/-- the caller is not traced -/
theorem ret_wrong1 : ¬ReturnLaw fun d f v w => match dispatchReturn d f v w with | (r, x) => (r, { x with fr := w.fr }) := wrongRet (by decide +kernel)
/-- it waits for this frame still -/
theorem ret_wrong2 : ¬ReturnLaw fun d f v w => match dispatchReturn d f v w with | (r, x) => (r, { x with stopf := w.stopf }) := wrongRet (by decide +kernel)
/-- frame_returning stays -/
theorem ret_wrong3 : ¬ReturnLaw fun d f v w => match dispatchReturn d f v w with | (r, x) => (r, { x with returning := some f }) := wrongRet (by decide +kernel)
def stopIt : Exc := ⟨cs "StopIteration", false⟩
/-- the StopIteration of a `yield from` is told -/
theorem exc_wrong1 : ¬ExcLaw fun d f e w => dispatchExc d f { e with tb := true } w := fun L => by
  have := (L dGo 2 stopIt (start.setFr 2 fun x => { x with code := { codeA with gen := true } })).2 (by
    rintro (h | h)
    · exact h.2 ⟨rfl, rfl, rfl⟩
    · exact h.1 ⟨fun ⟨n, p, h, _⟩ => (by cases h), .inl rfl⟩)
  have := congrArg outOf this; revert this; decide +kernel
/-- a generator that ends is not told of when the debugger waits in it -/
theorem exc_wrong2 : ¬ExcLaw fun d f e w => if stopHere d f w = true then dispatchExc d f e w else (.ok true, w) := fun L => by
  have := asks_only ((L dGo 1 stopIt ({ start with stopf := some 2 }.setFr 2 fun x => { x with code := { codeA with gen := true } })).1 (.inr ⟨fun h => (by
    rcases h.2 with h | h
    · cases h
    · cases h.1), ⟨2, rfl, by decide, rfl⟩, .inl rfl⟩))
  have := congrArg outOf this; revert this; decide +kernel
/-- all exceptions are told -/
theorem exc_wrong3 : ¬ExcLaw fun d f e w => bnd (d.go (.exc f e) w) fun _ w => ifQuit (restartEv w) := fun L => by
  have := (L dGo 2 stopIt { start with stopf := some 1 }).2 (by
    rintro (h | h)
    · rcases h.1.2 with h | h
      · cases h
      · cases h.1
    · obtain ⟨s, h1, _, h2⟩ := h.2.1; cases h1; revert h2; decide)
  have := congrArg outOf this; revert this; decide +kernel

/-! ### trace_dispatch -/
theorem traceT {p} (L : TraceLaw p) (d : Dbg) : (p d 2 .opcode start).2.enter = (traceDispatch d 2 .opcode start).2.enter ∧ (p d 2 .line { start with quitting := true }) = (.ok false, { start with quitting := true, enter := none }) := by
  refine ⟨?_, (L d 2 .line { start with quitting := true }).1 rfl⟩
  have a := (L d 2 .opcode start).2 rfl; have b := (traceLaw_proven d 2 .opcode start).2 rfl
  revert a b
  generalize handler d 2 { start with enter := some 2 } .opcode = z
  obtain ⟨z, w1⟩ := z
  cases z <;> (intro a b; rw [a, b])
/-- enterframe goes back in each case: the repair of python/cpython#160644 -/
theorem trace_wrong1 : ¬TraceLaw fun d f e w => match traceDispatch d f e w with | (r, x) => (r, { x with enter := none }) := fun L => by
  have := (traceT L dBoom).1; revert this; decide +kernel
/-- after set_quit the events are told still -/
theorem trace_wrong2 : ¬TraceLaw fun d f e w => traceDispatch d f e { w with quitting := false } := fun L => by
  have := congrArg outOf (traceT L dGo).2; revert this; decide +kernel
/-- the frame stays as enterframe -/
theorem trace_wrong3 : ¬TraceLaw fun d f e w => match traceDispatch d f e w with | (r, x) => (r, { x with enter := some f }) := fun L => by
  have := (traceT L dGo).1; revert this; decide +kernel
/-- After an event the debugger is in no frame. Not when a user method raises, or BdbQuit comes: enterframe stays, and set_trace does nothing from then on. -/
def FrameLeft (p : Dbg → Nat → Event → W → R Bool) : Prop := ∀ d f e w, (p d f e w).2.enter = none
theorem frameLeft_refuted : ¬FrameLeft traceDispatch := fun L => by have := L dQuit 2 .line start; revert this; decide +kernel

/-! ### The stack and the texts -/
theorem climb_det {w o l b l' b'} (h : Climb w o l b) (g : Climb w o l' b') : l = l' ∧ b = b' := by
  induction h generalizing l' b' with
  | out => cases g; exact ⟨rfl, rfl⟩
  | bot f h => cases g with | bot => exact ⟨rfl, rfl⟩ | up _ _ _ h2 => exact absurd h h2
  | up f l b h _ ih => cases g with
    | bot _ h2 => exact absurd h2 h
    | up _ l2 b2 _ g => obtain ⟨rfl, rfl⟩ := ih g; exact ⟨rfl, rfl⟩
/-- A function with the law is `get_stack`. -/
theorem stack_only {p} (L : StackLaw p) (o t w) (O : Older w) : p o t w = getStack o t w := by
  obtain ⟨l, b, t', C, h, e⟩ := L o t w O
  obtain ⟨l2, b2, t2, C2, h2, e2⟩ := stackLaw_proven o t w O
  obtain ⟨rfl, rfl⟩ := climb_det C C2
  have : t' = t2 := by
    rcases h with ⟨f, m, h, h'⟩ | ⟨h, h'⟩ <;> rcases h2 with ⟨f2, m2, h2, h2'⟩ | ⟨h2, h2'⟩
    · rw [h'] at h2'; cases h2'; rfl
    · exact absurd h (h2 _ _ _ h')
    · exact absurd h2 (h _ _ _ h2')
    · rw [h', h2']
  rw [e, e2, this]
theorem wrongStack {p} (o t) (h : decide (p o t start = getStack o t start) = false) : ¬StackLaw p := fun L => by rw [stack_only L o t start older_start] at h; simp at h
/-- the newest frame first -/
theorem stack_wrong1 : ¬StackLaw fun o t w => ((getStack o t w).1.reverse, (getStack o t w).2) := wrongStack (some 2) [] (by decide +kernel)
/-- the frame twice when the traceback starts in it -/
theorem stack_wrong2 : ¬StackLaw fun o t w => ((upFrames (fuel o) o w).1.reverse ++ t, (upFrames (fuel o) o w).1.length - 1) := wrongStack (some 2) [(2, 1), (1, 1)] (by decide +kernel)
/-- the index of the last entry always -/
theorem stack_wrong3 : ¬StackLaw fun o t w => ((getStack o t w).1, (getStack o t w).1.length - 1) := wrongStack (some 2) [(1, 1)] (by decide +kernel)
theorem entryT {p} (L : EntryLaw p) : isOk (p 2 none none (cs ": ") start) (cs "/a.py(None)f(): Warning: lineno is None") = true ∧ isOk (p 2 (some 9) (some (cs "7")) (cs ": ") start) (cs "/a.py(9)f()->7") = true := by
  have nA : name start (start.fr 2).code.file = fA := by decide +kernel
  have cn : (start.fr 2).code.name = cs "f" := by decide +kernel
  refine ⟨?_, ?_⟩
  · obtain ⟨w1, nm, ret, _, h1, h2, h3, _⟩ := L 2 none none (cs ": ") start
    rw [h3 rfl, nA]
    rcases h1 with ⟨h, _⟩ | ⟨_, rfl⟩
    · rw [cn] at h; exact absurd h (by decide)
    · rcases h2 with ⟨_, rfl⟩ | ⟨r, h, _⟩
      · rw [cn]; exact isOk_ok (w := w1) (congrArg (fun t => (Except.ok t, w1)) (show fA ++ cs "(" ++ cs "None" ++ cs ")" ++ cs "f" ++ cs "()" ++ [] ++ cs ": " ++ cs "Warning: lineno is None" = cs "/a.py(None)f(): Warning: lineno is None" by decide +kernel))
      · cases h
  · obtain ⟨w1, nm, ret, _, h1, h2, _, _, h3⟩ := L 2 (some 9) (some (cs "7")) (cs ": ") start
    rw [(h3 9 rfl (by decide +kernel)).2 (by rintro ⟨x, _, h, _⟩; rw [nA] at h; revert h; rw [show (start.files fA)[(9 : Int).toNat - 1]? = none by decide +kernel]; intro h; cases h), nA]
    rcases h1 with ⟨h, _⟩ | ⟨_, rfl⟩
    · rw [cn] at h; exact absurd h (by decide)
    · rcases h2 with ⟨h, _⟩ | ⟨r, h, rfl⟩
      · cases h
      · cases h; rw [cn]; exact isOk_ok (w := w1) (congrArg (fun t => (Except.ok t, w1)) (show fA ++ cs "(" ++ num 9 ++ cs ")" ++ cs "f" ++ cs "()" ++ (cs "->" ++ cs "7") = cs "/a.py(9)f()->7" by decide +kernel))
theorem entry_wrong1 : ¬EntryLaw fun f l rv pre w => formatEntry f l none pre w := fun L => by have := (entryT L).2; revert this; decide +kernel
/-- a line of any length is written into the text -/
theorem entry_wrong4 : ¬EntryLaw fun f l rv pre w => match formatEntry f l rv pre w with | (.error _, x) => (.ok (num (l.getD 0)), x) | r => r := fun L => by
  obtain ⟨w1, nm, ret, _, _, _, _, h, _⟩ := L 2 (some (10 ^ 4300)) none (cs ": ") start
  have h := h _ rfl (by decide +kernel)
  try dsimp only at h
  split at h
  · cases h
  · next h1 => exact h1 _ _ h
theorem entry_wrong2 : ¬EntryLaw fun f l rv pre w => formatEntry f (some (l.getD 0)) rv pre w := fun L => by have := (entryT L).1; revert this; decide +kernel
theorem entry_wrong3 : ¬EntryLaw fun f l rv pre w => ((formatEntry f l rv pre w).1.map (cs "/a.py" ++ ·), w) := fun L => by have := (entryT L).2; revert this; decide +kernel
instance : DecidableEq (Except E T) := fun a b => match a, b with
  | .ok x, .ok y => if h : x = y then .isTrue (by rw [h]) else .isFalse (fun e => h (by injection e))
  | .error x, .error y => if h : x = y then .isTrue (by rw [h]) else .isFalse (fun e => h (by injection e))
  | .ok _, .error _ => .isFalse (fun e => by cases e)
  | .error _, .ok _ => .isFalse (fun e => by cases e)
instance (b : BP) : Decidable (TooLong b) := by unfold TooLong; infer_instance
/-- number 12, temporary, disabled, ignored twice, hit once -/
def b12 : BP := { file := fA, line := 3, temp := true, enabled := false, ignore := 2, hits := 1, number := 12 }
theorem formatT {p q} (L : FormatLaw p q) : p b12 = .ok (cs "12  breakpoint   del  no    at /a.py:3\n\tignore next 2 hits\n\tbreakpoint already hit 1 time") := by
  obtain ⟨pad, l1, l2, l3, h1, h2, h3, h4, h5, e⟩ := (L b12).2.1 (by decide +kernel)
  have hp : pad = [32, 32] := by
    have h2 : pad.length = 2 := h2.trans (by decide +kernel)
    match pad, h2 with
    | [a, b], _ => rw [h1 a (by simp), h1 b (by simp)]
  subst hp
  have : l1 = [] := by rcases h3 with ⟨_, h⟩ | ⟨c, h, _⟩; exact h; cases h
  subst this
  have : l2 = [cs "\tignore next 2 hits"] := by rcases h4 with ⟨h, _⟩ | ⟨_, h⟩; cases h; rw [h]; decide +kernel
  subst this
  have : l3 = [cs "\tbreakpoint already hit 1 time"] := by rcases h5 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩; cases h; exact h; exact absurd h (by decide)
  subst this
  rw [e]; decide +kernel
theorem format_wrong1 : ¬FormatLaw (fun b => bpformat { b with enabled := true }) bpstr := fun L => by have := formatT L; revert this; decide +kernel
/-- an int of any length is written into the text -/
theorem format_wrong4 : ¬FormatLaw (fun b => .ok (bpText b)) bpstr := fun L => by have := (L { b12 with line := 10 ^ 4300 }).1 (by decide +kernel); cases this
theorem format_wrong5 : ¬FormatLaw bpformat (fun b => .ok (cs "breakpoint " ++ num b.number ++ cs " at " ++ b.file ++ cs ":" ++ num b.line)) := fun L => by
  have := (L { b12 with line := 10 ^ 4300 }).2.2; rw [if_pos (by decide +kernel)] at this; cases this
theorem format_wrong2 : ¬FormatLaw (fun b => bpformat { b with hits := if b.hits = 0 then 0 else 2 }) bpstr := fun L => by have := formatT L; revert this; decide +kernel
theorem format_wrong3 : ¬FormatLaw (fun b => bpformat { b with ignore := 0 }) bpstr := fun L => by have := formatT L; revert this; decide +kernel
end PyLean.TextLibs.Bd
