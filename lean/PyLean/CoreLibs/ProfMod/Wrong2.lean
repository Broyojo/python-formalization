import PyLean.CoreLibs.ProfMod.Wrong

/-! Lib/profile.py: wrong dispatchers, starts, ends, runs, reports, and calibrations. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ProfMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
abbrev Log := List Txt
/-- Clocks that keep a log; the timer of tuples gives `n` items. -/
def TL (n : Nat) : Timers Log := { cpu := fun w => (.ok (.i (100 + w.length)), w ++ [tx "cpu"]), scalar := fun w => (.ok (.i (10 * w.length)), w ++ [tx "timer"])
                                   parts := fun w => (.ok (([.i (10 * w.length), .i 3, .i 5] : List Num).take n), w ++ [tx "timer"]), sum := fun l => l.foldl Num.add (.i 0) }
/-- The first reading is good, and the second fails. -/
def TF : Timers Log := { TL 2 with scalar := fun w => if w = [] then (.ok (.i 50), [tx "timer"]) else (.error (.ext 4), w ++ [tx "timer"]) }
def TX : Timers Log := { TL 2 with scalar := fun w => (.error (.ext 4), w ++ [tx "timer"]), parts := fun w => (.error (.ext 4), w ++ [tx "timer"]) }

theorem dispatch_one {how} {f : Disp} (h : DispatchLaw how f) {T : Timers Log} {c E frame ev s w} (hi : Inv s) (hc : how = .all → c = .two ∨ c = .many) : f T c E frame ev s w = traceWith (how.now T c) E frame ev s w :=
  (trace_eq (rd := fun w r v => Reads T (decide (c = .cpu)) w how r v) (fun w => reads_way T c how hc w) (fun _ _ _ _ _ => reads_fun T) hi (h _ T c E frame ev s w hi hc).1).symm
/-- The bias is added. -/
def wTr1 (how : How) : Disp := fun T c E frame ev s w => let r := traceWith (how.now T c) E frame ev { s with bias := (Num.i 0).sub s.bias } w; (r.1, ({ r.2.1 with bias := s.bias }, r.2.2))
/-- The clock is read once. -/
def wTr2 (how : How) : Disp := fun T c E frame ev s w => match how.now T c w with
  | (.error e, w) => (.error e, (s, w))
  | (.ok x, w) => match handle E frame ev ((x.sub s.t).sub s.bias) (match ev with | .cCall (.ok n) => { s with cName := n } | _ => s) with
    | (.error e, s) => (.error e, (s, w))
    | (.ok _, s) => (.ok (), ({ s with t := x }, w))
/-- The name of the C function is not kept. -/
def wTr3 (how : How) : Disp := fun T c E frame ev s w => let r := traceWith (how.now T c) E frame ev s w; (r.1, ({ r.2.1 with cName := s.cName }, r.2.2))
/-- `t` is taken off the second reading. -/
def wTr4 (how : How) : Disp := fun T c E frame ev s w => match how.now T c w with
  | (.ok x, _) => let r := traceWith (how.now T c) E frame ev s w; (r.1, ({ r.2.1 with t := r.2.1.t.sub ((x.sub s.t).sub s.bias) }, r.2.2))
  | _ => traceWith (how.now T c) E frame ev s w
/-- The clock in the way of another dispatcher -/
def wTr5 (how : How) : Disp := fun T c => traceWith (how.now T c)
def pBias : Prof := { pB with bias := .i 1 }
theorem iBias : Inv pBias := ⟨iB.keys, iB.callers, iB.there, iB.depth⟩
abbrev ev0 : Event := .cCall (.ok (tx "len"))
theorem wTr1_no : ¬DispatchLaw .num (wTr1 .num) ∧ ¬DispatchLaw .mac (wTr1 .mac) ∧ ¬DispatchLaw .two (wTr1 .two) ∧ ¬DispatchLaw .all (wTr1 .all) :=
  ⟨fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iBias (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iBias (by simp)) (by decide +kernel),
   fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iBias (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iBias (by simp)) (by decide +kernel)⟩
theorem wTr2_no : ¬DispatchLaw .num (wTr2 .num) ∧ ¬DispatchLaw .mac (wTr2 .mac) ∧ ¬DispatchLaw .two (wTr2 .two) ∧ ¬DispatchLaw .all (wTr2 .all) :=
  ⟨fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel),
   fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel)⟩
theorem wTr3_no : ¬DispatchLaw .num (wTr3 .num) ∧ ¬DispatchLaw .mac (wTr3 .mac) ∧ ¬DispatchLaw .two (wTr3 .two) ∧ ¬DispatchLaw .all (wTr3 .all) :=
  ⟨fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel),
   fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel)⟩
theorem wTr4_no : ¬DispatchLaw .num (wTr4 .num) ∧ ¬DispatchLaw .mac (wTr4 .mac) ∧ ¬DispatchLaw .two (wTr4 .two) ∧ ¬DispatchLaw .all (wTr4 .all) :=
  ⟨fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := [[]]) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := [[]]) iB (by simp)) (by decide +kernel),
   fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := [[]]) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .two) (E := E0) (frame := .real 1) (ev := ev0) (w := [[]]) iB (by simp)) (by decide +kernel)⟩
theorem wTr5_no : ¬DispatchLaw .num (wTr5 .mac) ∧ ¬DispatchLaw .mac (wTr5 .num) ∧ ¬DispatchLaw .two (wTr5 .all) ∧ ¬DispatchLaw .all (wTr5 .two) :=
  ⟨fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 2) (c := .scalar) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel),
   fun h => absurd (dispatch_one h (T := TL 3) (c := .many) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel), fun h => absurd (dispatch_one h (T := TL 3) (c := .many) (E := E0) (frame := .real 1) (ev := ev0) (w := []) iB (by simp)) (by decide +kernel)⟩

/-! ### Made-up frames, the end, the start -/

theorem sim_one {f} (h : SimLaw f) {s} (hi : Inv s) (name) : f name s = simulateCall name s := (sim_eq hi (h name s hi)).symm
theorem cmd_one {f} (h : CmdLaw f) {s} (hi : Inv s) (cmd) : f cmd s = setCmd cmd s := (cmd_eq hi (h cmd s hi)).symm
theorem complete_one {f} (h : CompleteLaw @f) {s} (hi : Inv s) (T : Timers Log) (w) : f T s w = cmdComplete T s w := (complete_eq T hi (h _ T s w hi)).symm
theorem create_one {f} (h : CreateLaw @f) {s} (hi : Inv s) (T : Timers Log) (w) : f T s w = createStats T s w := (create_eq T hi (h _ T s w hi)).symm
theorem new_one {f} (h : NewLaw @f) (T : Timers Log) (cls timer bias w) : f T cls timer bias w = newProfile T cls timer bias w := (new_eq' T (h _ T cls timer bias w).1).symm
/-- No caller -/
def wSi1 (name : Txt) : H := fun s => push ⟨tx "profile", 0, name⟩ (.fake s.nextId ⟨tx "profile", 0, name, 0⟩ .none) (.i 0) { s with nextId := s.nextId + 1 }
/-- The very frame that is on top -/
def wSi2 (name : Txt) : H := fun s => push ⟨tx "profile", 0, name⟩ (match s.cur with | [] => .none | c :: _ => c.frame) (.i 0) { s with nextId := s.nextId + 1 }
/-- No entry -/
def wSi3 (name : Txt) : H := fun s => ((simulateCall name s).1, { (simulateCall name s).2 with timings := s.timings })
def wCm1 (cmd : Txt) (s : Prof) : R Unit × Prof := ((simulateCall cmd { s with cmd := cmd }).1.map fun _ => (), (simulateCall cmd { s with cmd := cmd }).2)
def wCm2 (cmd : Txt) (s : Prof) : R Unit × Prof := ((setCmd cmd s).1, { (setCmd cmd s).2 with cmd := s.cmd })
def wCm3 (cmd : Txt) (s : Prof) : R Unit × Prof := match s.cur with | [_] => (.ok (), { s with cmd := cmd }) | _ => setCmd cmd s
/-- Every frame gets the time. -/
def wCo1 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match getTime T s.clock w with
  | (.ok x, w) => let t := x.sub s.t; let go := Nat.rec (motive := fun _ => Prof → Prof) id (fun _ g s => match s.cur with | _ :: _ :: _ => g (pop t s).2 | _ => s) s.cur.length s
                  (match getTime T s.clock w with | (.ok y, w) => (.ok (), ({ go with t := y.sub (.i 0) }, w)) | (.error e, w) => (.error e, (go, w)))
  | (.error e, w) => (.error e, (s, w))
/-- Only the frame on top returns. -/
def wCo2 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match getTime T s.clock w with
  | (.ok x, w) => (match getTime T s.clock w with | (.ok y, w) => (.ok (), ({ (pop (x.sub s.t) s).2 with t := y }, w)) | (.error e, w) => (.error e, ((pop (x.sub s.t) s).2, w)))
  | (.error e, w) => (.error e, (s, w))
/-- The time that no frame got is lost. -/
def wCo3 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match getTime T s.clock w with
  | (.ok x, _) => let r := cmdComplete T s w; if s.cur.length = 1 then (r.1, ({ r.2.1 with t := r.2.1.t.add (x.sub s.t) }, r.2.2)) else r
  | _ => cmdComplete T s w
def wCr1 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := (.ok (), (snapshot s, w))
def wCr2 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := cmdComplete T (snapshot s) w
/-- The snapshot also after an exception -/
def wCr3 {ω : Type} (T : Timers ω) (s : Prof) (w : ω) : R Unit × (Prof × ω) := let r := cmdComplete T s w; (r.1, (snapshot r.2.1, r.2.2))
def wSn1 (s : Prof) : Prof := { s with stats := some (s.timings.map fun p => (p.1, { snapEntry p.2 with nc := p.2.cc })) }
def wSn2 (s : Prof) : Prof := { s with stats := some (s.timings.map fun p => (p.1, { snapEntry p.2 with callers := [] })) }
def wSn3 (s : Prof) : Prof := { snapshot s with stats := some ((s.stats.getD []) ++ ((snapshot s).stats.getD [])) }
def wNw1 {ω : Type} (T : Timers ω) (cls : Num) (timer : TimerArg) (bias : Option Num) (w : ω) : R Prof × ω := newProfile T cls timer none w
def wNw2 {ω : Type} (T : Timers ω) (cls : Num) (timer : TimerArg) (bias : Option Num) (w : ω) : R Prof × ω := ((newProfile T cls timer bias w).1.map fun s => if s.clock = .many then { s with clock := .two } else s, (newProfile T cls timer bias w).2)
/-- The timer is not tried first. -/
def wNw3 {ω : Type} (T : Timers ω) (cls : Num) (timer : TimerArg) (bias : Option Num) (w : ω) : R Prof × ω := match timer with
  | .scalar => (match T.scalar w with | (.ok x, w) => ((newProfile T cls .off bias w).1.map fun s => { s with clock := .scalar, t := x }, w) | (.error e, w) => (.error e, w))
  | _ => newProfile T cls timer bias w
theorem wSi1_no : ¬SimLaw wSi1 := fun h => absurd (sim_one h iA (tx "x")) (by decide +kernel)
theorem wSi2_no : ¬SimLaw wSi2 := fun h => absurd (sim_one h iA (tx "x")) (by decide +kernel)
theorem wSi3_no : ¬SimLaw wSi3 := fun h => absurd (sim_one h iA (tx "x")) (by decide +kernel)
theorem wCm1_no : ¬CmdLaw wCm1 := fun h => absurd (cmd_one h iA (tx "x")) (by decide +kernel)
theorem wCm2_no : ¬CmdLaw wCm2 := fun h => absurd (cmd_one h i0 (tx "x")) (by decide +kernel)
theorem wCm3_no : ¬CmdLaw wCm3 := fun h => absurd (cmd_one h i0 (tx "x")) (by decide +kernel)
theorem wCo1_no : ¬CompleteLaw @wCo1 := fun h => absurd (complete_one h iB (TL 2) [[]]) (by decide +kernel)
theorem wCo2_no : ¬CompleteLaw @wCo2 := fun h => absurd (complete_one h iB (TL 2) [[]]) (by decide +kernel)
theorem wCo3_no : ¬CompleteLaw @wCo3 := fun h => absurd (complete_one h i0 (TL 2) [[]]) (by decide +kernel)
theorem wCr1_no : ¬CreateLaw @wCr1 := fun h => absurd (create_one h iB (TL 2) []) (by decide +kernel)
theorem wCr2_no : ¬CreateLaw @wCr2 := fun h => absurd (create_one h iB (TL 2) []) (by decide +kernel)
theorem wCr3_no : ¬CreateLaw @wCr3 := fun h => absurd (create_one h iB TX []) (by decide +kernel)
/-- `f` has called `g`, and `g` has returned. -/
def pD : Prof := (onReturn E0 (.real 1) (.i 3) pB).2
theorem iD : Inv pD := inv_of (by decide +kernel)
/-- A recursion that has ended half: `f` was called twice, and once with an end. -/
def pR : Prof := (onReturn E0 (.real 3) (.i 3) pC).2
theorem iR : Inv pR := inv_of (by decide +kernel)
theorem wSn1_no : ¬SnapLaw wSn1 := fun h => absurd (snap_one h iR) (by decide +kernel)
theorem wSn2_no : ¬SnapLaw wSn2 := fun h => absurd (snap_one h iD) (by decide +kernel)
theorem wSn3_no : ¬SnapLaw wSn3 := fun h => absurd (snap_one h (s := { pD with stats := some [(⟨[], 0, []⟩, ⟨0, 0, .i 0, .i 0, []⟩)] }) ⟨iD.keys, iD.callers, iD.there, iD.depth⟩) (by decide +kernel)
theorem wNw1_no : ¬NewLaw @wNw1 := fun h => absurd (new_one h (TL 2) (.i 0) .off (some (.i 5)) []) (by decide +kernel)
theorem wNw2_no : ¬NewLaw @wNw2 := fun h => absurd (new_one h (TL 3) (.i 0) .parts none []) (by decide +kernel)
theorem wNw3_no : ¬NewLaw @wNw3 := fun h => absurd (new_one h (TL 2) (.i 0) .scalar none []) (by decide +kernel)
def wFk1 (a : Txt) (n : Int) (b : Txt) : FakeCode := ⟨a, n, b, n⟩
def wFk2 (i : Nat) (c : FakeCode) (b : Frame) : Frame := .fake i c .none
def wFk3 (r : Txt → Txt) (c : FakeCode) : R Txt := .ok (tx "(" ++ r c.file ++ tx ", " ++ dec c.first ++ tx ", " ++ r c.name ++ tx ")")
/-- A line of any size is written. -/
def wFk4 (r : Txt → Txt) (c : FakeCode) : R Txt := .ok (tx "(" ++ r c.file ++ tx ", " ++ dec c.line ++ tx ", " ++ r c.name ++ tx ")")
theorem wFk1_no : ¬FakeLaw wFk1 newFakeFrame reprFakeCode := fun h => absurd (h.1 [] 1 []).2.2.2 (by decide)
theorem wFk2_no : ¬FakeLaw newFakeCode wFk2 reprFakeCode := fun h => absurd (h.2.1 E0 0 ⟨[], 0, [], 0⟩ (.real 1)).1 (by decide)
theorem wFk3_no : ¬FakeLaw newFakeCode newFakeFrame wFk3 := fun h => absurd ((h.2.2 id ⟨[], 5, [], 0⟩).1 (by decide +kernel)) (by decide +kernel)
theorem wFk4_no : ¬FakeLaw newFakeCode newFakeFrame wFk4 := fun h => by have := (h.2.2 id ⟨[], huge, [], 0⟩).2 long_huge; cases this

/-! ### Runs and reports -/

/-- A world that keeps a log; a program that begins with `x` raises. -/
def WL : World Log where
  ps := { LW with opens := fun t wb w => (if t = [] then .error (.ext 1) else .ok 0, w ++ [tx "open"]) }
  T := TL 2
  setprofile h w := (none, w ++ [match h with | none => tx "off" | some .i => tx "i" | some .dispatch => tx "dispatch" | some .mac => tx "mac" | some .l => tx "l"])
  exec c g l s w := (if c.head? = some 120 then .error (.ext 5) else .ok (), ({ s with cName := c }, w ++ [c ++ dec g ++ dec l]))
  call n args kw s w := (if n = 0 then .error (.ext 5) else .ok (.obj (n + 1)), ({ s with cName := dec n }, w ++ [tx "call" ++ dec args.length ++ dec kw.length]))
  reprFunc n w := (.ok (tx "<f>"), w ++ [tx "repr"])
  main := 7
  work m w := (.ok (), w ++ [tx "work"])
  globals := 1
  locals := 2
  num x := match x with | .i n => dec n | .f x => dec x.truncInt
theorem runctx_one {f} (h : RunctxLaw @f) (W : World Log) {s} (hi : Inv s) (cmd g l w) : f W cmd g l s w = runctx W cmd g l s w := (runctx_eq W hi (h _ W cmd g l s w hi)).symm
theorem run_one {f} (h : RunLaw @f) (W : World Log) {s} (hi : Inv s) (cmd w) : f W cmd s w = run W cmd s w := (runctx_eq W hi (h _ W cmd s w hi)).symm
theorem runcall_one {f} (h : RuncallLaw @f) (W : World Log) {s} (hi : Inv s) (n args kw w) : f W n args kw s w = runcall W n args kw s w := (runcall_eq W hi (h _ W n args kw s w hi)).symm
theorem report_one {f} (h : ReportLaw @f) (W : World Log) {s} (hi : Inv s) (X sort w) : f W X sort s w = printStats W X sort s w := (report_eq (makes W hi) (h _ W X sort s w hi)).symm
theorem dumpStats_one {f} (h : DumpStatsLaw @f) (W : World Log) {s} (hi : Inv s) (file w) : f W file s w = dumpStats W file s w := (dump_eq (makes W hi) (h _ W file s w hi)).symm
section
variable {ω : Type} (W : World ω)
/-- After an exception the profile function stays. -/
def under' {α : Type} (m : Prof → ω → R α × (Prof × ω)) (s : Prof) (w : ω) : R α × (Prof × ω) := match W.setprofile (some s.clock.hook) w with
  | (none, w) => (match m s w with | (.error e, r) => (.error e, r) | (.ok a, (s, w)) => (.ok a, (s, (W.setprofile none w).2)))
  | (some e, w) => (.error e, (s, w))
def me (r : R Unit × (Prof × ω)) : R Ref × (Prof × ω) := (r.1.map fun _ => .self, r.2)
def wRx1 (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) := match setCmd cmd s with | (.ok _, s) => me (under' W (W.exec cmd g l) s w) | (.error e, s) => (.error e, (s, w))
/-- The command is not named. -/
def wRx2 (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) := me (profiled W (W.exec cmd g l) s w)
def wRx3 (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runctx W cmd g g s w
/-- `sys.setprofile(self.trace_dispatch_i)`, whatever the dispatcher is -/
def always : World ω := { W with setprofile := fun h => W.setprofile (h.map fun _ => .i) }
def wRx4 (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runctx (always W) cmd g l s w
/-- Without `return self` -/
def wRx5 (cmd : Txt) (g l : Nat) (s : Prof) (w : ω) : R Ref × (Prof × ω) := ((runctx W cmd g l s w).1.map fun _ => .none, (runctx W cmd g l s w).2)
def wRu1 (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runctx W cmd 0 0 s w
def wRu2 (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := wRx1 W cmd W.main W.main s w
def wRu3 (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := wRx2 W cmd W.main W.main s w
def wRu4 (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := wRx4 W cmd W.main W.main s w
def wRu5 (cmd : Txt) (s : Prof) (w : ω) : R Ref × (Prof × ω) := wRx5 W cmd W.main W.main s w
def wRc1 (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := match W.reprFunc n w with
  | (.ok t, w) => (match setCmd t s with | (.ok _, s) => under' W (W.call n a k) s w | (.error e, s) => (.error e, (s, w))) | (.error e, w) => (.error e, (s, w))
def wRc2 (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := profiled W (W.call n a k) s w
/-- The value of the function is dropped; the profiler comes back in its place. -/
def wRc3 (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := ((runcall W n a k s w).1.map fun _ => .self, (runcall W n a k s w).2)
/-- `func(*args)`, `func()`, and a fixed dispatcher -/
def wRc4 (n : Nat) (a : List Ref) (_ : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runcall W n a [] s w
def wRc5 (n : Nat) (_ : List Ref) (_ : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runcall W n [] [] s w
def wRc6 (n : Nat) (a : List Ref) (k : List (Txt × Ref)) (s : Prof) (w : ω) : R Ref × (Prof × ω) := runcall (always W) n a k s w
/-- The path stays. -/
def wPs1 (X : Outside) (sort : SortArg) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match newStats (lift W) false [.arg (.profile 0)] none (s, w) with
  | (.ok (o, _), s) => (match sortStats sortDefault o sort.fields with | (o, .ok _) => (let r := PstatsMod.printStats ((lift W).write 0) X [] (o, s); (r.1, r.2.2)) | (_, .error e) => (.error e, s))
  | (.error e, s) => (.error e, s)
def wPs2 (X : Outside) (sort : SortArg) (s : Prof) (w : ω) : R Unit × (Prof × ω) := printStats W X (.one (.int false (-1))) s w
/-- The profiler keeps its stats. -/
def wPs3 (X : Outside) (sort : SortArg) (s : Prof) (w : ω) : R Unit × (Prof × ω) := let r := printStats W X sort s w; (r.1, ({ r.2.1 with stats := (createStats W.T s w).2.1.stats }, r.2.2))
/-- The stats are made before the file is opened. -/
def wDm1 (file : Txt) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match createStats W.T s w with | (.error e, r) => (.error e, r) | (.ok _, (s, w)) => withFile (lift W) file true (fun f s => (lift W).dump f (s.1.stats.getD []) s) (s, w)
/-- The stats of last time -/
def wDm2 (file : Txt) (s : Prof) (w : ω) : R Unit × (Prof × ω) := withFile (lift W) file true (fun f s => (lift W).dump f (s.1.stats.getD []) s) (s, w)
/-- Not closed after an exception -/
def wDm3 (file : Txt) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match (lift W).opens file true (s, w) with
  | (.ok f, s) => (match body W f s with | (.error e, s) => (.error e, s) | (.ok _, s) => (match (lift W).close f s with | (none, s) => (.ok (), s) | (some e, s) => (.error e, s)))
  | (.error e, s) => (.error e, s)
end
theorem wRx1_no : ¬RunctxLaw @wRx1 := fun h => absurd (runctx_one h WL i0 (tx "x") 1 2 []) (by decide +kernel)
theorem wRx2_no : ¬RunctxLaw @wRx2 := fun h => absurd (runctx_one h WL i0 (tx "a") 1 2 []) (by decide +kernel)
theorem wRx3_no : ¬RunctxLaw @wRx3 := fun h => absurd (runctx_one h WL i0 (tx "a") 1 2 []) (by decide +kernel)
/-- With a timer of pairs -/
def pTwo : Prof := { p0 with clock := .two }
theorem iTwo : Inv pTwo := ⟨i0.keys, i0.callers, i0.there, i0.depth⟩
theorem wRx4_no : ¬RunctxLaw @wRx4 := fun h => absurd (runctx_one h WL iTwo (tx "a") 1 2 []) (by decide +kernel)
theorem wRx5_no : ¬RunctxLaw @wRx5 := fun h => absurd (runctx_one h WL i0 (tx "a") 1 2 []) (by decide +kernel)
theorem wRu4_no : ¬RunLaw @wRu4 := fun h => absurd (run_one h WL iTwo (tx "a") []) (by decide +kernel)
theorem wRu5_no : ¬RunLaw @wRu5 := fun h => absurd (run_one h WL i0 (tx "a") []) (by decide +kernel)
theorem wRc4_no : ¬RuncallLaw @wRc4 := fun h => absurd (runcall_one h WL i0 1 [.none] [(tx "x", .self)] []) (by decide +kernel)
theorem wRc5_no : ¬RuncallLaw @wRc5 := fun h => absurd (runcall_one h WL i0 1 [.none] [] []) (by decide +kernel)
theorem wRc6_no : ¬RuncallLaw @wRc6 := fun h => absurd (runcall_one h WL iTwo 1 [] [] []) (by decide +kernel)
theorem wRu1_no : ¬RunLaw @wRu1 := fun h => absurd (run_one h WL i0 (tx "a") []) (by decide +kernel)
theorem wRu2_no : ¬RunLaw @wRu2 := fun h => absurd (run_one h WL i0 (tx "x") []) (by decide +kernel)
theorem wRu3_no : ¬RunLaw @wRu3 := fun h => absurd (run_one h WL i0 (tx "a") []) (by decide +kernel)
theorem wRc1_no : ¬RuncallLaw @wRc1 := fun h => absurd (runcall_one h WL i0 0 [] [] []) (by decide +kernel)
theorem wRc2_no : ¬RuncallLaw @wRc2 := fun h => absurd (runcall_one h WL i0 1 [] [] []) (by decide +kernel)
theorem wRc3_no : ¬RuncallLaw @wRc3 := fun h => absurd (runcall_one h WL i0 1 [] [] []) (by decide +kernel)
def pP : Prof := { pD with timings := pD.timings.map fun p => (⟨tx "d/" ++ p.1.file, p.1.line, p.1.name⟩, { p.2 with callers := p.2.callers.map fun q => (⟨tx "d/" ++ q.1.file, q.1.line, q.1.name⟩, q.2) }), cur := pD.cur.map fun c => { c with fn := ⟨tx "d/" ++ c.fn.file, c.fn.line, c.fn.name⟩ } }
theorem iP : Inv pP := inv_of (by decide +kernel)
/-- A count of too many digits is passed over without an exception. -/
def wPs4 {ω : Type} (W : World ω) (X : Outside) (sort : SortArg) (s : Prof) (w : ω) : R Unit × (Prof × ω) := match printStats W X sort s w with | (.error e, r) => (if e = tooLong then .ok () else .error e, r) | r => r
def pL : Prof := { p0 with timings := [(⟨tx "profile", 0, tx "profiler"⟩, ⟨huge, 0, .i 0, .i 0, []⟩)] }
theorem iL : Inv pL := inv_of (by decide +kernel)
theorem wPs4_no : ¬ReportLaw @wPs4 := fun h => absurd (congrArg Prod.fst (report_one h WL iL X0 (.tuple []) [])) (by decide +kernel)
theorem wPs1_no : ¬ReportLaw @wPs1 := fun h => absurd (congrArg (fun r => r.2.2) (report_one h WL iP X0 (.tuple []) [])) (by decide +kernel)
theorem wPs2_no : ¬ReportLaw @wPs2 := fun h => absurd (congrArg Prod.fst (report_one h WL i0 X0 (.one (.text (tx "bad"))) [])) (by decide +kernel)
theorem wPs3_no : ¬ReportLaw @wPs3 := fun h => absurd (congrArg (fun r => r.2.1.stats) (report_one h WL i0 X0 (.one (.text (tx "bad"))) [])) (by decide +kernel)
theorem wDm1_no : ¬DumpStatsLaw @wDm1 := fun h => absurd (dumpStats_one h WL i0 [] []) (by decide +kernel)
theorem wDm2_no : ¬DumpStatsLaw @wDm2 := fun h => absurd (dumpStats_one h WL i0 (tx "a") []) (by decide +kernel)
theorem wDm3_no : ¬DumpStatsLaw @wDm3 := fun h => absurd (dumpStats_one h { WL with T := TX } i0 (tx "a") []) (by decide +kernel)

/-! ### `_Utils` -/

/-- A profiler class that keeps a log; the program `x` exits, and `y` raises. -/
def CL : Cls Log where
  new w := (.ok 4, w ++ [tx "new"])
  run p t w := (if t = tx "x" then .error (.ext 6) else if t = tx "y" then .error (.ext 5) else .ok (), w ++ [tx "run"])
  runctx p t g l w := (if t = tx "x" then .error (.ext 6) else if t = tx "y" then .error (.ext 5) else .ok (), w ++ [tx "runctx" ++ dec g ++ dec l])
  dump p f w := (.ok (), w ++ [tx "dump" ++ f])
  print p s w := (.ok (), w ++ [tx "print" ++ (match s with | .one (.int _ n) => dec n | _ => [])])
  isExit e := decide (e = .ext 6)
theorem show_one {f} (h : ShowLaw @f) (p file sort w) : f CL p file sort w = utilsShow CL p file sort w := (shown_eq CL (h _ CL p file sort w)).symm
theorem utilsRun_one {f} (h : UtilsRunLaw @f) (t file sort w) : f CL t file sort w = utilsRun CL t file sort w := (utils_eq CL (h _ CL t file sort w)).symm
theorem utilsRunctx_one {f} (h : UtilsRunctxLaw @f) (t g l file sort w) : f CL t g l file sort w = utilsRunctx CL t g l file sort w := (utils_eq CL (h _ CL t g l file sort w)).symm
section
variable {ω : Type} (C : Cls ω)
def wSh1 (p : Nat) (file : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω := match file with | some [] => C.print p sort w | f => utilsShow C p f sort w
def wSh2 (p : Nat) (file : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω := utilsShow C p file (.one (.int false (-1))) w
def wSh3 (p : Nat) (file : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω := match file with | some f => C.print p sort (C.dump p f w).2 | none => C.print p sort w
/-- `body` with a SystemExit that goes out; without a report after an exception; and with every exception dropped -/
def wBody (k : Nat) (go : Nat → ω → R Unit × ω) (file : Option Txt) (sort : SortArg) (w : ω) : R Unit × ω := match C.new w with
  | (.error e, w) => (.error e, w)
  | (.ok p, w) => match go p w, k with
    | (r, w), 0 => (match utilsShow C p file sort w with | (.ok _, w) => (r, w) | z => z)
    | (.error e, w), 1 => (if C.isExit e then .ok () else .error e, w)
    | (_, w), _ => utilsShow C p file sort w
def wUr (k : Nat) (t : Txt) (file : Option Txt) (sort : SortArg) : ω → R Unit × ω := wBody C k (fun p => C.run p t) file sort
def wUx (k : Nat) (t : Txt) (g l : Nat) (file : Option Txt) (sort : SortArg) : ω → R Unit × ω := wBody C k (fun p => C.runctx p t g l) file sort
def wUx3 (t : Txt) (g l : Nat) (file : Option Txt) (sort : SortArg) : ω → R Unit × ω := utilsRunctx C t l g file sort
end
abbrev so : SortArg := .one (.int false 2)
theorem wSh1_no : ¬ShowLaw @wSh1 := fun h => absurd (show_one h 0 (some []) so []) (by decide +kernel)
theorem wSh2_no : ¬ShowLaw @wSh2 := fun h => absurd (show_one h 0 none so []) (by decide +kernel)
theorem wSh3_no : ¬ShowLaw @wSh3 := fun h => absurd (show_one h 0 (some (tx "a")) so []) (by decide +kernel)
theorem wUr0_no : ¬UtilsRunLaw fun C => wUr C 0 := fun h => absurd (utilsRun_one h (tx "x") none so []) (by decide +kernel)
theorem wUr1_no : ¬UtilsRunLaw fun C => wUr C 1 := fun h => absurd (utilsRun_one h (tx "x") none so []) (by decide +kernel)
theorem wUr2_no : ¬UtilsRunLaw fun C => wUr C 2 := fun h => absurd (utilsRun_one h (tx "y") none so []) (by decide +kernel)
theorem wUx0_no : ¬UtilsRunctxLaw fun C => wUx C 0 := fun h => absurd (utilsRunctx_one h (tx "x") 1 2 none so []) (by decide +kernel)
theorem wUx1_no : ¬UtilsRunctxLaw fun C => wUx C 1 := fun h => absurd (utilsRunctx_one h (tx "x") 1 2 none so []) (by decide +kernel)
theorem wUx2_no : ¬UtilsRunctxLaw fun C => wUx C 2 := fun h => absurd (utilsRunctx_one h (tx "y") 1 2 none so []) (by decide +kernel)
theorem wUx3_no : ¬UtilsRunctxLaw @wUx3 := fun h => absurd (utilsRunctx_one h (tx "a") 1 2 none so []) (by decide +kernel)

/-! ### Calibration -/

theorem calibrate_one {f} (h : CalibrateLaw @f) (W : World Log) (exact cls m verbose s w) : f W exact cls m verbose s w = calibrate W exact cls m verbose s w := (calibrate_eq W (h _ W exact cls m verbose s w)).symm
theorem inner_one {f} (h : InnerLaw @f) (W : World Log) (cls m verbose s w) : f W cls m verbose s w = calibrateInner W cls m verbose s w := (inner_eq W (h _ W cls m verbose s w)).symm
/-- `f(m)` is one call of `f` and `m` calls of `f1`. -/
def WC : World Log := { WL with exec := fun c g l s w => (.ok (), ({ s with timings := [(⟨tx "p", 1, tx "f"⟩, ⟨1, -1, .i 40, .i 90, []⟩), (⟨tx "p", 5, tx "f1"⟩, ⟨2, -1, .i 60, .i 60, []⟩), (⟨tx "p", 9, tx "g"⟩, ⟨1, -1, .i 7, .i 7, []⟩)] }, w ++ [tx "exec"])) }
def wCb1 {ω : Type} (W : World ω) (exact : Bool) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × (Prof × ω) := calibrate W true cls m verbose s w
/-- The bias stays 0. -/
def wCb2 {ω : Type} (W : World ω) (exact : Bool) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × (Prof × ω) := let r := calibrate W exact cls m verbose s w; if exact then (r.1, ({ r.2.1 with bias := .i 0 }, r.2.2)) else r
/-- The bias comes back only without an exception. -/
def wCb3 {ω : Type} (W : World ω) (exact : Bool) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × (Prof × ω) := match calibrate W exact cls m verbose s w, exact with
  | (.error e, (s, w)), true => (.error e, ({ s with bias := .i 0 }, w)) | r, _ => r
/-- Twice the overhead -/
def wIn1 {ω : Type} (W : World ω) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × ω := ((calibrateInner W cls m verbose s w).1.map fun x => x.add x, (calibrateInner W cls m verbose s w).2)
/-- The count is not looked at. -/
def wIn2 {ω : Type} (W : World ω) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × ω := match calibrateInner W cls m verbose s w with | (.error (.raised _ _), w) => (.ok (.i 0), w) | r => r
/-- Always with lines -/
def wIn3 {ω : Type} (W : World ω) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × ω := calibrateInner W cls m true s w
/-- The program is not warmed up. -/
def wIn4 {ω : Type} (W : World ω) (cls : Num) (m : Int) (verbose : Bool) (s : Prof) (w : ω) : R Num × ω := calibrateInner { W with work := fun m w => (.ok (), w) } cls m verbose s w
theorem wCb1_no : ¬CalibrateLaw @wCb1 := fun h => absurd (calibrate_one h WC false (.i 0) 2 false p0 []) (by decide +kernel)
theorem wCb2_no : ¬CalibrateLaw @wCb2 := fun h => absurd (calibrate_one h WC true (.i 0) 2 false pBias []) (by decide +kernel)
theorem wCb3_no : ¬CalibrateLaw @wCb3 := fun h => absurd (calibrate_one h WC true (.i 0) 5 false pBias []) (by decide +kernel)
theorem wIn1_no : ¬InnerLaw @wIn1 := fun h => absurd (inner_one h WC (.i 0) 2 false p0 []) (by decide +kernel)
theorem wIn2_no : ¬InnerLaw @wIn2 := fun h => absurd (inner_one h WC (.i 0) 5 false p0 []) (by decide +kernel)
theorem wIn3_no : ¬InnerLaw @wIn3 := fun h => absurd (inner_one h WC (.i 0) 2 false p0 []) (by decide +kernel)
theorem wIn4_no : ¬InnerLaw @wIn4 := fun h => absurd (inner_one h WC (.i 0) 2 false p0 []) (by decide +kernel)
end PyLean.CoreLibs.ProfMod
