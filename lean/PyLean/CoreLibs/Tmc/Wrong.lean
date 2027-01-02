import PyLean.CoreLibs.Tmc.Proofs

/-! Wrong functions that the laws for the clocks and for sleep() refute. -/

namespace PyLean.CoreLibs.Tmc
open PyLean.Binary64 (F64)
set_option maxRecDepth 20000

abbrev L := List Call
/-- A world that writes down the calls and answers each in the same way -/
def w (ans : Call → Ans) : World L := ⟨fun c s => (ans c, c :: s)⟩
/-- No call fails -/
def good : Call → Ans
  | .parse _ => { r := 1, a := 2, b := 20, t := "process_time" }
  | .float _ | .int64 _ | .long _ | .str _ | .bool _ | .newDict | .namespace' _ | .moduleState _ => { r := 50 }
  | .fraction _ n => { r := n + 100 }
  | .asInt _ => { r := 7 }
  | .typeName _ => { r := 0, t := "str" }
  | .resolution _ => { r := 0, x := F64.ofRat (1 / 2) }
  | .clock => { r := 9 }
  | .timeInfo | .monotonicInfo | .perfCounterInfo => { r := 0, a := 5, b := 1, c := 0, x := F64.ofRat (1 / 2), t := "f" }
  | .fromTimespec s n => { r := 0, a := s * 1000000000 + n }
  | .fromTimeval s n => { r := 0, a := s * 1000000000 + n * 1000 }
  | .asTimespec t => { r := 0, a := t / 1000000000, b := t % 1000000000 }
  | .checkSignals | .occurred | .audit .. | .dictSet .. | .settime .. | .getCpuClock _ | .nanosleep .. => { r := 0, a := 44 }
  | _ => { r := 0, a := 5, b := 6, c := 7, d := 8 }
def W0 := w good
def but (c : Call) (r : Int) : World L := w fun d => if d = c then { good d with r := r } else good d
def but2 (c d : Call) (r : Int) : World L := w fun e => if e = c ∨ e = d then { good e with r := r } else good e
/-- clock_gettime() and the first n of getrusage() and times() fail -/
def old (n : Nat) : World L := w fun d => match d with | .gettime _ => { r := -1 } | .getrusage => { good d with r := if n ≥ 1 then -1 else 0 } | .times => { good d with r := if n ≥ 2 then -1 else 0 } | _ => good d
def parsing (a : Ans) : World L := w fun d => match d with | .parse _ => a | _ => good d
def asked (n : String) : World L := parsing { r := 1, t := n }
/-- Each call is replaced by another, is left out with this answer, or its number is replaced. -/
def alter {S : Type} (W : World S) (g : Call → Call) : World S := ⟨fun c => W.ask (g c)⟩
def without {S : Type} (W : World S) (p : Call → Bool) : World S := ⟨fun c s => if p c then ({ r := 0 }, s) else W.ask c s⟩
def deaf {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := ⟨fun c s => if p c then ({ (W.ask c s).1 with r := n }, (W.ask c s).2) else W.ask c s⟩
def i0 : Option Info := some ⟨"", 0, 0, F64.one⟩
def isErrno : Call → Bool | .fromErrno _ => true | _ => false
def isRaise : Call → Bool | .raise .. => true | _ => false
abbrev F0 : Fns L := fns

theorem slept_det {W : World L} {sec nsec : Int} {s : L} {a b : Int × L} (x : Slept W sec nsec s a) : Slept W sec nsec s b → a = b := by
  induction x with
  | over e h => intro y; cases y with
    | over e' h' => rw [e] at e'; cases e'; rfl
    | error e' h' => rw [e] at e'; cases e'; omega
    | raised e' h' => rw [e] at e'; cases e'; omega
    | again e' h' => rw [e] at e'; cases e'; omega
  | error e h k => intro y; cases y with
    | over e' h' => rw [e] at e'; cases e'; omega
    | error e' h' => rw [e] at e'; cases e'; rfl
    | raised e' h' => rw [e] at e'; cases e'; omega
    | again e' h' => rw [e] at e'; cases e'; omega
  | raised e h g => intro y; cases y with
    | over e' h' => rw [e] at e'; cases e'; omega
    | error e' h' k' => rw [e] at e'; cases e'; omega
    | raised e' h' => rw [e] at e'; cases e'; rfl
    | again e' h' g' => rw [e] at e'; cases e'; exact absurd g' g
  | again e h g _ ih => intro y; cases y with
    | over e' h' => rw [e] at e'; cases e'; omega
    | error e' h' k' => rw [e] at e'; cases e'; omega
    | raised e' h' g' => rw [e] at e'; cases e'; exact absurd g g'
    | again e' h' g' y => rw [e] at e'; cases e'; exact ih y
theorem pause_det {W : World L} {t : Int} {s : L} {a b : Int × L} (x : PauseSays W t s a) (y : PauseSays W t s b) : a = b := by
  unfold PauseSays at x y
  dsimp only at x y
  split at x
  · rw [if_pos ‹_›] at y; rw [x, y]
  · rw [if_neg ‹_›] at y
    split at x
    · rw [if_pos ‹_›] at y; rw [x, y]
    · rw [if_neg ‹_›] at y; exact slept_det x y
theorem sleep_det {W : World L} {o : Obj} {s : L} {a b : Obj × L} (x : SleepSays W o s a) (y : SleepSays W o s b) : a = b := by
  unfold SleepSays at x y
  dsimp only at x y
  split at x
  · rw [if_pos ‹_›] at y; rw [x, y]
  · rw [if_neg ‹_›] at y
    split at x
    · rw [if_pos ‹_›] at y; rw [x, y]
    · rw [if_neg ‹_›] at y
      split at x
      · rw [if_pos ‹_›] at y; rw [x, y]
      · rw [if_neg ‹_›] at y
        obtain ⟨p, hp, rfl⟩ := x
        obtain ⟨q, hq, rfl⟩ := y
        rw [pause_det hp hq]
theorem pause_same {F : Fns L} (q : Law F) (W : World L) (t : Int) (s : L) (h : (F.pause W 4 t s).isSome = true ∧ (F0.pause W 4 t s).isSome = true) : F.pause W 4 t s = F0.pause W 4 t s := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, pause_det ((q.pause W t s a).1 ⟨4, ha⟩) ((law.pause W t s b).1 ⟨4, hb⟩)]
theorem sleep_same {F : Fns L} (q : Law F) (W : World L) (o : Obj) (s : L) (h : (F.sleep W 4 o s).isSome = true ∧ (F0.sleep W 4 o s).isSome = true) : F.sleep W 4 o s = F0.sleep W 4 o s := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, sleep_det ((q.sleep W o s a).1 ⟨4, ha⟩) ((law.sleep W o s b).1 ⟨4, hb⟩)]

theorem state_wrong1 : ¬ Law { F0 with state := fun W m s => (50, s) } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong2 : ¬ Law { F0 with state := fun W m s => W.obj (.moduleState 1) s } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong3 : ¬ Law { F0 with state := fun W m s => (1, W.act (.moduleState m) s) } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem float_wrong1 : ¬ Law { F0 with float := fun W t s => W.obj (.int64 t) s } := fun q => absurd (q.float W0 1500000000 []) (by decide +kernel)
theorem float_wrong2 : ¬ Law { F0 with float := fun W t s => W.obj (.float (F64.ofInt (t / 1000000000))) s } := fun q => absurd (q.float W0 1500000000 []) (by decide +kernel)
theorem float_wrong3 : ¬ Law { F0 with float := fun W t s => W.obj (.float (F64.ofInt t)) s } := fun q => absurd (q.float W0 1500000000 []) (by decide +kernel)
theorem time_wrong1 : ¬ Law { F0 with time := fun W s => Tmc.time (deaf W fun c => c = .time) s } := fun q => absurd (q.time (but .time (-1)) []) (by decide +kernel)
theorem time_wrong2 : ¬ Law { F0 with time := fun W s => Tmc.time (alter W fun c => if c = .time then .monotonic else c) s } := fun q => absurd (q.time W0 []) (by decide +kernel)
theorem time_wrong3 : ¬ Law { F0 with time := fun W s => Clock W .time true s } := fun q => absurd (q.time W0 []) (by decide +kernel)
theorem timeNs_wrong1 : ¬ Law { F0 with timeNs := fun W s => Tmc.timeNs (deaf W fun c => c = .time) s } := fun q => absurd (q.timeNs (but .time (-1)) []) (by decide +kernel)
theorem timeNs_wrong2 : ¬ Law { F0 with timeNs := fun W s => Tmc.timeNs (alter W fun c => if c = .time then .monotonic else c) s } := fun q => absurd (q.timeNs W0 []) (by decide +kernel)
theorem timeNs_wrong3 : ¬ Law { F0 with timeNs := fun W s => Clock W .time false s } := fun q => absurd (q.timeNs W0 []) (by decide +kernel)
theorem mono_wrong1 : ¬ Law { F0 with mono := fun W s => Tmc.monotonic (deaf W fun c => c = .monotonic) s } := fun q => absurd (q.mono (but .monotonic (-1)) []) (by decide +kernel)
theorem mono_wrong2 : ¬ Law { F0 with mono := fun W s => Tmc.monotonic (alter W fun c => if c = .monotonic then .time else c) s } := fun q => absurd (q.mono W0 []) (by decide +kernel)
theorem mono_wrong3 : ¬ Law { F0 with mono := fun W s => Clock W .monotonic true s } := fun q => absurd (q.mono W0 []) (by decide +kernel)
theorem monoNs_wrong1 : ¬ Law { F0 with monoNs := fun W s => Tmc.monotonicNs (deaf W fun c => c = .monotonic) s } := fun q => absurd (q.monoNs (but .monotonic (-1)) []) (by decide +kernel)
theorem monoNs_wrong2 : ¬ Law { F0 with monoNs := fun W s => Tmc.monotonicNs (alter W fun c => if c = .monotonic then .time else c) s } := fun q => absurd (q.monoNs W0 []) (by decide +kernel)
theorem monoNs_wrong3 : ¬ Law { F0 with monoNs := fun W s => Clock W .monotonic false s } := fun q => absurd (q.monoNs W0 []) (by decide +kernel)
theorem perf_wrong1 : ¬ Law { F0 with perf := fun W s => Tmc.perfCounter (deaf W fun c => c = .perfCounter) s } := fun q => absurd (q.perf (but .perfCounter (-1)) []) (by decide +kernel)
theorem perf_wrong2 : ¬ Law { F0 with perf := fun W s => Tmc.perfCounter (alter W fun c => if c = .perfCounter then .monotonic else c) s } := fun q => absurd (q.perf W0 []) (by decide +kernel)
theorem perf_wrong3 : ¬ Law { F0 with perf := fun W s => Clock W .perfCounter true s } := fun q => absurd (q.perf W0 []) (by decide +kernel)
theorem perfNs_wrong1 : ¬ Law { F0 with perfNs := fun W s => Tmc.perfCounterNs (deaf W fun c => c = .perfCounter) s } := fun q => absurd (q.perfNs (but .perfCounter (-1)) []) (by decide +kernel)
theorem perfNs_wrong2 : ¬ Law { F0 with perfNs := fun W s => Tmc.perfCounterNs (alter W fun c => if c = .perfCounter then .monotonic else c) s } := fun q => absurd (q.perfNs W0 []) (by decide +kernel)
theorem perfNs_wrong3 : ¬ Law { F0 with perfNs := fun W s => Clock W .perfCounter false s } := fun q => absurd (q.perfNs W0 []) (by decide +kernel)
theorem ticks_wrong1 : ¬ Law { F0 with ticks := fun W i s => pyClock W none s } := fun q => absurd (q.ticks W0 i0 []) (by decide +kernel)
theorem ticks_wrong2 : ¬ Law { F0 with ticks := fun W i s => pyClock (deaf W (fun c => c = .clock) 0) i s } := fun q => absurd (q.ticks (but .clock (-1)) none []) (by decide +kernel)
theorem ticks_wrong3 : ¬ Law { F0 with ticks := fun W i s => (let r := pyClock W i s; (⟨r.1.code, some 9, r.1.info⟩, r.2)) } := fun q => absurd (q.ticks W0 none []) (by decide +kernel)
theorem ticks_wrong4 : ¬ Law { F0 with ticks := fun W i s => pyClock (without W isRaise) i s } := fun q => absurd (q.ticks (but .clock (-1)) none []) (by decide +kernel)
theorem times_wrong1 : ¬ Law { F0 with times := fun W i s => (let r := processTimes W i s; ({ r.1 with code := -1 }, r.2)) } := fun q => absurd (q.times (but .times (-1)) none []) (by decide +kernel)
theorem times_wrong2 : ¬ Law { F0 with times := fun W i s => (let r := processTimes W i s; ({ r.1 with tp := some 105 }, r.2)) } := fun q => absurd (q.times W0 none []) (by decide +kernel)
theorem times_wrong3 : ¬ Law { F0 with times := fun W i s => processTimes (alter W fun c => match c with | .resolution _ => .resolution false | c => c) i s } := fun q => absurd (q.times W0 i0 []) (by decide +kernel)
theorem times_wrong4 : ¬ Law { F0 with times := fun W i s => processTimes (alter W fun c => match c with | .fraction _ n => .fraction false n | c => c) i s } := fun q => absurd (q.times W0 none []) (by decide +kernel)
theorem process_wrong1 : ¬ Law { F0 with process := fun W i s => threadClock W i s } := fun q => absurd (q.process (old 0) none []) (by decide +kernel)
theorem process_wrong2 : ¬ Law { F0 with process := fun W i s => processTimes W i s } := fun q => absurd (q.process (old 0) none []) (by decide +kernel)
theorem process_wrong3 : ¬ Law { F0 with process := fun W i s => (let r := processClock W i s; ({ r.1 with code := 1 }, r.2)) } := fun q => absurd (q.process (old 1) none []) (by decide +kernel)
theorem process_wrong4 : ¬ Law { F0 with process := fun W i s => (⟨-1, none, i⟩, (processTimes W i (W.act .getrusage (W.act (.gettime 2) s))).2) } := fun q => absurd (q.process (old 2) none []) (by decide +kernel)
theorem process_wrong5 : ¬ Law { F0 with process := fun W i s => (let r := processClock W i s; ({ r.1 with info := r.1.info.map fun j => { j with resolution := F64.one } }, r.2)) } := fun q => absurd (q.process W0 i0 []) (by decide +kernel)
theorem process_wrong6 : ¬ Law { F0 with process := fun W i s => processClock (deaf W fun c => c = .getres 2) i s } := fun q => absurd (q.process (but (.getres 2) (-1)) i0 []) (by decide +kernel)
theorem process_wrong7 : ¬ Law { F0 with process := fun W i s => (let r := processClock W i s; ({ r.1 with tp := some 5000006000 }, r.2)) } := fun q => absurd (q.process (old 0) none []) (by decide +kernel)
theorem thread_wrong1 : ¬ Law { F0 with thread := fun W i s => processRest W i (W.act (.gettime 3) s) } := fun q => absurd (q.thread (but (.gettime 3) (-1)) none []) (by decide +kernel)
theorem thread_wrong2 : ¬ Law { F0 with thread := fun W i s => processClock W i s } := fun q => absurd (q.thread W0 none []) (by decide +kernel)
theorem thread_wrong3 : ¬ Law { F0 with thread := fun W i s => threadClock (without W isErrno) i s } := fun q => absurd (q.thread (but (.gettime 3) (-1)) none []) (by decide +kernel)
theorem thread_wrong4 : ¬ Law { F0 with thread := fun W i s => (let r := threadClock W i s; ({ r.1 with info := r.1.info.map fun j => { j with monotonic := 0 } }, r.2)) } := fun q => absurd (q.thread W0 i0 []) (by decide +kernel)
theorem processTime_wrong1 : ¬ Law { F0 with processTime := fun W m s => Tmc.processTime (deaf W fun c => c = .fromTimespec 5 6) m s } := fun q => absurd (q.processTime (but (.fromTimespec 5 6) (-1)) 9 []) (by decide +kernel)
theorem processTime_wrong2 : ¬ Law { F0 with processTime := fun W m s => Tmc.processTime W 1 s } := fun q => absurd (q.processTime W0 9 []) (by decide +kernel)
theorem processTime_wrong3 : ¬ Law { F0 with processTime := fun W m s => Tmc.threadTime W (W.act (.moduleState m) s) } := fun q => absurd (q.processTime W0 9 []) (by decide +kernel)
theorem processTime_wrong4 : ¬ Law { F0 with processTime := fun W m s => Tmc.processTimeNs W m s } := fun q => absurd (q.processTime W0 9 []) (by decide +kernel)
theorem processTimeNs_wrong1 : ¬ Law { F0 with processTimeNs := fun W m s => Tmc.processTimeNs (deaf W fun c => c = .fromTimespec 5 6) m s } := fun q => absurd (q.processTimeNs (but (.fromTimespec 5 6) (-1)) 9 []) (by decide +kernel)
theorem processTimeNs_wrong2 : ¬ Law { F0 with processTimeNs := fun W m s => Tmc.processTimeNs W 1 s } := fun q => absurd (q.processTimeNs W0 9 []) (by decide +kernel)
theorem processTimeNs_wrong3 : ¬ Law { F0 with processTimeNs := fun W m s => Tmc.threadTimeNs W (W.act (.moduleState m) s) } := fun q => absurd (q.processTimeNs W0 9 []) (by decide +kernel)
theorem processTimeNs_wrong4 : ¬ Law { F0 with processTimeNs := fun W m s => Tmc.processTime W m s } := fun q => absurd (q.processTimeNs W0 9 []) (by decide +kernel)
theorem threadTime_wrong1 : ¬ Law { F0 with threadTime := fun W s => Tmc.threadTime (deaf W fun c => c = .gettime 3) s } := fun q => absurd (q.threadTime (but (.gettime 3) (-1)) []) (by decide +kernel)
theorem threadTime_wrong2 : ¬ Law { F0 with threadTime := fun W s => Shown W false (processClock W none s) } := fun q => absurd (q.threadTime W0 []) (by decide +kernel)
theorem threadTime_wrong3 : ¬ Law { F0 with threadTime := fun W s => Tmc.threadTimeNs W s } := fun q => absurd (q.threadTime W0 []) (by decide +kernel)
theorem threadTimeNs_wrong1 : ¬ Law { F0 with threadTimeNs := fun W s => Tmc.threadTimeNs (deaf W fun c => c = .gettime 3) s } := fun q => absurd (q.threadTimeNs (but (.gettime 3) (-1)) []) (by decide +kernel)
theorem threadTimeNs_wrong2 : ¬ Law { F0 with threadTimeNs := fun W s => Shown W true (processClock W none s) } := fun q => absurd (q.threadTimeNs W0 []) (by decide +kernel)
theorem threadTimeNs_wrong3 : ¬ Law { F0 with threadTimeNs := fun W s => Tmc.threadTime W s } := fun q => absurd (q.threadTimeNs W0 []) (by decide +kernel)
theorem clockId_wrong1 : ¬ Law { F0 with clockId := fun W o s => Tmc.clockId (deaf W fun c => c = .occurred) o s } := fun q => absurd (q.clockId (but2 (.asInt 20) .occurred (-1)) 20 []) (by decide +kernel)
theorem clockId_wrong2 : ¬ Law { F0 with clockId := fun W o s => Tmc.clockId (deaf W (fun c => c = .occurred) 1) o s } := fun q => absurd (q.clockId (but (.asInt 20) (-1)) 20 []) (by decide +kernel)
theorem clockId_wrong3 : ¬ Law { F0 with clockId := fun W o s => ((0, none), (W.ask .occurred (W.ask (.asInt o) s).2).2) } := fun q => absurd (q.clockId (but2 (.asInt 20) .occurred (-1)) 20 []) (by decide +kernel)
theorem clockId_wrong4 : ¬ Law { F0 with clockId := fun W o s => ((1, some 0), (Tmc.clockId W o s).2) } := fun q => absurd (q.clockId W0 20 []) (by decide +kernel)
theorem gettime_wrong1 : ¬ Law { F0 with gettime := fun W c s => clockGettime (deaf W fun c => c = .gettime 1) c s } := fun q => absurd (q.gettime (but (.gettime 1) (-1)) 1 []) (by decide +kernel)
theorem gettime_wrong2 : ¬ Law { F0 with gettime := fun W c s => clockGettime W 0 s } := fun q => absurd (q.gettime W0 1 []) (by decide +kernel)
theorem gettime_wrong3 : ¬ Law { F0 with gettime := fun W c s => W.obj (.float (F64.ofInt 5)) (W.act (.gettime c) s) } := fun q => absurd (q.gettime W0 1 []) (by decide +kernel)
theorem gettime_wrong4 : ¬ Law { F0 with gettime := fun W c s => clockGettime (without W isErrno) c s } := fun q => absurd (q.gettime (but (.gettime 1) (-1)) 1 []) (by decide +kernel)
theorem gettimeNs_wrong1 : ¬ Law { F0 with gettimeNs := fun W c s => clockGettimeNs (deaf W fun c => c = .gettime 1) c s } := fun q => absurd (q.gettimeNs (but (.gettime 1) (-1)) 1 []) (by decide +kernel)
theorem gettimeNs_wrong2 : ¬ Law { F0 with gettimeNs := fun W c s => clockGettimeNs W 0 s } := fun q => absurd (q.gettimeNs W0 1 []) (by decide +kernel)
theorem gettimeNs_wrong3 : ¬ Law { F0 with gettimeNs := fun W c s => clockGettimeNs (deaf W fun c => c = .fromTimespec 5 6) c s } := fun q => absurd (q.gettimeNs (but (.fromTimespec 5 6) (-1)) 1 []) (by decide +kernel)
theorem gettimeNs_wrong4 : ¬ Law { F0 with gettimeNs := fun W c s => (let r := clockGettimeNs W c s; (5, r.2)) } := fun q => absurd (q.gettimeNs W0 1 []) (by decide +kernel)
theorem settime_wrong1 : ¬ Law { F0 with settime := fun W s => clockSettime (deaf W (fun c => match c with | .parse _ => true | _ => false) 1) s } := fun q => absurd (q.settime (parsing { r := 0, a := 2, b := 20 }) []) (by decide +kernel)
theorem settime_wrong2 : ¬ Law { F0 with settime := fun W s => clockSettime (deaf W fun c => c = .fromSeconds 20 0) s } := fun q => absurd (q.settime (but (.fromSeconds 20 0) (-1)) []) (by decide +kernel)
theorem settime_wrong3 : ¬ Law { F0 with settime := fun W s => clockSettime (deaf W fun c => match c with | .settime .. => true | _ => false) s } := fun q => absurd (q.settime (but (.settime 2 0 5) (-1)) []) (by decide +kernel)
theorem settime_wrong4 : ¬ Law { F0 with settime := fun W s => clockSettimeNs W s } := fun q => absurd (q.settime W0 []) (by decide +kernel)
theorem settime_wrong5 : ¬ Law { F0 with settime := fun W s => clockSettime (alter W fun c => match c with | .settime _ a b => .settime 0 a b | c => c) s } := fun q => absurd (q.settime W0 []) (by decide +kernel)
theorem settimeNs_wrong1 : ¬ Law { F0 with settimeNs := fun W s => clockSettimeNs (deaf W (fun c => match c with | .parse _ => true | _ => false) 1) s } := fun q => absurd (q.settimeNs (parsing { r := 0, a := 2, b := 20 }) []) (by decide +kernel)
theorem settimeNs_wrong2 : ¬ Law { F0 with settimeNs := fun W s => clockSettimeNs (deaf W fun c => c = .asInt64 20) s } := fun q => absurd (q.settimeNs (but (.asInt64 20) (-1)) []) (by decide +kernel)
theorem settimeNs_wrong3 : ¬ Law { F0 with settimeNs := fun W s => clockSettimeNs (deaf W fun c => match c with | .settime .. => true | _ => false) s } := fun q => absurd (q.settimeNs (but (.settime 2 0 5) (-1)) []) (by decide +kernel)
theorem settimeNs_wrong4 : ¬ Law { F0 with settimeNs := fun W s => clockSettime W s } := fun q => absurd (q.settimeNs W0 []) (by decide +kernel)
theorem settimeNs_wrong5 : ¬ Law { F0 with settimeNs := fun W s => clockSettimeNs (alter W fun c => match c with | .settime _ a b => .settime 0 a b | c => c) s } := fun q => absurd (q.settimeNs W0 []) (by decide +kernel)
theorem getres_wrong1 : ¬ Law { F0 with getres := fun W s => clockGetres (deaf W (fun c => match c with | .parse _ => true | _ => false) 1) s } := fun q => absurd (q.getres (parsing { r := 0, a := 2 }) []) (by decide +kernel)
theorem getres_wrong2 : ¬ Law { F0 with getres := fun W s => clockGetres (deaf W fun c => c = .getres 2) s } := fun q => absurd (q.getres (but (.getres 2) (-1)) []) (by decide +kernel)
theorem getres_wrong3 : ¬ Law { F0 with getres := fun W s => clockGetres (alter W fun c => match c with | .getres n => .gettime n | c => c) s } := fun q => absurd (q.getres W0 []) (by decide +kernel)
theorem getres_wrong4 : ¬ Law { F0 with getres := fun W s => clockGetres (without W isErrno) s } := fun q => absurd (q.getres (but (.getres 2) (-1)) []) (by decide +kernel)
theorem cpuClock_wrong1 : ¬ Law { F0 with cpuClock := fun W s => cpuClockId (deaf W (fun c => match c with | .parse _ => true | _ => false) 1) s } := fun q => absurd (q.cpuClock (parsing { r := 0, a := 2 }) []) (by decide +kernel)
theorem cpuClock_wrong2 : ¬ Law { F0 with cpuClock := fun W s => cpuClockId (deaf W fun c => c = .getCpuClock 2) s } := fun q => absurd (q.cpuClock (but (.getCpuClock 2) 3) []) (by decide +kernel)
theorem cpuClock_wrong3 : ¬ Law { F0 with cpuClock := fun W s => cpuClockId (alter W fun c => if isErrno c then .fromErrno none else c) s } := fun q => absurd (q.cpuClock (but (.getCpuClock 2) 3) []) (by decide +kernel)
theorem cpuClock_wrong4 : ¬ Law { F0 with cpuClock := fun W s => (let r := cpuClockId W s; (44, r.2)) } := fun q => absurd (q.cpuClock W0 []) (by decide +kernel)
theorem info_wrong1 : ¬ Law { F0 with info := fun W m s => getClockInfo (without W isRaise) m s } := fun q => absurd (q.info (asked "clock") 9 []) (by decide +kernel)
theorem info_wrong2 : ¬ Law { F0 with info := fun W m s => getClockInfo (alter W fun c => if c = .monotonicInfo then .timeInfo else c) m s } := fun q => absurd (q.info (asked "monotonic") 9 []) (by decide +kernel)
theorem info_wrong3 : ¬ Law { F0 with info := fun W m s => getClockInfo (alter W fun c => match c with | .dictSet d "adjustable" o => .dictSet d "monotonic" o | c => c) m s } := fun q => absurd (q.info (asked "time") 9 []) (by decide +kernel)
theorem info_wrong4 : ¬ Law { F0 with info := fun W m s => getClockInfo (deaf W (fun c => c = .str "f") 50) m s } := fun q => absurd (q.info (w fun d => if d = .str "f" then { r := 0 } else (asked "time").ask d [] |>.1) 9 []) (by decide +kernel)
theorem info_wrong5 : ¬ Law { F0 with info := fun W m s => getClockInfo (deaf W fun c => c = .dictSet 50 "resolution" 50) m s } := fun q => absurd (q.info (w fun d => if d = .dictSet 50 "resolution" 50 then { r := -1 } else (asked "time").ask d [] |>.1) 9 []) (by decide +kernel)
theorem info_wrong6 : ¬ Law { F0 with info := fun W m s => getClockInfo (without W fun c => c = .decref 50) m s } := fun q => absurd (q.info (asked "time") 9 []) (by decide +kernel)
theorem info_wrong7 : ¬ Law { F0 with info := fun W m s => getClockInfo (deaf W (fun c => match c with | .parse _ => true | _ => false) 1) m s } := fun q => absurd (q.info (parsing { r := 0, t := "time" }) 9 []) (by decide +kernel)
theorem info_wrong8 : ¬ Law { F0 with info := fun W m s => getClockInfo (alter W fun c => if c = .gettime 3 then .gettime 2 else c) m s } := fun q => absurd (q.info (asked "thread_time") 9 []) (by decide +kernel)
def isSleep : Call → Bool | .nanosleep .. => true | _ => false
/-- A signal comes, and then the sleep is over. -/
def wi : World L := ⟨fun c s => ({ good c with r := if isSleep c ∧ s.any isSleep = false then 4 else (good c).r }, c :: s)⟩
def wr : World L := ⟨fun c s => ({ good c with r := if isSleep c then 4 else if c = .checkSignals then -1 else (good c).r }, c :: s)⟩
theorem pause_wrong1 : ¬ Law { F0 with pause := fun W n t s => pysleep (alter W fun c => match c with | .nanosleep c _ a b => .nanosleep c 0 a b | c => c) n t s } := fun q => absurd (pause_same q W0 7 [] (by decide +kernel)) (by decide +kernel)
theorem pause_wrong2 : ¬ Law { F0 with pause := fun W n t s => pysleep (deaf W isSleep) n t s } := fun q => absurd (pause_same q wi 7 [] (by decide +kernel)) (by decide +kernel)
theorem pause_wrong3 : ¬ Law { F0 with pause := fun W n t s => pysleep (deaf W (fun c => c = .checkSignals) 1) n t s } := fun q => absurd (pause_same q wi 7 [] (by decide +kernel)) (by decide +kernel)
theorem pause_wrong4 : ¬ Law { F0 with pause := fun W n t s => pysleep (without W fun c => c = .attach) n t s } := fun q => absurd (pause_same q W0 7 [] (by decide +kernel)) (by decide +kernel)
theorem pause_wrong5 : ¬ Law { F0 with pause := fun W n t s => pysleep W n (t + 1) s } := fun q => absurd (pause_same q W0 7 [] (by decide +kernel)) (by decide +kernel)
theorem pause_wrong6 : ¬ Law { F0 with pause := fun W _ t s => (pysleep W 4 t s).map fun r => (0, r.2) } := fun q => absurd (pause_same q wr 7 [] (by decide +kernel)) (by decide +kernel)
theorem sleep_wrong1 : ¬ Law { F0 with sleep := fun W n o s => Tmc.sleep (without W fun c => match c with | .audit .. => true | _ => false) n o s } := fun q => absurd (sleep_same q W0 20 [] (by decide +kernel)) (by decide +kernel)
theorem sleep_wrong2 : ¬ Law { F0 with sleep := fun W n o s => Tmc.sleep (alter W fun c => match c with | .fromSeconds o _ => .fromSeconds o 0 | c => c) n o s } := fun q => absurd (sleep_same q W0 20 [] (by decide +kernel)) (by decide +kernel)
theorem sleep_wrong3 : ¬ Law { F0 with sleep := fun W n o s => Tmc.sleep (deaf W fun c => match c with | .fromSeconds .. => true | _ => false) n o s } := fun q => absurd (sleep_same q (but (.fromSeconds 20 3) (-1)) 20 [] (by decide +kernel)) (by decide +kernel)
theorem sleep_wrong4 : ¬ Law { F0 with sleep := fun W n o s => Tmc.sleep (without W isRaise) n o s } := fun q => absurd (sleep_same q (w fun c => match c with | .fromSeconds .. => { r := 0, a := -1 } | c => good c) 20 [] (by decide +kernel)) (by decide +kernel)
theorem sleep_wrong5 : ¬ Law { F0 with sleep := fun W n o s => (Tmc.sleep W n o s).map fun r => (1, r.2) } := fun q => absurd (sleep_same q wr 20 [] (by decide +kernel)) (by decide +kernel)

end PyLean.CoreLibs.Tmc
