import PyLean.CoreLibs.Sgh.Proofs

/-! Wrong functions that the laws for the handlers of signals, the waits with a siginfo_t and the module _signal refute. -/

namespace PyLean.CoreLibs.Sgh
open PyLean.CoreLibs.Loop
set_option maxRecDepth 40000

abbrev L := List Call
/-- A world that writes down the calls and answers each in the same way -/
def w (ans : Call → Ans) : World L := ⟨fun c m => (ans c, { m with rest := c :: m.rest }), fun o => if o = 2 then some 0 else if o = 3 then some 1 else if o = 4 ∨ o = 5 then some 99 else none⟩
/-- No call fails, each object is 50; the thread may handle signals, and each object is callable. -/
def good : Call → Ans
  | .getRaised | .long _ | .uid _ | .voidPtr _ | .args .. | .call .. | .import _ | .dict _ | .getItem .. | .newException _ | .newStructType _ | .structNew _ | .defInit _ | .iter _ | .frameObject _ | .frame => { r := 50 }
  | .canHandle | .mainInterp | .callable _ | .write .. => { r := 1 }
  | .asInt _ => { r := 7 } | .sigwaitinfo _ | .sigtimedwait .. => { r := 10, a := 10, b := 5, c := -6, d := 77, e := 1000, f := 3 }
  | .fromSeconds .. => { a := 1500000000 } | .deadlineInit _ => { a := 99 } | .deadlineGet _ => { a := 600 } | .asTimespec _ => { a := 1, b := 500000000 }
  | .breaker => { a := 24 } | .next _ => {}
  | _ => {}
def W0 := w good
def but (p : Call → Bool) (a : Ans) : World L := w fun c => if p c then a else good c
def no (p : Call → Bool) (r : Int := 0) : World L := w fun c => if p c then { good c with r := r } else good c
/-- Calls of a kind set errno. -/
def errs {S : Type} (W : World S) (p : Call → Bool) (e : Int) : World S := { W with ask := fun c m => let a := W.ask c m; if p c then (a.1, { a.2 with errno := e }) else a }
/-- Each call is replaced by another, is left out, or its number is replaced. -/
def alter {S : Type} (W : World S) (g : Call → Call) : World S := { W with ask := fun c => W.ask (g c) }
def without {S : Type} (W : World S) (p : Call → Bool) : World S := { W with ask := fun c m => if p c then ({}, m) else W.ask c m }
def deaf {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := { W with ask := fun c m => if p c then ({ (W.ask c m).1 with r := n }, (W.ask c m).2) else W.ask c m }
def isCall : Call → Bool | .call .. => true | _ => false
def isDecref : Call → Bool | .decref _ => true | _ => false
def isIncref : Call → Bool | .incref _ => true | _ => false
def isSetsig : Call → Bool | .setsig .. => true | _ => false
def isRaise : Call → Bool | .raise .. => true | _ => false
def isErrno : Call → Bool | .fromErrno _ => true | _ => false
def isWrite : Call → Bool | .write .. => true | _ => false
def isPending : Call → Bool | .pending _ => true | _ => false
def isConst : Call → Bool | .intConst .. => true | _ => false
def isItem : Call → Bool | .setItem .. => true | _ => false
def isType : Call → Bool | .addType .. => true | _ => false
def isWait : Call → Bool | .sigwaitinfo _ | .sigtimedwait .. => true | _ => false
def isGil : Call → Bool | .detach | .attach => true | _ => false
def isUnraisable : Call → Bool | .unraisable _ => true | _ => false
def isCallable : Call → Bool | .callable _ => true | _ => false
def isImport : Call → Bool | .import _ => true | _ => false
def isArgs : Call → Bool | .args .. => true | _ => false
def isAdd : Call → Bool | .addSig _ => true | _ => false
def isWarn : Call → Bool | .warn _ => true | _ => false
def isStat : Call → Bool | .fstat _ => true | _ => false
def isBlocking : Call → Bool | .blocking _ => true | _ => false
def isGetsig : Call → Bool | .getsig _ => true | _ => false
def isStep : Call → Bool | .getsig _ | .setsig .. => true | _ => false
def isSecs : Call → Bool | .fromSeconds .. => true | _ => false
/-- What is given for a descriptor is no int of C. -/
def noInt : World L := w fun c => match c with | .asInt _ => { r := -1 } | .occurred => { r := 1 } | c => good c
def handlers (l : List (Nat × H)) : List H := (List.range 65).map fun i => (l.lookup i).getD ⟨0, 2⟩
/-- The signals 10 and 12 came and have the handlers 20 and 21, 2 has the handler 22 and did not come. -/
def m0 : M L := ⟨handlers [(2, ⟨0, 22⟩), (10, ⟨1, 20⟩), (12, ⟨1, 21⟩)], 1, 5, 1, 2, 3, 2, 3, 40, 41, 33, []⟩
/-- The same, but SIGINT came too, and it and 1 have no handler of Python -/
def m1 : M L := { m0 with hs := handlers [(1, ⟨1, 3⟩), (2, ⟨1, 2⟩), (10, ⟨1, 20⟩)] }
def i0 : Info := ⟨10, 5, -6, 77, 1000, 3⟩
abbrev F0 : Fns L := fns
/-- An iterator that gives the objects 60, 61 and then its end -/
def items (a b : Int) (e : Int) (x : Int) : World L := ⟨fun c m =>
  let n := (m.rest.filter fun c => match c with | .next _ => true | _ => false).length
  (match c with
    | .next _ => { r := if n = 0 then 60 else if n = 1 then 61 else 0 }
    | .asLong o => { a := if o = 60 then a else b, b := 0 }
    | .addSig k => { r := if k = 32 then -1 else 0 }
    | .warn _ => { r := x }
    | .occurred => { r := if n = 3 then x else 0 }
    | c => good c, { m with rest := c :: m.rest, errno := e }), W0.int⟩
/-- A wait that ends with EINTR once -/
def once (left : Int) (errno : Int := 4) : World L := ⟨fun c m =>
  let n := (m.rest.filter isWait).length
  (match c with
    | .sigwaitinfo _ | .sigtimedwait .. => { good c with r := if n = 0 then -1 else 10 }
    | .deadlineGet _ => { a := left } | .breaker => {}
    | c => good c, { m with rest := c :: m.rest, errno := errno }), W0.int⟩

theorem waitinfo_same {F : Fns L} (q : Law F) (W : World L) (o : Obj) (k : Nat) (m : M L) (h : (F.waitinfo W 4 o k m).isSome = true ∧ (F0.waitinfo W 4 o k m).isSome = true) : F.waitinfo W 4 o k m = F0.waitinfo W 4 o k m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  obtain ⟨x, hx, rfl⟩ := (q.waitinfo W o k m a).1 ⟨4, ha⟩
  obtain ⟨y, hy, rfl⟩ := (law.waitinfo W o k m b).1 ⟨4, hb⟩
  rw [ha, hb, runs_det hx hy]
theorem timed_det {W : World L} {o : Obj} {k : Nat} {t : Obj} {m : M L} {a b : Obj × M L} (x : TimedSays W o k t m a) (y : TimedSays W o k t m b) : a = b := by
  unfold TimedSays at x y
  dsimp only at x y
  split at x
  · rw [if_pos ‹_›] at y; rw [x, y]
  · rw [if_neg ‹_›] at y
    split at x
    · rw [if_pos ‹_›] at y; rw [x, y]
    · rw [if_neg ‹_›] at y
      obtain ⟨p, hp, rfl⟩ := x
      obtain ⟨q, hq, rfl⟩ := y
      rw [runs_det hp hq]
theorem timedwait_same {F : Fns L} (q : Law F) (W : World L) (o : Obj) (k : Nat) (t : Obj) (m : M L) (h : (F.timedwait W 4 o k t m).isSome = true ∧ (F0.timedwait W 4 o k t m).isSome = true) : F.timedwait W 4 o k t m = F0.timedwait W 4 o k t m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, timed_det ((q.timedwait W o k t m a).1 ⟨4, ha⟩) ((law.timedwait W o k t m b).1 ⟨4, hb⟩)]
theorem mask_det {W : World L} {o : Obj} {m : M L} {a b : Option Nat × M L} (x : MaskSays W o m a) (y : MaskSays W o m b) : a = b := by
  unfold MaskSays at x y
  dsimp only at x y
  split at x
  · rw [if_pos ‹_›] at y; rw [x, y]
  · rw [if_neg ‹_›] at y
    split at x
    · rw [if_pos ‹_›] at y; rw [x, y]
    · rw [if_neg ‹_›] at y
      obtain ⟨p, hp, rfl⟩ := x
      obtain ⟨q, hq, rfl⟩ := y
      rw [runs_det hp hq]
theorem converter_same {F : Fns L} (q : Law F) (W : World L) (o : Obj) (m : M L) (h : (F.converter W 4 o m).isSome = true ∧ (F0.converter W 4 o m).isSome = true) : F.converter W 4 o m = F0.converter W 4 o m := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h.2
  rw [ha, hb, mask_det ((q.converter W o m a).1 ⟨4, ha⟩) ((law.converter W o m b).1 ⟨4, hb⟩)]

theorem get_wrong1 : ¬ Law { F0 with get := fun i m => getHandler (i + 1) m } := fun q => absurd (q.get 10 m0) (by decide +kernel)
theorem get_wrong2 : ¬ Law { F0 with get := fun i m => (m.tripped i).toNat } := fun q => absurd (q.get 10 m0) (by decide +kernel)
theorem get_wrong3 : ¬ Law { F0 with get := fun i m => m.dfl } := fun q => absurd (q.get 2 m0) (by decide +kernel)
theorem set_wrong1 : ¬ Law { F0 with set := fun i f m => setHandler (i + 1) f m } := fun q => absurd (q.set 10 30 m0) (by decide +kernel)
theorem set_wrong2 : ¬ Law { F0 with set := fun i f m => m } := fun q => absurd (q.set 10 30 m0) (by decide +kernel)
theorem set_wrong3 : ¬ Law { F0 with set := fun i f m => { m with hs := m.hs.set i ⟨0, f⟩ } } := fun q => absurd (q.set 10 30 m0) (by decide +kernel)
theorem compare_wrong1 : ¬ Law { F0 with compare := fun W f a => f == a && f != 0 } := fun q => absurd ((q.compare W0 4 5).trans (law.compare W0 4 5).symm) (by decide +kernel)
theorem compare_wrong2 : ¬ Law { F0 with compare := fun W f a => f != 0 && a != 0 } := fun q => absurd ((q.compare W0 20 2).trans (law.compare W0 20 2).symm) (by decide +kernel)
theorem compare_wrong3 : ¬ Law { F0 with compare := fun W f a => (W.int f).isSome && (W.int a).isSome } := fun q => absurd ((q.compare W0 2 3).trans (law.compare W0 2 3).symm) (by decide +kernel)
theorem report_wrong1 : ¬ Law { F0 with report := fun W d m => reportWrite (without W isErrno) d m } := fun q => absurd (q.report W0 9 m0) (by decide +kernel)
theorem report_wrong2 : ¬ Law { F0 with report := fun W d m => (0, { (reportWrite W d m).2 with errno := d }) } := fun q => absurd (q.report W0 9 m0) (by decide +kernel)
theorem report_wrong3 : ¬ Law { F0 with report := fun W d m => reportWrite W m.errno m } := fun q => absurd (q.report W0 9 m0) (by decide +kernel)
theorem report_wrong4 : ¬ Law { F0 with report := fun W d m => reportWrite (without W fun c => c = .getRaised) d m } := fun q => absurd (q.report W0 9 m0) (by decide +kernel)
theorem report_wrong5 : ¬ Law { F0 with report := fun W d m => reportWrite (alter W fun c => match c with | .unraisable _ => .unraisable "Exception ignored while trying to send to the signal wakeup fd" | c => c) d m } := fun q => absurd (q.report W0 9 m0) (by decide +kernel)
theorem trip_wrong1 : ¬ Law { F0 with trip := fun W n m => tripSignal (without W isWrite) n m } := fun q => absurd (q.trip W0 10 m0) (by decide +kernel)
theorem trip_wrong2 : ¬ Law { F0 with trip := fun W n m => (if m.warn = 0 then tripSignal (without W isPending) n m else tripSignal W n m) } := fun q => absurd (q.trip (no isWrite (-1)) 10 { m0 with errno := 9, warn := 0 }) (by decide +kernel)
theorem trip_wrong3 : ¬ Law { F0 with trip := fun W n m => tripSignal W n { m with warn := 1 } } := fun q => absurd (q.trip (no isWrite (-1)) 10 { m0 with errno := 11, warn := 0 }) (by decide +kernel)
theorem trip_wrong4 : ¬ Law { F0 with trip := fun W n m => { tripSignal W n m with hs := m.hs } } := fun q => absurd (q.trip W0 14 m0) (by decide +kernel)
theorem trip_wrong5 : ¬ Law { F0 with trip := fun W n m => { tripSignal W n m with isTripped := m.isTripped } } := fun q => absurd (q.trip W0 10 { m0 with isTripped := 0 }) (by decide +kernel)
theorem trip_wrong6 : ¬ Law { F0 with trip := fun W n m => tripSignal (without W fun c => c = .received) n m } := fun q => absurd (q.trip W0 10 m0) (by decide +kernel)
theorem trip_wrong7 : ¬ Law { F0 with trip := fun W n m => (let m := tripSignal W n m; W.act (.write m.fd n) m) } := fun q => absurd (q.trip W0 10 { m0 with fd := -1 }) (by decide +kernel)
theorem handler_wrong1 : ¬ Law { F0 with handler := fun W n m => tripSignal W n m } := fun q => absurd (q.handler (errs W0 isWrite 11) 10 m0) (by decide +kernel)
theorem handler_wrong2 : ¬ Law { F0 with handler := fun W n m => m } := fun q => absurd (q.handler W0 10 m0) (by decide +kernel)
theorem handler_wrong3 : ¬ Law { F0 with handler := fun W n m => (let m := tripSignal W n m; checkTstate W m).2 } := fun q => absurd (q.handler W0 10 m0) (by decide +kernel)
theorem signal_wrong1 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (deaf W (fun c => c = .canHandle) 1) o n h m } := fun q => absurd (q.signal (no (fun c => c = .canHandle)) 9 10 20 m0) (by decide +kernel)
theorem signal_wrong2 : ¬ Law { F0 with signal := fun W o n h m => (if n = 64 then W.fail "ValueError" "signal number out of range" m else Sgh.signal W o n h m) } := fun q => absurd (q.signal W0 9 64 20 m0) (by decide +kernel)
theorem signal_wrong3 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal W o 64 h m } := fun q => absurd (q.signal W0 9 65 20 m0) (by decide +kernel)
theorem signal_wrong4 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (alter W fun c => match c with | .setsig n .ign => .setsig n .dfl | c => c) o n h m } := fun q => absurd (q.signal (no isCallable) 9 10 3 m0) (by decide +kernel)
theorem signal_wrong5 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (deaf W isCallable 1) o n h m } := fun q => absurd (q.signal (no isCallable) 9 10 6 m0) (by decide +kernel)
theorem signal_wrong6 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal W o n h { m with isTripped := 0 } } := fun q => absurd (q.signal W0 9 10 20 m0) (by decide +kernel)
theorem signal_wrong7 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (deaf W isCall 50) o n h m } := fun q => absurd (q.signal (no isCall) 9 10 20 m0) (by decide +kernel)
theorem signal_wrong8 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (deaf W isSetsig) o n h m } := fun q => absurd (q.signal (no isSetsig (-1)) 9 9 20 m0) (by decide +kernel)
theorem signal_wrong9 : ¬ Law { F0 with signal := fun W o n h m => (h, (Sgh.signal W o n h m).2) } := fun q => absurd (q.signal W0 9 10 30 m0) (by decide +kernel)
theorem signal_wrong10 : ¬ Law { F0 with signal := fun W o n h m => (getHandler n.toNat m, (Sgh.signal W o n h m).2) } := fun q => absurd (q.signal W0 9 10 30 { m0 with hs := handlers [(10, ⟨0, 0⟩)] }) (by decide +kernel)
theorem signal_wrong11 : ¬ Law { F0 with signal := fun W o n h m => Sgh.signal (without W isIncref) o n h m } := fun q => absurd (q.signal W0 9 10 30 m0) (by decide +kernel)
theorem getsignal_wrong1 : ¬ Law { F0 with getsignal := fun W n m => (1, m) } := fun q => absurd (q.getsignal W0 65 m0) (by decide +kernel)
theorem getsignal_wrong2 : ¬ Law { F0 with getsignal := fun W n m => Sgh.getsignal (without W isIncref) n m } := fun q => absurd (q.getsignal W0 10 m0) (by decide +kernel)
theorem getsignal_wrong3 : ¬ Law { F0 with getsignal := fun W n m => (if 1 ≤ n ∧ n ≤ 64 then (getHandler n.toNat m, m) else Sgh.getsignal W n m) } := fun q => absurd (q.getsignal W0 10 { m0 with hs := handlers [(10, ⟨0, 0⟩)] }) (by decide +kernel)
theorem getsignal_wrong4 : ¬ Law { F0 with getsignal := fun W n m => (if n = 64 then W.fail "ValueError" "signal number out of range" m else Sgh.getsignal W n m) } := fun q => absurd (q.getsignal W0 64 m0) (by decide +kernel)
theorem setWakeup_wrong1 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (deaf W (fun c => c = .canHandle) 1) o x m } := fun q => absurd (q.setWakeup (no (fun c => c = .canHandle)) 20 1 m0) (by decide +kernel)
theorem setWakeup_wrong2 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (deaf W isBlocking) o x m } := fun q => absurd (q.setWakeup (no isBlocking 1) 20 1 m0) (by decide +kernel)
theorem setWakeup_wrong3 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (deaf W isStat) o x m } := fun q => absurd (q.setWakeup (no isStat (-1)) 20 1 m0) (by decide +kernel)
theorem setWakeup_wrong4 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (deaf W isBlocking) o x m } := fun q => absurd (q.setWakeup (no isBlocking (-1)) 20 1 m0) (by decide +kernel)
theorem setWakeup_wrong5 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd W o 1 m } := fun q => absurd (q.setWakeup W0 20 0 m0) (by decide +kernel)
theorem setWakeup_wrong6 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (alter W fun c => match c with | .long _ => .long 7 | c => c) o x m } := fun q => absurd (q.setWakeup W0 20 1 m0) (by decide +kernel)
theorem setWakeup_wrong7 : ¬ Law { F0 with setWakeup := fun W o x m => setWakeupFd (deaf W fun c => c = .occurred) o x m } := fun q => absurd (q.setWakeup noInt 20 1 m0) (by decide +kernel)
theorem capiWakeup_wrong1 : ¬ Law { F0 with capiWakeup := fun fd m => (m.fd, { m with fd := fd, warn := 1 }) } := fun q => absurd (q.capiWakeup (-5) m0) (by decide +kernel)
theorem capiWakeup_wrong2 : ¬ Law { F0 with capiWakeup := fun fd m => (m.fd, { m with fd := fd }) } := fun q => absurd (q.capiWakeup 7 { m0 with warn := 0 }) (by decide +kernel)
theorem capiWakeup_wrong3 : ¬ Law { F0 with capiWakeup := fun fd m => (fd, { m with fd := fd, warn := 1 }) } := fun q => absurd (q.capiWakeup 7 m0) (by decide +kernel)
theorem checkSignals_wrong1 : ¬ Law { F0 with checkSignals := fun W m => Sgh.checkSignals (deaf W (fun c => c = .canHandle) 1) m } := fun q => absurd (q.checkSignals (no (fun c => c = .canHandle)) m0) (by decide +kernel)
theorem checkSignals_wrong2 : ¬ Law { F0 with checkSignals := fun W m => Sgh.checkSignals (deaf W fun c => c = .raiseAsync) m } := fun q => absurd (q.checkSignals (no (fun c => c = .raiseAsync) (-1)) m0) (by decide +kernel)
theorem checkSignals_wrong3 : ¬ Law { F0 with checkSignals := fun W m => Sgh.checkSignals (without W fun c => c = .runGC) m } := fun q => absurd (q.checkSignals W0 m0) (by decide +kernel)
theorem checkSignals_wrong4 : ¬ Law { F0 with checkSignals := fun W m => (if (W.ask .breaker m).1.a = 8 then Sgh.checkSignals (without W fun c => c = .raiseAsync) m else Sgh.checkSignals W m) } := fun q => absurd (q.checkSignals (but (fun c => c = .breaker) { a := 8 }) m0) (by decide +kernel)
theorem checkSignals_wrong5 : ¬ Law { F0 with checkSignals := fun W m => (0, (Sgh.checkSignals W m).2) } := fun q => absurd (q.checkSignals (no isCall) m0) (by decide +kernel)
theorem checkTstate_wrong1 : ¬ Law { F0 with checkTstate := fun W m => checkLoop W (W.obj .frame m).1 signals (W.obj .frame m).2 } := fun q => absurd (q.checkTstate W0 m0) (by decide +kernel)
theorem checkTstate_wrong2 : ¬ Law { F0 with checkTstate := fun W m => Sgh.checkTstate (deaf W isCall 50) m } := fun q => absurd (q.checkTstate (no isCall) m0) (by decide +kernel)
theorem checkTstate_wrong3 : ¬ Law { F0 with checkTstate := fun W m => (let r := Sgh.checkTstate W m; (r.1, { r.2 with isTripped := 0 })) } := fun q => absurd (q.checkTstate (no isCall) m0) (by decide +kernel)
theorem checkTstate_wrong4 : ¬ Law { F0 with checkTstate := fun W m => Sgh.checkTstate (without W isUnraisable) m } := fun q => absurd (q.checkTstate W0 m1) (by decide +kernel)
theorem checkTstate_wrong5 : ¬ Law { F0 with checkTstate := fun W m => (if m.isTripped = 0 then (0, m) else checkLoop W (W.obj .frame { m with isTripped := 0 }).1 signals.reverse (W.obj .frame { m with isTripped := 0 }).2) } := fun q => absurd (q.checkTstate W0 m0) (by decide +kernel)
theorem checkTstate_wrong6 : ¬ Law { F0 with checkTstate := fun W m => Sgh.checkTstate (alter W fun c => match c with | .args i _ => .args i 50 | c => c) m } := fun q => absurd (q.checkTstate (no fun c => c = .frame) m0) (by decide +kernel)
theorem checkTstate_wrong7 : ¬ Law { F0 with checkTstate := fun W m => Sgh.checkTstate W { m with isTripped := 1 } } := fun q => absurd (q.checkTstate W0 { m0 with isTripped := 0 }) (by decide +kernel)
theorem checkTstate_wrong8 : ¬ Law { F0 with checkTstate := fun W m => (0, { (Sgh.checkTstate W m).2 with hs := m.hs }) } := fun q => absurd (q.checkTstate W0 m0) (by decide +kernel)
theorem checkPrivate_wrong1 : ¬ Law { F0 with checkPrivate := fun W m => (0, m) } := fun q => absurd (q.checkPrivate W0 m0) (by decide +kernel)
theorem checkPrivate_wrong2 : ¬ Law { F0 with checkPrivate := fun W m => (0, (Sgh.checkTstate W m).2) } := fun q => absurd (q.checkPrivate (no isCall) m0) (by decide +kernel)
theorem checkPrivate_wrong3 : ¬ Law { F0 with checkPrivate := fun W m => Sgh.checkSignals W m } := fun q => absurd (q.checkPrivate W0 m0) (by decide +kernel)
theorem interruptEx_wrong1 : ¬ Law { F0 with interruptEx := fun W n m => (0, m) } := fun q => absurd (q.interruptEx W0 65 m0) (by decide +kernel)
theorem interruptEx_wrong2 : ¬ Law { F0 with interruptEx := fun W n m => (0, tripSignal W n.toNat m) } := fun q => absurd (q.interruptEx W0 2 m1) (by decide +kernel)
theorem interruptEx_wrong3 : ¬ Law { F0 with interruptEx := fun W n m => (if compareHandler W (getHandler n.toNat m) m.dfl then (0, m) else if 1 ≤ n ∧ n ≤ 64 then (0, tripSignal W n.toNat m) else (-1, m)) } := fun q => absurd (q.interruptEx W0 14 { m0 with hs := handlers [(14, ⟨0, 3⟩)] }) (by decide +kernel)
theorem interruptEx_wrong4 : ¬ Law { F0 with interruptEx := fun W n m => (if 1 ≤ n ∧ n ≤ 64 then (0, m) else (-1, m)) } := fun q => absurd (q.interruptEx W0 10 m0) (by decide +kernel)
theorem interrupt_wrong1 : ¬ Law { F0 with interrupt := fun W m => m } := fun q => absurd (q.interrupt W0 m0) (by decide +kernel)
theorem interrupt_wrong2 : ¬ Law { F0 with interrupt := fun W m => (setInterruptEx W 15 m).2 } := fun q => absurd (q.interrupt W0 m0) (by decide +kernel)
theorem interrupt_wrong3 : ¬ Law { F0 with interrupt := fun W m => tripSignal W 2 m } := fun q => absurd (q.interrupt W0 m1) (by decide +kernel)
theorem occurred_wrong1 : ¬ Law { F0 with occurred := fun W m => interruptOccurred (deaf W (fun c => c = .canHandle) 1) m } := fun q => absurd (q.occurred (no (fun c => c = .canHandle)) m1) (by decide +kernel)
theorem occurred_wrong2 : ¬ Law { F0 with occurred := fun W m => ((interruptOccurred W m).1, (W.ask .canHandle m).2) } := fun q => absurd (q.occurred W0 m1) (by decide +kernel)
theorem occurred_wrong3 : ¬ Law { F0 with occurred := fun W m => (1, (interruptOccurred W m).2) } := fun q => absurd (q.occurred W0 m0) (by decide +kernel)
theorem occurred_wrong4 : ¬ Law { F0 with occurred := fun W m => (if (W.ask .canHandle m).2.tripped 10 = 0 then (0, (W.ask .canHandle m).2) else (1, (W.ask .canHandle m).2.trip 10 0)) } := fun q => absurd (q.occurred W0 m0) (by decide +kernel)
theorem capiOccurred_wrong1 : ¬ Law { F0 with capiOccurred := fun W m => (0, (W.ask .canHandle m).2) } := fun q => absurd (q.capiOccurred W0 m1) (by decide +kernel)
theorem capiOccurred_wrong2 : ¬ Law { F0 with capiOccurred := fun W m => (1, (W.ask .canHandle m).2) } := fun q => absurd (q.capiOccurred W0 m1) (by decide +kernel)
theorem capiOccurred_wrong3 : ¬ Law { F0 with capiOccurred := fun W m => (1, (interruptOccurred W m).2) } := fun q => absurd (q.capiOccurred W0 m0) (by decide +kernel)
theorem clearPending_wrong1 : ¬ Law { F0 with clearPending := fun m => { m with isTripped := 0 } } := fun q => absurd (q.clearPending m0) (by decide +kernel)
theorem clearPending_wrong2 : ¬ Law { F0 with clearPending := fun m => { Sgh.clearPending m with isTripped := m.isTripped } } := fun q => absurd (q.clearPending m0) (by decide +kernel)
theorem clearPending_wrong3 : ¬ Law { F0 with clearPending := fun m => Sgh.clearPending { m with isTripped := 1 } } := fun q => absurd (q.clearPending { m0 with isTripped := 0 }) (by decide +kernel)
theorem afterFork_wrong1 : ¬ Law { F0 with afterFork := fun m => m } := fun q => absurd (q.afterFork m0) (by decide +kernel)
theorem afterFork_wrong2 : ¬ Law { F0 with afterFork := fun m => { m with isTripped := 0 } } := fun q => absurd (q.afterFork m0) (by decide +kernel)
theorem afterFork_wrong3 : ¬ Law { F0 with afterFork := fun m => { m with isTripped := 0, hs := handlers [] } } := fun q => absurd (q.afterFork m0) (by decide +kernel)
theorem isMain_wrong1 : ¬ Law { F0 with isMain := fun W m => (1, (W.ask .canHandle m).2) } := fun q => absurd (q.isMain (no fun c => c = .canHandle) m0) (by decide +kernel)
theorem isMain_wrong2 : ¬ Law { F0 with isMain := fun W m => (let a := W.ask .mainInterp m; (a.1.r, a.2)) } := fun q => absurd (q.isMain W0 m0) (by decide +kernel)
theorem isMain_wrong3 : ¬ Law { F0 with isMain := fun W m => (0, (W.ask .canHandle m).2) } := fun q => absurd (q.isMain W0 m0) (by decide +kernel)
theorem install_wrong1 : ¬ Law { F0 with install := fun W m => installHandlers (alter W fun c => match c with | .setsig 13 _ => .setsig 15 .ign | c => c) m } := fun q => absurd (q.install W0 m0) (by decide +kernel)
theorem install_wrong2 : ¬ Law { F0 with install := fun W m => installHandlers (deaf W isImport 50) m } := fun q => absurd (q.install (no isImport) m0) (by decide +kernel)
theorem install_wrong3 : ¬ Law { F0 with install := fun W m => installHandlers (without W isDecref) m } := fun q => absurd (q.install W0 m0) (by decide +kernel)
theorem install_wrong4 : ¬ Law { F0 with install := fun W m => installHandlers (alter W fun c => match c with | .setsig n _ => .setsig n .dfl | c => c) m } := fun q => absurd (q.install W0 m0) (by decide +kernel)
theorem restore_wrong1 : ¬ Law { F0 with restore := fun W m => W.act (.setsig 13 .dfl) m } := fun q => absurd (q.restore W0 m0) (by decide +kernel)
theorem restore_wrong2 : ¬ Law { F0 with restore := fun W m => restoreSignals (alter W fun c => match c with | .setsig n _ => .setsig n .ign | c => c) m } := fun q => absurd (q.restore W0 m0) (by decide +kernel)
theorem restore_wrong3 : ¬ Law { F0 with restore := fun W m => (installHandlers W m).2 } := fun q => absurd (q.restore W0 m0) (by decide +kernel)
theorem init_wrong1 : ¬ Law { F0 with init := fun W i m => Sgh.init W 1 m } := fun q => absurd (q.init W0 0 m0) (by decide +kernel)
theorem init_wrong2 : ¬ Law { F0 with init := fun W i m => Sgh.init W 0 m } := fun q => absurd (q.init W0 1 m0) (by decide +kernel)
theorem init_wrong3 : ¬ Law { F0 with init := fun W i m => Sgh.init (deaf W (fun c => c = .voidPtr 1) 50) i m } := fun q => absurd (q.init (no fun c => c = .voidPtr 1) 1 m0) (by decide +kernel)
theorem init_wrong4 : ¬ Law { F0 with init := fun W i m => (0, { (Sgh.init W i m).2 with hs := m.hs }) } := fun q => absurd (q.init W0 0 m0) (by decide +kernel)
theorem init_wrong5 : ¬ Law { F0 with init := fun W i m => (0, (Sgh.init W i m).2) } := fun q => absurd (q.init (no isImport) 1 m0) (by decide +kernel)
theorem init_wrong6 : ¬ Law { F0 with init := fun W i m => (let r := Sgh.init W i m; (r.1, { r.2 with dfl := m.dfl })) } := fun q => absurd (q.init W0 0 { m0 with dfl := 0 }) (by decide +kernel)
theorem fini_wrong1 : ¬ Law { F0 with fini := fun W m => Sgh.fini (without W isSetsig) m } := fun q => absurd (q.fini W0 m0) (by decide +kernel)
theorem fini_wrong2 : ¬ Law { F0 with fini := fun W m => { Sgh.fini W m with hs := m.hs } } := fun q => absurd (q.fini W0 m0) (by decide +kernel)
theorem fini_wrong3 : ¬ Law { F0 with fini := fun W m => Sgh.fini (without W isDecref) m } := fun q => absurd (q.fini W0 m0) (by decide +kernel)
theorem fini_wrong4 : ¬ Law { F0 with fini := fun W m => { Sgh.fini W m with dfl := m.dfl } } := fun q => absurd (q.fini W0 m0) (by decide +kernel)
theorem constants_wrong1 : ¬ Law { F0 with constants := fun W o m => addConstants W o (Sgh.constants.drop 1) m } := fun q => absurd (q.constants W0 9 m0) (by decide +kernel)
theorem constants_wrong2 : ¬ Law { F0 with constants := fun W o m => addConstants W o (("NSIG", 64) :: Sgh.constants.drop 1) m } := fun q => absurd (q.constants W0 9 m0) (by decide +kernel)
theorem constants_wrong3 : ¬ Law { F0 with constants := fun W o m => addConstants (deaf W isConst) o Sgh.constants m } := fun q => absurd (q.constants (no isConst (-1)) 9 m0) (by decide +kernel)
theorem constants_wrong4 : ¬ Law { F0 with constants := fun W o m => addConstants W o (Sgh.constants.dropLast) m } := fun q => absurd (q.constants W0 9 m0) (by decide +kernel)
theorem getSet_wrong1 : ¬ Law { F0 with getSet := fun W d m => getSetHandlers (without W isSetsig) d m } := fun q => absurd (q.getSet W0 50 m0) (by decide +kernel)
theorem getSet_wrong2 : ¬ Law { F0 with getSet := fun W d m => getSetHandlers (deaf W isGetsig) d m } := fun q => absurd (q.getSet (no isGetsig 1) 50 m0) (by decide +kernel)
theorem getSet_wrong3 : ¬ Law { F0 with getSet := fun W d m => getSetHandlers (deaf W (fun c => c = .getItem 50 "default_int_handler") 50) d m } := fun q => absurd (q.getSet (no fun c => c = .getItem 50 "default_int_handler") 50 m0) (by decide +kernel)
theorem getSet_wrong4 : ¬ Law { F0 with getSet := fun W d m => getSetHandlers (deaf W isGetsig 1) d m } := fun q => absurd (q.getSet (no isGetsig 2) 50 m0) (by decide +kernel)
theorem getSet_wrong5 : ¬ Law { F0 with getSet := fun W d m => getSetHandlers (without W isDecref) d m } := fun q => absurd (q.getSet W0 50 m0) (by decide +kernel)
theorem exec_wrong1 : ¬ Law { F0 with exec := fun W o m => Sgh.exec (deaf W isConst) o m } := fun q => absurd (q.exec (no isConst (-1)) 9 m0) (by decide +kernel)
theorem exec_wrong2 : ¬ Law { F0 with exec := fun W o m => Sgh.exec (deaf W isItem) o m } := fun q => absurd (q.exec (no isItem (-1)) 9 m0) (by decide +kernel)
theorem exec_wrong3 : ¬ Law { F0 with exec := fun W o m => Sgh.exec (deaf W isType) o m } := fun q => absurd (q.exec (no isType (-1)) 9 m0) (by decide +kernel)
theorem exec_wrong4 : ¬ Law { F0 with exec := fun W o m => Sgh.exec (deaf W (fun c => c = .mainInterp) 1) o m } := fun q => absurd (q.exec (no fun c => c = .mainInterp) 9 m0) (by decide +kernel)
theorem exec_wrong5 : ¬ Law { F0 with exec := fun W o m => (let r := Sgh.exec W o m; (r.1, { r.2 with mdfl := m.mdfl })) } := fun q => absurd (q.exec W0 9 { m0 with mdfl := 0 }) (by decide +kernel)
theorem exec_wrong6 : ¬ Law { F0 with exec := fun W o m => Sgh.exec (deaf W (fun c => c = .newException "signal.ItimerError") 50) o m } := fun q => absurd (q.exec (no fun c => c = .newException "signal.ItimerError") 9 m0) (by decide +kernel)
theorem clear_wrong1 : ¬ Law { F0 with clear := fun W o m => (0, m) } := fun q => absurd (q.clear W0 9 m0) (by decide +kernel)
theorem clear_wrong2 : ¬ Law { F0 with clear := fun W o m => Sgh.clear (without W isDecref) o m } := fun q => absurd (q.clear W0 9 m0) (by decide +kernel)
theorem clear_wrong3 : ¬ Law { F0 with clear := fun W o m => (let r := Sgh.clear W o m; (0, { r.2 with info := m.info })) } := fun q => absurd (q.clear W0 9 m0) (by decide +kernel)
theorem clear_wrong4 : ¬ Law { F0 with clear := fun W o m => (-1, (Sgh.clear W o m).2) } := fun q => absurd (q.clear W0 9 m0) (by decide +kernel)
theorem free_wrong1 : ¬ Law { F0 with free := fun W o m => m } := fun q => absurd (q.free W0 9 m0) (by decide +kernel)
theorem free_wrong2 : ¬ Law { F0 with free := fun W o m => { Sgh.free W o m with timer := m.timer } } := fun q => absurd (q.free W0 9 m0) (by decide +kernel)
theorem free_wrong3 : ¬ Law { F0 with free := fun W o m => Sgh.free (alter W fun c => match c with | .decref _ => .decref 40 | c => c) o m } := fun q => absurd (q.free W0 9 m0) (by decide +kernel)
theorem initModule_wrong1 : ¬ Law { F0 with initModule := fun W m => W.obj (.defInit "signal") m } := fun q => absurd (q.initModule W0 m0) (by decide +kernel)
theorem initModule_wrong2 : ¬ Law { F0 with initModule := fun W m => (0, m) } := fun q => absurd (q.initModule W0 m0) (by decide +kernel)
theorem initModule_wrong3 : ¬ Law { F0 with initModule := fun W m => (1, (Sgh.initModule W m).2) } := fun q => absurd (q.initModule W0 m0) (by decide +kernel)
theorem fill_wrong1 : ¬ Law { F0 with fill := fun W i m => Sgh.fill W { i with errno := i.code, code := i.errno } m } := fun q => absurd (q.fill W0 i0 m0) (by decide +kernel)
theorem fill_wrong2 : ¬ Law { F0 with fill := fun W i m => Sgh.fill W { i with pid := i.uid, uid := i.pid.toNat } m } := fun q => absurd (q.fill W0 i0 m0) (by decide +kernel)
theorem fill_wrong3 : ¬ Law { F0 with fill := fun W i m => Sgh.fill (alter W fun c => match c with | .long n => if n = 1000 * 2 ^ 32 + 77 then .long 0 else .long n | c => c) i m } := fun q => absurd (q.fill W0 i0 m0) (by decide +kernel)
theorem fill_wrong4 : ¬ Law { F0 with fill := fun W i m => Sgh.fill (deaf W fun c => c = .occurred) i m } := fun q => absurd (q.fill (no (fun c => c = .occurred) 1) i0 m0) (by decide +kernel)
theorem fill_wrong5 : ¬ Law { F0 with fill := fun W i m => Sgh.fill (deaf W (fun c => c = .structNew 41) 50) i m } := fun q => absurd (q.fill (no fun c => c = .structNew 41) i0 m0) (by decide +kernel)
theorem waitinfo_wrong1 : ¬ Law { F0 with waitinfo := fun W n o k m => sigwaitinfo (without W isGil) n o k m } := fun q => absurd (waitinfo_same q W0 9 512 m0 (by decide +kernel)) (by decide +kernel)
theorem waitinfo_wrong2 : ¬ Law { F0 with waitinfo := fun W n o k m => sigwaitinfo W n o (k + 1) m } := fun q => absurd (waitinfo_same q W0 9 512 m0 (by decide +kernel)) (by decide +kernel)
theorem waitinfo_wrong3 : ¬ Law { F0 with waitinfo := fun W n o k m => (sigwaitinfo W n o k m).map fun r => (0, r.2) } := fun q => absurd (waitinfo_same q (once 0) 9 512 m0 (by decide +kernel)) (by decide +kernel)
theorem waitinfo_wrong4 : ¬ Law { F0 with waitinfo := fun W n o k m => sigwaitinfo (deaf W isWait) n o k m } := fun q => absurd (waitinfo_same q (once 0 9) 9 512 m0 (by decide +kernel)) (by decide +kernel)
theorem waitinfo_wrong5 : ¬ Law { F0 with waitinfo := fun W n o k m => sigwaitinfo (without W fun c => c = .breaker) n o k m } := fun q => absurd (waitinfo_same q (once 0) 9 512 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong1 : ¬ Law { F0 with timedwait := fun W n o k t m => sigtimedwait (without W isGil) n o k t m } := fun q => absurd (timedwait_same q W0 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong2 : ¬ Law { F0 with timedwait := fun W n o k t m => sigtimedwait { W with ask := fun c m => let a := W.ask c m; if isSecs c then ({ a.1 with a := 0 }, a.2) else a } n o k t m } := fun q => absurd (timedwait_same q (but isSecs { a := -1 }) 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong3 : ¬ Law { F0 with timedwait := fun W n o k t m => (sigtimedwait W n o k t m).map fun r => (0, r.2) } := fun q => absurd (timedwait_same q (once 0 11) 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong4 : ¬ Law { F0 with timedwait := fun W n o k t m => sigtimedwait (alter W fun c => match c with | .asTimespec _ => .asTimespec 1500000000 | c => c) n o k t m } := fun q => absurd (timedwait_same q (once 600) 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong5 : ¬ Law { F0 with timedwait := fun W n o k t m => (sigtimedwait W n o k t m).map fun r => (1, r.2) } := fun q => absurd (timedwait_same q (once (-1)) 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem timedwait_wrong6 : ¬ Law { F0 with timedwait := fun W n o k t m => sigtimedwait (alter W fun c => match c with | .fromSeconds o _ => .fromSeconds o 0 | c => c) n o k t m } := fun q => absurd (timedwait_same q W0 9 512 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong1 : ¬ Law { F0 with converter := fun W n o m => (sigsetConverter W n o m).map fun r => (r.1.map (· * 2), r.2) } := fun q => absurd (converter_same q (items 1 64 22 0) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong2 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (alter W fun c => match c with | .raise a _ => .raise a "signal number out of range" | c => c) n o m } := fun q => absurd (converter_same q (items 1 65 22 0) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong3 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (without W isWarn) n o m } := fun q => absurd (converter_same q (items 32 3 22 0) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong4 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (deaf W isAdd) n o m } := fun q => absurd (converter_same q (items 32 3 22 0) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong5 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (deaf W fun c => c = .occurred) n o m } := fun q => absurd (converter_same q (items 1 2 22 1) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong6 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (without W fun c => c = .decref 50) n o m } := fun q => absurd (converter_same q (items 1 2 22 0) 20 m0 (by decide +kernel)) (by decide +kernel)
theorem converter_wrong7 : ¬ Law { F0 with converter := fun W n o m => sigsetConverter (deaf W isWarn) n o m } := fun q => absurd (converter_same q (items 32 3 22 1) 20 m0 (by decide +kernel)) (by decide +kernel)

end PyLean.CoreLibs.Sgh
