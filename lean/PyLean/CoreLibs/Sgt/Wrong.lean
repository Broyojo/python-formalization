import PyLean.CoreLibs.Sgt.Proofs

/-! Wrong functions that the laws for the timers, the sets of signals and the functions that send a signal or wait for one refute. -/

namespace PyLean.CoreLibs.Sgt
open PyLean.Binary64 (F64)
set_option maxRecDepth 20000

abbrev L := List Call
/-- A world that writes down the calls and answers each in the same way -/
def w (ans : Call → Ans) : World L := ⟨fun c s => (ans c, c :: s)⟩
/-- No call fails; a mask has the signals 1 and 15 -/
def good : Call → Ans
  | .moduleState _ | .newSet | .long _ | .float _ | .pair .. | .str _ => { r := 50 }
  | .alarm _ => { r := 7 } | .strsignal _ => { text := some "Hangup".toList }
  | .getAction _ => { a := 335544320, b := 3 }
  | .fromSeconds .. => { a := 1500000000 } | .asTimeval .. => { a := 1, b := 500000 }
  | .setitimer .. | .getitimer _ => { a := 2, b := 250000, c := 1, d := 0 }
  | .sigmask .. | .sigpending | .fillset => { a := 16385 } | .sigwait _ => { a := 15 }
  | _ => {}
def but (p : Call → Bool) (a : Ans) : Call → Ans := fun c => if p c then a else good c
def W0 := w good
def no (p : Call → Bool) (r : Int := 0) : World L := w (fun c => if p c then { good c with r := r } else good c)
/-- Each call is replaced by another, is left out, or its number is replaced. -/
def alter {S : Type} (W : World S) (g : Call → Call) : World S := ⟨fun c => W.ask (g c)⟩
def without {S : Type} (W : World S) (p : Call → Bool) : World S := ⟨fun c s => if p c then ({}, s) else W.ask c s⟩
def deaf {S : Type} (W : World S) (p : Call → Bool) (n : Int := 0) : World S := ⟨fun c s => if p c then ({ (W.ask c s).1 with r := n }, (W.ask c s).2) else W.ask c s⟩
def isCheck : Call → Bool | .checkSignals => true | _ => false
def isErrno : Call → Bool | .fromErrno .. => true | _ => false
def isRaise : Call → Bool | .raise .. => true | _ => false
def isDecref : Call → Bool | .decref _ => true | _ => false
def isSend : Call → Bool | .raiseSig _ | .kill .. | .setAction .. | .setitimer .. | .getitimer _ | .sigmask .. | .sigpending | .sigwait _ | .fillset => true | _ => false
def isSecs : Call → Bool | .fromSeconds .. => true | _ => false
def isVal : Call → Bool | .asTimeval .. => true | _ => false
def isStrsig : Call → Bool | .strsignal _ => true | _ => false
def isAudit : Call → Bool | .audit .. => true | _ => false
def isAdd : Call → Bool | .setAdd .. => true | _ => false
def isGil : Call → Bool | .detach | .attach => true | _ => false
def said (t : String) : World L := w (but isStrsig { text := some t.toList })
def floor : Call → Call | .fromSeconds o _ => .fromSeconds o 0 | c => c
def iv : Ans := { a := 2, b := 250000, c := 1, d := 0 }
abbrev F0 : Fns L := fns

theorem state_wrong1 : ¬ Law { F0 with state := fun W m s => (50, s) } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong2 : ¬ Law { F0 with state := fun W m s => W.obj (.moduleState 1) s } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem state_wrong3 : ¬ Law { F0 with state := fun W m s => (9, W.act (.moduleState m) s) } := fun q => absurd (q.state W0 9 []) (by decide +kernel)
theorem time_wrong1 : ¬ Law { F0 with time := fun W o s => timeval (alter W floor) o s } := fun q => absurd (q.time W0 20 []) (by decide +kernel)
theorem time_wrong2 : ¬ Law { F0 with time := fun W o s => (some (1, 500001), (timeval W o s).2) } := fun q => absurd (q.time W0 20 []) (by decide +kernel)
theorem time_wrong3 : ¬ Law { F0 with time := fun W o s => timeval (deaf W isSecs) o s } := fun q => absurd (q.time (no isSecs (-1)) 20 []) (by decide +kernel)
theorem time_wrong4 : ¬ Law { F0 with time := fun W o s => timeval (deaf W isVal) o s } := fun q => absurd (q.time (no isVal (-1)) 20 []) (by decide +kernel)
theorem time_wrong5 : ¬ Law { F0 with time := fun W o s => (none, s) } := fun q => absurd (q.time W0 0 []) (by decide +kernel)
theorem double_wrong1 : ¬ Law { F0 with double := fun a b => F64.ofInt a } := fun q => absurd (q.double 1 500000) (by decide +kernel)
theorem double_wrong2 : ¬ Law { F0 with double := fun a b => F64.add (F64.ofInt a) (F64.ofInt b) } := fun q => absurd (q.double 1 500000) (by decide +kernel)
theorem double_wrong3 : ¬ Law { F0 with double := fun a b => F64.div (F64.ofInt (a + b)) (F64.ofInt 1000000) } := fun q => absurd (q.double 1 500000) (by decide +kernel)
theorem retval_wrong1 : ¬ Law { F0 with retval := fun W o s => Sgt.retval W { o with a := o.c, b := o.d, c := o.a, d := o.b } s } := fun q => absurd (q.retval W0 iv []) (by decide +kernel)
theorem retval_wrong2 : ¬ Law { F0 with retval := fun W o s => Sgt.retval (deaf W (fun c => c = .float (Sgt.double 2 250000)) 50) o s } := fun q => absurd (q.retval (no (fun c => c = .float (Sgt.double 2 250000))) iv []) (by decide +kernel)
theorem retval_wrong3 : ¬ Law { F0 with retval := fun W o s => Sgt.retval (without W isDecref) o s } := fun q => absurd (q.retval (no (fun c => c = .float (Sgt.double 1 0))) iv []) (by decide +kernel)
theorem defaultInt_wrong1 : ¬ Law { F0 with defaultInt := fun W s => (1, W.act .interrupt s) } := fun q => absurd (q.defaultInt W0 []) (by decide +kernel)
theorem defaultInt_wrong2 : ¬ Law { F0 with defaultInt := fun W s => (0, s) } := fun q => absurd (q.defaultInt W0 []) (by decide +kernel)
theorem defaultInt_wrong3 : ¬ Law { F0 with defaultInt := fun W s => (0, W.act (.raise "KeyboardInterrupt" "") s) } := fun q => absurd (q.defaultInt W0 []) (by decide +kernel)
theorem alarm_wrong1 : ¬ Law { F0 with alarm := fun W n s => (n, (Sgt.alarm W n s).2) } := fun q => absurd (q.alarm W0 5 []) (by decide +kernel)
theorem alarm_wrong2 : ¬ Law { F0 with alarm := fun W n s => Sgt.alarm W 0 s } := fun q => absurd (q.alarm W0 5 []) (by decide +kernel)
theorem alarm_wrong3 : ¬ Law { F0 with alarm := fun W n s => (7, s) } := fun q => absurd (q.alarm W0 5 []) (by decide +kernel)
theorem pause_wrong1 : ¬ Law { F0 with pause := fun W s => Sgt.pause (without W isGil) s } := fun q => absurd (q.pause W0 []) (by decide +kernel)
theorem pause_wrong2 : ¬ Law { F0 with pause := fun W s => Sgt.pause (without W isCheck) s } := fun q => absurd (q.pause W0 []) (by decide +kernel)
theorem pause_wrong3 : ¬ Law { F0 with pause := fun W s => Sgt.pause (deaf W isCheck) s } := fun q => absurd (q.pause (no isCheck (-1)) []) (by decide +kernel)
theorem raiseSignal_wrong1 : ¬ Law { F0 with raiseSignal := fun W n s => Sgt.raiseSignal (without W isCheck) n s } := fun q => absurd (q.raiseSignal W0 15 []) (by decide +kernel)
theorem raiseSignal_wrong2 : ¬ Law { F0 with raiseSignal := fun W n s => Sgt.raiseSignal (deaf W isSend) n s } := fun q => absurd (q.raiseSignal (no isSend (-1)) 15 []) (by decide +kernel)
theorem raiseSignal_wrong3 : ¬ Law { F0 with raiseSignal := fun W n s => Sgt.raiseSignal (deaf W isCheck) n s } := fun q => absurd (q.raiseSignal (no isCheck (-1)) 15 []) (by decide +kernel)
theorem raiseSignal_wrong4 : ¬ Law { F0 with raiseSignal := fun W n s => Sgt.raiseSignal (alter W fun c => match c with | .fromErrno b _ => .fromErrno b (some (-1)) | c => c) n s } := fun q => absurd (q.raiseSignal (no isSend (-1)) 15 []) (by decide +kernel)
theorem strsignal_wrong1 : ¬ Law { F0 with strsignal := fun W n s => (1, s) } := fun q => absurd (q.strsignal W0 65 []) (by decide +kernel)
theorem strsignal_wrong2 : ¬ Law { F0 with strsignal := fun W n s => (if n = 64 then (0, W.act (.raise "ValueError" "signal number out of range") s) else Sgt.strsignal W n s) } := fun q => absurd (q.strsignal W0 64 []) (by decide +kernel)
theorem strsignal_wrong3 : ¬ Law { F0 with strsignal := fun W n s => (50, (Sgt.strsignal W n s).2) } := fun q => absurd (q.strsignal (said "Unknown signal 32") 32 []) (by decide +kernel)
theorem strsignal_wrong4 : ¬ Law { F0 with strsignal := fun W n s => (let a := W.ask (.strsignal n) s; if "Unknown signal".toList.isPrefixOf (a.1.text.getD []) then (1, a.2) else W.obj (.str (a.1.text.getD [])) a.2) } := fun q => absurd (q.strsignal (said "An Unknown signal") 32 []) (by decide +kernel)
theorem strsignal_wrong5 : ¬ Law { F0 with strsignal := fun W n s => (let a := W.ask (.strsignal n) s; W.obj (.str (a.1.text.getD [])) a.2) } := fun q => absurd (q.strsignal (w (but isStrsig { text := some "Hangup".toList, errno := 22 })) 1 []) (by decide +kernel)
theorem siginterrupt_wrong1 : ¬ Law { F0 with siginterrupt := fun W n f s => Sgt.siginterrupt W n (1 - f) s } := fun q => absurd (q.siginterrupt W0 15 1 []) (by decide +kernel)
theorem siginterrupt_wrong2 : ¬ Law { F0 with siginterrupt := fun W n f s => Sgt.siginterrupt (alter W fun c => match c with | .setAction n _ r => .setAction n 268435456 r | c => c) n f s } := fun q => absurd (q.siginterrupt W0 15 0 []) (by decide +kernel)
theorem siginterrupt_wrong3 : ¬ Law { F0 with siginterrupt := fun W n f s => Sgt.siginterrupt W 64 f s } := fun q => absurd (q.siginterrupt W0 65 0 []) (by decide +kernel)
theorem siginterrupt_wrong4 : ¬ Law { F0 with siginterrupt := fun W n f s => Sgt.siginterrupt (deaf W isSend) n f s } := fun q => absurd (q.siginterrupt (no isSend (-1)) 15 0 []) (by decide +kernel)
theorem siginterrupt_wrong5 : ¬ Law { F0 with siginterrupt := fun W n f s => Sgt.siginterrupt (alter W fun c => match c with | .setAction n f _ => .setAction n f 0 | c => c) n f s } := fun q => absurd (q.siginterrupt W0 15 0 []) (by decide +kernel)
theorem setitimer_wrong1 : ¬ Law { F0 with setitimer := fun W m h o i s => Sgt.setitimer W m h o o s } := fun q => absurd (q.setitimer W0 9 0 20 0 []) (by decide +kernel)
theorem setitimer_wrong2 : ¬ Law { F0 with setitimer := fun W m h o i s => Sgt.setitimer W m h i o s } := fun q => absurd (q.setitimer W0 9 0 20 30 []) (by decide +kernel)
theorem setitimer_wrong3 : ¬ Law { F0 with setitimer := fun W m h o i s => Sgt.setitimer (alter W fun c => match c with | .fromErrno _ e => .fromErrno false e | c => c) m h o i s } := fun q => absurd (q.setitimer (no isSend (-1)) 9 7 20 0 []) (by decide +kernel)
theorem setitimer_wrong4 : ¬ Law { F0 with setitimer := fun W m h o i s => Sgt.setitimer (deaf W isSend) m h o i s } := fun q => absurd (q.setitimer (no isSend (-1)) 9 7 20 0 []) (by decide +kernel)
theorem setitimer_wrong5 : ¬ Law { F0 with setitimer := fun W m h o i s => (1, (Sgt.setitimer W m h o i s).2) } := fun q => absurd (q.setitimer W0 9 0 20 0 []) (by decide +kernel)
theorem getitimer_wrong1 : ¬ Law { F0 with getitimer := fun W m h s => Sgt.getitimer W m 1 s } := fun q => absurd (q.getitimer W0 9 0 []) (by decide +kernel)
theorem getitimer_wrong2 : ¬ Law { F0 with getitimer := fun W m h s => Sgt.getitimer (alter W fun c => match c with | .fromErrno _ e => .fromErrno false e | c => c) m h s } := fun q => absurd (q.getitimer (no isSend (-1)) 9 7 []) (by decide +kernel)
theorem getitimer_wrong3 : ¬ Law { F0 with getitimer := fun W m h s => Sgt.getitimer (deaf W isSend) m h s } := fun q => absurd (q.getitimer (no isSend (-1)) 9 7 []) (by decide +kernel)
theorem getitimer_wrong4 : ¬ Law { F0 with getitimer := fun W m h s => Sgt.getitimer (without W fun c => c = .moduleState 9) m h s } := fun q => absurd (q.getitimer W0 9 0 []) (by decide +kernel)
theorem setOf_wrong1 : ¬ Law { F0 with setOf := fun W k s => Sgt.setOf W (k * 2) s } := fun q => absurd (q.setOf W0 16385 []) (by decide +kernel)
theorem setOf_wrong2 : ¬ Law { F0 with setOf := fun W k s => Sgt.setOf W (k % 9223372036854775808) s } := fun q => absurd (q.setOf W0 9223372036854775809 []) (by decide +kernel)
theorem setOf_wrong3 : ¬ Law { F0 with setOf := fun W k s => Sgt.setOf (deaf W isAdd) k s } := fun q => absurd (q.setOf (no isAdd (-1)) 16385 []) (by decide +kernel)
theorem setOf_wrong4 : ¬ Law { F0 with setOf := fun W k s => Sgt.setOf (without W isDecref) k s } := fun q => absurd (q.setOf (no fun c => c = .long 15) 16385 []) (by decide +kernel)
theorem setOf_wrong5 : ¬ Law { F0 with setOf := fun W k s => Sgt.setOf (deaf W (fun c => c = .newSet) 50) k s } := fun q => absurd (q.setOf (no fun c => c = .newSet) 1 []) (by decide +kernel)
theorem sigmask_wrong1 : ¬ Law { F0 with sigmask := fun W h k s => Sgt.sigmask (without W isCheck) h k s } := fun q => absurd (q.sigmask W0 0 1 []) (by decide +kernel)
theorem sigmask_wrong2 : ¬ Law { F0 with sigmask := fun W h k s => (let p := W.ask (.sigmask h k) s; Sgt.setOf W k (W.act .checkSignals p.2)) } := fun q => absurd (q.sigmask W0 0 1 []) (by decide +kernel)
theorem sigmask_wrong3 : ¬ Law { F0 with sigmask := fun W h k s => Sgt.sigmask (alter W fun c => match c with | .fromErrno b _ => .fromErrno b none | c => c) h k s } := fun q => absurd (q.sigmask (no isSend 22) 9 1 []) (by decide +kernel)
theorem sigmask_wrong4 : ¬ Law { F0 with sigmask := fun W h k s => Sgt.sigmask (deaf W isSend) h k s } := fun q => absurd (q.sigmask (no isSend 22) 9 1 []) (by decide +kernel)
theorem sigpending_wrong1 : ¬ Law { F0 with sigpending := fun W s => Sgt.setOf W 0 (W.ask .sigpending s).2 } := fun q => absurd (q.sigpending W0 []) (by decide +kernel)
theorem sigpending_wrong2 : ¬ Law { F0 with sigpending := fun W s => Sgt.sigpending (deaf W isSend) s } := fun q => absurd (q.sigpending (no isSend (-1)) []) (by decide +kernel)
theorem sigpending_wrong3 : ¬ Law { F0 with sigpending := fun W s => Sgt.sigpending (without W isErrno) s } := fun q => absurd (q.sigpending (no isSend (-1)) []) (by decide +kernel)
theorem sigwait_wrong1 : ¬ Law { F0 with sigwait := fun W k s => Sgt.sigwait (without W isGil) k s } := fun q => absurd (q.sigwait W0 1 []) (by decide +kernel)
theorem sigwait_wrong2 : ¬ Law { F0 with sigwait := fun W k s => Sgt.sigwait (alter W fun c => match c with | .fromErrno b _ => .fromErrno b none | c => c) k s } := fun q => absurd (q.sigwait (no isSend 22) 1 []) (by decide +kernel)
theorem sigwait_wrong3 : ¬ Law { F0 with sigwait := fun W k s => Sgt.sigwait (deaf W isSend) k s } := fun q => absurd (q.sigwait (no isSend 22) 1 []) (by decide +kernel)
theorem sigwait_wrong4 : ¬ Law { F0 with sigwait := fun W k s => Sgt.sigwait W (k + 1) s } := fun q => absurd (q.sigwait W0 1 []) (by decide +kernel)
theorem valid_wrong1 : ¬ Law { F0 with valid := fun W s => Sgt.setOf W (2 ^ 64 - 1) s } := fun q => absurd (q.valid W0 []) (by decide +kernel)
theorem valid_wrong2 : ¬ Law { F0 with valid := fun W s => validSignals (deaf W isSend) s } := fun q => absurd (q.valid (no isSend (-1)) []) (by decide +kernel)
theorem valid_wrong3 : ¬ Law { F0 with valid := fun W s => (Sgt.sigpending W s) } := fun q => absurd (q.valid (no fun c => c = .emptyset) []) (by decide +kernel)
theorem kill_wrong1 : ¬ Law { F0 with kill := fun W t n s => pthreadKill (without W isAudit) t n s } := fun q => absurd (q.kill W0 5 15 []) (by decide +kernel)
theorem kill_wrong2 : ¬ Law { F0 with kill := fun W t n s => pthreadKill (deaf W isAudit) t n s } := fun q => absurd (q.kill (no isAudit (-1)) 5 15 []) (by decide +kernel)
theorem kill_wrong3 : ¬ Law { F0 with kill := fun W t n s => pthreadKill (alter W fun c => match c with | .fromErrno b _ => .fromErrno b none | c => c) t n s } := fun q => absurd (q.kill (no isSend 3) 5 15 []) (by decide +kernel)
theorem kill_wrong4 : ¬ Law { F0 with kill := fun W t n s => pthreadKill (deaf W isCheck) t n s } := fun q => absurd (q.kill (no isCheck (-1)) 5 15 []) (by decide +kernel)

end PyLean.CoreLibs.Sgt
