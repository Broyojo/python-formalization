import PyLean.CoreLibs.Stf.Proofs

/-! Functions that the laws of Stf refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Stf.Wrong
open PyLean.CoreLibs.Flp (T cs)

/-- The state: the trace function, the profile function, the one of the frame, the two hooks, and what was called -/
structure S0 where
  trace : Option Nat := none
  profile : Option Nat := none
  frame : Option Nat := none
  first : Option Nat := none
  final_ : Option Nat := none
  log : List (List Nat) := []
  deriving DecidableEq
def note (s : S0) (l : List Nat) : S0 := { s with log := s.log ++ [l] }
def num (f : Func) : Nat := match f with | .null => 0 | .trace => 1 | .profile => 2
/-- Objects are numbers: 0 is None, 5 cannot be called and is no hook, calling 6 raises, 7 gives None, 8 gives 9; 66 is refused by each setter. -/
def W0 : World Nat S0 where
  nothing := 0
  text t := 100 + (t.headD 'x').toNat + t.length
  callable o := o ≠ 5
  call c l s := (if c = 6 then none else if c = 7 then some 0 else some 9, note s (c :: l))
  setTrace f o s := if o = some 66 then (-1, note s [1]) else (0, { note s [1, num f] with trace := o })
  setProfile f o s := if o = some 66 then (-1, note s [2]) else (0, { note s [2, num f] with profile := o })
  setTraceAll f o s := if o = some 66 then (-1, note s [3]) else (0, { note s [3, num f] with trace := o })
  setProfileAll f o s := if o = some 66 then (-1, note s [4]) else (0, { note s [4, num f] with profile := o })
  traceObj s := s.trace
  profileObj s := s.profile
  fTrace _ s := s.frame
  setFTrace _ o s := { s with frame := o }
  parse a k f n s := (if f = cs "|OO" ∧ n = [cs "firstiter", cs "finalizer"] then (if a = 99 then none else some (if a = 0 then none else some (a - 1), k)) else none, s)
  typeError t o s := note s [20, t.length, (t.getD 9 'x').toNat, (t.getD 11 'x').toNat, o]
  firstiter s := s.first
  finalizer s := s.final_
  setFirstiter o s := if o = some 66 then (-1, note s [5]) else (0, { s with first := o })
  setFinalizer o s := if o = some 66 then (-1, note s [6]) else (0, { s with final_ := o })
  newHooks s := (some 50, s)
  setItem h i o s := note s [30, h, i, o]

/-! Ordinary calls: settrace(8) and gettrace(); a call event, whose answer becomes the trace function of the frame; set_asyncgen_hooks(finalizer=8) -/
theorem settrace_use : settrace_ W0 8 {} = (some 0, { trace := some 8, log := [[1, 1]] }) ∧ gettrace_ W0 { trace := some 8 } = (some 8, { trace := some 8 }) ∧ gettrace_ W0 {} = (some 0, {}) := by decide +kernel
theorem trace_use : trace_ W0 8 40 0 none {} = (0, { frame := some 9, log := [[8, 40, 203, 0]] }) := by decide +kernel
theorem setHooks_use : setHooks_ W0 0 (some 8) { first := some 7 } = (some 0, { first := some 7, final_ := some 8 }) := by decide +kernel

/-! ### call_trampoline(): another name, NULL stays a hole that is left out, the frame is lost -/
theorem call_wrong1 : ¬Law { fns with call := fun W c f w a s => W.call c [f, W.text (if w = 7 then cs "line" else whatstrings.getD w.val []), a.getD W.nothing] s } := fun q => absurd (call_det q W0 8 40 7 none {}) (by decide +kernel)
theorem call_wrong2 : ¬Law { fns with call := fun W c f w a s => W.call c ([f, W.text (whatstrings.getD w.val [])] ++ a.toList) s } := fun q => absurd (call_det q W0 8 40 1 none {}) (by decide +kernel)
theorem call_wrong3 : ¬Law { fns with call := fun W c _ w a s => call_ W c W.nothing w a s } := fun q => absurd (call_det q W0 8 40 1 none {}) (by decide +kernel)

/-! ### profile_trampoline(): after an exception the function stays, or the trace function goes; an exception is not told -/
theorem profile_wrong1 : ¬Law { fns with profile := fun W => profile_ { W with setProfile := fun _ _ s => (0, s) } } := fun q => absurd (profile_det q W0 6 40 1 none { profile := some 6 }) (by decide +kernel)
theorem profile_wrong2 : ¬Law { fns with profile := fun W => profile_ { W with setProfile := W.setTrace } } := fun q => absurd (profile_det q W0 6 40 1 none { profile := some 6, trace := some 8 }) (by decide +kernel)
theorem profile_wrong3 : ¬Law { fns with profile := fun W a b c d s => (0, (profile_ W a b c d s).2) } := fun q => absurd (profile_det q W0 6 40 1 none {}) (by decide +kernel)

/-! ### trace_trampoline(): the function of the thread is called for each event; None takes the function of the frame away; after an exception the function of the frame stays, or that of the thread; the answer is not kept -/
theorem trace_wrong1 : ¬Law { fns with trace := fun W f fr w a s => trace_ { W with fTrace := fun _ _ => some f } f fr w a s } := fun q => absurd (trace_det q W0 8 40 2 none {}) (by decide +kernel)
theorem trace_wrong2 : ¬Law { fns with trace := fun W f fr w a s => let r := trace_ W f fr w a s; if (call_ W f fr w a s).1 = some W.nothing then (r.1, W.setFTrace fr none r.2) else r } := fun q => absurd (trace_det q W0 7 40 0 none { frame := some 8 }) (by decide +kernel)
theorem trace_wrong3 : ¬Law { fns with trace := fun W => trace_ { W with setFTrace := fun f o s => if o = none then s else W.setFTrace f o s } } := fun q => absurd (trace_det q W0 8 40 2 none { frame := some 6 }) (by decide +kernel)
theorem trace_wrong4 : ¬Law { fns with trace := fun W => trace_ { W with setTrace := fun _ _ s => (0, s) } } := fun q => absurd (trace_det q W0 6 40 0 none { trace := some 6 }) (by decide +kernel)
theorem trace_wrong5 : ¬Law { fns with trace := fun W => trace_ { W with setFTrace := fun f o s => if o = none then W.setFTrace f o s else s } } := fun q => absurd (trace_det q W0 8 40 0 none {}) (by decide +kernel)

/-! ### The four setters: None is set as a function; an exception is dropped; the other trampoline; one thread for all, or all for one -/
theorem settrace_wrong1 : ¬Law { fns with settrace := fun W f s => let r := W.setTrace .trace (some f) s; if r.1 < 0 then (none, r.2) else (some W.nothing, r.2) } := fun q => absurd (settrace_det q W0 0 {}) (by decide +kernel)
theorem settrace_wrong2 : ¬Law { fns with settrace := fun W f s => (some W.nothing, (settrace_ W f s).2) } := fun q => absurd (settrace_det q W0 66 {}) (by decide +kernel)
theorem settrace_wrong3 : ¬Law { fns with settrace := settraceAll_ } := fun q => absurd (settrace_det q W0 8 {}) (by decide +kernel)
theorem settraceAll_wrong1 : ¬Law { fns with settraceAll := settrace_ } := fun q => absurd (settraceAll_det q W0 8 {}) (by decide +kernel)
theorem settraceAll_wrong2 : ¬Law { fns with settraceAll := fun W f s => (some W.nothing, (settraceAll_ W f s).2) } := fun q => absurd (settraceAll_det q W0 66 {}) (by decide +kernel)
theorem settraceAll_wrong3 : ¬Law { fns with settraceAll := fun W f s => let r := W.setTraceAll .trace (some f) s; if r.1 < 0 then (none, r.2) else (some W.nothing, r.2) } := fun q => absurd (settraceAll_det q W0 0 {}) (by decide +kernel)
theorem setprofile_wrong1 : ¬Law { fns with setprofile := settrace_ } := fun q => absurd (setprofile_det q W0 8 {}) (by decide +kernel)
theorem setprofile_wrong2 : ¬Law { fns with setprofile := fun W f s => (some W.nothing, (setprofile_ W f s).2) } := fun q => absurd (setprofile_det q W0 66 {}) (by decide +kernel)
theorem setprofile_wrong3 : ¬Law { fns with setprofile := fun W => setprofile_ { W with setProfile := fun f o s => W.setProfile (if f = .profile then .trace else f) o s } } := fun q => absurd (setprofile_det q W0 8 {}) (by decide +kernel)
theorem setprofileAll_wrong1 : ¬Law { fns with setprofileAll := setprofile_ } := fun q => absurd (setprofileAll_det q W0 8 {}) (by decide +kernel)
theorem setprofileAll_wrong2 : ¬Law { fns with setprofileAll := fun W f s => (some W.nothing, (setprofileAll_ W f s).2) } := fun q => absurd (setprofileAll_det q W0 66 {}) (by decide +kernel)
theorem setprofileAll_wrong3 : ¬Law { fns with setprofileAll := fun W => setprofileAll_ { W with setProfileAll := fun f o s => W.setProfileAll (if f = .profile then .trace else f) o s } } := fun q => absurd (setprofileAll_det q W0 8 {}) (by decide +kernel)

/-! ### gettrace(), getprofile(): the other function, an exception for none, None at all times -/
theorem gettrace_wrong1 : ¬Law { fns with gettrace := getprofile_ } := fun q => absurd (gettrace_det q W0 { trace := some 8 }) (by decide +kernel)
theorem gettrace_wrong2 : ¬Law { fns with gettrace := fun W s => (W.traceObj s, s) } := fun q => absurd (gettrace_det q W0 {}) (by decide +kernel)
theorem gettrace_wrong3 : ¬Law { fns with gettrace := fun W s => (some W.nothing, s) } := fun q => absurd (gettrace_det q W0 { trace := some 8 }) (by decide +kernel)
theorem getprofile_wrong1 : ¬Law { fns with getprofile := gettrace_ } := fun q => absurd (getprofile_det q W0 { trace := some 8 }) (by decide +kernel)
theorem getprofile_wrong2 : ¬Law { fns with getprofile := fun W s => (W.profileObj s, s) } := fun q => absurd (getprofile_det q W0 {}) (by decide +kernel)
theorem getprofile_wrong3 : ¬Law { fns with getprofile := fun W s => (some W.nothing, s) } := fun q => absurd (getprofile_det q W0 { profile := some 8 }) (by decide +kernel)

/-! ### set_asyncgen_hooks(): a hook that is not given is taken away; firstiter is checked first; the finalizer is not set back; another text; another keyword; what is no hook is set; None is refused -/
theorem setHooks_wrong1 : ¬Law { fns with setHooks := fun W => setHooks_ { W with parse := fun a k f n s => let r := W.parse a k f n s; (r.1.map fun p => (some (p.1.getD W.nothing), some (p.2.getD W.nothing)), r.2) } } := fun q => absurd (setHooks_det q W0 0 (some 8) { first := some 7 }) (by decide +kernel)
theorem setHooks_wrong2 : ¬Law { fns with setHooks := fun W a k s => match (W.parse a k (cs "|OO") hookNames s).1 with | some (some f, _) => if f ≠ W.nothing ∧ W.callable f = false then (none, W.typeError (cs "callable firstiter expected, got ") f (W.parse a k (cs "|OO") hookNames s).2) else setHooks_ W a k s | _ => setHooks_ W a k s } := fun q => absurd (setHooks_det q W0 6 (some 5) {}) (by decide +kernel)
theorem setHooks_wrong3 : ¬Law { fns with setHooks := fun W a k s => let r := setHooks_ W a k s; if r.1 = none then (none, (W.setFinalizer (match W.parse a k (cs "|OO") hookNames s with | (some (_, some f), _) => some f | _ => W.finalizer s) r.2).2) else r } := fun q => absurd (setHooks_det q W0 67 (some 8) { final_ := some 7 }) (by decide +kernel)
theorem setHooks_wrong4 : ¬Law { fns with setHooks := fun W => setHooks_ { W with typeError := fun _ => W.typeError (cs "callable expected, got ") } } := fun q => absurd (setHooks_det q W0 0 (some 5) {}) (by decide +kernel)
theorem setHooks_wrong5 : ¬Law { fns with setHooks := fun W => setHooks_ { W with parse := fun a k f _ => W.parse a k f [cs "first", cs "finalizer"] } } := fun q => absurd (setHooks_det q W0 0 (some 8) {}) (by decide +kernel)
theorem setHooks_wrong6 : ¬Law { fns with setHooks := fun W => setHooks_ { W with callable := fun _ => true } } := fun q => absurd (setHooks_det q W0 6 none {}) (by decide +kernel)

/-! ### get_asyncgen_hooks(): the order is turned round; the answer is None; the finalizer is lost -/
theorem getHooks_wrong1 : ¬Law { fns with getHooks := fun W => getHooks_ { W with firstiter := W.finalizer, finalizer := W.firstiter } } := fun q => absurd (getHooks_det q W0 { first := some 7 }) (by decide +kernel)
theorem getHooks_wrong2 : ¬Law { fns with getHooks := fun W s => (some W.nothing, (getHooks_ W s).2) } := fun q => absurd (getHooks_det q W0 {}) (by decide +kernel)
theorem getHooks_wrong3 : ¬Law { fns with getHooks := fun W => getHooks_ { W with finalizer := fun _ => none } } := fun q => absurd (getHooks_det q W0 { final_ := some 7 }) (by decide +kernel)
end PyLean.CoreLibs.Stf.Wrong
