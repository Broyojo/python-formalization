import PyLean.CoreLibs.Stf.Model

/-! What the functions of Stf do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Stf
open PyLean.CoreLibs.Flp (T cs)

section
variable {O S : Type} (W : World O S)
/-- v is the object o, or None for NULL. -/
def OrNone (o : Option O) (v : O) : Prop := (∀ a, o = some a → v = a) ∧ (o = none → v = W.nothing)
/-- The names of the eight events PyTrace_CALL to PyTrace_OPCODE -/
def events : List (Fin 8 × T) := [(0, cs "call"), (1, cs "exception"), (2, cs "line"), (3, cs "return"), (4, cs "c_call"), (5, cs "c_exception"), (6, cs "c_return"), (7, cs "opcode")]
/-- A setter was called, and this was its answer: a negative number gives NULL, else None is returned. -/
def Done (c : Int × S) (r : Option O × S) : Prop := (c.1 < 0 → r = (none, c.2)) ∧ (0 ≤ c.1 → r = (some W.nothing, c.2))
/-- None takes the function away: NULL and NULL; another object is set with the trampoline. -/
def Sets (set : Func → Option O → S → Int × S) (func : Func) (f : O) (s : S) (r : Option O × S) : Prop :=
  (f = W.nothing → Done W (set .null none s) r) ∧ (f ≠ W.nothing → Done W (set func (some f) s) r)
/-- The hook o was not given (`none`) and nothing is set; or None takes the hook away; or it is set. -/
def After (set : Option O → S → Int × S) (o : Option O) (s : S) (failed next : S → Prop) : Prop :=
  let on (c : Int × S) : Prop := (c.1 < 0 → failed c.2) ∧ (0 ≤ c.1 → next c.2)
  (o = none → next s) ∧ ∀ f, o = some f → (f = W.nothing → on (set none s)) ∧ (f ≠ W.nothing → on (set (some f) s))
/-- o is given, and it is neither None nor callable. -/
def Bad (o : Option O) (f : O) : Prop := o = some f ∧ f ≠ W.nothing ∧ W.callable f = false
/-- What the trampoline of settrace() does when it calls c, with this answer of the call: NULL takes the trace function of the thread and that of the frame away; None changes nothing; another object becomes that of the frame. -/
def Traced (frame : O) (c : Option O × S) (r : Int × S) : Prop :=
  (c.1 = none → r = (-1, W.setFTrace frame none (W.setTrace .null none c.2).2)) ∧
  (c.1 = some W.nothing → r = (0, c.2)) ∧
  ∀ v, c.1 = some v → v ≠ W.nothing → r = (0, W.setFTrace frame (some v) c.2)
end

structure Fns where
  call : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Fin 8 → Option O → S → Option O × S
  profile : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Fin 8 → Option O → S → Int × S
  trace : ∀ {O S : Type} [DecidableEq O], World O S → O → O → Fin 8 → Option O → S → Int × S
  settrace : ∀ {O S : Type} [DecidableEq O], World O S → O → S → Option O × S
  settraceAll : ∀ {O S : Type} [DecidableEq O], World O S → O → S → Option O × S
  gettrace : ∀ {O S : Type} [DecidableEq O], World O S → S → Option O × S
  setprofile : ∀ {O S : Type} [DecidableEq O], World O S → O → S → Option O × S
  setprofileAll : ∀ {O S : Type} [DecidableEq O], World O S → O → S → Option O × S
  getprofile : ∀ {O S : Type} [DecidableEq O], World O S → S → Option O × S
  setHooks : ∀ {O S : Type} [DecidableEq O], World O S → O → Option O → S → Option O × S
  getHooks : ∀ {O S : Type} [DecidableEq O], World O S → S → Option O × S
def fns : Fns := ⟨fun W => call_ W, fun W => profile_ W, fun W => trace_ W, fun W => settrace_ W, fun W => settraceAll_ W, fun W => gettrace_ W, fun W => setprofile_ W, fun W => setprofileAll_ W, fun W => getprofile_ W, fun W => setHooks_ W, fun W => getHooks_ W⟩

structure Law (F : Fns) : Prop where
  call : ∀ {O S : Type} [DecidableEq O] (W : World O S) callback frame arg s v, OrNone W arg v → ∀ e ∈ events, F.call W callback frame e.1 arg s = W.call callback [frame, W.text e.2, v] s
  profile : ∀ {O S : Type} [DecidableEq O] (W : World O S) self frame what arg s, let c := F.call W self frame what arg s
    (c.1 = none → F.profile W self frame what arg s = (-1, (W.setProfile .null none c.2).2)) ∧ (c.1 ≠ none → F.profile W self frame what arg s = (0, c.2))
  trace : ∀ {O S : Type} [DecidableEq O] (W : World O S) self frame what arg s, let r := F.trace W self frame what arg s
    (what = 0 → Traced W frame (F.call W self frame what arg s) r) ∧
    (what ≠ 0 → (W.fTrace frame s = none → r = (0, s)) ∧ ∀ c, W.fTrace frame s = some c → Traced W frame (F.call W c frame what arg s) r)
  settrace : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, Sets W W.setTrace .trace f s (F.settrace W f s)
  settraceAll : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, Sets W W.setTraceAll .trace f s (F.settraceAll W f s)
  gettrace : ∀ {O S : Type} [DecidableEq O] (W : World O S) s v, OrNone W (W.traceObj s) v → F.gettrace W s = (some v, s)
  setprofile : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, Sets W W.setProfile .profile f s (F.setprofile W f s)
  setprofileAll : ∀ {O S : Type} [DecidableEq O] (W : World O S) f s, Sets W W.setProfileAll .profile f s (F.setprofileAll W f s)
  getprofile : ∀ {O S : Type} [DecidableEq O] (W : World O S) s v, OrNone W (W.profileObj s) v → F.getprofile W s = (some v, s)
  setHooks : ∀ {O S : Type} [DecidableEq O] (W : World O S) args kw s, let r := F.setHooks W args kw s
    let p := W.parse args kw (cs "|OO") [cs "firstiter", cs "finalizer"] s
    (p.1 = none → r = (none, p.2)) ∧
    ∀ firstiter finalizer, p.1 = some (firstiter, finalizer) →
      (∀ f, Bad W finalizer f → r = (none, W.typeError (cs "callable finalizer expected, got ") f p.2)) ∧
      ((∀ f, ¬Bad W finalizer f) →
        (∀ f, Bad W firstiter f → r = (none, W.typeError (cs "callable firstiter expected, got ") f p.2)) ∧
        ((∀ f, ¬Bad W firstiter f) →
          After W W.setFinalizer finalizer p.2 (fun t => r = (none, t)) fun t =>
          After W W.setFirstiter firstiter t (fun u => r = (none, (W.setFinalizer (W.finalizer p.2) u).2)) fun u => r = (some W.nothing, u)))
  getHooks : ∀ {O S : Type} [DecidableEq O] (W : World O S) s a b, OrNone W (W.firstiter s) a → OrNone W (W.finalizer s) b → let n := W.newHooks s
    (n.1 = none → F.getHooks W s = (none, n.2)) ∧ ∀ h, n.1 = some h → F.getHooks W s = (some h, W.setItem h 1 b (W.setItem h 0 a n.2))
end PyLean.CoreLibs.Stf
