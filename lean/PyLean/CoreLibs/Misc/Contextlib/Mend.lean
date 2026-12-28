import PyLean.CoreLibs.Misc.Contextlib.Props
import PyLean.CoreLibs.Misc.Contextlib.HeapLemmas

/-! `_GeneratorContextManager.__exit__` (Lib/contextlib.py:207-262, CPython 3.15.2) of a generator that does not
stop: the RuntimeError and the `close()`, written out. -/

namespace PyLean.CoreLibs.Misc.Contextlib.Mend

open PyLean PyLean.CoreLibs.Misc.Contextlib

/-- A generator that yields once more, after `next` (no exception in the block) or after `throw(value)`:
a new RuntimeError with this text is raised, `gen.close()` runs while it is being raised, and it is
what `__exit__` raises, unless `close()` raises, whose exception then takes its place. -/
def NoStopOf (exit : {σ V : Type} → Cfg → GenOps σ V → Instantiate σ → St σ → Option Cls → Option ExcId →
    Option Nat → St σ × Res Bool) : Prop :=
  ∀ (σ V : Type) (cfg : Cfg) (ops : GenOps σ V) (inst : Instantiate σ) (s s1 s2 : St σ) (v : V) (tb : Option Nat)
    (typ : Option Cls) (value : Option ExcId) (msg : String),
    (typ = none ∧ value = none ∧ ops.next s = (s1, .ok v) ∧ msg = "generator didn't stop" ∨
      ∃ c x, typ = some c ∧ value = some x ∧ ops.throw s x = (s1, .ok v) ∧ msg = cfg.afterThrow) →
    let new := s1.h.length
    let raised := (s1.raiseNew clsRuntime msg (ops.handled s1)).1
    (raised.h.get new).cls = ["RuntimeError", "Exception", "BaseException"] ∧ (raised.h.get new).msg = msg ∧
    (ops.close raised (some new) = (s2, .ok ()) → exit cfg ops inst s typ value tb = (s2, .error new)) ∧
    (∀ e, ops.close raised (some new) = (s2, .error e) → exit cfg ops inst s typ value tb = (s2, .error e))

def NoStop : Prop := NoStopOf gcmExit

theorem noStop_proven : NoStop := by
  intro σ V cfg ops inst s s1 s2 v tb typ value msg h
  have hd := raiseNew_obj s1 clsRuntime msg (ops.handled s1)
  have hn : (s1.raiseNew clsRuntime msg (ops.handled s1)).2 = s1.h.length := rfl
  have hc := raiseNew_isInst s1 clsRuntime msg (ops.handled s1)
  have key : gcmExit cfg ops inst s typ value tb = raiseThenClose ops s1 msg := by
    rcases h with ⟨rfl, rfl, h1, rfl⟩ | ⟨c, x, rfl, rfl, h1, rfl⟩ <;> simp [gcmExit, h1]
  rw [hn] at hd
  refine ⟨hd.2.2.2.2, by first | exact hd.1 | exact hd.2.1 | exact hd.2.2.1 | exact hd.2.2.2.1, fun h2 => ?_, fun e h2 => ?_⟩ <;>
    · show gcmExit cfg ops inst s typ value tb = _
      rw [key]
      unfold raiseThenClose
      simp only [hn, h2]

/-- A generator that yields on every call; the state counts the calls of `close`. -/
def stubborn (closeRaises : Bool) : GenOps Nat Unit where
  next s := (s, .ok ())
  throw s _ := (s, .ok ())
  close s _ := ({ s with g := s.g + 1 }, if closeRaises then .error 77 else .ok ())
  handled _ := none

def start : St Nat := { h := [], g := 0 }

theorem run {exit : {σ V : Type} → Cfg → GenOps σ V → Instantiate σ → St σ → Option Cls → Option ExcId →
    Option Nat → St σ × Res Bool} (h : NoStopOf exit) (c : Bool) :
    let r := exit syncCfg (stubborn c) (fun s _ => (s, .ok 0)) start none none none
    r.1.g = 1 ∧ r.2 = if c then .error 77 else .error 0 := by
  have h1 := h Nat Unit syncCfg (stubborn c) (fun s _ => (s, .ok 0)) start start
    { h := (start.raiseNew clsRuntime "generator didn't stop" none).1.h, g := 1 } () none none none _
    (.inl ⟨rfl, rfl, rfl, rfl⟩)
  cases c
  · have := h1.2.2.1 rfl
    simp [this]; rfl
  · have := h1.2.2.2 77 rfl
    simp [this]

/-- No `close()` and no RuntimeError (the review's two), an exception of `close()` lost. -/
theorem noClose_wrong : ¬ NoStopOf (fun cfg ops inst s t v tb =>
    gcmExit cfg { ops with close := fun s _ => (s, .ok ()) } inst s t v tb) := fun h => absurd (run h false).1 (by decide)
theorem noError_wrong : ¬ NoStopOf (fun cfg ops inst s t v tb => match gcmExit cfg ops inst s t v tb with
    | (s, .error _) => (s, .ok false) | r => r) := fun h => by
  have := (run h false).2
  cases this
theorem closeLost_wrong : ¬ NoStopOf (fun cfg ops inst s t v tb =>
    gcmExit cfg { ops with close := fun s e => ((ops.close s e).1, .ok ()) } inst s t v tb) := fun h => by
  have := (run h true).2
  exact absurd (congrArg (fun r : Res Bool => match r with | .error e => e | _ => 5) this) (by decide)

end PyLean.CoreLibs.Misc.Contextlib.Mend
