import PyLean.TextLibs.Hp.Laws
import PyLean.TextLibs.Pp.Call

/-! The signature of `HTMLParser.__init__`: its two defaults. The binding of a call is that of Pp/Call.lean. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Pp (Sig bindCall bindCall_eq Binds)

/-- `__init__(self, *, convert_charrefs=True, scripting=False)`, :137, behind `self` -/
def initSig : Sig Bool := { kwonly := [(cs "convert_charrefs", some true), (cs "scripting", some false)] }
/-- `HTMLParser(*args, **kw)`, but for the new object -/
def initCall {U : Type} (S : Meths U) (args : List Bool) (kw : List (T × Bool)) : M U Unit := match bindCall initSig args kw with
  | some ([c, s], _, _) => initB S c s
  | _ => raise (.typeError "~arguments")
/-- Without an argument by position and with no keyword but these two: `convert_charrefs`, True if it is not given, and `scripting`, False if it is not
given, are stored and `reset` runs. Every other call is a TypeError. -/
def InitCallSpec {U : Type} (S : Meths U) (f : List Bool → List (T × Bool) → M U Unit) : Prop := ∀ args kw, (kw.map (·.1)).Nodup → ∀ s,
  ((args = [] ∧ ∀ p ∈ kw, p.1 = cs "convert_charrefs" ∨ p.1 = cs "scripting") →
    f args kw s = S.reset { s with convert := (kw.lookup (cs "convert_charrefs")).getD true, scripting := (kw.lookup (cs "scripting")).getD false }) ∧
  (¬(args = [] ∧ ∀ p ∈ kw, p.1 = cs "convert_charrefs" ∨ p.1 = cs "scripting") → f args kw s = (.error (.typeError "~arguments"), s))
def InitCalls : Prop := ∀ (U : Type) (S : Meths U), InitCallSpec S (initCall S)
theorem initCalls_proven : InitCalls := by
  intro U S args kw hk s
  have b := bindCall_eq initSig args kw hk (by decide)
  have hf : Binds initSig args kw ↔ (args = [] ∧ ∀ p ∈ kw, p.1 = cs "convert_charrefs" ∨ p.1 = cs "scripting") := by
    unfold Binds
    simp [initSig, Pp.names]
    exact and_comm
  rw [← hf]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold initCall; rw [b.1 h]
    simp [initSig, Pp.start, Pp.complete, initB]
    rfl
  · unfold initCall; rw [b.2 h]; rfl

/-! Wrong functions, for a parser whose `reset` does nothing: the other default for each of the two, and a call that never raises. -/
section
variable {U : Type} (S : Meths U) (hS : S.reset = fun s => (.ok (), s)) (s : PS U)
include hS s
theorem wrong_convert : ¬InitCallSpec S fun _ kw => initB S ((kw.lookup (cs "convert_charrefs")).getD false) ((kw.lookup (cs "scripting")).getD false) := by
  intro h
  have e : S.reset { s with convert := false, scripting := false } = S.reset { s with convert := true, scripting := false } := (h [] [] (by simp) s).1 (by simp)
  rw [hS] at e
  have e := congrArg (fun r => r.2.convert) e
  simp at e
theorem wrong_scripting : ¬InitCallSpec S fun _ kw => initB S ((kw.lookup (cs "convert_charrefs")).getD true) ((kw.lookup (cs "scripting")).getD true) := by
  intro h
  have e : S.reset { s with convert := true, scripting := true } = S.reset { s with convert := true, scripting := false } := (h [] [] (by simp) s).1 (by simp)
  rw [hS] at e
  have e := congrArg (fun r => r.2.scripting) e
  simp at e
theorem wrong_position : ¬InitCallSpec S fun args kw => initB S ((args[0]?.or (kw.lookup (cs "convert_charrefs"))).getD true) ((kw.lookup (cs "scripting")).getD false) := by
  intro h
  have e : S.reset { s with convert := true, scripting := false } = (.error (.typeError "~arguments"), s) := (h [true] [] (by simp) s).2 (by simp)
  rw [hS] at e
  have e := congrArg (fun r => r.1) e
  simp at e
end
end PyLean.TextLibs.Hp
