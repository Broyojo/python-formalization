import PyLean.CoreLibs.Sfr.Model

/-! What the functions of Sfr do (Python/sysmodule.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Sfr
open PyLean.CoreLibs.Flp (T cs)

section
variable {O Fr S : Type} (W : World O Fr S)
/-- The complete frames of this stack, the innermost first -/
def complete (l : List Fr) : List Fr := l.filter fun f => !W.incomplete f
end

structure Fns where
  getframe : ∀ {O Fr S : Type}, World O Fr S → Int → St O S → Option O × St O S
  currentFrames : ∀ {O Fr S : Type}, World O Fr S → St O S → Option O × St O S
  currentExceptions : ∀ {O Fr S : Type}, World O Fr S → St O S → Option O × St O S
  callTracing : ∀ {O Fr S : Type}, World O Fr S → O → O → St O S → Option O × St O S
  moduleName : ∀ {O Fr S : Type}, World O Fr S → Int → St O S → Option O × St O S
def fns : Fns := ⟨fun W => getframe_ W, fun W => currentFrames_ W, fun W => currentExceptions_ W, fun W => callTracing_ W, fun W => moduleName_ W⟩

structure Law (F : Fns) : Prop where
  getframe : ∀ {O Fr S : Type} (W : World O Fr S) depth s (frame : Option Fr), let r := F.getframe W depth s
    (depth ≤ 0 → frame = (W.stack s.out).head?) → (∀ n : Nat, depth = n + 1 → frame = (complete W (W.stack s.out).tail)[n]?) →
    (frame = none → r = (none, { s with exc := some (W.valueError (cs "call stack is not deep enough") s.out) })) ∧
    ∀ f, frame = some f → let o := W.frameObject f s
      (o.1 = none → r = (none, o.2)) ∧
      ∀ v, o.1 = some v → let a := W.auditObject (cs "sys._getframe") (cs "(O)") v o.2
        (a.1 < 0 → r = (none, a.2)) ∧ (0 ≤ a.1 → r = (some v, a.2))
  currentFrames : ∀ {O Fr S : Type} (W : World O Fr S) s, F.currentFrames W s = W.currentFrames s
  currentExceptions : ∀ {O Fr S : Type} (W : World O Fr S) s, F.currentExceptions W s = W.currentExceptions s
  callTracing : ∀ {O Fr S : Type} (W : World O Fr S) func args s, F.callTracing W func args s = W.callTracing func args s
  moduleName : ∀ {O Fr S : Type} (W : World O Fr S) depth s, let r := F.moduleName W depth s
    let a := W.auditInt (cs "sys._getframemodulename") (cs "i") depth s
    (a.1 < 0 → r = (none, a.2)) ∧
    (0 ≤ a.1 → ∀ func, func = (complete W (W.stack a.2.out))[depth.toNat]?.bind W.funcobj →
      (func = none → r = (some W.nothing, a.2)) ∧
      ∀ f, func = some f → let m := W.getModule f a.2
        (m.1 = none → r = (some W.nothing, { m.2 with exc := none })) ∧ ∀ v, m.1 = some v → r = (some v, m.2))
end PyLean.CoreLibs.Sfr
