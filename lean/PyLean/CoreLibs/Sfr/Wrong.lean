import PyLean.CoreLibs.Sfr.Proofs

/-! Functions that the laws of Sfr refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Sfr.Wrong
open PyLean.CoreLibs.Flp (T cs)

deriving instance DecidableEq for St
/-- The state: the frames, and what was called. Frames are numbers: from 50 on they are not complete. The object of the frame f is 100 + f; its function is 200 + f, and the frame 3 has none; the module of it is 300 + f, and 204 has none. An audit hook refuses the frame 2 and the number 9. 1 is None, 20 and more are exceptions. -/
abbrev S0 := List Nat × List (List Nat)
def note (s : St Nat S0) (l : List Nat) : St Nat S0 := { s with out := (s.out.1, s.out.2 ++ [l]) }
def W0 : World Nat Nat S0 where
  nothing := 1
  stack s := s.1
  incomplete f := 50 ≤ f
  frameObject f s := (some (100 + f), s)
  funcobj f := if f = 3 then none else some (200 + f)
  getModule f s := if f = 204 then (none, { s with exc := some 21 }) else (some (100 + f), s)
  valueError t _ := 20 + t.length
  auditObject e f o s := if o = 102 then (-1, { s with exc := some 22 }) else (0, note s [1, e.length, f.length, o])
  auditInt e f n s := if n = 9 then (-1, { s with exc := some 23 }) else (0, note s [2, e.length, f.length, n.toNat])
  currentFrames s := (some 30, note s [3])
  currentExceptions s := (some 31, note s [4])
  callTracing f a s := (some 32, note s [5, f, a])
def s0 (l : List Nat) : St Nat S0 := ⟨none, l, []⟩
/-- Ordinary calls in the frame 4, called by 5 through a frame that is not complete -/
theorem getframe_use : getframe_ W0 0 (s0 [4, 60, 5]) = (some 104, ⟨none, [4, 60, 5], [[1, 13, 3, 104]]⟩) ∧ (getframe_ W0 1 (s0 [4, 60, 5])).1 = some 105 ∧ getframe_ W0 2 (s0 [4, 60, 5]) = (none, ⟨some 49, [4, 60, 5], []⟩) := by decide +kernel
theorem moduleName_use : moduleName_ W0 1 (s0 [4, 60, 5]) = (some 305, ⟨none, [4, 60, 5], [[2, 23, 1, 1]]⟩) ∧ (moduleName_ W0 7 (s0 [4, 60, 5])).1 = some 1 := by decide +kernel

/-! ### _getframe(): a frame that is not complete counts; the last frame for a depth too great; another text; no event; a refusal is not looked at; one frame too far -/
theorem getframe_wrong1 : ¬Law { fns with getframe := fun W => getframe_ { W with incomplete := fun _ => false } } := fun q => absurd (getframe_det q W0 1 (s0 [4, 60, 5])) (by decide +kernel)
theorem getframe_wrong2 : ¬Law { fns with getframe := fun W d s => getframe_ W (min d ((complete W (W.stack s.out)).length - 1)) s } := fun q => absurd (getframe_det q W0 2 (s0 [4, 60, 5])) (by decide +kernel)
theorem getframe_wrong3 : ¬Law { fns with getframe := fun W => getframe_ { W with valueError := fun _ => W.valueError (cs "call stack is too shallow") } } := fun q => absurd (getframe_det q W0 2 (s0 [4, 60, 5])) (by decide +kernel)
theorem getframe_wrong4 : ¬Law { fns with getframe := fun W => getframe_ { W with auditObject := fun _ _ _ s => (0, s) } } := fun q => absurd (getframe_det q W0 0 (s0 [4])) (by decide +kernel)
theorem getframe_wrong5 : ¬Law { fns with getframe := fun W => getframe_ { W with auditObject := fun a b c s => (0, (W.auditObject a b c s).2) } } := fun q => absurd (getframe_det q W0 0 (s0 [2])) (by decide +kernel)
theorem getframe_wrong6 : ¬Law { fns with getframe := fun W d => getframe_ W (d + 1) } := fun q => absurd (getframe_det q W0 0 (s0 [4, 5])) (by decide +kernel)

/-! ### _getframemodulename(): None for a depth too great is an exception; an exception of the module comes out, or stays set; no event; a frame that is not complete counts; a refusal is not looked at -/
theorem moduleName_wrong1 : ¬Law { fns with moduleName := fun W d s => if (complete W (W.stack s.out)).length ≤ d.toNat then (none, s) else moduleName_ W d s } := fun q => absurd (moduleName_det q W0 2 (s0 [4, 5])) (by decide +kernel)
theorem moduleName_wrong2 : ¬Law { fns with moduleName := fun W d s => let r := moduleName_ W d s; let f := ((complete W (W.stack s.out))[d.toNat]?.bind W.funcobj); match f with | some f => if (W.getModule f s).1.isNone then (r.1, { r.2 with exc := (W.getModule f s).2.exc }) else r | none => r } := fun q => absurd (moduleName_det q W0 0 (s0 [4, 5])) (by decide +kernel)
theorem moduleName_wrong3 : ¬Law { fns with moduleName := fun W => moduleName_ { W with auditInt := fun _ _ _ s => (0, s) } } := fun q => absurd (moduleName_det q W0 1 (s0 [4, 5])) (by decide +kernel)
theorem moduleName_wrong4 : ¬Law { fns with moduleName := fun W => moduleName_ { W with incomplete := fun _ => false } } := fun q => absurd (moduleName_det q W0 1 (s0 [4, 60, 5])) (by decide +kernel)
theorem moduleName_wrong5 : ¬Law { fns with moduleName := fun W => moduleName_ { W with auditInt := fun a b c s => (0, (W.auditInt a b c s).2) } } := fun q => absurd (moduleName_det q W0 9 (s0 [4, 5])) (by decide +kernel)

/-! ### The three that hand on: the other table, None, or the arguments the other way round -/
theorem currentFrames_wrong1 : ¬Law { fns with currentFrames := fun W => W.currentExceptions } := fun q => absurd (q.currentFrames W0 (s0 [])) (by decide +kernel)
theorem currentFrames_wrong2 : ¬Law { fns with currentFrames := fun W s => (some W.nothing, s) } := fun q => absurd (q.currentFrames W0 (s0 [])) (by decide +kernel)
theorem currentFrames_wrong3 : ¬Law { fns with currentFrames := fun W s => ((W.currentFrames s).1, s) } := fun q => absurd (q.currentFrames W0 (s0 [])) (by decide +kernel)
theorem currentExceptions_wrong1 : ¬Law { fns with currentExceptions := fun W => W.currentFrames } := fun q => absurd (q.currentExceptions W0 (s0 [])) (by decide +kernel)
theorem currentExceptions_wrong2 : ¬Law { fns with currentExceptions := fun W s => (some W.nothing, s) } := fun q => absurd (q.currentExceptions W0 (s0 [])) (by decide +kernel)
theorem currentExceptions_wrong3 : ¬Law { fns with currentExceptions := fun W s => ((W.currentExceptions s).1, s) } := fun q => absurd (q.currentExceptions W0 (s0 [])) (by decide +kernel)
theorem callTracing_wrong1 : ¬Law { fns with callTracing := fun W f a => W.callTracing a f } := fun q => absurd (q.callTracing W0 6 7 (s0 [])) (by decide +kernel)
theorem callTracing_wrong2 : ¬Law { fns with callTracing := fun W f a s => (some W.nothing, (W.callTracing f a s).2) } := fun q => absurd (q.callTracing W0 6 7 (s0 [])) (by decide +kernel)
theorem callTracing_wrong3 : ¬Law { fns with callTracing := fun W f _ => W.callTracing f W.nothing } := fun q => absurd (q.callTracing W0 6 7 (s0 [])) (by decide +kernel)
end PyLean.CoreLibs.Sfr.Wrong
