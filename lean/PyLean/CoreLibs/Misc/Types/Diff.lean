import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Misc.Types.EffDiff

/-! `misc.types` cases: the bodies of `Eff.lean` on scripted objects (EffDiff.lean), and `_GeneratorWrapper` around a real
generator. -/

namespace PyLean.CoreLibs.Misc.Types

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc

/-! A generator with a list of values to yield, for `_GeneratorWrapper`. -/

structure MiniGen where
  items : List Int
  started : Bool
  closed : Bool
  deriving Repr

def stopIter : PyExc := .stopIteration

def miniNext (g : MiniGen) : MiniGen × Py Int :=
  let g' := { g with started := true }
  if g.closed then (g', .error stopIter)
  else match g.items with
    | [] => ({ g' with closed := true }, .error stopIter)
    | a :: rest => ({ g' with items := rest }, .ok a)

def miniObj : GenObj MiniGen Int where
  send := fun g v =>
    if !g.started && !g.closed && v != 0 then
      (g, .error (.typeError "can't send non-None value to a just-started generator"))
    else miniNext g
  throw := fun g _ _ =>
    ({ g with closed := true, started := true }, .error (.valueError "thrown"))
  close := fun g => ({ g with closed := true, started := true }, .ok 0)
  next := miniNext
  giCode := fun g => (g, .ok 1)
  giFrame := fun g => (g, .ok (if g.closed then 0 else 1))
  giRunning := fun g => (g, .ok 0)
  giYieldfrom := fun g => (g, .ok 0)
  giSuspended := fun g => (g, .ok (if g.started && !g.closed then 1 else 0))
  -- 0, 1 and 2 for GEN_CREATED, GEN_SUSPENDED and GEN_CLOSED
  giState := fun g => (g, .ok (if g.closed then 2 else if g.started then 1 else 0))

def runWrapper (j : Json) : Except String Json := do
  let items ← (field j "items") >>= jIntList
  let mut w : Wrapper MiniGen := ⟨{ items, started := false, closed := false }⟩
  let mut out : Array Json := #[]
  for op in (← jArr (← field j "ops")) do
    match ← jStrAt op 0 with
    | "next" =>
      let (w', r) := w.next miniObj
      w := w'
      out := out.push (encR jInt r)
    | "send" =>
      let (w', r) := w.send miniObj (← jIntAt op 1)
      w := w'
      out := out.push (encR jInt r)
    | "throw" =>
      let (w', r) := w.throw miniObj 0 []
      w := w'
      out := out.push (encR jInt r)
    | "close" =>
      let (w', r) := w.close miniObj
      w := w'
      out := out.push (encR jInt r)
    | "attrs" =>
      out := out.push (Json.arr #[encR jInt (w.giCode miniObj).2, encR jInt (w.giFrame miniObj).2,
        encR jInt (w.giRunning miniObj).2, encR jInt (w.giYieldfrom miniObj).2,
        encR jInt (w.giSuspended miniObj).2, encR jInt (w.giState miniObj).2])
    | o => throw s!"bad op {o}"
  return Json.mkObj [("ok", Json.arr out)]

def runCase (j : Json) : Except String Json := do
  match ← getStr j "k" with
  | "eff" => Eff.TTape.run j
  | "wrapper" => runWrapper j
  | k => throw s!"bad kind {k}"

end PyLean.CoreLibs.Misc.Types
