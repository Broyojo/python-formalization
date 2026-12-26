import PyLean.CoreLibs.Operator.AbcObjTape
import PyLean.DiffCore

/-! The difftest cases `operator.abcobj`: the bodies of `AbcObj.lean` in the world of `AbcObjTape.lean`. -/

namespace PyLean.CoreLibs.Operator.AbcObj.Tape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools.Eff
open PyLean.CoreLibs.Functools.Eff.Tape (label startsWith after splitOn)

def strs (j : Json) : Except String (List String) := do (← j.getArr?).toList.mapM (·.getStr?)

def pairs (j : Json) : Except String (List (String × String)) := do
  (← j.getArr?).toList.mapM fun p => do
    let a ← strs p
    pure (a.getD 0 "", a.getD 1 "")

/-- The scripted `_abc` functions that `dump` can have. -/
def fakes : AbcFns TS := { cFns tape 40 with
  getDump := fun c => ref (step ("dump " ++ lab c))
  cacheToken := ref (step "token") }

/-- `_abc_init` as a scripted function, for `new`. -/
def fakeInit : AbcFns TS := { cFns tape 40 with init := fun c => ref (step ("init " ++ lab c)) }

def dataJ (h : Heap) (i : String) : Json :=
  let names (k : Slot) : Json := toJson (sortS ((h.members (label i) k).map lab))
  toJson [names .registry, names .cache, names .negative, toJson (h.dataOf (label i)).version]

def run (j : Json) : Except String Json := do
  let effects (j : Json) : Except String (List (List String)) := do (← j.getArr?).toList.mapM strs
  let tapeL ← (← (← field j "tape").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure (← (a.getD 0 Json.null).getStr?, ← effects (a.getD 1 Json.null))
  let args ← strs (← field j "args")
  let kw ← pairs (← field j "kw")
  let flags ← (← pairs (← field j "flags")).mapM fun p => pure (label p.1, p.2.toNat!)
  let a (i : Nat) : Ref := label (args.getD i "None")
  let s0 : TS := { tape := tapeL, tp := ← pairs (← field j "tp"), list := ← strs (← field j "list"), parent := ← pairs (← field j "parent") }
  let h0 : Heap := { data := [(label "I0", {}), (label "I1", {})], flags := flags }
  let s0 := (← effects (← field j "init")).foldl effect (s0, h0)
  let W := tape
  let A := if ← getBool j "fake" then fakes else cFns W 40
  let kws := kw.map fun p => (p.1, label p.2)
  let (r, s) ← match ← getStr j "op" with
    | "new" => pure (metaNew W (if ← getBool j "fake" then fakeInit else A) (a 0) (a 1) (a 2) (a 3) kws s0)
    | "register" => pure (metaRegister A (a 0) (a 1) s0)
    | "isinst" => pure (metaInstancecheck A (a 0) (a 1) s0)
    | "issub" => pure (metaSubclasscheck A (a 0) (a 1) s0)
    | "dump" => pure (dumpRegistry W A (a 0) (a 1) s0)
    | "update" => pure (updateAbstractmethods W 40 (a 0) s0)
    | o => throw s!"unknown op {o}"
  let state : List Json := [toJson s.1.log.reverse, dataJ s.2 "I0", dataJ s.2 "I1", dataJ s.2 "new", toJson s.2.counter,
    toJson (["K0", "K1", "K2", "K3", "K4", "K5", "K6"].map fun c => s.2.flagsOf (label c))]
  pure (match r with
    | .ok v => Json.mkObj [("ok", Json.arr (#[toJson (lab v)] ++ state.toArray))]
    | .error e => Json.mkObj [("exc", toJson (toJson (toJson e.className :: state)).compress), ("msg", toJson e.message)])

end PyLean.CoreLibs.Operator.AbcObj.Tape
