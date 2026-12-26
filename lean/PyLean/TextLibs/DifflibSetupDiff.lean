import PyLean.DiffCore
import PyLean.TextLibs.DifflibSetup

/-! `difflib.matcher` difftest cases: `SequenceMatcher.__init__`, `set_seqs`, `set_seq1` and `set_seq2` on scripted objects,
with every attribute compared after each call; see `gen_matcher` in `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Difflib

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM)

/-- The state of `isjunk` is what it was asked. It answers by value, and raises at call `boom`. -/
def scriptJunk (val : Nat → Nat) (junk : List Nat) (boom : Option Nat) : Nat → EM (List Nat) Bool := fun x log =>
  if boom = some log.length then (.error (.valueError "boom"), log ++ [x]) else (.ok (junk.contains (val x)), log ++ [x])

def dumpAttrs (tj : T → Json) (oj : Op → Json) (s : MSt (List Nat) Nat) : Json :=
  let unset : Json := Json.str "unset"
  let seqJ : SeqV Nat → Json
    | .none => Json.null
    | .seq i _ => toJson i
  let attr {β : Type} (f : β → Json) : Option β → Json
    | none => unset
    | some x => f x
  let cache {β : Type} (f : β → Json) : Option (Option β) → Json := attr fun
    | none => Json.null
    | some x => f x
  let setJ (l : SetO Nat) : Json := toJson ((l.map (·.1)).mergeSort (· ≤ ·))
  Json.arr #[seqJ s.1.a, seqJ s.1.b, attr (fun m => toJson (m.map fun e => (e.1, e.2.2))) s.1.b2j, attr setJ s.1.bjunk,
    attr setJ s.1.bpopular, cache (fun l => Json.arr (l.map tj).toArray) s.1.matchingBlocks,
    cache (fun l => Json.arr (l.map oj).toArray) s.1.opcodes, cache (fun m => toJson (m.map fun e => (e.1, e.2.2))) s.1.fullbcount,
    toJson s.1.autojunk, toJson s.2]

/-- `s.get_opcodes()` and `s.quick_ratio()`, to fill the caches, when every attribute is there. -/
def fillM (o : Ops Nat) (s : MObj (List Nat) Nat) : MObj (List Nat) Nat :=
  match s.smo with
  | none => s
  | some x =>
    let x := (getOpcodesO o x).1
    let blocks := match getBlocksO o x with
      | .ok (y, _) => y.blocks
      | .error _ => x.blocks
    let x := (quickPairO o x).1
    { s with matchingBlocks := some blocks, opcodes := some x.opcodes, fullbcount := some x.fullb }

def runMatcher (o : Ops Nat) (val : Nat → Nat) (tj : T → Json) (oj : Op → Json) (j : Json) : Except String Json := do
  let nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?
  let pool ← (← (← field j "pool").getArr?).toList.mapM nats
  let seqOf (j : Json) : Except String (SeqV Nat) := do
    match j with
    | .null => return .none
    | j => let i ← j.getNat?; return .seq i (pool.getD i [])
  let opt {β : Type} (f : Json → Except String β) (j : Json) : Except String (Option β) := do
    if let .str "-" := j then return none
    return some (← f j)
  let boom ← match ← field j "boom" with
    | .null => pure none
    | j => some <$> j.getNat?
  let ju := scriptJunk val (← nats (← field j "junk")) boom
  let init ← field j "init"
  let isjunk ← opt (fun j => do if ← j.getBool? then pure (some ju) else pure none) (← field init "isjunk")
  let m := initM o isjunk (← opt seqOf (← field init "a")) (← opt seqOf (← field init "b"))
    (← opt Json.getBool? (← field init "auto"))
  let res (r : Py Unit × MSt (List Nat) Nat) : Json :=
    Json.arr #[encPy (fun _ => Json.null) r.1, dumpAttrs tj oj r.2]
  let mut r := m ({}, [])
  let mut out := #[res r]
  for c in ← (← field j "ops").getArr? do
    r ← match ← getStr c "op" with
      | "fill" => pure (.ok (), (fillM o r.2.1, r.2.2))
      | "seq1" => do pure (setSeq1M (← seqOf (← field c "x")) r.2)
      | "seq2" => do pure (setSeq2M o (← seqOf (← field c "x")) r.2)
      | _ => do pure (setSeqsM o (← seqOf (← field c "x")) (← seqOf (← field c "y")) r.2)
    out := out.push (res r)
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.TextLibs.Difflib
