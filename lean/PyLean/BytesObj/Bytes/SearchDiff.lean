import PyLean.BytesObj.Bytes.HeapDiff
import PyLean.BytesObj.Bytes.Search

/-!
Differential-testing handler for `Search.lean` (`fn` = `bmeth.<op>`, family `bmeth` of
`difftest/bytesobj_diff.py`). An argument is `{"name", "bytes", "index", "buffer", "obs"}`: its type
name, the bytes stored in a `bytes`, the answers of the two slots (`null` where the type has no slot),
and which requests its class can see (`__index__`, `__buffer__`, `__release_buffer__` written in
Python). The answer is the result and the requests that can be seen, as `[kind, position]`.
-/

namespace PyLean.BytesObj.Bytes.Search

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.BytesObj.Bytes

def optK {α : Type} (dec : Json → Except String α) (j : Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok .null | .error _ => .ok none
  | .ok v => some <$> dec v

def decSArg (id : Nat) (j : Json) : Except String (SArg × List Bool) := do
  let x : SArg := { typeName := ← getStr j "name", bytesVal := ← optK decSeqJ j "bytes",
                    index := ← optK (decRes (·.getInt?)) j "index",
                    buffer := ← optK (decRes decSeqJ) j "buffer", id := id }
  return (x, ← (← (← field j "obs").getArr?).toList.mapM (·.getBool?))

/-- The requests that the classes of the arguments can see. -/
def seen (obs : List (List Bool)) (evs : List Ev) : List Json :=
  evs.filterMap fun ev =>
    let (kind, id, k) := match ev with
      | .index i => ("index", i, 0)
      | .getBuffer i => ("buffer", i, 1)
      | .release i => ("release", i, 2)
    if ((obs.getD id []).getD k false) then some (Json.arr #[toJson kind, toJson id]) else none

def runBmeth (op : String) (j : Json) : Except String Json := do
  let s ← getSeqK j "s"
  let st := argStart (← getOptInt j "start")
  let en := argEnd (← getOptInt j "end")
  let items ← (← (← field j "args").getArr?).toList.zipIdx.mapM fun (a, i) => decSArg i a
  let isTuple ← (← field j "tuple").getBool?
  let obs := items.map (·.2)
  let ans {α : Type} [ToJson α] (r : Tr α) : Json :=
    Json.mkObj [("ok", Json.arr #[encPy toJson r.1, Json.arr (seen obs r.2).toArray])]
  let some x := (items.map (·.1)).head? <|> (if isTuple then some default else none) | throw "no argument"
  let affix := if isTuple then Affixes.tuple (items.map (·.1)) else .one x
  match op with
  | "find" => return ans (pyBytesFind s x st en)
  | "rfind" => return ans (pyBytesRfind s x st en)
  | "index" => return ans (pyBytesIndex s x st en)
  | "rindex" => return ans (pyBytesRindex s x st en)
  | "count" => return ans (pyBytesCount s x st en)
  | "contains" => return ans (pyBytesContains s x)
  | "startswith" => return ans (pyBytesStartswith s affix st en)
  | "endswith" => return ans (pyBytesEndswith s affix st en)
  | o => throw s!"unknown bmeth op {o}"

def bmethHandler : Handler := fun fn j =>
  if fn.startsWith "bmeth." then some (runBmeth (fn.drop 6).toString j) else none

end PyLean.BytesObj.Bytes.Search
