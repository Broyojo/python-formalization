import PyLean.DiffCore
import PyLean.BytesObj.Bytes.AsString

/-! Differential-testing handler for `PyByteArray_AsString` (`fn` = `asstring`, `difftest/mend3_asstring_diff.py`). -/

namespace PyLean.BytesObj.Bytes.AsStr

open Lean PyLean PyLean.Diff PyLean.BytesObj.Bytes

/-- One operation; an exception leaves what the function leaves. `resize` is the method: the new bytes are set to 0. A request above `2^40` finds no memory
(`oom`). -/
def step (s : St) (op : String) (k x : Int) : Except String (Option PyExc × St) :=
  match op with
  | "resize" =>
    match resize (decide (k > 2 ^ 40)) s k with
    | (.ok _, t) => .ok (none, if k > s.size then { t with mem := fun i => if t.start + s.size ≤ i ∧ i < t.start + k then 0 else t.mem i } else t)
    | (.error e, t) => .ok (some e, t)
  | "del" => if 0 < k ∧ k ≤ s.size then
      match delFront false s k with
      | (.ok _, t) => .ok (none, t)
      | (.error e, t) => .ok (some e, t)
    else .ok (none, s)
  | "take" =>
    if k < s.size - k then .ok (none, if k ≤ 0 then s else { s with start := s.start + k, size := s.size - k })
    else .ok (none, if k ≤ 0 then s else fromString ((List.range (s.size - k).toNat).map fun (i : Nat) => s.mem (s.start + k + i)))
  | "write" => if 0 ≤ k ∧ k < s.size then .ok (none, { s with mem := upd s.mem (asString s + k) x }) else .ok (none, s)
  | o => .error s!"op {o}"

def asStringHandler : Handler := fun fn j => match fn with
  | "asstring" => some do
    let init ← (← (← field j "init").getArr?).toList.mapM (·.getInt?)
    let ops ← (← (← field j "ops").getArr?).toList.mapM fun o => do
      let a ← o.getArr?
      pure (← (a.getD 0 .null).getStr?, ← (a.getD 1 .null).getInt?, ← (a.getD 2 .null).getInt?)
    let mut s := fromString init
    let mut out : Array Json := #[]
    for (op, k, x) in ops do
      let (e, t) ← step s op k x
      s := t
      let p := asString s
      let seen := (List.range (s.size.toNat + 1)).map fun (i : Nat) => s.mem (p + i)
      out := out.push (Json.mkObj [("exc", match e with | none => .null | some e => toJson [e.className, e.message]), ("off", toJson p),
        ("alloc", toJson s.alloc), ("seen", toJson seen)])
    pure (Json.mkObj [("ok", Json.arr out)])
  | _ => none

end PyLean.BytesObj.Bytes.AsStr
