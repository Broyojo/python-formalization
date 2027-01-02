import PyLean.DiffCore
import PyLean.TextLibs.Pun.Model

/-! Handler for the cases `puny.` of difftest/textlibs_punycode.py -/

namespace PyLean.TextLibs.Pun

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def jT (t : List Nat) : Json := .arr (t.map fun (c : Nat) => (c : Json)).toArray
def jI (i : Int) : Json := .num ⟨i, 0⟩
def jEx : Ex → Json
  | .dec e o i k r q => .arr #["dec", jT e, jT o, jI i, jI k, jT r, q]
  | .enc e o i k r => .arr #["enc", jT e, jT o, jI i, jI k, jT r]
  | .exc c m => .arr #["exc", c, jT m]
def jR {α : Type} (f : α → Json) : Res α → Json
  | .ok a => .arr #["ok", f a]
  | .error e => jEx e
def unT (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def unI (j : Json) : Except String Int := j.getInt?
def unIn (j : Json) : Except String In := do
  let a ← j.getArr?
  match (← (a.getD 0 .null).getStr?) with
  | "str" => return .str (← unT (a.getD 1 .null))
  | "bytes" => return .bytes (← unT (a.getD 1 .null))
  | "view" => return .view (some (← unT (a.getD 1 .null), ← (a.getD 2 .null).getNat?))
  | "released" => return .view none
  | "mmap" => return .mmap (some (← unT (a.getD 1 .null), ← (a.getD 2 .null).getNat?))
  | "closed" => return .mmap none
  | "array" => return .array (← unT (a.getD 1 .null)) (← (a.getD 2 .null).getNat?)
  | _ => return .other (← unT (a.getD 1 .null))
def unEr (j : Json) : Except String (Option Er) := do
  let a ← j.getArr?
  match (← (a.getD 0 .null).getStr?) with
  | "str" => return some (.str (← unT (a.getD 1 .null)))
  | "other" => return some (.other (← unT (a.getD 1 .null)))
  | _ => return none
def run (fn : String) (j : Json) : Except String Json := do
  let a ← (← field j "args").getArr?
  let g := fun i => a.getD i .null
  let jp : Int × Int → Json := fun p => .arr #[jI p.1, jI p.2]
  let out ← match (fn.drop 5).toString with
  | "segregate" => let r := segregate (← unT (g 0)); pure (.arr #[jT r.1, jT r.2])
  | "selective_len" => pure (jI (selectiveLen (← unT (g 0)) (← unI (g 1))))
  | "selective_find" => pure (jR jp (selectiveFind (← unT (g 0)) (← (g 1).getNat?) (← unI (g 2)) (← unI (g 3))))
  | "insertion_unsort" => pure (jR (fun l => .arr (l.map jI).toArray) (insertionUnsort (← unT (g 0)) (← unT (g 1))))
  | "T" => pure (jI (tee (← unI (g 0)) (← unI (g 1))))
  | "generate_generalized_integer" => pure (jR jT (generateInteger (← unI (g 0)) (← unI (g 1))))
  | "adapt" => pure (jR jI (adapt (← unI (g 0)) (← (g 1).getBool?) (← unI (g 2))))
  | "generate_integers" => pure (jR jT (generateIntegers (← unI (g 0)) (← (← (g 1).getArr?).toList.mapM unI)))
  | "punycode_encode" => pure (jR jT (punycodeEncode (← unIn (g 0))))
  | "decode_generalized_number" => pure (jR (fun (p : Int × Option Int) => .arr #[jI p.1, p.2.elim .null jI]) (decodeNumber (← unT (g 0)) (← unI (g 1)) (← unI (g 2)) (← unT (g 3))))
  | "insertion_sort" => pure (jR jT (insertionSort (← unT (g 0)) (← unT (g 1)) (← unT (g 2))))
  | "punycode_decode" => pure (jR jT (punycodeDecode (← unIn (g 0)) (← unT (g 1))))
  | "Codec.encode" => pure (jR (fun (p : List Nat × Nat) => .arr #[jT p.1, jI p.2]) (codecEncode (← unIn (g 0))))
  | "Codec.decode" => pure (jR (fun (p : T × Nat) => .arr #[jT p.1, jI p.2]) (codecDecode (← unIn (g 0)) (← unEr (g 1))))
  | "IncrementalEncoder.encode" => let r := incEncode (← (g 1).getStr?) (← unIn (g 0)) none; pure (.arr #[jR jT r.1, r.2])
  | "IncrementalDecoder.decode" => match ← unEr (g 1) with
    | none => throw "errors"
    | some e => let r := incDecode e (← unIn (g 0)) none; pure (.arr #[jR jT r.1, if r.2 = e then true else false])
  | n => throw n
  return .mkObj [("ok", out)]

end PyLean.TextLibs.Pun
