import PyLean.ImportSys.ResDiff
import PyLean.ImportSys.MetaBucket

/-!
Differential-testing handler for the `mds` cases of `difftest/importsys_meta.py`: `importlib.
metadata` bodies over the scripted objects of `importsys_res.py` (`ResDiff.lean`'s dispatcher:
every callback logged in order). The outcome is the log and one result per operation of the
case's sequence (a value, `end` for `StopIteration`, `!Cls:msg` for another exception).
-/

namespace PyLean.ImportSys.Meta

open Lean PyLean.ImportSys PyLean.ImportSys.Zip PyLean.ImportSys.Rsrc PyLean.ImportSys.CachePath

/-- Dict key equality for the key values of the cases (`str`, `None`, `bool`): no user code. -/
def keyEq : V Nat → V Nat → Bool
  | .str a, .str b => a == b
  | .none, .none => true
  | .bool a, .bool b => a == b
  | _, _ => false

/-- The dispatcher of the cases: `==` of two `bool`s or `None`s, or of one of them and a `str`,
runs no user code (the shared dispatcher only compares `str`s), and calling the validator
function `VAL` (`.cls "VAL"`) is `v in ('a', True)`. -/
def mdsD (d : D RS Nat) : D RS Nat :=
  { d with
    eq := fun a b => match a, b with
      | .bool x, .bool y => pure (.bool (x == y))
      | .none, .none => pure (.bool true)
      | .bool _, .none | .none, .bool _ | .bool _, .str _ | .str _, .bool _
      | .none, .str _ | .str _, .none => pure (.bool false)
      | _, _ => d.eq a b
    call := fun f args kw => match f, args with
      | .cls "VAL", [x] => pure (.bool (match x with
          | .str s => s == u "a" | .bool true => true | _ => false))
      | _, _ => d.call f args kw }

def bkL : Lens RS (BCache Nat) := ⟨(·.bk), fun s c => { s with bk := c }⟩
def genL (i : Nat) : Lens RS GenSt :=
  ⟨fun s => s.gens.getD i .done, fun s g => { s with gens := s.gens.set i g }⟩
def bitL : Lens RS BIt :=
  ⟨fun s => { gen := s.bitGen, keys := s.bitKeys.map fun (a, b, c) => { used := a, pos := b, len := c } },
   fun s b => { s with bitGen := b.gen, bitKeys := b.keys.map fun k => (k.used, k.pos, k.len) }⟩
def pvcL : Lens RS PvChain := ⟨(·.pvc), fun s n => { s with pvc := n }⟩

def pyExcStr (e : PE Nat) : String :=
  let msg := match e.args with
    | [.str t] => toS t
    | [] => ""
    | _ => "?"
  s!"!{e.cls}:{msg}"

/-- One exception's outcome as the harness writes it. -/
def excRes (e : PE Nat) : String :=
  if e.isA "StopIteration" then "end" else pyExcStr e

def encNext : Option (V Nat) → String
  | some v => encV v
  | none => "end"

/-- The state of the operation loop: the interpreter state, the results, the values of the
`_get_values` generators made so far, and whether `iter(b)` was taken. -/
abbrev MdsAcc := RS × List String × List (V Nat) × Bool

def mdsStep (d : D RS Nat) (it : V Nat) (kf : V Nat → R RS Nat (V Nat)) (vf : Option (V Nat))
    (fuel : Nat) (acc : MdsAcc) (o : Json) : MdsAcc :=
  let (s, rs, vals, hasIt) := acc
  let a := (o.getArr?.toOption.getD #[])
  let k := ((a.getD 0 .null).getStr?.toOption.getD "")
  let arg := jVal (a.getD 1 .null)
  match k with
  | "get" =>
    let i := vals.length
    let s := { s with gens := s.gens ++ [.done] }
    match bkGetitem d (genL i) vf arg s with
    | (s1, .ok b) => (s1, rs ++ [if b then "gen" else "empty"], vals ++ [arg], hasIt)
    | (s1, .error e) => ({ s1 with gens := s1.gens.dropLast }, rs ++ [excRes e], vals, hasIt)
  | "next" =>
    let i := ((a.getD 1 .null).getNat?.toOption.getD 0)
    if vals.length ≤ i then (s, rs ++ ["!IndexError:list index out of range"], vals, hasIt) else
    match gvNext d keyEq bkL (genL i) it kf vf (vals.getD i .none) fuel s with
    | (s1, .ok r) => (s1, rs ++ [encNext r], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | "in" =>
    match bkContains d keyEq bkL it kf vf arg fuel s with
    | (s1, .ok b) => (s1, rs ++ [encV (.bool b)], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | "iter" => ({ s with bitGen := .ready, bitKeys := none }, rs ++ ["it"], vals, true)
  | "inext" =>
    if !hasIt then (s, rs ++ ["skip"], vals, hasIt) else
    match bkIterNext d keyEq bkL bitL it kf vf fuel s with
    | (s1, .ok r) => (s1, rs ++ [encNext r], vals, hasIt)
    | (s1, .error e) => (s1, rs ++ [excRes e], vals, hasIt)
  | _ => (s, rs ++ ["?"], vals, hasIt)

def pvStep (d : D RS Nat) (it : V Nat) (fuel : Nat) (acc : RS × List String) (_ : Json) :
    RS × List String :=
  match pvNext d keyEq bkL (genL 0) (genL 1) pvcL it fuel 4 acc.1 with
  | (s2, .ok r) => (s2, acc.2 ++ [encNext r])
  | (s2, .error e) => (s2, acc.2 ++ [excRes e])

def runMds (j : Json) : Except String Json := do
  let objs ← (← j.getObjVal? "objs").getArr?
  let X := scriptX objs
  let T := scriptT objs (Json.mkObj []) 0
  let d := mdsD (knot X T 40)
  let op ← (← j.getObjVal? "op").getStr?
  let vj := (j.getObjVal? "valid").toOption.getD .null
  let validator : V Nat := match vj with
    | .str "VAL" => .cls "VAL"
    | .null => .none
    | o => jVal o
  let seq := (← (← j.getObjVal? "seq").getArr?).toList
  let kf : V Nat → R RS Nat (V Nat) := fun x => d.getattr x "name"
  let fuel := 40
  let (s, rs) : RS × List String :=
    if op == "prefer" then
      match preferValid bkL (genL 0) (genL 1) pvcL d (.obj 0) ({ gens := [.done, .done] } : RS) with
      | (s1, .error e) => (s1, [pyExcStr e])
      | (s1, .ok it) => seq.foldl (pvStep d it fuel) (s1, [])
    else
      match bkInit d bkL (.obj 0) validator ({} : RS) with
      | (s1, .error e) => (s1, [pyExcStr e])
      | (s1, .ok (it, vf)) =>
        let (s2, rs, _, _) := seq.foldl (mdsStep d it kf vf fuel) (s1, [], [], false)
        (s2, rs)
  pure (Json.mkObj [("ok", Json.mkObj [("log", toJson s.log), ("res", toJson rs)])])

def mdsFns : List String := ["mds"]

end PyLean.ImportSys.Meta
