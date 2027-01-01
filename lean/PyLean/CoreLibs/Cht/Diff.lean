import PyLean.DiffCore
import PyLean.CoreLibs.Cht.Model

/-! Difftest of Cht, difftest/corelibs_cht.py: a table with keys and values that are numbers, and the calls on it in a row. -/

namespace PyLean.CoreLibs.Cht.Diff
open Lean PyLean PyLean.Diff
structure Out where
  log : List String
  nth : Nat
abbrev T := Tab Nat Nat Out
def say (t : String) (s : Out) : Out := { s with log := s.log ++ [t] }
def showE (e : Ent Nat Nat) : String := s!"{e.hash}/{e.key}/{e.val}"
def dump (t : T) : String :=
  let l := ((List.range t.nbuckets).zip t.buckets).filter fun p => !p.2.isEmpty
  s!"{t.nentries} {t.nbuckets} " ++ "{" ++ "; ".intercalate (l.map fun p => s!"{p.1}: " ++ " ".intercalate (p.2.map showE)) ++ "}"
def value : Option Nat → String | none | some 0 => "NULL" | some n => toString n
def handler : Handler := fun fn j => some do
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  let strs (l : List String) : Json := Json.mkObj [("ok", .arr (l.toArray.map .str))]
  if fn = "one" then
    let a ← nat "a"
    let b ← nat "b"
    let l := List.range b
    match ← (← j.getObjVal? "what").getStr? with
    | "round" => pure (strs [((roundSize_ a).map toString).getD "no end"])
    | "hashptr" => pure (strs [toString (hashPtr_ a)])
    | "direct" => pure (strs [toString (compareDirect_ a b)])
    | "init" => pure (strs [toString (init_ l)])
    | "prepend" => pure (strs [toString (prepend_ l 8)])
    | _ => pure (strs [toString (remove_ l (if a = 0 then none else some (a - 1)) a)])
  else
  let opt (k : String) : Except String (Option (Array Json)) := do match ← j.getObjVal? k with | .null => pure none | x => some <$> x.getArr?
  let hash : HashFn Nat Out ← match ← opt "hash" with
    | none => pure .ptr
    | some a => do
      let d ← a[0]!.getNat?
      let f ← a[1]!.getNat?
      let g ← a[2]!.getNat?
      pure (.other fun k s => ((k / d * f + g) % 2 ^ 64, say s!"hash {k}" s))
  let cmp : CmpFn Nat Out ← match ← opt "cmp" with
    | none => pure .direct
    | some a => do
      let m ← a[0]!.getNat?
      let c ← a[1]!.getInt?
      let less ← a[2]!.getBool?
      pure (.other fun a b s => (if (if less then decide (a % m ≤ b % m) else decide (a % m = b % m)) then c else 0, say s!"cmp {a} {b}" s))
  let fails ← (← (← j.getObjVal? "fails").getArr?).toList.mapM fun x => x.getNat?
  let refuse ← (← (← j.getObjVal? "refuse").getArr?).toList.mapM fun x => x.getNat?
  let dk ← (← j.getObjVal? "dropkey").getBool?
  let dv ← (← j.getObjVal? "dropval").getBool?
  let full ← nat "full"
  let own : Alloc Nat Nat Out := {
    malloc := fun n s => (!decide (s.nth ∈ fails ∨ 2 ≤ s.nth ∧ n ∈ refuse), { say s!"malloc {n}" s with nth := s.nth + 1 })
    free := fun b s => say ("free " ++ match b with | .table => "table" | .buckets n => s!"buckets {n}" | .entry e => "entry " ++ showE e) s }
  let W : World Nat Nat Out := ⟨fun k => k, ⟨fun _ s => (true, s), fun _ s => s⟩⟩
  let s : Out := ⟨[], 0⟩
  let made := if full = 0 then new_ W hash cmp s else newFull_ W hash cmp (if dk then some fun k s => say s!"key {k}" s else none) (if dv then some fun v s => say s!"value {v}" s else none) (if full = 2 then some own else none) s
  let line (name r : String) (t : Option T) (s : Out) : String := s!"{name} = {r} {(t.map dump).getD ""} [{", ".intercalate s.log}]"
  match made with
  | (none, s) => pure (strs [line "new" "NULL" none s])
  | (some t, s) =>
    let mut t := t
    let mut out := #[line "new" "0" (some t) s]
    let mut s := { s with log := [] }
    for op in (← (← j.getObjVal? "ops").getArr?) do
      let op ← op.getArr?
      let name ← op[0]!.getStr?
      let k := (op[1]!.getNat?).toOption.getD 0
      let entry (r : Option (Ent Nat Nat)) : String := (r.map showE).getD "NULL"
      let r : Option (String × T × Out) ← match name with
        | "set" => do let v ← op[2]!.getNat?; pure ((set_ W t k v s).map fun r => (toString r.1.1, r.1.2, r.2))
        | "get" => pure (let r := get_ W t k s; some (value r.1, t, r.2))
        | "steal" => pure ((steal_ W t k s).map fun r => (value r.1.1, r.1.2, r.2))
        | "foreach" => do
          let c ← op[2]!.getInt?
          let u ← op[3]!.getNat?
          pure (let r := foreach_ t (fun (t : T) a v (u : Option Nat) s => (if a = k then c else 0, say s!"each {t.nentries}/{t.nbuckets} {a} {v} {value u}" s)) (if u = 0 then none else some u) s; some (toString r.1, t, r.2))
        | "size" => pure (some (toString (size_ t), t, s))
        | "len" => pure (some (toString (len_ t), t, s))
        | "rehash" => pure ((rehash_ t s).map fun r => (toString r.1.1, r.1.2, r.2))
        | "generic" => pure (let r := getGeneric_ W t k s; some (entry r.1, t, r.2))
        | "ptr" => pure (some (entry (getPtr_ W t k), t, s))
        | "clear" => pure ((clear_ t s).map fun r => ("0", r.1, r.2))
        | _ => throw "op"
      match r with
      | none => out := out.push "no end"
      | some (a, t', s') =>
        t := t'
        out := out.push (line name a (some t) s')
        s := { s' with log := [] }
    pure (strs (out.toList ++ [s!"destroy [{", ".intercalate (destroy_ t s).log}]"]))
end PyLean.CoreLibs.Cht.Diff
