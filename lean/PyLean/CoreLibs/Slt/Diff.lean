import PyLean.DiffCore
import PyLean.CoreLibs.Slt.Model
import PyLean.CoreLibs.Gta.Diff

/-! Difftest of Slt, difftest/corelibs_slt.py: after each call the answer, the exception, the warnings and all fields of the iterator. The array k lies at the address base + 2^20 k. -/

namespace PyLean.CoreLibs.Slt.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (Exc T cs)
open PyLean.CoreLibs.Gta.Diff (orNull)

abbrev J := Except String
def base : Nat := 2 ^ 70
def addr (k : Nat) : Nat := base + k * 2 ^ 20
def nat (j : Json) : J Nat := j.getNat?
def raw (j : Json) : J Raw := do match ← j.getArr? with
  | #[i, f, r, v] =>
    let v ← match v with | .arr #[k] => pure (addr (← nat k)) | v => match (← v.getStr?).toNat? with | some n => pure n | none => throw "val"
    return ⟨← i.getInt?, ← nat f, ← nat r, v⟩
  | _ => throw "slot"
/-- The warnings that were given, and whether one is an exception -/
structure Out where
  log : List String := []
  strict : Bool := false
def world (arrays : Array (Array Raw)) : World String Out where
  read _ a := ((arrays[(a - base) / 2 ^ 20]?).bind (·[(a - base) % 2 ^ 20 / 16]?)).getD ⟨0, 0, 0, 0⟩
  warn c _ t s := if s.strict then (some (.msg c t), s) else (none, { s with log := s.log ++ [s!"{c}: {String.ofList t}"] })
def py (b : Bool) : String := if b then "True" else "False"
def place (v : Nat) : String := if v < base then toString v else s!"A{(v - base) / 2 ^ 20}+{(v - base) % 2 ^ 20}"
def bit (b : Bool) : Nat := if b then 1 else 0
def sIt (it : It) : String :=
  let k : Sk → Nat | .type => 0 | .mod => 1 | .slot => 3
  s!"{" ".intercalate (it.states.map fun f => s!"{k f.kind}:{place f.addr}")} {it.cur} {it.level} {it.seen} {match it.kind with | .type => 0 | .mod => 1} {bit it.atEnd} {bit it.first} {match it.name with | none => "None" | some n => String.ofList n} {it.id} {it.flags} {it.reserved} {place it.val}"
def go (j : Json) : J Json := do
  let arrays ← (← (← j.getObjVal? "arrays").getArr?).mapM fun a => do match ← a.getArr? with | #[_, l] => (← l.getArr?).mapM raw | _ => throw "array"
  let W := world arrays
  let kind : Rk := if ← (← j.getObjVal? "module").getBool? then .mod else .type
  let name ← orNull (·.getStr?) (← j.getObjVal? "name")
  let mut it : It := ⟨List.replicate 5 ⟨0, .type⟩, 0, 0, [0, 0, 0, 0], .type, false, false, none, 0, 0, 0, 0⟩
  let mut out := #[]
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let s : Out := { strict := ← (← o.getObjVal? "strict").getBool? }
    let a := match o.getObjVal? "a" with | .ok (.num n) => addr n.mantissa.toNat | _ => 0
    let (r, i, s) ← match ← (← o.getObjVal? "op").getStr? with
      | "init" => let i := if ← (← o.getObjVal? "legacy").getBool? then initLegacy_ it a kind else initSlots_ it a kind; pure (py i.name.isNone, { i with name := name.map cs }, s)
      | "rewind" => pure (if it.atEnd then ("None", rewind_ it a, s) else ("not at the end", it, s))
      | "saw" => pure (py (sawSlot_ it (← nat (← o.getObjVal? "id"))), it, s)
      | "next" => match next_ W 1000000 it s with
        | none => throw "rounds"
        | some (r, s) => pure (s!"{py r.more} {match r.exc with | none => "" | some (.msg c t) => s!"{c}: {String.ofList t}" | some _ => "?"}", r.it, s)
      -- up to the end or an exception
      | "rest" =>
        let mut i := it
        let mut s := s
        let mut l : List String := []
        for _ in List.range 100 do
          match next_ W 1000000 i s with
          | none => throw "rounds"
          | some (r, s') =>
            i := r.it; s := s'
            if r.more = false || r.exc.isSome then l := l ++ [s!"{py r.more} {match r.exc with | none => "" | some (.msg c t) => s!"{c}: {String.ofList t}" | some _ => "?"}"]; break
            l := l ++ [s!"{i.id} {place i.val}"]
        pure (", ".intercalate l, i, s)
      | op => throw op
    it := i
    out := out.push (.str s!"{r} | [{", ".intercalate (s.log.map fun t => "'" ++ t ++ "'")}] | {sIt it}")
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Slt.Diff
