import PyLean.DiffCore
import PyLean.CoreLibs.Cwx.Model

/-! Difftest of Cwx, difftest/corelibs_cwx.py: one table of watchers and one code object, and calls in a row. -/

namespace PyLean.CoreLibs.Cwx.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
abbrev J := Except String
/-- What a callback does: nothing, clear a place, or put another watcher where one stands -/
structure Act where
  what : String
  a : Nat
  b : Nat
  fails : Bool
abbrev X := List String
def showErr : Except Err Int → String | .ok n => toString n | .error (c, t) => s!"{c}: {String.ofList t}"
/-- Clear place i, then add watcher b until it stands there. -/
def swap (i b : Nat) (t : Interp Nat) : Interp Nat := Id.run do
  let mut t := (clear_ i t).2
  for _ in List.range 8 do
    let (r, u) := add_ b t
    t := u
    if let .ok n := r then if n = i then break
  return t
def world (acts : List Act) : World Nat Unit X where
  call cb _ _ s :=
    let s := (s.1, s.2 ++ [s!"call {cb}"])
    match acts[cb]? with
    | none => (false, s)
    | some a => (a.fails, (if a.what = "clear" then (clear_ a.a s.1).2 else if a.what = "swap" then swap a.a a.b s.1 else s.1, s.2))
  unraisable t n _ s := (s.1, s.2 ++ [((String.ofList t).replace "%s" (String.ofList n)).replace "%R" "CODE"])
def showT (t : Interp Nat) : String := s!"{(List.range 8).map fun i => match t.watchers i with | none => "-" | some c => toString c} {t.active}"
def ptr (n : Nat) : Option Nat := if n = 0 then none else some n
def showP : Option Nat → String | none => "0" | some n => toString n
/-- free i logs, and once per call it may set the same place again. -/
def users (count : Nat) (free : List Nat) (nomem : Bool) (again : Option (Int × Nat)) : Users Nat Nat X :=
  let base : Users Nat Nat X := { count := count, freefuncs := fun i => (free[i]?).bind ptr, mem := fun _ => !nomem, free := fun f v s => (s.1, s.2 ++ [s!"free {f} {v}"]) }
  { base with free := fun f v s =>
      let s := base.free f v s
      match again with | none => s | some (i, w) => (setExtra_ base true i (ptr w) s).2 }
def int! (j : Json) (k : String) : J Int := do match (← (← j.getObjVal? k).getStr?).toInt? with | some n => return n | none => throw k
def nat! (j : Json) (k : String) : J Nat := do (← j.getObjVal? k).getNat?
def go (j : Json) : J Json := do
  let mut count ← nat! j "count"
  let free ← (← (← j.getObjVal? "free").getArr?).toList.mapM (·.getNat?)
  let mut t : Interp Nat := ⟨fun _ => none, 0⟩
  let mut x : Extra Nat := none
  let mut out := #[]
  for op in (← (← j.getObjVal? "ops").getArr?) do
    let k ← (← op.getObjVal? "op").getStr?
    if k = "add" then
      let (r, u) := add_ (← nat! op "cb") t
      t := u; out := out.push s!"{showErr r} {showT t}"
    else if k = "clear" then
      let (r, u) := clear_ (← int! op "id") t
      t := u; out := out.push s!"{showErr r} {showT t}"
    else if k = "event" then
      let acts ← (← (← op.getObjVal? "acts").getArr?).toList.mapM fun a => do return (⟨← (← a.getObjVal? "what").getStr?, ← nat! a "a", ← nat! a "b", ← (← a.getObjVal? "fails").getBool?⟩ : Act)
      let mut l := []
      for e in [Event.create, .destroy] do
        match notify_ (world acts) e () (t, []) with
        | none => throw "NULL called"
        | some (u, m) => t := u; l := l ++ m ++ ["."]
      out := out.push s!"{l} {showT t}"
    else if k = "users" then
      count := count + 1; out := out.push (toString count)
    else if k = "get" then
      let r := getExtra_ (if (← nat! op "code") = 1 then some x else none) (← int! op "i") (some 77)
      out := out.push s!"{showErr r.1} {showP r.2}"
    else if k = "set" then
      let again ← nat! op "again"
      let i ← int! op "i"
      let isCode := (← nat! op "code") = 1
      let nomem := (← nat! op "nomem") = 1
      let r := setExtra_ (users count free nomem (if again = 99 then none else some (i, again))) isCode i (ptr (← nat! op "v")) (x, [])
      let asked := if isCode ∧ 0 ≤ i ∧ i < count ∧ (x.getD []).length ≤ i.toNat then toString (extraSize_ count) else "-"
      x := r.2.1
      out := out.push s!"{showErr r.1} {r.2.2} asks {asked} {match x with | none => "NULL" | some l => toString ((List.range free.length).map fun i => showP (l.getD i none))}"
    else
      out := out.push (toString (sizeof_ (← nat! j "basicsize") (← nat! j "units") x))
  return Json.mkObj [("ok", .arr (out.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Cwx.Diff
