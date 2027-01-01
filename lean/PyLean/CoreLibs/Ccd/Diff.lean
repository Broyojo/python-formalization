import PyLean.DiffCore
import PyLean.CoreLibs.Ccd.Model

/-! Difftest of Ccd, difftest/corelibs_ccd.py: one code object, and calls in a row; the code of the moment comes with each call. -/

namespace PyLean.CoreLibs.Ccd.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
structure X where
  next : Nat := 0
  how : Nat := 0
  raw : Array Unit2 := #[]
  base : Array Unit2 := #[]
def world (caches : Array Nat) : World String X where
  caches op := caches.getD op 0
  raw x i := x.raw.getD i (0, 0)
  base x i := if i < 0 then (0, 0) else x.base.getD i.toNat (0, 0)
  newCache x := (x.how != 1, x)
  newBytes _ x := if x.how = 2 then (none, x) else (some s!"b{x.next}", { x with next := x.next + 1 })
def digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def unhex (s : String) : Array Unit2 := go s.toList #[]
where go : List Char → Array Unit2 → Array Unit2
  | a :: b :: c :: d :: l, r => go l (r.push (16 * digit a + digit b, 16 * digit c + digit d))
  | _, r => r
def hexd (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
def hex (l : List Unit2) : String := String.ofList (l.flatMap fun (a, b) => [hexd (a / 16), hexd (a % 16), hexd (b / 16), hexd (b % 16)])
def go (j : Json) : J Json := do
  let consts ← (← (← j.getObjVal? "consts").getArr?).toList.mapM (·.getBool?)
  let caches ← (← (← j.getObjVal? "caches").getArr?).mapM (·.getNat?)
  let flags ← getNat j "flags"
  let W := world caches
  let mut s : St String X := { cached := none, bytes := fun _ => [], out := {} }
  let mut out := #[]
  for op in (← (← j.getObjVal? "ops").getArr?) do
    let k ← getStr op "op"
    let raw := unhex (← getStr op "raw")
    s := { s with out := { next := s.out.next, how := ← getNat op "how", raw := raw, base := unhex (← getStr op "base") } }
    let len := raw.size
    let get (r : Except Err String × St String X) : String × St String X := match r with | (.ok t, s) => (t ++ " " ++ hex (s.bytes t), s) | (.error e, s) => (s!"{e.1}: {String.ofList e.2}", s)
    let (r, s') ← match k with
      | "_code" => pure (get (getCode_ W len s)) | "code" => pure (get (getCodeC_ W len s)) | "co_code" => pure (get (getCodeG_ W len s))
      | "_co_code_adaptive" => pure (get (adaptive_ W len s))
      | "only" => pure (toString (onlyNone_ W.caches (W.base s.out) len flags consts), s)
      | "onlyc" => pure (toString (onlyNoneC_ W.caches (W.base s.out) len flags consts), s)
      | k => throw k
    s := s'
    out := out.push (r ++ " | " ++ match s.cached with | none => "NULL" | some c => (c .code).getD "-")
  return Json.mkObj [("ok", .arr (out.map .str))]
def pureCase (j : Json) : J Json := do
  let p : Option (Option T) ← match ← j.getObjVal? "p" with | .null => pure none | x => do let t ← x.getStr?; pure (some (if t = "-" then none else some (cs t)))
  let r := pure_ (← getNat j "flags") p
  return Json.mkObj [("ok", .arr #[.str (toString r.1), .str (match r.2 with | none => "no pointer" | some none => "-" | some (some t) => String.ofList t)])]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else if fn = "pure" then some (pureCase j) else none
end PyLean.CoreLibs.Ccd.Diff
