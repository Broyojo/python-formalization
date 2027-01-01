import PyLean.DiffCore
import PyLean.CoreLibs.Syo.Model

/-! Difftest of Syo, difftest/corelibs_syo.py: sys has an object "old" or a "new" one under the name; what is in the two is the state. -/

namespace PyLean.CoreLibs.Syo.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
structure X where
  cur : Option String
  old : List (String × String)
  new : List (String × String) := []
  warn : List (List Nat)
  xs : List (List Nat)
def errText (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
def getErr (j : Json) : J Err := do let a ← j.getArr?; return (← a[0]!.getStr?, cs (← a[1]!.getStr?))
def optErr (j : Json) : J (Option Err) := match j with | .null => pure none | x => some <$> getErr x
def X.upd (x : X) (o : String) (f : List (String × String) → List (String × String)) : X := if o = "old" then { x with old := f x.old } else { x with new := f x.new }
def go (fn : String) (j : Json) : J Json := do
  let o (k : String) : J Json := j.getObjVal? k
  let bool (k : String) : J Bool := do (← o k).getBool?
  let isList ← bool "list"; let isDict ← bool "isdict"; let nodict ← bool "nodict"; let thread ← bool "thread"; let missing ← bool "missing"
  let bad ← optErr (← o "bad"); let badItem ← optErr (← o "baditem"); let badName ← (← o "badname").getStr?
  let text ← (← (← o "text").getArr?).toList.mapM (·.getNat?)
  let option ← (← o "option").getStr?
  let old ← (← (← o "old").getArr?).toList.mapM fun x => do let a ← x.getArr?; return (← a[0]!.getStr?, ← a[1]!.getStr?)
  let pre ← (← (← o "pre").getArr?).toList.mapM fun x => do (← x.getArr?).toList.mapM (·.getNat?)
  let W : World String X := {
    lookup := fun _ x => (match bad with | some e => .error e | none => .ok x.cur, x)
    store := fun _ v x => if nodict then (.error ("RuntimeError", cs "no sys module"), x) else (.ok (), { x with cur := some v })
    isList := fun v => v = "new" ∨ isList
    isDict := fun v => v = "new" ∨ isDict
    newList := fun x => (.ok "new", x)
    newDict := fun x => (.ok "new", x)
    append := fun l v x => (.ok (), x.upd l (· ++ [(v, "")]))
    size := fun l x => if l = "old" then x.old.length else x.new.length
    empty := fun l x => x.upd l fun _ => []
    wide := fun t x => (if t.any (· > 0x10ffff) then .error ("ValueError", cs "character U+110000 is not in range [U+0000; U+10ffff]") else .ok ("s:" ++ String.ofList (t.map Char.ofNat)), x)
    setItem := fun d k v x => match badItem with
      | some e => if k = "s:" ++ badName ∧ d = "old" then (.error e, x) else (.ok (), x.upd d (put k v))
      | none => (.ok (), x.upd d (put k v))
    true_ := "True"
    keepWarn := fun t x => { x with warn := x.warn ++ [t] }
    keepX := fun t x => { x with xs := x.xs ++ [t] }
    dropWarn := fun x => { x with warn := [] } }
  let s : St X := ⟨none, { cur := if nodict ∨ missing then none else some "old", old := old, warn := pre, xs := pre }⟩
  let fin (r : String) (s : St X) : Json :=
    let x := s.out
    Json.mkObj [("ok", .arr (#[r, (s.exc.map errText).getD "-", x.cur.getD "none", toString x.old, toString x.new, toString x.warn, toString x.xs].map .str))]
  let obj (r : Option String × St X) : Json := fin (r.1.getD "NULL") r.2
  let num (r : Int × St X) : Json := fin (toString r.1) r.2
  match fn with
  | "getWarn" => return obj (getWarn_ W s)
  | "reset" => return fin "-" (reset_ W thread s)
  | "addWarnErr" => return num (addWarnErr_ W option s)
  | "addWarnUnicode" => return fin "-" (addWarnUnicode_ W option s)
  | "addWarn" => return fin "-" (addWarn_ W thread text s)
  | "hasWarn" => return num (hasWarn_ W s)
  | "getX" => return obj (getX_ W s)
  | "addXErr" => return num (addXErr_ W text s)
  | "addX" => return fin "-" (addX_ W thread text s)
  | "getXPublic" => return obj (getXPublic_ W s)
  | _ => throw "?"
where
  put (k v : String) (l : List (String × String)) : List (String × String) := if l.any (·.1 = k) then l.map fun p => if p.1 = k then (k, v) else p else l ++ [(k, v)]
def handler : Handler := fun fn j => some (go fn j)
end PyLean.CoreLibs.Syo.Diff
