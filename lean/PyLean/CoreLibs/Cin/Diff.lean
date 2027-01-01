import PyLean.DiffCore
import PyLean.CoreLibs.Cin.Model

/-! Difftest of Cin, difftest/corelibs_cin.py. -/

namespace PyLean.CoreLibs.Cin.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
/-- An item: its sort, the name of its type, its number, its text -/
structure It where
  sort : Sort_ := .exact
  type : String := ""
  id : Nat := 0
  text : String := ""
def item (j : Json) : J It := do
  let s ← getStr j "s"
  let type ← getStr j "t"
  let sort : Sort_ := if s = "exact" then .exact else if s = "sub" then .sub else .other
  return { sort, type, id := (getNat j "id").toOption.getD 0, text := (getStr j "v").toOption.getD "" }
def ok (l : List String) : Json := Json.mkObj [("ok", .arr (l.map Json.str).toArray)]
def err (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
/-- The state is the number of requests for memory before the one that is refused; an empty text needs none. -/
def W : World It Int where
  sort := (·.sort)
  typeName i := cs i.type
  newTuple n x := if n = 0 then (some {}, x) else if x = 0 then (none, x - 1) else (some {}, x - 1)
  copy i x := if i.text = "-" then (some { i with text := "copy" }, x) else if x = 0 then (none, x - 1) else (some { i with text := "copy" }, x - 1)
  intern i x := (i, x)
/-- The state is the table of the str that stand for the texts. -/
def V : World It (List (String × Nat)) where
  sort := (·.sort)
  typeName i := cs i.type
  newTuple _ x := (none, x)
  copy _ x := (none, x)
  intern i x := match x.lookup i.text with
    | some n => ({ i with id := n }, x)
    | none => (i, (i.text, i.id) :: x)
def go (fn : String) (j : Json) : J Json := do
  match fn with
  | "should" => return ok [toString (should_ (cs (← getStr j "t")))]
  | "names" =>
    let l ← (← (← j.getObjVal? "items").getArr?).toList.mapM item
    let n ← (← j.getObjVal? "nomem").getInt?
    let empty ← (← (← j.getObjVal? "empty").getArr?).toList.mapM (·.getBool?)
    let l := l.zipWith (fun i e => { i with text := if e then "-" else "" }) empty
    match (names_ W l (if n < 0 then -1 else n)).1 with
    | .error e => return ok [err e]
    | .ok (_, l) => return ok (l.map (fun i => if i.text = "copy" then "copy" else "same") ++ ["new"])
  | "strings" =>
    let l ← (← (← j.getObjVal? "items").getArr?).toList.mapM fun x => match x with | .null => pure none | x => some <$> item x
    let known ← (← (← j.getObjVal? "known").getArr?).toList.mapM fun x => do return (← getStr x "v", ← getNat x "id")
    let r := strings_ V l known
    return ok ((match r.1 with | .ok _ => "0" | .error e => err e) :: r.2.1.map fun | none => "NULL" | some i => toString i.id)
  | "validate" =>
    let n ← (← (← j.getObjVal? "nums").getArr?).mapM (·.getInt?)
    let s ← (← (← j.getObjVal? "slots").getArr?).mapM (·.getStr?)
    let slot {A : Type} (k : Nat) (a : A) : Slot A := if s[k]! = "null" then .null else if s[k]! = "wrong" then .wrong else .good a
    let kinds ← (← (← j.getObjVal? "kinds").getArr?).toList.mapM (·.getNat?)
    let c : Con := ⟨n[0]!, n[1]!, n[2]!, n[3]!, n[4]!, slot 0 (← getNat j "size", ← (← j.getObjVal? "even").getBool?), slot 1 (), slot 2 (), slot 3 (← getNat j "lnames"), slot 4 kinds, slot 7 (), slot 6 (), slot 5 (), slot 8 (), slot 9 ()⟩
    match validate_ (cs (← getStr j "file")) c with
    | .ok _ => return ok ["0"]
    | .error e => return ok [err e]
  | _ => throw fn
def handler : Handler := fun fn j => if ["should", "names", "strings", "validate"].contains fn then some (go fn j) else none
end PyLean.CoreLibs.Cin.Diff
