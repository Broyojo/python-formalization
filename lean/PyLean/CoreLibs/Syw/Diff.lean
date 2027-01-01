import PyLean.DiffCore
import PyLean.CoreLibs.Syw.Model

/-! Difftest of Syw, difftest/corelibs_syw.py: a str is its text, the state is what the file and the two streams of C got. -/

namespace PyLean.CoreLibs.Syw.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
structure X where
  log : Array String := #[]
  writes : Nat := 0
  cout : List Nat := []
  cerr : List Nat := []
def errText (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
def getErr (j : Json) : J Err := do let a ← j.getArr?; return (← a[0]!.getStr?, cs (← a[1]!.getStr?))
def optErr (j : Json) : J (Option Err) := match j with | .null => pure none | x => some <$> getErr x
def bytes (j : Json) : J (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def go (fn : String) (j : Json) : J Json := do
  let o (k : String) : J Json := j.getObjVal? k
  let all ← bytes (← o "all")
  let text ← (← o "text").getStr?
  let lost ← (← o "lost").getBool?
  let none_ ← (← o "none").getBool?
  let writes ← (← (← o "writes").getArr?).toList.mapM optErr
  let ferr ← optErr (← o "formaterr")
  let uerr ← optErr (← o "utf8err")
  let pending ← optErr (← o "pending")
  let noAttr : Err := ("AttributeError", cs "'NoneType' object has no attribute 'write'")
  let W : World String Unit X := {
    attr := fun _ k x => (if lost then .error ("RuntimeError", cs "lost") else .ok (String.ofList k), x)
    write := fun e f u x => if e.isSome then (.error ("SystemError", cs "a result with an exception set"), x) else if none_ then (.error noAttr, x) else
      (match (writes[x.writes]?).getD none with | some e => .error e | none => .ok (), { x with writes := x.writes + 1, log := x.log.push s!"{f} {u}" })
    str := fun _ b x => (match String.fromUTF8? ⟨(b.map UInt8.ofNat).toArray⟩ with | some s => .ok s | none => .error ("UnicodeDecodeError", []), x)
    printf := fun _ => some all
    format := fun _ _ x => (match ferr with | some e => .error e | none => .ok text, x)
    utf8 := fun _ u x => (match uerr with | some e => .error e | none => .ok (u.toUTF8.toList.map (·.toNat)), x)
    puts := fun b fp x => if fp = .stdout then { x with cout := x.cout ++ b } else { x with cerr := x.cerr ++ b } }
  let s : St X := ⟨pending, {}⟩
  let fin (r : String) (s : St X) : Json := Json.mkObj [("ok", .arr ((#[r, match s.exc with | none => "-" | some e => if e.1 = "UnicodeDecodeError" then e.1 else errText e, toString s.out.cout, toString s.out.cerr] ++ s.out.log).map .str))]
  let two (r : Int × St X) : Json := fin (toString r.1) r.2
  let opt (r : Option (St X)) : Json := (r.map (fin "-9")).getD (fin "no answer" s)
  let file := if (← (← o "null").getBool?) then none else some "file"
  match fn with
  | "unicode" => return two (pyWriteUnicode_ W text file s)
  | "bytes" => return two (pyWrite_ W (cstr all) file s)
  | "writeout" => return opt (writeStdout_ W () s)
  | "writeerr" => return opt (writeStderr_ W () s)
  | "formatout" => return fin "-9" (formatStdout_ W () s)
  | "formaterr" => return fin "-9" (formatStderr_ W () s)
  | _ => throw "?"
def handler : Handler := fun fn j => some (go fn j)
end PyLean.CoreLibs.Syw.Diff
