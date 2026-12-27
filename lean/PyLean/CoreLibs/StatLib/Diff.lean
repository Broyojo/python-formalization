import PyLean.DiffCore
import PyLean.CoreLibs.StatLib.Model

/-! Difftest of Lib/stat.py and Modules/_stat.c, difftest/corelibs_stat_diff.py. A scripted object is `{"s": n}`. -/

namespace PyLean.CoreLibs.StatLib

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Functools.Eff (EM)

def decObj (j : Json) : Except String Obj :=
  match j with
  | .obj _ => do return .obj (← fromJson? (← j.getObjVal? "s"))
  | .bool b => .ok (.bool b)
  | _ => do return .int (← fromJson? j)

def outcome {α : Type} (sh : α → String) : Py α → Json
  | .ok a => toJson (sh a)
  | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]

def py (fn : String) : Option (Obj → EM Tape String) :=
  let o (f : World Tape Obj → Obj → EM Tape Obj) : Option (Obj → EM Tape String) := some fun a => do let r ← f objW a; pure r.name
  match fn with
  | "S_IMODE" => o imode | "S_IFMT" => o ifmt | "S_ISDIR" => o isdir | "S_ISCHR" => o ischr | "S_ISBLK" => o isblk | "S_ISREG" => o isreg
  | "S_ISFIFO" => o isfifo | "S_ISLNK" => o islnk | "S_ISSOCK" => o issock
  | "filemode" => some fun a => do let r ← filemode objW a; pure (String.ofList r)
  | _ => none

def c (fn : String) (n : Int) : Py String :=
  let t code := do let b ← cIs code 32 n; pure (if b then "True" else "False")
  match fn with
  | "S_IMODE" => do let m ← cImode 32 n; pure (toString m)
  | "S_IFMT" => do let m ← cIfmt 32 n; pure (toString m)
  | "S_ISDIR" => t ifdir | "S_ISCHR" => t ifchr | "S_ISBLK" => t ifblk | "S_ISREG" => t ifreg | "S_ISFIFO" => t ififo | "S_ISLNK" => t iflnk
  | "S_ISSOCK" => t ifsock
  | _ => do let r ← cFilemode 32 n; pure (String.ofList r)

/-- `[Python's outcome, the log, C's outcome for an int]`. -/
def handler (fn : String) (j : Json) : Option (Except String Json) := do
  let f ← py fn
  some do
    let a ← decObj (← field j "arg")
    let tape ← (← (← field j "tape").getArr?).toList.mapM fun x => match x with | .null => .ok none | x => (decObj x).map some
    let (r, s) := f a ⟨tape, []⟩
    let cj := match a with | .int n => outcome id (c fn n) | _ => .null
    return Json.mkObj [("ok", .arr #[outcome id r, toJson s.log.reverse, cj])]

end PyLean.CoreLibs.StatLib
