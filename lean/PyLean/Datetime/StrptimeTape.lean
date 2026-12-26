import PyLean.Datetime.StrptimeWhole

/-!
A concrete world for the programs of `StrptimeWhole.lean`: every call that leaves the file takes the next answer of a script, and is
written to a log with its arguments. The difftest records the script from a run of the real `_strptime`.
-/

namespace PyLean.Datetime.StrpTape

open PyLean PyLean.CoreLibs.Functools.Eff

inductive Val where
  | lang (l : Option String × Option String)
  | locale (l : LocaleObj)
  | bool (b : Bool)
  | unit
  | regex (id : Nat)
  | found (m : Option StrpMatch)
  deriving Inhabited

/-- An answer, and `time.tzname` and `time.daylight` after it. -/
structure Answer where
  res : Py Val
  tz : Option ((String × String) × Int) := none

structure Tape where
  answers : List Answer
  tz : (String × String) × Int
  log : List String := []

/-- The next answer, for the call `what`. -/
def next (what : String) : EM Tape Val := fun s =>
  match s.answers with
  | [] => (.error (.named "NoAnswer" what), { s with log := s.log ++ [what] })
  | a :: rest => (a.res, ⟨rest, a.tz.getD s.tz, s.log ++ [what]⟩)

def bad {α : Type} : EM Tape α := raise (.named "WrongAnswer" "")

def world : SWorld Tape Nat where
  getlang := do match ← next "getlang" with
    | .lang l => pure l
    | _ => bad
  tz := Tape.tz
  newLocale := do match ← next "LocaleTime" with
    | .locale l => pure l
    | _ => bad
  warn := fun m => do match ← next ("warn " ++ m) with
    | .unit => pure ()
    | _ => bad
  reCompile := fun p flags => do match ← next ("compile " ++ toString flags ++ " " ++ p) with
    | .regex r => pure r
    | _ => bad
  rxMatch := fun r s => do match ← next ("match " ++ toString r ++ " " ++ s) with
    | .found m => pure m
    | _ => bad

/-- The truth test of the argument of `TimeRE`. -/
def truth : EM Tape Bool := do match ← next "bool" with
  | .bool b => pure b
  | _ => bad

end PyLean.Datetime.StrpTape
