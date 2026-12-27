import PyLean.DiffCore
import PyLean.TextLibs.HtmlDiff
import PyLean.TextLibs.Tb.Calls
import PyLean.TextLibs.Tb.Lev
import PyLean.TextLibs.Tb.Tape

/-! `tb.*` difftest cases, see difftest/textlibs_traceback.py: a body with its arguments, in the world of Tape.lean. The answer is the outcome and the log. -/

namespace PyLean.TextLibs.Tb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli Tp
open PyLean.TextLibs.Html (nats decRaise)

def jInts (j : Json) : List Int := ((j.getArr?.toOption.getD #[]).toList.map fun x => x.getInt?.toOption.getD 0)
def jList (j : Json) : List Json := (j.getArr?.toOption.getD #[]).toList
def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def jT (j : Json) : T := (jInts j).map Int.toNat
def jItem (j : Json) : Item where
  raise := match j.getObjVal? "raise" with | .ok e => some ((decRaise e).toOption.getD .modelFuel) | _ => none
  o := jInts (fld j "o")
  b := (fld j "b").getBool?.toOption.getD false
  t := jT (fld j "t")
  stop := (fld j "stop").getBool?.toOption.getD false
def outJ {α : Type} (enc : α → Json) (r : Out PyExc St α) : Json :=
  toJson [match r.1 with | .ok a => enc a | .error e => toJson [e.className, e.message], toJson (r.2.log.map fun p => toJson [toJson p.1, toJson p.2])]

private def ok (j : Json) : Json := Json.mkObj [("ok", j)]

def run (fn : String) (j : Json) : Except String Json := do
  let s : St := { tape := (jList (fld j "tape")).map jItem }
  let args := jList (fld j "args")
  let o (i : Nat) : Opt V := match args.getD i .null with | .null => none | x => some (jInts x)
  let v (i : Nat) : V := (o i).getD []
  let oV (m : M St V) := ok (outJ (fun v => toJson v) (m s))
  let oU (m : M St Unit) := ok (outJ (fun _ => Json.null) (m s))
  let n := s.tape.length + 2
  let stand : Stand V → Json := fun | .self => "self" | .text t => toJson t | .other o => toJson [o]
  match (fn.drop 3).toString with
  | "stand" => return ok (toJson [stand (standGetattr (v 0)), stand (standGetitem (v 0)), stand (standFormat (v 0)), stand (standStr (O := V)), stand (standAdd (v 0)), toJson sentinelRepr])
  | "getTheme" => return oV (safeGetTheme tW [9, 6] (o 0) (o 1))
  | "canColorize" => return oV (safeCanColorize tW (o 0))
  | "printList" => return oU (printList tW n (v 0) (o 1))
  | "formatList" => return oV (formatList tW (v 0))
  | "printTb" => return oU (printTb tW (v 0) (o 1) (o 2))
  | "formatTb" => return oV (formatTb tW (v 0) (o 1))
  | "extractTb" => return oV (extractTb tW (v 0) (o 1))
  | "parse" => return ok (outJ (fun p => toJson [p.1, p.2]) (parseValueTb tW (v 0) (v 1) (v 2) s))
  | "printException" => return oU (printException tW (v 0) (o 1) (o 2) (o 3) (o 4) (o 5) (o 6))
  | "bltin" => return oV (printExceptionBltin tW (v 0) (o 1))
  | "formatException" => return oV (formatException tW (v 0) (o 1) (o 2) (o 3) (o 5) (o 6))
  | "formatOnly" => return oV (formatExceptionOnly tW (v 0) (o 1) (o 2) (o 3))
  | "safeString" => return oV (safeString tW [9, 1] (v 0) (jT (fld j "what")) (o 1))
  | "finalLine" => return ok (outJ (fun t : T => toJson t) (formatFinalExcLine tW (v 0) (v 1) (o 2) (o 3) s))
  | "printExc" => return oU (printExc tW (o 0) (o 1) (o 2) (v 3))
  | "formatExc" => return oV (formatExc tW (o 0) (o 1))
  | "printLast" => return oU (printLast tW (o 0) (o 1) (o 2))
  | "printStack" => return oU (printStack tW (o 0) (o 1) (o 2))
  | "formatStack" => return oV (formatStack tW (o 0) (o 1))
  | "extractStack" => return oV (extractStack tW (o 0) (o 1))
  | "clear" => return oU (clearFrames tW n (v 0))
  | "fromException" => return oV (fromException tW (v 0) (v 1) ((jList (fld j "rest")).map jInts) (v 2))
  | "print" => return oU (tePrint tW n (v 0) (o 1) (o 2) (o 3))
  | "lev" =>
    let low := (jList (fld j "lower")).map fun p => match jList p with | [a, b] => ((jInts (toJson [a])).headD 0 |>.toNat, jT b) | _ => (0, [])
    let lower := fun c => ((low.find? (·.1 = c)).map (·.2)).getD [c]
    let a := jT (fld j "a"); let b := jT (fld j "b")
    return ok (toJson [levenshtein lower a b ((fld j "max").getInt?.toOption.getD 0), subCost lower (a.headD 0) (b.headD 0), if a.length ≤ 6 ∧ b.length ≤ 6 then E lower a b else 0])
  | f => throw s!"unknown fn tb.{f}"
end PyLean.TextLibs.Tb
