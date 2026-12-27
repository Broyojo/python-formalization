import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Fc.Body

/-! `fc.*` difftest cases, see difftest/textlibs_filecmp.py: a body with its arguments, in the world of `Tb/Tape.lean`. -/

namespace PyLean.TextLibs.Fc

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Tb.Tp

def run (fn : String) (j : Json) : Except String Json := do
  let s : St := { tape := (jList (fld j "tape")).map jItem }
  let args := jList (fld j "args")
  let o (i : Nat) : Opt V := match args.getD i .null with | .null => none | x => some (jInts x)
  let v (i : Nat) : V := (o i).getD []
  let ok (j : Json) : Json := Json.mkObj [("ok", j)]
  let oV (m : M St V) := ok (outJ (fun v => toJson v) (m s))
  let oU (m : M St Unit) := ok (outJ (fun _ => Json.null) (m s))
  let n := s.tape.length + 2
  match (fn.drop 3).toString with
  | "clear" => return oU (clearCache tW)
  | "cmp" => return oV (cmp tW (v 0) (v 1) (o 2))
  | "sig" => return oV (sig tW (v 0))
  | "doCmp" => return oV (doCmp tW n (v 0) (v 1))
  | "init" => return oU (init tW (v 0) (v 1) (v 2) (o 3) (o 4) (o 5))
  | "phase0" => return oU (phase0 tW (v 0))
  | "phase1" =>
    let l (k : String) := (jList (fld j k)).map jT
    let r := phase1 (fun t => t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c) (l "left") (l "right")
    return ok (toJson [r.1, r.2.1, r.2.2])
  | "phase2" => return oU (phase2 tW n (v 0))
  | "phase3" => return oU (phase3 tW (v 0))
  | "phase4" => return oU (phase4 tW n (v 0))
  | "closure" => return oU (phase4Closure tW n (v 0))
  | "report" => return oU (report tW (v 0))
  | "partial" => return oU (reportSubs tW n "_.report()" (v 0))
  | "full" => return oU (reportSubs tW n "_.report_full_closure()" (v 0))
  | "getattr" => return oV (getAttr tW (v 0) (String.ofList ((jT (fld j "name")).map Char.ofNat)))
  | "cmpfiles" => return oV (cmpfiles tW n (v 0) (v 1) (v 2) (o 3))
  | "cmp_" => return oV (cmp_ tW (v 0) (v 1) (v 2))
  | "filter" => return oV (filter_ tW n (v 0) (v 1))
  | "demo" => return oU (demo tW)
  | f => throw s!"unknown fn fc.{f}"
end PyLean.TextLibs.Fc
