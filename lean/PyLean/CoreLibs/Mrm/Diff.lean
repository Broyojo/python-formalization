import PyLean.DiffCore
import PyLean.CoreLibs.Mrm.Model

/-! The cases of difftest/corelibs_mrm.py: one call with the answers of the outside calls. -/

namespace PyLean.CoreLibs.Mrm.Diff
open Lean PyLean.Diff

def bit (b : Bool) : String := if b then "1" else "0"
def stat (s : Status) : String := s!"{match s.type with | .ok => 0 | .error => 1 | .exit => 2} {s.func} {s.msg} {s.exitcode}"
def ev : Ev → String
  | .runtimeInit => "runtimeInit" | .preconfigPython => "preconfigPython" | .preInit a => s!"preInit {a.argc} {bit a.useBytes} {a.bytesArgv} {a.wcharArgv}" | .configPython => "configPython"
  | .setBytes n v => s!"setBytes {n} {v}" | .setWide n v => s!"setWide {n} {v}" | .startUp => "initialize" | .configClear => "configClear"
  | .importFini => "importFini" | .pathClear => "pathClear" | .argcClear => "argcClear" | .runtimeFinalize => "runtimeFinalize"
  | .setDefault s => s!"setsig {s} SIG_DFL" | .perror t => s!"perror {t}" | .killSelf s => s!"kill self {s}" | .exitStatus s => s!"exitStatus {stat s}"
  | .runPython e i => s!"runPython {e} {bit i}" | .finalize => "finalize"
def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let args ← (← (← j.getObjVal? "args").getArr?).toList.mapM fun x => x.getInt?
  let num ← (← (← j.getObjVal? "num").getArr?).toList.mapM fun x => x.getInt?
  let st ← (← (← j.getObjVal? "st").getArr?).toList.mapM fun x => do
    let a ← x.getArr?
    let k : Int ← (a.getD 0 .null).getInt?
    pure ({ type := if k = 0 then .ok else if k = 1 then .error else .exit, func := ← (a.getD 1 .null).getStr?, msg := ← (a.getD 2 .null).getStr?, exitcode := ← (a.getD 3 .null).getInt? } : Status)
  let g (i : Nat) := args.getD i 0
  let n (i : Nat) := num.getD i 0
  let s (i : Nat) := st.getD i okStatus
  let a : Args := ⟨g 0, g 1 ≠ 0, (g 2).toNat, (g 3).toNat⟩
  let env : Env := ⟨s 0, s 1, s 2, s 3, fun e => (e + n 0, n 1 ≠ 0), (n 2, n 3 ≠ 0), n 4 ≠ 0, n 5 ≠ 0⟩
  let w : World := ⟨[], n 6 ≠ 0⟩
  let out (r : String) (w : World) : String := "; ".intercalate (r :: bit w.interrupted :: w.log.map ev)
  let run (r : Option Int × World) : String := out (match r.1 with | none => "ended" | some c => toString c) r.2
  let r ← (match ← (← j.getObjVal? "f").getStr? with
    | "init" => let (r, w) := init env a w; pure (out (stat r) w)
    | "free" => pure (out "void" (free w))
    | "sigint" => pure (run (exitSigint env w))
    | "error" => pure (run (exitError (s 0) w))
    | "runmain" => pure (run (runMain env w))
    | "main" => pure (run (main env a w))
    | "pymain" => pure (run (pyMain env (g 0) (g 3).toNat w))
    | "bytesmain" => pure (run (pyBytesMain env (g 0) (g 2).toNat w))
    | f => throw s!"no function {f}" : Except String String)
  pure (Json.mkObj [("ok", toJson r)])

end PyLean.CoreLibs.Mrm.Diff
