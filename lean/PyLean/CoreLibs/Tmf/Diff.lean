import PyLean.DiffCore
import PyLean.CoreLibs.Tmf.Model

/-! The cases of difftest/corelibs_tmf.py: one call of a small function of _thread. -/

namespace PyLean.CoreLibs.Tmf.Diff
open Lean PyLean.Diff

structure R where
  log : List String
  tape : List (Int × Nat)
def line : Call → String
  | .parse f => s!"parse {f}" | .raise c t => s!"raise {c} {t}" | .raiseNone c => s!"raisenone {c}"
  | .interrupt n => s!"interrupt {n}" | .moduleState m => s!"modulestate {m}" | .moduleOf c => s!"moduleof {c}" | .newLock n => s!"newlock {n}"
  | .myIdent => "myident" | .nativeId => "nativeid" | .ofNat n => s!"ofnat {n}" | .ofInt n => s!"ofint {n}"
  | .getStack => "getstack" | .setStack n => s!"setstack {n}"
  | .writeText t f => s!"writetext {t} {f}" | .writeStr o f => s!"writestr {o} {f}"
  | .optionalAttr o n => s!"optionalattr {o} {n}" | .attr o n => s!"attr {o} {n}" | .format n => s!"format {n}" | .clear => "clear"
  | .display f t v b => s!"display {f} {t} {v} {b}" | .flush f => s!"flush {f}" | .stderr => "stderr"
def step (c : Call) (s : R) : (Int × Nat) × R :=
  match s.tape with
  | [] => ((0, 50), { s with log := line c :: s.log })
  | e :: l => (e, ⟨line c :: s.log, l⟩)

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let nat (k : String) := do (← get k).getNat?
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getInt?, ← p[1]!.getNat?)
  let arg : Option (Option Int) ← match ← get "arg" with
    | .null => pure (some none)
    | .str _ => pure none
    | j => do pure (some (some (← j.getInt?)))
  let flags ← nat "flags"; let count ← (← get "count").getInt?; let main ← nat "main"; let mt ← nat "mainthread"
  let W : World R := {
    int := fun c s => let (a, s) := step c s; (a.1, s)
    obj := fun c s => let (a, s) := step c s; (a.2, s)
    parse := fun c s => (arg, (step c s).2)
    find := fun c s => let (a, s) := step c s; (if a.1 < 0 then (-1, 0) else if a.1 = 0 then (0, 0) else (1, a.2), s)
    act := fun c s => (step c s).2
    flags := fun _ => flags, count := fun _ => count, main := fun _ => main ≠ 0, mainThread := fun _ => mt }
  let a ← (← (← get "objs").getArr?).toList.mapM (·.getNat?)
  let x := a[0]!; let t := a[1]!; let v := a[2]!; let b := a[3]!; let th := a[4]!
  let s : R := ⟨[], tape⟩
  let ob (r : Obj × R) : String × R := (toString r.1, r.2)
  let bo (r : Bool × R) : String × R := (if r.1 then "True" else "False", r.2)
  let (r, s) ← (show Except String (String × R) from do match ← (← get "f").getStr? with
    | "state" => pure (ob (getState W x s))
    | "bycls" => pure (ob (getStateByCls W x s))
    | "daemon" => pure (bo (daemonAllowed W s))
    | "exit" => pure (ob (exitThread W s))
    | "interrupt" => pure (ob (interruptMain W s))
    | "lock" => pure (ob (allocateLock W x s))
    | "ident" => pure (ob (getIdent W s))
    | "native" => pure (ob (getNativeId W s))
    | "count" => pure (ob (countThreads W s))
    | "stack" => pure (ob (stackSize W s))
    | "ismain" => pure (bo (isMain W s))
    | "mainident" => pure (ob (mainIdent W s))
    | "file" => let r := hookFile W x t v b th s; pure (toString r.1, r.2)
    | "hook" => pure (ob (excepthook W (x ≠ 0) t v b th s))
    | f => throw s!"no function {f}")
  pure (Json.mkObj [("ok", toJson (r :: s.log.reverse))])

end PyLean.CoreLibs.Tmf.Diff
