import PyLean.DiffCore
import PyLean.CoreLibs.Sgt.Model

/-! The cases of difftest/corelibs_sgt.py: one call of a timer, of a function for a set of signals, or of one that sends a signal or waits for one. -/

namespace PyLean.CoreLibs.Sgt.Diff
open Lean PyLean.Diff
open PyLean.Binary64 (F64)

/-- What the calls answer in turn: an object, two times, a text and an errno -/
structure E where
  o : Nat
  a : Int
  b : Int
  c : Int
  d : Int
  text : Option (List Char)
  errno : Int
structure R where
  log : List String := []
  i : Nat := 0
def bits (x : F64) : Int := if x.bits < 2 ^ 63 then x.bits else (x.bits : Int) - 2 ^ 64
def line : Call → String
  | .moduleState m => s!"modulestate {m}" | .newSet => "newset" | .long n => s!"long {n}" | .setAdd v o => s!"setadd {v} {o}" | .float x => s!"float {bits x}" | .pair a b => s!"pair {a} {b}" | .str t => s!"str {String.ofList t}" | .decref o => s!"decref {o}"
  | .fromErrno t e => s!"fromerrno {if t then 1 else 0} {e.getD 33}" | .raise c t => s!"raise {c} {t}" | .interrupt => "interrupt" | .detach => "detach" | .attach => "attach" | .checkSignals => "checksignals"
  | .alarm n => s!"alarm {n}" | .pause => "pause" | .raiseSig n => s!"raisesig {n}" | .strsignal n => s!"strsignal {n}" | .getAction n => s!"getaction {n}" | .setAction n f r => s!"setaction {n} {f} {r}"
  | .fromSeconds o r => s!"fromseconds {o} {r}" | .asTimeval t r => s!"astimeval {t} {r}" | .setitimer w a b c d => s!"setitimer {w} {a} {b} {c} {d}" | .getitimer w => s!"getitimer {w}"
  | .sigmask h m => s!"sigmask {h} {m}" | .sigpending => "sigpending" | .sigwait m => s!"sigwait {m}" | .emptyset => "emptyset" | .fillset => "fillset" | .audit t n => s!"audit {t} {n}" | .kill t n => s!"kill {t} {n}"
def world (pool : List E) (fails : List (Nat × Int)) : World R where
  ask c s :=
    let e := pool.getD (s.i % pool.length) ⟨50, 0, 0, 0, 0, none, 0⟩
    let fail := (fails.find? (·.1 = s.i)).elim 0 (·.2)
    let x : Ans := ⟨fail, e.a, e.b, e.c, e.d, e.text, e.errno⟩
    (match c with
      | .moduleState _ | .newSet | .long _ | .float _ | .pair .. | .str _ => { x with r := if fail = 0 then e.o else 0 }
      | .alarm _ => { x with r := e.a % 2 ^ 32 }
      | .getAction _ => { x with a := e.a % 2 ^ 32 }
      | .sigmask .. | .sigpending | .fillset => { x with a := e.a % 2 ^ 64 }
      | .sigwait _ => { x with a := e.b }
      | _ => x, ⟨line c :: s.log, s.i + 1⟩)

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let ints (j : Json) : Except String (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)
  let pool ← (← (← j.getObjVal? "pool").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let t ← if p[5]! == Json.null then pure none else some <$> p[5]!.getStr?
    pure (⟨(← p[0]!.getInt?).toNat, ← p[1]!.getInt?, ← p[2]!.getInt?, ← p[3]!.getInt?, ← p[4]!.getInt?, t.map (·.toList), ← p[6]!.getInt?⟩ : E)
  let fails ← (← (← j.getObjVal? "fails").getArr?).toList.mapM fun p => do let l ← ints p; pure ((l.getD 0 0).toNat, l.getD 1 0)
  let W := world pool fails
  let n ← int "n"; let m ← int "m"; let t ← int "t"; let u ← int "u"; let k := (← int "k").toNat; let o := (← int "o").toNat; let i := (← int "i").toNat
  let s : R := {}
  let ob (r : Obj × R) : Except String (String × R) := pure (toString r.1, r.2)
  let (r, s) ← (match ← (← j.getObjVal? "f").getStr? with
    | "state" => pure ("state", (getState W 9 s).2)
    | "time" => let (r, s) := timeval W o s; pure (match r with | some (a, b) => s!"{a} {b}" | none => "-1", s)
    | "double" => pure (toString (bits (double t u)), s)
    | "retval" => ob (retval W { a := n, b := m, c := t, d := u } s)
    | "defaultint" => ob (defaultInt W s)
    | "alarm" => let (r, s) := alarm W n s; pure (toString r, s)
    | "pause" => ob (pause W s) | "raise" => ob (raiseSignal W n s) | "strsignal" => ob (strsignal W n s) | "siginterrupt" => ob (siginterrupt W n m s)
    | "setitimer" => ob (setitimer W 9 n o i s) | "getitimer" => ob (getitimer W 9 n s)
    | "setof" => ob (setOf W k s) | "sigmask" => ob (sigmask W n k s) | "sigpending" => ob (sigpending W s) | "sigwait" => ob (sigwait W k s) | "valid" => ob (validSignals W s)
    | "kill" => ob (pthreadKill W k n s)
    | f => throw s!"no function {f}" : Except String (String × R))
  pure (Json.mkObj [("ok", toJson (r :: s.log.reverse))])

end PyLean.CoreLibs.Sgt.Diff
