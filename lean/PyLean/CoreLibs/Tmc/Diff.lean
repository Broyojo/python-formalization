import PyLean.DiffCore
import PyLean.CoreLibs.Tmc.Model

/-! The cases of difftest/corelibs_tmc.py: one call of a clock or of sleep(). -/

namespace PyLean.CoreLibs.Tmc.Diff
open Lean PyLean.Diff
open PyLean.Binary64 (F64)

/-- An answer of the test, with a number for an object -/
structure R where
  log : List String
  tape : List (Ans × Int)
def bits (x : F64) : Int := if x.bits < 2 ^ 63 then x.bits else (x.bits : Int) - 2 ^ 64
def num (b : Bool) : Nat := if b then 1 else 0
def line : Call → String
  | .time => "time" | .monotonic => "monotonic" | .perfCounter => "perfcounter" | .timeInfo => "timeinfo" | .monotonicInfo => "monotonicinfo" | .perfCounterInfo => "perfcounterinfo"
  | .float x => s!"float {bits x}" | .int64 n => s!"int64 {n}" | .long n => s!"long {n}" | .str t => s!"str {t}" | .bool n => s!"bool {n}"
  | .gettime c => s!"gettime {c}" | .getres c => s!"getres {c}" | .settime c s n => s!"settime {c} {s} {n}"
  | .fromTimespec s n => s!"fromtimespec {s} {n}" | .fromTimeval s n => s!"fromtimeval {s} {n}" | .asTimespec t => s!"astimespec {t}"
  | .fromErrno e => s!"fromerrno {e.getD 33}" | .raise c t => s!"raise {c} {t}" | .occurred => "occurred" | .asInt o => s!"asint {o}" | .typeName o => s!"typename {o}"
  | .clock => "clock" | .times => "times" | .getrusage => "getrusage" | .resolution b => s!"resolution {num b}" | .fraction b n => s!"fraction {num b} {n}"
  | .moduleState m => s!"modulestate {m}" | .parse f => s!"parse {f}" | .getCpuClock t => s!"getcpuclock {t}" | .fromSeconds o r => s!"fromseconds {o} {r}" | .asInt64 o => s!"asint64 {o}"
  | .audit e f o => s!"audit {e} {f} {o}" | .detach => "detach" | .attach => "attach" | .nanosleep c f s n => s!"nanosleep {c} {f} {s} {n}" | .checkSignals => "checksignals"
  | .newDict => "newdict" | .dictSet d k o => s!"dictset {d} {k} {o}" | .namespace' d => s!"namespace {d}" | .decref o => s!"decref {o}"
def world (parsed : Ans) : World R where
  ask c s :=
    let (e, tape) : (Ans × Int) × List (Ans × Int) := match s.tape with | [] => ((⟨0, 5, 6, 7, 8, F64.zero false, ""⟩, 50), []) | e :: l => (e, l)
    let r := match c with
      | .float _ | .int64 _ | .long _ | .str _ | .bool _ | .newDict | .namespace' _ | .moduleState _ => e.2
      | .fraction .. => e.1.a
      | _ => e.1.r
    (match c with | .parse _ => parsed | _ => { e.1 with r := r }, ⟨line c :: s.log, tape⟩)

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let int (k : String) := do (← get k).getInt?
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let x ← p[6]!.getInt?
    pure ((⟨← p[0]!.getInt?, ← p[2]!.getInt?, ← p[3]!.getInt?, ← p[4]!.getInt?, ← p[5]!.getInt?, F64.ofBits (x % 2 ^ 64).toNat, ← p[7]!.getStr?⟩ : Ans), ← p[1]!.getInt?)
  let p ← (← get "parsed").getArr?
  let W := world ⟨← p[0]!.getInt?, ← p[1]!.getInt?, ← p[2]!.getInt?, 0, 0, F64.zero false, ← p[3]!.getStr?⟩
  let n ← int "n"; let o := (← int "o").toNat; let with_ ← int "info"
  let i : Option Info := if with_ ≠ 0 then some ⟨"given", 7, 8, F64.ofRat (1 / 2)⟩ else none
  let s : R := ⟨[], tape⟩
  let fuel := tape.length + 2
  let ob (r : Obj × R) : Except String (String × R) := pure (toString r.1, r.2)
  let out (r : Out × R) : Except String (String × R) := pure (s!"{r.1.code} {match r.1.tp with | some t => toString t | none => "-"} {match r.1.info with | some i => s!"{i.implementation} {i.monotonic} {i.adjustable} {bits i.resolution}" | none => "-"}", r.2)
  let (r, s) ← (match ← (← get "f").getStr? with
    | "state" => ob (getState W 9 s)
    | "float" => ob (floatOf W n s)
    | "time" => ob (time W s) | "timens" => ob (timeNs W s) | "mono" => ob (monotonic W s) | "monons" => ob (monotonicNs W s) | "perf" => ob (perfCounter W s) | "perfns" => ob (perfCounterNs W s)
    | "ticks" => out (pyClock W i s) | "times" => out (processTimes W i s) | "process" => out (processClock W i s) | "thread" => out (threadClock W i s)
    | "processtime" => ob (processTime W 9 s) | "processtimens" => ob (processTimeNs W 9 s) | "threadtime" => ob (threadTime W s) | "threadtimens" => ob (threadTimeNs W s)
    | "clockid" => let ((r, c), s) := clockId W o s; pure (s!"{r} {match c with | some c => toString c | none => "-"}", s)
    | "gettime" => ob (clockGettime W n s) | "gettimens" => ob (clockGettimeNs W n s) | "settime" => ob (clockSettime W s) | "settimens" => ob (clockSettimeNs W s) | "getres" => ob (clockGetres W s) | "cpuclock" => ob (cpuClockId W s)
    | "pause" => match pysleep W fuel n s with | some r => pure (toString r.1, r.2) | none => throw "fuel"
    | "sleep" => match sleep W fuel o s with | some r => ob r | none => throw "fuel"
    | "info" => ob (getClockInfo W 9 s)
    | f => throw s!"no function {f}" : Except String (String × R))
  pure (Json.mkObj [("ok", toJson (r :: s.log.reverse))])

end PyLean.CoreLibs.Tmc.Diff
