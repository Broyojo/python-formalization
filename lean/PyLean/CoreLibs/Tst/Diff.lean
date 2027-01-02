import PyLean.DiffCore
import PyLean.CoreLibs.Tst.Model
import PyLean.CoreLibs.Thn.Diff

/-! The cases of difftest/corelibs_tst.py: one call of a function for the start and the end of a thread, for its name or for the module. -/

namespace PyLean.CoreLibs.Tst.Diff
open Lean PyLean.Diff
open Thn (Mem)

abbrev R := St Thn.Diff.R
abbrev M := Mem R
def hex (l : List Nat) : String := String.join (l.map fun n => let d := Nat.toDigits 16 n; String.ofList (if d.length < 2 then '0' :: d else d))
def list (l : List Int) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"
/-- repr() of these bytes is not made here: the test gives them in hexadecimal. -/
def line : Call → String
  | .handle c => Thn.Diff.line c
  | .incref o => s!"incref {o}" | .decref o => s!"decref {o}" | .mallocBoot => "mallocboot" | .freeBoot => "freeboot"
  | .waitReady => "waitready" | .ready => "ready" | .mustExit t => s!"mustexit {t}" | .bind t => s!"bind {t}" | .acquire t => s!"acquire {t}"
  | .clearThread t => s!"clearthread {t}" | .deleteThread t => s!"deletethread {t}" | .deleteCurrent t => s!"deletecurrent {t}"
  | .count n => s!"count {n}" | .call f a k => s!"call {f} {a} {k}" | .matches c => s!"matches {c}" | .clear => "clear"
  | .unraisable t o => s!"unraisable {t} {o}" | .occurred => "occurred" | .newThread n => s!"newthread {n}" | .interpFinalizing => "interpfinalizing"
  | .moduleState m => s!"modulestate {m}" | .callable o => s!"callable {o}" | .isTuple o => s!"istuple {o}" | .isDict o => s!"isdict {o}" | .isInt o => s!"isint {o}" | .isHandle o => s!"ishandle {o}"
  | .audit e f l => s!"audit {e} {f} {list l}" | .emptyTuple => "emptytuple" | .asULL o => s!"asull {o}" | .fromErrno e => s!"fromerrno {e}"
  | .decodeFs b => s!"decodefs {hex b}" | .newBytes b => s!"newbytes {hex b}" | .setName b => s!"setname {hex b}"
  | .identOf i => s!"identof {i}" | .increfOf i => s!"increfof {i}" | .joinOf i n => s!"joinof {i} {n}" | .decrefOf i => s!"decrefof {i}"
  | .getDict m => s!"getdict {m}" | .initThread => "initthread" | .typeFromSpec n => s!"typefromspec {n}" | .typeFromModule m n => s!"typefrommodule {m} {n}"
  | .dictSet d n o => s!"dictset {d} {n} {o}" | .addType m o => s!"addtype {m} {o}" | .newStruct n => s!"newstruct {n}" | .float x => s!"float {x.bits}" | .add m n o => s!"add {m} {n} {o}" | .addInt m n v => s!"addint {m} {n} {v}"
  | .moduleDef n => s!"moduledef {n}"
def good (v : Nat) : Call → Int
  | .handle .alloc => 901 | .handle c => Thn.Diff.good c
  | .mallocBoot | .callable _ | .isTuple _ | .isDict _ | .isInt _ => 1 | .newThread _ => 800 | .call .. => 51 | .emptyTuple => 60 | .decodeFs _ => 61 | .newBytes _ => 62
  | .getDict _ => 70 | .float _ => 80 | .moduleDef _ => 81 | .typeFromSpec _ | .typeFromModule .. | .newStruct _ | .identOf _ | .asULL _ => v | _ => 0
def evil (v : Nat) : Call → Int
  | .handle c => Thn.Diff.evil c
  | .mustExit _ | .matches _ | .occurred => 1 | .interpFinalizing => 5 | .audit .. | .joinOf .. | .dictSet .. | .addType .. | .add .. | .addInt .. => -1 | .setName _ => 22 | .identOf _ => 50 | .asULL _ => v | _ => 0
def step (t : String) (m : M) : (Nat × Nat) × M :=
  let (e, tape) := match m.rest.rest.tape with | [] => ((if t.startsWith "joinof" then 2 else 0, 50, none), []) | e :: l => (e, l)
  let h := match e.2.2 with
    | some (0, v) => { m.h with ident := v }
    | some (1, v) => { m.h with os := v }
    | some (2, v) => { m.h with hasOs := v ≠ 0 }
    | some (3, v) => { m.h with state := v }
    | some (4, v) => { m.h with exiting := v ≠ 0 }
    | some (_, v) => { m.h with once := v ≠ 0 }
    | none => m.h
  ((e.1.toNat, e.2.1.toNat), { m with h := h, rest := ⟨m.rest.t, ⟨t :: m.rest.rest.log, tape⟩⟩ })
def world (flags : Nat) (encoding : String) (name : List Nat) (parsed : Option (Obj × Option Obj × Option Int)) : World R where
  int c m :=
    let ((b, v), m) := step (line c) m
    (match c with
      | .isHandle o => if o = 900 then 1 else 0
      | _ => if b = 2 then evil v c else good v c, m)
  start b m :=
    let ((e, v), m) := step s!"startthread {b.ts} {b.func} {b.args} {b.kwargs}" m
    ((if e = 2 then 11 else 0, v, (v + 1000) % 2 ^ 64), m)
  parse m := (parsed, (step "parse" m).2)
  getName m := let ((e, _), m) := step "getname" m; ((if e = 2 then 34 else 0, name), m)
  encode o enc err m := let ((e, _), m) := step s!"encode {o} {enc} {err}" m; (if e = 2 then none else some (700, name), m)
  flags _ := flags
  encoding _ := encoding

def unhex : List Char → List Nat
  | a :: b :: l => (digit a * 16 + digit b) :: unhex l
  | _ => []
where digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let nats (k : String) := do (← (← get k).getArr?).toList.mapM (·.getNat?)
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let c ← match p[2]! with | .null => pure none | c => do let c ← c.getArr?; pure (some (← c[0]!.getNat?, ← c[1]!.getNat?))
    pure (← p[0]!.getInt?, ← p[1]!.getInt?, c)
  let me ← (← get "me").getNat?
  let a ← (← get "a").getInt?
  let t ← nats "types"
  let m : M := ⟨← Thn.Diff.readH (← get "h"), ← nats "handles", ← nats "shutdown", ⟨⟨t[0]!, t[1]!, t[2]!, t[3]!, t[4]!, t[5]!⟩, ⟨[], tape⟩⟩⟩
  let parsed ← match ← get "parsed" with
    | .null => pure none
    | p => do
      let p ← p.getArr?
      let h ← match p[1]! with | .null => pure none | x => do pure (some (← x.getNat?))
      let d ← match p[2]! with | .null => pure none | x => do pure (some (← x.getInt?))
      pure (some (← p[0]!.getNat?, h, d))
  let W := world (← (← get "flags").getNat?) (← (← get "enc").getStr?) (unhex (← (← get "name").getStr?).toList) parsed
  let b ← nats "boot"
  let boot : Boot := ⟨b[0]!, b[1]!, b[2]!, b[3]!⟩
  let num (r : Int × M) : String × M := (toString r.1, r.2)
  let f ← (← get "f").getStr?
  let (r, m) ← (show Except String (String × M) from do match f with
    | "bootfree" => pure ("void", bootFree W boot me a m)
    | "run" => pure ("void", threadRun W boot me m)
    | "force" => pure (num (forceDone W m))
    | "start" => pure (num (handleStart W b[1]! b[2]! b[3]! a me m))
    | "dostart" => pure (num (doStart W b[1]! b[2]! b[3]! a me m))
    | "startnew" => do pure (num (startNew W 9 (← nats "fargs") me m))
    | "joinable" => pure (num (startJoinable W 9 me m))
    | "make" => pure (num (makeHandle W 9 b[1]! me m))
    | "getname" => pure (num (getName W m))
    | "setname" => pure (num (setName W b[1]! m))
    | "shutdown" => match shutdown W (tape.length + 20) 9 m with | some r => pure (num r) | none => throw "fuel"
    | "exec" => pure (num (exec W 9 m))
    | "clear" => pure (num (clear W 9 m))
    | "free" => pure ("void", free W 9 m)
    | "init" => pure (num (init W m))
    | f => throw s!"no function {f}")
  let t := m.rest.t
  let types := if f ∈ ["exec", "clear", "free"] then [t.excepthook, t.lock, t.rlock, t.local_, t.localDummy, t.threadHandle] else []
  pure (Json.mkObj [("ok", toJson ([r, Thn.Diff.showH m.h, Thn.Diff.showL m.handles, Thn.Diff.showL m.shutdown, Thn.Diff.showL types] ++ m.rest.rest.log.reverse))])

end PyLean.CoreLibs.Tst.Diff
