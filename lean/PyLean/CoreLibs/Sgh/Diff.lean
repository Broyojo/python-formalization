import PyLean.DiffCore
import PyLean.CoreLibs.Sgh.Model

/-! The cases of difftest/corelibs_sgh.py: one call of a function for the handlers of signals, for a wait or for the module. -/

namespace PyLean.CoreLibs.Sgh.Diff
open Lean PyLean.Diff

structure Item where
  bad : Bool := false
  v : Nat := 0
  errno : Int := 0
  x : List Int := []
  kind : Nat := 0
  i : Nat := 0
  new : Int := 0
  here : Bool := false
structure R where
  log : List String := []
  i : Nat := 0
def act : Act → Nat | .dfl => 0 | .ign => 1 | .handler => 2
def line : Call → String
  | .canHandle => "canhandle" | .mainInterp => "maininterp" | .raise c t => s!"raise {c} {t}" | .fromErrno e => s!"fromerrno {e}" | .unraisable t => s!"unraisable {t}" | .getRaised => "getraised" | .setRaised o => s!"setraised {o}" | .occurred => "occurred" | .warn t => s!"warn {t}"
  | .callable o => s!"callable {o}" | .incref o => s!"incref {o}" | .decref o => s!"decref {o}" | .long n => s!"long {n}" | .uid n => s!"uid {n}" | .voidPtr n => s!"voidptr {n}"
  | .setsig n a => s!"setsig {n} {act a}" | .getsig n => s!"getsig {n}" | .frame => "frame" | .frameObject f => s!"frameobject {f}" | .args i o => s!"args {i} {o}" | .call f a => s!"call {f} {a}"
  | .received => "received" | .write fd b => s!"write {fd} {b} 1" | .pending e => s!"pending {e}" | .asInt o => s!"asint {o}" | .fstat fd => s!"fstat {fd}" | .blocking fd => s!"blocking {fd}"
  | .breaker => "breaker" | .unsetGC => "unsetgc" | .runGC => "rungc" | .raiseAsync => "raiseasync" | .remote => "remote"
  | .import n => s!"import {n}" | .moduleState m => s!"modulestate {m}" | .intConst m n v => s!"intconst {m} {n} {v}" | .dict m => s!"dict {m}" | .setItem d n o => s!"setitem {d} {n} {o}" | .getItem d n => s!"getitem {d} {n}"
  | .newException n => s!"newexception {n}" | .newStructType n => s!"newstructtype {n}" | .addType m t => s!"addtype {m} {t}" | .defInit n => s!"definit {n}" | .structNew t => s!"structnew {t}" | .slot o i v => s!"slot {o} {i} {v}"
  | .detach => "detach" | .attach => "attach" | .sigwaitinfo k => s!"sigwaitinfo {k}" | .sigtimedwait k a b => s!"sigtimedwait {k} {a} {b}" | .fromSeconds o r => s!"fromseconds {o} {r}" | .deadlineInit t => s!"deadlineinit {t}" | .deadlineGet t => s!"deadlineget {t}" | .asTimespec t => s!"astimespec {t}"
  | .emptyset => "emptyset" | .addSig n => s!"addsig {n}" | .iter o => s!"iter {o}" | .next o => s!"next {o}" | .asLong o => s!"aslong {o}"
def change (e : Item) (m : M R) : M R :=
  let o := e.new.toNat
  match e.kind with
  | 1 => m.trip e.i e.new | 2 => setHandler e.i o m | 3 => { m with isTripped := e.new } | 4 => { m with fd := e.new } | 5 => { m with warn := e.new }
  | 6 => { m with dfl := o } | 7 => { m with ign := o } | 8 => { m with timer := o } | 9 => { m with info := o } | _ => m
def world (tape : List (Nat × Item)) : World R where
  int o := match o with | 2 => some 0 | 3 => some 1 | 4 | 5 => some (2 ^ 70) | _ => none
  ask c m :=
    let e := (tape.lookup m.rest.i).getD {}
    let x (i : Nat) := e.x.getD i 0
    let good : Int := 10 + e.v % 80
    let less : Int := if e.bad then -1 else 0
    let r : Int := match c with
      | .long _ | .uid _ | .voidPtr _ | .args .. | .call .. | .import _ | .dict _ | .getItem .. | .newException _ | .newStructType _ | .structNew _ | .defInit _ | .iter _ | .frameObject _ => if e.bad then 0 else good
      | .setsig .. | .fstat _ | .intConst .. | .setItem .. | .addType .. | .raiseAsync | .warn _ | .fromSeconds .. | .asTimespec _ | .emptyset | .addSig _ => less
      | .canHandle | .mainInterp => if e.bad then 0 else 1
      | .occurred => if e.bad then 1 else 0
      | .callable _ => if e.bad then 0 else ((e.v + 1) % 2 : Nat)
      | .getRaised => if e.v % 2 = 1 then good else 0
      | .frame => if e.v % 4 ≠ 0 then good else 0
      | .next _ => if e.here && !e.bad then good else 0
      | .getsig _ => (e.v % 4 : Nat)
      | .write .. => if e.bad then -1 else 1
      | .asInt _ | .sigwaitinfo _ | .sigtimedwait .. => if e.bad then -1 else x 0
      | .blocking _ => if e.bad then -1 else if e.v % 4 = 1 then 1 else 0
      | _ => 0
    let m := change e { m with errno := e.errno, rest := ⟨line c :: m.rest.log, m.rest.i + 1⟩ }
    (⟨r, match c with | .breaker => x 0 % 2 ^ 32 | .sigtimedwait .. | .sigwaitinfo _ => (x 0 + 2 ^ 31) % 2 ^ 32 - 2 ^ 31 | _ => x 0, x 1, x 2, x 3, x 4, x 5⟩, m)

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let ints (j : Json) : Except String (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)
  let list (k : String) := do pure (← (← j.getObjVal? k).getArr?).toList
  let tape ← (← list "tape").mapM fun t => do
    let t ← t.getArr?
    let w ← ints t[5]!
    pure ((← t[0]!.getInt?).toNat, ({ bad := (← t[1]!.getInt?) != (0 : Int), v := (← t[2]!.getInt?).toNat, errno := ← t[3]!.getInt?, x := ← ints t[4]!, kind := (w.getD 0 0).toNat, i := (w.getD 1 0).toNat, new := w.getD 2 0, here := true } : Item))
  let W := world tape
  let hs ← (← list "hs").foldlM (fun (l : List H) h => do let h ← ints h; pure (l.set (h.getD 0 0).toNat ⟨h.getD 1 0, (h.getD 2 0).toNat⟩)) (List.replicate 65 ⟨0, 2⟩)
  let g ← ints (← j.getObjVal? "fields")
  let g (i : Nat) := g.getD i 0
  let o (i : Nat) := (g i).toNat
  let m : M R := ⟨hs, g 0, g 1, g 2, o 3, o 4, o 5, o 6, o 7, o 8, g 9, {}⟩
  let si ← ints (← j.getObjVal? "si")
  let si := (⟨0, si.getD 0 0, si.getD 1 0, si.getD 2 0, si.getD 3 0, si.getD 4 0, si.getD 5 0⟩ : Ans).info
  let n ← int "n"; let w ← int "m"; let a := (← int "o").toNat; let b := (← int "p").toNat; let k := (← int "k").toNat
  let ob (r : Obj × M R) : Except String (String × M R) := pure (toString r.1, r.2)
  let it (r : Int × M R) : Except String (String × M R) := pure (toString r.1, r.2)
  let un (r : M R) : Except String (String × M R) := pure ("void", r)
  let fuel := 100
  let (r, m) ← (match ← (← j.getObjVal? "f").getStr? with
    | "get" => ob (getHandler n.toNat m, m) | "set" => un (setHandler n.toNat a m) | "compare" => it (if compareHandler W a b then 1 else 0, m)
    | "report" => it (reportWrite W n m) | "trip" => un (tripSignal W n.toNat m) | "handler" => un (signalHandler W n.toNat m)
    | "signal" => ob (signal W 9 n a m) | "getsignal" => ob (getsignal W n m) | "wakeup" => ob (setWakeupFd W a w m) | "capiwakeup" => it (capiSetWakeupFd n m)
    | "checksignals" => it (checkSignals W m) | "checktstate" => it (checkTstate W m) | "checkprivate" => it (checkPrivate W m)
    | "interruptex" => it (setInterruptEx W n m) | "interrupt" => un (setInterrupt W m) | "occurred" => it (interruptOccurred W m) | "capioccurred" => it (capiInterruptOccurred W m)
    | "clearpending" => un (clearPending m) | "afterfork" => un (afterFork m) | "ismain" => it (isMainThread W m)
    | "install" => it (installHandlers W m) | "restore" => un (restoreSignals W m) | "init" => it (init W w m) | "fini" => un (fini W m)
    | "constants" => it (addConstants W 9 constants m) | "getset" => it (getSetHandlers W a m) | "exec" => it (exec W 9 m) | "clear" => it (clear W 9 m) | "free" => un (free W 9 m) | "initmodule" => ob (initModule W m)
    | "fill" => ob (fill W si m)
    | "waitinfo" => match sigwaitinfo W fuel 9 k m with | some r => ob r | none => throw "fuel"
    | "timedwait" => match sigtimedwait W fuel 9 k a m with | some r => ob r | none => throw "fuel"
    | "converter" => match sigsetConverter W fuel a m with | some (some r, m) => ob (r, m) | some (none, m) => pure ("no", m) | none => throw "fuel"
    | f => throw s!"no function {f}" : Except String (String × M R))
  let shown := (m.hs.zipIdx.filter fun (h, _) => h ≠ ⟨0, 2⟩).map fun (h, i) => s!"{i}:{h.tripped}:{h.func}"
  let fields := " ".intercalate ([m.isTripped, m.fd, m.warn, (m.dfl : Int), m.ign, m.mdfl, m.mign, m.timer, m.info, m.errno].map toString)
  pure (Json.mkObj [("ok", toJson (r :: " ".intercalate shown :: fields :: m.rest.log.reverse))])

end PyLean.CoreLibs.Sgh.Diff
