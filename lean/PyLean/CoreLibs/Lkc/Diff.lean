import PyLean.DiffCore
import PyLean.CoreLibs.Lkc.Model

/-! The cases of difftest/corelibs_lkc.py: one call of a function of Python/lock.c, with what the other threads do at each step. -/

namespace PyLean.CoreLibs.Lkc.Diff
open Lean PyLean.Diff

structure R where
  log : List String := []
  i : Nat := 0
def line : Call → String
  | .load => "load" | .cas e n => s!"cas {e} {n}" | .store n => s!"store {n}" | .exchange n => s!"exchange {n}" | .subReader => "add -4" | .loadThread => "loadthread" | .storeThread n => s!"storethread {n}" | .fenceRelease => "fencerelease" | .fenceAcquire => "fenceacquire"
  | .yield => "yield" | .clock => "clock" | .deadlineGet t => s!"deadlineget {t}" | .finalizing => "finalizing" | .raise c t => s!"raise {c} {t}" | .fatal t => s!"fatal {t}" | .pendingCalls => "pendingcalls"
  | .park e t f d => s!"park {e} {t} {match f with | some f => toString f | none => "no"} {if d then 1 else 0}" | .unpark => "unpark" | .handed b => s!"handed {match b with | some true => "1" | some false => "0" | none => "no"}" | .unparkAll => "unparkall"
  | .semaInit => "semainit" | .semaWait n => s!"semawait {n}" | .semaWakeup w => s!"semawakeup {w}" | .semaDestroy => "semadestroy"
  | .ident => "ident" | .mutexLock => "mutexlock" | .mutexUnlock => "mutexunlock" | .once a => s!"once {a}"
def bits (n : Nat) : Bits := ⟨n % 2 = 1, n / 2 % 2 = 1⟩
def rw (n : Nat) : RW := ⟨n % 2 = 1, n / 2 % 2 = 1, n / 4⟩
def raw (n : Nat) : Raw := ⟨n % 2 = 1, n / 2⟩
def change (kind v : Nat) (m : M R) : M R :=
  match kind with
  | 1 => { m with bits := bits v } | 2 => { m with byte := v } | 3 => { m with rw := rw v } | 4 => { m with raw := raw v } | 5 => { m with thread := v } | 6 => { m with level := v } | 7 => { m with seq := v } | _ => m
/-- shown: at the exchange that puts the waiter 9 into the list its field next is told too. -/
def world (tape : List (Nat × List Int)) (shown : Bool) : World R where
  ask c m :=
    let e := (tape.lookup m.rest.i).getD []
    let x (i : Nat) := e.getD i 0
    let r : Int := match c with | .clock | .deadlineGet _ | .ident => x 1 | _ => x 0
    let more := match c with | .cas _ n => if shown && n / 2 == 9 then s!" next {m.nexts.getD 9 0}" else "" | _ => ""
    (⟨r, x 2, x 3⟩, change (x 4).toNat (x 5).toNat { m with rest := ⟨(line c ++ more) :: m.rest.log, m.rest.i + 1⟩ })

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let ints (j : Json) : Except String (List Int) := do (← j.getArr?).toList.mapM (·.getInt?)
  let int (k : String) := do (← j.getObjVal? k).getInt?
  let tape ← (← (← j.getObjVal? "tape").getArr?).toList.mapM fun t => do
    let t ← ints t
    pure ((t.getD 0 0).toNat, t.drop 1)
  let W := world tape ((← (← j.getObjVal? "f").getStr?) = "rawlock")
  let s ← ints (← j.getObjVal? "s")
  let s (i : Nat) := (s.getD i 0).toNat
  let m : M R := ⟨bits (s 0), s 1, rw (s 2), raw (s 3), (← ints (← j.getObjVal? "nexts")).map Int.toNat, s 4, s 5, s 6, {}⟩
  let n ← int "n"; let t ← int "t"; let f := (← int "flags").toNat
  let flags : Flags := ⟨f % 2 = 1, f / 2 % 2 = 1, f / 4 % 2 = 1, f / 8 % 2 = 1⟩
  let it (r : Int × M R) : Except String (String × M R) := pure (toString r.1, r.2)
  let un (r : M R) : Except String (String × M R) := pure ("void", r)
  let dead (r : Option Unit × M R) : Except String (String × M R) := pure (if r.1.isSome then "void" else "fatal", r.2)
  let get {α : Type} (o : Option α) (k : α → Except String (String × M R)) : Except String (String × M R) := match o with | some a => k a | none => throw "fuel"
  let fuel := 400
  let (r, m) ← (match ← (← j.getObjVal? "f").getStr? with
    | "yield" => un (yield W m) | "locktimed" => get (lockTimed W fuel t flags m) it | "tryunlock" => get (tryUnlock W fuel m) it
    | "lock" => get (lock W fuel m) un | "unlock" => get (unlock W fuel m) dead | "islocked" => it (isLocked m, m)
    | "unpark" => (let (h, m) := mutexUnpark W (if f % 2 = 1 then some t else none) n m; pure (match h with | some true => "1" | some false => "0" | none => "no", m))
    | "rawlock" => get (rawLock W fuel 9 m) un | "rawunlock" => get (rawUnlock W fuel m) dead
    | "isset" => it (eventIsSet W m) | "notify" => un (eventNotify W m) | "wait" => get (eventWait W fuel m) un | "waittimed" => get (eventWaitTimed W fuel t flags.detach m) it
    | "unlockonce" => (let r := unlockOnce W n m; pure (match r.1 with | some r => toString r | none => "fatal", r.2))
    | "once" => get (onceSlow W fuel n m) fun r => pure (match r.1 with | some r => toString r | none => "fatal", r.2)
    | "ownedby" => it (ownedBy W n.toNat m) | "recislocked" => it (recIsLocked W m) | "reclock" => un (recLock W m) | "reclocktimed" => get (recLockTimed W fuel t flags m) it
    | "rectryunlock" => it (recTryUnlock W m) | "recunlock" => dead (recUnlock W m) | "recatfork" => un (recAtFork W n m)
    | "setparked" => (let r := setParkedAndWait W (rw n.toNat) m; pure (toString r.1.word, r.2)) | "readercount" => pure (toString (readerCount n.toNat), m)
    | "rlock" => get (rlock W fuel m) un | "runlock" => un (runlock W m) | "wlock" => get (wlock W fuel m) un | "wunlock" => un (wunlock W m)
    | "seqlock" => get (seqLock W fuel m) un | "seqabandon" => un (seqAbandon W m) | "sequnlock" => un (seqUnlock W m) | "seqbegin" => get (seqBegin W fuel m) fun r => pure (toString r.1, r.2)
    | "seqend" => it (seqEnd W n.toNat m) | "seqafterfork" => it (seqAfterFork m)
    | f => throw s!"no function {f}" : Except String (String × M R))
  let fields := " ".intercalate ([m.bits.word, m.byte, m.rw.word, m.raw.word, m.thread, m.level, m.seq].map toString)
  pure (Json.mkObj [("ok", toJson (r :: fields :: m.rest.log.reverse))])

end PyLean.CoreLibs.Lkc.Diff
