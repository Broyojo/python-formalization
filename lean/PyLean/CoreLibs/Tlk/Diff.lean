import PyLean.DiffCore
import PyLean.CoreLibs.Tlk.Model
import PyLean.CoreLibs.Thr.Diff

/-! The cases of difftest/corelibs_tlk.py: one call of a function for a lock object. -/

namespace PyLean.CoreLibs.Tlk.Diff
open Lean PyLean.Diff
open Thr (LockStatus)

structure R where
  log : List String
  waits : List (Int × Bool × List Nat)
  makes : List Int
  exc : String
abbrev M := Mem R
inductive Obj where | inl (o : Thr.Diff.Obj) | inr (r : Option (Int × Nat)) | made (t : String)
def at' (m : M) : String := s!"{m.bits} {m.thread} {m.level}"
def tell (t : String) (m : M) : M := { m with rest := { m.rest with log := t :: m.rest.log } }
def told (t : String) (s : R) : R := { s with log := t :: s.log }
def err (t : String) (m : M) : M := { m with rest := { m.rest with exc := t } }
def put (l : List Nat) (m : M) : M := { m with bits := l.getD 0 0, thread := l.getD 1 0, level := l.getD 2 0 }
def popMake (s : R) : Int × R := match s.makes with | [] => (1, s) | a :: l => (a, { s with makes := l })
def make (what : String) (v : String) (m : M) : Option Obj × M :=
  let (n, s) := popMake m.rest
  let m := tell s!"make {what}" { m with rest := s }
  if n = 0 then (none, err "MemoryError: told" m) else (some (.made v), m)
/-- An object is a str, an int or a tuple that is made, by its repr(), or a timeout of Thr, or the answer of PyArg_Parse(). -/
def world (ident next : Nat) : World Obj Unit Unit R where
  ident := ident
  fromSeconds o round m :=
    let m := tell s!"fromseconds {round} {at' m}" m
    match o with
    | .inl o =>
      let r := (Thr.Diff.world 0 (0, [])).fromSeconds (.inl o) round ⟨[], [], 0, "NULL"⟩
      (r.1, if r.1.isNone then err r.2.exc m else m)
    | _ => (none, m)
  raise c t m := err s!"{c}: {t}" m
  failed m := m.rest.exc ≠ "NULL"
  lockTimed t f m :=
    let a := tell s!"locktimed {t} {f} {at' m}" m
    match m.rest.waits with
    | [] => (.acquired, { a with bits := m.bits ||| 1 })
    | (n, e, l) :: w =>
      let a := put l { a with rest := { a.rest with waits := w } }
      let a := if n = 2 ∨ (n = 0 ∧ e) then err "MemoryError: told" a else a
      (if n = 0 then .failure else if n = 1 then .acquired else .intr, a)
  lock m :=
    let a := tell s!"lock {at' m}" m
    match m.rest.waits with
    | [] => { a with bits := m.bits ||| 1 }
    | (_, _, l) :: w => put l { a with rest := { a.rest with waits := w } }
  tryUnlock m := let a := tell s!"tryunlock {at' m}" m; if m.bits % 2 = 0 then (-1, a) else (0, { a with bits := next })
  unlock m := { tell s!"unlock {at' m}" m with bits := next }
  str := make "str"
  int n := make "int" (toString n)
  pair n t := make "pair" s!"({n}, {t})"
  parse o m := match o with | .inr (some r) => (some r, m) | _ => (none, err "parse" m)
  alloc _ s := let (n, s) := popMake (told "alloc 0" s); if n = 0 then (none, { s with exc := "MemoryError: told" }) else (some (), s)
  untrack _ s := told "untrack" s
  clearWeakrefs _ s := told "clearweakrefs" s
  typeOf _ _ := ()
  free _ _ s := told "free" s
  decref _ s := told "decref type" s

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let nats (j : Json) := do (← j.getArr?).toList.mapM fun x => do pure (← x.getStr?).toNat!
  let waits ← (← (← get "waits").getArr?).toList.mapM fun p => do let p ← p.getArr?; pure (← p[0]!.getInt?, decide ((← p[1]!.getInt?) ≠ 0), ← nats p[2]!)
  let makes ← (← (← get "makes").getArr?).toList.mapM fun p => p.getInt?
  let ident := (← (← get "ident").getStr?).toNat!
  let W := world ident (← (← get "next").getInt?).toNat
  let m := put (← nats (← get "m")) ⟨0, 0, 0, ⟨[], waits, makes, "NULL"⟩⟩
  let name ← (← get "name").getStr?
  let b ← (← get "blocking").getInt?
  let timeout : Option Obj ← match ← get "timeout" with
    | .null => pure none
    | o => do
      let o ← o.getArr?
      match ← o[0]!.getStr? with
      | "int" => pure (some (.inl (.int ((← o[1]!.getStr?).toInt!))))
      | "float" => pure (some (.inl (.float ((← o[1]!.getInt?) % 2 ^ 64).toNat)))
      | "ns" => pure (some (.inl (.ns (← o[1]!.getInt?))))
      | _ => pure (some (.inl .other))
  let st : Obj ← match ← get "parsed" with
    | .null => pure (.inr none)
    | o => do let o ← o.getArr?; pure (.inr (some ((← o[0]!.getStr?).toInt!, (← o[1]!.getStr?).toNat!)))
  let p := 0xfeed
  let bool (b : Bool) := if b then "True" else "False"
  let obool (r : Option Bool × M) : String × M := (match r.1 with | none => "NULL" | some b => bool b, r.2)
  let none' (r : Bool × M) : String × M := (if r.1 then "None" else "NULL", r.2)
  let val (r : Option Obj × M) : String × M := (match r.1 with | some (.made t) => t | _ => "NULL", r.2)
  let f ← (← get "f").getStr?
  let (r, m) ← (show Except String (String × M) from match f with
    | "time" => let r := parseTimeout W timeout b m; pure (match r.1 with | none => "NULL" | some t => toString t, r.2)
    | "acquire" => pure (obool (lockAcquire W b timeout m))
    | "acquire_lock" => pure (obool (lockAcquireLock W b timeout m))
    | "release" => pure (none' (lockRelease W m))
    | "release_lock" => pure (none' (lockReleaseLock W m))
    | "enter" => pure (obool (lockEnter W m))
    | "exit" => pure (none' (lockExit W st st st m))
    | "locked" => pure (bool (lockLocked m), m)
    | "locked_lock" => pure (bool (lockLockedLock m), m)
    | "repr" => pure (val (lockRepr W p name m))
    | "atfork" => pure (none' (lockAtFork m))
    | "dealloc" => pure ("None", { m with rest := lockDealloc W () m.rest })
    | "new" => let r := lockNew W () m.rest; pure (match r.1 with | none => "NULL" | some (_, b) => s!"({b},)", { m with rest := r.2 })
    | "rlocked'" => pure (bool (rlockLocked' m), m)
    | "rdealloc" => pure ("None", { m with rest := rlockDealloc W () m.rest })
    | "racquire" => pure (obool (rlockAcquire W b timeout m))
    | "renter" => pure (obool (rlockEnter W m))
    | "rrelease" => pure (none' (rlockRelease W m))
    | "rexit" => pure (none' (rlockExit W st st st m))
    | "rlocked" => pure (bool (rlockLocked m), m)
    | "restore" => pure (none' (acquireRestore W st m))
    | "save" => pure (val (releaseSave W m))
    | "count" => pure (val (recursionCount W m))
    | "owned" => pure (bool (isOwned W m), m)
    | "rrepr" => pure (val (rlockRepr W p name m))
    | "ratfork" => pure (none' (rlockAtFork m))
    | "rnew" => let r := rlockNew W () m.rest; pure (match r.1 with | none => "NULL" | some (_, b, t, l) => s!"({b}, {t}, {l})", { m with rest := r.2 })
    | _ => throw s!"no function {f}")
  pure (Json.mkObj [("ok", toJson ([r, m.rest.exc, if (f = "dealloc" ∨ f = "rdealloc") then "" else at' m] ++ m.rest.log.reverse))])

end PyLean.CoreLibs.Tlk.Diff
