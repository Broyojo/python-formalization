import PyLean.DiffCore
import PyLean.CoreLibs.Thn.Model

/-! The cases of difftest/corelibs_thn.py: one call of a function of a thread handle. -/

namespace PyLean.CoreLibs.Thn.Diff
open Lean PyLean.Diff

structure R where
  log : List String
  tape : List (Int × Int × Option (Nat × Nat))
abbrev M := Mem R
def line : Call → String
  | .lock => "lock" | .unlock => "unlock" | .headLock => "headlock" | .headUnlock => "headunlock"
  | .calloc => "calloc" | .noMemory => "nomemory" | .rawFree => "rawfree"
  | .detachThread n => s!"detachthread {n}" | .joinThread n => s!"jointhread {n}"
  | .print s => s!"print {s}" | .raise c t => s!"raise {c} {t}"
  | .myIdent => "myident" | .finalizing => "finalizing" | .notify => "notify"
  | .waitTimed n d => s!"waittimed {n} {d}" | .deadlineInit n => s!"deadlineinit {n}" | .deadlineGet n => s!"deadlineget {n}"
  | .pendingCalls => "pendingcalls" | .once => "once" | .detach => "detach" | .attach => "attach"
  | .alloc => "alloc" | .untrack => "untrack" | .tpFree => "tpfree" | .decrefType => "decreftype"
  | .format s n => s!"format {s} {n}" | .ofNat n => s!"ofnat {n}"
def good : Call → Int
  | .calloc | .alloc | .waitTimed .. => 1 | .myIdent => 50 | .deadlineInit _ => 8 | .deadlineGet _ => 3 | .format .. | .ofNat _ => 9 | _ => 0
def evil : Call → Int
  | .myIdent => 5 | .detachThread _ | .joinThread _ | .finalizing | .once => 1 | .pendingCalls => -1 | _ => 0
def step (t : String) (m : M) : (Int × Int) × M :=
  let (e, tape) := match m.rest.tape with | [] => ((0, 0, none), []) | e :: l => (e, l)
  let h := match e.2.2 with
    | some (0, v) => { m.h with ident := v }
    | some (1, v) => { m.h with os := v }
    | some (2, v) => { m.h with hasOs := v ≠ 0 }
    | some (3, v) => { m.h with state := v }
    | some (4, v) => { m.h with exiting := v ≠ 0 }
    | some (_, v) => { m.h with once := v ≠ 0 }
    | none => m.h
  ((e.1, e.2.1), { m with h := h, rest := ⟨t :: m.rest.log, tape⟩ })
def world : World R where
  int c m :=
    let ((b, v), m) := step (line c) m
    (match c with
      | .deadlineGet _ => if b ≠ 0 then v else good c
      | .waitTimed .. => if b ≠ 0 then 0 else good c
      | _ => if b = 2 then evil c else good c, m)
  seconds o m :=
    let ((b, v), m) := step s!"seconds {o}" m
    (if b = 2 then (-1, v) else (0, o), m)

def showH (h : Handle) : String := s!"[{h.ident},{h.os},{h.hasOs.toNat},{h.state},{h.mutex},{h.exiting.toNat},{h.once.toNat},{h.refs}]"
def showL (l : List Nat) : String := "[" ++ ",".intercalate (l.map toString) ++ "]"
def readH (j : Json) : Except String Handle := do
  let a ← (← j.getArr?).toList.mapM (·.getNat?)
  match a with
  | [i, o, h, s, m, e, c, r] => pure ⟨i, o, h ≠ 0, s, m, e ≠ 0, c ≠ 0, r⟩
  | _ => throw "no handle"
def res : Res → String | .null => "NULL" | .none => "None" | .true => "True" | .false => "False"

def handler : Handler := fun fn j => if fn ≠ "run" then none else some do
  let get (k : String) := j.getObjVal? k
  let nats (k : String) := do (← (← get k).getArr?).toList.mapM (·.getNat?)
  let opt (j : Json) : Except String (Option Int) := match j with | .null => pure none | j => do pure (some (← j.getInt?))
  let tape ← (← (← get "tape").getArr?).toList.mapM fun p => do
    let p ← p.getArr?
    let c ← match p[2]! with | .null => pure none | c => do let c ← c.getArr?; pure (some (← c[0]!.getNat?, ← c[1]!.getNat?))
    pure (← p[0]!.getInt?, ← p[1]!.getInt?, c)
  let me ← (← get "me").getNat?
  let a ← (← get "a").getInt?
  let m : M := ⟨← readH (← get "h"), ← nats "handles", ← nats "shutdown", ⟨[], tape⟩⟩
  let n := tape.length + 2
  let W := world
  let num (r : Int × M) : String × M := (toString r.1, r.2)
  let end_ (r : List String) (m : M) := Json.mkObj [("ok", toJson (r ++ [showL m.handles, showL m.shutdown] ++ m.rest.log.reverse))]
  let f ← (← get "f").getStr?
  if f = "fork" then
    let hs ← (← (← get "fork").getArr?).toList.mapM readH
    let (hs, m) := afterFork W (m.handles.zip hs) m
    return end_ ["[" ++ ",".intercalate (hs.map showH) ++ "]"] m
  let fuel {α : Type} (r : Option α) : Except String α := match r with | some r => pure r | none => throw "fuel"
  let (r, m) ← (show Except String (String × M) from do match f with
    | "getstate" => let r := getState W m; pure (toString r.1, r.2)
    | "setstate" => pure ("void", setState W a.toNat m)
    | "getident" => let r := getIdent W m; pure (toString r.1, r.2)
    | "getos" => let r := getOs W m; pure (match r.1 with | some n => toString n | none => "no", r.2)
    | "add" => pure ("void", addShutdown W me m)
    | "clear" => pure ("void", clearShutdown W m)
    | "remove" => pure ("void", removeShutdown W me m)
    | "new" => let r := new W me m; pure (if r.1 then "True" else "False", r.2)
    | "incref" => pure ("void", incref m)
    | "detach" => pure (num (detachThread W m))
    | "decref" => pure ("void", decref W me m)
    | "jointhread" => pure (num (joinThread W m))
    | "started" => pure (num (checkStarted W m))
    | "join" => pure (num (← fuel (join W n a m)))
    | "setdoneonce" => pure (num (setDoneOnce W m))
    | "setdone" => pure (num (setDone W m))
    | "objnew" => pure (num (objNew W me m))
    | "objdealloc" => pure ("void", objDealloc W me m)
    | "objrepr" => pure (num (objRepr W m))
    | "objident" => pure (num (objIdent W m))
    | "objjoin" =>
      let args ← (← (← get "args").getArr?).toList.mapM opt
      -- an object is a number here, and a time of it is given by the test
      let W : World R := { W with seconds := fun o m => let ((b, v), m) := step s!"seconds {if o = 0 then (-1 : Int) else o - 1}" m; (if b = 2 then (-1, v) else (0, (o : Int) - 1), m) }
      let (r, m) ← fuel (objJoin W n (args.map fun o => o.map fun i => (i + 1).toNat) m); pure (res r, m)
    | "objisdone" => let (r, m) := objIsDone W m; pure (res r, m)
    | "objsetdone" => let (r, m) := objSetDone W m; pure (res r, m)
    | f => throw s!"no function {f}")
  pure (end_ [r, showH m.h] m)

end PyLean.CoreLibs.Thn.Diff
