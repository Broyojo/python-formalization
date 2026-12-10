import PyLean.DiffCore
import PyLean.ImportSys.Locks

/-!
Differential-testing handlers for `ImportSys/Locks.lean`: `locks` runs a script of module-lock
operations (`difftest/importsys_diff.py`, `lk_op`), `wvd` one of `_WeakValueDictionary`
operations (`run_wvd`).
-/

namespace PyLean.ImportSys.Locks

open Lean PyLean.Diff PyLean.ImportSys

inductive LOp where
  | new (n : String) | get (n : String) | drop (h : Nat)
  | acq (h : Nat) | rel (h : Nat) | locked (h : Nat) | repr (h : Nat) | hd (h : Nat)
  | own (h t c : Nat) | wake (h : Nat) (b : Bool) (w : Nat)
  | blk (t : Nat) (hs : List Nat) | dropl (t : Nat) | iter (b : Bool) | pend (t : Nat)
  | llm (n : String) | mgr (n : String) (body : List LOp)
  | dnew (n : String) | dacq (d : Nat) | drel (d : Nat) | drepr (d : Nat) | dset (d : Nat) (n : Int)
  | ilce | ilcx
  deriving Inhabited

partial def parseOp (j : Json) : Except String LOp := do
  let a ← j.getArr?
  let s i := (a.getD i .null).getStr?
  let n i := (a.getD i .null).getNat?
  let b i := (a.getD i .null).getBool?
  match ← s 0 with
  | "new" => return .new (← s 1)
  | "get" => return .get (← s 1)
  | "drop" => return .drop (← n 1)
  | "acq" => return .acq (← n 1)
  | "rel" => return .rel (← n 1)
  | "locked" => return .locked (← n 1)
  | "repr" => return .repr (← n 1)
  | "hd" => return .hd (← n 1)
  | "own" => return .own (← n 1) (← n 2) (← n 3)
  | "wake" => return .wake (← n 1) (← b 2) (← n 3)
  | "blk" => return .blk (← n 1) (← (← (a.getD 2 .null).getArr?).toList.mapM (·.getNat?))
  | "dropl" => return .dropl (← n 1)
  | "iter" => return .iter (← b 1)
  | "pend" => return .pend (← n 1)
  | "llm" => return .llm (← s 1)
  | "mgr" => return .mgr (← s 1) (← (← (a.getD 2 .null).getArr?).toList.mapM parseOp)
  | "dnew" => return .dnew (← s 1)
  | "dacq" => return .dacq (← n 1)
  | "drel" => return .drel (← n 1)
  | "drepr" => return .drepr (← n 1)
  | "dset" => return .dset (← n 1) (← (a.getD 2 .null).getInt?)
  | "ilce" => return .ilce
  | "ilcx" => return .ilcx
  | o => throw s!"bad lock op {o}"

def excJ (e : Exc) : Json := Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
def okJ (v : Json) : Json := Json.mkObj [("ok", v)]

def resJ {α : Type} (enc : α → Json) : Except Exc α → Json
  | .ok v => okJ (enc v)
  | .error e => excJ e

def heldAt (s : LS) (h : Nat) : Nat := (s.cHeld.getD h none).getD 0

def encOwner : Option Nat → Json
  | none => .null
  | some n => toJson n

def snapshot (s : LS) : Json :=
  let held := s.cHeld.map fun
    | none => Json.null
    | some L =>
      let l := s.lock L
      Json.arr #[toJson L, toJson l.name, encOwner l.owner, toJson l.count, toJson l.waiters,
        toJson l.wakeup]
  let ml := s.modLocks.map fun p =>
    Json.arr #[toJson p.1, if (s.lock p.2).alive then toJson p.2 else .null]
  let bo := s.blocking.data.map fun p =>
    Json.arr #[toJson p.1, if s.listAlive p.2 then toJson (s.list p.2).items else .null]
  Json.mkObj [("held", Json.arr held.toArray), ("ml", Json.arr ml.toArray),
    ("bo", Json.arr bo.toArray), ("pend", toJson s.blocking.pending),
    ("iter", toJson s.blocking.iterating), ("imp", toJson (s.implock != 0)),
    ("dummies", toJson (s.cDummies.map (·.count)))]

/-- Whether slot `h` holds a live reference (the difftest skips an op on any other slot). -/
def slotOk (s : LS) (h : Nat) : Bool := (s.cHeld.getD h none).isSome

def slotOp : LOp → Option Nat
  | .acq h | .rel h | .locked h | .repr h | .hd h | .own h .. | .wake h .. | .drop h => some h
  | _ => none

mutual
partial def runOp (o : LOp) : LM Json := do
  let s ← getS
  match slotOp o with
  | some h => if !slotOk s h then return okJ (toJson "skip") else runOp' o
  | none =>
    match o with
    | .dacq d | .drel d | .drepr d | .dset d _ =>
      if d ≥ s.cDummies.length then return okJ (toJson "skip") else runOp' o
    | _ => runOp' o

partial def runOp' : LOp → LM Json
  | .new n => do
    let L ← lockNew n
    modifyS fun s => { s with cHeld := s.cHeld ++ [some L] }
    pure (okJ .null)
  | .get n => do
    match ← tryL (getModuleLock n) with
    | .ok L =>
      modifyS fun s => { s with cHeld := s.cHeld ++ [some L] }
      pure (okJ (toJson L))
    | .error e => pure (excJ e)
  | .drop h => do
    let L := heldAt (← getS) h
    modifyS fun s => { s with cHeld := s.cHeld.set h none }
    dropRef L
    pure (okJ .null)
  | .acq h => do pure (resJ toJson (← tryL (acquire (heldAt (← getS) h))))
  | .rel h => do pure (resJ (fun _ => Json.null) (← tryL (release (heldAt (← getS) h))))
  | .locked h => do let s ← getS; pure (okJ (toJson (lockLocked s (heldAt s h))))
  | .repr h => do let s ← getS; pure (okJ (toJson (lockRepr s (heldAt s h))))
  | .hd h => do pure (resJ toJson (← tryL (hasDeadlock (heldAt (← getS) h))))
  | .own h t c => do
    updLock (heldAt (← getS) h) fun l => { l with owner := some t, count := c }
    pure (okJ .null)
  | .wake h b w => do
    updLock (heldAt (← getS) h) fun l => { l with wakeup := b, waiters := w }
    pure (okJ .null)
  | .blk t hs => do
    modifyS fun s =>
      let lid := s.lists.length
      { s with lists := s.lists ++ [{ items := (hs.filter (slotOk s)).map (heldAt s), held := true }],
               blocking := { s.blocking with data := setKey t lid s.blocking.data },
               cLists := (t, lid) :: s.cLists }
    pure (okJ .null)
  | .dropl t => do
    let s ← getS
    let lid := (s.cLists.lookup t).getD 0
    modifyS fun s => { s with cLists := s.cLists.filter (·.1 != t) }
    updList lid fun l => { l with held := false }
    listDies lid
    for L in (s.list lid).items do gcLock L
    pure (okJ .null)
  | .iter b => do
    modifyS fun s => { s with blocking := { s.blocking with iterating := b } }
    pure (okJ .null)
  | .pend t => do
    modifyS fun s => { s with blocking := { s.blocking with pending := s.blocking.pending ++ [t] } }
    pure (okJ .null)
  | .llm n => do pure (resJ (fun _ => Json.null) (← tryL (lockUnlockModule n)))
  | .mgr n body => do
    pure (resJ (fun rs => Json.arr rs.toArray) (← tryL (withModuleLock n (runOps body))))
  | .dnew n => do
    modifyS fun s => { s with cDummies := s.cDummies ++ [dummyNew n] }
    pure (okJ .null)
  | .dacq d => do
    let s ← getS
    let (d', r) := dummyAcquire (s.cDummies.getD d (dummyNew ""))
    modifyS fun s => { s with cDummies := s.cDummies.set d d' }
    pure (okJ (toJson r))
  | .drel d => do
    let s ← getS
    match dummyRelease (s.cDummies.getD d (dummyNew "")) with
    | .ok d' =>
      modifyS fun s => { s with cDummies := s.cDummies.set d d' }
      pure (okJ .null)
    | .error e => pure (excJ e)
  | .drepr d => do
    let s ← getS
    pure (okJ (toJson (dummyRepr s!"<did {d}>" (s.cDummies.getD d (dummyNew "")))))
  | .dset d n => do
    modifyS fun s => { s with cDummies := s.cDummies.modify d fun x => { x with count := n } }
    pure (okJ .null)
  | .ilce => do pure (resJ (fun _ => Json.null) (← tryL ilcEnter))
  | .ilcx => do pure (resJ (fun _ => Json.null) (← tryL ilcExit))

partial def runOps : List LOp → LM (List Json)
  | [] => pure []
  | o :: os => do
    let r ← runOp o
    let rs ← runOps os
    pure (r :: rs)
end

/-- Top level: run the ops in order; a block ends the script with the state at that moment. -/
def runTop (ops : List LOp) : Json :=
  let rec go (s : LS) (acc : List Json) : List LOp → Json
    | [] => okJ (Json.mkObj [("res", Json.arr acc.reverse.toArray), ("end", snapshot s)])
    | o :: os =>
      match runOp o s with
      | (s', .ok r) => go s' (r :: acc) os
      | (s', .err e) => go s' (excJ e :: acc) os
      | (s', .blocked) =>
        okJ (Json.mkObj [("res", Json.arr acc.reverse.toArray), ("blocked", snapshot s')])
  go { me := 0 } [] ops

/-- The `wvd` script: objects by creation index with their liveness. -/
def runWvd (ops : List Json) : Except String Json := do
  let mut w : WVD Nat := wvdInit
  let mut alive : List Bool := []
  let mut res : Array Json := #[]
  for op in ops do
    let a ← op.getArr?
    let n i := (a.getD i .null).getNat?
    let al := alive
    let live := fun i => al.getD i false
    match ← (a.getD 0 .null).getStr? with
    | "mk" => alive := alive ++ [true]; res := res.push (okJ .null)
    | "del" =>
      let i ← n 1
      alive := alive.set i false
      let al' := alive
      w := onDeath (fun j => al'.getD j false) i w
      res := res.push (okJ .null)
    | "sd" =>
      let k ← n 1
      let vj := a.getD 2 .null
      let d ← if vj.isNull then pure (Dflt.noWeak "NoneType") else Dflt.obj <$> vj.getNat?
      let (w', r) := wvdSetdefault live w k d
      w := w'
      res := res.push (resJ toJson r)
    | "get" =>
      let (w', r) := wvdGet live w (← n 1)
      w := w'
      res := res.push (okJ (match r with | some i => toJson i | none => toJson "dflt"))
    | "clear" => w := wvdClear w; res := res.push (okJ .null)
    | "commit" => w := commitRemovals live w; res := res.push (okJ .null)
    | "iter" => w := { w with iterating := ← (a.getD 1 .null).getBool? }; res := res.push (okJ .null)
    | "pend" => w := { w with pending := w.pending ++ [← n 1] }; res := res.push (okJ .null)
    | o => throw s!"bad wvd op {o}"
  let al := alive
  let data := w.data.map fun p =>
    Json.arr #[toJson p.1, if al.getD p.2 false then toJson p.2 else .null]
  return okJ (Json.mkObj [("res", Json.arr res), ("data", Json.arr data.toArray),
    ("pend", toJson w.pending), ("iter", toJson w.iterating)])

def runLocks (fn : String) (j : Json) : Except String Json := do
  let ops ← (← j.getObjVal? "ops").getArr?
  match fn with
  | "locks" => return runTop (← ops.toList.mapM parseOp)
  | _ => runWvd ops.toList

end PyLean.ImportSys.Locks
