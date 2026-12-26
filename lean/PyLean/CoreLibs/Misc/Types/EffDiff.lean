import PyLean.CoreLibs.Misc.Types.EffTape
import PyLean.CoreLibs.Misc.Types.Props
import PyLean.CoreLibs.Functools.EffDiff

/-! The difftest cases `"k": "eff"` of `misc.types`: the bodies of `Eff.lean` in the world of `EffTape.lean`. -/

namespace PyLean.CoreLibs.Misc.Types.Eff.TTape

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Functools.Eff PyLean.CoreLibs.Functools.Eff.Tape

/-- The wrapped object of a `Wrapper`: scripted object `o`, whose reads run in the tape's state. -/
def genObj (o : Ref) : GenObj TS Ref :=
  let read (a : String) : TS → TS × Py Ref := fun s => let r := getattrT o a s; (r.2, r.1)
  let call (a : String) (args : List Ref) : TS → TS × Py Ref := fun s =>
    let r := (do let m ← getattrT o a; callT m args [] : EM TS Ref) s; (r.2, r.1)
  { send := fun s v => call "send" [v] s
    throw := fun s t rest => call "throw" (t :: rest) s
    close := call "close" []
    next := fun s =>
      let r := (do
        match ← Tape.tape.next o with
        | some x => pure x
        | none => raise .stopIteration : EM TS Ref) s
      (r.2, r.1)
    giCode := read "gi_code", giFrame := read "gi_frame", giRunning := read "gi_running"
    giYieldfrom := read "gi_yieldfrom", giSuspended := read "gi_suspended", giState := read "gi_state" }

/-- `out` with the log as CPython's side writes it. -/
def out {α : Type} (enc : α → Json) (r : Py α × List String) : Json :=
  Functools.Eff.Tape.out enc (r.1, r.2.map fun l => l.replace "ntuple:" "tuple:")

def gwJ (w : GW) : Json := toJson ["wrapper", lab w.wrapped, toString w.isgen, lab w.name, lab w.qualname]

def run (j : Json) : Except String Json := do
  let tapeL ← nats (← field j "tape")
  let vals ← (← (← field j "vals").getArr?).toList.mapM (fun p => do
    let a ← p.getArr?
    let k ← (a.getD 0 Json.null).getStr?
    let v ← strs (a.getD 1 Json.null)
    pure (k, v))
  let args ← strs (← field j "args")
  let kw ← (← (← field j "kw").getArr?).toList.mapM (fun p => do
    let a ← strs p
    pure (a.getD 0 "", ofLab (a.getD 1 "")))
  let a (i : Nat) : Ref := ofLab (args.getD i "None")
  let s0 : TS := ⟨vals, tapeL, []⟩
  let ref (m : EM TS Ref) : Json := let r := m s0; out refJ (r.1, r.2.log)
  let unit (m : EM TS Unit) : Json := let r := m s0; out (fun _ => Json.null) (r.1, r.2.log)
  let W := tape
  let G := genObj (a 0)
  let w : Wrapper TS := ⟨s0⟩
  let wr (r : Wrapper TS × Py Ref) : Json := out refJ (r.2, r.1.wrapped.log)
  match ← getStr j "op" with
  | "resolve" => pure (ref (resolveBases W 60 (a 0)))
  | "update" => pure (ref (updateBases W (a 0) ((tupleT (a 0)).getD [])))
  | "calc" => pure (ref (calculateMeta W 60 (a 0) (a 1)))
  | "prepare" =>
    let r := prepareClass W 60 (a 0) (a 1) (a 2) s0
    pure (out (fun p => toJson [lab p.1, lab p.2.1, dictOf (p.2.2.map fun q => (q.1, lab q.2))]) (r.1, r.2.log))
  | "new" => pure (ref (newClass W 60 (a 0) (a 1) (a 2) (a 3)))
  | "orig" => pure (ref (getOriginalBases W (a 0)))
  | "dca_init" => pure (unit (dcaInit W (a 0) (a 1) (a 2) (a 3) (a 4)))
  | "dca_get" => pure (ref (dcaGet W (a 0) (a 1)))
  | "dca_set" => pure (unit (dcaSet W (a 0) (a 1) (a 2)))
  | "dca_delete" => pure (unit (dcaDelete W (a 0) (a 1)))
  | "dca_getter" => pure (ref (dcaGetter W (a 0) (a 1)))
  | "dca_setter" => pure (ref (dcaSetter W (a 0) (a 1)))
  | "dca_deleter" => pure (ref (dcaDeleter W (a 0) (a 1)))
  | "gw_init" => let r := wrapperInit W (a 0) s0; pure (out gwJ (r.1, r.2.log))
  | "gw_iter" =>
    let r := (do let w ← wrapperInit W (a 0); pure (wrapperIter (label "self") w) : EM TS Ref) s0
    pure (out refJ (r.1, r.2.log))
  | "cr_state" => pure (ref (crState W ⟨a 0, false, a 0, a 0⟩))
  | "gi_code" => pure (wr (w.giCode G))
  | "gi_frame" => pure (wr (w.giFrame G))
  | "gi_running" => pure (wr (w.giRunning G))
  | "gi_yieldfrom" => pure (wr (w.giYieldfrom G))
  | "gi_suspended" => pure (wr (w.giSuspended G))
  | "gi_state" => pure (wr (w.giState G))
  | "send" => pure (wr (w.send G (a 1)))
  | "throw" => pure (wr (w.throw G (a 1) ((args.drop 2).map ofLab)))
  | "close" => pure (wr (w.close G))
  | "next" => pure (wr (w.next G))
  | "coroutine" => pure (ref (coroutine W (a 0)))
  | "wrapped" =>
    let r := wrappedCall W (a 0) ((args.drop 1).map ofLab) kw s0
    pure (out (fun c => match c with
      | .obj o => refJ o
      | .wrapper w => gwJ w) (r.1, r.2.log))
  | o => throw s!"unknown op {o}"

end PyLean.CoreLibs.Misc.Types.Eff.TTape
