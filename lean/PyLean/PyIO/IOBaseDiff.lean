import PyLean.DiffCore
import PyLean.PyIO.DiffFile
import PyLean.PyIO.IOBaseClose
import PyLean.PyIO.IOBasePickle
import PyLean.PyIO.IOProtoDiff

/-! Difftest handler for `difftest/pyio_iobase_diff.py`: the close family over `KObj`
(`iob_c`, `iob_py`), the object's lifetime (`life_c`), `__getstate__` (`pickle_c`) and the closed check, `seek` and
`readlines` over arbitrary objects (`proto_c`, `proto_py`, `IOProtoDiff.lean`);
`none` for a `fn` this file does not own. -/

namespace PyLean.PyIO

open Lean PyLean PyLean.Diff

def encKRes : KRes → Json
  | .ok v => Json.mkObj [("ok", bVal v)]
  | .error k => Json.mkObj [("exc", toJson k.e.className), ("msg", toJson k.e.message),
      ("ctx", match k.ctx with | none => Json.null | some e => toJson e.className)]

def encKCall : KCall → Json
  | .flush => Json.arr #[toJson "flush"]
  | .close => Json.arr #[toJson "close"]
  | .setattr n => Json.arr #[toJson "setattr", toJson n]
  | .unraisable c => Json.arr #[toJson "unraisable", toJson c]
  | .weakrefs => Json.arr #[toJson "weakrefs"]

def getKObj (j : Json) : Except String KObj := do
  let closedProp : Option IRet ← match j.getObjVal? "closedprop" with
    | .error _ => pure none
    | .ok v => some <$> getIRet (← v.getObjVal? "v")
  let flushes : Option (List FAct) ← match j.getObjVal? "flushes" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> (← v.getArr?).toList.mapM fun p => do
        let a ← p.getArr?
        return { reclose := ← (a.getD 0 .null).getBool?, r := ← getRet (a.getD 1 .null) }
  let closes : Option (List Ret) ← match j.getObjVal? "closes" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> (← v.getArr?).toList.mapM getRet
  let setFail : Option (String × String) ← match j.getObjVal? "setfail" with
    | .ok .null | .error _ => pure none
    | .ok r => pure (some ((← (← r.getObjVal? "raise").getStr?), (← (← r.getObjVal? "msg").getStr?)))
  let keeps ← getBool j "keeps"
  return { closedProp, flushes, closes, setFail, keeps }

/-- `f.closed` as a result. -/
def closedRes (u : KObj) : KRes :=
  match u.readClosed with
  | .raise c m => .error ⟨excOf c m, none⟩
  | r => .ok r.val

def iobStep (c : Bool) (u : KObj) (op : String) : Except String (KObj × KRes) :=
  let f := u.fuel
  match op with
  | "flush" => pure (if c then KC.flushCall f u else flushCallG KP.flushBase "_IOBase__closed" f u)
  | "close" => pure (if c then KC.closeCall f u else KP.closeCall f u)
  | "exit" => pure (if c then KC.exit f u else KP.exit f u)
  | "closed" => pure (u, closedRes u)
  | "del" => pure (if c then (KC.finalize f u, .ok .none) else KP.del f u)
  | o => throw s!"unknown op {o}"

def lifeStep (l : Life) (op : String) : Except String (Life × KRes) :=
  let f := l.o.fuel
  match op with
  | "del" => pure ({ l with o := KC.finalize f l.o }, .ok .none)
  | "closed" => pure (l, closedRes l.o)
  | "drop" =>
    -- the harness drops its reference; a reference a `close()` kept keeps the object alive
    if l.o.kept then pure (l, .ok (.bool false)) else
    let l := dealloc f l
    pure (l, .ok (.bool l.freed))
  | "release" =>
    if l.freed then pure (l, .ok (.bool true)) else
    let l := dealloc f { l with o := { l.o with kept := false } }
    pure (l, .ok (.bool l.freed))
  | o => throw s!"unknown op {o}"

def runSteps {σ : Type} (step : σ → String → Except String (σ × KRes)) :
    σ → List String → Except String (σ × List KRes)
  | s, [] => pure (s, [])
  | s, o :: os => do
    let (s, r) ← step s o
    let (s, rs) ← runSteps step s os
    pure (s, r :: rs)

def getOps (j : Json) : Except String (List String) := do
  (← (← field j "ops").getArr?).toList.mapM fun o => do (← o.getObjVal? "op").getStr?

def runIOBase (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "iob_c" | "iob_py" => some do
    let u ← getKObj j
    let (u, rs) ← runSteps (iobStep (fn == "iob_c")) u (← getOps j)
    return Json.mkObj [("ok", Json.arr (rs.map encKRes).toArray),
      ("log", Json.arr (u.log.map encKCall).toArray), ("flag", toJson u.flag), ("fin", toJson u.finalizing)]
  | "life_c" => some do
    let u ← getKObj j
    let (l, rs) ← runSteps lifeStep ({ o := u } : Life) (← getOps j)
    return Json.mkObj [("ok", Json.arr (rs.map encKRes).toArray),
      ("log", Json.arr (l.o.log.map encKCall).toArray)]
  | "pickle_c" => some do
    let name ← bNats (← field j "name")
    return Json.mkObj [("ok", encPy bVal (IOBP.cannotPickle name))]
  | "proto_c" => some (IOProto.runProto true j)
  | "proto_py" => some (IOProto.runProto false j)
  | _ => none

end PyLean.PyIO
