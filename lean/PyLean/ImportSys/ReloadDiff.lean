import PyLean.DiffCore
import PyLean.ImportSys.Reload
import PyLean.ImportSys.UtilMore
import PyLean.ImportSys.ExtSffl

/-!
Differential-testing handlers for `importlib.reload` (`ImportSys/Reload.lean`, fn `reload`) and
`importlib.util.source_hash` (`ImportSys/UtilMore.lean`, fn `srchash`); see
`difftest/importsys_util.py`. The reload case's callbacks follow the Python fakes: a module
object `0` whose `__spec__` / `__name__` are scripted, objects `1`-`4` (`object()`, a namespace
with `__path__`, one without, one whose `__path__` raises), a `_find_spec` and an `_exec` that
log their arguments, and an `_exec` that may mutate `sys.modules` / `_RELOADING` or call
`reload(module)` again (the first `_exec` call only).
-/

namespace PyLean.ImportSys.Reload

open Lean PyLean.ImportSys

def rlVal (j : Json) : Except String Val :=
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => .int <$> j.getInt?
  | _ => pure .ns0

def rlEnc : Val → Json
  | .none => .null
  | .str s => toJson s
  | .int n => toJson n
  | _ => Json.mkObj [("ns0", toJson true)]

inductive NameM where
  | val (v : Val)
  | rattr
  | rval

inductive SpecM where
  | absent
  | none
  | rattr
  | rval
  | obj (n : NameM)

inductive MName where
  | val (v : Val)
  | absent
  | rval

structure DCase where
  mname : MName
  setraise : Bool
  fs : String
  ex : List String

structure DU where
  spec : SpecM
  log : List Json := []
  execs : Nat := 0

def ve (m : String) : RExc := { cls := "ValueError", msg := m }
def ae (m : String) : RExc := { cls := "AttributeError", msg := m }

def logS (st : St DU) (j : Json) : St DU := { st with u := { st.u with log := st.u.log ++ [j] } }

def identJ : Option Nat → Json
  | none => .null
  | some k => toJson k

def rexcJ (e : RExc) : Json :=
  let base := [("exc", toJson e.cls), ("msg", toJson e.msg)]
  if e.cls == "ImportError" || e.cls == "ModuleNotFoundError" then
    Json.mkObj (base ++ [("name", match e.name with | some v => rlEnc v | none => .null)])
  else Json.mkObj base

def baseOps (c : DCase) : Ops DU String Nat where
  specName := fun _ st => match st.u.spec with
    | .absent | .rattr => (st, .error (ae "__spec__"))
    | .rval => (st, .error (ve "spec"))
    | .none => (st, .error (ae "'NoneType' object has no attribute 'name'"))
    | .obj (.val v) => (st, .ok v)
    | .obj .rattr => (st, .error (ae "name"))
    | .obj .rval => (st, .error (ve "name"))
  getName := fun _ st => match c.mname with
    | .val v => (st, .ok v)
    | .absent => (st, .error (ae "__name__"))
    | .rval => (st, .error (ve "mname"))
  getPath := fun p st => match p with
    | some 2 => (st, .ok 20)
    | some 3 => (st, .error (ae "'types.SimpleNamespace' object has no attribute '__path__'"))
    | some 4 => (st, .error (ve "path"))
    | some 0 => (st, .error (ae "'RMod' object has no attribute '__path__'"))
    | some _ => (st, .error (ae "'object' object has no attribute '__path__'"))
    | none => (st, .error (ae "'NoneType' object has no attribute '__path__'"))
  findSpec := fun n pkg tgt st =>
    let st := logS st (Json.arr #[toJson "fs", toJson n,
      (match pkg with | some 20 => toJson "P" | some _ => toJson "?" | none => .null),
      toJson (tgt == 0)])
    match c.fs with
    | "raise" => (st, .error (ve "fs"))
    | "none" => (st, .ok none)
    | "delmod" => ({ st with modules := delK (.str n) st.modules }, .ok (some n))
    | _ => (st, .ok (some n))
  setSpec := fun _ sp st =>
    let st := logS st (Json.arr #[toJson "set", match sp with | some n => toJson n | none => .null])
    if c.setraise then (st, .error (ve "set"))
    else
      let sp' : SpecM := match sp with
        | some n => .obj (.val (.str n))
        | none => .none
      let u' : DU := { st.u with spec := sp' }
      ({ st with u := u' }, .ok ())
  exec := fun _ _ st => (st, .error { cls := "<difftest nesting depth>", msg := "" })

def execActs (nested : RM DU (Option Nat)) (n : String) : List String → RM DU Unit
  | [], st => (st, .ok ())
  | a :: rest, st =>
    match a with
    | "raise" => (st, .error (ve "exec"))
    | "delmod" => execActs nested n rest { st with modules := delK (.str n) st.modules }
    | "replace" => execActs nested n rest { st with modules := setK (.str n) (some 1) st.modules }
    | "setnone" => execActs nested n rest { st with modules := setK (.str n) none st.modules }
    | "delrel" => execActs nested n rest { st with reloading := delK (.str n) st.reloading }
    | "nested" =>
      let (st', r) := nested st
      let j := match r with
        | .ok v => Json.mkObj [("ok", identJ v)]
        | .error e => rexcJ e
      execActs nested n rest (logS st' (Json.arr #[toJson "nested", j]))
    | _ => execActs nested n rest st

/-- The `_exec` fake: log, then the scripted actions on the first call only; `nested` is
`reload(module)` with the callbacks one nesting level down. -/
def execFn (c : DCase) (nested : RM DU (Option Nat)) (sp : String) (mm : Nat) : RM DU Unit :=
  fun st =>
    let cnt := st.u.execs
    let u' : DU := { st.u with execs := cnt + 1 }
    let st1 : St DU := logS { st with u := u' }
      (Json.arr #[toJson "exec", toJson sp, toJson (mm == 0)])
    if cnt > 0 then (st1, .ok ()) else execActs nested sp c.ex st1

def mkOps (c : DCase) : Nat → Ops DU String Nat
  | 0 => baseOps c
  | k + 1 => { baseOps c with exec := execFn c (reload (mkOps c k) 0) }

def specJ : SpecM → Json
  | .absent => toJson "absent"
  | .none => toJson "none"
  | .rattr => toJson "rattr"
  | .rval => toJson "rval"
  | .obj (.val v) => Json.arr #[toJson "obj", toJson "val", rlEnc v]
  | .obj .rattr => Json.arr #[toJson "obj", toJson "rattr", .null]
  | .obj .rval => Json.arr #[toJson "obj", toJson "rval", .null]

def runReload (j : Json) : Except String Json := do
  let spJ ← j.getObjVal? "spec"
  let spec ← match spJ with
    | .str "absent" => pure SpecM.absent
    | .str "none" => pure .none
    | .str "rattr" => pure .rattr
    | .str "rval" => pure .rval
    | _ => match spJ.getObjVal? "name" with
      | .ok v => do pure (.obj (.val (← rlVal v)))
      | .error _ => do
        match ← (← spJ.getObjVal? "nmode").getStr? with
        | "rattr" => pure (.obj .rattr)
        | _ => pure (.obj .rval)
  let mnJ ← j.getObjVal? "mname"
  let mname ← match mnJ with
    | .str "absent" => pure MName.absent
    | .str "rval" => pure .rval
    | _ => do pure (.val (← rlVal (← mnJ.getObjVal? "v")))
  let pairs (k : String) : Except String (List (Val × Option Nat)) := do
    (← (← j.getObjVal? k).getArr?).toList.mapM fun p => do
      let k ← rlVal (← p.getArrVal? 0)
      let v ← p.getArrVal? 1
      match v with
      | .null => pure (k, none)
      | _ => pure (k, some (← v.getNat?))
  let mods ← pairs "mods"
  let rel ← pairs "rel"
  let setraise ← (← j.getObjVal? "setraise").getBool?
  let fs ← (← j.getObjVal? "fs").getStr?
  let ex ← (← (← j.getObjVal? "ex").getArr?).toList.mapM (·.getStr?)
  let c : DCase := { mname, setraise, fs, ex }
  let u0 : DU := { spec }
  let s0 : St DU := { modules := mods, reloading := rel.map (fun (k, v) => (k, v.getD 0)), u := u0 }
  let (s, r) := reload (mkOps c 3) 0 s0
  let rj := match r with
    | .ok v => Json.mkObj [("ok", identJ v)]
    | .error e => rexcJ e
  return Json.mkObj [("ok", Json.mkObj [("r", rj),
    ("mods", Json.arr (s.modules.map fun (k, v) => Json.arr #[rlEnc k, identJ v]).toArray),
    ("rel", Json.arr (s.reloading.map fun (k, v) => Json.arr #[rlEnc k, toJson v]).toArray),
    ("spec", specJ s.u.spec), ("log", Json.arr s.u.log.toArray)])]

def runSrcHash (j : Json) : Except String Json := do
  let data ← (← (← j.getObjVal? "data").getArr?).toList.mapM (·.getNat?)
  let kind ← (← j.getObjVal? "kind").getStr?
  let arg : UtilMore.BufArg := match kind with
    | "nc" => .noncontig
    | "str" => .other "str"
    | "int" => .other "int"
    | "none" => .other "NoneType"
    | "list" => .other "list"
    | _ => .buf data
  let r := match UtilMore.utilSourceHash UtilMore.keyedHash arg with
    | .ok b => Json.mkObj [("ok", toJson b)]
    | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
  return Json.mkObj [("ok", r)]

/-- fn `ispkg`: the default `InspectLoader.is_package(name)` and `spec_from_file_location(name,
'/x/m.py', loader=L())` with a loader using that default (`sfflRest` from the absolute
location). -/
def runIsPkg (j : Json) : Except String Json := do
  let name ← (← j.getObjVal? "name").getStr?
  let rj := match UtilMore.inspIsPackage name with
    | .ok b => Json.mkObj [("ok", toJson b)]
    | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg),
        ("args", if e.msg.isEmpty then Json.arr #[] else Json.arr #[toJson e.msg]),
        ("name", match e.name with | some n => toJson n | none => .null)]
  let fs : Ext.FS := ⟨fun _ => .error (.valueError "stat"), .error (.valueError "getcwd")⟩
  let E : Ext.SfflEnv := ⟨fs, fun _ => .ok false, fun _ _ => .error (.valueError "gf"), [],
    fun _ _ _ => .error (.valueError "mk"), fun _ => .ok true,
    fun _ _ => .error (.valueError "unused")⟩
  let loc := CachePath.u "/x/m.py"
  match Ext.sfflRest (UtilMore.withDefaultIsPackage E) name loc (some 1) .populate with
  | .ok (some sp) =>
    return Json.mkObj [("ok", Json.mkObj [("r", rj),
      ("smsl", match sp.smsl with
        | none => .null
        | some l => Json.arr (l.map fun x => toJson (String.mk (x.map Char.ofNat))).toArray),
      ("spname", toJson sp.name), ("origin", toJson (String.mk (sp.origin.map Char.ofNat)))])]
  | .ok none => return Json.mkObj [("ok", Json.mkObj [("r", rj), ("spec", Json.null)])]
  | .error e => return Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

end PyLean.ImportSys.Reload
