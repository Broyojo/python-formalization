import PyLean.DiffCore
import PyLean.ImportSys.Lazy

/-!
Differential-testing handler for `_LazyModule` (`"fn": "lazy"`, `difftest/importsys_util.py`):
a module made lazy by `LazyLoader.exec_module`, whose real loader's `exec_module` follows a
script, then a sequence of attribute reads, deletions and stores on it.
-/

namespace PyLean.ImportSys.Lazy

open Lean PyLean.Diff PyLean.ImportSys

/-- `sys.modules['zq_lazy']`: absent, or an object id (`100` the lazy module itself). -/
structure LzExt where
  sm : Option Nat

/-- A step of the loader's `exec_module` script, or of the outer sequence. -/
inductive LOp where
  | set (k : String) (v : Nat)
  | get (k : String)
  | del (k : String)
  | raise
  | replace
  | delmod
  | setcls

def getLOp (j : Json) : Except String LOp := do
  let a ← j.getArr?
  let s (i : Nat) := (a.getD i .null).getStr?
  match ← s 0 with
  | "set" => return .set (← s 1) (← (a.getD 2 .null).getNat?)
  | "get" => return .get (← s 1)
  | "del" => return .del (← s 1)
  | "raise" => return .raise
  | "replace" => return .replace
  | "delmod" => return .delmod
  | "setcls" => return .setcls
  | o => throw s!"unknown lazy op {o}"

/-- `types.ModuleType`, the class `LazyLoader.exec_module` saves. -/
def modCls : Nat := 1

def lzDepth : Nat := 60

/-- `del d[k]`. -/
def dictDel (k : String) (d : List (String × Nat)) : List (String × Nat) := d.filter (·.1 != k)

/-- The callbacks for a plain `ModuleType` and this harness, with `exec` given. -/
def baseOps (exec : Nat → LzS LzExt → LzS LzExt × PyE Unit) : LzOps LzExt where
  lsRead := fun _ _ => .ok ()
  clsGA := fun _ attr st =>
    if attr = "__getattribute__" then (st, .ok 999)
    else match st.dict.lookup attr with
      | some v => (st, .ok v)
      | none => (st, .error (.attrError "~module has no attribute"))
  specName := fun _ _ => .ok 50
  exec := exec
  smHas := fun _ st => .ok st.ext.sm.isSome
  smGet := fun _ st => match st.ext.sm with
    | some v => .ok v
    | none => .error (.keyError "'zq_lazy'")
  repr := fun _ => .ok "'zq_lazy'"
  selfId := 100
  clsDel := fun _ attr st =>
    if (st.dict.lookup attr).isSome then ({ st with dict := dictDel attr st.dict }, .ok ())
    else (st, .error (.attrError "~module has no attribute"))

/-- `getattr(m, k)` / `delattr(m, k)` on the module, through its current class. -/
def outerGet (O : LzOps LzExt) (k : String) (st : LzS LzExt) : LzS LzExt × PyE Nat :=
  selfGA O (lzGA O lzDepth) k st

def outerDel (O : LzOps LzExt) (k : String) (st : LzS LzExt) : LzS LzExt × PyE Unit :=
  if st.cls = lazyCls then lzDel O lzDepth k st else O.clsDel st.cls k st

def runScript (O : LzOps LzExt) : List LOp → LzS LzExt → LzS LzExt × PyE Unit
  | [], st => (st, .ok ())
  | .set k v :: rest, st => runScript O rest { st with dict := dictSet k v st.dict }
  | .get k :: rest, st =>
    match outerGet O k st with
    | (st', .error e) => (st', .error e)
    | (st', .ok _) => runScript O rest st'
  | .del k :: rest, st =>
    match outerDel O k st with
    | (st', .error e) => (st', .error e)
    | (st', .ok ()) => runScript O rest st'
  | .raise :: _, st => (st, .error (.valueError "boom"))
  | .replace :: rest, st => runScript O rest { st with ext := { sm := some 200 } }
  | .delmod :: rest, st => runScript O rest { st with ext := { sm := none } }
  | .setcls :: rest, st => runScript O rest { st with cls := modCls }

/-- The loader's `exec_module` runs the script, re-entering through the ops one level down. -/
def mkOps (script : List LOp) : Nat → LzOps LzExt
  | 0 => baseOps fun _ st => (st, .error Exc.fuel)
  | n + 1 => baseOps fun _ st => runScript (mkOps script n) script st

def encRes (r : PyE Json) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", v)]
  | .error e => Json.mkObj [("exc", toJson e.cls),
      ("msg", toJson (if e.cls == "ValueError" then e.msg else ""))]

def runOuter (O : LzOps LzExt) : List LOp → LzS LzExt → List Json × LzS LzExt
  | [], st => ([], st)
  | op :: rest, st =>
    let (st', r) : LzS LzExt × PyE Json := match op with
      | .get k => match outerGet O k st with
        | (s, .ok v) => (s, .ok (toJson v))
        | (s, .error e) => (s, .error e)
      | .del k => match outerDel O k st with
        | (s, .ok ()) => (s, .ok .null)
        | (s, .error e) => (s, .error e)
      | .set k v => ({ st with dict := dictSet k v st.dict }, .ok .null)
      | _ => (st, .ok .null)
    let (out, stf) := runOuter O rest st'
    (encRes r :: out, stf)

def initSt (d : List (String × Nat)) (insys : Bool) : LzS LzExt where
  cls := lazyCls
  dict := d
  snap := d
  saved := modCls
  loading := false
  ext := ⟨if insys then some 100 else none⟩

def runLazy (j : Json) : Except String Json := do
  let script ← (← (← j.getObjVal? "script").getArr?).toList.mapM getLOp
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM getLOp
  let pre ← (← (← j.getObjVal? "pre").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← (a.getD 0 .null).getStr?), ← (a.getD 1 .null).getNat?)
  let insys ← (← j.getObjVal? "insys").getBool?
  let base : List (String × Nat) :=
    [("__name__", 101), ("__doc__", 102), ("__package__", 103), ("__loader__", 104),
     ("__spec__", 105)]
  let d := pre.foldl (fun acc kv => dictSet kv.1 kv.2 acc) base
  let st0 := initSt d insys
  let (out, st) := runOuter (mkOps script 8) ops st0
  let keys := ["a", "b", "c", "x"].map fun k =>
    (k, match st.dict.lookup k with | some v => toJson v | none => Json.null)
  return Json.mkObj [("ok", Json.mkObj [("ops", Json.arr out.toArray),
    ("st", Json.mkObj [("keys", Json.mkObj keys), ("lazy", toJson (st.cls == lazyCls)),
      ("loading", toJson st.loading)])])]

end PyLean.ImportSys.Lazy

namespace PyLean.ImportSys.Lazy

open Lean PyLean.Diff PyLean.ImportSys

/-! `"fn": "lzldr"`: `LazyLoader.__check_eager_loader`/`__init__`, `factory`, `create_module` and
`exec_module` with scripted loaders and modules. -/

def encExc (e : Exc) (withMsg : Bool) : Json :=
  Json.mkObj ([("exc", toJson e.cls)] ++ (if withMsg then
    [("msg", toJson (if e.cls == "TypeError" || e.cls == "ValueError" then e.msg else ""))]
    else []))

/-- `hasattr(loader, 'exec_module')` for the harness's loader kinds. -/
def hasExecOf : String → PyE Bool
  | "has" => .ok true
  | "valerr" => .error (.valueError "ga")
  | _ => .ok false

/-- The harness's `exec_module` state: stores observed afterwards. -/
structure XS where
  specLoader : Bool := false
  modLoader : Bool := false
  ls : Option LoaderState := none
  lazy : Bool := false

def xOps (mode : String) : LlOps XS where
  selfLoader := fun _ => if mode == "noloader" then .error (.attrError "loader") else .ok 7
  modSpec := fun _ => if mode == "nospec" then .error (.attrError "__spec__")
    else if mode == "specnone" then .ok 0 else .ok 5
  setSpecLoader := fun sp l s => if sp == 0 then (s, .error (.attrError "None"))
    else ({ s with specLoader := l == 7 }, .ok ())
  setModLoader := fun l s => if mode == "modro" then (s, .error (.valueError "modro"))
    else ({ s with modLoader := l == 7 }, .ok ())
  dictCopy := fun s => .ok (if s.modLoader then [("__loader__", 7)] else [])
  modClass := fun _ => .ok 1
  setLoaderState := fun _ st s => if mode == "lsro" then (s, .error (.valueError "lsro"))
    else ({ s with ls := some st }, .ok ())
  setClass := fun c s => if mode == "notmod" then (s, .error (.typeError "__class__"))
    else ({ s with lazy := c == lazyCls }, .ok ())

def runLzldr (j : Json) : Except String Json := do
  let k ← (← j.getObjVal? "k").getStr?
  match k with
  | "check" =>
    let kind ← (← j.getObjVal? "kind").getStr?
    let (b, r) := lazyInit (hasExecOf kind) (fun (_ : Bool) => (true, .ok ())) false
    return Json.mkObj [("ok", match r with
      | .ok () => Json.mkObj [("loader", toJson b)]
      | .error e => encExc e true)]
  | "factory" =>
    let kind ← (← j.getObjVal? "kind").getStr?
    let mode ← (← j.getObjVal? "mode").getStr?
    -- the loader class's instance has the class's exec_module; `object()` has none
    let callLoader : PyE String :=
      if mode == "lraise" then .error (.valueError "lraise")
      else .ok (if mode == "other" then "no" else kind)
    let callCls : String → PyE Bool := fun l =>
      match (lazyInit (hasExecOf l) (fun (_ : Bool) => (true, .ok ())) false) with
      | (_, .error e) => .error e
      | (b, .ok ()) => .ok b
    -- `factory` checks the class: a property is found on the class without being called
    let hasCls : PyE Bool := .ok (kind != "no")
    return Json.mkObj [("ok", match factory hasCls callLoader callCls with
      | .error e => Json.mkObj [("factory", encExc e true)]
      | .ok c => Json.mkObj [("factory", "ok"), ("call", match c with
        | .ok b => toJson b
        | .error e => encExc e true)])]
  | "create" =>
    let mode ← (← j.getObjVal? "mode").getStr?
    let selfLoader : PyE Unit :=
      if mode == "noloader" then .error (.attrError "loader") else .ok ()
    let createOf : Unit → Nat → PyE Json := fun _ sp =>
      match mode with
      | "none" => .ok .null
      | "obj" => .ok (Json.arr #["obj", toJson (sp == 3)])
      | "raise" => .error (.valueError "cm")
      | _ => .error (.attrError "create_module")
    return Json.mkObj [("ok", match lazyCreate selfLoader createOf 3 with
      | .ok v => Json.mkObj [("ok", v)]
      | .error e => encExc e true)]
  | _ =>
    let mode ← (← j.getObjVal? "mode").getStr?
    let (s, r) := lazyExec (xOps mode) {}
    let lsok := match s.ls with
      | some l => !l.loading && l.cls == 1 && l.dict.lookup "__loader__" == some 7
      | none => false
    return Json.mkObj [("ok", Json.mkObj [
      ("r", match r with | .ok () => Json.mkObj [("ok", Json.null)] | .error e => encExc e false),
      ("specLoader", toJson s.specLoader), ("modLoader", toJson s.modLoader),
      ("ls", toJson s.ls.isSome), ("lsok", toJson lsok), ("lazy", toJson s.lazy)])]

end PyLean.ImportSys.Lazy
