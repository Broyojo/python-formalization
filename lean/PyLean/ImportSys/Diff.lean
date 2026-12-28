import PyLean.DiffCore
import PyLean.ImportSys.CImport
import PyLean.ImportSys.Deadlock
import PyLean.ImportSys.SpecDiff
import PyLean.ImportSys.PycDiff
import PyLean.ImportSys.CacheDiff
import PyLean.ImportSys.LocksDiff
import PyLean.ImportSys.BootRestDiff
import PyLean.ImportSys.ExtDiff
import PyLean.ImportSys.ExtDiff2
import PyLean.ImportSys.ExtRestDiff
import PyLean.ImportSys.Util
import PyLean.ImportSys.UtilDiff
import PyLean.ImportSys.ZipDiff
import PyLean.ImportSys.ZipMendDiff
import PyLean.ImportSys.ZipLoadDiff
import PyLean.ImportSys.RunpyDiff
import PyLean.ImportSys.ResDiff
import PyLean.ImportSys.MetaDiff
import PyLean.ImportSys.MetaDiffS
import PyLean.ImportSys.MetaDiffS2

/-!
Differential-testing handler for the import system (`"mod": "importsys"`). A case sets up
`sys.modules` entries (`init`), a `sys.meta_path` of synthetic finders whose `find_spec` and
loaders follow a small script (`meta`), and one call: `builtins.__import__` (`"c"`),
`importlib.__import__` (`"py"`) or `PyImport_GetModule` (`"getmodule"`). The outcome is the
value or exception, the warnings, the new `sys.modules` entries in order, and every module they
reach, numbered by first appearance. See `difftest/importsys_diff.py`.
-/

namespace PyLean.ImportSys

open Lean PyLean.Diff

partial def getVal (j : Json) : Except String Val :=
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => .int <$> j.getInt?
  | _ =>
    match j.getObjVal? "ns" with
    | .ok p => .ns <$> getVal p
    | .error _ => pure .ns0

partial def encVal : Val → Json
  | .none => .null
  | .str s => toJson s
  | .int n => toJson n
  | .ns p => Json.mkObj [("ns", encVal p)]
  | .ns0 => Json.mkObj [("ns0", toJson true)]

def getVals (j : Json) : Except String (List Val) := do
  (← j.getArr?).toList.mapM getVal

/-- A script step: `["name", v]`, `["attr", x]`, `["all", [v...]]`, `["path"]`, `["del", k]`,
`["none", k]`, `["new", k]`, `["self", k]`, `["raise", cls, msg, name]`. -/
inductive Op where
  | name (v : Val) | attr (x : String) | all (l : List Val) | path
  | del (k : String) | none (k : String) | new (k : String) | newspec (k : String)
  | self (k : String)
  | raise (e : Exc)

def getExc (a : Array Json) : Except String Exc := do
  let cls ← (a.getD 1 .null).getStr?
  let msg ← (a.getD 2 .null).getStr?
  let name := (a.getD 3 .null).getStr?.toOption
  pure { cls, msg, name }

def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let s (i : Nat) := (a.getD i .null).getStr?
  match ← s 0 with
  | "name" => return .name (← getVal (a.getD 1 .null))
  | "attr" => return .attr (← s 1)
  | "all" => return .all (← getVals (a.getD 1 .null))
  | "path" => return .path
  | "del" => return .del (← s 1)
  | "none" => return .none (← s 1)
  | "new" => return .new (← s 1)
  | "newspec" => return .newspec (← s 1)
  | "self" => return .self (← s 1)
  | "raise" => return .raise (← getExc a)
  | o => throw s!"unknown op {o}"

def newSpec (sp : SpecObj) : M Nat := fun h =>
  ⟨{ h with specs := h.specs ++ [sp] }, [], .ok h.specs.length⟩

def runOp (self : Nat) : Op → M Unit
  | .name v => updMod self fun o => { o with name := v }
  | .attr x => updMod self fun o =>
      { o with attrs := if o.attrs.contains x then o.attrs else o.attrs ++ [x],
               bound := o.bound.filter (·.1 != x) }
  | .all l => updMod self fun o => { o with all := some l }
  | .path => updMod self fun o => { o with path := true }
  | .del k => do
    if (← getH).contains k then modifyH fun h => { h with modules := delEntry k h.modules }
    else raise (.keyError (reprStr k))
  | .none k => modifyH fun h => { h with modules := setEntry k none h.modules }
  | .new k => do
    let m ← newModule (.str k)
    modifyH fun h => { h with modules := setEntry k (some m) h.modules }
  | .newspec k => do
    let m ← newModule (.str k)
    let sp ← newSpec { name := k, isPkg := false, loader := .none }
    updMod m fun o => { o with spec := .spec sp }
    modifyH fun h => { h with modules := setEntry k (some m) h.modules }
  | .self k => modifyH fun h => { h with modules := setEntry k (some self) h.modules }
  | .raise e => raise e

def runOps (self : Nat) : List Op → M Unit
  | [] => pure ()
  | op :: ops => do runOp self op; runOps self ops

structure LoaderDesc where
  create : Nat
  exec : Bool
  ops : List Op

inductive RuleRes where
  | none
  | raise (e : Exc)
  | spec (name : String) (pkg : Bool) (loader : Option LoaderDesc) (origin : Option String)
      (loc : Bool)

structure Rule where
  ops : List Op
  res : RuleRes

structure FinderDesc where
  fs : Bool
  rules : List (String × Rule)

def getLoader (j : Json) : Except String (Option LoaderDesc) := do
  if j.isNull then return none
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM getOp
  return some { create := ← (← j.getObjVal? "create").getNat?, exec := ← (← j.getObjVal? "exec").getBool?, ops }

def getRule (j : Json) : Except String Rule := do
  let ops ← (← (← j.getObjVal? "ops").getArr?).toList.mapM getOp
  let r ← j.getObjVal? "res"
  let res ← if r.isNull then pure RuleRes.none else do
    let a ← r.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "raise" => pure (RuleRes.raise (← getExc a))
    | _ => pure (RuleRes.spec (← (a.getD 1 .null).getStr?) (← (a.getD 2 .null).getBool?)
        (← getLoader (a.getD 3 .null)) (a.getD 4 .null).getStr?.toOption
        ((a.getD 5 .null).getBool?.toOption.getD false))
  return { ops, res }

def getFinder (j : Json) : Except String FinderDesc := do
  let rules ← (← (← j.getObjVal? "rules").getArr?).toList.mapM fun r => do
    let a ← r.getArr?
    pure ((← (a.getD 0 .null).getStr?), ← getRule (a.getD 1 .null))
  return { fs := ← (← j.getObjVal? "fs").getBool?, rules }

/-- Loader id of rule `r` of finder `f`. -/
def loaderId (f r : Nat) : Nat := f * 1000 + r

def ruleOfLoader (fs : List FinderDesc) (l : Nat) : Option Rule :=
  (fs.getD (l / 1000) { fs := false, rules := [] }).rules[l % 1000]? |>.map (·.2)

def loaderOf (fs : List FinderDesc) (l : Nat) : Option LoaderDesc :=
  match ruleOfLoader fs l with
  | some { res := .spec _ _ ld _ _, .. } => ld
  | _ => none

def mkEnv (mp : Option (List FinderDesc)) : Env :=
  let fs := mp.getD []
  { metaPath := mp.map fun l => List.range l.length
    hasFindSpec := fun f => (fs.getD f { fs := false, rules := [] }).fs
    findSpec := fun f name _ => do
      let fd := fs.getD f { fs := false, rules := [] }
      match fd.rules.findIdx? (·.1 == name) with
      | none => pure none
      | some r =>
        let rule := (fd.rules.getD r ("", { ops := [], res := .none })).2
        runOps 0 rule.ops
        match rule.res with
        | .none => pure none
        | .raise e => raise e
        | .spec sn pkg ld origin loc =>
          let loader := match ld with | some _ => LoaderRef.user (loaderId f r) | none => .none
          some <$> newSpec { name := sn, isPkg := pkg, loader, origin, hasLocation := loc }
    hasCreate := fun l => ((loaderOf fs l).map (·.create != 0)).getD false
    hasExec := fun l => ((loaderOf fs l).map (·.exec)).getD false
    loaderType := fun _ => "Ldr"
    create := fun l s => do
      match (loaderOf fs l).map (·.create) with
      | some 1 => some <$> newModule (.str ((← getH).spec s).name)
      | _ => pure none
    exec := fun l m => runOps m ((loaderOf fs l).map (·.ops) |>.getD []) }

/-- An initial `sys.modules` value: `null` or `{"name", "path", "spec", "all", "attrs"}`. -/
def addInit (j : Json) : M (Option Nat) := do
  if j.isNull then return none
  let get (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let name := (getVal (get "name")).toOption.getD .none
  let path := (get "path").getBool?.toOption.getD false
  let all := if (get "all").isNull then none else (getVals (get "all")).toOption
  let attrs := ((get "attrs").getArr?.toOption.getD #[]).toList.filterMap (·.getStr?.toOption)
  let sj := get "spec"
  let spec ← if sj.isNull then pure SpecAttr.none else if sj == toJson "absent" then pure SpecAttr.absent else do
    let sname := ((sj.getObjVal? "name").toOption.bind (·.getStr?.toOption)).getD ""
    let pkg := ((sj.getObjVal? "pkg").toOption.bind (·.getBool?.toOption)).getD false
    let init := ((sj.getObjVal? "init").toOption.bind (·.getBool?.toOption)).getD false
    SpecAttr.spec <$> newSpec { name := sname, isPkg := pkg, loader := .none, initializing := init }
  let m ← newModule name
  updMod m fun o => { o with path, all, attrs, spec }
  pure (some m)

def setup : List (String × Json) → M Unit
  | [] => pure ()
  | (k, j) :: rest => do
    let v ← addInit j
    modifyH fun h => { h with modules := setEntry k v h.modules }
    setup rest

def getGlobals (j : Json) : Except String Globals := do
  match j with
  | .str "absent" => pure .absent
  | .null => pure .none
  | _ =>
    match j.getObjVal? "dict" with
    | .ok d =>
      let items ← (← d.getArr?).toList.mapM fun kv => do
        let a ← kv.getArr?
        pure ((← (a.getD 0 .null).getStr?), ← getVal (a.getD 1 .null))
      pure (.dict items)
    | .error _ => .other <$> getVal ((j.getObjVal? "other").toOption.getD .null)

/-- Module ids in order of first appearance among `refs`. -/
def firstSeen : List Nat → List Nat → List Nat
  | acc, [] => acc
  | acc, r :: rs => firstSeen (if acc.contains r then acc else acc ++ [r]) rs

def encRef (order : List Nat) : Option Nat → Json
  | none => .null
  | some m => toJson (order.idxOf m)

def encSpecObj (sp : SpecObj) : Json :=
    Json.mkObj [("name", toJson sp.name), ("pkg", toJson sp.isPkg), ("init", toJson sp.initializing),
      ("uninit", toJson sp.uninit),
      ("loader", toJson (match sp.loader with | .none => "none" | .ns => "ns" | .user _ => "user")),
      ("origin", match sp.origin with | some o => toJson o | none => .null),
      ("loc", toJson sp.hasLocation)]

def encSpec (h : Heap) : SpecAttr → Json
  | .absent => toJson "absent"
  | .none => .null
  | .spec s => encSpecObj (h.spec s)

def insertSorted (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if decide (x < y) then x :: y :: ys else if x == y then y :: ys else y :: insertSorted x ys

/-- A reference to a module or `None` in an attribute: its number, or `"other"` for a module the
outcome does not list. -/
def encBind (order : List Nat) : Option Nat → Json
  | none => .null
  | some m => if order.contains m then toJson (order.idxOf m) else toJson "other"

def insertSortedBy (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertSortedBy lt x ys

def encMod (h : Heap) (order : List Nat) (m : Nat) : Json :=
  let o := h.mod m
  let binds := (o.bound.foldr (insertSortedBy fun a b => decide (a.1 < b.1)) []).map fun (k, v) =>
    Json.arr #[toJson k, encBind order v]
  Json.mkObj [("name", encVal o.name), ("path", toJson o.path), ("spec", encSpec h o.spec),
    ("all", match o.all with | some l => Json.arr (l.map encVal).toArray | none => .null),
    ("attrs", toJson (o.attrs.foldr insertSorted [])), ("loader", toJson o.loaderSet),
    ("package", encVal o.package),
    ("file", match o.file with | some v => encVal v | none => toJson "absent"),
    ("binds", Json.arr binds.toArray)]

/-- What a call returns: a module reference (`none` is C `NULL`), or the spec `_find_spec`
found (`none` is `None`). -/
inductive Ret where
  | mod (v : Option (Option Nat))
  | spec (s : Option Nat)
  | str (s : String)

def encOutcome (name : String) (r : Res Ret) : Json :=
  let h := r.heap
  let resRefs := match r.val with | .ok (.mod (some (some m))) => [m] | _ => []
  let order := firstSeen [] (resRefs ++ h.modules.filterMap (·.2))
  let val := match r.val with
    | .ok (.mod none) => Json.mkObj [("ok", toJson "NULL")]
    | .ok (.mod (some v)) => Json.mkObj [("ok", encRef order v)]
    | .ok (.spec none) => Json.mkObj [("ok", .null)]
    | .ok (.str s) => Json.mkObj [("ok", Json.mkObj [("str", toJson s)])]
    | .ok (.spec (some s)) =>
      let modspec := match h.get? name with
        | some (some m) => (h.mod m).spec == SpecAttr.spec s
        | _ => false
      Json.mkObj [("ok", Json.mkObj [("spec", encSpecObj (h.spec s)), ("modspec", toJson modspec)])]
    | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg),
        ("name", match e.name with | some n => toJson n | none => .null)]
  Json.mkObj [("val", val),
    ("warns", Json.arr (r.warns.map fun (c, m) => Json.arr #[toJson c, toJson m]).toArray),
    ("modules", Json.arr (h.modules.map fun (k, v) => Json.arr #[toJson k, encRef order v]).toArray),
    ("objs", Json.arr (order.map (encMod h order)).toArray),
    ("lazy", toJson (h.lazy.foldr insertSorted []))]

def diffFuel : Nat := 40

def getOwner (j : Json) : Except String (Option Nat) :=
  if j.isNull then pure none else some <$> j.getNat?

/-- `_has_deadlocked` on a graph `[[tid, [owner...]]...]`: the answer and `seen_ids` after. -/
def runDeadlock (j : Json) : Except String Json := do
  let graph ← (← (← j.getObjVal? "graph").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← (a.getD 0 .null).getNat?), ← (← (a.getD 1 .null).getArr?).toList.mapM getOwner)
  let target ← (← j.getObjVal? "target").getNat?
  let seen ← (← (← j.getObjVal? "seen").getArr?).toList.mapM fun x => some <$> x.getNat?
  let cands ← (← (← j.getObjVal? "cands").getArr?).toList.mapM getOwner
  match Deadlock.hasDeadlocked graph target 50 seen cands with
  | none => throw "deadlock fuel"
  | some (b, s) =>
    let ids := (s.filterMap id).foldr (insertSortedBy fun a b => decide (a < b)) []
    return Json.mkObj [("ok", Json.arr #[toJson b, toJson ids.eraseDups])]

def run (fn : String) (j : Json) : Except String Json := do
  if fn == "zl_load" then return ← ZipLoad.runLoad j
  if fn == "deadlock" then return ← runDeadlock j
  if Run.Diff.runpyFns.contains fn then return ← Run.Diff.runCase fn j
  if Zip.zipFns.contains fn then return ← Zip.runZip fn j
  if Zip.Mend.zmFns.contains fn then return ← Zip.Mend.runMend fn j
  if Rsrc.resFns.contains fn then return ← Rsrc.runRes fn j
  if Meta.metaFns.contains fn then return ← Meta.runMeta fn j
  if Meta.mdsFns.contains fn then return ← Meta.runMds j
  if Meta.md2Fns.contains fn then return ← Meta.runMd2 fn j
  if utilFns.contains fn then return ← runUtil fn j
  if Ext.extFns.contains fn then return ← Ext.runExt fn j
  if Ext.ext2Fns.contains fn then return ← Ext.runExt2 fn j
  if Ext.ext3Fns.contains fn then return ← Ext.runExt3 fn j
  if fn == "locks" || fn == "wvd" then return ← Locks.runLocks fn j
  if ["wrap", "biexec", "fzexec", "fzfind", "sfm", "hfl2", "fixup", "load"].contains fn then
    return ← Spec.runBoot fn j
  if ["msinit", "mrfs", "modrepr", "builtin", "frozen", "speceq", "objname", "verbose", "sfl", "isinit", "newmod", "resolvefn", "frozmeth", "lockrepr", "initattrs", "exec"].contains fn then return ← Spec.runSpec fn j
  if ["pack", "unpack", "classify", "vts", "vhash", "tspyc", "hashpyc", "compile"].contains fn then
    return ← Pyc.runPyc fn j
  if ["mb_join", "mb_split", "mb_sanity"].contains fn then return ← CachePath.runSmall fn j
  if ["cfs", "sfc", "getsrc", "getcached", "speccached"].contains fn then
    return ← CachePath.runCache fn j
  let init ← (← (← j.getObjVal? "init").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← (a.getD 0 .null).getStr?), a.getD 1 .null)
  let metaJ ← j.getObjVal? "meta"
  let mp ← if metaJ.isNull then pure none else some <$> (← metaJ.getArr?).toList.mapM getFinder
  let env := mkEnv mp
  let name ← getVal (← j.getObjVal? "name")
  let nameS := match name with | .str s => s | _ => ""
  let lazy ← match j.getObjVal? "lazy" with
    | .ok l => (← l.getArr?).toList.mapM (·.getStr?)
    | .error _ => pure []
  let call : M Ret ← match fn with
    | "getmodule" => pure (Ret.mod <$> pyImportGetModule nameS)
    | "lazysub" => pure ((Ret.mod ∘ some) <$> findAndLoadLazySubmodule env (pyKnot env diffFuel) nameS)
    | "findspec" => pure (Ret.spec <$> findSpec env nameS none)
    | "ufind" =>
      let pkg ← getVal (← j.getObjVal? "package")
      pure (Ret.spec <$> utilFindSpec env diffFuel name pkg)
    | "ufsfp" => pure (Ret.spec <$> findSpecFromPath env nameS none)
    | "impmod" =>
      let pkg ← getVal (← j.getObjVal? "package")
      pure ((Ret.mod ∘ some) <$> importModule env diffFuel name pkg)
    | "uresolve" =>
      let pkg ← getVal (← j.getObjVal? "package")
      pure (Ret.str <$> utilResolveName name pkg)
    | "machga" =>
      pure ((fun a => Ret.str (match a with | .debug => "debug" | .optimized => "optimized"))
        <$> machineryGetattr name)
    | "fromlist" =>
      let key ← (← j.getObjVal? "key").getStr?
      let fl ← getVals (← j.getObjVal? "fromlist")
      let rec_ ← (← j.getObjVal? "recursive").getBool?
      pure (do
        let m ← sysModulesItem key
        match m with
        | some m => (Ret.mod ∘ some ∘ some) <$> handleFromlist (pyKnot env diffFuel) m fl rec_
        | none => raise .unreachable)
    | _ =>
      let globals ← getGlobals ((j.getObjVal? "globals").toOption.getD (.str "absent"))
      let flJ ← j.getObjVal? "fromlist"
      let fromlist ← if flJ.isNull then pure none else some <$> getVals flJ
      let level ← (← j.getObjVal? "level").getInt?
      match fn with
      | "c" => pure ((Ret.mod ∘ some) <$> builtinsImport env diffFuel name globals fromlist level)
      | "py" => pure ((Ret.mod ∘ some) <$> importlibImport env diffFuel name globals fromlist level)
      | o => throw s!"unknown fn {o}"
  let h0 : Heap := { modules := [], mods := [], specs := [], lazy }
  let r0 := setup init h0
  let r := call r0.heap
  return Json.mkObj [("ok", encOutcome nameS r)]

def handler : Handler := fun fn j => some (run fn j)

end PyLean.ImportSys
