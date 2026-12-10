import PyLean.DiffCore
import PyLean.ImportSys.ExtFs
import PyLean.ImportSys.ExtLoad
import PyLean.ImportSys.ExtPath
import PyLean.ImportSys.ExtBless
import PyLean.ImportSys.ExtFinder
import PyLean.ImportSys.CacheDiff

/-!
Differential-testing handlers for `ImportSys/Ext*.lean` (`difftest/importsys_ext.py`). A
scripted outcome is a JSON value, or `{"raise": CLS}` for `CLS('boom')`.
-/

namespace PyLean.ImportSys.Ext

open Lean PyLean.Diff PyLean.ImportSys PyLean.ImportSys.CachePath

def boomE (cls : String) : Exc := { cls, msg := "boom" }

/-- A scripted outcome decoded by `dec`. -/
def getOutcome {α : Type} (dec : Json → Except String α) (j : Json) : Except String (PyE α) :=
  match j.getObjVal? "raise" with
  | .ok c => do pure (.error (boomE (← c.getStr?)))
  | .error _ => do pure (.ok (← dec j))

def getU (j : Json) : Except String UStr := do pure (u (← j.getStr?))

def getFS (j : Json) : Except String FS := do
  let table ← (← (← j.getObjVal? "stat").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← getU (a.getD 0 .null)), ← getOutcome (·.getNat?) (a.getD 1 .null))
  let cwd ← getOutcome getU (← j.getObjVal? "cwd")
  pure { stat := fun p => match table.find? (·.1 == p) with
          | some (_, o) => o.map fun m => { mode := m, mtime := 0 }
          | none => .error (boomE "FileNotFoundError")
         getcwd := cwd }

def encR {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def runWatomic (j : Json) : Except String Json := do
  let path ← getU (← j.getObjVal? "path")
  let mj ← j.getObjVal? "mode"
  let mode ← if mj.isNull then pure 438 else mj.getNat?
  let unit : Json → Except String Unit := fun _ => pure ()
  let o k := do getOutcome unit (← j.getObjVal? k)
  let oo ← o "open"
  let ow ← o "write"
  let orr ← o "replace"
  let ou ← o "unlink"
  let w : WFS := { open_ := fun _ _ => oo, write := ow, replace := fun _ _ => orr,
                   unlink := fun _ => ou }
  -- `id(path)` is not known here: the handler uses 0 and writes the temporary name as `<T>`.
  let tmp := path ++ [DOT] ++ natStr 0
  let nm : UStr → Json := fun p => if p == tmp then toJson "<T>" else toJson (ofU p)
  let (log, r) := writeAtomic w path 0 mode
  let encOp : WOp → Json
    | .open_ p m => Json.arr #[toJson "open", nm p, toJson (7 : Nat), toJson m]
    | .write => Json.arr #[toJson "write"]
    | .replace a b => Json.arr #[toJson "replace", nm a, nm b]
    | .unlink a => Json.arr #[toJson "unlink", nm a]
  return Json.mkObj [("ok", Json.arr #[Json.arr (log.map encOp).toArray,
    encR (fun _ => Json.null) r])]

def runFs (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "relax" =>
    let plat ← (← j.getObjVal? "plat").getStr?
    let ig ← (← j.getObjVal? "ig").getBool?
    let env ← (← (← j.getObjVal? "env").getArr?).toList.mapM fun kv => do
      let a ← kv.getArr?
      let t ← (a.getD 0 .null).getStr?
      let k ← (a.getD 1 .null).getStr?
      pure (if t == "b" then EnvKey.bytes k else EnvKey.str k)
    return Json.mkObj [("ok", toJson (relaxCase (makeRelaxCase plat) ig (env.contains ·)))]
  | "watomic" => runWatomic j
  | _ =>
    let fs ← getFS j
    let p ← getU (← j.getObjVal? "path")
    match fn with
    | "isfile" => return encR toJson (pathIsfile fs p)
    | "isdir" => return encR toJson (pathIsdir fs p)
    | "ismode" => return encR toJson (pathIsModeType fs p (← (← j.getObjVal? "mode").getNat?))
    | "calcmode" => return encR toJson (calcMode fs p)
    | "abspath" => return encR (toJson ∘ ofU) (pathAbspathFs fs p)
    | o => throw s!"unknown fn {o}"

/-- `res_n`: an `ImportError` is a value carrying its `name`. -/
def encN {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e =>
    if e.cls = "ImportError" || e.cls = "ModuleNotFoundError" then
      Json.mkObj [("ok", Json.mkObj [("raised", toJson e.cls), ("msg", toJson e.msg),
        ("name", match e.name with | some n => toJson n | none => .null)])]
    else Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

/-- A value as `pyval` builds it: str, int, None, `{"ns0": 1}`, `{"ns": v}`. -/
partial def getV (j : Json) : Except String Val :=
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => .int <$> j.getInt?
  | _ => match j.getObjVal? "ns" with
    | .ok p => .ns <$> getV p
    | .error _ => pure .ns0

def getStrOut (j : Json) : Except String (PyE String) := getOutcome (·.getStr?) j
def getBytesOut (j : Json) : Except String (PyE Bytes) :=
  getOutcome (fun a => do (← a.getArr?).toList.mapM (·.getNat?)) j

def encWOp (nm : UStr → Json) : WOp → Json
  | .open_ p m => Json.arr #[toJson "open", nm p, toJson (7 : Nat), toJson m]
  | .write => Json.arr #[toJson "write"]
  | .replace a b => Json.arr #[toJson "replace", nm a, nm b]
  | .unlink a => Json.arr #[toJson "unlink", nm a]

def runSetData (j : Json) : Except String Json := do
  let path ← getU (← j.getObjVal? "path")
  let mode ← (← j.getObjVal? "mode").getNat?
  let fs ← getFS j
  let mk ← (← (← j.getObjVal? "mkdir").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← getU (a.getD 0 .null)), ← getOutcome (fun _ => pure ()) (a.getD 1 .null))
  let mkdir : UStr → PyE Unit := fun p => match mk.find? (·.1 == p) with
    | some (_, o) => o
    | none => .ok ()
  let unit : Json → Except String Unit := fun _ => pure ()
  let o k := do getOutcome unit (← j.getObjVal? k)
  let oo ← o "open"
  let ow ← o "write"
  let orr ← o "replace"
  let ou ← o "unlink"
  let w : WFS := { open_ := fun _ _ => oo, write := ow, replace := fun _ _ => orr,
                   unlink := fun _ => ou }
  let tmp := path ++ [DOT] ++ natStr 0
  let nm : UStr → Json := fun p => if p == tmp then toJson "<T>" else toJson (ofU p)
  let (log, r) := sflSetData fs mkdir w path 0 mode
  let encOp : SOp → Json
    | .mkdir p => Json.arr #[toJson "mkdir", toJson (ofU p)]
    | .w op => encWOp nm op
  return Json.mkObj [("ok", Json.arr #[Json.arr (log.map encOp).toArray,
    encR (fun _ => Json.null) r])]

/-- `hash(v)` for the values the `flhash` cases use: small ints hash to themselves except
`hash(-1) == -2`; a `SimpleNamespace` is unhashable. -/
def hashV : Val → PyE Int
  | .int n => pure (if n = -1 then -2 else n)
  | .ns _ | .ns0 => throw (.typeError "unhashable type: 'types.SimpleNamespace'")
  | _ => throw { cls := "<not generated>", msg := "" }

def runLoad (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  match fn with
  | "checkname" =>
    let sn ← getOutcome getV (← f "name")
    let sn2 ← getOutcome getV (← f "name2")
    let sp ← getStrOut (← f "path")
    let arg ← f "arg"
    let name ← if arg.isNull then pure none else some <$> arg.getStr?
    return encN toJson (getFilename sn sn2 sp name)
  | "lbispkg" =>
    let g ← getOutcome getU (← f "fn_ret")
    return encR toJson (lbIsPackage g (← getU (← f "fullname")))
  | "extispkg" =>
    let p ← getOutcome getU (← f "path")
    let sfx ← (← (← f "sfx").getArr?).toList.mapM getU
    return encR toJson (extIsPackage p sfx)
  | "lbexec" =>
    let mn ← getOutcome getV (← f "mname")
    let code ← getOutcome (fun c => if c.isNull then pure none else some <$> c.getStr?) (← f "code")
    let md ← getOutcome (fun _ => pure ()) (← f "mdict")
    let exec : String → Unit → PyE Unit := fun c _ =>
      if c == "ok" then pure () else throw (.valueError "boom")
    return encR (fun _ => Json.null) (lbExecModule mn mn (fun _ => code) md exec)
  | "pathstats" =>
    let pmJ ← f "pm"
    let pm : PyE Int ← if pmJ == toJson "default" then pure slPathMtime
      else getOutcome (·.getInt?) pmJ
    return encR (fun d => Json.mkObj (d.map fun (k, v) => (k, toJson v))) (slPathStats pm)
  | "sflpathstats" =>
    let table ← (← (← f "stat").getArr?).toList.mapM fun kv => do
      let a ← kv.getArr?
      pure ((← getU (a.getD 0 .null)), ← getOutcome (·.getInt?) (a.getD 1 .null))
    let fs : FS := { stat := fun p => match table.find? (·.1 == p) with
                       | some (_, o) => o.map fun m => { mode := 0, mtime := m, size := 7 }
                       | none => .error (boomE "FileNotFoundError")
                     getcwd := .ok [] }
    return encR (fun (m, sz) => Json.mkObj [("mtime", toJson m), ("size", toJson sz)])
      (sflPathStats fs (← getU (← f "path")))
  | "cachebc" =>
    let sd ← getOutcome pure (← f "sd")
    let sp ← getU (← f "sp")
    let bp ← getU (← f "bp")
    let data : Bytes := [100]
    let call (p : UStr) (d : Bytes) (m : Json) : Json :=
      Json.arr #[toJson (ofU p), toJson d, m]
    if (← (← f "sfl").getBool?) then
      let fs ← getFS j
      -- the recorded call is part of the result: run the model with a `set_data` that returns
      -- the call and the scripted outcome
      let r := sflCacheBytecode fs (fun p d m => pure (call p d (toJson m))) sp bp data
      return match r with
        | .error e => Json.mkObj [("ok", Json.arr #[Json.arr #[], encR (fun (_ : Unit) => Json.null) (.error e)])]
        | .ok c => Json.mkObj [("ok", Json.arr #[Json.arr #[c], encR id sd])]
    else
      let r := slCacheBytecode (fun p d => pure (call p d .null)) sp bp data
      return match r with
        | .error e => Json.mkObj [("ok", Json.arr #[Json.arr #[], encR (fun (_ : Unit) => Json.null) (.error e)])]
        | .ok c => Json.mkObj [("ok", Json.arr #[Json.arr #[c], encR id sd])]
  | "setdata" => runSetData j
  | "getsource" =>
    let g ← getOutcome getU (← f "fn_ret")
    let d ← getBytesOut (← f "data")
    let hex (b : Nat) : String :=
      let h := Nat.toDigits 16 b
      String.ofList (if h.length < 2 then '0' :: h else h)
    let decode : Bytes → PyE String := fun b =>
      if b == [98, 97, 100] then throw (.valueError "boom-decode")
      else pure ("decoded:" ++ String.join (b.map hex))
    return encN toJson (slGetSource g (fun _ => d) decode (← (← f "fullname").getStr?))
  | "slessgc" =>
    let g ← getStrOut (← f "fn_ret")
    let d ← getBytesOut (← f "dret")
    let lo ← getOutcome (·.getStr?) (← f "loads")
    let loads : Bytes → PyE Pyc.Loaded := fun _ => lo.map fun k =>
      if k == "code" then .code "orig" else .other "int"
    return encN (fun | .code fnm => toJson fnm | .other tp => toJson tp)
      (slessGetCode g (fun _ => d) loads (← (← f "fullname").getStr?))
  | "fleq" =>
    -- each loader: `__init__` on a fresh instance, extra attribute stores, and for the first
    -- optionally `__init__` run again on it
    let xs (key : String) : Except String (List (String × Val)) := do
      (← (← f key).getArr?).toList.mapM fun kv => do
        let a ← kv.getArr?
        pure ((← (a.getD 0 .null).getStr?), ← getV (a.getD 1 .null))
    let a := (← xs "x1").foldl (fun o (k, v) => setAttr o k v)
      (flInit (← (← f "c1").getNat?) (← getV (← f "n1")) (← getV (← f "p1")))
    let re ← f "re"
    let a ← if re.isNull then pure a else do
      let r ← re.getArr?
      pure (flInitOn a (← getV (r.getD 0 .null)) (← getV (r.getD 1 .null)))
    let b := (← xs "x2").foldl (fun o (k, v) => setAttr o k v)
      (flInit (← (← f "c2").getNat?) (← getV (← f "n2")) (← getV (← f "p2")))
    return Json.mkObj [("ok", Json.arr #[toJson (flEq a b),
      Json.arr (a.dict.map fun (k, v) => Json.arr #[toJson k, toJson v.repr]).toArray])]
  | "getdata" =>
    -- the fake readers prefix the data with the branch and the argument they got
    let cls ← (← f "cls").getNat?
    let kind ← (← f "path").getStr?
    let rd ← getBytesOut (← f "read")
    let bs (s : String) : Bytes := s.toList.map Char.toNat
    let strOf : String → PyE String := fun k =>
      if k == "s" then pure "a/b" else if k == "b" then pure "b'a/b'"
      else if k == "i" then pure "3" else throw (.valueError "boom-str")
    let reprOf : String → String := fun k =>
      if k == "s" then "'a/b'" else if k == "b" then "b'a/b'" else if k == "i" then "3"
      else "<Bad>"
    let openCode : String → PyE Bytes := fun s => rd.map (bs ("O" ++ s ++ "|") ++ ·)
    let fileIO : String → PyE Bytes := fun k => rd.map (bs ("F" ++ reprOf k ++ "r|") ++ ·)
    return encR toJson (flGetData (cls ∈ [1, 2, 3]) strOf openCode fileIO kind)
  | "flhash" =>
    let sn ← getOutcome getV (← f "name")
    let sp ← getOutcome getV (← f "path")
    return encR toJson (flHash hashV sn sp)
  | o => throw s!"unknown fn {o}"

/-! ### `PathFinder`, `NamespacePath` -/

def getPE (j : Json) : Except String PEntry :=
  match j.getStr? with
  | .ok s => pure (.str s)
  | .error _ => .int <$> j.getInt?

def getPList (j : Json) : Except String (List PEntry) := do (← j.getArr?).toList.mapM getPE

def encPE : PEntry → Json
  | .str s => toJson s
  | .int n => toJson n

def encPList (l : List PEntry) : Json := Json.arr (l.map encPE).toArray

def harnessE : Exc := { cls := "<harness>", msg := "" }

/-- A scripted spec: `null`, `{"raise": C}`, or `{"loader": l, "ssl": list|null}`. -/
def decSpec (fullname : String) (j : Json) : PyE (Option SpecR) :=
  match (do
    if j.isNull then return (.ok none : PyE (Option SpecR))
    match j.getObjVal? "raise" with
    | .ok c => return .error (boomE (← c.getStr?))
    | .error _ =>
      let lj ← j.getObjVal? "loader"
      let loader ← if lj.isNull then pure none else some <$> lj.getNat?
      let sj ← j.getObjVal? "ssl"
      let ssl ← if sj.isNull then pure none else some <$> getPList sj
      return .ok (some { name := fullname, loader, ssl, origin := some "o" }) : Except String _) with
  | .ok r => r
  | .error _ => .error harnessE

def decFid (j : Json) : PyE (Option Nat) :=
  match (do
    if j.isNull then return (.ok none : PyE (Option Nat))
    match j.getObjVal? "raise" with
    | .ok c => return .error (boomE (← c.getStr?))
    | .error _ => return .ok (some (← j.getNat?)) : Except String _) with
  | .ok r => r
  | .error _ => .error harnessE

def getM (j : Json) : Except String (List (String × ModV)) := do
  (← j.getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    let k ← (a.getD 0 .null).getStr?
    let v := a.getD 1 .null
    if v.isNull then pure (k, ModV.none) else
      match v.getObjVal? "nsid" with
      | .ok i => pure (k, ModV.ns (← i.getNat?))
      | .error _ =>
        let p ← v.getObjVal? "path"
        if p.isNull then pure (k, ModV.mod none) else pure (k, ModV.mod (some (← getPList p)))

/-- A heap `NamespacePath`: `{name, path, last, le, finder}` (`finder` null: `_get_spec`). -/
def getNP (j : Json) : Except String NP := do
  let fj ← j.getObjVal? "finder"
  pure { name := ← (← j.getObjVal? "name").getStr?, path := ← getPList (← j.getObjVal? "path"),
         lastParent := ← getPList (← j.getObjVal? "last"), lastEpoch := ← (← j.getObjVal? "le").getNat?,
         finder := ← if fj.isNull then pure none else some <$> fj.getNat? }

/-- A `path` argument: a list, or `{"nsid": k}`. -/
def getPathArg (j : Json) : Except String PathArg :=
  match j.getObjVal? "nsid" with
  | .ok i => do pure (.ns (← i.getNat?))
  | .error _ => do pure (.list (← getPList j))

def getSt (j : Json) : Except String St := do
  let hj ← j.getObjVal? "hooks"
  let hooks ← if hj.isNull then pure none else
    some <$> (← hj.getArr?).toList.mapM (·.getNat?)
  let cache ← (← (← j.getObjVal? "cache").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    let v := a.getD 1 .null
    pure ((← (a.getD 0 .null).getStr?), ← if v.isNull then pure none else some <$> v.getNat?)
  let nps ← (← (← j.getObjVal? "nps").getArr?).toList.mapM fun kv => do
    let a ← kv.getArr?
    pure ((← (a.getD 0 .null).getNat?), ← getNP (a.getD 1 .null))
  pure { hooks, cache, modules := ← getM (← j.getObjVal? "mods"),
         sysPath := ← getPList (← j.getObjVal? "syspath"), epoch := ← (← j.getObjVal? "epoch").getNat?,
         nps }

/-- A scripted path finder: the script entry chosen by the parent path's length. -/
def scriptPf (script : Array Json) : String → List PEntry → M (Option SpecR) := fun name pp s =>
  let o := script.getD (pp.length % script.size) .null
  match o.getObjVal? "bump" with
  | .ok _ => (decSpec name ((o.getObjVal? "r").toOption.getD .null), { s with epoch := s.epoch + 1 })
  | .error _ => (decSpec name o, s)

def outM {α : Type} (r : PyE α) : M α := fun s => (r, s)

def getEnv (j : Json) : Except String Env := do
  let hs ← j.getObjVal? "hooks_s"
  let fs ← j.getObjVal? "finders"
  let cwd ← getOutcome (·.getStr?) (← j.getObjVal? "cwd")
  let metaO ← getOutcome (fun _ => pure ()) (← j.getObjVal? "meta")
  let hook : Nat → String → M (Option Nat) := fun h path s =>
    let sc := (hs.getObjVal? (toString h)).toOption.getD (Json.mkObj [])
    let poke := ((sc.getObjVal? "poke").toOption.bind (·.getBool?.toOption)).getD false
    let s := if poke then { s with cache := dictSet s.cache "/poke" none } else s
    let o := ((sc.getObjVal? "paths").toOption.bind (·.getObjVal? path |>.toOption)).getD
      (Json.mkObj [("raise", toJson "ImportError")])
    (decFid o, s)
  let fscript (f : Nat) : Json := (fs.getObjVal? (toString f)).toOption.getD (Json.mkObj [])
  let findSpec : Nat → String → M (Option SpecR) := fun f fullname s =>
    (decSpec fullname ((fscript f).getObjVal? "spec" |>.toOption.getD .null), s)
  let inval : Nat → Option (M Unit) := fun f =>
    let ij := ((fscript f).getObjVal? "inval").toOption.getD .null
    if ij.isNull then none
    else if ij == toJson "ok" then some (pure ())
    else if ij == toJson "pop" then some fun s => (.ok (), { s with cache := s.cache.filter (·.1 != "/a") })
    else some (M.throw (match ij.getObjVal? "raise" with
      | .ok c => boomE (c.getStr?.toOption.getD "")
      | .error _ => harnessE))
  let warnErr := ((j.getObjVal? "warnerr").toOption.bind (·.getBool?.toOption)).getD false
  let upf ← j.getObjVal? "upf"
  let pathFinder : Nat → String → List PEntry → M (Option SpecR) := fun f =>
    scriptPf (((upf.getObjVal? (toString f)).toOption.bind (·.getArr?.toOption)).getD #[.null])
  pure { hook, findSpec, inval, getcwd := outM cwd, metaInval := outM metaO,
         warn := fun msg => if warnErr then M.throw { cls := "ImportWarning", msg } else warnRecord msg,
         pathFinder }

def encSpecR (sp : SpecR) : Json :=
  Json.mkObj [("name", toJson sp.name), ("loader", match sp.loader with | some l => toJson l | none => .null),
    ("ssl", match sp.ssl with | some l => encPList l | none => .null),
    ("origin", match sp.origin with | some o => toJson o | none => .null)]

def encNP (np : NP) : Json :=
  Json.mkObj [("name", toJson np.name), ("path", encPList np.path), ("last", encPList np.lastParent),
    ("le", toJson np.lastEpoch)]

def encFS : FSRes → Json
  | .none => .null
  | .found sp => Json.mkObj [("found", encSpecR sp)]
  | .ns name np => Json.mkObj [("ns", toJson name), ("origin", .null), ("np", encNP np)]

def encFid : Option Nat → Json
  | some f => toJson f
  | none => .null


def runNpOps (E : Env) (pf : String → List PEntry → M (Option SpecR)) :
    List Json → St → NP → Except String (List Json × St × NP)
  | [], s, np => pure ([], s, np)
  | op :: ops, s, np => do
    let a ← op.getArr?
    let k ← (a.getD 0 .null).getStr?
    let arg (i : Nat) := a.getD i .null
    let (r, s, np) : Json × St × NP ← match k with
      | "iter" | "len" | "contains" =>
        let (res, s') := recalc E pf np s
        match res with
        | .error e => pure (encN (fun (_ : Unit) => Json.null) (.error e), s', np)
        | .ok (p, np') =>
          if k == "iter" then pure (Json.mkObj [("ok", encPList p)], s', np')
          else if k == "len" then pure (Json.mkObj [("ok", toJson p.length)], s', np')
          else do
            let item ← getPE (arg 1)
            pure (Json.mkObj [("ok", toJson (p.contains item))], s', np')
      | "get" =>
        let (res, s') := npGetitem E pf np (← (arg 1).getInt?) s
        match res with
        | .error e => pure (encN (fun (_ : Unit) => Json.null) (.error e), s', np)
        | .ok (v, np') => pure (encN encPE v, s', np')
      | "set" =>
        match npSetitem np (← (arg 1).getInt?) (← getPE (arg 2)) with
        | .ok np' => pure (Json.mkObj [("ok", .null)], s, np')
        | .error e => pure (encN (fun (_ : Unit) => Json.null) (.error e), s, np)
      | "append" => pure (Json.mkObj [("ok", .null)], s, npAppend np (← getPE (arg 1)))
      | "repr" => pure (Json.mkObj [("ok", toJson (npRepr np))], s, np)
      | "bump" => pure (Json.mkObj [("ok", .null)], { s with epoch := s.epoch + 1 }, np)
      | "mod" =>
        let name ← (arg 1).getStr?
        let v := arg 2
        let mods ← if v == toJson "del" then pure (s.modules.filter (·.1 != name))
          else if v.isNull then pure (dictSet s.modules name ModV.none)
          else match v.getObjVal? "nsid" with
            | .ok i => do pure (dictSet s.modules name (ModV.ns (← i.getNat?)))
            | .error _ => do pure (dictSet s.modules name (ModV.mod (some (← getPList v))))
        pure (Json.mkObj [("ok", .null)], { s with modules := mods }, np)
      | "syspath" => pure (Json.mkObj [("ok", .null)], { s with sysPath := ← getPList (arg 1) }, np)
      | o => throw s!"unknown op {o}"
    let (rs, s, np) ← runNpOps E pf ops s np
    pure (r :: rs, s, np)

def runPf (fn : String) (j : Json) : Except String Json := do
  let s0 ← getSt j
  let E ← getEnv j
  let (r, s) : Json × St ← match fn with
    | "pfind" =>
      let pj ← j.getObjVal? "path"
      let path ← if pj.isNull then pure none else some <$> getPathArg pj
      let (r, s) := pfFindSpec E (← (← j.getObjVal? "fullname").getStr?) path s0
      pure (encN encFS r, s)
    | "phooks" =>
      let (r, s) := pathHooks E (← (← j.getObjVal? "arg").getStr?) s0
      pure (encN encFid r, s)
    | "pcache" =>
      let (r, s) := pathImporterCache E (← (← j.getObjVal? "arg").getStr?) s0
      pure (encN encFid r, s)
    | "pinval" =>
      let (r, s) := pfInvalidateCaches E s0
      pure (encN (fun (_ : Unit) => Json.null) r, s)
    | "np" =>
      let pf := scriptPf (← (← j.getObjVal? "pf").getArr?)
      let name ← (← j.getObjVal? "name").getStr?
      let (r, s) := npInit E name (← getPList (← j.getObjVal? "path")) s0
      match r with
      | .error e => pure (encN (fun (_ : Unit) => Json.null) (.error e), s)
      | .ok np =>
        let (outs, s, np) ← runNpOps E pf (← (← j.getObjVal? "ops").getArr?).toList s np
        pure (Json.mkObj [("ok", Json.arr #[Json.arr outs.toArray, encNP np])], s)
    | o => throw s!"unknown fn {o}"
  let cache := Json.arr (s.cache.map fun (k, v) => Json.arr #[toJson k, encFid v]).toArray
  let heap := Json.arr (s.nps.map fun (k, np) => Json.arr #[toJson k, encNP np]).toArray
  return Json.mkObj [("ok", Json.arr #[r, cache, toJson s.warns, toJson s.epoch, heap])]

def pfFns : List String := ["pfind", "phooks", "pcache", "pinval", "np"]

/-! ### `_bless_my_loader` -/

/-- A scripted truth value: a bool, or `{"raise": C}` / `{"badbool": C}` (`bool()` raises). -/
def getBoolOut (j : Json) : PyE Bool :=
  match j.getBool? with
  | .ok b => .ok b
  | .error _ =>
    match (j.getObjVal? "raise").toOption <|> (j.getObjVal? "badbool").toOption with
    | some c => .error (boomE (c.getStr?.toOption.getD ""))
    | none => .error harnessE

def runBless (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let objs ← f "objs"
  let o (i : Nat) (k : String) : Json :=
    ((objs.getObjVal? (toString i)).toOption.bind (·.getObjVal? k |>.toOption)).getD .null
  let entry (k : String) : Except String (Option (Option Nat)) := do
    let v ← f k
    if v == toJson "absent" then pure none
    else if v.isNull then pure (some none) else pure (some (some (← v.getNat?)))
  let nj ← f "name"
  let nameIsMain : PyE Bool :=
    if nj == toJson "absent" then .ok false
    else match nj.getStr? with
      | .ok s => .ok (s == "__main__")
      | .error _ => getBoolOut ((nj.getObjVal? "obj").toOption.getD .null)
  let warnErr := ((j.getObjVal? "warnerr").toOption.bind (·.getBool?.toOption)).getD false
  let E : BEnv := {
    nameIsMain
    specLoader := fun i =>
      let l := o i "loader"
      if l.isNull then .ok none
      else match l.getNat? with
        | .ok n => .ok (some n)
        | .error _ => .error (boomE ((l.getObjVal? "raise").toOption.bind (·.getStr?.toOption) |>.getD ""))
    eqTo := fun i t => getBoolOut (o i (if t = .missing then "eqm" else "eqn"))
    ne := fun a b => getBoolOut (((o a "ne").getObjVal? (toString b)).toOption.getD (toJson true))
    warn := fun msg => if warnErr then .error { cls := "DeprecationWarning", msg } else .ok () }
  let g : BGlobals := { loader := ← entry "loader", spec := ← entry "spec" }
  let (ws, r) := blessMyLoader E (← (← f "isdict").getBool?) g
  let encB : BObj → Json
    | .none => .null
    | .missing => toJson "missing"
    | .obj i => toJson i
  return Json.mkObj [("ok", Json.arr #[toJson ws, encR encB r])]

/-! ### `FileFinder` -/

def lookupOut {α : Type} (dec : Json → Except String α) (tbl : Json) (k : UStr) : PyE α :=
  let hit := ((tbl.getArr?.toOption.getD #[]).toList.find? fun kv =>
    ((kv.getArr?.toOption.getD #[]).getD 0 .null) == toJson (ofU k))
  match hit with
  | none => .error (boomE "FileNotFoundError")
  | some kv =>
    let v := (kv.getArr?.toOption.getD #[]).getD 1 .null
    match v.getObjVal? "raise" with
    | .ok c => .error (boomE (c.getStr?.toOption.getD ""))
    | .error _ => match dec v with
      | .ok a => .ok a
      | .error _ => .error harnessE

def encFF (ff : FF) : Json :=
  let srt (l : List UStr) : Json := toJson ((l.map ofU).eraseDups.mergeSort (fun a b => decide (a ≤ b)))
  Json.mkObj [("path", toJson (ofU ff.path)), ("mtime", toJson ff.mtime), ("cache", srt ff.cache),
    ("relaxed", srt ff.relaxed),
    ("loaders", Json.arr (ff.loaders.map fun (s, c) => Json.arr #[toJson (ofU s), toJson c]).toArray),
    ("repr", toJson (ofU (ffRepr ff)))]

def runFFOps (plat : String) (relax : Bool) (gsT : Json) :
    List Json → Json × Json × Option FF → Except String (List Json × Option FF)
  | [], _ => pure ([], none)
  | op :: ops, (st, ls, ff) => do
    let a ← op.getArr?
    let k ← (a.getD 0 .null).getStr?
    let arg (i : Nat) := a.getD i .null
    let o : FFS := {
      fs := { stat := fun p => lookupOut (fun v => do
                pure { mode := ← (← v.getObjVal? "mode").getNat?, mtime := ← (← v.getObjVal? "mtime").getInt? }) st p
              getcwd := (match ls.getObjVal? "__cwd" with
                | .ok c => match c.getStr? with
                  | .ok s => .ok (u s)
                  | .error _ => .error (boomE ((c.getObjVal? "raise").toOption.bind (·.getStr?.toOption) |>.getD ""))
                | .error _ => .error harnessE) }
      listdir := fun p => lookupOut (fun v => do (← v.getArr?).toList.mapM getU) (ls.getObjValD "t") p }
    let curName : UStr := if k == "find" then (match (arg 1).getStr? with
      | .ok s => u s | .error _ => []) else []
    let gs : FFGetSpec := fun cls fn path smsl tgt =>
      (lookupOut (fun v => pure v) gsT path).map fun v =>
        if v.isNull then none
        else if fn != curName then some 999
        else some (cls * 2 + (if smsl.isSome then 1 else 0) + 100 * tgt.getD 0)
    let details : Except String (List (Nat × List UStr)) := do
      (← (arg 2).getArr?).toList.mapM fun d => do
        let da ← d.getArr?
        pure ((← (da.getD 0 .null).getNat?), ← (← (da.getD 1 .null).getArr?).toList.mapM getU)
    let (r, st, ls, ff) : Json × Json × Json × Option FF ← match k, ff with
      | "init", _ =>
        match ffInit o.fs (← getU (arg 1)) (← details) with
        | .ok f => pure (Json.mkObj [("ok", encFF f)], st, ls, some f)
        | .error e => pure (encN (fun (_ : Unit) => Json.null) (.error e), st, ls, ff)
      | "hook", _ =>
        match ffPathHook o.fs (← details) (← getU (arg 1)) with
        | .ok f => pure (Json.mkObj [("ok", encFF f)], st, ls, some f)
        | .error e => pure (Json.mkObj [("ok", Json.mkObj [("raised", toJson e.cls), ("msg", toJson e.msg),
            ("path", match e.path with | some p => toJson p | none => .null)])], st, ls, ff)
      | "find", some f =>
        let tgt : Option Nat := match (arg 2).getNat? with | .ok n => some n | .error _ => none
        let (res, f') := ffFindSpec o plat relax gs tgt f (← getU (arg 1))
        let enc : FFRes → Json
          | .none => .null
          | .spec none => .null
          | .spec (some i) => Json.mkObj [("spec", toJson i)]
          | .ns b => Json.mkObj [("ns", toJson (ofU b))]
        pure (Json.arr #[encN enc res, encFF f'], st, ls, some f')
      | "inval", some f => pure (Json.mkObj [("ok", encFF (ffInvalidate f))], st, ls, some (ffInvalidate f))
      | "setls", _ => pure (Json.mkObj [("ok", .null)], st, arg 1, ff)
      | "setstat", _ => pure (Json.mkObj [("ok", .null)], arg 1, ls, ff)
      | _, _ => pure (.null, st, ls, ff)
    let (rs, ff) ← runFFOps plat relax gsT ops (st, ls, ff)
    pure (r :: rs, ff)

def runFF (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  let (rs, _) ← runFFOps (← (← f "plat").getStr?) (← (← f "relax").getBool?) (← f "gs")
    (← (← f "ops").getArr?).toList (← f "stat", ← f "ls", none)
  return Json.mkObj [("ok", Json.arr rs.toArray)]

def fsFns : List String := ["relax", "isfile", "isdir", "ismode", "calcmode", "abspath", "watomic"]
def loadFns : List String := ["checkname", "lbispkg", "extispkg", "lbexec", "pathstats",
  "sflpathstats", "cachebc", "setdata", "getsource", "slessgc", "fleq", "flhash", "getdata"]
def blessFns : List String := ["bless", "ff"]
def extFns : List String := fsFns ++ loadFns ++ pfFns ++ blessFns

def runExt (fn : String) (j : Json) : Except String Json :=
  if fn == "ff" then runFF j else if blessFns.contains fn then runBless j else if fsFns.contains fn then runFs fn j else if pfFns.contains fn then runPf fn j else runLoad fn j

end PyLean.ImportSys.Ext
