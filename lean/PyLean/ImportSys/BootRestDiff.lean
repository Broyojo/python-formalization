import PyLean.ImportSys.SpecDiff
import PyLean.ImportSys.BootRest

/-!
Differential-testing handlers for `ImportSys/BootRest.lean` (`difftest/importsys_diff.py`,
`run_boot`): `wrap`, `biexec`, `fzexec`, `fzfind`, `sfm`, `hfl2`, `fixup`, `load`. Each builds
the concrete state and callbacks the Python side builds (the stand-in `_imp`, `sys` and
`_load_unlocked`) and runs the generic model on them.
-/

namespace PyLean.ImportSys.Spec

open Lean PyLean.Diff PyLean.ImportSys

/-- `attrs` with `k` set (an existing key keeps its place). -/
def setKV (attrs : List (String × TObj)) (k : String) (v : TObj) : List (String × TObj) :=
  if attrs.any (·.1 == k) then attrs.map fun p => if p.1 == k then (k, v) else p
  else attrs ++ [(k, v)]

def encKVs (attrs : List (String × TObj)) : Json :=
  toJson (attrs.map fun (k, v) => Json.arr #[toJson k, encT v])

def strs (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM (·.getStr?)

def wrapKeysL : List String := ["__module__", "__name__", "__qualname__", "__doc__"]

/-! ### `wrap` -/

def runWrap (j : Json) : Except String Json := do
  -- old: per key `["v", x]`, `["attr"]`, `["err"]`
  let modes ← (← (← j.getObjVal? "old").getArr?).toList.mapM fun p => do
      let a ← p.getArr?
      let k ← (a.getD 0 .null).getStr?
      let m ← (a.getD 1 .null).getArr?
      pure (k, ← (m.getD 0 .null).getStr?, m.getD 1 .null)
  let odict ← (← (← j.getObjVal? "odict").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← (a.getD 0 .null).getStr?), ← getT (a.getD 1 .null))
  let dmode ← (← j.getObjVal? "dmode").getStr?
  let fail ← match j.getObjVal? "fail" with
    | .ok .null => pure none
    | .ok f => do
      let a ← f.getArr?
      pure (some ((← (a.getD 0 .null).getStr?), ← (a.getD 1 .null).getStr?))
    | .error _ => pure none
  let isCls ← (← j.getObjVal? "cls").getBool?
  let mut oldVals : List (String × PyE TObj) := []
  for (k, m, v) in modes do
    let r : PyE TObj := match m with
      | "v" => match getT v with | .ok t => pure t | .error _ => pure .none
      | "attr" => throw (.attrError "w")
      | _ => throw (.valueError "w")
    oldVals := oldVals ++ [(k, r)]
  -- the objects: old, `new.__dict__` (`<dict>` or the class's `<mappingproxy>`), its `update`
  let O : Ops TObj := { tops with getattr := fun x k => match x, k with
    | .str "<old>", "__dict__" =>
      if dmode == "err" then throw (.valueError "w")
      else if dmode == "attr" then throw (.attrError "w") else pure (.ns odict)
    | .str "<old>", k => match oldVals.lookup k with
      | some r => r
      | none => throw (.attrError "w")
    | .str "<dict>", "update" => pure (.str "<update>")
    | .str "<mappingproxy>", "update" =>
      throw (.attrError "'mappingproxy' object has no attribute 'update'")
    | x, k => TObj.getattr x k }
  let W : WrapOps (List (String × TObj)) TObj :=
    { setattr := fun k v s => match fail with
        | some (fk, fm) =>
          if fk == k then (s, throw (if fm == "attr" then .attrError "set" else .valueError "set"))
          else (setKV s k v, pure ())
        | none => (setKV s k v, pure ())
      newDict := fun _ => pure (.str (if isCls then "<mappingproxy>" else "<dict>"))
      call := fun _ od s => match od with
        | .ns kvs => (kvs.foldl (fun s (k, v) => setKV s k v) s, pure ())
        | _ => (s, throw .unreachable) }
  let s0 : List (String × TObj) := if isCls then
      [("__module__", .str "m0"), ("__name__", .str "N"), ("__qualname__", .str "N"),
       ("__doc__", .none)]
    else []
  let (s, r) := wrapG O W (.str "<old>") s0
  let st := if isCls then toJson (wrapKeysL.map fun k =>
      Json.arr #[toJson k, encT ((s.lookup k).getD .none)])
    else encKVs s
  return Json.mkObj [("ok", Json.arr #[encR encT r, st])]

/-! ### `biexec`, `fzexec` -/

def runBiexec (j : Json) : Except String Json := do
  let rv ← j.getObjVal? "r"
  let exb : TObj → SE (List Bool) TObj := fun m s =>
    let s := s ++ [m matches .str "<mod>"]
    match rv with
    | .str "raise" => (s, throw (.valueError "exb"))
    | v => (s, match getT v with | .ok t => pure t | .error _ => pure .none)
  let (seen, r) := builtinExecModule tops exb (.str "<mod>") []
  return Json.mkObj [("ok", Json.arr #[encR encT r, toJson seen])]

/-- The state of an `fzexec` case: the names `get_frozen_object` was called with, and `x` in
the module's dict. -/
def runFzexec (j : Json) : Except String Json := do
  let tbl ← (← j.getObjVal? "table").getObj?
  let table : List (String × String) := tbl.toList.filterMap fun (k, v) =>
    match v.getStr? with | .ok s => some (k, s) | .error _ => none
  let spec ← j.getObjVal? "spec"
  let dictRaise ← (← j.getObjVal? "dict_raise").getBool?
  let specV : Option TObj ← if spec.isNull then pure none else some <$> getT spec
  let O : Ops TObj := { tops with getattr := fun x k => match x, k with
    | .str "<mod>", "__spec__" => match specV with
      | some v => pure v
      | none => throw (.attrError "~module has no attribute '__spec__'")
    | .str "<mod>", "__dict__" =>
      if dictRaise then throw (.valueError "dict") else pure (.str "<moddict>")
    | x, k => TObj.getattr x k }
  let gfo : TObj → SE (List String × Option TObj) TObj := fun n s =>
    match n with
    | .str nm =>
      let s := (s.1 ++ [nm], s.2)
      match table.lookup nm with
      | some k => (s, pure (.str k))
      | none => (s, throw (Exc.importError s!"No such frozen object named {reprStr nm}" (some nm)))
    | o => (s, throw (.typeError
        s!"get_frozen_object() argument 1 must be str, not {clinicTp tops o}"))
  let ex : TObj → TObj → SE (List String × Option TObj) Unit := fun code _ s =>
    match code with
    | .str "x1" => ((s.1, some (.int 1)), pure ())
    | .str "raise" => (s, throw (.valueError "c"))
    | _ => (s, throw (Exc.notFound "No module named 'zq_nope_q'" "zq_nope_q"))
  let ((calls, x), r) := frozenExecModule O gfo ex (.str "<mod>") ([], none)
  let r : PyE TObj := match r with
    | .error e => .error (if e.msg.startsWith "~" then { e with msg := "~" } else e)
    | ok => ok
  return Json.mkObj [("ok", Json.arr #[encRR encT (liftR r), toJson calls,
    if dictRaise then .null else encT (x.getD .none)])]

/-! ### `fzfind` -/

/-- `_SEP` of `FrozenImporter` and of the subclass. -/
abbrev SepSt := Option String × Option String

def runFzfind (j : Json) : Except String Json := do
  let tbl ← (← j.getObjVal? "table").getArr?
  let table ← tbl.toList.mapM fun p => do
    let a ← p.getArr?
    let n ← (a.getD 0 .null).getStr?
    let e := a.getD 1 .null
    if e == Json.str "err" then pure (n, none)
    else do
      let ea ← e.getArr?
      let ip ← (ea.getD 0 .null).getBool?
      let onm := ea.getD 1 .null
      let ov : Option String ← if onm.isNull then pure none else some <$> onm.getStr?
      pure (n, some (ip, ov))
  let sub ← (← j.getObjVal? "sub").getBool?
  let x ← getT (← j.getObjVal? "x")
  let stdlibJ ← j.getObjVal? "stdlib"
  let stdlib : Option String ← if stdlibJ.isNull then pure none else some <$> stdlibJ.getStr?
  let win32 ← (← j.getObjVal? "win32").getBool?
  let sepJ ← j.getObjVal? "sep"
  let sep0 : Option String ← if sepJ.isNull then pure none else some <$> sepJ.getStr?
  let cls : TObj := .ns [("_ORIGIN", if sub then .none else .str "frozen")]
  let F : FrozenFindOps SepSt TObj :=
    { findFrozen := fun n s => match table.lookup n with
        | none => (s, pure none)
        | some none => (s, throw (Exc.importError s!"Excluded frozen object named {reprStr n}" (some n)))
        | some (some e) => (s, pure (some e))
      resolve := fun onm fn ispkg s =>
        let cache := if sub then s.2.orElse fun _ => s.1 else s.1
        let ((f, p), c') := resolveFilename stdlib cache win32 (TObj.asStr onm) (TObj.asStr fn) ispkg
        let s' := if sub then (if cache.isSome then s else (s.1, c')) else (c', s.2)
        let enc : Option String → TObj := fun | some t => .str t | none => .none
        (s', pure (enc f, enc p))
      mkState := fun f o => .ns [("filename", f), ("origname", o)]
      setLS := fun _ _ s => (s, throw .unreachable)
      insertPkg := fun _ _ s => (s, throw .unreachable) }
  let ((s1, s2), r) := frozenFindSpec tops true (fun _ _ _ => throw .unreachable)
    (fun _ _ => throw (.exc .unreachable)) F cls x (sep0, none)
  let enc : FrozenSpec TObj → Json := fun
    | none => .null
    | some (.spec sp) =>
      let ls := match sp.loaderState with
        | .ns [("filename", f), ("origname", o)] => Json.arr #[encT f, encT o]
        | o => encT o
      Json.arr #[encT sp.name, toJson true, encT sp.origin,
        match sp.smsl with | .none => .null | .list xs => toJson (xs.map encT) | .other x => encT x,
        ls, toJson sp.setFileattr, encT sp.cached]
    | some (.file v) => encT v
  return Json.mkObj [("ok", Json.arr #[encRR enc r, toJson [s1, s2]])]

/-! ### `sfm` -/

partial def getSfm (j : Json) : Except String TObj := do
  if (j.getObjVal? "badit").isOk then return .ns [("__badit__", .none)]
  if let .ok o := j.getObjVal? "sfmldr" then
    if o == Json.bool false then return .ldr none false "none" false
    return .ldr (some (← getT o)) false "none" false
  getT j

def encSfmLdr : TObj → Json
  | .ldr o _ _ _ => Json.mkObj [("ldr", match o with | some v => encT v | none => toJson "<none>")]
  | v => encT v

def listOfT : TObj → PyE (List TObj)
  | .list xs => pure xs
  | .str s => pure (s.toList.map fun c => .str c.toString)
  | .ns [("__badit__", _)] => throw (.attrError "iter")
  | o => throw (.typeError s!"'{o.tpName}' object is not iterable")

def runSfm (j : Json) : Except String Json := do
  let items ← (← (← j.getObjVal? "m").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← (a.getD 0 .null).getStr?), ← getSfm (a.getD 1 .null))
  let ga ← (← j.getObjVal? "ga").getBool?
  let loader ← getSfm (← j.getObjVal? "loader")
  let origin ← getSfm (← j.getObjVal? "origin")
  -- `origin == location`: the only same-object comparison here is a `Boom` with itself
  let eq : TObj → TObj → PyE TObj := fun a b => match a, b with
    | .boom, .boom => pure (.bool true)
    | a, b => eqT a b
  let r := specFromModule tops listOfT eq (.mod items ga) loader origin
  return encR (fun
    | .existing sp => Json.mkObj [("existing", encT sp)]
    | .built sp fa => Json.arr #[encT sp.name, encSfmLdr sp.loader, encT sp.origin,
        match sp.smsl with | .none => .null | .list xs => toJson (xs.map encT) | .other x => encT x,
        encT sp.cached, encT fa, encT sp.loaderState, toJson sp.uninitSub.isEmpty]) r

/-! ### `hfl2` -/

/-- An iterable of an `hfl2` case: a list (its items live in the state), a raising iterator
(`riter`: raises `ValueError('it')` at index `k`) or another value. -/
inductive HIt where
  | list | riter (items : List TObj) (k : Nat) | v (x : TObj)

structure HS where
  attrs : List (String × TObj)
  sm : List (String × Bool)
  calls : List String := []
  fl : List TObj := []
  all : List TObj := []
  idx : List Nat := [0, 0]

def parseHIt (j : Json) : Except String (HIt × List TObj) := do
  match ← (← j.getObjVal? "kind").getStr? with
  | "list" => pure (.list, ← (← (← j.getObjVal? "items").getArr?).toList.mapM getT)
  | "riter" => pure (.riter (← (← (← j.getObjVal? "items").getArr?).toList.mapM getT)
      (← (← j.getObjVal? "k").getNat?), [])
  | _ => pure (.v (← getT (← j.getObjVal? "v")), [])

def runHfl2 (j : Json) : Except String Json := do
  let name ← getT (← j.getObjVal? "name")
  let nm ← match fmtT name with | .ok s => pure s | .error _ => throw "name"
  let attrs0 ← strs (← j.getObjVal? "attrs")
  let ga ← (← j.getObjVal? "ga").getBool?
  let allJ ← j.getObjVal? "all"
  let allK : Option (HIt × List TObj) ← if allJ.isNull then pure none else some <$> parseHIt allJ
  let (flK, flItems) ← parseHIt (← j.getObjVal? "fl")
  let rc ← (← j.getObjVal? "rc").getBool?
  let acts ← (← j.getObjVal? "acts").getObj?
  let act (x : String) : String := match acts.get? x with
    | some (.str a) => a | _ => "ok"
  let smJ ← (← j.getObjVal? "sm").getObj?
  let hattrs := ["a", "b", "c", "zz_app"]
  let key (x : String) := nm ++ "." ++ x
  let sm0 : List (String × Bool) := hattrs.filterMap fun x =>
    match smJ.get? x with | some v => some (key x, v.isNull) | none => none
  let kindOf (i : Nat) : HIt := if i == 0 then flK else match allK with
    | some (k, _) => k | none => .v .none
  let F : FlOps HS TObj Nat :=
    { getM := fun s k =>
        if k == "__name__" then pure name
        else if k == "__all__" && allK.isSome then
          pure (match allK with | some (.v x, _) => x | _ => .ns [("__hfl__", .int 1)])
        else match s.attrs.lookup k with
          | some v => pure v
          | none => if ga then throw (.valueError "ga")
            else throw (.attrError s!"~module has no attribute '{k}'")
      iter := fun x s => match x with
        | .ns [("__hfl__", .int i)] => match kindOf i.toNat with
          | .riter .. => (s, pure i.toNat)
          | _ => ({ s with idx := s.idx.set i.toNat 0 }, pure i.toNat)
        | o => (s, throw (.typeError s!"'{o.tpName}' object is not iterable"))
      next := fun i s =>
        let p := s.idx.getD i 0
        let adv := { s with idx := s.idx.set i (p + 1) }
        match kindOf i with
        | .list =>
          let items := if i == 0 then s.fl else s.all
          match items[p]? with
          | some x => (adv, pure (some x))
          | none => (s, pure none)
        | .riter items k =>
          if p == k then (s, throw (.valueError "it"))
          else match items[p]? with
            | some x => (adv, pure (some x))
            | none => (s, pure none)
        | .v _ => (s, throw .unreachable)
      plus := fun n t => match n with
        | .str s => pure (s ++ t)
        | o => throw (.typeError s!"unsupported operand type(s) for +: '{o.tpName}' and 'str'")
      typeName := TObj.tpName
      smGet := fun s k => pure ((s.sm.lookup k).map fun b => if b then .none else .str "M")
      imp := fun fn s =>
        let s := { s with calls := s.calls ++ [fn] }
        let x := (fn.splitOn ".").getLast!
        match act x with
        | "bind" => ({ s with attrs := setKV s.attrs x (.int 1) }, pure (.str "M"))
        | "mnf" => (s, throw (Exc.notFound s!"No module named {reprStr fn}" fn))
        | "mnfo" => (s, throw (Exc.notFound s!"No module named {reprStr fn}" "zq_other"))
        | "mnfnone" =>
          ({ s with sm := (s.sm.filter (·.1 != fn)) ++ [(fn, true)] },
            throw (Exc.notFound s!"No module named {reprStr fn}" fn))
        | "val" => (s, throw (.valueError "imp"))
        | "append" =>
          ((match flK with | .list => { s with fl := s.fl ++ [.str "zz_app"] } | _ => s),
            pure (.str "M"))
        | _ => (s, pure (.str "M")) }
  let allItems : List TObj := match allK with | some (_, xs) => xs | none => []
  let attrsI : List (String × TObj) := attrs0.map fun a => (a, TObj.int 0)
  let s0 : HS := ⟨attrsI, sm0, [], flItems, allItems, [0, 0]⟩
  let flObj : TObj := match flK with | .v x => x | _ => .ns [("__hfl__", .int 0)]
  let (s, r) := handleFromlistG tops F 200 (.str "M") flObj rc s0
  let attrsOut := hattrs.filterMap fun x => (s.attrs.lookup x).map fun v =>
    Json.arr #[toJson x, encT v]
  let smOut := hattrs.filterMap fun x => (s.sm.lookup (key x)).map fun b =>
    Json.arr #[toJson (key x), if b then .null else toJson "M"]
  return Json.mkObj [("ok", Json.arr #[encR encT r, toJson s.calls, toJson attrsOut,
    toJson smOut])]

/-! ### `fixup` -/

structure FS where
  mod : List (String × TObj)
  spec : List (String × TObj)
  lists : List (List TObj)
  sep : Option String

def lref (i : Nat) : TObj := .ns [("__lref__", .int i)]

def FS.deref (s : FS) : TObj → TObj
  | .ns [("__lref__", .int i)] => .list (s.lists.getD i.toNat [])
  | o => o

def runFixup (j : Json) : Except String Json := do
  let gs k := do (← j.getObjVal? k).getStr?
  let mname ← gs "mname"
  let sname ← gs "sname"
  let lsJ ← j.getObjVal? "ls"
  let ls : TObj ← if lsJ.isNull then pure .none else do
    pure (.ns (← (← lsJ.getArr?).toList.mapM fun p => do
      let a ← p.getArr?
      pure ((← (a.getD 0 .null).getStr?), ← getT (a.getD 1 .null))))
  let smslJ ← j.getObjVal? "smsl"
  let smsl : Option (List TObj) ← if smslJ.isNull then pure none
    else some <$> (← smslJ.getArr?).toList.mapM getT
  let pathJ ← j.getObjVal? "path"
  let origJ ← j.getObjVal? "orig"
  let fileJ ← j.getObjVal? "file"
  let hl ← (← j.getObjVal? "hl").getBool?
  let fmode ← gs "fmode"
  let table ← (← (← j.getObjVal? "table").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    pure ((← (a.getD 0 .null).getStr?), ← (a.getD 1 .null).getBool?)
  let stdlibJ ← j.getObjVal? "stdlib"
  let stdlib : Option String ← if stdlibJ.isNull then pure none else some <$> stdlibJ.getStr?
  let win32 ← (← j.getObjVal? "win32").getBool?
  let sepJ ← j.getObjVal? "sep"
  let sep0 : Option String ← if sepJ.isNull then pure none else some <$> sepJ.getStr?
  -- lists: 0 is the spec's search locations (if any), 1 a separate module __path__
  let (lists, smslV) := match smsl with
    | some xs => ([xs], lref 0)
    | none => ([[]], TObj.none)
  let (lists, pathV) ← if pathJ.isNull then pure (lists, none)
    else if pathJ == Json.str "alias" then pure (lists, some smslV)
    else do
      let xs ← (← pathJ.getArr?).toList.mapM getT
      pure (lists ++ [xs], some (lref 1))
  let origV ← getT origJ
  let fileV ← getT fileJ
  let mod : List (String × TObj) := [("__name__", .str mname), ("__spec__", .str "<spec>"),
      ("_fmode", .str fmode)] ++
    (if origJ.isNull then [] else [("__origname__", origV)]) ++
    (if fileJ.isNull then [] else [("__file__", fileV)]) ++
    (match pathV with | some p => [("__path__", p)] | none => [])
  let spec : List (String × TObj) := [("name", .str sname), ("loader_state", ls),
    ("submodule_search_locations", smslV), ("has_location", .bool hl)]
  let eqV (s : FS) (a b : TObj) : Bool := pyEqT (s.deref a) (s.deref b)
  let F : FixOps FS TObj :=
    { getM := fun s k => match s.mod.lookup k with
        | some v => pure v
        | none => throw (.attrError s!"~module has no attribute '{k}'")
      setM := fun k v s =>
        if k == "__file__" && fmode == "attr" then (s, throw (.attrError "ro"))
        else if k == "__file__" && fmode == "val" then (s, throw (.valueError "ro"))
        else ({ s with mod := setKV s.mod k v }, pure ())
      popOrig := fun s =>
        ({ s with mod := s.mod.filter (·.1 != "__origname__") },
          pure ((s.mod.lookup "__origname__").getD .none))
      getA := fun s x k => match x with
        | .str "<spec>" => match s.spec.lookup k with
          | some v => pure v
          | none => throw (attrErr "types.SimpleNamespace" k)
        | o => TObj.getattr o k
      setA := fun x k v s => match x with
        | .str "<spec>" => ({ s with spec := setKV s.spec k v }, pure ())
        | o => (s, throw (attrErr o.tpName k))
      insert0 := fun l p s => match l with
        | .ns [("__lref__", .int i)] =>
          ({ s with lists := s.lists.modify i.toNat (p :: ·) }, pure ())
        | o => (s, throw (attrErr o.tpName "insert"))
      extend := fun l p s => match l, s.deref p with
        | .ns [("__lref__", .int i)], .list ys =>
          ({ s with lists := s.lists.modify i.toNat (· ++ ys) }, pure ())
        | _, _ => (s, throw .unreachable)
      eqB := fun a b s => (s, pure (eqV s a b))
      neB := fun a b s => (s, pure (!eqV s a b))
      varsOk := fun x s => match x with
        | .ns kvs => (s, pure ((kvs.map (·.1)).mergeSort (fun a b => decide (a ≤ b)) ==
            ["filename", "origname"]))
        | _ => (s, throw .unreachable)
      isFrozenPkg := fun n s => match n with
        | .str t => match table.lookup t with
          | some b => (s, pure b)
          | none => (s, throw (Exc.importError s!"No such frozen object named {reprStr t}" (some t)))
        | _ => (s, throw .unreachable)
      resolve := fun onm sn ispkg s =>
        let ((f, p), c') := resolveFilename stdlib s.sep win32 (TObj.asStr onm) (TObj.asStr sn) ispkg
        let enc : Option String → TObj := fun | some t => .str t | none => .none
        ({ s with sep := c' }, pure (enc f, enc p))
      mkState := fun f o => .ns [("filename", f), ("origname", o)]
      mkList := .list }
  let (s, r) := fixUpModule tops F { mod, spec, lists, sep := sep0 }
  let d := s.mod
  let pathOut : Json := match d.lookup "__path__" with
    | none => .null
    | some .none => toJson "None"
    | some p => match s.deref p with | .list xs => toJson (xs.map encT) | o => encT o
  let stOut : Json := match s.spec.lookup "loader_state" with
    | some (.ns kvs) => toJson ((kvs.mergeSort (fun a b => decide (a.1 ≤ b.1))).map fun (k, v) =>
        Json.arr #[toJson k, encT v])
    | _ => .null
  let smslOut : Json := match s.spec.lookup "submodule_search_locations" with
    | some .none => .null
    | some p => match s.deref p with | .list xs => toJson (xs.map encT) | o => encT o
    | none => .null
  let rOut : Json := match r with
    | .ok v => Json.mkObj [("ok", encT v)]
    | .error e => Json.mkObj [("exc", toJson e.cls),
        ("msg", toJson (if e.msg.startsWith "~" then "~" else e.msg))]
  return Json.mkObj [("ok", Json.arr #[rOut,
    encT ((d.lookup "__file__").getD (.str "<absent>")), pathOut,
    toJson (d.any (·.1 == "__origname__")), stOut, smslOut, toJson [s.sep, none]])]

/-! ### `load` -/

def runLoad (j : Json) : Except String Json := do
  let spec ← getT (← j.getObjVal? "spec")
  let rs ← (← j.getObjVal? "raise").getBool?
  let key : TObj → PyE String := fun
    | .str s => pure s
    | .int n => pure (toString n)
    | o => throw (.typeError s!"cannot use '{o.tpName}' as a dict key (unhashable type: '{o.tpName}')")
  let specName := TObj.getattr spec "name"
  let k := match specName with | .ok n => (key n).toOption | .error _ => none
  let body : Locks.LM TObj := fun s =>
    let held := match k with
      | some k => match Locks.liveLookup (fun i => (s.lock i).alive) s.modLocks k with
        | some L => (s.lock L).owner == some s.me && (s.lock L).count == 1
        | none => false
      | none => false
    if rs then (s, .err (.valueError (if held then "lu-held" else "lu")))
    else (s, .ok (.bool held))
  let (s, out) := loadG specName key body { me := 1 }
  let r : Json := match out with
    | .ok v => Json.mkObj [("ok", encT v)]
    | .err e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
    | .blocked => toJson "blocked"
  let gone := match k with
    | some k => !(s.modLocks.any (·.1 == k))
    | none => true
  return Json.mkObj [("ok", Json.arr #[r, toJson gone])]

def runBoot (fn : String) (j : Json) : Except String Json :=
  match fn with
  | "wrap" => runWrap j
  | "biexec" => runBiexec j
  | "fzexec" => runFzexec j
  | "fzfind" => runFzfind j
  | "sfm" => runSfm j
  | "hfl2" => runHfl2 j
  | "fixup" => runFixup j
  | _ => runLoad j

end PyLean.ImportSys.Spec
