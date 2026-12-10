import PyLean.DiffCore
import PyLean.ImportSys.Spec
import PyLean.ImportSys.SpecEq
import PyLean.ImportSys.SpecMore
import PyLean.ImportSys.InitAttrsGen
import PyLean.ImportSys.ExecGen

/-!
Differential-testing objects for `ImportSys/Spec.lean`: a concrete object type `TObj` with the
Python behaviour of the objects `difftest/importsys_diff.py` builds, and the handlers for the
cases `msinit`, `mrfs`, `modrepr`, `builtin` and `frozen`.
-/

namespace PyLean.ImportSys.Spec

open Lean PyLean.Diff PyLean.ImportSys

/-- The test objects: `None`, `bool`, `int`, `str`, a `list`, a `Boom()` (its `__repr__`,
`__str__` and `__bool__` raise `ValueError`), a `types.SimpleNamespace`, a `NamespaceLoader`
whose `_path` is a list of `str`, a `ModuleSpec` (or the subclass `MySpec`), a module with the
given `__dict__` (`ga`: a module `__getattr__` raising `ValueError('ga')`), and the class
`BuiltinImporter`. -/
inductive TObj where
  | none | bool (b : Bool) | int (n : Int) | str (s : String)
  | list (xs : List TObj)
  | boom
  | ns (attrs : List (String × TObj))
  | nsl (paths : List String)
  | spec (cls : String) (name loader origin : TObj) (smsl : Option (List TObj)) (fa : Bool)
  | mod (attrs : List (String × TObj)) (ga : Bool)
  | bi
  /-- A `WEq(k)` whose `__eq__` returns `Boom()` (`boom`), `1` (`one`), `0` (`zero`), `[]`
  (`list`), or raises `AttributeError('weq')` (`attr`) or `ValueError('weq')` (`val`). -/
  | weq (k : String)
  | notimpl
  /-- An `Ldr` instance for `spec_from_loader`: class attribute `_ORIGIN` (when given),
  a `get_filename` method (`gf`), an `is_package` method whose behaviour is `ip` (`none`: no
  such attribute), and a `__getattr__` raising `ValueError('ldr-ga')` for any other missing
  attribute (`ga`). -/
  | ldr (origin : Option TObj) (gf : Bool) (ip : String) (ga : Bool)
  /-- A `RoMod` module whose `__setattr__` raises `AttributeError('ro')` (`attr`),
  `ValueError('ro')` (`val`), or `AttributeError('ro')` for `__spec__` only (`spec`). -/
  | romod (attrs : List (String × TObj)) (mode : String)
  deriving Inhabited

def TObj.tpName : TObj → String
  | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str"
  | .list _ => "list" | .boom => "Boom" | .ns _ => "types.SimpleNamespace"
  | .nsl _ => "NamespaceLoader" | .spec c .. => c | .mod .. => "module" | .bi => "type"
  | .weq _ => "WEq" | .notimpl => "NotImplementedType" | .ldr .. => "Ldr" | .romod .. => "RoMod"

def TObj.isNone : TObj → Bool | .none => true | _ => false

def TObj.truthy : TObj → PyE Bool
  | .none => pure false | .bool b => pure b | .int n => pure (n != 0)
  | .str s => pure (!s.isEmpty) | .list xs => pure (!xs.isEmpty)
  | .boom => throw (.valueError "boom-bool")
  | _ => pure true

def TObj.getattr : TObj → String → PyE TObj
  | .ns attrs, k => match attrs.lookup k with
    | Option.some v => pure v
    | Option.none => throw (attrErr "types.SimpleNamespace" k)
  | .spec c n l o sm fa, k =>
    match k with
    | "name" => pure n | "loader" => pure l | "origin" => pure o
    | "has_location" => pure (.bool fa)
    | "submodule_search_locations" =>
      pure (match sm with | Option.some xs => TObj.list xs | Option.none => TObj.none)
    | _ => throw (attrErr c k)
  | .mod attrs ga, k => match attrs.lookup k with
    | Option.some v => pure v
    | Option.none => if ga then throw (.valueError "ga") else throw (.attrError s!"~module has no attribute '{k}'")
  | .bi, "is_package" => pure .bi
  | .romod attrs _, k => match attrs.lookup k with
    | Option.some v => pure v
    | Option.none => throw (.attrError s!"~module has no attribute '{k}'")
  | .bi, "_ORIGIN" => pure (.str "built-in")
  | .ldr o gf ip ga, k =>
    match k, o with
    | "_ORIGIN", Option.some v => pure v
    | "get_filename", _ => if gf then pure .none else
        if ga then throw (.valueError "ldr-ga") else throw (attrErr "Ldr" k)
    | "is_package", _ => if ip != "none" then pure .none else
        if ga then throw (.valueError "ldr-ga") else throw (attrErr "Ldr" k)
    | _, _ => if ga then throw (.valueError "ldr-ga") else throw (attrErr "Ldr" k)
  | o, k => throw (attrErr o.tpName k)

def TObj.asStr : TObj → Option String | .str s => Option.some s | _ => Option.none

def mkOps (r f : TObj → PyE String) : Ops TObj :=
  { repr := r, fmt := f, truthy := TObj.truthy, isNone := TObj.isNone,
    getattr := TObj.getattr,
    nsPath := fun
      | .nsl ps => Option.some (pure ("[" ++ ", ".intercalate (ps.map reprStr) ++ "]"))
      | _ => Option.none,
    asStr := TObj.asStr, tpName := TObj.tpName, none := .none, ofBool := .bool, ofStr := .str }

mutual
partial def reprT : TObj → PyE String
  | .none => pure "None"
  | .bool b => pure (if b then "True" else "False")
  | .int n => pure (toString n)
  | .str s => pure (reprStr s)
  | .list xs => do
    let rs ← xs.mapM reprT
    pure ("[" ++ ", ".intercalate rs ++ "]")
  | .boom => throw (.valueError "boom-repr")
  | .ns attrs => do
    let parts ← attrs.mapM fun (k, v) => do pure (k ++ "=" ++ (← reprT v))
    pure ("namespace(" ++ ", ".intercalate parts ++ ")")
  | .nsl _ => pure "~<NamespaceLoader object>"
  | .spec c n l o sm fa =>
    let smsl : Smsl TObj := match sm with | Option.some xs => .list xs | Option.none => .none
    specRepr (mkOps reprT fmtT) ⟨c, n, l, o, .none, smsl, fa, .none, []⟩
  | .mod .. => pure "~<module>"
  | .bi => pure "<class '_frozen_importlib.BuiltinImporter'>"
  | .weq k => pure ("WEq(" ++ reprStr k ++ ")")
  | .notimpl => pure "NotImplemented"
  | .ldr .. => pure "~<Ldr>"
  | .romod .. => pure "~<module>"

partial def fmtT : TObj → PyE String
  | .str s => pure s
  | .boom => throw (.valueError "boom-str")
  | o => reprT o

end

def tops : Ops TObj := mkOps reprT fmtT

partial def getT (j : Json) : Except String TObj :=
  match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .num _ => .int <$> j.getInt?
  | .str s => pure (.str s)
  | _ => do
    if let .ok xs := j.getObjVal? "list" then
      return .list (← (← xs.getArr?).toList.mapM getT)
    if (j.getObjVal? "boom").isOk then return .boom
    if let .ok kv := j.getObjVal? "ns" then
      return .ns (← getKVs kv)
    if let .ok ps := j.getObjVal? "nsl" then
      return .nsl (← (← ps.getArr?).toList.mapM (·.getStr?))
    if let .ok sp := j.getObjVal? "spec" then
      let sm ← sp.getObjVal? "smsl"
      return .spec (← (← sp.getObjVal? "cls").getStr?) (← getT (← sp.getObjVal? "name"))
        (← getT (← sp.getObjVal? "loader")) (← getT (← sp.getObjVal? "origin"))
        (← if sm.isNull then pure none else some <$> (← sm.getArr?).toList.mapM getT)
        (← (← sp.getObjVal? "fa").getBool?)
    if let .ok kv := j.getObjVal? "mod" then
      return .mod (← getKVs kv) (← (← j.getObjVal? "ga").getBool?)
    if (j.getObjVal? "bi").isOk then return .bi
    if let .ok k := j.getObjVal? "weq" then return .weq (← k.getStr?)
    if let .ok kv := j.getObjVal? "romod" then
      return .romod (← getKVs kv) (← (← j.getObjVal? "mode").getStr?)
    if let .ok l := j.getObjVal? "ldr" then
      let o ← l.getObjVal? "origin"
      return .ldr (← if (← (← l.getObjVal? "has_origin").getBool?) then some <$> getT o
          else pure none)
        (← (← l.getObjVal? "gf").getBool?) (← (← l.getObjVal? "ip").getStr?)
        (← (← l.getObjVal? "ga").getBool?)
    throw "bad TObj"
where
  getKVs (kv : Json) : Except String (List (String × TObj)) := do
    (← kv.getArr?).toList.mapM fun p => do
      let a ← p.getArr?
      pure ((← (a.getD 0 .null).getStr?), ← getT (a.getD 1 .null))

/-- A returned object: `None`, a bool, an int, a str, or `{"other": tp_name}`. -/
def encT : TObj → Json
  | .none => .null | .bool b => toJson b | .int n => toJson n | .str s => toJson s
  | o => Json.mkObj [("other", toJson o.tpName)]

def encR {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

/-- An outcome that may be the `ImportError(msg, name=obj)` the importer raises. An
`ImportError` (or subclass) is reported as `{"ok": {"raised": cls, "msg": .., "name": ..}}` so
that `common.agree` compares its `name` object too. -/
def encRR {β : Type} (enc : β → Json) : PyR TObj β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error (.exc e) =>
    if isImportErrorCls e.cls then
      Json.mkObj [("ok", Json.mkObj [("raised", toJson e.cls), ("msg", toJson e.msg),
        ("name", match e.name with | Option.some n => toJson n | Option.none => Json.null)])]
    else Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
  | .error (.importError m n) =>
    Json.mkObj [("ok", Json.mkObj [("raised", toJson "ImportError"), ("msg", toJson m),
      ("name", encT n)])]

def encSpec (s : ModuleSpec TObj) : Json :=
  Json.mkObj [("name", encT s.name),
    ("loader", match s.loader with | .bi => toJson "BI" | o => encT o),
    ("origin", encT s.origin), ("ls", encT s.loaderState),
    ("smsl", match s.smsl with | .none => .null | .list xs => toJson (xs.map encT) | .other x => encT x),
    ("fa", toJson s.setFileattr)]

/-- `a == b` on the test objects that `speceq` cases use: a `WEq` operand (left first, else the
reflected right one) decides; otherwise `None`, numbers (`bool` is an `int`), `str` and lists
compare by value, and a `Boom` (identity comparison, every one a new object) equals nothing. -/
partial def pyEqT : TObj → TObj → Bool
  | .none, .none => true
  | .bool a, .bool b => a == b
  | .bool a, .int n => (if a then 1 else 0) == n
  | .int n, .bool a => (if a then 1 else 0) == n
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .list xs, .list ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => pyEqT x y
  | _, _ => false

def weqRes : String → PyE TObj
  | "boom" => pure .boom
  | "one" => pure (.int 1)
  | "zero" => pure (.int 0)
  | "attr" => throw (.attrError "weq")
  | "val" => throw (.valueError "weq")
  | _ => pure (.list [])

def eqT : TObj → TObj → PyE TObj
  | .weq k, _ => weqRes k
  | _, .weq k => weqRes k
  | a, b => pure (.bool (pyEqT a b))

/-- `item == x` for a `str` item of `sys.builtin_module_names` and a test object `x`, then
`bool()`: `str.__eq__` gives `NotImplemented` for a non-`str`, so `WEq` decides reflected. -/
def reflEqT (x : TObj) (b : String) : PyE Bool := do
  let r ← eqT (.str b) x
  TObj.truthy r

def teq : EqOps TObj :=
  { eq := eqT, truthy := TObj.truthy, getattr := TObj.getattr, notImplemented := .notimpl,
    ofBool := .bool }

/-- `template.format(*args)` for the difftest's templates, whose only braces are `{}` pairs. -/
def fmtBraces (n : Nat) (xs : List String) : List Char → PyE String
  | '{' :: '}' :: rest => match xs with
    | a :: xs' => do let r ← fmtBraces (n + 1) xs' rest; pure (a ++ r)
    | [] => throw (Exc.mk "IndexError"
        s!"Replacement index {n} out of range for positional args tuple" none none)
  | c :: rest => do let r ← fmtBraces n xs rest; pure (String.singleton c ++ r)
  | [] => pure ""

def runSpec (fn : String) (j : Json) : Except String Json := do
  let O := tops
  match fn with
  | "msinit" =>
    let cls ← (← j.getObjVal? "cls").getStr?
    let x k := do getT (← j.getObjVal? k)
    match specInit O cls (← x "name") (← x "loader") (← x "origin") .none (← x "pkg") with
    | .error e => return Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]
    | .ok s =>
      let hl ← match j.getObjVal? "hl" with
        | .ok v => do
          let v ← getT v
          pure (encR (fun s' => encT (hasLocationGet O s')) (hasLocationSet O s v))
        | .error _ => pure .null
      return Json.mkObj [("ok", Json.arr #[encR toJson (specRepr O s), encR encT (specParent O (fun x => throw (attrErr (TObj.tpName x) "rpartition")) s), hl])]
  | "speceq" =>
    let x k := do getT (← j.getObjVal? k)
    let origin ← x "origin"
    let cachedV ← x "cached"
    let fa ← (← j.getObjVal? "fa").getBool?
    -- `self.cached` (`:616-623`): a set `_cached` is returned; else with `_set_fileattr` and an
    -- origin the cases use only non-`str` origins, whose `origin.endswith` is an `AttributeError`.
    let cached : PyE TObj :=
      if !cachedV.isNone then pure cachedV
      else if origin.isNone || !fa then pure .none
      else throw (attrErr origin.tpName "endswith")
    let s : ModuleSpec TObj := ⟨"ModuleSpec", ← x "name", ← x "loader", origin, .none, .none, fa,
      cachedV, []⟩
    return encR encT (specEq teq s (← x "smsl") cached (← x "other"))
  | "mrfs" => return encR toJson (moduleReprFromSpec O (← getT (← j.getObjVal? "spec")))
  | "modrepr" => return encR toJson (moduleRepr O (← getT (← j.getObjVal? "m")))
  | "builtin" =>
    let bs ← (← (← j.getObjVal? "builtins").getArr?).toList.mapM (·.getStr?)
    let x ← getT (← j.getObjVal? "x")
    let r : Json := match (← (← j.getObjVal? "op").getStr?) with
      | "find_spec" => encRR (fun o => match o with
            | some (.spec s) => encSpec s | some (.file v) => encT v | none => .null)
          (builtinFindSpec O true (fun _ _ _ => throw (.valueError "sffl")) reflEqT bs .bi x)
      | "get_code" => encRR encT (builtinGetCode O reflEqT bs x)
      | "get_source" => encRR encT (builtinGetSource O reflEqT bs x)
      | "is_package" => encRR encT (builtinIsPackage O reflEqT bs x)
      -- `_imp.create_builtin(spec)` (`Python/import.c:5078-5106`): a non-`str` `spec.name`
      -- (reached when its reflected `__eq__` matched) is a `TypeError`; a built-in name returns
      -- the module object.
      | _ => encRR encT (builtinCreateModule O reflEqT bs (fun sp => do
          let n ← TObj.getattr sp "name"
          match n with
          | .str _ => pure (.mod [] false)
          | _ => throw (.typeError s!"name must be string, not {n.tpName}")) x)
    return r
  | "sfl" =>
    let bs ← (← (← j.getObjVal? "builtins").getArr?).toList.mapM (·.getStr?)
    let x k := do getT (← j.getObjVal? k)
    let boot ← (← j.getObjVal? "boot").getBool?
    -- the difftest's stand-in for `_bootstrap_external.spec_from_file_location`
    let sffl : TObj → TObj → Option Bool → PyE TObj := fun _ _ kw =>
      pure (.str ("sffl:" ++ match kw with
        | Option.none => "none" | Option.some true => "[]" | Option.some false => "None"))
    -- `loader.is_package(name)` of the test loaders
    let ipc : TObj → TObj → PyR TObj TObj := fun l n => match l with
      | .bi => builtinIsPackage O reflEqT bs n
      | .ldr _ _ ip _ => match ip with
        | "t" => pure (.bool true) | "f" => pure (.bool false) | "x" => pure (.str "x")
        | "boom" => pure .boom
        | "imp" => throw (.exc (Exc.importError "ip"))
        | "mnf" => throw (.exc { cls := "ModuleNotFoundError", msg := "ip" })
        | _ => throw (.exc (.valueError "ip"))
      | _ => throw (.exc .unreachable)
    return encRR (fun o => match o with | .spec s => encSpec s | .file v => encT v)
      (specFromLoader O boot sffl ipc (← x "name") (← x "loader") (← x "origin") (← x "pkg"))
  | "isinit" => return encR encT (isInitializing O (← getT (← j.getObjVal? "m")))
  | "newmod" =>
    let encM (m : ModRec TObj) : Json := toJson (m.dict.map fun (k, v) => Json.arr #[toJson k, encT v])
    let x ← getT (← j.getObjVal? "x")
    return (if (← (← j.getObjVal? "frozen").getBool?) then encR encM (frozenCreateModule O x)
      else encR encM (newModuleO O x))
  | "resolvefn" =>
    let os k : Except String (Option String) := do
      let v ← j.getObjVal? k
      if v.isNull then pure none else some <$> v.getStr?
    let ((fn, pd), sep) := resolveFilename (← os "stdlib") (← os "sep")
      (← (← j.getObjVal? "win32").getBool?) (← os "fullname") (← os "alias")
      (← (← j.getObjVal? "ispkg").getBool?)
    return Json.mkObj [("ok", Json.arr #[toJson fn, toJson pd, toJson sep])]
  | "frozmeth" =>
    let fs ← (← (← j.getObjVal? "frozen").getArr?).toList.mapM (·.getStr?)
    let pkgs ← (← (← j.getObjVal? "pkgs").getArr?).toList.mapM (·.getStr?)
    let x ← getT (← j.getObjVal? "x")
    if (← (← j.getObjVal? "op").getStr?) == "get_code" then
      -- `_imp.get_frozen_object` returns a code object, reported as {"other": "code"}
      return encRR (fun _ => Json.mkObj [("other", toJson "code")])
        (frozenGetCode O (fun s => fs.contains s) (fun _ => pure .none) x)
    else
      return encRR encT (frozenIsPackage O (fun s => fs.contains s)
        (fun y => match y with | .str n => pure (.bool (pkgs.contains n)) | _ => pure .none) x)
  | "initattrs" =>
    let setKV (attrs : List (String × TObj)) (k : String) (v : TObj) : List (String × TObj) :=
      if attrs.any (·.1 == k) then attrs.map fun p => if p.1 == k then (k, v) else p
      else attrs ++ [(k, v)]
    let MO : ModOps TObj TObj :=
      { get := TObj.getattr
        set := fun m k v => match m with
          | .mod attrs ga => pure (.mod (setKV attrs k v) ga)
          | .romod attrs mode =>
            if mode == "attr" || (mode == "spec" && k == "__spec__") then throw (.attrError "ro")
            else if mode == "val" then throw (.valueError "ro")
            else pure (.romod (setKV attrs k v) mode)
          | o => throw (attrErr o.tpName k) }
    let spec ← getT (← j.getObjVal? "spec")
    let r := initModuleAttrsG O MO (← (← j.getObjVal? "boot").getBool?) (fun _ => pure (.nsl []))
      (fun _ _ => pure ()) spec (← getT (← j.getObjVal? "m")) (← (← j.getObjVal? "override").getBool?)
    return encR (fun (m, stored) =>
      let attrs := match m with | .mod a _ => a | .romod a _ => a | _ => []
      Json.arr #[toJson (attrs.map fun (k, v) => Json.arr #[toJson k, encT v]),
        match stored with
        | Option.some ld => encT ld
        | Option.none => match TObj.getattr spec "loader" with
          | .ok v => encT v | .error _ => toJson "<missing>"]) r
  | "exec" =>
    -- `sys.modules` restricted to the test name: entries in order, after an "other" entry;
    -- modules are `.int i` tokens (identity: the index).
    let key : TObj → Option String := fun | .str s => some s | _ => none
    let SM : SysMods (List (String × TObj)) TObj :=
      { get := fun st k => pure (match key k with | some s => st.lookup s | none => none)
        pop := fun st k => match key k with
          | some s => match st.lookup s with
            | some v => (st.filter (·.1 != s), pure v)
            | none => (st, throw (.keyError (reprStr s)))
          | none => (st, throw (.keyError "~key"))
        set := fun st k v => match key k with
          | some s => (if st.any (·.1 == s) then st.map (fun p => if p.1 == s then (s, v) else p)
              else st ++ [(s, v)], pure ())
          | none => (st, pure ()) }
    let name ← getT (← j.getObjVal? "name")
    let nm := match key name with | some s => s | none => ""
    let cur ← j.getObjVal? "cur"
    let curV ← (match cur with | .str _ => pure TObj.none | .null => pure TObj.none | _ => getT cur)
    let st0 : List (String × TObj) := [("other", .none)] ++
      (if cur.isNull || (key name).isNone then [] else [(nm, curV)])
    let op ← (← j.getObjVal? "op").getStr?
    let execMod : TObj → TObj → List (String × TObj) → List (String × TObj) × PyE Unit :=
      fun _ _ st =>
        let st := if op == "del" || op == "delraise" then st.filter (·.1 != nm)
          else if op == "swap" || op == "swapraise" then
            (if st.any (·.1 == nm) then st.map (fun p => if p.1 == nm then (nm, .int 1) else p)
             else st ++ [(nm, .int 1)])
          else st
        (st, if op == "raise" || op == "delraise" || op == "swapraise" then
          throw (.valueError "boom-exec") else pure ())
    let spec : TObj := .ns [("name", name),
      ("loader", if (← (← j.getObjVal? "loader").getBool?) then .ldr none false "none" false else .none),
      ("submodule_search_locations", ← getT (← j.getObjVal? "smsl"))]
    let (st, r) := execG O SM (fun _ => pure ()) (fun a b => match a, b with
        | .int x, .int y => x == y | _, _ => false)
      (fun _ _ st => (st, pure ())) execMod spec (.int 0) st0
    return Json.mkObj [("ok", Json.mkObj [("r", encRR encT r),
      ("after", match st.lookup nm with | some v => encT v | none => toJson "absent"),
      ("last", toJson ((st.getLast?.map (·.1)) == some nm))])]
  | "lockrepr" =>
    return encR toJson (lockRepr O (← (← j.getObjVal? "cls").getStr?) (← getT (← j.getObjVal? "name")) 0)
  | "frozen" =>
    let fs ← (← (← j.getObjVal? "frozen").getArr?).toList.mapM (·.getStr?)
    let x ← getT (← j.getObjVal? "x")
    return (encRR encT (frozenGetSource O (fun s => fs.contains s) x))
  | "objname" =>
    -- `type(x).__qualname__` of the test objects.
    let tq : TObj → String := fun
      | .none => "NoneType" | .bool _ => "bool" | .int _ => "int" | .str _ => "str"
      | .list _ => "list" | .boom => "Boom" | .ns _ => "SimpleNamespace" | .weq _ => "WEq"
      | o => o.tpName
    return encR encT (objectName O tq (← getT (← j.getObjVal? "x")))
  | "verbose" =>
    let v ← (← j.getObjVal? "verbose").getInt?
    let lvl ← (← j.getObjVal? "verbosity").getInt?
    let msg ← (← j.getObjVal? "message").getStr?
    let args ← (← (← j.getObjVal? "args").getArr?).toList.mapM (·.getStr?)
    let wmode ← (← j.getObjVal? "wmode").getStr?
    let write : String → PyE Unit := fun t =>
      if (wmode == "t" && t != "\n") || (wmode == "nl" && t == "\n") then
        throw (.valueError "boom-write")
      else pure ()
    let (ws, r) := verboseMessage v lvl (fun m => fmtBraces 0 args m.toList) write msg
    return Json.mkObj ([("w", toJson ws)] ++ match r with
      | .ok () => [("ok", Json.null)]
      | .error e => [("exc", toJson e.cls), ("msg", toJson e.msg)])
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.Spec
