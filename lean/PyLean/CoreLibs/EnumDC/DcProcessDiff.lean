import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.DcProcessProps
import PyLean.CoreLibs.EnumDC.DcHelpersDiff

/-! Differential-testing cases `enumdc.dp_class` for `DcProcess.lean`: `processClassS` run over a concrete universe
that mirrors the classes the Python side builds (a class `C` of the metaclass that logs `setattr`/`delattr`, its
bases, real `Field`s). The callbacks with their own rows are concrete here as the Python side fixes them:
`_get_field` is mirrored (Lib/dataclasses.py:820-913, for the annotations generated: `int`, `ClassVar[int]`,
`InitVar[int]`, `KW_ONLY`), `_init_fn` is replaced on both sides by the same stub, `exec` records its text.
`slots` is never true in these cases (`_add_slots` has its own difftest). A case may give `C`'s metaclass a hook that
changes the `fields` dict after `__dataclass_fields__` (or `__replace__`) is stored (`DPS.hook`). -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

inductive DP where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (s : List Char)
  | missing
  /-- A `list` default. -/
  | lst
  | fac (k : Nat)
  /-- `int`, `ClassVar[int]`, `InitVar[int]`, `KW_ONLY`. -/
  | intT
  | cvT
  | ivT
  | kwT
  /-- `_FIELD`, `_FIELD_CLASSVAR`, `_FIELD_INITVAR`. -/
  | mark (k : Nat)
  /-- Class `0` is `C`, class `i + 1` its base `i`. -/
  | cls (i : Nat)
  | objT
  | fld (i : Nat)
  | params (i : Nat)
  | dict (i : Nat)
  /-- A base's `__dataclass_fields__`: its fields in order. -/
  | fdict (fs : List Nat)
  | tup (xs : List (List Char))
  /-- A function `exec` made, by name. -/
  | fn (name : List Char)
  /-- A function defined in the class body, by name. -/
  | ufn (name : List Char)
  | post
  | replaceO
  | recRepr
  | frozenErr
  | autoDoc
  | dcmod
  | modObj
  | modDict
  | annlib
  | fmtCls
  | fwdref
  deriving Inhabited, BEq

structure DPF where
  name : DP := .none
  type : DP := .none
  ftype : DP := .none
  default : DP := .missing
  factory : DP := .missing
  init : DP := .bool true
  repr : DP := .bool true
  hash : DP := .none
  compare : DP := .bool true
  kw : DP := .missing
  deriving Inhabited

structure DPS where
  flds : Array DPF := #[]
  cd : Array (IDict DP) := #[]
  names : Array (List Char) := #[]
  dicts : Array (IDict DP) := #[]
  params : Array (List DP) := #[]
  log : Array Json := #[]
  txts : Array String := #[]
  modName : List Char := "M".toList
  nbases : Nat := 0
  /-- What the metaclass `__setattr__` of `C` does to the `fields` dict after the store: `pop`, `add`, `addself`, `rev`
  when `__dataclass_fields__` is set (the value it receives), `popr` when `__replace__` is set (on
  `C.__dict__['__dataclass_fields__']`), `""` nothing. -/
  hook : String := ""
  deriving Inhabited

abbrev DPM := PyS DPS

def dpAttrErr (n : List Char) : PyExc := .named "AttributeError" s!"no attribute {String.ofList n}"

def dpRepr : DP → List Char
  | .str s => strRepr s
  | .bool b => (if b then "True" else "False").toList
  | .int n => (toString n).toList
  | .none => "None".toList
  | _ => "<obj>".toList

def dpTruth : DP → Bool
  | .bool b => b
  | .int n => n != 0
  | .str s => !s.isEmpty
  | .none => false
  | .tup xs => !xs.isEmpty
  | _ => true

def dpMro (nb : Nat) : DP → List DP
  | .cls 0 => .cls 0 :: ((List.range nb).map (fun i => .cls (i + 1))) ++ [.objT]
  | .cls i => [.cls i, .objT]
  | _ => []

def dpFieldAttr (f : DPF) : List Char → Option DP
  | n => match String.ofList n with
    | "name" => some f.name
    | "type" => some f.type
    | "_field_type" => some f.ftype
    | "default" => some f.default
    | "default_factory" => some f.factory
    | "init" => some f.init
    | "repr" => some f.repr
    | "hash" => some f.hash
    | "compare" => some f.compare
    | "kw_only" => some f.kw
    | _ => none

def dpLookup (s : DPS) : List DP → List Char → Option DP
  | [], _ => none
  | .cls i :: rest, n => match ((s.cd.getD i []).find? (·.1 == n)) with
    | some p => some p.2
    | none => dpLookup s rest n
  | _ :: rest, n => dpLookup s rest n

def dpGetattr (o : DP) (n : List Char) : DPM DP := fun s =>
  let r : Option DP := match o with
    | .cls i =>
      if n == "__module__".toList then some (.str (if i == 0 then s.modName else "M".toList))
      else if n == "__name__".toList || n == "__qualname__".toList then some (.str (s.names.getD i []))
      else dpLookup s (dpMro s.nbases o) n
    | .fld i => dpFieldAttr (s.flds.getD i default) n
    | .params i => if n == "frozen".toList then some ((s.params.getD i []).getD 5 .none) else none
    | .annlib => if n == "Format".toList then some .fmtCls else none
    | .fmtCls => if n == "FORWARDREF".toList then some .fwdref else none
    | .dcmod => if n == "KW_ONLY".toList then some .kwT else none
    | .modObj => if n == "__dict__".toList then some .modDict else none
    | .fn name => if n == "__name__".toList then some (.str name) else none
    | _ => none
  match r with
  | some v => .ok v s
  | none => .error (dpAttrErr n) s

def dpKind (s : DPS) : DP → String
  | .none => "None"
  | .bool b => if b then "b:True" else "b:False"
  | .int n => s!"i:{n}"
  | .str x => "s:" ++ String.ofList x
  | .tup xs => "t:" ++ ",".intercalate (xs.map (fun x => "s:" ++ String.ofList x))
  | .dict i => "d:" ++ ",".intercalate ((s.dicts.getD i []).map (fun p => String.ofList p.1))
  | .params _ => "params"
  | .autoDoc => "autodoc"
  | .fn name => "f:" ++ String.ofList name
  | .replaceO => "f:_replace"
  | .lst => "?:list"
  | .missing => "?:sentinel"
  | _ => "?"

def dpSetCd (s : DPS) (i : Nat) (d : IDict DP) : DPS := { s with cd := s.cd.set! i d }

/-- A new `Field` the hook puts in: `field()` with `name`, `type = int`, `_field_type = _FIELD`, `kw_only = False`. -/
def dpNewField (s : DPS) (nm : List Char) : DPS × DP :=
  ({ s with flds := s.flds.push { name := .str nm, type := .intT, ftype := .mark 0, kw := .bool false } },
   .fld s.flds.size)

/-- The hook's change to the dict object `j`: the first key popped, the last key popped, a new field under `zz` or
`self` (an existing key keeps its place), or the items put back in reverse order. -/
def dpMutDict (h : String) (s : DPS) (j : Nat) : DPS :=
  let d := s.dicts.getD j []
  let put (s' : DPS) (d' : IDict DP) : DPS := { s' with dicts := s'.dicts.set! j d' }
  match h with
  | "pop" => put s (d.drop 1)
  | "poplast" => put s d.dropLast
  | "rev" => put s d.reverse
  | "add" => if d.isEmpty then s else let (s', f) := dpNewField s "zz".toList; put s' (dictPut d "zz".toList f)
  | "addself" => if d.isEmpty then s else let (s', f) := dpNewField s "self".toList; put s' (dictPut d "self".toList f)
  | _ => s

def dpHook (n : List Char) (v : DP) (s : DPS) : DPS :=
  if n == "__dataclass_fields__".toList && ["pop", "add", "addself", "rev"].contains s.hook then
    match v with
    | .dict j => dpMutDict s.hook s j
    | _ => s
  else if n == "__replace__".toList && s.hook == "popr" then
    match (s.cd.getD 0 []).find? (·.1 == "__dataclass_fields__".toList) with
    | some (_, .dict j) => dpMutDict "poplast" s j
    | _ => s
  else s

def dpSetattr (o : DP) (n : List Char) (v : DP) : DPM Unit := fun s =>
  match o with
  | .cls i =>
    let s1 := { s with log := s.log.push (toJson [if i == 0 then "C" else "N", "set", String.ofList n, dpKind s v]) }
    let s2 := dpSetCd s1 i (dictPut (s1.cd.getD i []) n v)
    .ok () (if i == 0 then dpHook n v s2 else s2)
  | .fn _ => .ok () s
  | _ => .error (.typeError "~setattr") s

def dpDelattr (o : DP) (n : List Char) : DPM Unit := fun s =>
  match o with
  | .cls i =>
    let s1 := { s with log := s.log.push (toJson [if i == 0 then "C" else "N", "del", String.ofList n, ""]) }
    .ok () (dpSetCd s1 i (dictErase (s1.cd.getD i []) n))
  | _ => .error (.typeError "~delattr") s

def dpEnv : DcEnv DPS DP where
  repr o := pure (dpRepr o)
  str o := pure (dpRepr o)
  truth o := pure (dpTruth o)
  call _ _ := throw (.typeError "~not callable")
  hash _ := pure 0
  getattr := dpGetattr
  getitem _ _ := throw (.typeError "~not subscriptable")
  isNone o := o == .none
  asStr o := match o with | .str s => some s | _ => none
  asInt o := match o with | .int n => some n | _ => none
  ofStr s := .str s
  tupleItems _ := none
  excParent := builtinParent
  same a b := a == b
  typeOf _ := .objT
  noneO := .none
  fmt o := pure (dpRepr o)
  isType o := pure (match o with | .cls _ => true | _ => false)
  isStrInst o := pure (match o with | .str _ => true | _ => false)
  getattrO _ _ := throw (.typeError "~getattr")
  setattr := dpSetattr
  objSetattr _ _ _ := pure ()
  iter _ := throw (.typeError "~iter")
  next _ := pure none
  iterAll _ := throw (.typeError "~iter")
  dictItems s o := match o with
    | .dict i => some ((s.dicts.getD i []).map (fun p => (DP.str p.1, p.2)))
    | .fdict fs => some (fs.map (fun i => ((s.flds.getD i default).name, DP.fld i)))
    | _ => none
  neZero _ := pure true
  proxyable _ := false
  tpName _ := "object".toList
  proxy o := o

def dpAnnEnv (anns : IDict DP) : AnnEnv DPS DP where
  annlib := .annlib
  eqB a b := pure (a == b)
  mro o := dpMro 0 o
  getAnn _ _ := pure anns
  typeRepr _ := throw (.typeError "~type_repr")
  argExc c _ := .named c ""
  trueO := .bool true

def dpFnHeap : FnHeap DPS DP where
  newFn _ s := (.fn "__annotate__".toList, s)
  fnSet s _ _ _ := s

def dpKey : DP → List Char
  | .str s => s
  | _ => []

def dpSlotsEnv : SlotsEnv DPS DP where
  clsDict s o := match o with | .cls i => s.cd.getD i [] | _ => []
  keyOf := dpKey
  mkDict items s := (.dict s.dicts.size, { s with dicts := s.dicts.push items })
  mkSlots _ s := (.none, s)
  isFunc _ := pure false
  isProp _ := pure false
  unwrap o := pure o
  getstateO := .none
  setstateO := .none
  fieldMark := .mark 0

/-- `_get_field(cls, a_name, a_type, default_kw_only)`, Lib/dataclasses.py:820-913, for the annotations of these
cases (`int`, `ClassVar[int]`, `InitVar[int]`): `getattr(cls, a_name, MISSING)`, the `Field` there or a new
`field(default=...)`, `name`, `type`, `_field_type` set, the default-factory, `kw_only` and mutable-default checks. -/
def dpGetField (cls name ty kw : DP) : DPM DP := fun s =>
  let n := dpKey name
  let d0 := match dpGetattr cls n s with
    | .ok v _ => v
    | .error _ _ => .missing
  let (i, s1) : Nat × DPS := match d0 with
    | .fld i => (i, s)
    | d => (s.flds.size, { s with flds := s.flds.push { default := d } })
  let k : Nat := if ty == .cvT then 1 else if ty == .ivT then 2 else 0
  let f0 := s1.flds.getD i default
  let f1 := { f0 with name := name, type := ty, ftype := .mark k }
  let put (f : DPF) : DPS := { s1 with flds := s1.flds.set! i f }
  let ns := String.ofList n
  if k != 0 && !(f1.factory == .missing) then .error (.typeError s!"field {ns} cannot have a default factory") (put f1)
  else if k != 1 then
    let f2 := if f1.kw == .missing then { f1 with kw := kw } else f1
    if k == 0 && f2.default == .lst then
      .error (.valueError s!"mutable default <class 'list'> for field {ns} is not allowed: use default_factory") (put f2)
    else .ok (.fld i) (put f2)
  else if !(f1.kw == .missing) then .error (.typeError s!"field {ns} is a ClassVar but specifies kw_only") (put f1)
  else .ok (.fld i) (put f1)

def dpFName (s : DPS) : DP → List Char
  | .fld i => dpKey (s.flds.getD i default).name
  | _ => []

/-- The `_init_fn` stub both sides install. -/
def dpInitFn (all std kw : List DP) (frozen : DP) (hp : Bool) (selfName : List Char) (fb : FuncBuilder DP)
    (slots : DP) : DPM (FuncBuilder DP) := fun s =>
  let nm := dpFName s
  .ok (addFn fb "__init__".toList (selfName :: (std.map nm ++ kw.map nm))
    ["  # ".toList ++ ",".toList.intercalate (all.map nm) ++ "|".toList ++ dpRepr frozen ++ "|".toList ++
      (if hp then "True" else "False").toList ++ "|".toList ++ dpRepr slots, "  pass".toList]
    none .missing (.bool false) false none none) s

/-- The names in `return (a,b,)`, the last line of the text. -/
def dpRetNames (txt : List Char) : List (List Char) :=
  let lines := txt.splitOn '\n'
  let last := (lines.getLast?.getD []).drop " return (".length
  ((last.splitOn ',').filter (fun x => !x.isEmpty && x != [')']))

def dpPcEnv : PcEnv DPS DP where
  modIn m := fun s => .ok (m != .str "enumdc_no_such_module".toList) s
  modGet m := pure (if m == .str "dataclasses".toList then .dcmod else .modObj)
  newParams args s := (.params s.params.size, { s with params := s.params.push args })
  isField o := pure (match o with | .fld _ => true | _ => false)
  delattr := dpDelattr
  typeFromAnn _ _ := throw (.typeError "~_get_type_from_annotation")
  getField := dpGetField
  initFn := dpInitFn
  execCreate txt _ _ := fun s =>
    .ok ((dpRetNames txt).map DP.fn) { s with txts := s.txts.push (String.ofList txt) }
  updateAbstract o := pure o
  newTuple items s := (.tup (items.map dpKey), s)
  annNames _ := []
  missing := .missing
  falseO := .bool false
  fieldMark := .mark 0
  initVarMark := .mark 2
  replaceO := .replaceO
  recReprO := .recRepr
  frozenErrO := .frozenErr
  autoDocO := .autoDoc

def decDPv (j : Json) : DP := match j with
  | .bool b => .bool b
  | .num _ => .int ((j.getInt?).toOption.getD 0)
  | .str s => .str s.toList
  | _ => .none

def dpAnnT : String → DP
  | "classvar" => .cvT
  | "initvar" => .ivT
  | "kw" => .kwT
  | _ => .intT

def dpOptBool (j : Json) : DP := match j with
  | .bool b => .bool b
  | _ => .none

/-- A `field(...)` of the spec (`kw_only` `MISSING` for `None`). -/
def dpSpecField (f : Json) : DPF :=
  let g (k : String) : Json := (f.getObjVal? k).toOption.getD .null
  let dflt : DP := match g "default" with
    | .null => .missing
    | dj => if g "unhash" == Json.bool true then .lst else decDPv dj
  let fac : DP := match g "factory" with
    | .null => .missing
    | fj => .fac ((fj.getNat?).toOption.getD 0)
  { default := dflt, factory := fac, init := dpOptBool (g "init"), repr := dpOptBool (g "repr"),
    hash := dpOptBool (g "hash"), compare := dpOptBool (g "compare"), kw := match g "kw" with
      | .bool b => .bool b
      | _ => .missing }

def jTrue (j : Json) (k : String) : Bool := match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

def jStr (j : Json) (k : String) : String := match j.getObjVal? k with
  | .ok (.str x) => x
  | _ => ""

def dpArr (j : Json) (k : String) : Array Json := ((j.getObjVal? k).toOption.bind (·.getArr?.toOption)).getD #[]

def dpMarkName : DP → String
  | .mark 0 => "_FIELD"
  | .mark 1 => "_FIELD_CLASSVAR"
  | .mark 2 => "_FIELD_INITVAR"
  | _ => "?"

/-- One base: a plain class (`__post_init__` maybe) or a built dataclass, its dict as its processing left it. -/
def dpAddBase (s : DPS) (ib : Nat × Json) : DPS :=
  let (i, b) := ib
  if jTrue b "plain" then
    let d : IDict DP := (if jTrue b "post" then [("__post_init__".toList, DP.post)] else []) ++
      [("__doc__".toList, DP.none)]
    { s with cd := s.cd.push d, names := s.names.push s!"P{i}".toList }
  else
    let (s1, fs, d) := (dpArr b "fields").foldl (fun (acc : DPS × List (List Char × Nat) × IDict DP) (fj : Json) =>
      let (s0, fs, d) := acc
      let name := jStr fj "name"
      let kind := jStr fj "kind"
      let f0 := dpSpecField fj
      let k : Nat := if kind == "classvar" then 1 else if kind == "initvar" then 2 else 0
      let f := { f0 with name := .str name.toList, type := dpAnnT kind, ftype := .mark k }
      let d' := if f.default == .missing then d else dictPut d name.toList f.default
      ({ s0 with flds := s0.flds.push f }, fs ++ [(name.toList, s0.flds.size)], d')) (s, [], [])
    let fr := decDPv ((b.getObjVal? "frozen").toOption.getD .null)
    let pi := s1.params.size
    let s2 := { s1 with params := s1.params.push [.none, .none, .none, .none, .none, fr] }
    let d2 := d ++ [("__dataclass_fields__".toList, .fdict (fs.map (·.2))), ("__dataclass_params__".toList, .params pi),
      ("__doc__".toList, .autoDoc)]
    { s2 with cd := s2.cd.push d2, names := s2.names.push s!"B{i}".toList }

def runDP (j : Json) : Except String Json := do
  let pj ← field j "params"
  let pv (k : String) : DP := decDPv ((pj.getObjVal? k).toOption.getD .null)
  let bases := dpArr j "bases"
  let modName : List Char := (jStr j "module").toList
  let s0 : DPS := { cd := #[[]], names := #["C".toList], nbases := bases.size, hook := jStr j "hook",
                    modName := if modName == "here".toList then "M".toList else modName }
  let s1 := (bases.toList.zipIdx.map (fun (b, i) => (i, b))).foldl dpAddBase s0
  -- `C`'s namespace, in order.
  let (s2, anns, d) := (dpArr j "anns").foldl (fun (acc : DPS × IDict DP × IDict DP) (aj : Json) =>
    let (s, anns, d) := acc
    let name := (jStr aj "name").toList
    let kind := jStr aj "kind"
    let aT := ((aj.getObjVal? "attr").toOption.bind (·.getArr?.toOption)).getD #[]
    let tag := ((aT.getD 0 .null).getStr?.toOption).getD ""
    let anns' := dictPut anns name (dpAnnT kind)
    if tag == "value" then (s, anns', dictPut d name (decDPv (aT.getD 1 .null)))
    else if tag == "list" then (s, anns', dictPut d name .lst)
    else if tag == "field" then
      ({ s with flds := s.flds.push (dpSpecField (aT.getD 1 .null)) }, anns', dictPut d name (.fld s.flds.size))
    else (s, anns', d)) (s1, [], [])
  let (s3, d1) := match j.getObjVal? "stray" with
    | .ok (.str n) => ({ s2 with flds := s2.flds.push {} }, dictPut d n.toList (.fld s2.flds.size))
    | _ => (s2, d)
  let d2 := (dpArr j "defined").foldl (fun (d : IDict DP) dj =>
    match (dj.getStr?.toOption.getD "") with
    | "__hashnone__" => dictPut d "__hash__".toList .none
    | "__doc__" => dictPut d "__doc__".toList (.str "D".toList)
    | "__docempty__" => dictPut d "__doc__".toList (.str [])
    | "__slots__" => dictPut d "__slots__".toList (.tup [])
    | "__match_args__" => dictPut d "__match_args__".toList (.tup ["q".toList])
    | n => dictPut d n.toList (.ufn n.toList)) d1
  let d3 := if d2.any (·.1 == "__doc__".toList) then d2 else d2 ++ [("__doc__".toList, .none)]
  let d4 := if d3.any (·.1 == "__eq__".toList) && !d3.any (·.1 == "__hash__".toList) then
    d3 ++ [("__hash__".toList, .none)] else d3
  let s4 := dpSetCd s3 0 d4
  let A := { dpAnnEnv anns with mro := dpMro bases.size }
  let r := processClassS dpEnv A dpFnHeap dpSlotsEnv dpPcEnv (.cls 0) (pv "init") (pv "repr") (pv "eq") (pv "order")
    (pv "unsafe_hash") (pv "frozen") (pv "match_args") (pv "kw_only") (pv "slots") (pv "weakref_slot") s4
  let (out, s) : Json × DPS := match r with
    | .ok _ s =>
      let fd := match ((s.cd.getD 0 []).find? (·.1 == "__dataclass_fields__".toList)) with
        | some (_, .dict i) => s.dicts.getD i []
        | _ => []
      (toJson [toJson "ok", toJson (fd.map (fun (n, f) => match f with
        | .fld i => let fr := s.flds.getD i default
          toJson [String.ofList n, dpMarkName fr.ftype, dpKind s fr.kw]
        | _ => toJson [String.ofList n, "?", "?"]))], s)
    | .error e s => (toJson [toJson "exc", toJson e.className, toJson e.message], s)
  pure (Json.mkObj [("ok", toJson [out, toJson s.log, toJson s.txts])])

end PyLean.CoreLibs.EnumDC
