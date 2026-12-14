import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.DcSlots
import PyLean.CoreLibs.EnumDC.DcProcessDiff

/-! Differential-testing cases `enumdc.dz_fields` and `enumdc.dz_slots`: `dcFields` (`fields(C)`, Lib/dataclasses.py:1465-1480)
and `addSlots` (`_add_slots`, :1345-1431) run over a universe mirroring a dataclass `C` the Python side builds for real,
while hooks change the dicts those functions iterate:
- a hooked field is a `Field` subclass whose `_field_type` getter (`dz_fields`) or `name` getter (`dz_slots`) changes the
  `fields` dict (`C.__dict__['__dataclass_fields__']`) on its `k`-th read (every read for `k = 0`), as `dpFieldAct`;
- a member `w` whose `__wrapped__` property (read by `hasattr` at :1398) adds `zz`, stores `w` again, or deletes
  `__dataclass_params__` in the class being iterated (the new class: `type_new` runs `__set_name__` on it), then raises
  `AttributeError`.
The Python side describes `C.__dict__` (each value a function by its free variables and the group of its `__class__`
cell, a wrapper, a property, `w`, the fields dict, or another object). `type(cls)(name, bases, d)` makes the namespace
`type_new` gives (Objects/typeobject.c): the items of `d` in order, then the `__weakref__` getset when it is a slot, then
a member descriptor for each other slot name in sorted order (`type_new_copy_slots` sorts them). -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

inductive ZO where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (s : List Char)
  /-- `0`: `C`, `1`: the new class. -/
  | cls (i : Nat)
  | typeT
  | bases
  | fd
  | fld (i : Nat)
  | mark (k : Nat)
  /-- A function by its free variables and the group of its `__class__` cell; `initfn` is `__init__`, `annfn` its
  `__annotate__`. -/
  | fn (fv : List (List Char)) (g : Option Nat)
  | initfn (fv : List (List Char)) (g : Option Nat)
  | annfn (fv : List (List Char)) (g : Option Nat)
  | wrap (fv : List (List Char)) (g : Option Nat)
  | prop (fv : List (List Char)) (g : Option Nat)
  | code (fv : List (List Char)) (g : Option Nat)
  | fvs (fv : List (List Char))
  | idx (fv : List (List Char))
  | clo (g : Option Nat)
  | cell (g : Nat)
  | w
  | other
  | dobj
  | slotsObj
  | annlib
  | fmtCls
  | fwdref
  /-- A `name` the hooked field's getter returns in place of its text: an object whose `__hash__` raises an exception
  of class `c` (`dz_slots`). -/
  | hraise (c : String)
  deriving Inhabited, DecidableEq

def zTxt : ZO → List Char
  | .str s => s
  | _ => []

structure ZF where
  name : List Char
  ftype : Nat
  hooked : Bool := false
  deriving Inhabited

structure ZS where
  flds : Array ZF := #[]
  fdt : DictSet.PyDict ZO ZO := {}
  /-- The namespaces of `C` and the new class. -/
  cd : Array (DictSet.PyDict (List Char) ZO) := #[{}, {}]
  dobj : IDict ZO := []
  slots : List (List Char) := []
  cells : Array ZO := #[]
  /-- `"fields"`: the `_field_type` getter is hooked; `"slots"`: the `name` getter. -/
  mode : String := ""
  fh : String := ""
  fhk : Nat := 0
  fcount : Nat := 0
  wh : String := ""
  whk : Nat := 0
  wcount : Nat := 0
  ann : ZO := .none
  /-- The stores of `type` on the hooked field (`dz_slots`). -/
  tset : Nat := 0
  deriving Inhabited

abbrev ZM := PyS ZS

def zSetCd (s : ZS) (i : Nat) (d : DictSet.PyDict (List Char) ZO) : ZS := { s with cd := s.cd.set! i d }

/-- The field hook's action on the `fields` dict (the getter of field `i`), as `dpFieldAct`. -/
def zFieldAct (s : ZS) (i : Nat) : ZS :=
  let d := s.fdt
  let items := DictSet.dictItemsList d
  let own : ZO := .str (s.flds.getD i default).name
  match s.fh with
  | "pop" => match items.getLast? with
    | some (k, _) => { s with fdt := tDel zTxt k d }
    | none => s
  | "add" => { s with flds := s.flds.push { name := "zz".toList, ftype := 0 },
                      fdt := tPut zTxt (.str "zz".toList) (.fld s.flds.size) d }
  | "delre" => match items.find? (·.1 == own) with
    | some (k, v) => { s with fdt := tPut zTxt k v (tDel zTxt k d) }
    | none => s
  | "delre0" => match items.head? with
    | some (k, v) => { s with fdt := tPut zTxt k v (tDel zTxt k d) }
    | none => s
  | "set" => match items.find? (·.1 == own) with
    | some (k, v) => { s with fdt := tPut zTxt k v d }
    | none => s
  | _ => s

def zFieldHook (i : Nat) (s : ZS) : ZS :=
  if !(s.flds.getD i default).hooked then s else
  let c := s.fcount + 1
  let s1 := { s with fcount := c }
  if s.fhk == 0 || s.fhk == c then zFieldAct s1 i else s1

/-- A read of `w.__wrapped__`: the count, the `k`-th (or every) read acting on the new class. -/
def zWHook (s : ZS) : ZS :=
  if s.wh == "" then s else
  let c := s.wcount + 1
  let s1 := { s with wcount := c }
  if s.whk == 0 || s.whk == c then
    let t := s1.cd.getD 1 {}
    match s.wh with
    | "add" => zSetCd s1 1 (tPut id "zz".toList (.int 1) t)
    | "set" => zSetCd s1 1 (tPut id "w".toList .w t)
    | "del" => zSetCd s1 1 (tDel id "__dataclass_params__".toList t)
    | _ => s1
  else s1

def zAttrErr (n : List Char) : PyExc := .named "AttributeError" s!"~no attribute {String.ofList n}"

/-- The `dz_slots` name hook's outcome on a read that fires (`fh` one of these actions): a raise from the getter (a
`KeyError`, an instance of the `KeyError` subclass `enumdc_KE`, a `TypeError`), or a name that is not a `str`
(an object whose `__hash__` raises `enumdc_KE` or `ValueError`, the `int` `5`). -/
def zNameOut (fh : String) : Option (Except PyExc ZO) :=
  match fh with
  | "rKE" => some (.error (.named "KeyError" "'n'"))
  | "rKEs" => some (.error (.named "enumdc_KE" "'n'"))
  | "rTE" => some (.error (.typeError "n"))
  | "hKEs" => some (.ok (.hraise "enumdc_KE"))
  | "hVE" => some (.ok (.hraise "ValueError"))
  | "int" => some (.ok (.int 5))
  | _ => none

/-- Whether the read of the hooked field `i`'s getter in state `s` fires. -/
def zFires (s : ZS) (i : Nat) : Bool :=
  (s.flds.getD i default).hooked && (s.fhk == 0 || s.fhk == s.fcount + 1)

def zGetattr (o : ZO) (n : List Char) : ZM ZO := fun s0 =>
  let nameOut : Option (Except PyExc ZO) := match o with
    | .fld i => if s0.mode == "slots" && n == "name".toList && zFires s0 i then zNameOut s0.fh else none
    | _ => none
  let s := match o with
    | .fld i =>
      if (s0.mode == "fields" && n == "_field_type".toList) || (s0.mode == "slots" && n == "name".toList) then
        zFieldHook i s0 else s0
    | .w => if n == "__wrapped__".toList then zWHook s0 else s0
    | _ => s0
  let fnAttr (fv : List (List Char)) (g : Option Nat) : Option ZO :=
    if n == "__code__".toList then some (.code fv g)
    else if n == "__closure__".toList then some (if g.isSome then .clo g else .none)
    else none
  let r : Option ZO := match o with
    | .cls i =>
      if n == "__name__".toList || n == "__qualname__".toList then some (.str "C".toList)
      else if n == "__bases__".toList then some .bases
      else tGet id (s.cd.getD i {}) n
    | .fld i =>
      let f := s.flds.getD i default
      if n == "name".toList then some (.str f.name)
      else if n == "_field_type".toList then some (.mark f.ftype)
      else if n == "doc".toList then some .none
      else none
    | .fn fv g => fnAttr fv g
    | .initfn fv g => if n == "__annotate__".toList then some s.ann else fnAttr fv g
    | .annfn fv g => if n == "__generated_by_dataclasses__".toList then some (.bool true) else fnAttr fv g
    | .wrap fv g => if n == "__wrapped__".toList then some (.fn fv g) else none
    | .prop fv g =>
      if n == "fget".toList then some (.fn fv g)
      else if n == "fset".toList || n == "fdel".toList then some .none
      else none
    | .code fv _ => if n == "co_freevars".toList then some (.fvs fv) else none
    | .fvs fv => if n == "index".toList then some (.idx fv) else none
    | .cell g => if n == "cell_contents".toList then some (s.cells.getD g .none) else none
    | .annlib => if n == "Format".toList then some .fmtCls else none
    | .fmtCls => if n == "FORWARDREF".toList then some .fwdref else none
    | _ => none
  match nameOut with
  | some (.error e) => .error e s
  | some (.ok v) => .ok v s
  | none =>
  match r with
  | some v => .ok v s
  | none => .error (zAttrErr n) s

/-- `type(cls)(name, bases, d)` (a new class `1` with the namespace `type_new` builds), and `tuple.index`. -/
def zCall (f : ZO) (args : List ZO) : ZM ZO := fun s =>
  match f, args with
  | .typeT, [_, _, .dobj] =>
    let mem := ((s.slots.filter (· != "__weakref__".toList)).mergeSort (fun a b => decide (a ≤ b))).map
      (fun n => (n, ZO.other))
    let wk := if s.slots.contains "__weakref__".toList then [("__weakref__".toList, ZO.other)] else []
    .ok (.cls 1) (zSetCd s 1 (tOfItems id (s.dobj ++ wk ++ mem)))
  | .idx fv, [.str x] => match fv.idxOf? x with
    | some i => .ok (.int i) s
    | none => .error (.named "ValueError" "tuple.index(x): x not in tuple") s
  | _, _ => .error (.typeError "~not callable") s

def zSetattr (o : ZO) (n : List Char) (v : ZO) : ZM Unit := fun s =>
  match o with
  | .cls i => if n == "__qualname__".toList then .ok () s else .ok () (zSetCd s i (tPut id n v (s.cd.getD i {})))
  | .fld i => .ok () (if n == "type".toList && (s.flds.getD i default).hooked then { s with tset := s.tset + 1 } else s)
  | .cell g => .ok () { s with cells := s.cells.set! g v }
  | _ => .error (.typeError "~setattr") s

def zEnv : DcEnv ZS ZO where
  repr _ := pure "<obj>".toList
  str _ := pure "<obj>".toList
  truth o := pure (match o with | .none => false | .bool b => b | _ => true)
  call := zCall
  hash _ := pure 0
  getattr := zGetattr
  getitem c i := match c, i with
    | .clo (some g), .int _ => pure (.cell g)
    | _, _ => throw (.typeError "~not subscriptable")
  isNone o := o == .none
  asStr o := match o with | .str s => some s | _ => none
  asInt o := match o with | .int n => some n | _ => none
  ofStr s := .str s
  tupleItems _ := none
  excParent c := if c == "enumdc_KE" then ["KeyError"] else builtinParent c
  same a b := a == b
  typeOf _ := .typeT
  noneO := .none
  fmt _ := pure "<obj>".toList
  isType o := pure (match o with | .cls _ => true | _ => false)
  isStrInst o := pure (match o with | .str _ => true | _ => false)
  getattrO _ _ := throw (.typeError "~getattr")
  setattr := zSetattr
  objSetattr _ _ _ := pure ()
  iter _ := throw (.typeError "~iter")
  next _ := pure none
  iterAll _ := throw (.typeError "~iter")
  dictTab s o := match o with
    | .fd => some s.fdt
    | _ => none
  neZero _ := pure true
  proxyable _ := false
  tpName _ := "object".toList
  proxy o := o

def zAnnEnv (anns : IDict ZO) : AnnEnv ZS ZO where
  annlib := .annlib
  eqB a b := pure (a == b)
  mro o := match o with | .cls _ => [o, .other] | _ => []
  getAnn _ _ := pure anns
  typeRepr _ := throw (.typeError "~type_repr")
  argExc c _ := .named c ""
  trueO := .bool true

def zSlotsEnv : SlotsEnv ZS ZO where
  clsTab s o := match o with | .cls i => s.cd.getD i {} | _ => {}
  keyOf := zTxt
  mkDict items s := (.dobj, { s with dobj := items })
  mkSlots so s := (.slotsObj, { s with slots := match so with
    | .tuple ns => ns
    | .dict items => items.map (·.1) })
  isFunc o := pure (match o with | .fn .. | .initfn .. | .annfn .. => true | _ => false)
  isProp o := pure (match o with | .prop .. => true | _ => false)
  unwrap o := pure (match o with | .wrap fv g => .fn fv g | _ => o)
  annGetO _ k := match k with
    | .hraise c => throw (.named c "h")
    | .int n => throw (.named "KeyError" s!"{n}")
    | _ => throw (.typeError "~unhashable")
  getstateO := .fn [] none
  setstateO := .fn [] none
  fieldMark := .mark 0

/-- `[freevars, group]` of the Python side's description. -/
def zFnDesc (j : Json) : List (List Char) × Option Nat :=
  let a := (j.getArr?.toOption).getD #[]
  let fv := (((a.getD 0 .null).getArr?.toOption).getD #[]).toList.map (fun x => ((x.getStr?.toOption).getD "").toList)
  (fv, (a.getD 1 .null).getNat?.toOption)

def zDescVal (key : String) (e : Json) : ZO :=
  let a := (e.getArr?.toOption).getD #[]
  let kind := ((a.getD 1 .null).getStr?.toOption).getD ""
  let (fv, g) := zFnDesc (a.getD 2 .null)
  match kind with
  | "fn" => if key == "__init__" then .initfn fv g else .fn fv g
  | "wrap" => .wrap fv g
  | "prop" => .prop fv g
  | "w" => .w
  | "fd" => .fd
  | _ => .other

def zCellCount (desc : Array Json) (ann : Json) : Nat :=
  let gs := (desc.toList.map fun e => (zFnDesc (((e.getArr?.toOption).getD #[]).getD 2 .null)).2) ++ [(zFnDesc ann).2]
  (gs.filterMap id).foldl (fun m g => max m (g + 1)) 0

def runDZ (fn : String) (j : Json) : Except String Json := do
  let fl := dpArr j "fields"
  let flds : Array ZF := fl.map fun f =>
    let kind := jStr f "kind"
    { name := (jStr f "name").toList, ftype := if kind == "classvar" then 1 else if kind == "initvar" then 2 else 0,
      hooked := jTrue f "hooked" }
  let fdt := tOfItems zTxt (flds.toList.zipIdx.map (fun (f, i) => (ZO.str f.name, ZO.fld i)))
  let nat (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0
  let s0 : ZS := { flds := flds, fdt := fdt, fh := jStr j "fh", fhk := nat "fhk",
                   mode := if fn == "dz_fields" then "fields" else "slots" }
  let fdOut (s : ZS) : Json := toJson ((DictSet.dictItemsList s.fdt).map (fun p => String.ofList (zTxt p.1)))
  let errJ (e : PyExc) : Json := toJson [toJson "exc", toJson e.className, toJson e.message]
  if fn == "dz_fields" then
    let s1 := zSetCd s0 0 (tOfItems id [("__dataclass_fields__".toList, ZO.fd)])
    match dcFields zEnv (.mark 0) (.cls 0) s1 with
    | .ok fs s => pure (Json.mkObj [("ok", toJson [toJson [toJson "ok", toJson (fs.map fun f => match f with
        | .fld i => String.ofList (s.flds.getD i default).name
        | _ => "?")], fdOut s])])
    | .error e s => pure (Json.mkObj [("ok", toJson [errJ e, fdOut s])])
  else
    let desc := dpArr j "desc"
    let annJ := (j.getObjVal? "ann").toOption.getD .null
    let (afv, ag) := zFnDesc annJ
    let cd0 : IDict ZO := desc.toList.map fun e =>
      let key := ((((e.getArr?.toOption).getD #[]).getD 0 .null).getStr?.toOption).getD ""
      (key.toList, zDescVal key e)
    let ncell := zCellCount desc annJ
    let s1 := { zSetCd s0 0 (tOfItems id cd0) with
      wh := jStr j "wh", whk := nat "whk", ann := .annfn afv ag,
      cells := (List.replicate ncell (ZO.cls 0)).toArray }
    let anns : IDict ZO := flds.toList.map (fun f => (f.name, ZO.other))
    let pj := (j.getObjVal? "params").toOption.getD .null
    let frozen : ZO := .bool (jTrue pj "frozen")
    let wk : ZO := .bool (jTrue j "weakref_slot")
    match addSlots zEnv (zAnnEnv anns) zSlotsEnv (.cls 0) frozen wk .fd s1 with
    | .ok _ s =>
      let keys := (DictSet.dictItemsList (s.cd.getD 1 {})).map (fun p => String.ofList p.1)
      let gs := (List.range s.cells.size).filter (fun g => s.cells.getD g .none == .cls 1)
      pure (Json.mkObj [("ok", toJson [toJson [toJson "ok", toJson keys, toJson gs, toJson s.tset], fdOut s])])
    | .error e s => pure (Json.mkObj [("ok", toJson [errJ e, fdOut s])])

end PyLean.CoreLibs.EnumDC
