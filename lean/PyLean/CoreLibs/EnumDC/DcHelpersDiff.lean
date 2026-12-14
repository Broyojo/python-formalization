import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.DcHelpersProps
import PyLean.CoreLibs.EnumDC.DcSlots

/-! Differential-testing cases `enumdc.d1_*` for `DcHelpers.lean`. The objects of a case are `D1`s: atoms whose `repr`,
`format` and truth the harness defines the way the Python side's classes do, and the objects of a case (fields,
classes, iterators) whose attributes the case gives. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- A difftest object. -/
inductive D1 where
  | int (n : Int)
  | str (s : String)
  | none
  | bool (b : Bool)
  /-- `repr`, `format` and `bool` raise `KeyError('r')`, `KeyError('f')`, `KeyError('b')`. -/
  | boom
  /-- `repr` is `t`, `format` is `'F' + t`. -/
  | txt (t : String)
  | missing
  /-- `_FIELD`, `_FIELD_CLASSVAR`, `_FIELD_INITVAR`. -/
  | mark (m : String)
  /-- The `Field` being shown. -/
  | selfF
  | emptyMeta
  /-- A metadata argument: `empty`, `kv`, `list`, `int`, `tuple`. -/
  | metaArg (k : String)
  | proxy (k : String)
  /-- A field of a case, by index; `fldm` for those of the `X` class. -/
  | fld (i : Nat)
  | fldm (i : Nat)
  /-- A class of a case, its `__dict__`, that mapping's `get`, a slots object, an iterator. -/
  | cls
  | cdict
  | cget
  | seq (xs : List String)
  | itr
  /-- Objects of the `d1_fields` case: the instance `o` of `P`, its fields dict, the class `X`, an instance of it, its
  property, `type`, a state list or generator. -/
  | inst
  | dictF
  | dictM
  | clsX
  | instX
  | prop
  | typeT
  | stl (xs : List Int)
  | gen (k : Nat)
  deriving Inhabited, DecidableEq

/-- The text of a `str` key. -/
def d1Txt : D1 → List Char
  | .str s => s.toList
  | _ => []

def d1Key (c : String) : PyExc := .named "KeyError" s!"'{c}'"

def d1Repr : D1 → Py (List Char)
  | .int n => .ok (toString n).toList
  | .str s => .ok (strRepr s.toList)
  | .none => .ok "None".toList
  | .bool b => .ok (if b then "True" else "False").toList
  | .boom => .error (d1Key "r")
  | .txt t => .ok t.toList
  | .missing => .ok "MISSING".toList
  | .mark m => .ok m.toList
  | .emptyMeta => .ok "frozendict()".toList
  | .proxy "kv" => .ok "mappingproxy({'k': 1})".toList
  | .proxy _ => .ok "mappingproxy({})".toList
  | _ => .ok "<obj>".toList

def d1Fmt : D1 → Py (List Char)
  | .int n => .ok (toString n).toList
  | .none => .ok "None".toList
  | .bool b => .ok (if b then "True" else "False").toList
  | .boom => .error (d1Key "f")
  | .txt t => .ok ("F" ++ t).toList
  | .missing => .ok "MISSING".toList
  | .mark m => .ok m.toList
  | o => d1Repr o

def d1Truth : D1 → Py Bool
  | .int n => .ok (n != 0)
  | .str s => .ok (s != "")
  | .none => .ok false
  | .bool b => .ok b
  | .boom => .error (d1Key "b")
  | _ => .ok true

def d1Attr (o : D1) (n : List Char) : PyExc :=
  let tn := match o with
    | .none => "NoneType"
    | .prop => "property"
    | .instX => "X"
    | _ => "object"
  match o with
  | .clsX | .typeT => .named "AttributeError" s!"type object '{if o == .clsX then "X" else "type"}' has no attribute '{String.ofList n}'"
  | _ => .named "AttributeError" s!"'{tn}' object has no attribute '{String.ofList n}'"

/-- The base `DcEnv` over a state `σ`. -/
def d1Env {σ : Type} : DcEnv σ D1 where
  repr o := liftPy (d1Repr o)
  str o := liftPy (d1Repr o)
  truth o := liftPy (d1Truth o)
  call _ _ := throw (.typeError "~not callable")
  hash _ := pure 0
  getattr o n := throw (d1Attr o n)
  getitem _ _ := throw (.typeError "~not subscriptable")
  isNone o := o == .none
  asStr o := match o with | .str s => some s.toList | _ => none
  asInt o := match o with | .int n => some n | _ => none
  ofStr s := .str (String.ofList s)
  tupleItems _ := none
  excParent := builtinParent
  same a b := a == b
  typeOf o := match o with | .instX => .clsX | .clsX => .typeT | _ => .typeT
  noneO := .none
  fmt o := liftPy (d1Fmt o)
  isType o := pure (o == .clsX || o == .cls || o == .typeT)
  isStrInst o := pure (match o with | .str _ => true | _ => false)
  getattrO _ _ := throw (.typeError "~getattr")
  setattr _ _ _ := pure ()
  objSetattr _ _ _ := pure ()
  iter o := throw (.typeError "~iter")
  next _ := pure none
  iterAll o := match o with | .seq xs => pure (xs.map .str) | _ => throw (.typeError "~iter")
  dictTab _ _ := none
  neZero _ := pure true
  proxyable o := match o with | .metaArg "empty" | .metaArg "kv" => true | _ => false
  tpName o := match o with | .metaArg k => k.toList | _ => "object".toList
  proxy o := match o with | .metaArg k => .proxy k | _ => .proxy "empty"

partial def decD1 (j : Json) : Except String D1 := do
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => pure (.int (← j.getInt?))
  | _ =>
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "b" => pure (.bool (← (a.getD 1 .null).getBool?))
    | "boom" => pure .boom
    | "txt" => pure (.txt (← (a.getD 1 .null).getStr?))
    | "missing" => pure .missing
    | "mark" => pure (.mark (← (a.getD 1 .null).getStr?))
    | s => throw s!"unknown d1 atom {s}"

def d1Arr (j : Json) (k : String) : Except String (List Json) := do pure (← (← field j k).getArr?).toList

def strPy (r : Py (List Char)) : Json := encPy (fun s => toJson (String.ofList s)) r

def runPy {σ α : Type} (x : PyS σ α) (s : σ) : Py α :=
  match x s with
  | .ok a _ => .ok a
  | .error e _ => .error e

/-- `Field.__slots__` in order, with the `FieldObj` slot of each. -/
def d1FieldSlots : List (FieldObj D1 → Option D1) :=
  [(·.name), (·.type), (·.default), (·.defaultFactory), (·.repr), (·.hash), (·.init), (·.compare), (·.metadata),
   (·.kwOnly), (·.doc), (·.fieldType)]

def delField (f : FieldObj D1) : String → FieldObj D1
  | "name" => { f with name := none }
  | "type" => { f with type := none }
  | "default" => { f with default := none }
  | "default_factory" => { f with defaultFactory := none }
  | "repr" => { f with repr := none }
  | "hash" => { f with hash := none }
  | "init" => { f with init := none }
  | "compare" => { f with compare := none }
  | "metadata" => { f with metadata := none }
  | "kw_only" => { f with kwOnly := none }
  | "doc" => { f with doc := none }
  | _ => { f with fieldType := none }

def fieldTn : List Char := "dataclasses.Field".toList

def runD1Field (j : Json) : Except String Json := do
  let dj ← field j "default"
  let isSelf := dj == toJson [toJson "self"]
  let d ← if isSelf then pure .missing else decD1 dj
  let fac ← decD1 (← field j "factory")
  let rest ← (← d1Arr j "rest").mapM decD1
  let mt : D1 := match j.getObjValAs? String "meta" with
    | .ok k => .metaArg k
    | .error _ => .none
  let kw ← decD1 (← field j "kw")
  let doc ← decD1 (← field j "doc")
  let E0 : DcEnv (FieldObj D1 × List Nat) D1 := d1Env
  let E : DcEnv (FieldObj D1 × List Nat) D1 :=
    { E0 with repr := fun o s => if o == .selfF then (if s.2.contains 0 then .ok "...".toList s else .error (.named "RuntimeError" "unexpected") s) else E0.repr o s }
  let view : FieldObj D1 × List Nat → FieldObj D1 := (·.1)
  let set : FieldObj D1 × List Nat → FieldObj D1 → FieldObj D1 × List Nat := fun s f => (f, s.2)
  let r := fieldInit E view set .emptyMeta d fac (rest.getD 0 .none) (rest.getD 1 .none) (rest.getD 2 .none)
    (rest.getD 3 .none) mt kw doc ({}, [])
  match r with
  | .error e s => pure (okJ1 (toJson [toJson "init", toJson e.className, toJson e.message,
      toJson (d1FieldSlots.map (fun sel => (sel s.1).isSome))]))
  | .ok () s =>
    let f0 := s.1
    let f1 := if isSelf then { f0 with default := some .selfF } else f0
    let f2 ← match ← field j "name" with
      | .null => pure f1
      | nj => do pure { f1 with name := some (← decD1 nj) }
    let f3 ← match ← field j "ft" with
      | .null => pure f2
      | fj => do pure { f2 with fieldType := some (← decD1 fj) }
    let f4 := match j.getObjValAs? String "del" with
      | .ok k => delField f3 k
      | .error _ => f3
    let rr : Running (FieldObj D1 × List Nat) := { get := (·.2), set := fun s l => (s.1, l) }
    let rep := runPy (fieldRepr E rr (fun _ => 0) .selfF fieldTn view) (f4, [])
    let ip := runPy (initParam E .missing fieldTn view) (f4, [])
    pure (okJ1 (toJson [strPy rep, strPy ip]))
where
  okJ1 (j : Json) : Json := Json.mkObj [("ok", j)]

def runD1 (fn : String) (j : Json) : Except String Json := do
  let E : DcEnv Unit D1 := d1Env
  match fn with
  | "d1_field" => runD1Field j
  | "d1_params" =>
    let a ← (← d1Arr j "args").mapM decD1
    let g (i : Nat) : Option D1 := some (a.getD i .none)
    let p0 : ParamsObj D1 := { init := g 0, repr := g 1, eq := g 2, order := g 3, unsafeHash := g 4, frozen := g 5, matchArgs := g 6, kwOnly := g 7, slots := g 8, weakrefSlot := g 9 }
    let p := match j.getObjValAs? String "del" with
      | .ok "init" => { p0 with init := none }
      | .ok "eq" => { p0 with eq := none }
      | .ok "weakref_slot" => { p0 with weakrefSlot := none }
      | _ => p0
    pure (strPy (runPy (paramsRepr E "dataclasses._DataclassParams".toList (fun _ => p)) ()))
  | "d1_initvar" =>
    let tj ← field j "t"
    let isCls := match tj with
      | .arr a => a.getD 0 .null == toJson "cls"
      | _ => false
    let x : D1 ← if isCls then pure .cls else decD1 tj
    let clsName : List Char := match tj with
      | .arr a => ((a.getD 1 .null).getStr?.toOption.getD "").toList
      | _ => []
    let unset ← getBool j "unset"
    let kind : D1 → IVType Unit D1 := fun o => if o == .cls then .cls clsName else .notType (pure ())
    let rep := runPy (initVarRepr E "dataclasses.InitVar".toList (fun _ => if unset then none else some x) kind) ()
    -- The heap: the `InitVar`s made so far, each with its `type` slot; the two the case starts with are not new.
    let X : IVHeap (List (D1 × Option D1)) D1 :=
      { newIV := fun s => (.mark s!"iv{s.length}", s ++ [(.mark s!"iv{s.length}", none)])
        slot := fun s o => ((s.find? (·.1 == o)).map (·.2)).getD none
        setSlot := fun s o v => s.map (fun p => if p.1 == o then (o, v) else p) }
    let s0 : List (D1 × Option D1) := [(.mark "iv0", some x), (.mark "iv1", none)]
    let (gName, gType) := match initVarClassGetitem X D1.cls x s0 with
      | .ok o s1 => (if s0.any (·.1 == o) then "old" else "InitVar", X.slot s1 o == some x)
      | .error _ _ => ("error", false)
    pure (Json.mkObj [("ok", toJson [strPy rep, toJson gName, toJson gType])])
  | "d1_tuple" =>
    let obj ← decD1 (← field j "obj")
    let names ← d1Arr j "names"
    let tab : List (Option D1) ← names.mapM fun n => do
      if n == toJson [toJson "del"] then pure none else pure (some (← decD1 n))
    let E' : DcEnv Unit D1 := { E with
      getattr := fun o n => match o with
      | .fld i => match tab.getD i none with
        | some v => pure v
        | none => throw (.named "AttributeError" s!"'dataclasses.Field' object has no attribute '{String.ofList n}'")
      | _ => throw (d1Attr o n) }
    pure (strPy (runPy (dcTupleStr E' obj ((List.range tab.length).map .fld)) ()))
  | "d1_assign" =>
    let fr ← decD1 (← field j "frozen")
    let nm ← decD1 (← field j "name")
    pure (strPy (runPy (fieldAssign E fr nm (← getStr j "value").toList (← getStr j "self").toList) ()))
  | "d1_fb" =>
    let calls ← (← d1Arr j "calls").mapM fun c => do
      let locals : Option (IDict D1) ← match ← field c "locals" with
        | .null => pure none
        | lj => do pure (some (← (← lj.getArr?).toList.mapM fun p => do
            pure ((← (← p.getArrVal? 0).getStr?).toList, D1.int (← (← p.getArrVal? 1).getInt?))))
      let oe : OverwriteErr ← match ← field c "oe" with
        | .bool b => pure (.bool b)
        | .str s => pure (.str s.toList)
        | _ => throw "oe"
      let rt : D1 ← match ← field c "rt" with
        | .null => pure .missing
        | v => pure (.int (← v.getInt?))
      let af : Option D1 ← match ← field c "af" with
        | .null => pure none
        | v => pure (some (.int (← v.getInt?)))
      let dec : Option (List Char) ← match ← field c "dec" with
        | .null => pure none
        | v => pure (some (← v.getStr?).toList)
      pure ({ name := (← getStr c "name").toList,
              args := (← (← d1Arr c "args").mapM (·.getStr?)).map String.toList,
              body := (← (← d1Arr c "body").mapM (·.getStr?)).map String.toList,
              locals := locals, returnType := rt, overwriteError := oe, unconditionalAdd := ← getBool c "ua",
              decorator := dec, annotationFields := af } : FnCall D1)
    let fb := calls.foldl (fun fb c => addFn fb c.name c.args c.body c.locals c.returnType c.overwriteError
      c.unconditionalAdd c.decorator c.annotationFields) (funcBuilderInit (D1.str "g"))
    let sj (s : List Char) : Json := toJson (String.ofList s)
    let oj (o : D1) : Json := match o with
      | .int n => toJson n
      | _ => toJson [toJson "r", toJson "MISSING"]
    pure (Json.mkObj [("ok", toJson [toJson (fb.names.map sj), toJson (fb.src.map sj), toJson (fb.globals == .str "g"),
      toJson (fb.locals.map fun p => toJson [sj p.1, oj p.2]),
      toJson (fb.overwriteErrors.map fun p => toJson [sj p.1, match p.2 with
        | .bool b => toJson b
        | .str s => sj s]),
      toJson (fb.unconditionalAdds.map fun p => sj p.1),
      toJson (fb.methodAnnotations.map fun p => toJson [sj p.1, toJson [oj p.2.1, oj p.2.2]])])])
  | "d1_slots" =>
    let wo ← getInt j "wo"
    let dofs ← getInt j "do"
    let sl ← getStr j "slots"
    let slotsObj : D1 := match sl with
      | "absent" => .none
      | "str" => .str "a"
      | "list" => .seq ["a", "b"]
      | "tuple" => .seq ["a"]
      | "dict" => .seq ["a", "b"]
      | "iter" => .itr
      | _ => .seq []
    let E' : DcEnv Unit D1 := { E with
      getattr := fun o n => match o, String.ofList n with
        | .cls, "__dict__" => pure .cdict
        | .cdict, "get" => pure .cget
        | .cls, "__weakrefoffset__" => pure (.int wo)
        | .cls, "__dictoffset__" => pure (.int dofs)
        | .cls, "__name__" => pure (.str "C")
        | .itr, "__next__" => pure .missing
        | _, _ => throw (d1Attr o n)
      call := fun f args => match f, args with
        | .cget, [.str "__slots__"] => pure slotsObj
        | _, _ => throw (.typeError "~not callable") }
    let r := runPy (getSlots E' .cls) ()
    pure (Json.mkObj [("ok", toJson [toJson wo, toJson dofs, encPy (fun (l : List D1) => toJson (l.map fun o =>
      match o with
      | .str s => toJson s
      | _ => toJson "?")) r])])
  | "d1_fields" =>
    let n ← getNat j "n"
    let st ← d1Arr j "state"
    let stObj : D1 ← match ← (st.getD 0 .null).getStr? with
      | "list" => pure (.stl ((List.range (← (st.getD 1 .null).getNat?)).map fun i => (((30 + i : Nat) : Int))))
      | "gen" => pure (.gen (← (st.getD 1 .null).getNat?))
      | _ => pure (.int 5)
    let marks ← (← d1Arr j "marks").mapM (·.getStr?)
    let fd ← getStr j "fd"
    -- the state: `o`'s attributes and the position of the state iterator
    let E' : DcEnv (List (String × D1) × Nat) D1 := { d1Env with
      getattr := fun o nm => match o, String.ofList nm with
        | .inst, "__dataclass_fields__" => pure .dictF
        | .fld _, "_field_type" => pure (.mark "_FIELD")
        | .fld i, "name" => pure (.str s!"f{i}")
        | .fldm i, "_field_type" => pure (.mark (marks.getD i ""))
        | .fldm i, "name" => pure (.str s!"m{i}")
        | .clsX, "__dataclass_fields__" =>
          if fd == "dict" then pure .dictM else if fd == "none" then pure .none else if fd == "prop" then pure .prop
          else throw (d1Attr o nm)
        | .instX, "__dataclass_fields__" =>
          if fd == "dict" then pure .dictM else if fd == "none" then pure .none
          else if fd == "prop" then throw (.named "RuntimeError" "p") else throw (d1Attr o nm)
        | _, _ => throw (d1Attr o nm)
      dictTab := fun _ o => match o with
        | .dictF => some (tOfItems d1Txt ((List.range n).map (fun i => (.str s!"f{i}", .fld i))))
        | .dictM => some (tOfItems d1Txt ((List.range marks.length).map (fun i => (.str s!"m{i}", .fldm i))))
        | _ => none
      getattrO := fun o nm => fun s => match o, nm with
        | .inst, .str k => match s.1.lookup k with
          | some v => .ok v s
          | none => .error (.named "AttributeError" s!"~{k}") s
        | _, _ => .error (.typeError "~getattr") s
      objSetattr := fun o nm v => fun s => match o, nm with
        | .inst, .str k => .ok () ((s.1.map fun p => if p.1 == k then (k, v) else p), s.2)
        | _, _ => .error (.typeError "~setattr") s
      iter := fun o => match o with
        | .stl _ | .gen _ => pure o
        | _ => throw (.typeError "'int' object is not iterable")
      next := fun o s => match o with
        | .stl xs => if h : s.2 < xs.length then .ok (some (.int xs[s.2])) (s.1, s.2 + 1) else .ok none s
        | .gen k => if s.2 < k then .ok (some (.int (20 + s.2))) (s.1, s.2 + 1) else .error (d1Key "g") s
        | _ => .ok none s }
    let mk : D1 := .mark "_FIELD"
    let s0 : List (String × D1) × Nat := ((List.range n).map fun i => (s!"f{i}", D1.int ((10 + i : Nat) : Int)), 0)
    let intsJ (l : List D1) : Json := toJson (l.map fun o => match o with | .int k => toJson k | _ => toJson "?")
    let r1 := dataclassGetstate E' mk .inst s0
    let (r1j, s1) := match r1 with
      | .ok l s => (encPy intsJ (.ok l), s)
      | .error e s => (encPy intsJ (.error e), s)
    let r2 := dataclassSetstate E' mk .inst stObj s1
    let (r2j, s2) := match r2 with
      | .ok () s => (Json.mkObj [("ok", Json.null)], s)
      | .error e s => (encPy (fun (_ : Unit) => Json.null) (.error e), s)
    let r3j := encPy intsJ (runPy (dataclassGetstate E' mk .inst) s2)
    let namesJ (l : List D1) : Json := toJson (l.map fun o => match o with | .fldm i => toJson s!"m{i}" | _ => toJson "?")
    let bj (r : Py Bool) : Json := encPy (fun b => toJson b) r
    pure (Json.mkObj [("ok", toJson [r1j, r2j, r3j, encPy namesJ (runPy (dcFields E' mk .clsX) s0),
      encPy namesJ (runPy (dcFields E' mk .instX) s0), bj (runPy (isDataclass E' .clsX) s0),
      bj (runPy (isDataclass E' .instX) s0), bj (runPy (isDataclassInstance E' .instX) s0),
      bj (runPy (isDataclassInstance E' .clsX) s0)])])
  | _ => throw s!"unknown fn enumdc.{fn}"

end PyLean.CoreLibs.EnumDC
