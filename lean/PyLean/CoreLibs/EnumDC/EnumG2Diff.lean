import PyLean.CoreLibs.EnumDC.EnumMemberDiff
import PyLean.CoreLibs.EnumDC.EnumTypeG2

/-! Differential-testing cases `enumdc.e2_*` for `EnumG2.lean` and `_dataclass_repr`. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- A value given to `Enum._generate_next_value_`. -/
inductive GV where
  | int (n : Int)
  /-- The `float` `p / 2`. -/
  | half (p : Int)
  | str (s : String)
  | tup (l : List Int)
  /-- An object whose `__lt__` and `__gt__` raise `cls('lt')`. -/
  | lb (cls : String)
  /-- An `object()` with no order and no `+`. -/
  | noord (k : Nat)
  /-- An object ordered by `k` against `int`, `float` and its own kind, whose `+` raises `addCls('add')` and whose
  `repr` raises `ValueError('r')` when `reprBoom`. -/
  | ab (k : Int) (addCls : String) (reprBoom : Bool)
  deriving Inhabited

def gvParent : String → List String
  | "TE" => ["TypeError"]
  | c => builtinParent c

def gvExc (cls msg : String) : PyExc :=
  .named cls (if cls == "KeyError" then s!"'{msg}'" else msg)

def halfRepr (p : Int) : String :=
  let a := p.natAbs
  (if p < 0 then "-" else "") ++ toString (a / 2) ++ (if a % 2 = 1 then ".5" else ".0")

def tupRepr (l : List Int) : String :=
  match l with
  | [x] => s!"({x},)"
  | _ => "(" ++ ", ".intercalate (l.map toString) ++ ")"

def gvRepr : GV → Py String
  | .int n => .ok (toString n)
  | .half p => .ok (halfRepr p)
  | .str s => .ok (String.ofList (strRepr s.toList))
  | .tup l => .ok (tupRepr l)
  | .lb c => .ok s!"<L {c}>"
  | .noord k => .ok s!"<N {k}>"
  | .ab k _ b => if b then .error (.valueError "r") else .ok s!"<A {k}>"

def intLexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then intLexLt as bs else decide (a < b)

/-- `bool(a < b)`, the reflected `b > a` included. -/
def gvLt : GV → GV → Py Bool
  | .lb c, _ => .error (gvExc c "lt")
  | _, .lb c => .error (gvExc c "lt")
  | .int a, .int b => .ok (decide (a < b))
  | .int a, .half q => .ok (decide (2 * a < q))
  | .half p, .int b => .ok (decide (p < 2 * b))
  | .half p, .half q => .ok (decide (p < q))
  | .str a, .str b => .ok (strLt a.toList b.toList)
  | .tup a, .tup b => .ok (intLexLt a b)
  | .ab k _ _, .int n => .ok (decide (k < n))
  | .ab k _ _, .half q => .ok (decide (2 * k < q))
  | .ab k _ _, .ab k' _ _ => .ok (decide (k < k'))
  | .int n, .ab k _ _ => .ok (decide (k > n))
  | .half p, .ab k _ _ => .ok (decide (2 * k > p))
  | _, _ => .error (.typeError "~'<' not supported")

def gvSucc : GV → Py GV
  | .int n => .ok (.int (n + 1))
  | .half p => .ok (.half (p + 2))
  | .ab _ c _ => .error (gvExc c "add")
  | _ => .error (.typeError "~unsupported operand type(s) for +")

def gvOps : Ops GV where
  same _ _ := false
  hash _ := .ok 0
  eq _ _ := .ok false
  lt := gvLt
  gt a b := gvLt b a
  asInt v := match v with | .int n => some n | _ => none
  ofInt n := .int n
  succ := gvSucc
  index _ := .ok 0
  bitLength _ := .ok 0
  typeName _ := "object"
  truth _ := .ok true
  repr := gvRepr
  tupleItems _ := none
  excParent := gvParent

def decGV (j : Json) : Except String GV := do
  match j with
  | .num _ => pure (.int (← j.getInt?))
  | .str s => pure (.str s)
  | _ =>
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "half" => pure (.half (← (a.getD 1 .null).getInt?))
    | "tup" => pure (.tup (← (← (a.getD 1 .null).getArr?).toList.mapM (·.getInt?)))
    | "lb" => pure (.lb (← (a.getD 1 .null).getStr?))
    | "noord" => pure (.noord (← (a.getD 1 .null).getNat?))
    | "ab" => pure (.ab (← (a.getD 1 .null).getInt?) (← (a.getD 2 .null).getStr?) (← (a.getD 3 .null).getBool?))
    | s => throw s!"unknown value {s}"

def gvJ : GV → Json
  | .int n => toJson n
  | v => toJson ((gvRepr v).toOption.getD "?")

/-- An `Env` over the kinds of a class `__dict__` value: `"pf"` (an `enum.property` with an `fget`), `"pn"` (one
whose `fget` is `None`), anything else (not an `enum.property`). -/
def kindEnv : Env Unit String where
  repr _ := pure []
  str _ := pure []
  truth _ := pure true
  call _ _ := pure "None"
  hash _ := pure 0
  getattr o _ := pure (if o == "pf" then "f" else "None")
  getitem _ _ := pure "None"
  isNone o := o == "None"
  asStr _ := none
  asInt _ := none
  ofStr s := String.ofList s
  tupleItems _ := none
  excParent := builtinParent

def strsJ (l : List (List Char)) : Json := toJson (l.map String.ofList)

def decStrs (j : Json) : Except String (List (List Char)) := do
  pure ((← j.getArr?).toList.filterMap fun x => (x.getStr?.toOption.map String.toList))


/-- A fallible lookup: `["raise", cls, msg]` raises, anything else is decoded by `ok`. -/
def decLook {α : Type} (j : Json) (ok : Json → Except String α) : Except String (PyS Unit α) := do
  match j with
  | .arr a =>
    if (a.getD 0 .null) == Json.str "raise" then
      pure (throw (.named (← (a.getD 1 .null).getStr?) (← (a.getD 2 .null).getStr?)))
    else pure (pure (← ok j))
  | _ => pure (pure (← ok j))

def natsOf (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)

/-- One class of a case's graph. -/
structure CgRow where
  isObject : Bool := false
  isEnum : Bool := false
  hasMembers : Bool := false
  memberType : Nat := 0
  valueRepr : Nat := 0
  names : List String := []
  mro : List Nat := []
  repr : String := ""
  dcRepr : Bool := false
  deriving Inhabited

/-- The class graph of a case: `cls` is a list of `[isObject, isEnum, hasMembers, memberType, valueRepr, inDict
names, mro, repr, dcRepr]`. -/
def decCG (j : Json) : Except String (CG Nat Nat × (Nat → List Char) × (Nat → Bool)) := do
  let cs ← (← (← field j "cls").getArr?).toList.mapM fun c => do
    let a ← c.getArr?
    let names ← (← (a.getD 5 .null).getArr?).toList.mapM (·.getStr?)
    let f0 ← (a.getD 0 .null).getBool?
    let f1 ← (a.getD 1 .null).getBool?
    let f2 ← (a.getD 2 .null).getBool?
    let f3 ← (a.getD 3 .null).getNat?
    let f4 ← (a.getD 4 .null).getNat?
    let f6 ← natsOf (a.getD 6 .null)
    let f7 ← (a.getD 7 .null).getStr?
    let f8 ← (a.getD 8 .null).getBool?
    let r : CgRow := ⟨f0, f1, f2, f3, f4, names, f6, f7, f8⟩
    pure r
  let row (i : Nat) : CgRow := cs.getD i default
  let g : CG Nat Nat :=
    { mro := fun i => (row i).mro, isObject := fun i => (row i).isObject, isEnum := fun i => (row i).isEnum,
      hasMembers := fun i => (row i).hasMembers, memberType := fun i => (row i).memberType,
      valueRepr := fun i => (row i).valueRepr, inDict := fun i n => (row i).names.contains (String.ofList n) }
  pure (g, fun i => (row i).repr.toList, fun i => (row i).dcRepr)

def optNat (j : Json) (k : String) : Option Nat :=
  match j.getObjValAs? Nat k with
  | .ok n => some n
  | .error _ => none

/-- `encPy`, a message that starts with `~` written as `?` (the harness writes `?` for those). -/
def encQ {α : Type} (enc : α → Json) : Py α → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.className),
      ("msg", toJson (if e.message.startsWith "~" then "?" else e.message))]

def runE2b (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "e2_cls" =>
    let (g, rp, dcr) ← decCG j
    let bases ← natsOf (← field j "bases")
    let own ← natsOf (← field j "own")
    let cn := "N".toList
    let setRepr : List Nat → PyS Unit (List Char) := fun _ => pure "?".toList
    let chk := runS (checkExisting g (fun c => pure (rp c)) cn bases)
    let dt := runS (findDataType g setRepr cn bases)
    let objC ← getNat j "object"
    let enumC ← getNat j "enum"
    let mx := runS (getMixins g setRepr objC enumC cn bases)
    let dr := runS (findDataRepr g (fun c => pure (dcr c)) bases)
    let drJ : DataRepr Nat Nat → Json := fun r => match r with
      | .valueRepr o => if o == 0 then Json.null else toJson o
      | .dataclass => toJson "dc"
      | .own b => toJson (own.getD b 0)
      | .none => Json.null
    pure (Json.mkObj [("ok", toJson [encPy (fun (_ : Unit) => Json.null) chk, encQ (fun (o : Option Nat) => toJson o) dt,
      encQ (fun (p : Nat × Nat) => toJson [p.1, p.2]) mx, encPy drJ dr])])
  | "e2_new" =>
    let k ← natsOf (← field j "k")
    let tbl ← (← (← field j "attrs").getArr?).toList.mapM fun t => do
      let o ← (← t.getArrVal? 0).getNat?
      let m ← (← t.getArrVal? 1).getStr?
      let r ← (← t.getArrVal? 2).getNat?
      pure (o, m, r)
    let ne : NewEnv Unit Nat :=
      { same := fun a b => a == b, noneO := k.getD 0 0, noneNew := k.getD 1 0, objectNew := k.getD 2 0,
        enumNew := k.getD 3 0,
        getattrD := fun o m => pure (((tbl.find? (fun t => t.1 == o && t.2.1 == String.ofList m)).map
          (fun t => t.2.2)).getD (k.getD 0 0)),
        hash := fun _ => pure 0, eqItem := fun a b => pure (a == b) }
    let mt ← getNat j "mt"
    let r := runS (findNew ne (optNat j "cnew") mt (optNat j "fe"))
    pure (encPy (fun (t : Nat × Bool × Bool) => toJson [toJson t.1, toJson t.2.1, toJson t.2.2]) r)
  | "e2_tdir" =>
    -- objects: 0 is `object` / `object.__new__`, 1 anything else
    let dm ← decLook (← field j "dirmix") decStrs
    let v : TypeDirView Unit Nat :=
      { isFlag := ← getBool j "flag", memberMapKeys := ← decLook (← field j "mapkeys") decStrs,
        memberNames := ← decLook (← field j "names") decStrs,
        newMember := ← decLook (← field j "newm") (fun x => do pure (if ← x.getBool? then 1 else 0)),
        isObjectNew := fun o => o == 0,
        initSubclass := ← decLook (← field j "init") (fun _ => pure 1),
        memberType := ← decLook (← field j "mtype") (fun x => do pure (if ← x.getBool? then 0 else 1)),
        isObject := fun o => o == 0,
        dir := fun _ => dm }
    pure (encPy strsJ (runS (enumTypeDir v)))
  | "e2_members" =>
    -- object 0 is what `cls._member_map_` gave; `getitem` reads its keys as they are when the proxy is indexed
    let mm : PyS Unit Nat ← decLook (← field j "map") (fun _ => pure 0)
    let isMap ← getBool j "ismap"
    let tn ← getStr j "tpname"
    let later ← decStrs (← field j "later")
    let r := runS (enumMembers mm (fun _ => isMap) (fun _ => tn))
    let gi : Nat → Nat → PyS Unit Nat := fun o k => if o == 0 then pure k else throw (.named "KeyError" "?")
    pure (encPy (fun (p : ProxyObj Nat) =>
      toJson ((List.range later.length).filterMap fun i =>
        match runS (p.getItem gi i) with
        | .ok k => later[k]?.map String.ofList
        | .error _ => none)) r)
  | "e2_pickle" =>
    let attrs ← decAttrs j
    let E : Env Unit DO := doEnv attrs
    -- the global `getattr`: the builtin, or rebound in enum's globals to the int 7
    let g : PyS Unit DO ← decLook (← field j "g") (fun x =>
      pure (if x == Json.str "rebind" then .a (.int 7) else .a (.fn "getattr")))
    let self : DO := .a (.ref 0)
    let isG : DO → Bool := fun o => match o with | .a (.fn "getattr") => true | _ => false
    if (← getStr j "which") == "rx" then
      pure (encPy (fun (t : DO × List DO) => toJson [doJ t.1, toJson (t.2.map doJ)]) (runS (enumReduceEx E self)))
    else
      pure (encPy (fun (t : DO × (DO × DO)) => toJson [toJson (isG t.1), doJ t.2.1, doJ t.2.2])
        (runS (pickleByEnumName E g self)))
  | "e2_trepr" =>
    let r := enumTypeRepr true (← getBool j "flag") (← getStr j "name").toList
    let hm ← getBool j "members"
    pure (Json.mkObj [("ok", toJson [toJson (String.ofList r), toJson (sigText (enumSignature hm))])])
  | _ => throw s!"unknown fn enumdc.{fn}"

def runE2 (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "e2_gen" =>
    let vals ← (← (← field j "vals").getArr?).toList.mapM decGV
    let start ← decGV (← field j "start")
    pure (encPy gvJ (enumGenerateG gvOps start vals))
  | "e2_dcrepr" =>
    let attrs ← decAttrs j
    let E : Env Unit DO := doEnv attrs
    let dcf : PyS Unit (List (List Char × DO)) ← match ← field j "fields" with
      | .str _ => pure (throw (.named "KeyError" "'dcf'"))
      | v => do
        let fs ← (← v.getArr?).toList.mapM fun p => do
          pure ((← (← p.getArrVal? 0).getStr?).toList, ← decDO (← p.getArrVal? 1))
        pure (pure fs)
    pure (strJ (runS (dataclassRepr E (.a (.ref 0)) dcf)))
  | "e2_dir" =>
    let mixin ← getBool j "mixin"
    let od ← decStrs (← field j "objdir")
    let inst ← decStrs (← field j "inst")
    let members ← decStrs (← field j "members")
    let mro ← (← (← field j "mro").getArr?).toList.mapM fun d => do
      (← d.getArr?).toList.mapM fun p => do
        pure ((← (← p.getArrVal? 0).getStr?).toList, ← (← p.getArrVal? 1).getStr?)
    let dv : DirView Unit String :=
      { mixin := mixin, objectDir := pure od, instDict := pure inst, memberKeys := members, mro := mro,
        isProp := fun k => pure (k == "pf" || k == "pn") }
    pure (encPy strsJ (runS (enumDir kindEnv dv)))
  | _ => runE2b fn j

end PyLean.CoreLibs.EnumDC
