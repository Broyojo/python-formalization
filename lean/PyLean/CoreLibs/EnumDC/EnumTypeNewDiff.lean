import PyLean.CoreLibs.EnumDC.EnumG3Diff
import PyLean.CoreLibs.EnumDC.EnumTypeNew

/-! Differential-testing cases `enumdc.e4_new` for `EnumTypeNew.lean`: a real enum class built by
`EnumType.__new__` from a generated body. The harness records the namespace that reaches `type.__new__` and the class
right after it (its `__dict__`, `__mro__`, members), which this environment's `typeNew` gives back; everything else is
the model's. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- The objects of these cases. -/
inductive NO where
  | none
  | b (v : Bool)
  | i (n : Int)
  | s (t : String)
  | t (l : List NO)
  /-- Object `k` of the case's registry. -/
  | r (k : Nat)
  /-- Class `k` of the case's graph. -/
  | c (k : Nat)
  /-- The member of the new class with this name. -/
  | m (n : String)
  /-- `_proto_member` number `k`. -/
  | p (k : Nat)
  /-- A new `list`/`dict`, number `k`. -/
  | f (k : Nat) (kind : String)
  | sm (o : NO)
  /-- A bound method: its function and its `__self__`. -/
  | bm (f o : NO)
  | it
  deriving BEq, Inhabited

partial def decNO (j : Json) : Except String NO := do
  let a ← j.getArr?
  let tag ← (a.getD 0 .null).getStr?
  let x := a.getD 1 .null
  match tag with
  | "none" => pure .none
  | "b" => pure (.b (← x.getBool?))
  | "i" => pure (.i (← x.getInt?))
  | "s" => pure (.s (← x.getStr?))
  | "t" => pure (.t (← (← x.getArr?).toList.mapM decNO))
  | "r" => pure (.r (← x.getNat?))
  | "c" => pure (.c (← x.getNat?))
  | "m" => pure (.m (← x.getStr?))
  | "sm" => pure (.sm (← decNO x))
  | "f" => pure (.f 1000000 (← x.getStr?))
  | "bm" => pure (.bm (← decNO x) (← decNO (a.getD 2 .null)))
  | _ => throw s!"bad object tag {tag}"

/-- The dynamic state: the new class's `__dict__`, its number, the lists of `str`, the placeholders, the fresh
counter, what `typeNew` was given, the iterator's position. -/
structure E4S where
  own : List (Name × NO) := []
  newC : Option Nat := Option.none
  lists : List (Nat × List Name) := []
  freshLists : List (Nat × List Name) := []
  protos : List (Nat × NO) := []
  next : Nat := 0
  tnArg : Option (List (Name × NO)) := Option.none
  pos : Nat := 0

partial def encNO (st : E4S) : NO → Json
  | .none => toJson ["none"]
  | .b v => Json.arr #[toJson "b", toJson v]
  | .i n => Json.arr #[toJson "i", toJson n]
  | .s t => Json.arr #[toJson "s", toJson t]
  | .t l => Json.arr #[toJson "t", Json.arr (l.map (encNO st)).toArray]
  | .r k => Json.arr #[toJson "r", toJson k]
  | .c k => Json.arr #[toJson "c", toJson k]
  | .m n => Json.arr #[toJson "m", toJson n]
  | .p k => Json.arr #[toJson "p", encNO st (((st.protos.find? (·.1 == k)).map (·.2)).getD .none)]
  | .f _ kind => Json.arr #[toJson "f", toJson kind]
  | .sm o => Json.arr #[toJson "sm", encNO st o]
  | .bm f o => Json.arr #[toJson "bm", encNO st f, encNO st o]
  | .it => toJson ["it"]

def encItems (st : E4S) (l : List (Name × NO)) : Json :=
  Json.arr (l.map fun p => Json.arr #[toJson (String.ofList p.1), encNO st p.2]).toArray

def decItemsNO (j : Json) : Except String (List (Name × NO)) := do
  (← j.getArr?).toList.mapM fun p => do pure ((← (← p.getArrVal? 0).getStr?).toList, ← decNO (← p.getArrVal? 1))

/-- A table entry `["ok", o]` or `["exc", cls, msg]`. -/
def decOkNO (t : Json) : Except String (Except (String × String) NO) := do
  let a ← t.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "ok" => pure (.ok (← decNO (a.getD 1 .null)))
  | _ => pure (.error (← (a.getD 1 .null).getStr?, ← (a.getD 2 .null).getStr?))

def typeNameNO : NO → String
  | .none => "NoneType"
  | .b _ => "bool"
  | .i _ => "int"
  | .s _ => "str"
  | .t _ => "tuple"
  | _ => "object"

def intOf : NO → Option Int
  | .i n => some n
  | .b v => some (if v then 1 else 0)
  | _ => Option.none

/-- `PyObject_RichCompareBool(a, b, Py_EQ)` on the values of these cases. -/
partial def eqNO (a b : NO) : Py Bool :=
  if a == b then .ok true else
  match intOf a, intOf b with
  | some x, some y => .ok (x == y)
  | _, _ => match a, b with
    | .t l1, .t l2 => if l1.length != l2.length then .ok false else
        (l1.zip l2).foldlM (fun acc (x, y) => if !acc then .ok false else eqNO x y) true
    | _, _ => .ok false

def strLtS (a b : String) : Bool := strLt a.toList b.toList

/-- `bool(a < b)` on the values of these cases. -/
partial def ltNO (a b : NO) : Py Bool :=
  match intOf a, intOf b with
  | some x, some y => .ok (decide (x < y))
  | _, _ => match a, b with
    | .s x, .s y => .ok (strLtS x y)
    | .t l1, .t l2 =>
      let rec go : List NO → List NO → Py Bool
        | [], [] => .ok false
        | [], _ => .ok true
        | _, [] => .ok false
        | x :: xs, y :: ys => match eqNO x y with
          | .error e => .error e
          | .ok true => go xs ys
          | .ok false => ltNO x y
      go l1 l2
    | _, _ => .error (.typeError s!"'<' not supported between instances of '{typeNameNO a}' and '{typeNameNO b}'")

def e4Parent : String → List String := builtinParent

def lookupS (l : List (Nat × String × α)) (c : Nat) (n : Name) : Option α :=
  (l.find? (fun t => t.1 == c && t.2.1 == String.ofList n)).map (·.2.2)

def runE4 (j : Json) : Except String Json := do
  let (g0, _, dcr) ← decCG j
  let regO : Nat → NO := fun k => if k == 0 then .none else .r k
  let g : CG Nat NO :=
    ⟨g0.mro, g0.isObject, g0.isEnum, g0.hasMembers, g0.memberType, fun c => regO (g0.valueRepr c), g0.inDict⟩
  let own ← natsOf (← field j "own")
  let bases ← natsOf (← field j "bases")
  let k ← natsOf (← field j "k")
  let ga ← (← (← field j "ga").getArr?).toList.mapM fun t => do
    pure (← (← t.getArrVal? 0).getNat?, ← (← t.getArrVal? 1).getStr?, ← decOkNO (← t.getArrVal? 2))
  let sms ← natsOf (← field j "sms")
  let truthT ← (← (← field j "truth").getArr?).toList.mapM fun t => do
    pure (← (← t.getArrVal? 0).getNat?, ← (← t.getArrVal? 1).getBool?)
  let lists ← (← (← field j "lists").getArr?).toList.mapM fun t => do
    pure (← (← t.getArrVal? 0).getNat?, (← decStrs (← t.getArrVal? 1)))
  let inp ← (← field j "inp").getArr?
  let items0 ← decItemsNO (inp.getD 0 .null)
  let names0 ← decStrs (inp.getD 1 .null)
  let setOrd ← decStrs (← field j "setorder")
  let kwn ← decStrs (← field j "kwnames")
  let bnd : Option NO ← match ← field j "bndo" with
    | .null => pure Option.none
    | b => do pure (some (← decNO b))
  let simple ← getBool j "simple"
  let tn ← field j "tn"
  -- the class right after `type.__new__`, as the harness recorded it
  let tnRes : Except (String × String) (Nat × List (Name × NO) × List Nat × List (Name × String) × List Name ×
      List (String × NO) × List (String × Except (String × String) NO)) ← match tn with
    | .null => pure (.error ("harness", "type.__new__ not reached"))
    | _ => do
      let a ← tn.getArr?
      match ← (a.getD 0 .null).getStr? with
      | "ok" =>
        let sn := a.getD 1 .null
        let mm ← (← (← field sn "mm").getArr?).toList.mapM fun p => do
          pure ((← (← p.getArrVal? 0).getStr?).toList, ← (← p.getArrVal? 1).getStr?)
        let vals ← (← (← field sn "vals").getArr?).toList.mapM fun p => do
          pure (← (← p.getArrVal? 0).getStr?, ← decNO (← p.getArrVal? 1))
        let inh ← (← (← field sn "inh").getArr?).toList.mapM fun p => do
          pure (← (← p.getArrVal? 0).getStr?, ← decOkNO (← p.getArrVal? 1))
        pure (.ok (← getNat sn "c", ← decItemsNO (← field sn "items"), ← natsOf (← field sn "mro"), mm,
          ← decStrs (← field sn "names"), vals, inh))
      | _ => pure (.error (← (a.getD 1 .null).getStr?, ← (a.getD 2 .null).getStr?))
  let newC : Nat := match tnRes with | .ok r => r.1 | .error _ => 1000000
  let mmOf : List (Name × String) := match tnRes with | .ok r => r.2.2.2.1 | .error _ => []
  let namesOf : List Name := match tnRes with | .ok r => r.2.2.2.2.1 | .error _ => []
  let valsOf : List (String × NO) := match tnRes with | .ok r => r.2.2.2.2.2.1 | .error _ => []
  let inhOf : List (String × Except (String × String) NO) := match tnRes with | .ok r => r.2.2.2.2.2.2 | .error _ => []
  let mroNew : List Nat := match tnRes with | .ok r => r.2.2.1 | .error _ => []
  let throwT {α : Type} (p : String × String) : PyS E4S α := throw (.named p.1 p.2)
  let gaOf (c : Nat) (n : Name) : PyS E4S NO :=
    match lookupS ga c n with
    | some (.ok v) => pure v
    | some (.error p) => throwT p
    | Option.none => throw (.named "AttributeError" "~no table entry")
  let getattrO : NO → Name → PyS E4S NO := fun o n => do
    let st ← get
    match o with
    | .c c =>
      if some c == st.newC then
        match st.own.lookup n with
        | some v => pure v
        | Option.none => match inhOf.find? (·.1 == String.ofList n) with
          | some (_, .ok v) => pure v
          | some (_, .error p) => throwT p
          | Option.none => throw (.named "AttributeError" "~no inherited entry")
      else gaOf c n
    | .m mn =>
      if n == "_value_".toList then
        match valsOf.find? (·.1 == mn) with
        | some (_, v) => pure v
        | Option.none => throw (.named "AttributeError" "~no value")
      else throw (.named "AttributeError" "~member attribute")
    | _ => throw (.named "AttributeError" "~object attribute")
  let ne : NewEnv E4S NO :=
    { same := fun a b => a == b, noneO := .none, noneNew := .r (k.getD 0 0), objectNew := .r (k.getD 1 0),
      enumNew := .r (k.getD 2 0),
      getattrD := fun o m => fun s => match getattrO o m s with
        | .ok v s1 => .ok v s1
        | .error e s1 => if excIs e4Parent e "AttributeError" then .ok .none s1 else .error e s1,
      hash := fun _ => pure 0, eqItem := fun a b => pure (a == b) }
  let memberName? (n : Name) : Option String := (mmOf.lookup n)
  let X : TNEnv E4S Nat NO :=
    { g := g, setRepr := fun _ => pure "?".toList, dcRepr := fun c => pure (dcr c), ne := ne,
      objectC := ← getNat j "object", enumC := ← getNat j "enum", flagC := ← getNat j "flag",
      reprEnumC := ← getNat j "reprenum", isNoneC := fun _ => false, ofC := fun c => .c c,
      ownRepr := fun c => regO (own.getD c 0), dataclassReprO := .r (← getNat j "dcrepr"),
      boolO := .b, intO := .i, tupleO := .t, asInt := intOf,
      asTuple := fun o => match o with | .t l => some l | _ => Option.none,
      isExactSM := fun o => match o with | .sm _ => true | .r k => sms.contains k | _ => false,
      mkSM := .sm,
      truth := fun o => pure (match o with
        | .none => false | .b v => v | .i n => n != 0 | .s t => !t.isEmpty | .t l => !l.isEmpty
        | .r k => ((truthT.find? (·.1 == k)).map (·.2)).getD true
        | _ => true),
      fresh := fun kd s => (.f s.next (if kd == .list then "list" else "dict"),
        { s with next := s.next + 1, freshLists := if kd == .list then (s.next, []) :: s.freshLists else s.freshLists }),
      strList := fun s o => match o with
        | .r k => ((s.lists.find? (·.1 == k)).map (·.2)).getD []
        | .f k _ => ((s.freshLists.find? (·.1 == k)).map (·.2)).getD []
        | _ => [],
      setStrList := fun o l s => match o with
        | .r k => { s with lists := (k, l) :: s.lists.filter (·.1 != k) }
        | .f k _ => { s with freshLists := (k, l) :: s.freshLists.filter (·.1 != k) }
        | _ => s,
      mkProto := fun v s => (.p s.next, { s with next := s.next + 1, protos := s.protos ++ [(s.next, v)] }),
      protoValue := fun s o => match o with
        | .p k => ((s.protos.find? (·.1 == k)).map (·.2)).getD .none
        | _ => .none,
      setProtoValue := fun o v s => match o with
        | .p k => { s with protos := s.protos.map fun q => if q.1 == k then (k, v) else q }
        | _ => s,
      setOrder := fun _ => setOrd,
      orderOf := fun o => match o with
        | .none => .none
        | .s t => .str t.toList
        | .r k => match lists.find? (·.1 == k) with
          | some (_, l) => .names l
          | Option.none => .none
        | _ => .none,
      typeNew := fun _ _ _ items kw => fun s =>
        let s1 := { s with tnArg := some (items ++ kw) }
        match tnRes with
        | .error p => .error (.named p.1 p.2) s1
        | .ok r => .ok r.1 { s1 with own := r.2.1, newC := some r.1 },
      getattrO := getattrO,
      setattrC := fun c n v => fun s =>
        if some c == s.newC then
          if (mmOf.lookup n).isSome then .error (.named "AttributeError" s!"cannot reassign member {String.ofList (strRepr n)}") s
          else .ok () { s with own := nsStore s.own n v }
        else .error (.named "AttributeError" "~setattr on another class") s,
      delattrC := fun c n => fun s =>
        if some c == s.newC then
          if (mmOf.lookup n).isSome then
            .error (.named "AttributeError" s!"'N' cannot delete member {String.ofList (strRepr n)}.") s
          else if s.own.any (·.1 == n) then .ok () { s with own := nsPop s.own n }
          else .error (.named "AttributeError" "~no attribute") s
        else .error (.named "AttributeError" "~delattr on another class") s,
      clsItems := fun s _ => s.own,
      mroS := fun _ c => if c == newC then mroNew else g.mro c,
      memberMapOf := fun _ _ => mmOf.map fun p => (p.1, NO.m p.2),
      memberNamesOf := fun _ _ => namesOf,
      eqS := fun a b => pure (a == b),
      iterC := fun _ => fun s => .ok .it { s with pos := 0 },
      nextO := fun _ => fun s => match namesOf[s.pos]? with
        | some n => .ok (some (.m ((memberName? n).getD (String.ofList n)))) { s with pos := s.pos + 1 }
        | Option.none => .ok Option.none s,
      ltB := ltNO, eqB := eqNO,
      singleBitOther := fun v => match v with
        | .none => throw (.typeError "unsupported operand type(s) for -: 'NoneType' and 'int'")
        | v => throw (.typeError s!"unsupported operand type(s) for -: '{typeNameNO v}' and 'int'"),
      excParent := e4Parent }
  let s0 : E4S := { lists := lists }
  let kwds : List (Name × NO) := kwn.map fun n => (n, .i 1)
  let cd : EnumDictO NO :=
    { items := items0, memberNames := names0, lastValues := [], ignore := [],
      autoCalled := false, clsName := some "N".toList, gen := Option.none }
  let r := enumTypeNewG X (.r (← getNat j "meta")) "N".toList bases cd bnd (if simple then some (.b true) else Option.none)
    kwds s0
  let (res, st) := match r with
    | .ok _ s => (Json.arr #[toJson "ok", encItems s s.own], s)
    | .error e s => (Json.arr #[toJson "exc", toJson e.className, toJson e.message], s)
  let arg : Json := match st.tnArg with
    | some a => encItems st (a.take (a.length - kwds.length))
    | Option.none => Json.null
  pure (Json.mkObj [("ok", Json.arr #[arg, toJson ((kwn.filter (fun _ => st.tnArg.isSome)).map String.ofList), res])])

end PyLean.CoreLibs.EnumDC
