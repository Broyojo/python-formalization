import PyLean.CoreLibs.EnumDC.EnumTypeNewDiff
import PyLean.CoreLibs.EnumDC.SimpleEnum

/-! Differential-testing cases `enumdc.e5_simple` for `SimpleEnum.lean`: a class built from a generated body is
decorated with the real `_simple_enum(etype, boundary=..., use_args=...)`, `enum.type` recording the call of :1824
and the class right after it. This environment gives that class back from `typeCall` and the harness's `getattr`
tables for the existing classes; everything after (members, `_add_member_`, `__setattr__`, the dicts and lists, the
member types' constructors, `_generate_next_value_`) is simulated here, and the final class `__dict__`, the members'
attributes and the body passed to `type` are compared. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- The objects of these cases. -/
inductive SO where
  | none
  | b (v : Bool)
  | i (n : Int)
  | s (t : String)
  | t (l : List SO)
  /-- A `list` from the class body (a value). -/
  | u (l : List SO)
  /-- Object `k` of the case's registry (classes, functions). -/
  | r (k : Nat)
  /-- An object the model only passes on, as the harness encoded it. -/
  | x (j : Json)
  /-- `auto` instance `k`. -/
  | a (k : Nat)
  /-- Member `k`. -/
  | mem (k : Nat)
  /-- A new `list` or `dict`, number `k`. -/
  | fl (k : Nat)
  | fd (k : Nat)
  /-- A bound method the simulation runs: `init`, `alias`, `addm`, `setdefault`, `append`. -/
  | bm (kind : String) (o : SO)
  /-- The `property` redirect `_add_member_` sets. -/
  | pr (n : String) (m : SO)
  | it
  deriving BEq, Inhabited

/-- The state: the new class's `__dict__` and number, the cell, the fresh counter, the lists, dicts, members' and
`auto`s' attributes, the iterator, and the body `type` was given. -/
structure E5S where
  own : List (Name × SO) := []
  newC : Option Nat := Option.none
  cell : SO := .none
  next : Nat := 0
  lists : List (Nat × List SO) := []
  dicts : List (Nat × List (SO × SO)) := []
  mems : List (Nat × List (Name × SO)) := []
  autos : List (Nat × SO) := []
  itl : List SO := []
  bodyJ : Json := Json.null

def intOfSO : SO → Option Int
  | .i n => some n
  | .b v => some (if v then 1 else 0)
  | _ => Option.none

def typeNameSO : SO → String
  | .none => "NoneType"
  | .b _ => "bool"
  | .i _ => "int"
  | .s _ => "str"
  | .t _ => "tuple"
  | .u _ => "list"
  | _ => "object"

/-- `bool(a == b)` on these values (items compared with `PyObject_RichCompareBool`). -/
partial def eqSO (a b : SO) : Bool :=
  match intOfSO a, intOfSO b with
  | some x, some y => x == y
  | _, _ => match a, b with
    | .s x, .s y => x == y
    | .t l1, .t l2 => l1.length == l2.length && (l1.zip l2).all (fun (x, y) => x == y || eqSO x y)
    | .u l1, .u l2 => l1.length == l2.length && (l1.zip l2).all (fun (x, y) => x == y || eqSO x y)
    | _, _ => a == b

partial def hashableSO : SO → Bool
  | .u _ => false
  | .t l => l.all hashableSO
  | _ => true

def unhashMsg (k : SO) : PyExc :=
  .typeError s!"cannot use '{typeNameSO k}' as a dict key (unhashable type: '{typeNameSO k}')"

/-- `bool(a < b)`. -/
partial def ltSO (a b : SO) : Py Bool :=
  match intOfSO a, intOfSO b with
  | some x, some y => .ok (decide (x < y))
  | _, _ => match a, b with
    | .s x, .s y => .ok (strLtS x y)
    | .t l1, .t l2 =>
      let rec go : List SO → List SO → Py Bool
        | [], [] => .ok false
        | [], _ => .ok true
        | _, [] => .ok false
        | x :: xs, y :: ys => if x == y || eqSO x y then go xs ys else ltSO x y
      go l1 l2
    | _, _ => .error (.typeError s!"'<' not supported between instances of '{typeNameSO a}' and '{typeNameSO b}'")

partial def reprSO : SO → String
  | .none => "None"
  | .b v => if v then "True" else "False"
  | .i n => toString n
  | .s t => String.ofList (strRepr t.toList)
  | .t [x] => "(" ++ reprSO x ++ ",)"
  | .t l => "(" ++ ", ".intercalate (l.map reprSO) ++ ")"
  | .u l => "[" ++ ", ".intercalate (l.map reprSO) ++ "]"
  | _ => "<object>"

def lkN {β : Type} (l : List (Nat × β)) (k : Nat) : Option β := (l.find? (·.1 == k)).map (·.2)
def setN {β : Type} (l : List (Nat × β)) (k : Nat) (v : β) : List (Nat × β) :=
  if l.any (·.1 == k) then l.map (fun p => if p.1 == k then (k, v) else p) else l ++ [(k, v)]

/-- A dict probe among these values. -/
def dLook (d : List (SO × SO)) (k : SO) : Option SO := (d.find? (fun p => p.1 == k || eqSO p.1 k)).map (·.2)
def dStore (d : List (SO × SO)) (k v : SO) : List (SO × SO) :=
  if d.any (fun p => p.1 == k || eqSO p.1 k) then d.map (fun p => if p.1 == k || eqSO p.1 k then (p.1, v) else p)
  else d ++ [(k, v)]

partial def decSO (j : Json) : StateT (List (Nat × SO)) (Except String) SO := do
  let a ← liftM (m := Except String) j.getArr?
  let tag ← liftM (m := Except String) ((a.getD 0 .null).getStr?)
  let x := a.getD 1 .null
  match tag with
  | "none" => pure .none
  | "b" => pure (.b (← liftM (m := Except String) x.getBool?))
  | "i" => pure (.i (← liftM (m := Except String) x.getInt?))
  | "s" => pure (.s (← liftM (m := Except String) x.getStr?))
  | "t" => pure (.t (← (← liftM (m := Except String) x.getArr?).toList.mapM decSO))
  | "l" => pure (.u (← (← liftM (m := Except String) x.getArr?).toList.mapM decSO))
  | "r" => pure (.r (← liftM (m := Except String) x.getNat?))
  | "auto" =>
    let v ← decSO x
    let st ← get
    set (st ++ [(st.length, v)])
    pure (.a st.length)
  | _ => pure (.x j)

partial def encSO (st : E5S) : SO → Json
  | .none => toJson ["none"]
  | .b v => Json.arr #[toJson "b", toJson v]
  | .i n => Json.arr #[toJson "i", toJson n]
  | .s t => Json.arr #[toJson "s", toJson t]
  | .t l => Json.arr #[toJson "t", Json.arr (l.map (encSO st)).toArray]
  | .u l => Json.arr #[toJson "l", Json.arr (l.map (encSO st)).toArray]
  | .r k => Json.arr #[toJson "r", toJson k]
  | .x j => j
  | .a k => Json.arr #[toJson "auto", encSO st ((lkN st.autos k).getD .none)]
  | .mem k => Json.arr #[toJson "m", match ((lkN st.mems k).getD []).lookup "_name_".toList with
      | some (.s t) => toJson t
      | _ => Json.null]
  | .fl k => Json.arr #[toJson "l", Json.arr (((lkN st.lists k).getD []).map (encSO st)).toArray]
  | .fd k => Json.arr #[toJson "d", Json.arr (((lkN st.dicts k).getD []).map
      (fun p => Json.arr #[encSO st p.1, encSO st p.2])).toArray]
  | .bm kd _ => Json.arr #[toJson "sim", toJson kd]
  | .pr n m => Json.arr #[toJson "prop", toJson n, encSO st m]
  | .it => toJson ["it"]

def encItemsSO (st : E5S) (l : List (Name × SO)) : Json :=
  Json.arr (l.map fun p => Json.arr #[toJson (String.ofList p.1), encSO st p.2]).toArray

def decItemsSO (j : Json) : StateT (List (Nat × SO)) (Except String) (List (Name × SO)) := do
  (← liftM (m := Except String) j.getArr?).toList.mapM fun p => do
    let k ← liftM (m := Except String) ((← liftM (m := Except String) (p.getArrVal? 0)).getStr?)
    pure (k.toList, ← decSO (← liftM (m := Except String) (p.getArrVal? 1)))

def decResSO (t : Json) : StateT (List (Nat × SO)) (Except String) (Except (String × String) SO) := do
  let a ← liftM (m := Except String) t.getArr?
  match ← liftM (m := Except String) ((a.getD 0 .null).getStr?) with
  | "ok" => pure (.ok (← decSO (a.getD 1 .null)))
  | _ => pure (.error (← liftM (m := Except String) ((a.getD 1 .null).getStr?),
      ← liftM (m := Except String) ((a.getD 2 .null).getStr?)))

/-- `int(*args)` on these values. -/
def intCtor : List SO → Py Int
  | [] => .ok 0
  | [v] => match v with
    | .i n => .ok n
    | .b w => .ok (if w then 1 else 0)
    | .s t =>
      let cs := t.toList
      let (neg, ds) := match cs with
        | '-' :: r => (true, r)
        | '+' :: r => (false, r)
        | r => (false, r)
      if !ds.isEmpty && ds.all Char.isDigit then
        let n : Int := ds.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0
        .ok (if neg then -n else n)
      else .error (.valueError s!"invalid literal for int() with base 10: {reprSO v}")
    | _ => .error (.typeError
        s!"int() argument must be a string, a bytes-like object or a real number, not '{typeNameSO v}'")
  | [v, base] =>
    match intOfSO base with
    | some n =>
      if n != 0 && (n < 2 || n > 36) then .error (.valueError "int() base must be >= 2 and <= 36, or 0")
      else match v with
        | .s _ => .error (.typeError "~str with a base")
        | _ => .error (.typeError "int() can't convert non-string with explicit base")
    | Option.none => .error (.typeError "~base not an int")
  | l => .error (.typeError s!"int() takes at most 2 arguments ({l.length} given)")

/-- `str(*args)` on these values. -/
def strCtor : List SO → Py Unit
  | [] | [_] => .ok ()
  | _ :: e :: _ => match e with
    | .s _ => .error (.typeError "~decoding")
    | _ => .error (.typeError s!"str() argument 'encoding' must be str, not {typeNameSO e}")

def runE5 (j : Json) : Except String Json := do
  let ((items, gaT, tnR), autos0) ← (do
      let items ← decItemsSO (← liftM (m := Except String) (field j "items"))
      let gaT ← (← liftM (m := Except String) ((← liftM (m := Except String) (field j "ga")).getArr?)).toList.mapM
        fun t => do
          let k ← liftM (m := Except String) ((← liftM (m := Except String) (t.getArrVal? 0)).getNat?)
          let n ← liftM (m := Except String) ((← liftM (m := Except String) (t.getArrVal? 1)).getStr?)
          pure (k, n, ← decResSO (← liftM (m := Except String) (t.getArrVal? 2)))
      let tn ← liftM (m := Except String) (field j "tn")
      let tnR : Except (String × String) (Nat × List (Name × SO) × List (String × Except (String × String) SO) ×
          List Nat) ← match tn with
        | .null => pure (.error ("harness", "type not reached"))
        | _ => do
          let a ← liftM (m := Except String) tn.getArr?
          match ← liftM (m := Except String) ((a.getD 0 .null).getStr?) with
          | "ok" =>
            let cid ← liftM (m := Except String) ((a.getD 1 .null).getNat?)
            let own ← decItemsSO (a.getD 2 .null)
            let inh ← (← liftM (m := Except String) ((a.getD 3 .null).getArr?)).toList.mapM fun p => do
              pure (← liftM (m := Except String) ((← liftM (m := Except String) (p.getArrVal? 0)).getStr?),
                ← decResSO (← liftM (m := Except String) (p.getArrVal? 1)))
            let mro ← liftM (m := Except String) (natsOf (a.getD 4 .null))
            pure (.ok (cid, own, inh, mro))
          | _ => pure (.error (← liftM (m := Except String) ((a.getD 1 .null).getStr?),
              ← liftM (m := Except String) ((a.getD 2 .null).getStr?)))
      pure (items, gaT, tnR) : StateT (List (Nat × SO)) (Except String) _).run []
  let etype ← getNat j "etype"
  let objectId ← getNat j "object"
  let flagId ← getNat j "flag"
  let enumId ← getNat j "enum"
  let autoId ← getNat j "auto"
  let autoNullId ← getNat j "autonull"
  let objnew ← getNat j "objnew"
  let intnew ← getNat j "intnew"
  let strnew ← getNat j "strnew"
  let gnvEnum ← getNat j "gnvenum"
  let gnvStr ← getNat j "gnvstr"
  let gnvCustom ← getNat j "gnvcustom"
  let cnew : Option (Nat × String) ← match ← field j "cnew" with
    | .null => pure Option.none
    | c => do pure (some (← (← c.getArrVal? 0).getNat?, ← (← c.getArrVal? 1).getStr?))
  let initId : Option Nat ← match ← field j "init" with
    | .null => pure Option.none
    | c => do pure (some (← c.getNat?))
  let mroE ← natsOf (← field j "mro")
  let scanT ← (← (← field j "scan").getArr?).toList.mapM fun p => do
    pure ((← (← p.getArrVal? 0).getStr?).toList, ← (← p.getArrVal? 1).getBool?)
  let truthT ← (← (← field j "truth").getArr?).toList.mapM fun t => do
    pure (← (← t.getArrVal? 0).getNat?, ← (← t.getArrVal? 1).getBool?)
  let ((uao, bndo), autos1) ← (do
      let uao ← match ← liftM (m := Except String) (field j "uao") with
        | .null => pure SO.none
        | v => decSO v
      let bndo : Option SO ← match ← liftM (m := Except String) (field j "bndo") with
        | .null => pure Option.none
        | v => do pure (some (← decSO v))
      pure (uao, bndo) : StateT (List (Nat × SO)) (Except String) _).run autos0
  let clsId : Nat := 1000000
  let newId : Nat := match tnR with | .ok r => r.1 | .error _ => 1000001
  let newMro : List Nat := match tnR with | .ok r => r.2.2.2 | .error _ => []
  let inhOf : List (String × Except (String × String) SO) := match tnR with | .ok r => r.2.2.1 | .error _ => []
  let mroOf (c : Nat) : List Nat := if c == etype then mroE else [c]
  let throwT {α : Type} (p : String × String) : PyS E5S α := throw (.named p.1 p.2)
  let ofRes {α : Type} (f : SO → α) : Except (String × String) SO → PyS E5S α := fun r => match r with
    | .ok v => pure (f v)
    | .error p => throwT p
  let attrErr {α : Type} : PyS E5S α := throw (.named "AttributeError" "~no attribute")
  let memAttrs (s : E5S) (k : Nat) : List (Name × SO) := (lkN s.mems k).getD []
  let newMember : PyS E5S SO := fun s =>
    .ok (.mem s.next) { s with next := s.next + 1, mems := s.mems ++ [(s.next, [])] }
  let getattrO : SO → Name → PyS E5S SO := fun o n => fun s => match o with
    | .r k =>
      if some k == s.newC then
        match s.own.lookup n with
        | some v =>
          -- a `staticmethod` in the class `__dict__` gives its function through the class
          match cnew, items.lookup kNew with
          | some (fk, _), some sm => if n == kNew && v == sm then .ok (.r fk) s else .ok v s
          | _, _ => .ok v s
        | Option.none =>
          if n == "_add_member_".toList then .ok (.bm "addm" o) s
          else match inhOf.find? (·.1 == String.ofList n) with
            | some (_, r) => ofRes id r s
            | Option.none => attrErr s
      else match gaT.find? (fun t => t.1 == k && t.2.1 == String.ofList n) with
        | some (_, _, r) => ofRes id r s
        | Option.none => attrErr s
    | .mem k =>
      if n == "value".toList then
        match (memAttrs s k).lookup "_value_".toList with
        | some v => .ok v s
        | Option.none => attrErr s
      else match (memAttrs s k).lookup n with
        | some v => .ok v s
        | Option.none =>
          if n == "__init__".toList then .ok (.bm "init" o) s
          else if n == "_add_alias_".toList then .ok (.bm "alias" o) s
          else attrErr s
    | .a k => if n == "value".toList then .ok ((lkN s.autos k).getD .none) s else attrErr s
    | .fd _ => if n == "setdefault".toList then .ok (.bm "setdefault" o) s else attrErr s
    | .fl _ => if n == "append".toList then .ok (.bm "append" o) s else attrErr s
    | _ => attrErr s
  let setattrC : Nat → Name → SO → PyS E5S Unit := fun c n v => fun s =>
    if some c == s.newC then
      let inMap : Bool := match s.own.lookup "_member_map_".toList with
        | some (.fd k) => ((lkN s.dicts k).getD []).any (fun p => p.1 == .s (String.ofList n))
        | _ => false
      if inMap then .error (.named "AttributeError" s!"cannot reassign member {String.ofList (strRepr n)}") s
      else .ok () { s with own := nsStore s.own n v }
    else .error (.named "AttributeError" "~setattr on another class") s
  let addMember (name : SO) (m : SO) : PyS E5S SO := fun s =>
    match name, s.own.lookup "_member_map_".toList with
    | .s t, some (.fd k) =>
      let d := (lkN s.dicts k).getD []
      match dLook d name with
      | some m' => if m' == m then .ok .none s else .error (.named "NameError" "~already bound") s
      | Option.none =>
        let v := if (scanT.lookup t.toList).getD false then SO.pr t m else m
        match setattrC newId t.toList v s with
        | .ok () s1 =>
          let d1 := (lkN s1.dicts k).getD []
          .ok .none { s1 with dicts := setN s1.dicts k (d1 ++ [(name, m)]) }
        | .error e s1 => .error e s1
    | _, _ => .error (.typeError "~_add_member_") s
  let enumGnv (args : List SO) : PyS E5S SO := fun s => match args with
    | [_, start, _, .fl k] =>
      let last := (lkN s.lists k).getD []
      if last.isEmpty then .ok start s
      else match ListSort.listSortImplF ltSO last false with
        | (_, some _) => .error (.typeError "unable to sort non-numeric values") s
        | (srt, Option.none) =>
          let lv := srt.getLastD .none
          match intOfSO lv with
          | some n => .ok (.i (n + 1)) s
          | Option.none => .error (.typeError s!"unable to increment {reprSO lv}") s
    | _ => .error (.typeError "~gnv args") s
  let callO : SO → List SO → PyS E5S SO := fun f args => fun s => match f with
    | .r k =>
      if k == objnew then
        if args.length == 1 then newMember s
        else .error (.typeError "object.__new__() takes exactly one argument (the type to instantiate)") s
      else if k == intnew then
        match intCtor args.tail with
        | .ok _ => newMember s
        | .error e => .error e s
      else if k == strnew then
        match strCtor args.tail with
        | .ok _ => newMember s
        | .error e => .error e s
      else if k == gnvEnum then enumGnv args s
      else if k == gnvStr then
        match args with
        | .s t :: _ => .ok (.s (String.ofList (t.toList.map Char.toLower))) s
        | _ => .error (.typeError "~gnv args") s
      else if k == gnvCustom then
        match args with
        | [.s t, _, .i cnt, .fl lk] =>
          if t == "E" then .error (.valueError "gnv") s
          else .ok (.i (cnt * 1000 + ((lkN s.lists lk).getD []).length * 10 + t.length)) s
        | _ => .error (.typeError "~gnv args") s
      else match cnew with
        | some (fk, _) =>
          if k == fk then
            let rest := args.tail
            match newMember s with
            | .ok (.mem m) s1 =>
              let v := match rest with | [x] => x | l => .t l
              .ok (.mem m) { s1 with mems := setN s1.mems m [("_value_".toList, v)] }
            | r => r
          else .error (.typeError "~not callable") s
        | Option.none => .error (.typeError "~not callable") s
    | .bm "init" (.mem _) =>
      match s.own.lookup "__init__".toList, initId with
      | some (.r fk), some ik =>
        if fk == ik && (match args with | v :: _ => eqSO v (.i 3) | [] => false) then .error (.valueError "init") s
        else .ok .none s
      | _, _ => .ok .none s
    | .bm "alias" m => match args with
      | [nm] => addMember nm m s
      | _ => .error (.typeError "~alias args") s
    | .bm "addm" _ => match args with
      | [nm, m] => addMember nm m s
      | _ => .error (.typeError "~addm args") s
    | .bm "setdefault" (.fd k) => match args with
      | [key, v] =>
        if !hashableSO key then .error (unhashMsg key) s
        else
          let d := (lkN s.dicts k).getD []
          match dLook d key with
          | some w => .ok w s
          | Option.none => .ok v { s with dicts := setN s.dicts k (d ++ [(key, v)]) }
      | _ => .error (.typeError "~setdefault args") s
    | .bm "append" (.fl k) => match args with
      | [v] => .ok .none { s with lists := setN s.lists k (((lkN s.lists k).getD []) ++ [v]) }
      | _ => .error (.typeError "~append args") s
    | _ => .error (.typeError "~not callable") s
  let ne : NewEnv E5S SO :=
    { same := fun a b => a == b, noneO := .none, noneNew := .none, objectNew := .r objnew, enumNew := .none,
      getattrD := fun _ _ => pure .none, hash := fun _ => pure 0, eqItem := fun a b => pure (a == b) }
  let g : CG Nat SO := ⟨mroOf, fun c => c == objectId, fun _ => false, fun _ => false, id, fun _ => .none,
    fun _ _ => false⟩
  let X : SEnv E5S Nat SO :=
    { g := g, setRepr := fun _ => pure [], dcRepr := fun _ => pure false, ne := ne,
      objectC := objectId, enumC := enumId, flagC := flagId, reprEnumC := 1000002, isNoneC := fun _ => false,
      ofC := .r, ownRepr := fun _ => .none, dataclassReprO := .none, boolO := .b, intO := .i, tupleO := .t,
      asInt := intOfSO, asTuple := fun o => match o with | .t l => some l | _ => Option.none,
      isExactSM := fun _ => false, mkSM := id,
      truth := fun o => pure (match o with
        | .none => false | .b v => v | .i n => n != 0 | .s t => !t.isEmpty | .t l => !l.isEmpty
        | .u l => !l.isEmpty
        | .r k => ((truthT.find? (·.1 == k)).map (·.2)).getD true
        | _ => true),
      fresh := fun kd s => match kd with
        | .list => (.fl s.next, { s with next := s.next + 1, lists := s.lists ++ [(s.next, [])] })
        | .dict => (.fd s.next, { s with next := s.next + 1, dicts := s.dicts ++ [(s.next, [])] }),
      strList := fun s o => match o with
        | .fl k => ((lkN s.lists k).getD []).filterMap (fun v => match v with | .s t => some t.toList | _ => Option.none)
        | _ => [],
      setStrList := fun o l s => match o with
        | .fl k => { s with lists := setN s.lists k (l.map (fun n => SO.s (String.ofList n))) }
        | _ => s,
      mkProto := fun _ s => (.none, s), protoValue := fun _ _ => .none, setProtoValue := fun _ _ s => s,
      setOrder := id, orderOf := fun _ => .none,
      typeNew := fun _ _ _ _ _ => throw (.typeError "~unused"),
      getattrO := getattrO, setattrC := setattrC,
      delattrC := fun _ _ => throw (.typeError "~unused"),
      clsItems := fun s c => if c == clsId then items else if some c == s.newC then s.own else [],
      mroS := fun s c => if some c == s.newC then newMro else mroOf c,
      memberMapOf := fun _ _ => [], memberNamesOf := fun _ _ => [],
      eqS := fun a b => pure (eqSO a b),
      iterC := fun _ => fun s =>
        let names := match s.own.lookup "_member_names_".toList with
          | some (.fl k) => (lkN s.lists k).getD []
          | _ => []
        let mm := match s.own.lookup "_member_map_".toList with
          | some (.fd k) => (lkN s.dicts k).getD []
          | _ => []
        .ok .it { s with itl := names.filterMap (fun n => dLook mm n) },
      nextO := fun _ => fun s => match s.itl with
        | [] => .ok Option.none s
        | m :: r => .ok (some m) { s with itl := r },
      ltB := ltSO, eqB := fun a b => .ok (a == b || eqSO a b),
      singleBitOther := fun v => throw (.typeError s!"unsupported operand type(s) for -: '{typeNameSO v}' and 'int'"),
      excParent := builtinParent,
      nameOf := fun _ => "N".toList, strO := fun t => .s (String.ofList t),
      isAuto := fun o => match o with | .a _ => true | _ => false,
      autoO := .r autoId, autoNullO := .r autoNullId,
      setattrO := fun o n v => fun s => match o with
        | .mem k => .ok () { s with mems := setN s.mems k (nsStore (memAttrs s k) n v) }
        | .a k => if n == "value".toList then .ok () { s with autos := setN s.autos k v }
          else .error (.named "AttributeError" "~auto attribute") s
        | _ => .error (.named "AttributeError" "~setattr") s,
      callO := callO,
      dictGetV := fun d k => fun s => match d with
        | .fd dk => if !hashableSO k then .error (unhashMsg k) s else .ok ((dLook ((lkN s.dicts dk).getD []) k).getD .none) s
        | _ => .error (.typeError "~get") s,
      dictSetV := fun d k v => fun s => match d with
        | .fd dk => if !hashableSO k then .error (unhashMsg k) s
          else .ok () { s with dicts := setN s.dicts dk (dStore ((lkN s.dicts dk).getD []) k v) }
        | _ => .error (.typeError "~setitem") s,
      listInV := fun l v => fun s => match l with
        | .fl k => .ok (((lkN s.lists k).getD []).any (fun y => y == v || eqSO y v)) s
        | _ => .error (.typeError "~in") s,
      dictSetStr := fun d n v s => match d with
        | .fd k => { s with dicts := setN s.dicts k (dStore ((lkN s.dicts k).getD []) (.s (String.ofList n)) v) }
        | _ => s,
      listAppend := fun l v s => match l with
        | .fl k => { s with lists := setN s.lists k (((lkN s.lists k).getD []) ++ [v]) }
        | _ => s,
      orOther := fun a b => throw (.typeError
        s!"unsupported operand type(s) for |: '{typeNameSO a}' and '{typeNameSO b}'"),
      powOther := fun _ => throw (.typeError "~pow"),
      cell := (·.cell), setCell := fun v s => { s with cell := v },
      typeCall := fun _ _ body _ => fun s =>
        let s1 := { s with bodyJ := encItemsSO s body }
        match tnR with
        | .error p => .error (.named p.1 p.2) s1
        | .ok (cid, ownR, _, _) =>
          .ok cid { s1 with own := ownR.map (fun p => (p.1, (body.lookup p.1).getD p.2)), newC := some cid } }
  let s0 : E5S := { autos := autos1 }
  let r := simpleEnum X etype bndo uao clsId s0
  let (res, st) := match r with
    | .ok _ s => (Json.arr #[toJson "ok"], s)
    | .error e s => (Json.arr #[toJson "exc", toJson e.className, toJson e.message], s)
  let final : Json := match st.newC with
    | Option.none => Json.null
    | some c =>
      let mmv : List SO := match st.own.lookup "_member_map_".toList with
        | some (.fd k) => ((lkN st.dicts k).getD []).map (·.2)
        | _ => []
      let uniq := mmv.foldl (fun acc m => if acc.contains m then acc else acc ++ [m]) []
      let memJ := uniq.map fun m => match m with
        | .mem k =>
          let ats := memAttrs st k
          Json.arr #[encSO st ((ats.lookup "_name_".toList).getD .none),
            match ats.lookup "_value_".toList with
            | some v => encSO st v
            | Option.none => toJson ["missing"],
            encSO st ((ats.lookup "_sort_order_".toList).getD .none),
            toJson ((ats.lookup "__objclass__".toList) == some (SO.r c))]
        | o => encSO st o
      Json.arr #[encItemsSO st st.own, Json.arr memJ.toArray]
  pure (Json.mkObj [("ok", Json.arr #[res, st.bodyJ, final])])

end PyLean.CoreLibs.EnumDC
