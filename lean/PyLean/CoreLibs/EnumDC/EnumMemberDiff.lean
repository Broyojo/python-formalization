import PyLean.DiffCore
import PyLean.CoreLibs.EnumDC.EnumMember

/-! Differential-testing cases `enumdc.em_*` for `EnumMember.lean`. The objects of a case are `DO`s; the
attributes of the objects `ref k` come from the case's table `attrs`, `[k, name, value]`, a value being an object or
`["raise", cls, msg]`. The state is `Unit`: these cases check the outcomes and the order of exceptions. -/

namespace PyLean.CoreLibs.EnumDC

open Lean PyLean PyLean.Diff

/-- A difftest object. -/
inductive DA where
  | int (n : Int)
  | str (s : String)
  | none
  /-- An object whose `repr`, `str` and `bool` raise `cls(msg)`. -/
  | boom (cls msg : String)
  /-- A function: `hex`, `boomf` (raises `KeyError('vr')`), `five` (returns `5`), `fget`/`fset`/`fdel` (return
  `'got'`, `'set'`, `'del'`). -/
  | fn (k : String)
  /-- An object with attributes from the table; its `repr` is `<R k>`. -/
  | ref (k : Nat)
  /-- A `dict` with `str` keys. -/
  | dict (kv : List (String × DA))
  deriving Inhabited

/-- An argument: an atom or a tuple of atoms. -/
inductive DO where
  | a (x : DA)
  | tup (xs : List DA)
  deriving Inhabited

def daRepr : DA → Py String
  | .int n => .ok (toString n)
  | .str s => .ok (String.ofList (strRepr s.toList))
  | .none => .ok "None"
  | .boom c m => .error (.named c m)
  | .fn "_auto_null" => .ok "_auto_null"
  | .fn k => .ok s!"<function {k}>"
  | .ref k => .ok s!"<R {k}>"
  | .dict _ => .ok "{...}"

def doRepr : DO → Py String
  | .a x => daRepr x
  | .tup xs => do
    let rs ← xs.mapM daRepr
    match rs with
    | [r] => pure ("(" ++ r ++ ",)")
    | _ => pure ("(" ++ ", ".intercalate rs ++ ")")

def doStr : DO → Py String
  | .a (.str s) => .ok s
  | o => doRepr o

def doTruth : DO → Py Bool
  | .a (.int n) => .ok (n != 0)
  | .a (.str s) => .ok (s != "")
  | .a .none => .ok false
  | .a (.boom c m) => .error (.named c m)
  | .a (.dict kv) => .ok (!kv.isEmpty)
  | .a _ => .ok true
  | .tup xs => .ok (!xs.isEmpty)

def daParent : String → List String
  | "AttrSub" => ["AttributeError"]
  | "KeySub" => ["KeyError"]
  | c => builtinParent c

def lift0 {σ α : Type} (x : Py α) : PyS σ α := liftPy x

def hexOf (n : Int) : String := (if n < 0 then "-" else "") ++ "0x" ++ String.ofList (Nat.toDigits 16 n.natAbs)

def doCall : DO → List DO → Py DO
  | .a (.fn "hex"), [.a (.int n)] => .ok (.a (.str (hexOf n)))
  | .a (.fn "boomf"), _ => .error (.named "KeyError" "'vr'")
  | .a (.fn "five"), _ => .ok (.a (.int 5))
  | .a (.fn "fget"), _ => .ok (.a (.str "got"))
  | .a (.fn "fset"), _ => .ok (.a (.str "set"))
  | .a (.fn "fdel"), _ => .ok (.a (.str "del"))
  | _, _ => .error (.named "TypeError" "~not callable")

def attrNotFound (name : List Char) : PyExc := .named "AttributeError" s!"~{String.ofList name}"

/-- The `Env` of a case, with its attribute table. -/
def doEnv {σ : Type} (attrs : List (Nat × String × Py DO)) : Env σ DO where
  repr o := lift0 ((doRepr o).map String.toList)
  str o := lift0 ((doStr o).map String.toList)
  truth o := lift0 (doTruth o)
  call f args := lift0 (doCall f args)
  hash _ := pure 0
  getattr o name :=
    match o with
    | .a (.ref k) =>
      match attrs.find? (fun (k', n, _) => k' == k && n == String.ofList name) with
      | some (_, _, r) => lift0 r
      | none => throw (attrNotFound name)
    | _ => throw (attrNotFound name)
  getitem m k :=
    match m, k with
    | .a (.dict kv), .a (.str key) =>
      match kv.lookup key with
      | some v => pure (.a v)
      | none => throw (.named "KeyError" s!"~{key}")
    | _, _ => throw (.named "TypeError" "~not subscriptable")
  isNone o := match o with | .a .none => true | _ => false
  asStr o := match o with | .a (.str s) => some s.toList | _ => none
  asInt o := match o with | .a (.int n) => some n | _ => none
  ofStr s := .a (.str (String.ofList s))
  tupleItems o := match o with | .tup xs => some (xs.map .a) | _ => none
  excParent := daParent

partial def decDA (j : Json) : Except String DA := do
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | .num _ => pure (.int (← j.getInt?))
  | _ =>
    let a ← j.getArr?
    match ← (a.getD 0 .null).getStr? with
    | "boom" => pure (.boom (← (a.getD 1 .null).getStr?) (← (a.getD 2 .null).getStr?))
    | "fn" => pure (.fn (← (a.getD 1 .null).getStr?))
    | "ref" => pure (.ref (← (a.getD 1 .null).getNat?))
    | "dict" => pure (.dict (← (← (a.getD 1 .null).getArr?).toList.mapM fun p => do
        pure ((← (p.getArrVal? 0 >>= (·.getStr?))), ← decDA (← p.getArrVal? 1))))
    | "int" => pure (.int (← (a.getD 1 .null).getInt?))
    | s => throw s!"unknown atom {s}"

def decDO (j : Json) : Except String DO := do
  match j with
  | .arr a =>
    if (a.getD 0 .null) == Json.str "tup" then pure (.tup (← (← (a.getD 1 .null).getArr?).toList.mapM decDA))
    else pure (.a (← decDA j))
  | _ => pure (.a (← decDA j))

def decRes (j : Json) : Except String (Py DO) := do
  match j with
  | .arr a =>
    if (a.getD 0 .null) == Json.str "raise" then
      pure (.error (.named (← (a.getD 1 .null).getStr?) (← (a.getD 2 .null).getStr?)))
    else pure (.ok (← decDO j))
  | _ => pure (.ok (← decDO j))

def decAttrs (j : Json) : Except String (List (Nat × String × Py DO)) := do
  match j.getObjVal? "attrs" with
  | .error _ => pure []
  | .ok v => (← v.getArr?).toList.mapM fun t => do
      pure (← (← t.getArrVal? 0).getNat?, ← (← t.getArrVal? 1).getStr?, ← decRes (← t.getArrVal? 2))

def runS {α : Type} (x : PyS Unit α) : Py α :=
  match x () with
  | .ok a _ => .ok a
  | .error e _ => .error e

def strJ (r : Py (List Char)) : Json := encPy (fun s => toJson (String.ofList s)) r

def doJ : DO → Json
  | .a (.str s) => toJson s
  | .a (.int n) => toJson n
  | .a .none => Json.null
  | o => toJson ((doRepr o).toOption.getD "?")

def optStr (j : Json) (k : String) : Option (List Char) :=
  match j.getObjValAs? String k with
  | .ok s => some s.toList
  | .error _ => none

/-- The cases. -/
def runEm (fn : String) (j : Json) : Except String Json := do
  let attrs ← decAttrs j
  let E : Env Unit DO := doEnv attrs
  match fn with
  | "em_bin" =>
    let idx : Py Int ← match ← field j "num" with
      | .arr a =>
        let k ← (a.getD 0 .null).getStr?
        if k == "float" then pure (.error (.named "AttributeError" "'float' object has no attribute '__index__'"))
        else pure (.error (.named "KeyError" "'i'"))
      | v => pure (.ok (← v.getInt?))
    let mb : Option MaxBits ← match ← field j "mb" with
      | .null => pure none
      | .arr a =>
        match ← (a.getD 0 .null).getStr? with
        | "frac" =>
          let p ← (a.getD 1 .null).getInt?
          let q ← (a.getD 2 .null).getInt?
          pure (some (.other (fun n => .ok (decide ((n : Int) * q < p))) "float"))
        | "nan" => pure (some (.other (fun _ => .ok false) "float"))
        | _ => pure (some (.other (fun _ => .error (.typeError "'<' not supported between instances of 'int' and 'str'")) "str"))
      | v => pure (some (.int (← v.getInt?)))
    pure (encPy (fun s => toJson s) (enumBin idx mb))
  | "em_high" =>
    let arg : HBArg ← match ← field j "v" with
      | .arr a =>
        match ← (a.getD 0 .null).getStr? with
        | "float" => pure (.obj (.error (.named "AttributeError" "'float' object has no attribute 'bit_length'")))
        | _ => pure (.obj (.error (.named "AttributeError" "'F' object has no attribute 'bit_length'")))
      | v => pure (.int (← v.getInt?))
    pure (encPy (fun (n : Int) => toJson n) (highBitOf arg))
  | "em_sfv" =>
    let arg : BitsArg ← match ← field j "v" with
      | .arr a =>
        match ← (a.getD 0 .null).getStr? with
        | "float" =>
          let p ← (a.getD 1 .null).getInt?
          let r ← (a.getD 2 .null).getStr?
          pure (.other (.ok (decide (p < 0))) (.ok (p != 0)) "float" (.ok r))
        | "none" => pure (.other (.error (.typeError "'<' not supported between instances of 'NoneType' and 'int'"))
            (.ok false) "NoneType" (.ok "None"))
        | "member" =>
          let n ← (a.getD 1 .null).getInt?
          pure (.member n (.ok s!"<N.X: {n}>"))
        | _ =>
          let p ← (a.getD 1 .null).getInt?
          let r ← (a.getD 2 .null).getStr?
          pure (.other (.ok (decide (p < 0))) (.ok (p != 0)) "float" (.ok s!"<N.X: {r}>"))
      | v => pure (.int (← v.getInt?))
    pure (encPy (fun (l : List Nat) => toJson l) (showFlagValues arg))
  | "em_names" =>
    let c := (← getStr j "cls").toList
    let n := (← getStr j "name").toList
    let ic : ICArg ← match ← field j "obj" with
      | .arr a =>
        match ← (a.getD 0 .null).getStr? with
        | "cls" => pure (.cls (← (a.getD 1 .null).getStr?).toList (← (a.getD 2 .null).getStr?).toList)
        | "boom" => pure (.notType (.error (.named "KeyError" "'cls'")))
        | _ => pure (.notType (.ok ()))
      | _ => pure (.notType (.ok ()))
    pure (okJ' (toJson [toJson (isPrivate c n), encPy (fun (b : Bool) => toJson b) (isInternalClass c ic)]))
  | "em_desc" =>
    pure (encPy (fun (b : Bool) => toJson b) (runS (isDescriptor E (.a (.ref 0)))))
  | "em_unpick" =>
    let isDict ← getBool j "dict"
    let failAt ← getNat j "fail"
    -- the stores, in order, as the state; the store numbered `failAt` raises `KeyError('st')`
    let st (kind : String) (k : List Char) (_ : DO) : PyS (List String) Unit := fun s =>
      if s.length + 1 = failAt then .error (.named "KeyError" "'st'") s
      else .ok () (s ++ [kind ++ ":" ++ String.ofList k])
    let E' : Env (List String) DO := doEnv []
    let r := makeClassUnpicklable E' (pure isDict) (st "item") (st "attr") (.a (.fn "brk")) []
    let out := match r with
      | .ok () s => Json.mkObj [("ok", toJson s)]
      | .error e s => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message), ("log", toJson s)]
    let self ← decDO (← field j "self")
    pure (okJ' (toJson [out, encPy (fun (_ : Unit) => Json.null) (runS (breakOnCallReduce E self))]))
  | "em_auto" =>
    let v ← decDO (← field j "v")
    let dflt ← getBool j "default"
    let h : Holder (IDict DO) DO := { dict := id, setDict := fun _ d => d, desc := none }
    let r : PyS (IDict DO) (List Char) := do
      autoInit h (.a (.fn "_auto_null")) (if dflt then none else some v)
      autoRepr (doEnv []) id "auto".toList
    let held (f : Holder (IDict DO) DO → DO → PyS (IDict DO) Unit) : Bool :=
      match f h v [] with
      | .ok () d => (d.lookup "value".toList).isSome && d.length == 1
      | .error _ _ => false
    pure (okJ' (toJson [strJ (match r [] with | .ok a _ => .ok a | .error e _ => .error e),
      toJson [held nonmemberInit, held memberInit, held protoMemberInit]]))
  | "em_prop" =>
    let p : PropObj DO := {
      fget := if ← getBool j "fget" then some (.a (.fn "fget")) else none,
      fset := if ← getBool j "fset" then some (.a (.fn "fset")) else none,
      fdel := if ← getBool j "fdel" then some (.a (.fn "fdel")) else none,
      member := match j.getObjValAs? String "member" with
        | .ok s => some (.a (.str s))
        | .error _ => none,
      attrType := optStr j "attr_type",
      clsType := .a (.ref 2),
      name := optStr j "pname",
      clsname := (optStr j "clsname").map (fun s => .a (.str (String.ofList s))) }
    let owner : DO := if ← getBool j "owner_none" then .a .none else .a (.ref 1)
    let inst : Option DO := if ← getBool j "via_class" then none else some (.a (.ref 3))
    let view : Unit → PropObj DO := fun _ => p
    match ← getStr j "op" with
    | "get" => pure (encPy doJ (runS (propGet E view inst owner)))
    | "set" => pure (encPy doJ (runS (propSet E view (.a (.ref 3)) (.a (.int 7)))))
    | "setname" =>
      let E' : Env (PropObj DO) DO := doEnv attrs
      let r := propSetName E' id (fun _ q => q) owner "N".toList p
      let st (q : PropObj DO) : Json := toJson [toJson (q.name.map String.ofList), (q.clsname.map doJ).getD Json.null]
      pure (match r with
        | .ok () q => Json.mkObj [("ok", st q)]
        | .error e q => Json.mkObj [("ok", Json.mkObj [("exc", toJson e.className), ("st", st q)])])
    | _ => pure (encPy doJ (runS (propDelete E view (.a (.ref 3)))))
  | "em_member" =>
    let m : MView DO := {
      cls := .a (.ref 9), clsName := (← getStr j "cls").toList, module := (← getStr j "module").toList,
      valueRepr := ← decDO (← field j "vr"), keep := ← getBool j "keep",
      name := ← decDO (← field j "name"), value := ← decDO (← field j "value") }
    let view : Unit → MView DO := fun _ => m
    let isDigitC : Char → Bool := fun c => UnicodeObj.isDigit c.toNat
    let gs : Py (Sum (List Char) DO) := runS (globalStr E view)
    pure (okJ' <| toJson [strJ (runS (enumRepr E view)), strJ (runS (enumStr E view)), strJ (runS (flagRepr' E view)),
      strJ (runS (flagStr' E view)), strJ (runS (globalEnumRepr E view)), strJ (runS (globalFlagRepr E isDigitC view)),
      encPy (fun (r : Sum (List Char) DO) => match r with | .inl s => toJson (String.ofList s) | .inr o => doJ o) gs,
      encPy (fun (b : Bool) => toJson b) (runS (flagBoolM E view)),
      encPy (fun (b : Bool) => toJson b) (runS (do let h ← enumHash E view; let h' ← E.hash m.name; pure (h == h')))])
  | "em_format" =>
    let s := (← getStr j "s").toList
    let spec := (← getStr j "spec").toList
    let E' := { E with str := fun _ => pure s }
    pure (strJ (runS (enumFormat E' (.a .none) spec)))
  | "em_strgen" =>
    pure (strJ (strEnumGenerate (← getStr j "name").toList))
  | _ => throw s!"unknown fn enumdc.{fn}"
where
  okJ' (j : Json) : Json := Json.mkObj [("ok", j)]

end PyLean.CoreLibs.EnumDC
