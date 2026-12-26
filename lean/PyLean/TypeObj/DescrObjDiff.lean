import PyLean.DiffCore
import PyLean.TypeObj.DescrObj

/-! Difftest handler for `difftest/typeobj_descr_diff.py`: the mirrors of `TypeObj/DescrObj.lean`
over a scripted world. Objects are named by strings, types by strings that start with `#`. -/

namespace PyLean.TypeObj.DescrObj.Diff

open Lean PyLean PyLean.Diff PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj

abbrev V := Ref String

def ofId : String → V
  | "None" => .none | "True" => .bool true
  | s => .obj s

def toId : V → String
  | .none => "None" | .bool b => if b then "True" else "False" | .notImpl => "NotImplemented"
  | .obj s => s

def dropS (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

/-- `repr` of a `str` of printable characters without backslashes. -/
def quote (t : String) : String :=
  if t.toList.contains '\'' && !t.toList.contains '"' then "\"" ++ t ++ "\"" else "'" ++ t ++ "'"

/-- A world in which nothing happens. -/
def idle (σ : Type) : DWorld σ String where
  signals s := (s, none)
  stack _ := none
  typeOf _ _ := .obj "#object"
  tpName _ t := dropS 1 (toId t)
  typeT _ t := dropS 1 (toId t)
  addr _ := 0
  isStr v := ((toId v).startsWith "str:")
  isStrExact _ := false
  isSubtype _ a b := a = b
  tpRepr _ _ := none
  tpStr _ _ := none
  tpRichcompare _ _ := none
  nbBool _ _ := none
  mpLength _ _ := none
  sqLength _ _ := none
  file := "Objects/object.c"
  strText v := dropS 4 (toId v)
  strRepr := quote
  isType _ _ := false
  wrapperT := .obj "#MW"
  propertyT := .obj "#property"
  descr _ := default
  wrapper _ := default
  prop _ _ := {}
  setPropName s _ _ := s
  call s _ _ := (s, .error (ObjProto.typeErr "call"))
  optName s _ := (s, .ok none)
  lookupGetattr s := (s, .ok none)
  qualName _ _ := .ok (.str "?")
  oom _ := none
  pyClass _ _ := .none
  pyHash s _ := (s, .ok 0)

def encExn (x : Exn String) : Json := .mkObj [("cls", toJson x.cls), ("msg", toJson x.msg)]

def optRef (j : Json) (k : String) : Option V :=
  match j.getObjVal? k with
  | .ok (.str s) => some (ofId s)
  | _ => none

def strList (j : Json) : Except String (List String) := do (← j.getArr?).toList.mapM (·.getStr?)

def runGet (j : Json) : Except String Json := do
  let types ← (← (← field j "types").getArr?).toList.mapM fun t => do
    pure (← getStr t "id", ← getStr t "name", ← strList (← field t "mro"))
  let vals ← field j "vals"
  let istype ← strList (← field j "istype")
  let dt := "#" ++ (← getStr j "dtype")
  let name : Option V := match j.getObjVal? "dname" with
    | .ok (.str s) => some (.obj ("str:" ++ s))
    | .ok (.num _) => some (.obj "seven")
    | _ => none
  let ml : MethodDef := ⟨← getStr j "ml", ← getNat j "flags", 0⟩
  let ty (t : V) := types.find? fun x => "#" ++ x.1 = toId t
  let w : DWorld Unit String := { idle Unit with
    typeOf := fun _ v => .obj ("#" ++ ((vals.getObjValAs? String (toId v)).toOption).getD "type")
    tpName := fun _ t => ((ty t).map (·.2.1)).getD (dropS 1 (toId t))
    isSubtype := fun _ a b => ((ty a).map fun x => x.2.2.any fun m => "#" ++ m = toId b).getD false
    isType := fun _ v => istype.contains (toId v)
    descr := fun _ => ⟨.obj dt, name, ml⟩ }
  let g := if (← getStr j "kind") = "method" then methodGet w else wrapperdescrGet w
  pure (match (g () (.obj "self") (optRef j "obj") (optRef j "type")).2 with
    | .error x => encExn x
    | .ok (.ref r) => toJson (toId r)
    | .ok (.wrapper d s) => .mkObj [("wrapper", toJson (d = .obj "self" : Bool)), ("self", toJson (toId s))]
    | .ok (.builtin m s mod cls) => .mkObj [("ml", toJson (m = ml : Bool)), ("self", toJson (toId s)),
        ("module", toJson mod.isNone), ("cls", match cls with | none => .null | some c => toJson (c = .obj dt : Bool))])

def runReduce (j : Json) : Except String Json := do
  let mode ← getStr j "builtins"
  let nm ← getStr j "name"
  let null ← getBool j "null"
  let dt ← getStr j "dtype"
  let wrapped := (optRef j "w").isSome
  let look (r : Except (Exn String) (Option V)) (s : List String) : Res (List String) String (Option V) :=
    (s ++ ["look:getattr"], r)
  let w : DWorld (List String) String := { idle (List String) with
    descr := fun _ => ⟨.obj dt, if null then none else some (.obj nm), default⟩
    wrapper := fun _ => ⟨.obj "d", .obj "self"⟩
    lookupGetattr := fun s => match mode with
      | "normal" => (s, .ok (some (.obj "getattr")))
      | "dict" => (s, .ok (some (.obj "7")))
      | "empty" => (s, .ok none)
      | "raise" => look (.error { cls := "ValueError", msg := "bd" }) s
      | "key" => look (.ok none) s
      | "attr" => look (.error { cls := "AttributeError", msg := "other", attrErr := true }) s
      | _ => look (.ok (some (.obj "7"))) s }
  let (s, r) := if wrapped then wrapperReduce w [] (.obj "x") else descrReduce w [] (.obj "x")
  pure (.mkObj [("log", toJson s), ("r", match r with
    | .error x => encExn x
    | .ok c => toJson [toId c.f, toId c.obj, toId c.name])])

def runCmp (j : Json) : Except String Json := do
  let parse (x : Json) : Except String (Wrapper String × Bool) := do
    match x with
    | .str _ => pure (default, false)
    | x => pure (⟨.obj (← (← x.getArrVal? 0).getStr?), .obj (← (← x.getArrVal? 1).getStr?)⟩, true)
  let a ← parse (← field j "a")
  let b ← parse (← field j "b")
  let side (v : V) := if v = .obj "a" then a else b
  let w : DWorld Unit String := { idle Unit with
    typeOf := fun _ v => .obj (if (side v).2 then "#MW" else "#other")
    wrapper := fun v => (side v).1 }
  let op := match ← getNat j "op" with
    | 0 => CmpOp.lt | 1 => .le | 2 => .eq | 3 => .ne | 4 => .gt | _ => .ge
  pure (.mkObj [("log", toJson ([] : List String)), ("r", match (wrapperRichcompare w () (.obj "a") (.obj "b") op).2 with
    | .ok (.bool x) => toJson x
    | .ok r => toJson (toId r)
    | .error x => encExn x)])

def runHash (j : Json) : Except String Json := do
  let num (k : String) := do (← getStr j k).toNat?.elim (throw k) pure
  let a ← num "self"
  let b ← num "descr"
  let w : DWorld Unit String := { idle Unit with
    addr := fun v => if v = .obj "s" then a else b
    wrapper := fun _ => ⟨.obj "d", .obj "s"⟩ }
  match (wrapperHash w () (.obj "x")).2 with
  | .ok h => pure (toJson (toString h))
  | .error x => pure (encExn x)

/-! ## Properties -/

structure St where
  log : List String := []
  props : List (String × Prop' String × Option V)
  qual : V

def St.get (s : St) (k : String) : Prop' String × Option V :=
  ((s.props.find? (·.1 = k)).map (·.2)).getD ({}, none)

def St.put (s : St) (k : String) (v : Prop' String × Option V) : St :=
  { s with props := (k, v) :: s.props.filter (·.1 ≠ k) }

def St.ev (s : St) (e : String) : St := { s with log := s.log ++ [e] }

/-- `PyObject_GetOptionalAttr(f, "__doc__")` on the callables of the script. -/
def docOf (s : St) (f : V) : Res St String (Option V) :=
  let s := s.ev s!"doc:{toId f}"
  match toId f with
  | "c0" => (s, .ok (some .none))
  | "c1" => (s, .ok (some (.obj "d1")))
  | "c2" => (s, .error { cls := "ValueError", msg := "doc" })
  | "c4" => (s, .ok (some (.obj "5")))
  | _ => (s, .ok none)

def nn (v : V) : Option V := if v = .none then none else some v

/-- `property_init_impl`, Objects/descrobject.c:1860-1936, for the instance `k`; the docstring of
an instance of a subclass goes to its `__dict__`. -/
def propInit (exact : Bool) (s : St) (k : String) (get set del doc : V) : Res St String Unit :=
  let p : Prop' String := { get := nn get, set := nn set, del := nn del }
  let dict := (s.get k).2
  let s := s.put k (p, dict)
  let fin (s : St) (d : Option V) (gd : Bool) : Res St String Unit :=
    if exact then (s.put k ({ p with doc := d, getterDoc := gd }, dict), .ok ())
    else (s.put k ({ p with getterDoc := gd }, some (d.getD .none)), .ok ())
  if doc ≠ .none then fin s (some doc) false
  else match p.get with
    | none => fin s none false
    | some g =>
      match docOf s g with
      | (s, .error x) => (s, .error x)
      | (s, .ok d) => let d := d.bind nn; fin s d d.isSome

structure Env where
  cls : String
  heap : Bool
  scripts : Json

def effect (e : Env) (s : St) (j : Json) : St :=
  let arg := match j.getArrVal? 1 with | .ok (.str a) => ofId a | _ => .none
  match j.getArrVal? 0 with
  | .ok (.str "name") => let (p, d) := s.get "p"; s.put "p" ({ p with name := some arg }, d)
  | .ok (.str "delname") => let (p, d) := s.get "p"; s.put "p" ({ p with name := none }, d)
  | .ok (.str "init") => (propInit (e.cls = "property") s "p" arg .none .none .none).1
  | _ => if e.heap then { s with qual := .obj "Z" } else s

def script (e : Env) (k ev : String) (s : St) : Res St String V :=
  let s := s.ev ev
  match e.scripts.getObjVal? k with
  | .error _ => (s, .error { cls := "model", msg := k })
  | .ok sc =>
    let effs := match sc.getObjVal? "eff" with | .ok (.arr a) => a.toList | _ => []
    let s := effs.foldl (effect e) s
    match sc.getObjVal? "x" with
    | .ok (.str x) => (s, .error { cls := x, msg := "boom", attrErr := x = "AttributeError" })
    | _ => (s, .ok (((optRef sc "r")).getD .none))

def commas (a : List V) : String := ",".intercalate (a.map toId)

def propWorld (e : Env) : DWorld St String :=
  { idle St with
    typeOf := fun _ v => match v with
      | .none => .obj "#NoneType"
      | .bool _ => .obj "#bool"
      | .notImpl => .obj "#NotImplementedType"
      | .obj x => .obj (match x with
        | "p" | "new" => "#" ++ e.cls
        | "p2" => "#property"
        | "R" => "#R" | "SQ" => "#SQ" | "S:bar" => "#S" | "5" => "#int"
        | "o" => if e.heap then "#T" else "#float"
        | _ => "#str")
    typeT := fun _ t => match toId t with
      | "#R" => "pf.R" | "#SQ" => "pf.SQ" | "#S" => "pf.S"
      | t => dropS 1 t
    isStr := fun v => match v with
      | .obj x => !["p", "new", "p2", "R", "5", "o"].contains x
      | _ => false
    strText := fun v => match toId v with
      | "S:bar" => "bar"
      | x => if x.startsWith "str:" then dropS 4 x else x
    isSubtype := fun _ a b => a = b || (b = .obj "#property" && (a = .obj "#PSub" || a = .obj "#PNew"))
    tpRepr := fun _ t => some (match toId t with
      | "#R" => fun s _ => script e "name" "repr:name" s
      | "#SQ" => fun s _ => script e "qual" "repr:qual" s
      | "#str" => fun s v => (s, .ok (.obj ("str:" ++ quote (toId v))))
      | "#S" => fun s _ => (s, .ok (.obj "str:'bar'"))
      | _ => fun s v => (s, .ok (.obj ("str:" ++ toId v))))
    prop := fun s v => (s.get (toId v)).1
    setPropName := fun s v n => let (p, d) := s.get (toId v); s.put (toId v) ({ p with name := n }, d)
    qualName := fun s _ => .ok (if e.heap then .ref s.qual else .str "float")
    call := fun s f a => match toId f, a with
      | "#property", [g, t, d, doc] =>
        match propInit true s "new" g t d doc with
        | (s, .error x) => (s, .error x)
        | (s, .ok ()) => (s, .ok (.obj "new"))
      | "#PSub", [g, t, d, doc] =>
        match propInit false s "new" g t d doc with
        | (s, .error x) => (s, .error x)
        | (s, .ok ()) => (s, .ok (.obj "new"))
      | "#PNew", a =>
        match script e "new" "run" (s.ev s!"new:{commas a}") with
        | (s, .error x) => (s, .error x)
        | (s, .ok r) =>
          let (s, r) := if r = .obj "abc" then (s.put "new" ({}, none), .obj "new") else (s, r)
          if r = .obj "new" ∨ r = .obj "p" then
            match script e "init" "run" (s.ev s!"init:{commas a}") with
            | (s, .error x) => (s, .error x)
            | (s, .ok _) => (s, .ok r)
          else (s, .ok r)
      | f, a => script e "call" s!"call:{f}:{commas a}" s }

def encProp (exact : Bool) (x : Prop' String × Option V) : List (String × Json) :=
  let f : Option V → Json := fun v => match v with | none => .null | some v => toJson (toId v)
  let p := x.1
  [("get", f p.get), ("set", f p.set), ("del", f p.del), ("doc", f p.doc), ("name", f p.name),
   ("gd", toJson (if p.getterDoc then 1 else 0)),
   ("dict", if exact then .null else match x.2 with | none => toJson "absent" | some v => toJson (toId v))]

def runProp (fn : String) (j : Json) : Except String Json := do
  let q := optRef j "qual"
  let e : Env := { cls := ← getStr j "cls", heap := q.isSome, scripts := ← field j "scripts" }
  let exact : Bool := e.cls = "property"
  let i ← strList (← field j "init")
  let a (n : Nat) := ofId (i.getD n "None")
  let s0 : St := { props := [("p", ({}, none))], qual := q.getD .none }
  let s := (propInit exact s0 "p" (a 0) (a 1) (a 2) (a 3)).1
  let (p, d) := s.get "p"
  let s := { s.put "p" ({ p with name := (optRef j "name") <|> p.name }, d) with log := [] }
  let w := propWorld e
  let (s, r) ← if fn = "dsc_pget" then pure (propertyDescrGet w s (.obj "p") (optRef j "obj") (optRef j "type"))
    else do
      let x := optRef j "arg"
      pure (match ← getStr j "meth" with
        | "getter" => propertyCopy w s (.obj "p") x none none
        | "setter" => propertyCopy w s (.obj "p") none x none
        | _ => propertyCopy w s (.obj "p") none none x)
  pure (.mkObj [("r", match r with | .ok v => toJson (toId v) | .error x => encExn x),
    ("log", toJson s.log), ("p", .mkObj (encProp exact (s.get "p"))),
    ("p2", .mkObj (encProp true (s.get "p2"))),
    ("new", match r with
      | .ok (.obj "new") => .mkObj (("cls", toJson e.cls) :: encProp exact (s.get "new"))
      | _ => .null)])

def run (fn : String) (j : Json) : Except String Json := do
  let r ← match fn with
    | "dsc_get" => runGet j
    | "dsc_reduce" => runReduce j
    | "dsc_cmp" => runCmp j
    | "dsc_hash" => runHash j
    | _ => runProp fn j
  pure (.mkObj [("ok", r)])

end PyLean.TypeObj.DescrObj.Diff
