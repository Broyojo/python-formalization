import PyLean.DiffCore
import PyLean.TypeObj.ObjMethodProps
import PyLean.TypeObj.ObjMisc

/-! Difftest handler for `difftest/typeobj_obj_diff.py`: the mirrors of `TypeObj/ObjProto.lean`,
`TypeObj/ObjAttr.lean` and `TypeObj/ObjMisc.lean` over a scripted world. Objects are named by
strings: `o0`.. are instances of the case's classes `T0`.., whose slots hold scripts. A script
logs its call, may assign the `__class__` of an instance, and answers an object or raises. -/

namespace PyLean.TypeObj.ObjProto.Diff

open Lean PyLean PyLean.Diff PyLean.TypeObj.ObjProto

abbrev V := Ref String

def ofId : String → V
  | "None" => .none | "True" => .bool true | "False" => .bool false | "NotImpl" => .notImpl
  | s => .obj s

def toId : V → String
  | .none => "None" | .bool true => "True" | .bool false => "False" | .notImpl => "NotImpl"
  | .obj s => s

/-- The exceptions of the harness (`mk_exn`). -/
def exnOf : Nat → Exn String
  | 0 => { cls := "ValueError", msg := "boom" }
  | 1 => { cls := "AttributeError", msg := "boom", attrErr := true }
  | 2 => { cls := "MyAE", msg := "boom", attrErr := true }
  | 3 => { cls := "AttributeError", msg := "boom", attrErr := true, name := some (.obj "q"), obj := some (.obj "v0") }
  | 4 => { cls := "AttributeError", msg := "boom", attrErr := true, obj := some .none }
  | 8 => { cls := "KeyError", msg := "'boom'" }
  | n => { cls := "HookAE", msg := "boom", attrErr := true, hooked := true, self := some s!"h{n}" }

structure St where
  log : List String := []
  objT : List Nat
  /-- the inline values are not valid any more -/
  inv : List Bool
  /-- there is a dict object -/
  hasDict : List Bool
  deriving DecidableEq

structure Script where
  ans : Except Nat String
  /-- `objects[i].__class__ = classes[t]` -/
  cls : Option (Nat × Nat)

def Script.run (sc : Script) (ev : String) (s : St) : Res St String V :=
  let s := { s with log := s.log ++ [ev] }
  let s := match sc.cls with
    | some (i, t) =>
      if s.objT[i]? = some t then s
      else { s with objT := s.objT.set i t, inv := s.inv.set i true, hasDict := s.hasDict.set i true }
    | none => s
  (s, match sc.ans with | .ok r => .ok (ofId r) | .error n => .error (exnOf n))

def parseScript (j : Json) : Except String (Option Script) := do
  match j with
  | .null => pure none
  | j =>
    let ans ← match j.getObjVal? "r" with
      | .ok (.str r) => pure (.ok r)
      | _ => .error <$> getNat j "x"
    let cls ← match j.getObjVal? "c" with
      | .ok (.arr a) => do pure (some (← (a.getD 0 .null).getNat?, ← (a.getD 1 .null).getNat?))
      | _ => pure none
    pure (some { ans, cls })

def script (j : Json) (k : String) : Except String (Option Script) :=
  match j.getObjVal? k with
  | .ok v => parseScript v
  | .error _ => pure none

/-- The class attribute `attr`. -/
inductive Attr where
  | plain (r : String)
  | desc (get : Option Script) (set flag : Bool)
  /-- `fn`, `cm`, `cmsub`, `sm`, `smsub` -/
  | wrap (k : String)

structure Ty where
  name : String
  base : Option Nat
  repr : Option Script
  str : Option Script
  cmp : Option Script
  nb : Option Script
  len : Option Script
  mpNull : Bool
  sqNull : Bool
  flavor : String
  gaKind : String
  ga : Option Script
  gi : Option Script
  attr : Option Attr
  dictoffset : Int
  basicsize : Int
  itemsize : Int

/-- The content of an instance dict, as the lookup of `attr` sees it. -/
inductive Cont where
  | absent
  | hit (r : String)
  /-- a key whose `__eq__` runs the script; `True` finds `r` -/
  | eq (sc : Script) (r : String)

structure Cfg where
  types : List Ty
  cont : List Cont
  size : List Int
  given : Cont
  /-- `attr` of the class `K` and the module `M`: found, raising or missing -/
  km : Option Script

def optStr (j : Json) (k : String) (d : String) : String := ((j.getObjValAs? String k).toOption).getD d
def optBool (j : Json) (k : String) : Bool := ((j.getObjValAs? Bool k).toOption).getD false
def optInt (j : Json) (k : String) : Int := ((j.getObjValAs? Int k).toOption).getD 0

def parseTy (j : Json) : Except String Ty := do
  let attr ← match j.getObjVal? "attr" with
    | .ok .null | .error _ => pure none
    | .ok a => match optStr a "k" "" with
      | "plain" => pure (some (.plain (optStr a "r" "None")))
      | "desc" => pure (some (.desc (← script a "get") (optBool a "set") (optBool a "flag")))
      | k => pure (some (.wrap k))
  pure { name := ← getStr j "name", base := (← getOptInt j "base").map Int.toNat,
         repr := ← script j "repr", str := ← script j "str", cmp := ← script j "cmp",
         nb := ← script j "nb", len := ← script j "len", mpNull := optBool j "mpnull", sqNull := optBool j "sqnull",
         flavor := optStr j "flavor" "inline", gaKind := optStr j "gak" "generic",
         ga := ← script j "ga", gi := ← script j "gi", attr,
         dictoffset := optInt j "dictoffset", basicsize := optInt j "basicsize", itemsize := optInt j "itemsize" }

def parseCont (j : Json) : Except String Cont := do
  match optStr j "k" "absent" with
  | "hit" => pure (.hit (optStr j "r" "None"))
  | "eq" => match ← script j "sc" with
    | some sc => pure (.eq sc (optStr j "r" "None"))
    | none => throw "eq without script"
  | _ => pure .absent

/-- `T3` -> 3, `D3` -> 3, `o3` -> 3. -/
def idx (c : Char) (v : V) : Option Nat :=
  match v with
  | .obj s => match s.toList with
    | d :: rest => if d = c then (String.ofList rest).toNat? else none
    | [] => none
  | _ => none

def Cfg.ty (c : Cfg) (v : V) : Option Ty := (idx 'T' v).bind fun i => c.types[i]?

def longName : String := String.ofList (List.replicate 150 'é')

def typeOf (c : Cfg) (s : St) (v : V) : V :=
  match v with
  | .none => .obj "NoneType" | .bool _ => .obj "bool" | .notImpl => .obj "NotImplementedType"
  | .obj x =>
    match idx 'o' v with
    | some i => .obj s!"T{s.objT.getD i 0}"
    | none =>
      match idx 'd' v with
      | some i =>
        match (c.types[i]?).bind (·.attr) with
        | some (.wrap "cm") => .obj "classmethod"
        | some (.wrap "sm") => .obj "staticmethod"
        | some (.wrap k) => .obj k
        | _ => .obj s!"D{i}"
      | none =>
        match x with
        | "v0" | "v1" => .obj "int"
        | "v2" | "v4" | "n0" | "n3" | "n4" | "q" => .obj "str"
        | "v3" | "n1" => .obj "S"
        | "v5" => .obj "list"
        | "n6" => .obj "NL"
        | "fn" => .obj "function"
        | "K" => .obj "type" | "M" => .obj "module"
        | "c0" | "c1" => .obj "C"
        | _ => .obj (if (idx 'T' v).isSome then "type" else "object")

def tpName (c : Cfg) (v : V) : String :=
  match c.ty v with
  | some t => t.name
  | none => match v with
    | .obj "NL" => longName
    | _ => toId v

def nameText : V → String
  | .obj "n0" | .obj "n1" => "attr"
  | .obj "n3" => "?S"
  | .obj "n4" => "éé€x"
  | .obj "v4" => ""
  | v => toId v

/-- The value of a slot that returns a number. -/
def num (r : Res St String V) : Res St String Nat :=
  match r with
  | (s, .ok (.obj n)) => (s, .ok (n.toNat?.getD 0))
  | (s, .ok (.bool b)) => (s, .ok (if b then 1 else 0))
  | (s, .ok _) => (s, .ok 0)
  | (s, .error x) => (s, .error x)

def baseWorld (c : Cfg) : World St String where
  signals s := (s, none)
  stack _ := none
  typeOf := typeOf c
  tpName _ := tpName c
  typeT _ v := if (c.ty v).isSome || v = .obj "S" then "pf." ++ tpName c v else tpName c v
  addr _ := 0xadd
  isStr v := ["v2", "v3", "v4", "n0", "n1", "n3", "n4", "q"].contains (toId v)
  isStrExact v := ["v2", "v4", "n0", "n3", "n4", "q"].contains (toId v)
  isSubtype _ a b :=
    let rec up : Nat → V → Bool
      | 0, _ => false
      | n + 1, a => a = b || (match (c.ty a).bind (·.base) with
        | some i => up n (.obj s!"T{i}")
        | none => false)
    up 10 a
  tpRepr _ t := ((c.ty t).bind (·.repr)).map fun sc s v => sc.run s!"repr:{toId t}:{toId v}" s
  tpStr _ t := ((c.ty t).bind (·.str)).map fun sc s v => sc.run s!"str:{toId t}:{toId v}" s
  tpRichcompare _ t := ((c.ty t).bind (·.cmp)).map fun sc s v u op =>
    sc.run s!"cmp:{toId t}:{toId v}:{toId u}:{op.str}" s
  nbBool _ t := match t with
    | .obj "int" => some fun s v => (s, .ok (if v = .obj "v1" then 0 else 5))
    | .obj "NotImplementedType" => some fun s _ =>
      (s, .error (typeErr "NotImplemented should not be used in a boolean context"))
    | t => ((c.ty t).bind (·.nb)).map fun sc s v => num (sc.run s!"bool:{toId t}:{toId v}" s)
  mpLength _ t := match t with
    | .obj "str" | .obj "S" | .obj "list" => some fun s v => (s, .ok (if v = .obj "v4" then 0 else 3))
    | t => (c.ty t).bind fun ty => if ty.mpNull then none else
        ty.len.map fun sc s v => num (sc.run s!"len:{toId t}:{toId v}" s)
  sqLength _ t := (c.ty t).bind fun ty => if ty.sqNull then none else
    ty.len.map fun sc s v => num (sc.run s!"len:{toId t}:{toId v}" s)
  file := "Objects/object.c"

def look (c : Cont) (s : St) : Res St String (Option V) :=
  match c with
  | .absent => (s, .ok none)
  | .hit r => (s, .ok (some (ofId r)))
  | .eq sc r =>
    match sc.run "eq" s with
    | (s, .ok (.bool true)) => (s, .ok (some (ofId r)))
    | (s, .ok _) => (s, .ok none)
    | (s, .error x) => (s, .error x)

def named (n : V) : Bool := nameText n = "attr"

/-- `attr` of `K` or `M`. -/
def kmLook (c : Cfg) (s : St) (n : V) (missing : String) : Res St String V :=
  match (if named n then c.km else none) with
  | some sc => ((sc.run "km" s).1, (sc.run "km" s).2)
  | none => (s, .error { cls := "AttributeError", msg := missing, attrErr := true })

def attrWorld (c : Cfg) : AWorld St String where
  toWorld := baseWorld c
  strText := nameText
  utf8 n := if n = .obj "n3" then
      .error { cls := "UnicodeEncodeError",
               msg := "'utf-8' codec can't encode character '\\ud800' in position 0: surrogates not allowed" }
    else .ok (nameText n)
  excSetattr s x f v :=
    let s := { s with log := s.log ++ [match f with | .name => "hk:name" | .obj => "hk:obj"] }
    match x.self, f with
    | some "h5", .name => (s, .error { cls := "ValueError", msg := "hook" })
    | some "h6", .obj => (s, .error { cls := "ValueError", msg := "hook" })
    | some "h7", _ => (s, .ok x)
    | some "h9", .name => (s, .error { cls := "AttributeError", msg := "hk", attrErr := true })
    | _, .name => (s, .ok { x with name := some v })
    | _, .obj => (s, .ok { x with obj := some v })
  getattro _ t := match t with
    | .obj "type" => .type
    | .obj "module" => .module
    | t => match c.ty t with
      | some ty => match ty.gaKind with
        | "null" => .null
        | "other" => match ty.ga with
          | some sc => .other fun s v _ => sc.run s!"ga:{toId t}:{toId v}" s
          | none => .generic
        | _ => .generic
      | none => .generic
  getattr _ t := ((c.ty t).bind (·.gi)).map fun sc s v n => sc.run s!"gi:{toId t}:{toId v}:{n}" s
  typeGetattro s _ n := kmLook c s n s!"type object 'K' has no attribute '{nameText n}'"
  typeGetSup s _ n :=
    match (if named n then c.km else none) with
    | some sc => suppressed false (sc.run "km" s)
    | none => (s, .ok none)
  moduleGetattro s _ n := kmLook c s n s!"module 'M' has no attribute '{nameText n}'"
  moduleGetSup s _ n :=
    match (if named n then c.km else none) with
    | some sc => suppressed true (sc.run "km" s)
    | none => (s, .ok none)
  ready s _ := (s, none)
  lookup s t n :=
    (s, if named n then
        match (idx 'T' t).bind fun i => (c.types[i]?).bind fun ty => ty.attr.map (i, ·) with
        | some (_, .plain r) => some (ofId r)
        | some (_, .wrap "fn") => some (.obj "fn")
        | some (i, _) => some (.obj s!"d{i}")
        | none => none
      else none)
  descrGet _ t := match t with
    | .obj "function" => some fun s _ o _ => (s, .ok (.obj s!"b:{toId o}"))
    | .obj "classmethod" | .obj "cmsub" => some fun s _ _ t => (s, .ok (.obj s!"b:{toId t}"))
    | .obj "staticmethod" | .obj "smsub" => some fun s _ _ _ => (s, .ok (.obj "fn"))
    | t => match (idx 'D' t).bind fun i => (c.types[i]?).bind (·.attr) with
      | some (.desc (some sc) _ _) => some fun s _ o t => sc.run s!"get:{toId o}:{toId t}" s
      | _ => none
  descrSet _ t := match (idx 'D' t).bind fun i => (c.types[i]?).bind (·.attr) with
    | some (.desc _ b _) => b
    | _ => false
  methodDescr _ t := match t with
    | .obj "function" => true
    | t => match (idx 'D' t).bind fun i => (c.types[i]?).bind (·.attr) with
      | some (.desc _ _ b) => b
      | _ => false
  inlineValues _ t := ((c.ty t).map (·.flavor == "inline")).getD false
  managedDict _ t := ((c.ty t).map fun ty => ty.flavor == "inline" || ty.flavor == "managed").getD false
  tryInline s o n :=
    match idx 'o' o with
    | some i =>
      if s.inv.getD i false then none
      else some (match c.cont[i]? with
        | some (.hit r) => if named n then some (ofId r) else none
        | _ => none)
    | none => none
  materialize s o := match idx 'o' o with
    | some i => ({ s with hasDict := s.hasDict.set i true }, .ok (.obj s!"dict{i}"))
    | none => (s, .ok (.obj "dict"))
  slotRead s o _ := match idx 'o' o with
    | some i => if s.hasDict.getD i false then some (.obj s!"dict{i}") else none
    | none => none
  dictGet s d n :=
    if !named n then (s, .ok none)
    else match d with
      | .obj "given" => look c.given s
      | .obj x => look (((String.ofList (x.toList.drop 4)).toNat?.bind fun i => c.cont[i]?).getD .absent) s
      | _ => (s, .ok none)
  dictoffset _ t := ((c.ty t).map (·.dictoffset)).getD 0
  basicsize _ t := ((c.ty t).map (·.basicsize)).getD 0
  itemsize _ t := ((c.ty t).map (·.itemsize)).getD 0
  obSize _ o := ((idx 'o' o).bind fun i => c.size[i]?).getD 0
  classmethodT := .obj "classmethod"
  staticmethodT := .obj "staticmethod"
  wrapped _ _ := .obj "fn"

def encField : Option V → Json
  | none | some .none => .null
  | some v => toJson (toId v)

def encExn (x : Exn String) : Json :=
  .mkObj [("cls", toJson x.cls), ("msg", toJson x.msg), ("name", encField x.name), ("obj", encField x.obj)]

def encSt (s : St) (r : Json) : Json :=
  .mkObj [("r", r), ("log", toJson s.log), ("types", toJson s.objT)]

def encRes {β : Type} (enc : β → Json) (r : Res St String β) : Json :=
  encSt r.1 (match r.2 with | .ok v => enc v | .error x => encExn x)

def encV (v : V) : Json := toJson (toId v)
def encOV : Option V → Json
  | none => .null
  | some v => encV v
def encOut : Out String → Json
  | .ref v => encV v
  | .str s => .mkObj [("str", toJson s)]

/-- The call `PyObject_VectorcallMethod` makes from `*method` and `*self`. A bound method calls
`fn` with what it is bound to. -/
def encCall (r : St × GMS String) : Json :=
  encSt r.1 (match r.2 with
    | { code := -1, exc := some x, self := none, method := none } => encExn x
    | { code := 1, self := some o, method := some m, exc := none } =>
      .mkObj [("callee", encV m), ("args", toJson [toId o])]
    | { code := 0, self := none, method := some (.obj m), exc := none } =>
      if m.startsWith "b:" then .mkObj [("callee", "fn"), ("args", toJson [String.ofList (m.toList.drop 2)])]
      else .mkObj [("callee", toJson m), ("args", toJson ([] : List String))]
    | _ => toJson "bad GMS")

def parseCmp : Nat → CmpOp
  | 0 => .lt | 1 => .le | 2 => .eq | 3 => .ne | 4 => .gt | _ => .ge

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "obj_immortal" =>
    let w ← (← getStr j "word").toInt?.elim (throw "word") pure
    let inc ← getNat j "inc"
    let w' := (List.replicate inc RefOp.inc).foldl RefOp.run w
    return .mkObj [("ok", toJson [toJson (pyIsImmortal w), toJson (toString w'), toJson (pyIsImmortal w')])]
  | "obj_tracer" =>
    let ops ← (← field j "ops").getArr?
    let mut s : TState Unit := ⟨none, 0, ()⟩
    let mut out : Array Json := #[]
    for o in ops do
      match ← (← o.getArrVal? 0).getStr? with
      | "set" =>
        let f := (← (← o.getArrVal? 1).getNat?)
        let d ← (← o.getArrVal? 2).getInt?
        let (r, _, s') := setTracer (α := String) (fun _ _ _ s => (s, none)) s (if f = 0 then none else some f) d
        s := s'
        out := out.push (toJson r)
      | _ =>
        let b ← (← o.getArrVal? 1).getBool?
        let (f, d) := getTracer s b
        out := out.push (toJson [toJson (f.getD 0), match d with | some d => toJson d | none => .null])
    return .mkObj [("ok", .arr out)]
  | _ =>
  let types ← (← (← field j "types").getArr?).toList.mapM parseTy
  let objs := (← (← field j "objs").getArr?).toList
  let cont ← objs.mapM fun o => do
    match o.getObjVal? "dict" with
    | .ok d => parseCont d
    | .error _ => pure .absent
  let given ← match j.getObjVal? "given" with
    | .ok .null | .error _ => pure Cont.absent
    | .ok d => parseCont d
  let c : Cfg := { types, cont, given, size := objs.map (optInt · "size"), km := ← script j "km" }
  let s : St := { objT := ← objs.mapM (getNat · "t"), inv := objs.map (optBool · "inv"),
                  hasDict := objs.map (optBool · "has") }
  let ref (k : String) : Option V := match j.getObjVal? k with
    | .ok (.str x) => some (ofId x)
    | _ => none
  let v := (ref "v").getD .none
  let n := (ref "name").getD .none
  let w := attrWorld c
  let op := parseCmp ((j.getObjValAs? Nat "op").toOption.getD 0)
  let r : Json ← match fn with
    | "obj_repr" => pure (encRes encOut (pyObjectRepr w.toWorld s (ref "v")))
    | "obj_str" => pure (encRes encOut (pyObjectStr w.toWorld s (ref "v")))
    | "obj_rc" => pure (encRes encV (pyObjectRichCompare w.toWorld s none (ref "v") (ref "u") op))
    | "obj_rcbool" => pure (encRes toJson (pyObjectRichCompareBool w.toWorld s none (ref "v") (ref "u") op))
    | "obj_true" => pure (encRes toJson (pyObjectIsTrue w.toWorld s v))
    | "obj_getattr" => pure (encRes encOV (pyObjectGetAttr w s v n))
    | "obj_optattr" => pure (encRes encOV (pyObjectGetOptionalAttr w s v n))
    | "obj_generic" =>
      let g := match j.getObjVal? "given" with
        | .ok .null | .error _ => none
        | .ok _ => some (.obj "given")
      pure (encRes encOV (genericGetAttrWithDict w s v n g (optBool j "sup")))
    | "obj_getmethod" =>
      let (s, g) := getMethod w s v n
      pure (encSt s (.mkObj [("code", toJson g.code), ("method", encOV g.method),
        ("exc", match g.exc with | some x => encExn x | none => .null)]))
    | "obj_callmethod" => pure (encCall (getMethodStackRef w s v n))
    | "obj_dictptr" =>
      let (s, p) := getDictPtr w s v
      pure (encSt s (match p with
        | none => .null
        | some .managed => toJson [toJson "managed", toJson (w.slotRead s v .managed).isSome]
        | some (.at o) => toJson o))
    | _ => throw s!"unknown fn {fn}"
  return .mkObj [("ok", r)]

end PyLean.TypeObj.ObjProto.Diff
