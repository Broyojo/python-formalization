import PyLean.CoreLibs.Oat.Proofs
import PyLean.CoreLibs.Osv.Real

/-! The world of the difftest: objects whose classes have attributes, descriptors, a dict or none, special methods that log the call and give what the case says, and slots for C strings -/

namespace PyLean.CoreLibs.Oat.Real

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Oat
open PyLean.CoreLibs.Cll (cut)
open PyLean.CoreLibs.Osv (codes u8 escape_)
open PyLean.CoreLibs.Osv.Real (text surrogate)

/-- `ss` an instance of a subclass of str, `o` an object of the case, `k` its class, `desc` a descriptor of this class, `d` a dict of the state, `ty` a class of builtins, `q` an object of which only the layout counts, and `tq` its class -/
inductive V | none | i (n : Int) | s (l : List Nat) | ss (l : List Nat) | o (n : Nat) | k (n : Nat) | desc (n : Nat) (name : List Nat) | d (n : Nat) | ty (name : String) | q | tq
  deriving DecidableEq, Inhabited
/-- An exception, by its place in the state -/
abbrev X := Nat
structure Ex where
  cls : String
  msg : List Nat
  name : Option V := .none
  obj : Option V := .none
  ctx : Option X := .none
  deriving DecidableEq, Inhabited
inductive Act | exc (c : String) | val (v : V)
  deriving Inhabited
/-- An attribute of a class: a value, or a descriptor with `__set__` and `__delete__` -/
inductive Cl | plain (v : V) | data (a : Act)
/-- Where an object has its attributes: in itself, in a dict before it, in a dict at tp_dictoffset, nowhere -/
inductive Place | inline | managed | computed | nowhere
  deriving DecidableEq
/-- Slots: as Python code makes them; those for C strings alone; those for C strings beside the others for reading; none; none for setting -/
inductive Raw | usual | cstr | cget | nothing | readonly
  deriving DecidableEq
structure Ob where
  cls : String := "C"
  attrs : List (List Nat × Cl) := []
  place : Place := .inline
  /-- `__getattribute__`; `__setattr__` and `__delattr__`; `__getitem__`; `__setitem__` -/
  get : Option Act := .none
  set : Option Act := .none
  item : Act := .val .none
  setitem : Act := .val .none
  raw : Raw := .usual
  deriving Inhabited
structure Layout where
  size : Int := 0
  dictOff : Int := 0
  basic : Int := 16
  item : Int := 0
  weakOff : Int := 0
  isType : Bool := false
  static : Bool := false
  deriving DecidableEq
structure St where
  dicts : Array (List (V × V)) := #[]
  /-- the dict of each object -/
  of : List Nat := []
  /-- the objects of `inline` that have a dict of their own: behind `x.__dict__ = d`, or a name that is no exact str -/
  own : List Nat := []
  excs : Array Ex := #[]
  exc : Option X := .none
  q : Layout := {}
  log : Array String := #[]
abbrev M (α : Type) := St → Except X α × St
def ret {α} (a : α) : M α := fun s => (.ok a, s)
def newEx (c : String) (m : List Nat) (s : St) : X × St := (s.excs.size, { s with excs := s.excs.push (match c with
  | "Named" => { cls := "AttributeError", msg := m, name := some (.s (codes "zz")) } | "Owned" => { cls := "AttributeError", msg := m, obj := some (.i 1) } | _ => { cls := c, msg := m }) })
def raise {α} (c : String) (m : List Nat) : M α := fun s => let r := newEx c m s; (.error r.1, r.2)
def thn {α β} (p : M α) (k : α → M β) : M β := fun s => match p s with | (.ok a, s) => k a s | (.error e, s) => (.error e, s)
def say (t : String) : M Unit := fun s => (.ok (), { s with log := s.log.push t })
def act (a : Act) (w : String) : M V := match a with | .exc c => raise c (codes w) | .val v => ret v
def key : V → List Nat | .s l => l | .ss l => l | _ => []
def shows : V → String
  | .none => "None" | .i n => toString n | .s l => s!"s{l}" | .ss l => s!"ss{l}" | .o n => s!"o{n}" | .k n => s!"k{n}" | .desc n l => s!"desc{n}{l}" | .d n => s!"d{n}" | .ty n => n | .q => "q" | .tq => "tq"
def showEx (s : St) (e : X) : String :=
  let x := s.excs.getD e default
  let t := s!"!{x.cls}: {x.msg}"
  let t := if x.cls = "AttributeError" ∨ x.cls = "AE2" then s!"{t} name={(x.name.map shows).getD "None"} obj={(x.obj.map shows).getD "None"}" else t
  match x.ctx with | .none => t | some c => let y := s.excs.getD c default; s!"{t} from !{y.cls}: {y.msg}"
def val? (v : Option V) : String := match v with | .none => "NULL" | some v => shows v
def at_ (l : List (V × V)) (k : List Nat) : Option V := (l.find? fun p => key p.1 = k).map (·.2)
def put (l : List (V × V)) (k v : V) : List (V × V) := if (at_ l (key k)).isSome then l.map fun p => if key p.1 = key k then (p.1, v) else p else l ++ [(k, v)]
def dictGo (n : Nat) (name : V) (value : Option V) : M Unit := fun s =>
  let l := s.dicts.getD n []
  match value with
  | some v => (.ok (), { s with dicts := s.dicts.setIfInBounds n (put l name v) })
  | .none => if (at_ l (key name)).isSome then (.ok (), { s with dicts := s.dicts.setIfInBounds n (l.filter fun p => key p.1 ≠ key name) }) else raise "KeyError" (key name) s
/-- The AttributeError of store_instance_attr_lock_held() (Objects/dictobject.c:7453-7459) for a name that the object does not have, with the name and the object; msg is its text. -/
def noAttr (msg : List Nat) (v name : V) : M Unit := fun s => (.error s.excs.size, { s with excs := s.excs.push { cls := "AttributeError", msg, name := some name, obj := some v } })
/-- _PyObject_StoreInstanceAttribute(): an exact str has a place among the values of the object (which hold 30 names); another name, and an object with a dict of its own, go to the dict, whose KeyError it is. -/
def inlineGo (msg : List Nat) (n : Nat) (name : V) (value : Option V) : M Unit := fun s =>
  let k := s.of.getD n 0
  match name with
  | .s _ => if s.own.contains n = false ∧ value = .none ∧ at_ (s.dicts.getD k []) (key name) = .none then noAttr msg (.o n) name s else dictGo k name value s
  | _ => dictGo k name value { s with own := if value.isSome then n :: s.own else s.own }
/-- The runs of this world raise only exceptions that the state has. -/
def runM {α} (p : L X St α) : M α := fun s => match p.run 60 s with
  | some (.ok a, s) => (.ok a, s)
  | some (.error (.out e), s) => (.error e, s)
  | some (.error (.new c m), s) => raise c (codes m) s
  | .none => raise "steps" [] s
/-- UTF-8 is a text; the byte 255 is what the difftest has as an error. -/
def decode (b : List Nat) : M V := match b.findIdx? (· = 255) with
  | some i => raise "UnicodeDecodeError" (codes s!"'utf-8' codec can't decode byte 0xff in position {i}: invalid start byte")
  | .none => ret (.s (codes ((String.fromUTF8? ⟨(b.map UInt8.ofNat).toArray⟩).getD "?")))
def encode (v : V) : M (List Nat) := match (key v).findIdx? surrogate with
  | .none => ret (u8 (text (key v)))
  | some i => raise "UnicodeEncodeError" (codes s!"'utf-8' codec can't encode character '{text (escape_ ((key v).getD i 0))}' in position {i}: surrogates not allowed")

section
variable (C : Array Ob) (hook : Act)
def ob (v : V) : Ob := match v with | .o n | .k n => C.getD n {} | .i _ | .ty "int" => { cls := "int", place := .nowhere } | _ => {}
def tpName : V → String
  | .k n => (C.getD n {}).cls | .ty n => n | _ => "?"
def typeOf : V → V | .none => .ty "NoneType" | .i _ => .ty "int" | .s _ => .ty "str" | .ss _ => .ty "SS" | .o n => .k n | .k _ => .ty "type" | .desc n l => .desc n l | .d _ => .ty "dict" | .ty _ => .ty "type" | .q => .tq | .tq => .ty "type"
def isAE (s : St) (e : X) : Bool := let c := (s.excs.getD e default).cls; c = "AttributeError" || c = "AE2"
def isKE (s : St) (e : X) : Bool := let c := (s.excs.getD e default).cls; c = "KeyError" || c = "KE2"
/-- AE2 has a `__setattr__`, which stores nothing. -/
def setErr (e : X) (n : String) (v : V) : M Unit := fun s =>
  if (s.excs.getD e default).cls = "AE2" then thn (say s!"AE2.__setattr__ {n} {shows v}") (fun _ => thn (act hook "hook") fun _ => ret ()) s
  else (.ok (), { s with excs := s.excs.modify e fun x => if n = "name" then { x with name := some v } else { x with obj := some v } })
def lookup (tp name : V) : Option V := match (ob C tp).attrs.find? fun p => p.1 = key name, tp with
  | some (_, .plain v), _ => some v
  | some (l, .data _), .k n => some (.desc n l)
  | _, _ => .none
def dataAct (n : Nat) (l : List Nat) : Act := match (C.getD n {}).attrs.find? fun p => p.1 = l with | some (_, .data a) => a | _ => .val .none
def w0 : World V X St where
  typeOf := fun v _ => typeOf v
  tpName := fun v _ => tpName C v
  isStr := fun v _ => match v with | .s _ | .ss _ => true | _ => false
  chars := fun v _ => key v
  newExc := newEx
  exc := St.exc
  setExc := fun e s => { s with exc := e }
  setContext := fun e c s => { s with excs := s.excs.modify e fun x => { x with ctx := some c } }
  attrErr := fun e s => isAE s e
  keyErr := fun e s => isKE s e
  errName := fun e s => (s.excs.getD e default).name
  errObj := fun e s => (s.excs.getD e default).obj
  setErr := setErr hook
  unraisable := fun e m s => { s with log := s.log.push s!"unraisable {match e with | .out e => showEx s e | .new c m => c ++ m} | {m}" }
  getattro := fun _ _ => .none
  getattr := fun tp _ => match (ob C tp).raw with
    | .cstr | .cget => some fun v b => thn (decode b) fun k => thn (say s!"__getitem__ {shows v} {shows k}") fun _ => act (ob C v).item "__getitem__"
    | _ => .none
  setattro := fun _ _ => .none
  setattr := fun tp _ => match (ob C tp).raw with
    | .cstr => some fun v b x => thn (decode b) fun k => match x with
      | .none => raise "SystemError" (codes "null argument to internal routine")
      | some x => thn (say s!"__setitem__ {shows v} {shows k} {shows x}") fun _ => thn (act (ob C v).setitem "__setitem__") fun _ => ret ()
    | _ => .none
  typeGetattro := fun tp _ => tp = .ty "type"
  typeStackref := fun v name => match lookup C v name with
    | some r => ret r
    | .none => raise "AttributeError" (codes s!"type object '{cut 100 (tpName C v)}' has no attribute '" ++ key name ++ codes "'")
  genericSetattro := fun tp _ => (ob C tp).set.isNone && (ob C tp).raw = .usual || (ob C tp).set.isNone && (ob C tp).raw = .cget
  fromString := decode
  internFrom := decode
  fromId := decode
  intern := fun v s => (v, s)
  utf8 := encode
  getAttr := fun _ _ => raise "?" []
  optAttr := fun _ _ => raise "?" []
  genericGet := fun _ _ _ _ => raise "?" []
  isReady := fun _ _ => true
  ready := fun _ => ret ()
  lookup := fun tp name s => (lookup C tp name, s)
  descrSet := fun tp _ => match tp with
    | .desc n l => some fun _ v x => thn (say s!"{if x.isSome then "__set__" else "__delete__"} desc{n}{l} {shows v} {val? x}") fun _ => thn (act (dataAct C n l) "descr") fun _ => ret ()
    | _ => .none
  inlineValues := fun tp _ => (ob C tp).place = .inline
  managedDict := fun tp _ => (ob C tp).place = .inline || (ob C tp).place = .managed
  storeInline := fun v name x s => match v with | .o n => inlineGo (codes "'" ++ codes (cut 100 (tpName C (.k n))) ++ codes "' object has no attribute '" ++ key name ++ codes "'") n name x s | _ => (.ok (), s)
  managedPtr := fun v _ => match v with | .o n => 1000 * n + 997 | _ => 0
  dictPtrSet := fun _ v p name x s => match v with
    | .o n => if p = (if (ob C v).place = .managed then 1000 * (n : Int) + 997 else 1000 * n + 16) then dictGo (s.of.getD n 0) name x s else raise "pointer" [] s
    | _ => (.ok (), s)
  dictDel := fun d name => match d with | .d n => dictGo n name .none | _ => ret ()
  dictSet := fun d name x => match d with | .d n => dictGo n name (some x) | _ => ret ()
  setDict := fun v x => match x with
    | .d k => if (ob C v).place = .nowhere then raise "AttributeError" (codes "This object has no __dict__") else fun s => match v with | .o n => (.ok (), { s with of := s.of.set n k, own := n :: s.own }) | _ => (.ok (), s)
    | x => raise "TypeError" (codes s!"__dict__ must be set to a dictionary, not a '{cut 200 (tpName C (typeOf x))}'")
  addr := fun v => match v with | .o n => 1000 * n | _ => 4096
  size := fun _ s => s.q.size
  dictOffset := fun tp s => if tp = .tq then s.q.dictOff else if (ob C tp).place = .computed then 16 else 0
  basicSize := fun _ s => s.q.basic
  itemSize := fun _ s => s.q.item
  weakOffset := fun _ s => s.q.weakOff
  isType := fun _ s => s.q.isType
  staticBuiltin := fun _ s => s.q.static
  staticWeak := fun _ _ => 7
/-- _PyObject_GenericGetAttrWithDict() without a dict; no class of the case has `__get__`. -/
def genericGet (v name : V) : M V := fun s =>
  let own := match v with | .o n => at_ (s.dicts.getD (s.of.getD n 0) []) (key name) | _ => .none
  match own, lookup C (typeOf v) name with
  | some r, _ => (.ok r, s)
  | .none, some r => (.ok r, s)
  | .none, .none => runM (missing_ (w0 C hook) (typeOf v) v name (codes "'")) s
def noStr {α} (name : V) : M α := raise "TypeError" (codes s!"attribute name must be string, not '{cut 200 (tpName C (typeOf name))}'")
def w1 : World V X St := { w0 C hook with
  genericGet := fun v name _ _ => match name with | .s _ | .ss _ => genericGet C hook v name | _ => noStr C name
  getattro := fun tp _ => match (ob C tp).raw, (ob C tp).get with
    | .cstr, _ | .nothing, _ => .none
    | _, .none => some (genericGet C hook)
    | _, some a => some fun v name => thn (say s!"__getattribute__ {shows v} {shows name}") fun _ => act a "__getattribute__"
  setattro := fun tp _ => match (ob C tp).raw, (ob C tp).set with
    | .cstr, _ | .nothing, _ | .readonly, _ => .none
    | _, .none => some fun v name x => runM (fns.genericSet (w0 C hook) v name x)
    | _, some a => some fun v name x => thn (say s!"{if x.isSome then "__setattr__" else "__delattr__"} {shows v} {shows name} {val? x}") fun _ => thn (act a "__setattr__") fun _ => ret () }
/-- PyObject_GetAttr() is the function for stack references; PyObject_GetOptionalAttr() drops an AttributeError before it gets a name. -/
def world : World V X St := { w1 C hook with
  getAttr := fun v name => runM (fns.getStackRef (w1 C hook) v name)
  optAttr := fun v name s =>
    let r := match name with
      | .s _ | .ss _ => if typeOf v = V.ty "type" then (w0 C hook).typeStackref v name s else match (w1 C hook).getattro (typeOf v) s with
        | some f => f v name s
        | .none => match (w0 C hook).getattr (typeOf v) s with
          | some f => thn (encode name) (f v) s
          | .none => raise "AttributeError" [] s
      | _ => noStr C name s
    match r with
    | (.ok r, s) => (.ok (some r), s)
    | (.error e, s) => if isAE s e then (.ok .none, s) else (.error e, s) }
end
end PyLean.CoreLibs.Oat.Real
