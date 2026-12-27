import PyLean.DiffCore
import PyLean.TextLibs.HtmlDiff
import PyLean.TextLibs.ReApi
import PyLean.TextLibs.Pp.StrP
import PyLean.TextLibs.Pp.SafeRepr
import PyLean.TextLibs.Pp.EvalRead
import PyLean.TextLibs.Pp.Call

/-!
`pp.*` difftest cases, see difftest/textlibs_pprint.py. Every operation on an object and every other method of the printer writes a line to a log and
takes what it does from a tape: an exception, a value, and new values for attributes of the printer.
-/

namespace PyLean.TextLibs.Pp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Html (nats decRaise)

inductive V where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (t : T)
  | dict
  | obj (n : Nat)
  | tup (l : List V)
  deriving Inhabited

structure D where
  tape : List Json := []
  log : List Json := []
abbrev DM := M D V

partial def vJ : V → Json
  | .none => Json.null | .bool b => toJson b | .int n => toJson n | .str t => toJson [toJson "s", toJson t] | .dict => "dict" | .obj n => toJson [toJson "o", toJson n]
  | .tup l => toJson [toJson "t", toJson (l.map vJ)]
def J (t : T) : Json := toJson t
def decV (j : Json) : V := match j with
  | .null => .none
  | .bool b => .bool b
  | .num _ => .int (j.getInt?.toOption.getD 0)
  | _ => match j.getArr? with
    | .ok a => .obj ((a.getD 1 (toJson 0)).getNat?.toOption.getD 0)
    | _ => .none

def fld (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def jI (j : Json) : Int := j.getInt?.toOption.getD 0
def jN (j : Json) : Nat := j.getNat?.toOption.getD 0
def jB (j : Json) : Bool := j.getBool?.toOption.getD false
def jT (j : Json) : T := (nats j).toOption.getD []

/-- The attributes that a case or a tape sets. -/
def setP (s : PS D V) (j : Json) : PS D V :=
  let s := match j.getObjVal? "width" with | .ok x => { s with width := jI x } | _ => s
  let s := match j.getObjVal? "indent" with | .ok x => { s with indentPer := jI x } | _ => s
  let s := match j.getObjVal? "pending" with | .ok x => { s with pending := jI x } | _ => s
  let s := match j.getObjVal? "expand" with | .ok x => { s with expand := jB x } | _ => s
  let s := match j.getObjVal? "compact" with | .ok x => { s with compact := jB x } | _ => s
  let s := match j.getObjVal? "readable" with | .ok x => { s with readable := jB x } | _ => s
  let s := match j.getObjVal? "depth" with | .ok x => { s with depth := decV x } | _ => s
  match j.getObjVal? "stream" with | .ok x => { s with stream := decV x } | _ => s

/-- An operation: its line in the log, and what the tape says. -/
def opX (line : List Json) : DM Json := fun s =>
  let s := { s with u := { s.u with log := s.u.log ++ [toJson line] } }
  match s.u.tape with
  | [] => (.ok (Json.mkObj []), s)
  | j :: r =>
    let s := setP { s with u := { s.u with tape := r } } (fld j "set")
    match j.getObjVal? "raise" with
    | .ok e => (match decRaise e with | .ok e => .error e | .error m => .error (.named "decode" m), s)
    | _ => (.ok j, s)

def O (n : String) (a : List V) : DM V := do let j ← opX (toJson n :: a.map vJ); return .obj (jN (fld j "o"))
def B (n : String) (a : List V) : DM Bool := do let j ← opX (toJson n :: a.map vJ); return jB (fld j "b")
def I (n : String) (a : List V) : DM Int := do let j ← opX (toJson n :: a.map vJ); return jI (fld j "i")
def X (n : String) (a : List V) : DM T := do let j ← opX (toJson n :: a.map vJ); return jT (fld j "t")
def N (n : String) (a : List V) : DM Unit := do let _ ← opX (toJson n :: a.map vJ); return ()

def idOf : V → Int | .obj n => 1000 + n | _ => 0
/-- The printer that the table gives. -/
def printer (o st : V) (a b : Int) (c : V) (l : Int) : DM Unit := N "printer" [o, st, .int a, .int b, c, .int l]

def dW : World D V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  isNone := fun v => match v with | .none => true | _ => false
  id := idOf
  truth := fun v => match v with | .none => pure false | .bool b => pure b | .int n => pure (n != 0) | .str t => pure (!t.isEmpty) | .dict => pure false | .tup l => pure (!l.isEmpty) | v => B "bool" [v]
  toInt := fun v => match v with | .int n => pure n | .bool b => pure (if b then 1 else 0) | .none => raise (.typeError "int() argument must be a string, a bytes-like object or a real number, not 'NoneType'") | v => I "int" [v]
  leZero := fun v => match v with | .int n => pure (n ≤ 0) | .bool b => pure (!b) | v => B "le0" [v]
  len := fun v => match v with | .str t => pure t.length | v => do let n ← I "len" [v]; return n
  lt := fun a b => O "lt" [a, b]
  typeStr := fun v => X "typestr" [v]
  typeName := fun v => X "typename" [v]
  data := fun v => O "data" [v]
  item := fun v n => O "item" [v, .int n]
  stdout := O "stdout" []
  newText := O "StringIO" []
  getvalue := fun v => O "getvalue" [v]
  write := fun st v => match st with | .none => raise (.named "AttributeError" "'NoneType' object has no attribute 'write'") | st => N "write" [st, v]
  newDict := pure .dict
  has := fun c k => match c with | .dict => pure false | c => B "has" [c, .int k]
  copy := fun c => O "copy" [c]
  add := fun c k => N "add" [c, .int k]
  del := fun c k => N "del" [c, .int k]
  dispatch := fun v => do return if (← B "dispatch" [v]) then some printer else none
  isDataclass := fun v => B "is_dataclass" [v]
  isType := fun v => B "istype" [v]
  paramsRepr := fun v => B "params" [v]
  hasWrapped := fun v => B "haswrapped" [v]
  isGenerated := fun v => B "generated" [v]
  isTypeError := fun e => match e with | .typeError _ => true | _ => false

def tri (j : Json) : V × V × V := let l := ((fld j "r").getArr?.toOption.getD #[]).toList.map decV; (l.getD 0 (.obj 0), l.getD 1 (.bool true), l.getD 2 (.bool false))
def dS : Meths D V where
  safeRepr := fun o c m l => do return tri (← opX [toJson "_safe_repr", vJ o, vJ c, vJ m, toJson l])
  format := fun o c m l => do return tri (← opX [toJson "format", vJ o, vJ c, vJ m, toJson l])
  repr := fun o c l => O "_repr" [o, c, .int l]
  format_ := fun o st a b c l => N "_format" [o, st, .int a, .int b, c, .int l]
  dataclass := fun o st a b c l => N "_pprint_dataclass" [o, st, .int a, .int b, c, .int l]
def argsL (a : Args V) : List V := [a.indent, a.width, a.depth, a.stream, a.compact, a.expand, a.sort, a.underscore]
def dF : Front D V where
  make := fun a => O "PrettyPrinter" (argsL a)
  pprint := fun p o => N "pprint" [p, o]
  pformat := fun p o => O "pformat" [p, o]
  safeRepr := fun p o c m l => do return tri (← opX [toJson "_safe_repr", vJ p, vJ o, vJ c, vJ m, toJson l])
  call := fun a k => do let _ ← opX [toJson "pprint", toJson (a.map vJ), toJson (k.map fun p => toJson [J p.1, vJ p.2])]; return ()

def outJ {α : Type} (enc : α → Json) (r : Out PyExc (PS D V) α) : Json :=
  let s := r.2
  toJson [match r.1 with | .ok a => enc a | .error e => toJson [e.className, e.message], toJson s.u.log,
    toJson [vJ s.depth, toJson s.indentPer, toJson s.width, vJ s.stream, toJson s.compact, toJson s.expand, vJ s.sort, vJ s.underscore, toJson s.pending,
      toJson s.readable, toJson s.recursive]]

def dW2 : World2 D V := { dW with
  clsName := fun v => X "clsname" [v]
  attr := fun n v => do let j ← opX [toJson n, vJ v]; return if n == "maxlen" && jB (fld j "none") then .none else .obj (jN (fld j "o"))
  meth := fun n v => O n [v]
  dictItems := fun v => O "dictitems" [v]
  reprO := fun v => O "repr" [v]
  sorted := fun b v => O "sorted" [.bool b, v]
  toList := fun v => O "list" [v]
  toBytes := fun v => O "bytes" [v]
  tuple := .tup
  iter := fun v => O "iter" [v]
  next := fun v => do let j ← opX [toJson "next", vJ v]; return match j.getObjVal? "o" with | .ok n => if jB (fld j "stop") then none else some (.obj (jN n)) | _ => none
  unpack := fun v => do let j ← opX [toJson "unpack", vJ v]; return (.obj (jN (fld j "o")), .obj (jN (fld j "o2")))
  isNamespace := fun v => B "isns" [v]
  isSet := fun v => B "isset" [v]
  isItemsView := fun v => B "isitems" [v]
  fields := fun v => O "fields" [v]
  text := fun v => X "text" [v]
  wrap := fun v a b => O "wrap" [v, .int a, .int b] }
def posL (p : Pos V) : List V := [p.st, .int p.indent, .int p.allowance, p.ctx, .int p.level]
def dS2 : Meths2 D V where
  repr := fun o c l => O "_repr" [o, c, .int l]
  format_ := fun o p => N "_format" (o :: posL p)
  formatItems := fun o p => N "_format_items" (o :: posL p)
  dictItems := fun o p => N "_format_dict_items" (o :: posL p)
  nsItems := fun o p => N "_format_namespace_items" (o :: posL p)
  formatChild := fun o p n => N "_format_child" (o :: posL p ++ [.int n])
  pprintDict := fun o p => N "_pprint_dict" (o :: posL p)
  pprintBytes := fun o p => N "_pprint_bytes" (o :: posL p)
  blockStart := fun t i => X "_format_block_start" [.str t, .int i]
  blockEnd := fun t i => X "_format_block_end" [.str t, .int i]
  childIndent := fun a b => I "_child_indent" [.int a, .int b]
  padding := fun st => N "_write_indent_padding" [st]

/-- The printers. -/
def printers (n : Nat) : String → Option (V → Pos V → DM Unit)
  | "_pprint_dataclass" => dataclassP dW2 dS2 | "_pprint_dict" => dictP dW2 dS2 | "_pprint_frozendict" => frozendictP dW2 dS2
  | "_pprint_ordered_dict" => orderedP dW2 dS2 | "_pprint_dict_view" => viewP dW2 dS2 | "_pprint_mapping_abc_view" => abcViewP dW2 dS2
  | "_pprint_list" => listP dW2 dS2 | "_pprint_tuple" => tupleP dW2 dS2 | "_pprint_set" => setP' dW2 dS2 | "_pprint_bytes" => bytesP dW2 dS2 n
  | "_pprint_bytearray" => bytearrayP dW2 dS2 | "_pprint_mappingproxy" => proxyP dW2 dS2 | "_pprint_simplenamespace" => namespaceP dW2 dS2
  | "_format_dict_items" => dictItemsP dW2 dS2 n | "_format_namespace_items" => nsItemsP dW2 dS2 n | "_format_items" => formatItemsP dW2 dS2 n
  | "_pprint_default_dict" => defaultP dW2 dS2 | "_pprint_counter" => counterP dW2 dS2 | "_pprint_chain_map" => chainP dW2 dS2 n
  | "_pprint_deque" => dequeP dW2 dS2 | "_pprint_template" => templateP dW2 dS2 | "_pprint_interpolation" => interpolationP dW2 dS2
  | _ => none

def kindOf (j : Json) : Kind := match (fld j "kind").getStr?.toOption.getD "" with
  | "scalar" => .scalar | "int" => .int | "dict" => .dict | "frozendict" => .frozendict | "list" => .list | "tuple" => .tuple
  | "view" => .view (jB (fld j "items")) (jB (fld j "mapping")) | _ => .other
/-- `sep.join`: TypeError at the first that is no text. -/
def joinV : Nat → List V → DM T
  | _, [] => return []
  | i, .str t :: r => do let u ← joinV (i + 1) r; return if r.isEmpty then t else t ++ cs ", " ++ u
  | i, _ :: _ => raise (.typeError s!"sequence item {i}: expected str instance, Obj found")
def dW3 (k : Kind) : World3 D V := { dW2 with
  text := fun v => match v with | .str t => pure t | v => X "text" [v]
  kind := fun _ => k
  grouped := fun v => X "grouped" [v]
  geLevel := fun l m => B "ge" [.int l, m]
  join := joinV 0
  hasMapping := fun v => B "hasmapping" [v]
  notAngle := fun v => do return .bool (!(← B "startswith" [v])) }
def triJ (x : V × V × V) : Json := toJson [vJ x.1, vJ x.2.1, vJ x.2.2]
def decT (j : Json) : V := match j.getObjVal? "s" with | .ok t => .str (jT t) | _ => decV j
def dfmt (o c m : V) (l : Int) : DM (V × V × V) := do
  let j ← opX [toJson "format", vJ o, vJ c, vJ m, toJson l]
  let l := ((fld j "r").getArr?.toOption.getD #[]).toList
  return ((l[0]?.map decT).getD (.str [120]), (l[1]?.map decV).getD (.bool true), (l[2]?.map decV).getD (.bool false))

open Ev (Atom Val evalText)
instance : Inhabited Val := ⟨.atom .none⟩
/-- A plain value: `{"a": "None"}`, `{"a": "True"}`, `{"i": "12"}`, `{"s": text}`, `{"l": [...]}`, `{"t": [...]}`, `{"d": [[k, v], ...]}` -/
partial def valOf (j : Json) : Val :=
  let arr (k : String) : Option (List Json) := (fld j k).getArr?.toOption.map (·.toList)
  match arr "l", arr "t", arr "d" with
  | some l, _, _ => .list (l.map valOf)
  | _, some l, _ => .tup (l.map valOf)
  | _, _, some l => .dict (l.map fun p => match p.getArr? with | .ok a => (valOf (a.getD 0 .null), valOf (a.getD 1 .null)) | _ => (.atom .none, .atom .none))
  | _, _, _ => (match j.getObjVal? "s" with
    | .ok t => .str (jT t)
    | _ => match (fld j "i").getStr?.toOption.bind (·.toInt?) with
      | some z => .atom (.int z)
      | none => .atom (match (fld j "a").getStr? with | .ok "True" => .true | .ok "False" => .false | _ => .none))
partial def valJ : Val → Json
  | .atom (.int z) => Json.mkObj [("i", toString z)]
  | .atom a => Json.mkObj [("a", toJson (match a with | .true => "True" | .false => "False" | _ => "None"))]
  | .str t => Json.mkObj [("s", J t)]
  | .list l => Json.mkObj [("l", toJson (l.map valJ))]
  | .tup l => Json.mkObj [("t", toJson (l.map valJ))]
  | .dict l => Json.mkObj [("d", toJson (l.map fun p => [valJ p.1, valJ p.2]))]
def plainJ (j : Json) : Json :=
  let s : PS Heap Obj := PS.mk .none (jI (fld j "indent")) (jI (fld j "width")) .none (jB (fld j "compact")) (jB (fld j "expand")) (.flag false) (.flag false) 0 true false {}
  match (hPformat UnicodeObj.unicodeRepr id 60 (valOf (fld j "v")) s).1 with
  | .ok (.text t) => toJson [toJson t, match evalText t with | some v => valJ v | none => .null]
  | .ok _ => "other"
  | .error e => toJson e.className

def run (fn : String) (j : Json) : Except String Json := do
  if fn == "pp.wrap" then
    return ok (toJson ((wrapBytes Re.bytesRepr (← nats (fld j "o")) (jI (fld j "width")) (jI (fld j "allowance"))).map fun p => J (Re.bytesRepr p)))
  let s0 : PS D V := { depth := .none, stream := .obj 90, sort := .obj 91, underscore := .obj 92, u := { tape := ((fld j "tape").getArr?.toOption.getD #[]).toList } }
  let s := setP s0 (fld j "state")
  let l := ((fld j "args").getArr?.toOption.getD #[]).toList.map decV
  let v (n : Nat) : V := l.getD n .none
  let i (k : String) : Int := jI (fld j k)
  let a : Args V := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩
  let oV (m : DM V) := ok (outJ vJ (m s))
  let oU (m : DM Unit) := ok (outJ (fun _ => Json.null) (m s))
  let oT (m : DM T) := ok (outJ J (m s))
  let kw : List (T × V) := ((fld j "kw").getArr?.toOption.getD #[]).toList.map fun p => match p.getArr? with | .ok a => (jT (a.getD 0 .null), decV (a.getD 1 .null)) | _ => ([], .none)
  match (fn.drop 3).toString with
  | "eval" =>
    let t := jT (fld j "text")
    return ok (match evalText t, fld j "expect" with
      | none, .null => toJson true
      | none, _ => toJson (!jB (fld j "sure"))
      | some v, e => toJson (valJ v == e))
  | "c.pprint" => return oU (pprintCall dW dF l kw)
  | "c.pformat" => return oV (pformatCall dW dF l kw)
  | "c.pp" => return oU (ppCall dW dF l kw)
  | "c.init" => return oU (initCall dW l kw)
  | "key" =>
    let k0 : Keys (PS D V) V := { slot := fun _ => none, next := 0, rest := s }
    let m : KM D V (List V × V) := do
      let a ← newKey (v 0)
      let b ← newKey (v 1)
      if jB (fld j "again") then keyInit a (v 2)
      let r ← keyLt dW a b
      return ([← readObj a, ← readObj b], r)
    let r := m k0
    return ok (outJ (fun p => toJson [toJson (p.1.map vJ), vJ p.2]) (r.1, r.2.rest))
  | "keytuple" =>
    let m : KM D V (List V) := do
      let (a, b) ← keyTuple dW (v 0)
      return [← readObj a, ← readObj b]
    let r := m { slot := fun _ => none, next := 0, rest := s }
    return ok (outJ (fun p => toJson (p.map vJ)) (r.1, r.2.rest))
  | "lt" => return oV (safeLt dW (v 0) (v 1))
  | "tuple" => return ok (outJ (fun p => toJson [vJ p.1, vJ p.2]) (safeTuple dW (v 0) s))
  | "recursion" => return oV (recursion dW (v 0))
  | "init" => return oU (initB dW a)
  | "pprint" => return oU (pprintB dW dS (v 0))
  | "pformat" => return oV (pformatB dW dS (v 0))
  | "isrecursive" => return oV (isrecursiveB dW dS (v 0))
  | "isreadable" => return oV (isreadableB dW dS (v 0))
  | "format" => return ok (outJ (fun p => toJson [vJ p.1, vJ p.2.1, vJ p.2.2]) (formatB dS (v 0) (v 1) (v 2) (i "level") s))
  | "repr" => return oV (reprB dW dS (v 0) (v 1) (i "level"))
  | "_format" => return oU (formatMB dW dS (v 0) (v 1) (i "indent") (i "allowance") (v 2) (i "level"))
  | "start" => return oT (blockStart (nats (fld j "t") |>.toOption.getD []) (i "indent"))
  | "end" => return oT (blockEnd (nats (fld j "t") |>.toOption.getD []) (i "indent"))
  | "childindent" => return ok (outJ (fun n : Int => toJson n) (childIndent (i "indent") (i "prefix") s))
  | "child" => return oU (formatChild dS (v 0) (v 1) (i "indent") (i "allowance") (v 2) (i "level") (i "prefix"))
  | "padding" => return oU (writePadding dW (v 0))
  | "user_dict" | "user_list" | "user_string" => return oU (userB dW dS (v 0) (v 1) (i "indent") (i "allowance") (v 2) (i "level"))
  | "str" => return oU (strP dW2 dS2 UnicodeObj.unicodeRepr (jT (fld j "text")) ⟨v 1, i "indent", i "allowance", v 2, i "level"⟩)
  | "plain" => return ok (plainJ j)
  | "safe" => return ok (outJ triJ (safeReprB (dW3 (kindOf j)) dfmt (s.u.tape.length + 5) (v 0) (v 1) (v 2) (i "level") s))
  | "m.pprint" => return oU (pprintF dF (v 0) a)
  | "m.pformat" => return oV (pformatF dW dF (v 0) a)
  | "m.pp" => return oU (ppF dF (v 0) [v 1, v 2] (v 3) [(cs "compact", v 4)])
  | "m.saferepr" => return oV (safereprF dW dF (v 0))
  | "m.isreadable" => return oV (isreadableF dW dF (v 0))
  | "m.isrecursive" => return oV (isrecursiveF dW dF (v 0))
  | f => match printers (s.u.tape.length + 5) f with
    | some m => return oU (m (v 0) ⟨v 1, i "indent", i "allowance", v 2, i "level"⟩)
    | none => throw s!"unknown fn {fn}"
where ok (j : Json) : Json := Json.mkObj [("ok", j)]

end PyLean.TextLibs.Pp
