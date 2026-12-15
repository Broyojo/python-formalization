import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CodecsPyModel
import PyLean.UnicodeObj.CodecsPyStreamDiff
import PyLean.UnicodeObj.CodecsPyReadDiff

/-! Difftest handler for the `Lib/codecs.py` base classes and helpers (`fn` names start with
`codecspy_`). The hooks implement the objects of `difftest/unicodeobj_diff.py`'s codecspy
section: `CpUO` objects driven by their spec, their `CpIt` iterators, `True`/`False`, exact
tuples. -/

namespace PyLean.UnicodeObj.CodecsPyDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.Codecs
  PyLean.UnicodeObj.CodecsPy

/-- The world of a case: live iterators (id, items left, the message they end with), the next
iterator id, the log of coder calls, the callback count. -/
structure DS where
  its : List (Nat × List Val × Option String) := []
  nid : Nat := 1000
  log : Array Json := #[]
  n : Nat := 0
  /-- The number of `__eq__` calls each `CpUO` (by id) has answered. -/
  eqc : List (Nat × Nat) := []

partial def decV (j : Json) : Except String Val := do
  match ← getStr j "t" with
  | "none" => return .none
  | "true" => return vTrue
  | "false" => return vFalse
  | "int" => return .int (← getInt j "v")
  | "str" => return .str (← getSeq j "v")
  | "bytes" => return .bytes (← getSeq j "v")
  | "ba" => return .bytearray (← getSeq j "v")
  | "tuple" => return .tuple 0 (← (← (← field j "v").getArr?).toList.mapM decV) true
  | "obj" => return .obj (← getNat j "id") "CpUO"
  | "dict" => return .obj 99 "CpDictLike"
  | t => throw s!"bad val {t}"

partial def encV : Val → Json
  | .none => Json.mkObj [("t", "none")]
  | .int n => Json.mkObj [("t", "int"), ("v", toJson n)]
  | .str s => Json.mkObj [("t", "str"), ("v", toJson s)]
  | .bytes b => Json.mkObj [("t", "bytes"), ("v", toJson b)]
  | .bytearray b => Json.mkObj [("t", "ba"), ("v", toJson b)]
  | .tuple _ items true => Json.mkObj [("t", "tuple"), ("v", Json.arr (items.map encV).toArray)]
  | .tuple _ items false => Json.mkObj [("t", "tsub"), ("v", Json.arr (items.map encV).toArray)]
  | .obj 1 "bool" => Json.mkObj [("t", "true")]
  | .obj 0 "bool" => Json.mkObj [("t", "false")]
  | .obj id "CpUO" => Json.mkObj [("t", "obj"), ("id", toJson id)]
  | .obj _ tp => Json.mkObj [("t", "other"), ("tp", toJson tp)]

partial def valEq : Val → Val → Bool
  | .none, .none => true
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .bytes a, .bytes b => a == b
  | .bytearray a, .bytearray b => a == b
  | .tuple _ a _, .tuple _ b _ => a.length == b.length && (a.zip b).all fun p => valEq p.1 p.2
  | .obj i _, .obj j _ => i == j
  | _, _ => false

def isBool : Val → Option Bool
  | .obj 1 "bool" => some true
  | .obj 0 "bool" => some false
  | _ => none

def isUO : Val → Bool
  | .obj _ "CpUO" => true
  | _ => false

/-- Python's `+` on the values a case can produce. -/
def pyAdd (spec : Val → String → PyS DS Val) (a b : Val) : PyS DS Val :=
  if isUO a then spec a "add" else if isUO b then spec b "radd" else
  let num : Val → Option Int := fun v => match v, isBool v with
    | .int n, _ => some n
    | _, some true => some 1
    | _, some false => some 0
    | _, _ => none
  match num a, num b with
  | some x, some y => PyS.pure' (.int (x + y))
  | _, _ =>
  match a, b with
  | .str x, .str y => PyS.pure' (.str (x ++ y))
  | .str _, _ => PyS.raise' (.typeError s!"can only concatenate str (not \"{b.tpName}\") to str")
  | .bytes x, .bytes y | .bytes x, .bytearray y => PyS.pure' (.bytes (x ++ y))
  | .bytearray x, .bytes y | .bytearray x, .bytearray y => PyS.pure' (.bytearray (x ++ y))
  | .bytes _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytes")
  | .bytearray _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytearray")
  | .tuple _ x true, .tuple _ y true => PyS.pure' (.tuple 0 (x ++ y) true)
  | .tuple _ _ true, _ => PyS.raise' (.typeError s!"can only concatenate tuple (not \"{b.tpName}\") to tuple")
  | _, _ => PyS.raise' (.typeError s!"unsupported operand type(s) for +: '{a.tpName}' and '{b.tpName}'")

/-- The case's world: the object specs and what the extra objects (a `CpDictLike`, a coder, a
tuple subclass's own iterator) do. -/
structure Env where
  objs : Array Json
  dictItems : List Val := []
  /-- CPython's hashes of the case's `str`/`bytes`/`tuple`/`None` values, measured by the
  generator in the same process. -/
  hashes : List (Val × Int) := []
  ownIter : Bool := false
  ownIterSpec : Json := Json.null
  coderOuts : Array Json := #[]
  failFactory : Bool := false

def Env.spec (E : Env) (v : Val) : Option Json :=
  match v with
  | .obj id "CpUO" => E.objs[id - 100]?
  | _ => none

def act (E : Env) (v : Val) (key : String) : PyS DS Val := fun s =>
  match E.spec v with
  | none => (s, .error (.named "HarnessError" s!"no spec {key}"))
  | some sp =>
    match sp.getObjVal? key with
    | .error _ => (s, .error (.named "HarnessError" s!"no key {key}"))
    | .ok r =>
      match r.getObjValAs? String "raise" with
      | .ok m => (s, .error (.valueError m))
      | .error _ =>
        match (do decV (← r.getObjVal? "v")) with
        | .ok x => (s, .ok x)
        | .error e => (s, .error (.named "HarnessError" e))

def newIter (spec : Json) : PyS DS Val := fun s =>
  match spec.getObjValAs? String "raise" with
  | .ok m => (s, .error (.valueError m))
  | .error _ =>
    let items := match (do (← (← spec.getObjVal? "items").getArr?).toList.mapM decV) with
      | .ok l => l
      | .error _ => []
    let fin := (spec.getObjValAs? String "end").toOption
    ({ s with its := (s.nid, items, fin) :: s.its, nid := s.nid + 1 }, .ok (.obj s.nid "CpIt"))

def logCode (E : Env) (args : List Val) : PyS DS Val := fun s =>
  let k := (s.log.toList.filter fun e => match e.getArrVal? 0 with
    | .ok (.str "code") => true
    | _ => false).length
  let s := { s with log := s.log.push (Json.arr #[toJson "code", Json.arr (args.map encV).toArray]) }
  match E.coderOuts[k]? with
  | none => (s, .error (.valueError "out"))
  | some o =>
    match o.getObjValAs? String "raise" with
    | .ok m => (s, .error (.valueError m))
    | .error _ =>
      match (do decV (← o.getObjVal? "v")) with
      | .ok x => (s, .ok x)
      | .error e => (s, .error (.named "HarnessError" e))

def hooks (E : Env) : Hooks DS where
  add := pyAdd (act E)
  index v := fun s =>
    match isBool v with
    | some b => (s, .ok (if b then 1 else 0))
    | none =>
      if isUO v then
        match act E v "index" s with
        | (s', .ok (.int n)) => (s', .ok n)
        | (s', .ok _) => (s', .error (.named "HarnessError" "index"))
        | (s', .error e) => (s', .error e)
      else (s, .error (.typeError sliceIdxMsg))
  truth v := fun s =>
    match isBool v with
    | some b => (s, .ok b)
    | none =>
      if isUO v then
        match act E v "bool" s with
        | (s', .ok x) => (s', .ok (isBool x == some true))
        | (s', .error e) => (s', .error e)
      else (s, .ok true)
  str v := fun s =>
    match isBool v with
    | some b => (s, .ok (lit (if b then "True" else "False")))
    | none =>
      match act E v "str" s with
      | (s', .ok (.str x)) => (s', .ok x)
      | (s', .ok _) => (s', .error (.named "HarnessError" "str"))
      | (s', .error e) => (s', .error e)
  slice v start := fun s =>
    if isUO v then act E v "getitem" s else
    match v with
    | .tuple _ items true =>
      let idx : PyS DS (Option Int) := fun s =>
        match start, isBool start with
        | .none, _ => (s, .ok none)
        | .int n, _ => (s, .ok (some n))
        | _, some b => (s, .ok (some (if b then 1 else 0)))
        | _, none =>
          if isUO start then
            match act E start "index" s with
            | (s', .ok (.int n)) => (s', .ok (some n))
            | (s', .ok _) => (s', .error (.named "HarnessError" "index"))
            | (s', .error e) => (s', .error e)
          else (s, .error (.typeError sliceIdxMsg))
      match idx s with
      | (s', .ok i) => (s', .ok (.tuple 0 (items.drop (startOf i items.length)) true))
      | (s', .error e) => (s', .error e)
    | _ => (s, .error (.typeError s!"'{v.tpName}' object is not subscriptable"))
  item0 v := fun s =>
    if isUO v then act E v "getitem" s
    else (s, .error (.typeError s!"'{v.tpName}' object is not subscriptable"))
  iter v := fun s =>
    match v with
    | .obj id "CpIt" => (s, .ok (.obj id "CpIt"))
    | .tuple _ _ false => newIter E.ownIterSpec s
    | _ =>
      match E.spec v with
      | some sp => newIter (sp.getObjValD "iter") s
      | none => (s, .error (.typeError s!"'{v.tpName}' object is not iterable"))
  ownIter _ := E.ownIter
  noIter v := isBool v |>.isSome
  next it := fun s =>
    match it with
    | .obj id "CpIt" =>
      match s.its.lookup id with
      | some (x :: xs, fin) =>
        ({ s with its := s.its.map fun e => if e.1 == id then (id, xs, fin) else e }, .ok (some x))
      | some ([], some m) => (s, .error (.valueError m))
      | _ => (s, .ok none)
    | _ => (s, .error (.named "HarnessError" "next"))
  method v name args := fun s =>
    match v, name with
    | .obj 99 _, "items" => (s, .ok (.tuple 0 E.dictItems true))
    | .obj _ "CpUO", "items" => act E v "items" s
    | .obj 50 "Coder", _ => logCode E args s
    | _, _ => (s, .error (.named "AttributeError" s!"'{v.tpName}' object has no attribute '{name}'"))
  call _ args kwargs := fun s =>
    if E.failFactory then (s, .error (.valueError "factory")) else
    let e := Json.arr #[toJson "init", Json.arr (args.map encV).toArray,
      Json.arr (kwargs.map fun (k, v) => Json.arr #[toJson k, encV v]).toArray]
    ({ s with log := s.log.push e }, .ok (.obj 50 "Coder"))

/-- The hooks with `self`'s dictionary around the world. -/
def liftHooks (H : Hooks DS) : Hooks (St DS) where
  add a b := fun s => let (w, r) := H.add a b s.2; ((s.1, w), r)
  index v := fun s => let (w, r) := H.index v s.2; ((s.1, w), r)
  truth v := fun s => let (w, r) := H.truth v s.2; ((s.1, w), r)
  str v := fun s => let (w, r) := H.str v s.2; ((s.1, w), r)
  slice v a := fun s => let (w, r) := H.slice v a s.2; ((s.1, w), r)
  item0 v := fun s => let (w, r) := H.item0 v s.2; ((s.1, w), r)
  iter v := fun s => let (w, r) := H.iter v s.2; ((s.1, w), r)
  ownIter := H.ownIter
  noIter := H.noIter
  next v := fun s => let (w, r) := H.next v s.2; ((s.1, w), r)
  method v n a := fun s => let (w, r) := H.method v n a s.2; ((s.1, w), r)
  call f a k := fun s => let (w, r) := H.call f a k s.2; ((s.1, w), r)

def encDict (d : Dict) : Json := Json.arr (d.map fun (k, v) => Json.arr #[toJson k, encV v]).toArray

def encRes {α : Type} (f : α → Json) : Py α → Json
  | .ok v => Json.mkObj [("ok", f v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def getArrJ (j : Json) (k : String) : Except String (List Json) := do
  return (← (← field j k).getArr?).toList

/-- A data descriptor whose `__set__` logs the value. -/
def logSet : Val → Val → PyS (St DS) Unit := fun _ v s =>
  ((s.1, { s.2 with log := s.2.log.push (Json.arr #[toJson "set", encV v]) }), .ok ())

/-- A data descriptor whose `__set__` logs a snapshot of `vars(obj)` and raises. -/
def snapRaise : Val → Val → PyS (St DS) Unit := fun _ _ s =>
  ((s.1, { s.2 with log := s.2.log.push (Json.arr #[toJson "snap", encDict s.1]) }), .error (.valueError "descr"))

/-- A `__setattr__` that logs, and raises on `decode` when `failOn` says so. -/
def logSetattr (raiseDecode : Bool) : Val → String → Val → PyS (St DS) Unit := fun _ n v s =>
  let s := (s.1, { s.2 with log := s.2.log.push (Json.arr #[toJson n, encV v]) })
  (s, if raiseDecode && n == "decode" then .error (.valueError "sa") else .ok ())

/-- The classes of `cp_set_classes` (difftest/unicodeobj_diff.py). -/
def setKind (k : String) : Option (TypeFacts × SetFacts DS) :=
  let tupB : List (String × NewSlot) := [("tuple", .tupleNew), ("object", .other)]
  let slotted (n : String) : TypeFacts := ⟨n, true, (n, .tupleNew) :: tupB, false, false⟩
  let ciSub (n : String) : TypeFacts := ⟨n, true, (n, .slotTpNew) :: ("CodecInfo", .slotTpNew) :: tupB, false, true⟩
  let seven := ["name", "encode", "decode", "incrementalencoder", "incrementaldecoder", "streamwriter", "streamreader"]
  match k with
  | "ro" => some (slotted "RO", ⟨none, fun n => if n == "name" then .plain else .absent⟩)
  | "roi" => some (slotted "ROI", ⟨none, fun n => if n == "name" then .plain else .absent⟩)
  | "data" => some (slotted "TD", ⟨none, fun n => if n == "name" then .data logSet else .absent⟩)
  | "alldata" => some (⟨"AllData", true, ("AllData", .tupleNew) :: ("E", .tupleNew) :: tupB, false, false⟩,
      ⟨none, fun n => if seven.contains n then .data logSet
        else if n == "_is_text_encoding" then .plain else .absent⟩)
  | "dictdata" => some (ciSub "DictData", ⟨none, fun n => if n == "encode" then .data logSet
      else if n == "decode" || n == "_is_text_encoding" then .plain else .absent⟩)
  | "raisedata" => some (ciSub "RaiseData", ⟨none, fun n => if n == "decode" then .data snapRaise
      else if n == "_is_text_encoding" then .plain else .absent⟩)
  | "setattr" => some (slotted "SA", ⟨some (logSetattr false), fun _ => .absent⟩)
  | "setattrraise" => some (slotted "SAR", ⟨some (logSetattr true), fun _ => .absent⟩)
  | _ => none

def runInfo (j : Json) : Except String Json := do
  let objs := (← (← field j "objs").getArr?)
  let args ← (← getArrJ j "args").mapM decV
  let text ← match j.getObjVal? "text" with
    | .ok .null | .error _ => pure Val.none
    | .ok t => decV t
  let clsK ← getStr j "cls"
  let modV : Val := if (← getStr j "module") == "int" then .int 5 else .str (lit "m")
  let E : Env := { objs, ownIter := clsK == "subiter", ownIterSpec := ← field j "iter" }
  let H := hooks E
  let a := fun i => args.getD i .none
  let tupB : List (String × NewSlot) := [("tuple", .tupleNew), ("object", .other)]
  let sub (n : String) (bs : List (String × NewSlot)) (dict : Bool) : Cls :=
    .type { name := n, subTuple := true, bases := bs ++ tupB, isTuple := false, hasDict := dict }
  let ciB : List (String × NewSlot) := [("CodecInfo", .slotTpNew)]
  let cls : Cls := match clsK with
    | "ci" | "raw" => sub "CodecInfo" ciB true
    | "sub" => sub "Sub" (("Sub", .slotTpNew) :: ciB) true
    | "subiter" => sub "SubIter" (("SubIter", .slotTpNew) :: ciB) true
    | "tuple" => .type ⟨"tuple", true, tupB, true, false⟩
    | "int" => .type ⟨"int", false, [("int", .other), ("object", .other)], false, false⟩
    | "meta" => .type ⟨"type", false, [("type", .other), ("object", .other)], false, true⟩
    | "five" => .notType "int"
    | "none" => .notType "NoneType"
    | "slotted" => sub "Slotted" [("Slotted", .tupleNew)] false
    | "plain" => sub "Plain" [("Plain", .tupleNew)] true
    | "stime" => sub "time.struct_time" [("time.struct_time", .other)] false
    | "vinfo" => sub "sys.version_info" [("sys.version_info", .null)] false
    | "flags" => sub "sys.flags" [("sys.flags", .null)] false
    | "nt" => sub "NT" [("NT", .slotTpNew)] false
    | "nts" => sub "NTS" [("NTS", .slotTpNew), ("NT", .slotTpNew)] true
    | _ => .notType "?"
  let (tp, module, qual) : String × Val × String := match clsK with
    | "sub" => ("Sub", modV, "Sub")
    | "subiter" => ("SubIter", modV, "SubIter")
    | _ => ("CodecInfo", .str (lit "codecs"), "CodecInfo")
  let plainF : SetFacts DS := { setattro := none, lookup := fun n =>
    if n == "_is_text_encoding" then .plain else .absent }
  if let some (T, F) := setKind clsK then
    let (s1, r) := codecInfoNew (.type T) F 7 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) text (([] : Dict), ({} : DS))
    let newJ := encRes (fun self => Json.arr (((match self with | .tuple _ l _ => l | _ => []).map encV)
      ++ [encDict s1.1]).toArray) r
    return Json.mkObj [("ok", Json.mkObj [("new", newJ), ("log", Json.arr s1.2.log)])]
  let newR : Py (Val × Dict) := if clsK == "raw" then .ok (.tuple 7 [a 0, a 1, a 2, a 3] false, [])
    else match codecInfoNew cls plainF 7 (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) text (([] : Dict), ({} : DS)) with
      | (s1, .ok self) => .ok (self, s1.1)
      | (_, .error e) => .error e
  match newR with
  | .error e => return Json.mkObj [("ok", Json.mkObj [("new", encRes (fun (_ : Unit) => Json.null) (.error e))])]
  | .ok (self, d) =>
    let items := match self with | .tuple _ l _ => l | _ => []
    let newJ := Json.arr ((items.map encV) ++ [encDict d]).toArray
    if clsK == "plain" || clsK == "nts" then
      return Json.mkObj [("ok", Json.mkObj [("new", Json.mkObj [("ok", newJ)])])]
    let I : Inst := { tp, clsAttr := codecInfoClsAttr }
    let LH := liftHooks H
    let s0 : St DS := (d, {})
    let (_, textR) := getA (σ := DS) I "_is_text_encoding" s0
    let (_, reprR) := codecInfoRepr I ⟨module, .str (lit qual)⟩ LH 0xabc s0
    let (_, gnaR) := codecInfoGetnewargs H 8 20 self ({} : DS)
    let ex : Val := .tuple 9 [a 0, a 1] true
    let (_, exR) := codecInfoGetnewargs H 8 20 ex ({} : DS)
    let exact := match exR with
      | .ok (.tuple 9 _ true) => true
      | _ => false
    return Json.mkObj [("ok", Json.mkObj [("new", Json.mkObj [("ok", newJ)]), ("text", encRes encV textR),
      ("repr", encRes toJson reprR), ("gna", encRes encV gnaR), ("gna_exact", toJson exact)])]

def getCalls (j : Json) : Except String (List Json) := getArrJ j "calls"

/-- The subclass's `_buffer_encode`: logs its arguments, then follows the script. -/
def bufCb (calls : List Json) (data errs final : Val) : PyS (St DS) Val := fun s =>
  let n := s.2.n
  let w := { s.2 with n := n + 1, log := s.2.log.push (Json.arr #[encV data, encV errs, encV final]) }
  let s : St DS := (s.1, w)
  match calls[n]? with
  | none => (s, .error (.valueError "no more"))
  | some call =>
    let s := match (do decV (← call.getObjVal? "set")) with
      | .ok v => (Codecs.dictSet s.1 "buffer" v, s.2)
      | .error _ => s
    match call.getObjValAs? String "raise" with
    | .ok m => (s, .error (.valueError m))
    | .error _ =>
      match (do decV (← call.getObjVal? "ret")) with
      | .ok v => (s, .ok v)
      | .error e => (s, .error (.named "HarnessError" e))

def runBuf (j : Json) : Except String Json := do
  let objs := (← (← field j "objs").getArr?)
  let E : Env := { objs }
  let H := liftHooks (hooks E)
  let dec ← getBool j "dec"
  let errors ← decV (← field j "errors")
  let calls ← getCalls j
  let I : Inst := { tp := "K", clsAttr := fun k =>
    if k == "buffer" && (j.getObjValAs? Bool "clsbuf").toOption == some true then some (.str (lit "cls")) else none }
  let init : PyS (St DS) Unit := match (← getStr j "init"), dec with
    | "init", false => bufEncInit errors
    | "init", true => bufDecInit errors
    | "base", false => incEncInit errors
    | "base", true => incDecInit errors
    | _, _ => PyS.pure' ()
  let mut s : St DS := (init ([], {})).1
  let mut out : Array Json := #[]
  for op in ← getArrJ j "ops" do
    let k ← getStr op "op"
    let (s', r) : St DS × Py Val ← match k with
      | "code" =>
        let input ← decV (← field op "input")
        let final ← match op.getObjVal? "final" with
          | .ok .null | .error _ => pure vFalse
          | .ok f => decV f
        pure (bufCode I H (bufCb calls) input final s)
      | "getstate" =>
        pure (if dec then bufDecGetstate I 0 s else bufEncGetstate I H s)
      | "setstate" =>
        let st ← decV (← field op "state")
        let (s', r) := (if dec then bufDecSetstate H st else bufEncSetstate H st) s
        pure (s', r.map fun _ => Val.none)
      | _ =>
        let (s', r) := (if dec then bufDecReset else bufEncReset : PyS (St DS) Unit) s
        pure (s', r.map fun _ => Val.none)
    s := s'
    out := out.push (Json.arr #[encRes encV r, encDict s.1])
  return Json.mkObj [("ok", Json.arr #[Json.arr out, Json.arr s.2.log])]

def runIter (j : Json) : Except String Json := do
  let objs := (← (← field j "objs").getArr?)
  let factory ← getStr j "factory"
  let E : Env := { objs, coderOuts := (← (← field j "outs").getArr?), failFactory := factory == "raise" }
  let H := hooks E
  let dec ← getBool j "dec"
  let tag := lit (← getStr j "tag")
  let info : Val := .tuple 2 [.none, .none, .none, .none] false
  let W : World := {
    call := fun f args => match f, args with
      | .obj 1 _, [.str v] => ([], .ok (if v == tag && factory != "unknown" then info else .none))
      | _, _ => ([], .error (.named "HarnessError" "call"))
    getattr := fun v a => match v with
      | .tuple 2 _ _ =>
        if a == "incrementalencoder" || a == "incrementaldecoder" then
          .ok (some (if factory == "none" then .none else .obj 3 "function"))
        else .ok none
      | _ => .ok none
    truth := fun _ => .ok true
    callable := fun _ => true }
  let reg : Reg := { path := [.obj 1 "function"], cache := [], errors := [] }
  let kwargs ← (← getArrJ j "kwargs").mapM fun p => do
    let a ← p.getArr?
    return (← a[0]!.getStr?, ← decV a[1]!)
  let iterator ← decV (← field j "iterator")
  let errors ← decV (← field j "errors")
  let args : IterArgs := { iterator, encoding := tag, errors, kwargs }
  let K := if dec then decKind else encKind
  let mut g := GenState.created
  let mut s : RSt DS := (reg, {})
  let mut steps : Array Json := #[toJson s.2.log.size]
  for _ in [0:(← getNat j "nexts")] do
    let (s', g', r) := iterNext W K H args 50 g s
    s := s'
    g := g'
    steps := steps.push (match r with
      | .ok (some v) => Json.mkObj [("ok", encV v)]
      | .ok none => Json.mkObj [("stop", true)]
      | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)])
  return Json.mkObj [("ok", Json.arr #[Json.arr steps, Json.arr s.2.log])]

def encPDict (d : VDict) : Json :=
  Json.arr (d.items.map fun (k, v) => Json.arr #[encV k, encV v]).toArray

/-- `hash(n)` of an `int` (Objects/longobject.c, modulus `2**61 - 1`, `-1` becomes `-2`). -/
def intHash (n : Int) : Int :=
  let a : Int := (n.natAbs % (2 ^ 61 - 1) : Nat)
  let r := if n < 0 then -a else a
  if r = -1 then -2 else r

/-- A stand-in for the randomized hash of a `str`/`bytes`: `0` for an empty one (as in CPython), else
a large value no `CpUO` hash or small `int` takes. Two keys meet in a compare only when their
hashes are equal; between builtin keys that compare is pure, so the stand-in gives CPython's
result. -/
def seqHash (s : List Nat) : Int :=
  if s.isEmpty then 0 else 2 ^ 50 + ((s.foldl (fun acc c => (acc * 1000003 + c) % 2 ^ 40) 0 : Nat) : Int)

/-- The generator's measured hash of a builtin value, if it recorded one. -/
def measured (E : Env) (v : Val) : Option Int :=
  (E.hashes.find? fun p => valEq p.1 v).map Prod.snd

partial def keyHash (E : Env) : Val → Except PyExc Int
  | .none => .ok ((measured E .none).getD 4238894112)
  | .int n => .ok (intHash n)
  | .str s => .ok ((measured E (.str s)).getD (seqHash s))
  | .bytes b => .ok ((measured E (.bytes b)).getD (seqHash b))
  | .bytearray _ => .error (.typeError "unhashable type: 'bytearray'")
  | .tuple i items ex => do
    let hs ← items.mapM (keyHash E)
    return (measured E (.tuple i items ex)).getD
      (2 ^ 51 + ((hs.foldl (fun acc h => (acc * 1000003 + h.natAbs) % 2 ^ 40) 0 : Nat) : Int))
  | v =>
    match isBool v with
    | some b => .ok (if b then 1 else 0)
    | none =>
      match E.spec v with
      | some sp =>
        match (sp.getObjValAs? String "hash").toOption with
        | some "type" => .error (.typeError "cp hash")
        | some "value" => .error (.valueError "cp hash")
        | _ =>
          let hv := ((sp.getObjValAs? Int "hv").toOption.getD 7)
          .ok (if hv = -1 then -2 else hv)
      | none => .ok 7

/-- `==` of two builtin keys. -/
def builtinEq (a b : Val) : Bool :=
  let num : Val → Option Int := fun v => match v, isBool v with
    | .int n, _ => some n
    | _, some true => some 1
    | _, some false => some 0
    | _, _ => none
  match num a, num b with
  | some x, some y => x == y
  | _, _ => valEq a b

/-- `u.__eq__(other)` of a `CpUO`: `self is o` without an `eq` spec; else the next answer of its
script (`"t"`, `"f"`, or `"raise"`: `ValueError('cp eq')`), counted per object. -/
def uoEq (E : Env) (u other : Val) : CoreLibs.EnumDC.PyS DS Bool := fun s =>
  match u, E.spec u with
  | .obj id _, some sp =>
    match sp.getObjVal? "eq" with
    | .ok (.arr _) | .error _ | .ok .null => .ok (Val.is u other) s
    | .ok eq =>
      let n := (s.eqc.lookup id).getD 0
      let s' := { s with eqc := (id, n + 1) :: s.eqc.filter (·.1 != id) }
      let seq := match eq.getObjVal? "seq" with
        | .ok (.arr xs) => xs.toList
        | _ => []
      let r := match seq[n]? with
        | some (Json.str x) => x
        | _ => (eq.getObjValAs? String "d").toOption.getD "f"
      if r == "raise" then .error (.valueError "cp eq") s'
      else .ok (r == "t") s'
  | _, _ => .ok (Val.is u other) s

/-- `a is b` between a case's keys: every decoded tuple is its own object (they all carry id 0
here), `None` is a singleton, a `CpUO` is known by its id. -/
def caseIs : Val → Val → Bool
  | .tuple _ _ _, _ | _, .tuple _ _ _ => false
  | a, b => Val.is a b

/-- The dict operations of a case: `PyObject_RichCompareBool(stored, key, Py_EQ)` asks a `CpUO`
operand (the stored key first, else the key, reflected after the builtin's `NotImplemented`). -/
def dOps (E : Env) : DOps DS where
  hash v := fun s => match keyHash E v with
    | .ok h => .ok h s
    | .error e => .error e s
  eqB a b :=
    if caseIs a b then fun s => .ok true s
    else if isUO a then uoEq E a b
    else if isUO b then uoEq E b a
    else fun s => .ok (builtinEq a b) s
  same := caseIs
  strOf v := match v with
    | .str s => some (s.map Char.ofNat)
    | _ => none
  typeFQ v := v.tpName.toList
  catchesTE e := e.className == "TypeError"
  setOf _ _ := none

def runMaps (j : Json) : Except String Json := do
  let objs := (← (← field j "objs").getArr?)
  let a ← field j "arg"
  let dictItems ← if (← getStr a "t") == "dict" then (← getArrJ a "v").mapM decV else pure []
  let hashes ← match j.getObjVal? "hashes" with
    | .ok (.arr hs) => hs.toList.mapM fun p => do
        return (← decV (← p.getArrVal? 0), ← (← p.getArrVal? 1).getInt?)
    | _ => pure []
  let E : Env := { objs, dictItems, hashes }
  let H := hooks E
  let D := dOps E
  let arg ← decV a
  let r := if (← getBool j "ident") then makeIdentityDict H D 50 arg ({} : DS)
    else makeEncodingMap H D 50 arg ({} : DS)
  return encRes encPDict r.2

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "codecspy_info" => runInfo j
  | "codecspy_buf" => runBuf j
  | "codecspy_iter" => runIter j
  | "codecspy_maps" => runMaps j
  | "codecspy_stream" => CodecsPyStreamDiff.runStream j
  | "codecspy_read" => CodecsPyReadDiff.runRead j
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "codecspy_" then some (run fn j) else none

end PyLean.UnicodeObj.CodecsPyDiff
