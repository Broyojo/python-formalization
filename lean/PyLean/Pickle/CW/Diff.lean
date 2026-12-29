import PyLean.DiffCore
import PyLean.Pickle.CW.SaveObj
import PyLean.Pickle.CW.Dump

/-!
Difftest handler for the C pickler over a user file and callbacks (`difftest/pickle_cw_diff.py`). It ties the parameters of the models together: `save` is `saveObj` over the functions of `Save.lean`, down to the atoms. `save_reduce`, `save_global`, `save_unicode`, `save_none`, `save_bool` and `memo_get` have no theorem here; they are written out below for the test only.

Objects are numbers: those of the case from 0 on, temporary ones from 10000 on, and fixed numbers for types and names.
-/

namespace PyLean.Pickle.CW
open Lean PyLean PyLean.Diff

inductive Desc
  | none | bool (b : Bool) | float (bits : Nat) (repr : String) | str (cps : List Nat) (repr : String) | bytes (repr : String) | bytearray
  | list | tuple (l : List Nat) | dict | set | frozenset | buffer (contig ro released : Bool)
  | typ (name : String) | encode | cls | noneType | fn | inst | other
  deriving Inhabited
/-- An iterator: over a live list or dict, or a scripted one -/
inductive It
  | list (o i : Nat) | dict (o i size : Nat) | fixed (l : List Nat) (i : Nat) | script (l : List (Option (List Nat))) (raiseAt : Option Nat) (i : Nat)
  deriving Inhabited
structure St where
  log : Array Json := #[]
  lists : List (Nat × List Nat) := []
  dicts : List (Nat × List (Option (Nat × Nat))) := []
  sets : List (Nat × List (Option Nat)) := []
  datas : List (Nat × Bytes) := []
  its : List (Nat × It) := []
  fresh : Nat := 10000
  writes : Nat := 0
  pids : Nat := 0
  deriving Inhabited
structure Cfg where
  desc : Nat → Desc
  n : Nat
  empty : Nat
  script : Json
  inModule : Bool
  depth : Nat := 0

def alter {α : Type} (l : List (Nat × α)) (k : Nat) (f : α → α) : List (Nat × α) := l.map fun e => if e.1 = k then (k, f e.2) else e
def get0 {α : Type} [Inhabited α] (l : List (Nat × α)) (k : Nat) : α := (l.lookup k).getD default
def rle (b : Bytes) : Json := Json.arr <| ((b.foldl (fun (a : Array (Nat × Nat)) x => match a.back? with
  | some (y, n) => if y = x.toNat then a.pop.push (y, n + 1) else a.push (x.toNat, 1)
  | none => a.push (x.toNat, 1)) #[]).map fun e => Json.arr #[toJson e.1, toJson e.2])
def unRle (j : Json) : Bytes := ((j.getArr?.toOption.getD #[]).toList.map fun e => match e with
  | .arr #[a, b] => List.replicate (b.getNat?.toOption.getD 0) (a.getNat?.toOption.getD 0).toUInt8
  | _ => []).flatten
def boom (m : String) : Exc := .py (.named "Boom" m)
def nameOf (C : Cfg) (o : Nat) : String := if o < C.n then toString o else match C.desc o with
  | .typ n => "T:" ++ n
  | .encode => "T:encode"
  | _ => if o = C.empty then "()" else "tmp"
def typeN (C : Cfg) (o : Nat) : String := match C.desc o with
  | .none => "NoneType" | .bool _ => "bool" | .float .. => "float" | .str .. => "str" | .bytes _ => "bytes" | .bytearray => "bytearray" | .list => "list"
  | .tuple _ => "tuple" | .dict => "dict" | .set => "set" | .frozenset => "frozenset" | .buffer .. => "pickle.PickleBuffer" | .typ _ | .cls | .noneType => "type" | .encode => "builtin_function_or_method"
  | .fn => "function" | .inst => "m.K" | .other => "int"
def hex2 (n : Nat) : String := String.ofList [Nat.digitChar (n / 16), Nat.digitChar (n % 16)]
def bytesRepr (b : Bytes) : String :=
  let l := b.map UInt8.toNat
  let q := if 39 ∈ l ∧ 34 ∉ l then "\"" else "'"
  "b" ++ q ++ String.join (l.map fun c => if c = 92 ∨ (c = 39 ∧ q = "'") then "\\" ++ String.singleton (Char.ofNat c) else if c = 9 then "\\t" else if c = 10 then "\\n" else if c = 13 then "\\r"
    else if c < 32 ∨ 127 ≤ c then "\\x" ++ hex2 c else String.singleton (Char.ofNat c)) ++ q
/-- `repr` of an object of the case; `up` holds the containers that are being shown -/
partial def reprN (C : Cfg) (s : St) (up : List Nat) (o : Nat) : String :=
  let r := reprN C s (o :: up)
  let c := fun (l : List String) => ", ".intercalate l
  match C.desc o with
  | .none => "None" | .bool b => if b then "True" else "False" | .float _ r | .str _ r => r
  | .bytes _ => bytesRepr (get0 s.datas o)
  | .bytearray => "bytearray(" ++ bytesRepr (get0 s.datas o) ++ ")"
  | .list => if o ∈ up then "[...]" else "[" ++ c ((get0 s.lists o).map r) ++ "]"
  | .tuple l => if o ∈ up then "(...)" else match l with | [x] => "(" ++ r x ++ ",)" | l => "(" ++ c (l.map r) ++ ")"
  | .dict => if o ∈ up then "{...}" else "{" ++ c ((get0 s.dicts o).filterMap fun e => e.map fun e => r e.1 ++ ": " ++ r e.2) ++ "}"
  | .set => match (get0 s.sets o).filterMap id with | [] => "set()" | l => "{" ++ c (l.map r) ++ "}"
  | .frozenset => match (get0 s.sets o).filterMap id with | [] => "frozenset()" | l => "frozenset({" ++ c (l.map r) ++ "})"
  | .buffer .. => "<pickle.PickleBuffer object at 0x?>" | .cls => "<class 'm.K'>" | .noneType => "<class 'NoneType'>" | .fn => "<function F at 0x?>" | .inst => "<m.K object at 0x?>"
  | _ => "?"
/-- The notes name a key by its number until the call is over; nothing runs between the error and the end. -/
def showKeys (C : Cfg) (s : St) (e : Exc) : Exc := match e with
  | .py e => .py (.named e.className (String.join ((e.message.splitOn "\x02").zipIdx.map fun (x, i) => if i % 2 = 1 then reprN C s [] (x.toNat?.getD 0) else x)))
  | e => e
def noteText (C : Cfg) : Note → String
  | .item o i => s!"when serializing {typeN C o} item {i}"
  | .value o k => s!"when serializing {typeN C o} item \x02{k}\x02"
  | .element o => s!"when serializing {typeN C o} element"
  | .object o => s!"when serializing {typeN C o} object"
def withText (e : Exc) (t : String) : Exc := match e with
  | .py e => .py (.named e.className (e.message ++ "\x01" ++ t))
  | e => e
/-- What a callback does before it answers -/
def acts1 (C : Cfg) : List Json → Pub → St → Except Exc Unit × Pub × St
  | [], p, s => (.ok (), p, s)
  | .arr a :: l, p, s =>
    let k := (a[0]?.bind (·.getStr?.toOption)).getD ""
    let i := fun n => (a[n]?.bind (·.getNat?.toOption)).getD 0
    let z := (a[1]?.bind (·.getInt?.toOption)).getD 0
    if k = "raise" then (.error (boom "cb"), p, s)
    else if k = "append" then acts1 C l p { s with lists := alter s.lists (i 1) (· ++ [i 2]) }
    else if k = "clear" then acts1 C l p { s with lists := alter s.lists (i 1) fun _ => [] }
    else if k = "pop" then acts1 C l p { s with lists := alter s.lists (i 1) List.dropLast }
    else if k = "dset" then acts1 C l p { s with dicts := alter s.dicts (i 1) (· ++ [some (i 2, i 3)]) }
    else if k = "dclear" then acts1 C l p { s with dicts := alter s.dicts (i 1) fun _ => [] }
    else if k = "ddel" then acts1 C l p { s with dicts := alter s.dicts (i 1) fun d => d.map fun e => if e.map (·.1) = some (i 2) then none else e }
    else if k = "sclear" then acts1 C l p { s with sets := alter s.sets (i 1) fun _ => [] }
    else if k = "bclear" then acts1 C l p { s with datas := alter s.datas (i 1) fun _ => [0x7a, 0x7a, 0x7a] }
    else if C.inModule then acts1 C l p s
    else if k = "fast" then acts1 C l { p with fast := z } s
    else if k = "bin" then acts1 C l { p with bin := z } s
    else if k = "clearmemo" then acts1 C l { p with memo := clearTable p.memo } s
    else if k = "redump" then acts1 C l p { s with log := s.log.push (Json.arr #["nested", "Pickler object is already used"]) }
    else acts1 C l p s
  | _ :: l, p, s => acts1 C l p s
/-- A hook is called with an object; `true` if this is the 61st time in the case. -/
def tick (C : Cfg) (key : String) (o : Nat) (s : St) (more : Array Json := #[]) : Bool × St :=
  let s := { s with log := s.log.push (Json.arr (#[toJson key, toJson (nameOf C o)] ++ more)) }
  let me := toJson (nameOf C o)
  (60 < (s.log.filter fun e => match e with | .arr a => a[0]? == some (toJson key) && a[1]? == some me | _ => false).size, s)
def scriptAt (C : Cfg) (key : String) (k : Nat) : Json := ((C.script.getObjVal? key).bind (·.getObjVal? (toString k))).toOption.getD (Json.mkObj [])
def doOf (j : Json) : List Json := match j.getObjVal? "do" with | .ok (.arr a) => a.toList | _ => []
def callW (C : Cfg) : Call St := fun _ a p s =>
  let e := match a with | .bytes b => Json.arr #["w", rle b] | .same o b => if o < C.n then Json.arr #["w", rle b, toJson (nameOf C o)] else Json.arr #["w", rle b]
  let j := scriptAt C "write" s.writes
  match acts1 C (doOf j) p { s with log := s.log.push e, writes := s.writes + 1 } with
  | (.error e, r) => (.error e, r)
  | (.ok _, r) => (.ok 0, r)
def utf8 (c : Nat) : Bytes := (if c < 0x80 then [c] else if c < 0x800 then [0xc0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xe0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64] else [0xf0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]).map Nat.toUInt8
def saveStr (C : Cfg) (o : Nat) (cps : List Nat) : Step St := fun w s =>
  let m : Step St := fun w s => let r := memoPut first o w; (r.1, r.2, s)
  if w.pub.bin ≠ 0 then
    let d := (cps.map utf8).flatten
    let h := if d.length ≤ 255 ∧ 4 ≤ w.proto then [0x8c, d.length.toUInt8] else 0x58 :: leBytes d.length 4
    seq [writeBytes (callW C) h d none, m] w s
  else seq [put [0x56], put (rawEscape cps), put [0x0a], m] w s
def memoGetT (o : Nat) : Step St := fun w s => match getTable first w.pub.memo o with
  | none => (.error stuck, w, s)
  | some v => if w.pub.bin = 0 then put (0x67 :: (toString v).toUTF8.toList ++ [0x0a]) w s
    else if v < 256 then put [0x68, (v % 256).toNat.toUInt8] w s
    else if v ≤ 0xffffffff then put (0x6a :: leBytes v.toNat 4) w s
    else (.error (pickling "memo id too large for LONG_BINGET"), w, s)
def pickView (C : Cfg) (o : Nat) : Except Exc View := match C.desc o with
  | .buffer c r rel => if rel then .error (.py (.valueError "operation forbidden on released PickleBuffer object")) else .ok ⟨c, r⟩
  | _ => .error stuck
/-- The value that user code answered, by its number: 20000 + 10 * object + which -/
def valueJ (C : Cfg) (v : Nat) : Json := ((C.script.getObjVal? (if v % 10 = 0 then "rex" else if v % 10 = 1 then "dt" else "red")).bind (·.getObjVal? (toString ((v - 20000) / 10)))).toOption.getD .null
def kindJ (j : Json) : String := ((j.getObjVal? "k").bind (·.getStr?)).toOption.getD "ni"
def natsOf (j : Json) (k : String) : List Nat := match j.getObjVal? k with | .ok (.arr a) => a.toList.map fun x => x.getNat?.toOption.getD 0 | _ => []
def withDesc (C : Cfg) (o : Nat) (d : Desc) : Cfg := { C with desc := fun x => if x = o then d else C.desc x }
def scriptIt (j : Json) (k : String) : Option It := match j.getObjVal? k with
  | .ok (.obj m) =>
    let a := match (Json.obj m).getObjVal? "items" with | .ok (.arr a) => a.toList | _ => []
    some (.script (a.map fun x => match x with | .arr b => some (b.toList.map fun y => y.getNat?.toOption.getD 0) | .num _ => some [x.getNat?.toOption.getD 0] | _ => none) (((Json.obj m).getObjVal? "raise").bind (·.getNat?)).toOption 0)
  | _ => none
def nextIt (C : Cfg) (it : Nat) (p : Pub) (s : St) : Except Exc (Option (Option (List Nat))) × Pub × St :=
  let _ := C
  match get0 s.its it with
  | .list o i => match (get0 s.lists o)[i]? with
    | some x => (.ok (some (some [x])), p, { s with its := alter s.its it fun _ => .list o (i + 1) })
    | none => (.ok none, p, s)
  | .dict o i size =>
    let d := get0 s.dicts o
    if count d ≠ size then (.error (.py (.named "RuntimeError" "dictionary changed size during iteration")), p, s)
    else match nextEntry d i with
      | some (x, i) => (.ok (some (some [x.1, x.2])), p, { s with its := alter s.its it fun _ => .dict o i size })
      | none => (.ok none, p, s)
  | .fixed l i => (.ok (l[i]?.map fun x => some [x]), p, { s with its := alter s.its it fun _ => .fixed l (i + 1) })
  | .script l r i =>
    let s := { s with its := alter s.its it fun _ => .script l r (i + 1), log := s.log.push (Json.arr #["next", toJson i]) }
    if r = some i then (.error (boom "next"), p, s) else (.ok l[i]?, p, s)
def newIt (s : St) (i : It) : Nat × St := (s.fresh, { s with fresh := s.fresh + 1, its := (s.fresh, i) :: s.its })

instance : Nonempty (Env St) := ⟨{
  save := fun _ => fail stuck, savePers := fun _ => fail stuck, memoPut := fun _ => fail stuck, memoGet := fun _ => fail stuck, seen := fun _ _ => false, fastIn := fun _ => fail stuck, fastOut := fun _ => fail stuck
  deeper := fail stuck, reduce := fun _ _ => fail stuck, writeB := fun _ _ _ => fail stuck, note := fun e _ => e, list := fun _ _ => [], dict := fun _ _ => [], set := fun _ _ => [], tuple := fun _ => [], bytes := fun _ _ => []
  iter := fun _ p s => (.error stuck, p, s), next := fun _ p s => (.error stuck, p, s), nextPair := fun _ p s => (.error stuck, p, s), items := fun _ p s => (.error stuck, p, s), toList := fun _ p s => (.error stuck, p, s)
  view := fun _ _ => .error stuck, callCb := fun _ _ p s => (.error stuck, p, s), truth := fun _ p s => (.error stuck, p, s), pid := fun _ _ p s => (.error stuck, p, s), str := fun _ p s => (.error stuck, p, s), typeName := fun _ => "", addr := fun _ => "" }⟩
mutual
partial def env (C : Cfg) : Env St := {
  save := fun o => saveF C o false
  savePers := fun o => saveF C o true
  memoPut := fun o w s => let r := memoPut first o w; (r.1, r.2, s)
  memoGet := memoGetT
  seen := fun w o => (getTable first w.pub.memo o).isSome
  fastIn := fun o w s => let r := fastEnter (env C) o w; (r.1, r.2, s)
  fastOut := fun o w s => let r := fastLeave o w; (r.1, r.2, s)
  deeper := fun w s => (.ok (), w, s)
  reduce := fun o r => reduceF C o r
  writeB := fun h d o => writeBytes (callW C) h d (some o)
  note := fun e n => withText e (noteText C n)
  list := fun o s => get0 s.lists o
  dict := fun o s => get0 s.dicts o
  set := fun o s => get0 s.sets o
  tuple := fun o => match C.desc o with | .tuple l => l | _ => []
  bytes := fun o s => get0 s.datas o
  iter := fun o p s =>
    let r := newIt s (match C.desc o with | .frozenset => .fixed ((get0 s.sets o).filterMap id) 0 | _ => .list o 0)
    (.ok r.1, p, r.2)
  next := fun it p s => match nextIt C it p s with
    | (.error e, r) => (.error e, r)
    | (.ok none, r) => (.ok none, r)
    | (.ok (some x), r) => (.ok (some (((x.getD []).head?).getD 0)), r)
  nextPair := fun it p s => match nextIt C it p s with
    | (.error e, r) => (.error e, r)
    | (.ok none, r) => (.ok none, r)
    | (.ok (some (some [a, b])), r) => (.ok (some (some (a, b))), r)
    | (.ok (some _), r) => (.ok (some none), r)
  items := fun o p s => let r := newIt s (.dict o 0 (count (get0 s.dicts o))); (.ok r.1, p, r.2)
  toList := fun o p s => (.ok ((get0 s.sets o).filterMap id), p, s)
  view := fun o _ => pickView C o
  callCb := fun _ o p s =>
    let j := ((C.script.getObjVal? "cb").bind (·.getObjVal? (toString o))).toOption.getD .null
    match acts1 C (doOf j) p { s with log := s.log.push (Json.arr #["cb", toJson (nameOf C o)]) } with
    | (.error e, r) => (.error e, r)
    | (.ok _, r) => (.ok o, r)
  truth := fun r p s =>
    let j := ((C.script.getObjVal? "cb").bind (·.getObjVal? (toString r))).toOption.getD .null
    match j.getObjVal? "ret" with
    | .ok (.bool b) => (.ok b, p, s)
    | .ok (.str _) => (.error (boom "bool"), p, s)
    | _ => (.ok false, p, s)
  pid := fun h o p s =>
    if h = 8 then (.error (.py (.typeError "'NoneType' object is not callable")), p, s)
    else
      let j := scriptAt C "pid" s.pids
      match acts1 C (doOf j) p { s with log := s.log.push (Json.arr #["pid", toJson (nameOf C o)]), pids := s.pids + 1 } with
      | (.error e, r) => (.error e, r)
      | (.ok _, r) => (.ok (((j.getObjVal? "ret").bind (·.getNat?)).toOption), r)
  str := fun o p s => (.ok (match C.desc o with | .str l _ => l | .float _ r => r.toList.map Char.toNat | _ => []), p, s)
  typeName := typeN C
  addr := fun _ => "0x?" }
partial def saveF (C : Cfg) (o : Nat) (ps : Bool) : Step St :=
  if 3000 < C.depth then fail (.user 424242) else
  let C := { C with depth := C.depth + 1 }
  let E := env C
  saveObj {
    boundary := boundary (callW C)
    pers := fun h o => savePersId E h o
    kind := fun o => match C.desc o with
      | .none => .none | .bool _ => .bool | .float .. => .float | .str .. => .str | .bytes _ => .bytes | .bytearray => .bytearray | .list => .list | .tuple _ => .tuple
      | .dict => .dict | .set => .set | .frozenset => .frozenset | .buffer .. => .buffer | .typ _ | .cls | .noneType => .type | .fn => .function | _ => .other
    saveAs := fun _ o => match C.desc o with
      | .none => put [0x4e]
      | .bool b => fun w s => if 2 ≤ w.proto then put [if b then 0x88 else 0x89] w s else put (if b then [0x49, 0x30, 0x31, 0x0a] else [0x49, 0x30, 0x30, 0x0a]) w s
      | .float bits r => saveFloat (fun _ => r) bits
      | .str l _ => saveStr C o l
      | .bytes _ => saveBytes E o
      | .bytearray => saveByteArray E o
      | .list => saveList E (batchListExact E o) (fun it => batchList E 1000000 it o) o
      | .tuple _ => saveTuple E o
      | .dict => saveDict E (batchDictExact E o) (fun it => batchDict E 1000000 it o) o
      | .set => saveSet E o
      | .frozenset => saveFrozen E (frozenImpl E 1000000 o) o
      | .buffer .. => saveBuffer E o
      | _ => fail stuck
    seen := E.seen
    memoGet := memoGetT
    deeper := E.deeper
    call := fun f a p s =>
      if f = 6 then match a with
        | [.obj o] =>
          let (deep, s) := tick C "red" o s
          if deep then (.error (.user 424242), p, s) else
          let k := if o < C.n then kindJ (valueJ C (20002 + 10 * o)) else "ni"
          if k = "ni" then (.ok 7590, p, s) else if k = "raise" then (.error (boom "red"), p, s) else (.ok (20002 + 10 * o), p, s)
        | _ => (.error stuck, p, s)
      else if f = 3999 then (.ok 7520, p, s)
      else if f = 4000 then match a with
        | [.obj o] =>
          let (deep, s) := tick C "dt" o s
          if deep then (.error (.user 424242), p, s) else
          if kindJ (valueJ C (20001 + 10 * o)) = "raise" then (.error (boom "dt"), p, s) else (.ok (20001 + 10 * o), p, s)
        | _ => (.error stuck, p, s)
      else match a with
        | [.int q] =>
          let o := f - 30000
          let (deep, s) := tick C "rex" o s #[toJson q]
          if deep then (.error (.user 424242), p, s) else
          if kindJ (valueJ C (20000 + 10 * o)) = "raise" then (.error (boom "rex"), p, s) else (.ok (20000 + 10 * o), p, s)
        | _ => (.error stuck, p, s)
    notImplemented := 7590
    typeOf := fun o => match C.desc o with | .inst => 7540 | _ => 7541
    registered := fun _ p s => (.ok none, p, s)
    lookup := fun _ t p s => (.ok (if t = 7540 then some 4000 else none), p, s)
    attr := fun o n p s => (.ok (if n = "__reduce_ex__" then (match C.desc o with | .encode => some 3999 | _ => some (30000 + o)) else none), p, s)
    shape := fun v => if v = 7520 then .str else match kindJ (valueJ C v) with | "str" => .str | "tuple" => .tuple | _ => .other
    saveType := fun o => match C.desc o with
      | .noneType => saveType (reduceF C) (globalF C) o (noneId C) 9001 9002 9003 9004 o
      | _ => saveType (reduceF C) (globalF C) 9000 9002 9001 9002 9003 9004 o
    saveGlobal := globalF C
    saveReduce := fun v o => reduceV C o (valueJ C v)
    note := E.note
    fullName := fun v => if v < 20000 then typeN C v else "int" } o ps
/-- The number of None in the case, or one of its own -/
partial def noneId (C : Cfg) : Nat := ((List.range C.n).find? fun i => match C.desc i with | .none => true | _ => false).getD 9005
partial def globalF (C : Cfg) (o : Nat) (name : Option Nat) : Step St := fun w s =>
  let (mId, m, gId, g, s) : Nat × String × Nat × String × St := match C.desc o with
    | .typ n => (7529, "builtins", s.fresh, n, { s with fresh := s.fresh + 1 })
    | .encode => (7528, "_codecs", 7520, "encode", s)
    | .cls => (7530, "m", if name.isSome then name.getD 0 else 7531, if name.isSome then s!"G{o}" else "K", s)
    | .fn => (7530, "m", if name.isSome then name.getD 0 else 7532, if name.isSome then s!"G{o}" else "F", s)
    | _ => (7530, "m", name.getD 0, s!"G{o}", s)
  let S := fun (x : String) => Desc.str (x.toList.map Char.toNat) ""
  let C' := withDesc (withDesc C mId (S m)) gId (S g)
  let mp : Step St := fun w s => let r := memoPut first o w; (r.1, r.2, s)
  if 4 ≤ w.proto then seq [saveF C' mId false, saveF C' gId false, put [0x93], mp] w s
  else seq [put [0x63], put (if w.proto < 3 ∧ w.fix ∧ m = "builtins" then "__builtin__" else m).toUTF8.toList, put [0x0a], put g.toUTF8.toList, put [0x0a], mp] w s
partial def reduceT (C : Cfg) (o callable args : Nat) (rest : List (Step St)) : Step St := fun w s =>
  let t := typeN C o
  let nt := fun (x : String) (f : Step St) => (fun w s => match f w s with | (.error e, w, s) => (.error (withText e s!"when serializing {t} {x}"), w, s) | r => r : Step St)
  match seq [nt "reconstructor" (saveF C callable false), nt "reconstructor arguments" (saveF C args false), put [0x52]] w s with
  | (.error e, w, s) => (.error e, w, s)
  | (.ok _, w, s) =>
    if ((getTable first w.pub.memo o).isSome) then seq [put [0x30], memoGetT o] w s
    else seq ((fun w s => let r := memoPut first o w; (r.1, r.2, s)) :: rest) w s
partial def reduceF (C : Cfg) (o : Nat) (r : Red) : Step St := fun w s =>
  let a := s.fresh
  let b := s.fresh + 1
  let s := { s with fresh := s.fresh + 2 }
  let typ := fun n => match n with | "bytes" => 7500 | "bytearray" => 7501 | "set" => 7502 | _ => 7503
  match r with
  | .empty t => reduceT C o (typ t) C.empty [] w s
  | .encode d => reduceT (withDesc (withDesc C a (.tuple [b, 7505])) b (.str (d.map UInt8.toNat) "")) o 7504 a [] w s
  | .ofBytes t d => reduceT (withDesc (withDesc C a (.tuple [b])) b (.bytes "")) o (typ t) a [] w { s with datas := (b, d) :: s.datas }
  | .ofList t l => reduceT (withDesc (withDesc C a (.tuple [b])) b .list) o (typ t) a [] w { s with lists := (b, l) :: s.lists }
  | .typeOf x => reduceT (withDesc C a (.tuple [x])) o 7507 a [] w s
/-- `(bytearray, args, state, listitems, dictitems)` -/
partial def reduceV (C : Cfg) (o : Nat) (j : Json) : Step St := fun w s =>
  let a := s.fresh
  let args := natsOf j "args"
  let s := { s with fresh := s.fresh + 1 }
  let (C, a) := if args = [] then (C, C.empty) else (withDesc C a (.tuple args), a)
  let E := env C
  let (r1, s) : List (Step St) × St := match scriptIt j "li" with | some i => let r := newIt s i; ([batchList E 1000000 r.1 o], r.2) | none => ([], s)
  let (r2, s) : List (Step St) × St := match scriptIt j "di" with | some i => let r := newIt s i; ([batchDict E 1000000 r.1 o], r.2) | none => ([], s)
  let st := ((j.getObjVal? "state").bind (·.getNat?)).toOption
  let r3 : List (Step St) := match st with
    | some x => match C.desc x with
      | .none => []
      | _ => [fun w s => match saveF C x false w s with | (.error e, w, s) => (.error (withText e s!"when serializing {typeN C o} state"), w, s) | r => r, put [0x62]]
    | none => []
  reduceT C o 7501 a (r1 ++ r2 ++ r3) w s
end

def excJ : Exc → Json
  | .py e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
  | .user n => Json.mkObj [("exc", "user"), ("msg", toJson n)]
def okJ (j : Json) : Json := Json.mkObj [("ok", j)]
def resJ : Except Exc Json → Json | .ok j => okJ j | .error e => excJ e
def memoJ (C : Cfg) (d : MemoDict) : Json :=
  let a := (d.map fun e => (e.2.1, nameOf C e.2.2)).toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)
  Json.arr (a.map fun e => Json.arr #[toJson e.1, toJson e.2])
def parg (j : Json) : PArg := match j with
  | .null => .none
  | .num _ => .int (j.getInt?.toOption.getD 0)
  | _ => .obj 0
def indexT (j : Json) (_ : Nat) (p : Pub) (s : St) : Except Exc Int × Pub × St := match j.getObjVal? "idx" with
  | .ok (.str "raise") => (.error (boom "index"), p, s)
  | .ok (.str _) => (.error (.py (.typeError "'object' object cannot be interpreted as an integer")), p, s)
  | .ok v => (.ok (v.getInt?.toOption.getD 0), p, s)
  | _ => (.error stuck, p, s)
def lookT (file : String) (_ : Nat) (p : Pub) (s : St) : Except Exc (Option Nat) × Pub × St :=
  if file = "ok" then (.ok (some 1), p, s) else if file = "nowrite" then (.ok none, p, s) else (.error (boom "attr"), p, s)
def cbT (b : Bool) : Step St := fun w s => if b ∧ w.proto < 5 then (.error (.py (.valueError "buffer_callback needs protocol >= 5")), w, s) else (.ok (), { w with cb := if b then some 9 else none }, s)
def runCW (j : Json) : Except String Json := do
  let objs := (← (← field j "objs").getArr?).toList
  let n := objs.length
  let ds := objs.map fun o => match kindJ o with
    | "none" => Desc.none | "bool" => .bool ((getBool o "v").toOption.getD false) | "float" => .float ((getNat o "bits").toOption.getD 0) ((getStr o "repr").toOption.getD "")
    | "str" => .str (natsOf o "cps") ((getStr o "repr").toOption.getD "") | "bytes" => .bytes ((getStr o "repr").toOption.getD "") | "bytearray" => .bytearray | "list" => .list | "tuple" => .tuple (natsOf o "items")
    | "dict" => .dict | "set" => .set | "frozenset" => .frozenset | "buffer" => .buffer ((getBool o "contig").toOption.getD true) ((getBool o "ro").toOption.getD true) ((getBool o "released").toOption.getD false)
    | "cls" => .cls | "nonetype" => .noneType | "fn" => .fn | "inst" => .inst | _ => .other
  let arr := ds.toArray
  let desc := fun o => if h : o < arr.size then arr[o] else if o = 7500 then Desc.typ "bytes" else if o = 7501 then .typ "bytearray" else if o = 7502 then .typ "set" else if o = 7503 then .typ "frozenset"
    else if o = 7507 then .typ "type" else if o = 7504 then .encode else if o = 7505 then .str ("latin1".toList.map Char.toNat) "" else if o = 7506 then .tuple [] else if o = 9005 then .none else .other
  let empty := ((List.range n).find? fun i => match desc i with | .tuple [] => true | _ => false).getD 7506
  let C : Cfg := { desc := desc, n := n, empty := empty, script := ← field j "script", inModule := false }
  let ix := objs.zipIdx
  let mut s : St := {
    lists := ix.filterMap fun (o, i) => if kindJ o = "list" then some (i, natsOf o "items") else none
    dicts := ix.filterMap fun (o, i) => if kindJ o = "dict" then some (i, (match o.getObjVal? "items" with | .ok (.arr a) => a.toList | _ => []).map fun e => match e with
      | Json.arr #[a, b] => some (a.getNat?.toOption.getD 0, b.getNat?.toOption.getD 0) | _ => none) else none
    sets := ix.filterMap fun (o, i) => if kindJ o = "set" ∨ kindJ o = "frozenset" then some (i, (natsOf o "items").map some) else none
    datas := ix.filterMap fun (o, i) => if kindJ o = "bytes" ∨ kindJ o = "bytearray" ∨ kindJ o = "buffer" then some (i, unRle ((o.getObjVal? "data").toOption.getD .null)) else none }
  let clsPid := (getBool j "clspid").toOption.getD false
  let clsRed := (getBool j "clsred").toOption.getD false
  let clsDt := (getBool j "clsdt").toOption.getD false
  let hooks := fun (C : Cfg) (own : Bool) (o : Nat) => ({
    pid := fun p s => (.ok (match p.idAttr with | some v => .obj v | none => if clsPid ∧ own then .obj 7 else .own), p, s)
    red := fun p s => (.ok (if clsRed ∧ own then some 6 else none), p, s)
    save := saveF C o false } : Hooks St)
  let mut w : W := { newPickler with pub := { newPickler.pub with has := false }, out := none }
  let mut has := false
  let mut fresh := false
  let mut out : Array Json := #[]
  let deep := Json.mkObj [("res", "deep")]
  for op in (← (← field j "ops").getArr?) do
    let k := (← getStr op "op")
    let wasDump := fresh
    fresh := false
    let mut r := Json.null
    if k = "init" then
      let fix := (getBool op "fix").toOption.getD true
      let a := (op.getObjVal? "proto").toOption.getD .null
      let (e, w', s') := init (setProtocol (indexT a) (parg a) fix) (setStream (lookT ((getStr op "file").toOption.getD "ok")) 0) (cbT ((getBool op "cb").toOption.getD false))
        (fun p s => (.ok (if clsDt then some 1 else none), p, s)) w s
      w := w'; s := s'; has := match e with | .ok _ => true | _ => false
      r := resJ (e.map fun _ => .null)
    else if k = "dump" ∧ ¬has ∧ w.write.isSome then r := "skip"
    else if k = "dump" then
      let (e, w', s') := dumpMethod (dump (hooks C true (← getNat op "o"))) (callW C) "P" w s
      w := w'; s := s'
      fresh := match e with | .ok _ => true | _ => false
      r := resJ ((e.mapError (showKeys C s)).map fun _ => .null)
      if let .error (.user _) := e then return deep
    else if k = "mdump" ∨ k = "mdumps" then
      let C := { C with inModule := true }
      let fix := (getBool op "fix").toOption.getD true
      let a := (op.getObjVal? "proto").toOption.getD .null
      let o ← getNat op "o"
      let pr := setProtocol (indexT a) (parg a) fix
      let cb := cbT ((getBool op "cb").toOption.getD false)
      if k = "mdump" then
        let (e, s') := moduleDump pr (setStream (lookT ((getStr op "file").toOption.getD "ok")) 0) cb (dump (hooks C false o)) (callW C) s
        s := s'; r := resJ ((e.mapError (showKeys C s)).map fun _ => .null)
        if let .error (.user _) := e then return deep
      else
        let (e, s') := moduleDumps pr cb (dump (hooks C false o)) s
        s := s'; r := resJ ((e.mapError (showKeys C s)).map rle)
        if let .error (.user _) := e then return deep
    else if k = "setpid" then
      let v := (getInt op "v").toOption
      let (e, w', s') := setattr (fun _ _ w s => (.error stuck, w, s)) w (.str "persistent_id") (v.map Int.toNat) s
      w := w'; s := s'; r := resJ (e.map fun _ => .null)
    else if k = "getpid" then
      let (e, _, _) := getattr (fun _ _ s => (.ok (if clsPid then 7 else 99), w.pub, s)) w (.str "persistent_id") s
      r := resJ (e.map fun v => toJson v)
    else if k = "clspid" then r := okJ (match persistentId 0 1 with | none => .null | some v => toJson v)
    else if k = "setfast" then w := { w with pub := { w.pub with fast := (← getInt op "v") } }
    else if k = "setbin" then w := { w with pub := { w.pub with bin := (← getInt op "v") } }
    else if k = "setdt" then w := { w with pub := { w.pub with dispatch := some 1 } }
    else if ¬has then r := "skip"
    else
      let H : Memos := fun p => if p = 0 then some w.pub.memo else if p = 1 then some newTable else none
      if k = "clear" then w := { w with pub := { w.pub with memo := (clearMemo H 0 0).getD newTable } }; r := okJ .null
      else if k = "pclear" then w := { w with pub := { w.pub with memo := (proxyClear H (getMemo 0) 0).getD newTable } }; r := okJ .null
      else if k = "copy" then r := okJ (memoJ C (proxyCopy w.pub.memo))
      else if k = "reduce" then
        let x := proxyReduce w.pub.memo
        r := okJ (Json.arr (#[toJson x.1] ++ (x.2.map (memoJ C)).toArray))
      else if k = "sizeof" then r := if wasDump then okJ (toJson w.pub.memo.slots.length) else "skip"
      else if k = "setmemo" then
        let how := (← getStr op "how")
        let vals : List Val := match op.getObjVal? "vals" with
          | .ok (.arr a) => a.toList.map fun v => match v with
            | .arr #[.null, o] => some (none, o.getNat?.toOption.getD 0)
            | .arr #[i, o] => some (some (i.getInt?.toOption.getD 0), o.getNat?.toOption.getD 0)
            | _ => none
          | _ => []
        let H' : Memos := if how = "q" then (setMemo first H 1 (.dict vals)).2 else H
        let arg := if how = "delete" then MemoArg.delete else if how = "self" then .proxy (getMemo 0) else if how = "q" then .proxy (getMemo 1) else if how = "dict" then .dict vals else .other ((getStr op "name").toOption.getD "")
        let x := setMemo first H' 0 arg
        w := { w with pub := { w.pub with memo := (x.2 0).getD newTable } }
        r := resJ (x.1.map fun _ => .null)
    out := out.push (Json.arr #[toJson k, r, toJson w.pub.fast, toJson w.pub.bin])
  if has then out := out.push (memoJ C (proxyCopy w.pub.memo))
  return Json.mkObj [("res", Json.arr out), ("log", Json.arr s.log)]
end PyLean.Pickle.CW
