import PyLean.DiffCore
import PyLean.Pickle.CW.SaveGlobal
import PyLean.Pickle.CW.Heap

/-!
Difftest handler for the C pickler over a user file and callbacks (`difftest/pickle_cw_diff.py`). It ties the parameters of the models together: `save` is `saveObj` over the functions of `Save.lean`, down to the atoms. `save_unicode`, `save_none`, `save_bool` and `memo_get` have no theorem here; they are written out below for the test only.

Objects are numbers: those of the case from 0 on, temporary ones from 1000000 on, and fixed numbers for types and names.
-/

namespace PyLean.Pickle.CW
open Lean PyLean PyLean.Diff

inductive Desc
  | none | bool (b : Bool) | float (bits : Nat) (repr : String) | str (cps : List Nat) (repr : String) | bytes (repr : String) | bytearray
  | list | tuple (l : List Nat) | dict | set | frozenset | buffer (contig ro released : Bool)
  | typ (name : String) | encode | cls | noneType | fn | inst | other
  /-- A function or class of another module, by its name there -/
  | glob (m n : String) (cls : Bool)
  /-- `functools.partial(f, *args, **kw)` and `NoneType.__new__` -/
  | part (f args kw : Nat) | noneNew | iter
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
  fresh : Nat := 1000000
  writes : Nat := 0
  pids : Nat := 0
  extra : List (Nat × Desc) := []
  /-- The tables of the sets after each `add`, as the real sets had them -/
  slots : List (List (Option Nat)) := []
  /-- Other attributes of the pickler -/
  attrs : List (String × Nat) := []
  deriving Inhabited
/-- The number of the text of a `__module__` -/
def modId (m : String) : Nat := if m = "m" then 7530 else if m = "nomod" then 7533 else 7536
/-- A str that is made on the way: its number holds the text, and `k` makes it another object. -/
def strId (t : List Nat) (k : Nat) : Nat := 2 ^ 60 + (t.foldl (fun a c => a * 2 ^ 21 + c) 1) * 2 ^ 24 + k
partial def strOf (x : Nat) : List Nat :=
  let rec go (x : Nat) (l : List Nat) : List Nat := if x ≤ 1 then l else go (x / 2 ^ 21) (x % 2 ^ 21 :: l)
  go ((x - 2 ^ 60) / 2 ^ 24) []
structure Cfg where
  /-- The objects of the case and the fixed ones -/
  base : Nat → Desc
  desc : Nat → Desc
  n : Nat
  empty : Nat
  script : Json
  inModule : Bool
  depth : Nat := 0
  /-- `K.__module__` and `F.__module__`; `none` is None -/
  kMod : Option String := some "m"
  fMod : Option String := some "m"
  glob : Json := .null
  objs : Array Json := #[]

/-- What an object is, also one that was made on the way -/
def see (C : Cfg) (s : St) (o : Nat) : Desc := if 1000000 ≤ o ∧ o < 2 ^ 60 then (s.extra.lookup o).getD (C.base o)
  else if 20000 ≤ o ∧ o < 30000 then match ((C.script.getObjVal? (if o % 10 = 0 then "rex" else if o % 10 = 1 then "dt" else "red")).bind (·.getObjVal? (toString ((o - 20000) / 10)))).bind (·.getObjVal? "name") with
    | .ok (.arr a) => .str (a.toList.map fun c => c.getNat?.toOption.getD 0) ""
    | _ => .other
  else C.base o
def alter {α : Type} (l : List (Nat × α)) (k : Nat) (f : α → α) : List (Nat × α) := l.map fun e => if e.1 = k then (k, f e.2) else e
def get0 {α : Type} [Inhabited α] (l : List (Nat × α)) (k : Nat) : α := (l.lookup k).getD default
def slotsJ (j : Json) : List (Option Nat) := match j with | .arr a => a.toList.map fun x => x.getNat?.toOption | _ => []
/-- A flag of the object `o`, or of the metaclass of `K` -/
def flag (C : Cfg) (o : Nat) (k : String) : Json := ((C.objs[o]?).bind fun j => (j.getObjVal? k).toOption).getD .null
def metaK (C : Cfg) : Option Json := match C.glob.getObjVal? "meta" with | .ok .null | .error _ => none | .ok j => some j
def metaF (C : Cfg) (k : String) : Json := ((metaK C).bind fun j => (j.getObjVal? k).toOption).getD .null
def rle (b : Bytes) : Json := Json.arr <| ((b.foldl (fun (a : Array (Nat × Nat)) x => match a.back? with
  | some (y, n) => if y = x.toNat then a.pop.push (y, n + 1) else a.push (x.toNat, 1)
  | none => a.push (x.toNat, 1)) #[]).map fun e => Json.arr #[toJson e.1, toJson e.2])
def unRle (j : Json) : Bytes := ((j.getArr?.toOption.getD #[]).toList.map fun e => match e with
  | .arr #[a, b] => List.replicate (b.getNat?.toOption.getD 0) (a.getNat?.toOption.getD 0).toUInt8
  | _ => []).flatten
def longName : String := "m." ++ String.ofList (List.replicate 230 'L')
def boom (m : String) : Exc := .py (.named "Boom" m)
def nameOf (C : Cfg) (o : Nat) : String := if o < C.n then toString o else match C.desc o with
  | .typ n => "T:" ++ n
  | .glob _ n true => "T:" ++ n
  | .glob "builtins" n _ => "T:" ++ n
  | .cls => "T:K" | .noneType => "T:NoneType" | .noneNew => "T:__new__"
  | .encode => "T:encode"
  | _ => if o = C.empty then "()" else "tmp"
def typeN (C : Cfg) (o : Nat) : String := match C.desc o with
  | .none => "NoneType" | .bool _ => "bool" | .float .. => "float" | .str .. => "str" | .bytes _ => "bytes" | .bytearray => "bytearray" | .list => "list"
  | .tuple _ => "tuple" | .dict => "dict" | .set => "set" | .frozenset => "frozenset" | .buffer .. => "pickle.PickleBuffer" | .cls => (if (metaK C).isSome then "m.Meta" else "type") | .typ _ | .noneType => "type" | .encode => "builtin_function_or_method"
  | .fn => "function" | .inst => (match C.kMod with | some m => m ++ ".K" | none => "K") | .other => "int" | .glob _ _ c => if c then "type" else "function" | .part .. => "functools.partial" | .noneNew => "builtin_function_or_method" | .iter => "It"
def hex2 (n : Nat) : String := String.ofList [Nat.digitChar (n / 16), Nat.digitChar (n % 16)]
def bytesRepr (b : Bytes) : String :=
  let l := b.map UInt8.toNat
  let q := if 39 ∈ l ∧ 34 ∉ l then "\"" else "'"
  "b" ++ q ++ String.join (l.map fun c => if c = 92 ∨ (c = 39 ∧ q = "'") then "\\" ++ String.singleton (Char.ofNat c) else if c = 9 then "\\t" else if c = 10 then "\\n" else if c = 13 then "\\r"
    else if c < 32 ∨ 127 ≤ c then "\\x" ++ hex2 c else String.singleton (Char.ofNat c)) ++ q
/-- `repr` of an object of the case; `up` holds the containers that are being shown. The first `__repr__` that raises ends it. -/
partial def reprN (C : Cfg) (s : St) (up : List Nat) (o : Nat) : Except Exc String := do
  let r := reprN C s (o :: up)
  let c := fun (l : List String) => ", ".intercalate l
  match C.desc o with
  | .none => pure "None" | .bool b => pure (if b then "True" else "False") | .float _ r => pure r
  | .str l r => pure (if r = "" then "'" ++ String.ofList (l.map Char.ofNat) ++ "'" else r)
  | .bytes _ => pure (bytesRepr (get0 s.datas o))
  | .bytearray => pure ("bytearray(" ++ bytesRepr (get0 s.datas o) ++ ")")
  | .list => if o ∈ up then pure "[...]" else pure ("[" ++ c (← (get0 s.lists o).mapM r) ++ "]")
  | .tuple l => if o ∈ up then pure "(...)" else match l with | [x] => pure ("(" ++ (← r x) ++ ",)") | l => pure ("(" ++ c (← l.mapM r) ++ ")")
  | .dict => if o ∈ up then pure "{...}" else pure ("{" ++ c (← ((get0 s.dicts o).filterMap id).mapM fun e => do pure ((← r e.1) ++ ": " ++ (← r e.2))) ++ "}")
  | .set => match (get0 s.sets o).filterMap id with | [] => pure "set()" | l => pure ("{" ++ c (← l.mapM r) ++ "}")
  | .frozenset => match (get0 s.sets o).filterMap id with | [] => pure "frozenset()" | l => pure ("frozenset({" ++ c (← l.mapM r) ++ "})")
  | .buffer .. => pure "<pickle.PickleBuffer object at 0x?>"
  | .cls => if metaF C "rep" == .bool true then .error (boom "mrepr") else pure (match C.kMod with | some m => "<class '" ++ m ++ ".K'>" | none => "<class 'K'>")
  | .noneType => pure "<class 'NoneType'>" | .fn => pure "<function F at 0x?>"
  | .inst => if flag C o "rep" == .bool true then .error (boom "repr") else pure (match C.kMod with | some m => "<" ++ m ++ ".K object at 0x?>" | none => "<K object at 0x?>")
  | .typ n => pure ("<class '" ++ n ++ "'>")
  | _ => pure "?"
def reprQ (C : Cfg) (o : Nat) : Q St String := fun p s => (reprN C s [] o, p, s)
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
    else if k = "sadd" then acts1 C l p { s with sets := alter s.sets (i 1) (fun _ => s.slots.headD []), slots := s.slots.tail }
    else if k = "sdel" then acts1 C l p { s with sets := alter s.sets (i 1) fun d => d.map fun e => if e = some (i 2) then none else e }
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
  deeper := fail stuck, reduce := fun _ _ => fail stuck, writeB := fun _ _ _ => fail stuck, note := fun e _ => e, fullName := fun _ => "", repr := fun _ => Q.fail stuck, list := fun _ _ => [], dict := fun _ _ => [], set := fun _ _ => [], tuple := fun _ => [], bytes := fun _ _ => []
  iter := fun _ p s => (.error stuck, p, s), next := fun _ p s => (.error stuck, p, s), nextPair := fun _ p s => (.error stuck, p, s), items := fun _ p s => (.error stuck, p, s), toList := fun _ p s => (.error stuck, p, s)
  view := fun _ _ => .error stuck, callCb := fun _ _ p s => (.error stuck, p, s), truth := fun _ p s => (.error stuck, p, s), pid := fun _ _ p s => (.error stuck, p, s), str := fun _ p s => (.error stuck, p, s), typeName := fun _ => "", addr := fun _ => "" }⟩
instance : Nonempty (RParts St) := ⟨{
  save := fun _ => fail stuck, memoPut := fun _ => fail stuck, memoGet := fun _ => fail stuck, seen := fun _ _ => false, batchList := fun _ _ => fail stuck, batchDict := fun _ _ => fail stuck, note := fun e _ => e, fullName := fun _ => "", repr := fun _ => Q.fail stuck
  noneObj := 0, callable := fun _ => false, isTuple := fun _ => false, isClass := fun _ => false, isDict := fun _ => false, isIter := fun _ => false, items := fun _ => [], name := fun _ => Q.fail stuck, classOf := fun _ => Q.fail stuck, newOf := fun _ => Q.fail stuck
  partialOf := fun _ _ => Q.fail stuck, tuple := fun _ s => (0, s) }⟩
instance : Nonempty (GParts St) := ⟨{
  save := fun _ => fail stuck, memoPut := fun _ => fail stuck, text := fun _ => none, typeName := fun _ => "", fullName := fun _ => "", str := fun _ s => (0, s), repr := fun _ => Q.fail stuck, show' := fun _ => Q.fail stuck, showExc := fun _ => Q.fail stuck, opt := fun _ _ => Q.fail stuck, attr := fun _ _ => Q.fail stuck
  isAttrErr := fun _ => false, isImportErr := fun _ => false, noneObj := 0, sysModules := Q.fail stuck, isDict := fun _ => false, entries := fun _ _ => [], iter := fun _ => Q.fail stuck, next := fun _ => Q.fail stuck, getItem := fun _ _ => Q.fail stuck, imp := fun _ => Q.fail stuck
  which := fun _ _ _ => Q.fail stuck, ext := fun _ _ => Q.fail stuck, names := fun _ _ => Q.fail stuck, imports := fun _ => Q.fail stuck, pair := fun _ => none, fixImports := fun _ _ => Q.fail stuck, getattrObj := 0 }⟩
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
  note := withText
  fullName := typeN C
  repr := reprQ C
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
    if h = 9 then (.ok none, p, s)
    else if h = 8 then (.error (.py (.typeError "'NoneType' object is not callable")), p, s)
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
  fun w0 s0 =>
  let C := { C with depth := C.depth + 1, desc := see C s0 }
  let E := env C
  saveObj {
    boundary := boundary (callW C)
    pers := fun h o => savePersId E h o
    kind := fun o => match C.desc o with
      | .none => .none | .bool _ => .bool | .float .. => .float | .str .. => .str | .bytes _ => .bytes | .bytearray => .bytearray | .list => .list | .tuple _ => .tuple
      | .dict => .dict | .set => .set | .frozenset => .frozenset | .buffer .. => .buffer | .cls => (if (metaK C).isSome then .metaclass else .type) | .typ _ | .noneType | .glob _ _ true => .type | .fn => .function | .glob "builtins" _ _ => .other | .glob .. => .function | _ => .other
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
      else if f = 3998 then (.ok 7521, p, s)
      else if f = 3997 then (.ok 80000000, p, s)
      else if 90000000 ≤ f then (.ok f, p, s)
      else if f = 4000 then match a with
        | [.obj o] =>
          let (deep, s) := tick C "dt" o s
          if deep then (.error (.user 424242), p, s) else
          if kindJ (valueJ C (20001 + 10 * o)) = "raise" then (.error (boom "dt"), p, s) else (.ok (20001 + 10 * o), p, s)
        | _ => (.error stuck, p, s)
      else if 50000 ≤ f then
        let o := f - 50000
        let (deep, s) := tick C "rd" o s
        if a ≠ [] then (.error stuck, p, s) else if deep then (.error (.user 424242), p, s) else
        if kindJ (valueJ C (20000 + 10 * o)) = "raise" then (.error (boom "rex"), p, s) else (.ok (20000 + 10 * o), p, s)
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
    attr := fun o n p s => if C.desc o matches .inst ∧ flag C o n != .null then (if flag C o n == .str "raise" then .error (boom "lookup") else .ok none, p, s) else if C.desc o matches .inst ∧ n = "__reduce__" then (.ok (some (50000 + o)), p, s) else (.ok (if n = "__reduce_ex__" then (match C.desc o with | .encode => some 3999 | .glob .. => some 3998 | .noneNew => some 3997 | .part .. => some (90000000 + o) | _ => some (30000 + o)) else none), p, s)
    shape := fun v => if v = 7520 ∨ v = 7521 then .str else if 80000000 ≤ v then .tuple else match kindJ (valueJ C v) with | "str" => .str | "tuple" => .tuple | _ => .other
    saveType := fun o => match C.desc o with
      | .noneType => saveType (reduceF C) (globalF C) o (noneId C) 9001 9002 9003 9004 o
      | _ => saveType (reduceF C) (globalF C) 9000 9002 9001 9002 9003 9004 o
    saveGlobal := globalF C
    saveReduce := fun v o => reduceV C o v
    note := E.note
    fullName := fun v => if 20000 ≤ v ∧ v < 30000 then "int" else typeN C v } o ps w0 s0
/-- The number of None in the case, or one of its own -/
partial def noneId (C : Cfg) : Nat := ((List.range C.n).find? fun i => match C.desc i with | .none => true | _ => false).getD 9005
partial def clsId (C : Cfg) : Nat := ((List.range C.n).find? fun i => match C.desc i with | .cls => true | _ => false).getD 7540
partial def noneTId (C : Cfg) : Nat := ((List.range C.n).find? fun i => match C.desc i with | .noneType => true | _ => false).getD 7541
partial def strText (C : Cfg) (x : Nat) : Option Txt :=
  if 20000 ≤ x ∧ x < 30000 then (valueJ C x).getObjVal? "name" |>.toOption.map fun j => (j.getArr?.toOption.getD #[]).toList.map fun c => c.getNat?.toOption.getD 0
  else match C.desc x with | .str l _ => some l | _ => none
partial def newDesc (d : Desc) (s : St) : Nat × St := (s.fresh, { s with fresh := s.fresh + 1, extra := (s.fresh, d) :: s.extra })
partial def cpText (t : Txt) : String := String.ofList (t.map Char.ofNat)
/-- An attribute of the module `m` and of what is in it -/
partial def attrM (C : Cfg) (x : Nat) (t : Txt) : Option Nat :=
  let n := cpText t
  let num := fun (p e : String) => if n.startsWith p ∧ n.endsWith e then ((n.drop p.length).dropEnd e.length).toString.toNat? else none
  let glb := fun i => decide (i < C.n) && (match C.desc i with | .cls | .fn | .inst => true | _ => false)
  if x = 8000 then
    if n = "K" then some (clsId C) else if n = "F" then ((List.range C.n).find? fun i => match C.desc i with | .fn => true | _ => false) else if n = "N" then some 7553
    else match num "G" "" with
      | some i => if glb i then some i else none
      | none => match num "\u00c9" "" with
        | some i => if glb i then some i else none
        | none => match num "A" "" with
          | some i => if glb i then some (8200 + i) else none
          | none => match num "W" "" with | some i => if glb i then some 8999 else none | none => none
  else if 8200 ≤ x ∧ x < 8999 then
    if n = "B" ∨ n = s!"_A{x - 8200}__p" ∨ n = "__q__" then some (x - 8200) else if n = "C" then some x else none
  else none
partial def modAt (C : Cfg) (i : Nat) : String × String := match (C.glob.getObjVal? "mods").bind (·.getObjVal? "entries") with
  | .ok (.arr a) => match a[i]? with | some (.arr #[.str a, .str b]) => (a, b) | _ => ("", "")
  | _ => ("", "")
partial def modN (C : Cfg) : Nat := match (C.glob.getObjVal? "mods").bind (·.getObjVal? "entries") with | .ok (.arr a) => a.size | _ => 0
/-- The name of the entry, which is the same object as `K.__module__` for "m", and the entry of a name -/
partial def modName (C : Cfg) (i : Nat) : Nat := if (modAt C i).1 = "m" then 7530 else 7800 + i
partial def modIx (C : Cfg) (x : Nat) : Nat := if x = 7530 then ((List.range (modN C)).find? fun i => (modAt C i).1 = "m").getD 0 else x - 7800
partial def optG (C : Cfg) (x : Nat) (t : Txt) : Q St (Option Nat) := fun p s =>
  if 8100 ≤ x ∧ x < 8200 then
    let (n, k) := modAt C (x - 8100)
    if k = "M" then (.ok (attrM C 8000 t), p, s)
    else
      let s := { s with log := s.log.push (Json.arr #["get", toJson n, toJson (t)]) }
      if k = "raise" then (.error (boom "get"), p, s) else (.ok (if k = "wrong" then some 8999 else none), p, s)
  else if t = txt "__module__" then match C.desc x with
    | .cls => (.ok (C.kMod.map (modId ·)), p, s)
    | .fn => (.ok (C.fMod.map (modId ·)), p, s)
    | .glob m _ _ => (.ok (some (if m = "copyreg" then 7534 else if m = "functools" then 7535 else if m = "builtins" then 7529 else 7530)), p, s)
    | .typ _ => (.ok (some 7529), p, s)
    | .encode => (.ok (some 7528), p, s)
    | .noneType => (.ok (some 7529), p, s)
    | .inst => (.ok (C.kMod.map (modId ·)), p, s)
    | _ => (.ok none, p, s)
  else if t = txt "__qualname__" ∧ C.desc x matches .cls ∧ metaF C "qual" != .null then
    (if metaF C "qual" == .str "raise" then .error (boom "qual") else if metaF C "qual" == .str "hide" then .ok none else .ok (some 7560), p, s)
  else if t = txt "__name__" ∧ C.desc x matches .cls then (.ok (some 7531), p, s)
  else if t = txt "__qualname__" then
    let (x, s) := match C.desc x with
      | .cls => (7531, s) | .fn => (7532, s)
      | .glob _ n _ => (strId (txt n) 0, s)
      | .typ n => (strId (txt n) 0, s)
      | _ => (strId (txt "NoneType") 0, s)
    (.ok (some x), p, s)
  else if x = 7700 ∨ x = 7701 ∨ x = 7702 then
    (.ok ([("bytes", 7500), ("bytearray", 7501), ("set", 7502), ("frozenset", 7503), ("type", 7507), ("encode", 7504), ("getattr", 7551), ("__newobj__", 7554), ("__newobj_ex__", 7555), ("partial", 7556)].lookup (cpText t)), p, s)
  else (.ok (attrM C x t), p, s)
partial def gparts (C0 : Cfg) : GParts St := {
  save := fun o => saveF C0 o false
  memoPut := fun o w s => let r := memoPut first o w; (r.1, r.2, s)
  text := strText C0
  typeName := typeN C0
  fullName := fun x => if x = 7560 then longName else typeN C0 x
  -- there is one object for each text of one latin-1 character
  str := fun t s => (strId t (if t.length = 1 ∧ t.all (· < 256) then 0 else s.fresh), { s with fresh := s.fresh + 1 })
  repr := fun x => if x = 7712 then .pure "'__new__'" else match strText C0 x with
    | some t => (match C0.desc x with | .str _ r => .pure (if r = "" then "'" ++ cpText t ++ "'" else r) | _ => .pure ("'" ++ cpText t ++ "'"))
    | none => reprQ C0 x
  show' := fun x => match strText C0 x with | some t => .pure (cpText t) | none => .pure "__main__"
  showExc := fun e => match e with | .py e => .pure e.message | _ => .pure ""
  opt := optG C0
  attr := fun x t p s => match optG C0 x t p s with
    | (.ok (some y), r) => (.ok y, r)
    | (.ok none, r) => (.error (.py (.named "AttributeError" "")), r)
    | (.error e, r) => (.error e, r)
  isAttrErr := fun e => match e with | .py e => e.className == "AttributeError" | _ => false
  isImportErr := fun e => match e with | .py e => e.className == "ModuleNotFoundError" || e.className == "ValueError" | _ => false
  noneObj := 9005
  sysModules := fun p s => (.ok 7600, p, s)
  isDict := fun _ => ((C0.glob.getObjVal? "mods").bind (·.getObjVal? "exact")).toOption == some (.bool true)
  entries := fun _ _ => (List.range (modN C0)).map fun i => some (modName C0 i, if (modAt C0 i).2 = "None" then 9005 else 8100 + i)
  iter := fun _ p s => let r := newIt s (.fixed ((List.range (modN C0)).map (modName C0)) 0); (.ok r.1, p, r.2)
  next := fun it p s => match nextIt C0 it p s with | (.ok (some (some [x])), r) => (.ok (some x), r) | (.error e, r) => (.error e, r) | (_, r) => (.ok none, r)
  getItem := fun _ n p s =>
    let s := { s with log := s.log.push (Json.arr #["mod", toJson (modAt C0 (modIx C0 n)).1]) }
    if (modAt C0 (modIx C0 n)).2 = "getraise" then (.error (boom "mods"), p, s) else (.ok (if (modAt C0 (modIx C0 n)).2 = "None" then 9005 else 8100 + (modIx C0 n)), p, s)
  imp := fun m p s => match (strText C0 m).map cpText with
    | some "nomod" => (.error (.py (.named "ModuleNotFoundError" "No module named 'nomod'")), p, s)
    | some "m" => (.ok 8000, p, s)
    | some "copyreg" => (.ok 7700, p, s)
    | some "functools" => (.ok 7701, p, s)
    | some "builtins" => (.ok 7702, p, s)
    | some "_codecs" => (.ok 7702, p, s)
    | some "" => (.error (.py (.valueError "Empty module name")), p, s)
    | some x => if x = "__main__" then (.ok 8998, p, s) else (.error (.py (.named "ModuleNotFoundError" s!"No module named '{x}'")), p, s)
    | none => (.ok 8998, p, s)
  which := fun _ _ _ p s => (.error stuck, p, s)
  ext := fun m n p s =>
    let k := (strText C0 m).map cpText == some "m"
    let l := match C0.glob.getObjVal? "ext" with | .ok (.arr a) => a.toList | _ => []
    match l.find? fun e => match e with | .arr #[a, _] => k && (strText C0 n) == some (natsJ a) | _ => false with
    | some (.arr #[_, .str _]) => (.ok (some (.error (.py (.typeError "'str' object cannot be interpreted as an integer")))), p, s)
    | some (.arr #[_, c]) => (.ok (some (asLong (c.getInt?.toOption.getD 0))), p, s)
    | _ => (.ok none, p, s)
  names := fun m n p s =>
    let k := (strText C0 m).map cpText == some "m"
    let l := match C0.glob.getObjVal? "names" with | .ok (.arr a) => a.toList | _ => []
    match l.find? fun e => match e with | .arr #[a, _] => k && (strText C0 n) == some (natsJ a) | _ => false with
    | some (.arr #[a, v]) => (.ok (some (mapVal v (8400 + (l.findIdx fun e => match e with | .arr #[b, _] => a == b | _ => false)))), p, s)
    | _ => (.ok none, p, s)
  imports := fun m p s =>
    let k := (strText C0 m).map cpText
    if k = some "builtins" then (.ok (some (strId (txt "__builtin__") 0)), p, s)
    else if k = some "copyreg" then (.ok (some (strId (txt "copy_reg") 0)), p, s)
    else if k = some "m" then match C0.glob.getObjVal? "imports" with
      | .ok .null | .error _ => (.ok none, p, s)
      | .ok v => (.ok (some (mapVal v 8996)), p, s)
    else (.ok none, p, s)
  pair := fun x => if 8400 ≤ x ∧ x < 8900 then match C0.glob.getObjVal? "names" with
      | .ok (.arr a) => match a[x - 8400]? with | some (.arr #[_, .arr #[a, b]]) => some (mapVal a 8997, mapVal b 8997) | _ => none
      | _ => none
    else none
  fixImports := fun _ _ p s => (.error stuck, p, s)
  getattrObj := 7551 }
partial def natsJ (j : Json) : List Nat := match j with | .arr a => a.toList.map fun x => x.getNat?.toOption.getD 0 | _ => []
/-- A value in a table of _compat_pickle: a str, two values, or another object. -/
partial def mapVal (j : Json) (pair : Nat) : Nat := match j with
  | .str s => strId (txt s) 0
  | .arr _ => pair
  | _ => 8997
partial def globalF (C : Cfg) (o : Nat) (name : Option Nat) : Step St :=
  let P := gparts C
  let P := { P with which := whichModule P 1000, fixImports := fixImports P }
  saveGlobal P o name
partial def rparts (C : Cfg) : RParts St :=
  let E := env C
  let at_ := fun (s : St) => ({ C with desc := see C s } : Cfg)
  { save := fun o => saveF C o false, memoPut := E.memoPut, memoGet := E.memoGet, seen := E.seen
    batchList := fun it o => batchList E 1000000 it o, batchDict := fun it o => batchDict E 1000000 it o
    note := withText
    fullName := typeN C
    repr := reprQ C
    noneObj := noneId C
    callable := fun o => match C.desc o with | .typ _ | .encode | .cls | .noneType | .fn | .glob .. | .part .. | .noneNew => true | _ => false
    isTuple := fun o => match C.desc o with | .tuple _ => true | _ => false
    isClass := fun o => match C.desc o with | .typ _ | .cls | .noneType | .glob _ _ true => true | _ => false
    isDict := fun o => match C.desc o with | .dict => true | _ => false
    isIter := fun o => match C.desc o with | .iter => true | _ => false
    items := fun o => match C.desc o with | .tuple l => l | _ => []
    name := fun c p s => (.ok (match C.desc c with
      | .glob _ n _ => some (some n) | .typ n => some (some n) | .cls => some (some "K") | .fn => some (some "F") | .encode => some (some "encode") | .noneType => some (some "NoneType") | .noneNew => some (some "__new__") | _ => none), p, s)
    classOf := fun o p s => 
      let look := fun (o : Nat) (s : St) => match C.desc o, flag C o "cls" with
        | .inst, .str "raise" => (.error (boom "class"), s)
        | .inst, .str "attr" => (.ok none, s)
        | .inst, .null => (.ok none, s)
        | .inst, j => (.ok (some (refOf C j)), s)
        | _, _ => (.ok none, s)
      let r := getClass look (fun o => match C.desc o with | .inst => clsId C | .cls => (if (metaK C).isSome then 7543 else 7507) | .noneType => 7507 | _ => 7542) o s
      (r.1, p, r.2)
    newOf := fun c p s => (.ok (match C.desc c with | .cls => 7553 | _ => 7552), p, s)
    partialOf := fun l kw p s => match l with
      | f :: a =>
        let (t, s) := if a = [] then (C.empty, s) else newDesc (.tuple a) s
        let (d, s) := newDesc .dict s
        let s := { s with dicts := (d, (get0 s.dicts kw).filter Option.isSome) :: s.dicts }
        let (x, s) := newDesc (.part f t d) s
        (.ok x, p, s)
      | [] => (.error stuck, p, s)
    tuple := fun l s => if l = [] then (C.empty, s) else let _ := at_ s; newDesc (.tuple l) s }
partial def reduceL (C : Cfg) (o : Nat) (l : List Nat) : Step St := fun w s =>
  let C := { C with desc := see C s }
  saveReduce (rparts C) l o w s
partial def reduceF (C : Cfg) (o : Nat) (r : Red) : Step St := fun w s =>
  let typ := fun n => match n with | "bytes" => 7500 | "bytearray" => 7501 | "set" => 7502 | _ => 7503
  match r with
  | .empty t => reduceL C o [typ t, C.empty] w s
  | .encode d =>
    let (b, s) := newDesc (.str (d.map UInt8.toNat) "") s
    let (a, s) := newDesc (.tuple [b, 7505]) s
    reduceL C o [7504, a] w s
  | .ofBytes t d =>
    let (b, s) := newDesc (.bytes "") s
    let (a, s) := newDesc (.tuple [b]) s
    reduceL C o [typ t, a] w { s with datas := (b, d) :: s.datas }
  | .ofList t l =>
    let (b, s) := newDesc .list s
    let (a, s) := newDesc (.tuple [b]) s
    reduceL C o [typ t, a] w { s with lists := (b, l) :: s.lists }
  | .typeOf x => let (a, s) := newDesc (.tuple [x]) s; reduceL C o [7507, a] w s
/-- An object of a reducer's answer: a number, or a name -/
partial def refOf (C : Cfg) (j : Json) : Nat := match j with
  | .str "K" => clsId C
  | .str "bytearray" => 7501
  | .str "newobj" => 7554
  | .str "newobj_ex" => 7555
  | .str "NoneType" => noneTId C
  | j => j.getNat?.toOption.getD 0
partial def reduceV (C : Cfg) (o : Nat) (v : Nat) : Step St := fun w s =>
  match C.desc (v - 90000000) with
  | .part f a kw =>
    let (t, s) := newDesc (.tuple [f]) s
    let (st, s) := newDesc (.tuple [f, a, kw, noneId C]) s
    reduceL C o [7556, t, st] w s
  | _ =>
  if v = 80000000 then
    let (n, s) := (strId (txt "__new__") s.fresh, { s with fresh := s.fresh + 1 })
    let (t, s) := newDesc (.tuple [noneTId C, n]) s
    reduceL C o [7551, t] w s
  else
  let j := valueJ C v
  let get := fun k => (j.getObjVal? k).toOption.getD .null
  let (a, s) := match get "args" with
    | .arr l => if l.size = 0 then (C.empty, s) else newDesc (.tuple (l.toList.map (refOf C))) s
    | x => (refOf C x, s)
  let it := fun (k : String) (s : St) => match get k with
    | .null => (noneId C, s)
    | .obj m => match scriptIt (Json.mkObj [(k, Json.obj m)]) k with
      | some i => let r := newIt s i; (r.1, { r.2 with extra := (r.1, .iter) :: r.2.extra })
      | none => (noneId C, s)
    | x => (refOf C x, s)
  let (li, s) := it "li" s
  let (di, s) := it "di" s
  let one := fun k => match get k with | .null => noneId C | x => refOf C x
  let all := [refOf C (get "f"), a, one "state", li, di, one "set", noneId C]
  reduceL C o (all.take ((get "len").getNat?.toOption.getD 5)) w s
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
  let glob := (j.getObjVal? "glob").toOption.getD .null
  let mods : Array Json := match (glob.getObjVal? "mods").bind (·.getObjVal? "entries") with | .ok (.arr a) => a | _ => #[]
  let modOf := fun (k : String) => match (objs.find? fun o => kindJ o = k).bind fun o => (o.getObjVal? "mod").toOption with | some .null => none | some (.str x) => some x | _ => some "m"
  let kMod := match glob.getObjVal? "kmod" with | .ok .null => none | .ok (.str x) => some x | _ => some "m"
  let desc := fun o => if 2 ^ 60 ≤ o then Desc.str (strOf o) "" else if h : o < arr.size then arr[o] else if o = 7500 then Desc.typ "bytes" else if o = 7501 then .typ "bytearray" else if o = 7502 then .typ "set" else if o = 7503 then .typ "frozenset"
    else if o = 7507 then .typ "type" else if o = 7504 then .encode else if o = 7505 then .str (txt "latin1") "" else if o = 7520 then .str (txt "encode") "" else if o = 7521 then .str (txt "getattr") "" else if o = 7528 then .str (txt "_codecs") "" else if o = 7529 then .str (txt "builtins") ""
    else if o = 7530 then .str (txt "m") "" else if o = 7531 then .str (txt "K") "" else if o = 7532 then .str (txt "F") "" else if o = 7533 then .str (txt "nomod") "" else if o = 7536 then .str (txt ((glob.getObjVal? "long").bind (·.getStr?) |>.toOption.getD "")) "" else if o = 7543 then .typ "m.Meta" else if o = 7534 then .str (txt "copyreg") "" else if o = 7535 then .str (txt "functools") ""
    else if o = 8996 then .tuple [] else if o = 7540 then .cls else if o = 7541 then .noneType else if o = 7542 then .typ "function" else if o = 7551 then .glob "builtins" "getattr" false else if o = 7552 then .noneNew else if o = 7553 then .glob "m" "N" false
    else if o = 7554 then .glob "copyreg" "__newobj__" false else if o = 7555 then .glob "copyreg" "__newobj_ex__" false else if o = 7556 then .glob "functools" "partial" true
    else if 7800 ≤ o ∧ o < 7900 then .str (txt (((mods[o - 7800]?).bind fun e => match e with | .arr #[.str a, _] => some a | _ => none).getD "")) "" else if o = 7506 then .tuple [] else if o = 9005 then .none else .other
  let empty := ((List.range n).find? fun i => match desc i with | .tuple [] => true | _ => false).getD 7506
  let C : Cfg := { base := desc, desc := desc, n := n, empty := empty, script := ← field j "script", inModule := false, kMod := kMod, fMod := modOf "fn", glob := glob, objs := objs.toArray }
  let ix := objs.zipIdx
  let mut s : St := {
    lists := ix.filterMap fun (o, i) => if kindJ o = "list" then some (i, natsOf o "items") else none
    dicts := ix.filterMap fun (o, i) => if kindJ o = "dict" then some (i, (match o.getObjVal? "items" with | .ok (.arr a) => a.toList | _ => []).map fun e => match e with
      | Json.arr #[a, b] => some (a.getNat?.toOption.getD 0, b.getNat?.toOption.getD 0) | _ => none) else none
    sets := ix.filterMap fun (o, i) => if kindJ o = "set" ∨ kindJ o = "frozenset" then some (i, slotsJ ((o.getObjVal? "slots").toOption.getD .null)) else none
    datas := ix.filterMap fun (o, i) => if kindJ o = "bytes" ∨ kindJ o = "bytearray" ∨ kindJ o = "buffer" then some (i, unRle ((o.getObjVal? "data").toOption.getD .null)) else none
    slots := match j.getObjVal? "slots" with | .ok (.arr a) => a.toList.map slotsJ | _ => [] }
  let clsPid := (getBool j "clspid").toOption.getD false
  let clsRed := (getBool j "clsred").toOption.getD false
  let clsDt := (j.getObjVal? "clsdt").toOption.getD .null
  let via := (j.getObjVal? "via").toOption.getD .null
  let vk := (getStr via "kind").toOption.getD ""
  let vn := fun (n : String) => ((via.getObjVal? "names").bind (·.getObjVal? n)).bind (·.getStr?) |>.toOption
  let vp := (getStr via "where").toOption == some "P"
  let attrE : Exc := .py (.named "AttributeError" "ga")
  -- the method that the test defines, in P or in its base B
  let viaDef := fun (n : String) (dflt : Except Exc Nat) (p : Pub) (s : St) => match vn n with
    | none => (dflt, p, s)
    | some a =>
      let s := { s with log := s.log.push (Json.arr #["ga", toJson n]) }
      (if a = "has" then .ok (if n = "persistent_id" then 7 else if n = "reducer_override" then 6 else 1) else if a = "boom" then .error (boom "ga") else .error attrE, p, s)
  let cls : Classes := if vk = "__getattribute__" then (if vp then [(true, false), (false, false)] else [(false, false), (true, false)])
    else if vk = "__getattr__" then (if vp then [(false, true), (false, false)] else [(false, false), (false, true)]) else [(false, false), (false, false)]
  let plain := fun (n : String) (p : Pub) (s : St) => (if n = "reducer_override" then (if clsRed then .ok 6 else .error attrE, p, s)
    else match clsDt with
      | .bool true => (.ok 1, p, s)
      | .str "raise" => (.error (boom "dtl"), p, s)
      | .str "setraise" => (.error (boom "dtl"), { p with dispatch := some 1 }, s)
      | .str "setans" => (.ok 1, { p with dispatch := some 1 }, s)
      | .str "setattr" => (.error attrE, { p with dispatch := some 1 }, s)
      | _ => (.error attrE, p, s) : Except Exc Nat × Pub × St)
  let isAE : Exc → Bool := fun e => match e with | .py e => e.className == "AttributeError" | _ => false
  let generic := fun (n : String) (d : Option Nat) (sup : Bool) (x : Pub × St) => (match plain n x.1 x.2 with
    | (.ok v, x) => (if d.isNone then .ok (some v) else .error stuck, x)
    | (.error e, x) => (if sup ∧ isAE e then .ok none else .error e, x) : Except Exc (Option Nat) × Pub × St)
  let full := fun (n : String) (x : Pub × St) => (if vk = "__getattribute__" then (if (vn n).isSome then viaDef n (.error stuck) x.1 x.2 else plain n x.1 x.2)
    else match plain n x.1 x.2 with
      | (.error e, x) => if isAE e then viaDef n (.error attrE) x.1 x.2 else (.error e, x)
      | r => r : Except Exc Nat × Pub × St)
  let opt := fun (own : Bool) (n : String) (p : Pub) (s : St) => if own then optionalAttr cls generic full isAE n (p, s) else (.ok none, p, s)
  let hooks := fun (C : Cfg) (own : Bool) => ({
    self := 0
    getAttr := fun n p s =>
      if n ≠ "persistent_id" then (.error stuck, p, s)
      else if own ∧ vk = "__getattribute__" ∧ (vn n).isSome then match viaDef n (.error stuck) p s with
        | (.ok v, r) => (.ok (.obj v), r)
        | (.error e, r) => (.error e, r)
      else (.ok (match p.idAttr with
        | some 9 => .method 1 9
        | some 10 => .method 0 10
        | some v => .obj v
        | none => if clsPid ∧ own then .obj 7 else .method 0 99), p, s)
    optAttr := opt own
    save := fun o ps => saveF C o ps } : Hooks St)
  let mut w : W := { newPickler with pub := { newPickler.pub with has := false }, out := none }
  let mut qm := newTable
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
        (opt true "dispatch_table") w s
      w := w'; s := s'
      r := resJ (e.map fun _ => .null)
    else if k = "dump" ∧ ¬w.pub.has ∧ w.write.isSome then r := "skip"
    else if k = "dump" then
      let (e, w', s') := dumpMethod (dump (hooks C true) (← getNat op "o")) (callW C) "P" w s
      w := w'; s := s'
      fresh := match e with | .ok _ => true | _ => false
      r := resJ (e.map fun _ => .null)
      if let .error (.user _) := e then return deep
    else if k = "mdump" ∨ k = "mdumps" then
      let C := { C with inModule := true }
      let fix := (getBool op "fix").toOption.getD true
      let a := (op.getObjVal? "proto").toOption.getD .null
      let o ← getNat op "o"
      let pr := setProtocol (indexT a) (parg a) fix
      let cb := cbT ((getBool op "cb").toOption.getD false)
      if k = "mdump" then
        let (e, s') := moduleDump pr (setStream (lookT ((getStr op "file").toOption.getD "ok")) 0) cb (dump (hooks C false) o) (callW C) s
        s := s'; r := resJ (e.map fun _ => .null)
        if let .error (.user _) := e then return deep
      else
        let (e, s') := moduleDumps pr cb (dump (hooks C false) o) s
        s := s'; r := resJ (e.map rle)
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
    else if k = "getx" ∨ k = "setx" ∨ k = "delx" then
      let x ← getStr op "n"
      let miss : Exc := .py (.named "AttributeError" (if vk = "__getattr__" ∧ k = "getx" then "ga" else s!"'P' object has no attribute '{x}'"))
      if k = "getx" then
        let (e, _, _) := getattr (fun n w s => (match n with | .str n => (match s.attrs.lookup n with | some v => .ok v | none => .error miss) | _ => .error stuck, w.pub, s)) w (.str x) s
        r := resJ (e.map fun v => toJson v)
      else
        let v := if k = "setx" then (getNat op "v").toOption else none
        let (e, w', s') := setattr (fun n v w s => match n with
          | .str n => (match v with
            | some v => (.ok (), w, { s with attrs := (n, v) :: s.attrs.filter (·.1 ≠ n) })
            | none => if (s.attrs.lookup n).isSome then (.ok (), w, { s with attrs := s.attrs.filter (·.1 ≠ n) }) else (.error miss, w, s))
          | _ => (.error stuck, w, s)) w (.str x) v s
        w := w'; s := s'; r := resJ (e.map fun _ => .null)
    else if k = "qclear" then qm := clearTable qm
    else if ¬w.pub.has then r := "skip"
    else
      let H : Memos := fun p => if p = 0 then some w.pub.memo else if p = 1 then some qm else none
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
        let ph : PHeap := { cells := fun a => if a = 0 then some w.pub.memo else if a = 1 then some qm else none, own := fun p => (if p = 0 then some 0 else if p = 1 then some 1 else none, ()), next := 2 }
        let ph := if how = "q" then (match setMemoAt first ph 1 (.dict vals) with | (.ok _, h) => h | (.error _, h) => (setMemoAt first h 1 (.dict [])).2) else ph
        let who := if how = "qset" then 1 else 0
        let arg := if how = "delete" then MemoArg.delete else if how = "self" ∨ how = "qset" then .proxy (getMemo 0) else if how = "q" ∨ how = "qq" then .proxy (getMemo 1) else if how = "dict" then .dict vals else .other ((getStr op "name").toOption.getD "")
        let x := setMemoAt first ph who arg
        w := { w with pub := { w.pub with memo := (x.2.view 0).getD newTable } }
        qm := (x.2.view 1).getD newTable
        r := resJ (x.1.map fun _ => .null)
    out := out.push (Json.arr #[toJson k, r, toJson w.pub.fast, toJson w.pub.bin])
  if w.pub.has then out := out.push (memoJ C (proxyCopy w.pub.memo))
  out := out.push (memoJ C (proxyCopy qm))
  return Json.mkObj [("res", Json.arr out), ("log", Json.arr s.log)]
end PyLean.Pickle.CW
