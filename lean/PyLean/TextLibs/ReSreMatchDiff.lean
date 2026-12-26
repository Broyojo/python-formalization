import PyLean.DiffCore
import PyLean.TextLibs.ReSreMatch
import PyLean.TextLibs.ReSreCat

/-! `re.sre` difftest cases of `TextLibs/ReSreMatch.lean` and `TextLibs/ReSreCat.lean` (`difftest/textlibs_diff.py`,
`ReSre`, ops `live`, `cat` and `loc`): the match methods in a world of scripted objects. Every scripted `__index__`,
`__hash__`, `__buffer__` and `__release_buffer__` writes a line to a log, and may shorten or release the subject or add a
name to `groupindex`; CPython runs on objects with the same scripts, and the outcome and the log are compared. -/

namespace PyLean.TextLibs.Re.Sre.Live

open Lean PyLean PyLean.Diff PyLean.TextLibs.Re PyLean.TextLibs.Re.Sre PyLean.CoreLibs.Functools.Eff

def natList (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

/-- What a script does besides its result. -/
inductive Act where
  | nothing
  | cut (n : Nat)
  | free
  | name (k : String)

/-- The hashable keys that can be in `groupindex`. -/
inductive DKey where
  | str (s : List Nat)
  | int (v : Int)
  | flt
  deriving DecidableEq

/-- An argument object. -/
inductive KObj where
  | index (a : IArg) (act : Act)
  | key (k : DKey)
  /-- An instance of a class whose `__hash__` and `__eq__` are those of the name, after its action. -/
  | like (k : DKey) (act : Act)
  | noHash (e : PyExc) (act : Act)

/-- A `groupindex` value. -/
inductive GVal where
  | int (v : Int)
  | other

structure LS where
  subj : SObj
  gi : List (DKey × GVal)
  log : List String
  /-- What `__buffer__` of the subject does at each request; `none` raises. -/
  buf : List (Option Act)

def note (l : String) (s : LS) : LS := { s with log := l :: s.log }

def act (a : Act) (s : LS) : LS :=
  match a with
  | .nothing => s
  | .cut n => { s with subj := match s.subj with
      | .buf bs k nl c => if c = "bytearray" ∨ c = "BF" then .buf (bs.take n) k nl c else .buf bs k nl c
      | o => o }
  | .free => { s with subj := match s.subj with
      | .buf _ _ _ "memoryview" => .badbuf "memoryview" (.ok [])
      | o => o }
  | .name k => if s.gi.any (·.1 = .str (k.toList.map Char.toNat)) then s
    else { s with gi := s.gi ++ [(.str (k.toList.map Char.toNat), .int 0)] }

def dfltRef : Ref := 2
def keyRef (i : Nat) : Ref := 3 * i + 4
def valRef (i : Nat) : Ref := 3 * i + 5
def objRef (i : Nat) : Ref := 3 * i + 3

def live (objs : Array KObj) (named : Bool) : MWorld LS where
  none := 0
  zero := 1
  isIndex r s :=
    if r = 1 then true
    else if r % 3 = 0 then match objs[r / 3 - 1]? with
      | some (.index ..) => true
      | _ => false
    else if r % 3 = 1 then match s.gi[(r - 4) / 3]? with
      | some (.int _, _) => true
      | _ => false
    else false
  index r s :=
    if r = 1 then (.ok 0, s)
    else if r % 3 = 0 then match objs[r / 3 - 1]? with
      | some (.index (.int v) _) => (.ok v, s)
      | some (.index a x) => (numberIndex a, act x (note "index" s))
      | _ => (.error .modelFuel, s)
    else match s.gi[(r - 4) / 3]? with
      | some (.int v, _) => (.ok v, s)
      | _ => (.error .modelFuel, s)
  lookup := if named then some (fun r s =>
      let find (k : DKey) (s : LS) : Py (Option Ref) × LS := (.ok ((s.gi.findIdx? (·.1 = k)).map valRef), s)
      if r % 3 = 0 then match objs[r / 3 - 1]? with
        | some (.key k) => find k s
        | some (.like k x) => find k (act x (note "hash" s))
        | some (.noHash e x) => (.error e, act x (if e.className = "ValueError" then note "hash" s else s))
        | _ => (.error .modelFuel, s)
      else match s.gi[(r - 4) / 3]? with
        | some (k, _) => find k s
        | none => (.error .modelFuel, s)) else none
  intVal r := if r % 3 = 2 then some ((r - 5) / 3 : Nat) else none
  next i s := s.gi[i]?.map fun _ => (i + 1, keyRef i, 0)
  insert d k _ v s := (.ok (d ++ [(k, v)]), s)
  strNone := false
  subject s :=
    match s.subj with
    | .buf bs k n "BF" =>
      let s := note "buf" s
      match s.buf with
      | none :: l => (.badbuf "BF" (.ok []), { s with buf := l })
      | some a :: l =>
        let s := act a { s with buf := l }
        (match s.subj with
          | .buf bs k n c => .buf bs k n c
          | o => o, s)
      | [] => (.buf bs k n "BF", s)
    | o => (o, s)
  release s := match s.subj with
    | .buf _ _ _ "BF" => note "release" s
    | _ => s
  zero_isIndex _ := rfl
  zero_index _ := rfl

/-- The `int` values of `groupindex` are read through the state: `intVal` of `live` gives the position of the value. -/
def fixVals (W : MWorld LS) (vals : List GVal) : MWorld LS :=
  { W with intVal := fun r => (W.intVal r).bind fun i => match vals[i.toNat]? with
      | some (.int v) => some v
      | some .other => none
      | none => some 0 }

def encItem (dfltIsNone : Bool) : Item → Json
  | .obj 0 => Json.null
  | .obj _ => if dfltIsNone then Json.null else Json.mkObj [("d", toJson true)]
  | .val v =>
    let mk (l : List Nat) (b : Bool) : Json := Json.mkObj [("s", toJson l), ("b", toJson b),
      ("id", toJson (if l.length < 2 then "x" else if v.id = .subject then "subject" else "x"))]
    match v.o with
    | .str cs _ _ => mk cs false
    | .buf bs _ _ _ => mk bs true
    | .badbuf c _ | .other c => Json.mkObj [("o", toJson c)]

def outL {α : Type} (enc : LS → α → Json) (r : Py α × LS) : Json :=
  match r.1 with
  | .ok v => Json.mkObj [("ok", Json.arr #[enc r.2 v, toJson r.2.log.reverse])]
  | .error e => Json.mkObj [("exc", toJson ("; ".intercalate (e.className :: r.2.log.reverse))), ("msg", toJson e.message)]

def decAct (j : Json) : Except String Act := do
  match j with
  | .null => return .nothing
  | _ =>
    if let .ok v := j.getObjVal? "cut" then return .cut (← v.getNat?)
    if let .ok v := j.getObjVal? "name" then return .name (← v.getStr?)
    return .free

def decDKey (j : Json) : Except String DKey := do
  if let .ok v := j.getObjVal? "s" then return .str (← natList v)
  if let .ok v := j.getObjVal? "i" then return .int (← v.getInt?)
  return .flt

def decKObj (iarg : Json → Except String IArg) (j : Json) : Except String KObj := do
  let x ← match j.getObjVal? "act" with
    | .ok a => decAct a
    | .error _ => pure .nothing
  if let .ok v := j.getObjVal? "key" then return .key (← decDKey v)
  if let .ok v := j.getObjVal? "like" then return .like (← decDKey v) x
  if let .ok _ := j.getObjVal? "unh" then
    return .noHash (.typeError "cannot use 'list' as a dict key (unhashable type: 'list')") .nothing
  if let .ok v := j.getObjVal? "hraise" then return .noHash (.valueError (← v.getStr?)) x
  return .index (← iarg j) x

/-- The op `live`: `m` is the match object that the engine model found. -/
def runLive (iarg : Json → Except String IArg) (m : MObj) (j : Json) : Except String Json := do
  let meth ← getStr j "meth"
  let objs ← (← (← field j "args").getArr?).toList.mapM (decKObj iarg)
  let gi ← (← (← field j "lgi").getArr?).toList.mapM fun x => do
    let k ← decDKey (← x.getArrVal? 0)
    let v ← x.getArrVal? 1
    return (k, match v.getInt? with
      | .ok n => GVal.int n
      | .error _ => .other)
  let buf ← (← (← field j "buf").getArr?).toList.mapM fun x => do
    if let .ok "raise" := x.getStr? then return none
    return some (← decAct x)
  let dn ← getBool j "dnone"
  let W := fixVals (live objs.toArray (!gi.isEmpty)) (gi.map (·.2))
  let s : LS := ⟨m.string, gi, [], buf⟩
  let refs := (List.range objs.length).map objRef
  let one := refs.head?
  let dflt := if dn then W.none else dfltRef
  let item := encItem dn
  let int (_ : LS) (i : Int) : Json := toJson i
  match meth with
  | "start" => return outL int (startE W m.mark one s)
  | "end" => return outL int (endE W m.mark one s)
  | "span" => return outL (fun _ p => Json.arr #[toJson p.1, toJson p.2]) (spanE W m.mark one s)
  | "group" => return outL (fun _ g => match g with
      | .one i => item i
      | .tuple l => Json.mkObj [("t", Json.arr (l.map item).toArray)]) (groupE W m.mark refs s)
  | "getitem" => return outL (fun _ => item) (getsliceE W m.mark one W.none s)
  | "groups" => return outL (fun _ l => Json.arr (l.map item).toArray) (groupsE W m.mark dflt s)
  | "groupdict" =>
    let keyJ (s : LS) (r : Ref) : Json := match s.gi[(r - 4) / 3]? with
      | some (.str k, _) => Json.mkObj [("s", toJson k)]
      | some (.int v, _) => Json.mkObj [("i", toJson v)]
      | _ => Json.mkObj [("f", toJson true)]
    return outL (fun s d => Json.arr (d.map fun p => Json.arr #[keyJ s p.1, item p.2]).toArray)
      (groupdictE W 200 m.mark dflt s)
  | o => throw s!"unknown method {o}"

/-- The locale of the case: the three C functions on 0 to 255, as `ctypes` read them. -/
def decLoc (j : Json) : Except String CLoc := do
  let ints (k : String) : Except String (Array Int) := do (← (← field j k).getArr?).mapM Json.getInt?
  let a ← ints "alnum"
  let l ← ints "lower"
  let u ← ints "upper"
  return ⟨fun c => a.getD c.toNat 0, fun c => l.getD c.toNat c, fun c => u.getD c.toNat c⟩

/-- The ops `cat` and `loc`: one character against `CATEGORY` or `LITERAL_LOC_IGNORE`. -/
def runCat (j : Json) : Except String Json := do
  let L ← decLoc (← field j "loc")
  let chs ← natList (← field j "chs")
  let code ← getNat j "code"
  let f := if (← getStr j "op") == "cat" then sreCategoryL L code else charLocIgnoreL L code
  return Json.mkObj [("ok", toJson (chs.map f))]

end PyLean.TextLibs.Re.Sre.Live
