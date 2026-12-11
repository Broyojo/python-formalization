import PyLean.DiffCore
import PyLean.Pickle.UBuild
import PyLean.Pickle.UMore

/-!
Difftest handler for `load_build`, `load_readonly_buffer`, `_Unpickler.__init__` and `_loads`
over scripted objects (`"fn": "bld"`, `difftest/pickle_bld_diff.py`).

Values: an int `n` is object `n` (`0` is `None`; `1`-`12` scripted objects, `30`/`31`
iterators over the case's pair lists, `60` the scripted `__dict__`, `70`/`72` the `sys.intern`
replacements), `20`/`21` the tuples `(O2, O3)`/`(O2, O3, O4)`, `{"s"}` a `str`, `{"b"}`
bytes, `{"ba"}` a bytearray, `{"i": k}` the int `k` (object `1000 + k`). A `memoryview` is
`.tup [.bytes b, .obj readonly, .obj origin]`.
-/

namespace PyLean.Pickle.U

open Lean PyLean PyLean.Diff PyLean.Pickle

def bvDec (j : Json) : UV :=
  match j.getNat? with
  | .ok 20 => .tup [.obj 2, .obj 3]
  | .ok 21 => .tup [.obj 2, .obj 3, .obj 4]
  | .ok n => .obj n
  | .error _ =>
    let nats : String → List Nat := fun k =>
      ((j.getObjVal? k).toOption.bind fun a => (a.getArr?).toOption).getD #[] |>.toList.filterMap fun x => (x.getNat?).toOption
    if (j.getObjVal? "s").isOk then .str (nats "s")
    else if (j.getObjVal? "b").isOk then .bytes ((nats "b").map Nat.toUInt8)
    else if (j.getObjVal? "ba").isOk then .bytearray 0 ((nats "ba").map Nat.toUInt8)
    else .obj (1000 + ((j.getObjVal? "i").toOption.bind fun x => (x.getNat?).toOption).getD 0)

def bvEnc : UV → Json
  | .obj n => if n ≥ 1000 then Json.mkObj [("i", toJson (n - 1000))] else toJson n
  | .str s => Json.mkObj [("s", toJson s)]
  | .bytes b => Json.mkObj [("b", toJson (b.map UInt8.toNat))]
  | .bytearray _ b => Json.mkObj [("ba", toJson (b.map UInt8.toNat))]
  | .tup [.bytes b, .obj ro, .obj _] => Json.mkObj [("mv", Json.arr #[toJson (ro == 1), toJson (b.map UInt8.toNat)])]
  | .tup l => if l.length = 2 then toJson (20 : Nat) else if l.length = 3 then toJson (21 : Nat) else toJson (99 : Nat)
  | _ => toJson (99 : Nat)

def isO (v : UV) : Bool := match v with | .obj n => (1 ≤ n ∧ n ≤ 12) || n = 70 || n = 72 | _ => false

def tnB : UV → String
  | .obj 0 => "NoneType"
  | .obj n => if (1 ≤ n ∧ n ≤ 12) then "O" else if n = 70 ∨ n = 72 then "Fn" else if n = 60 then "DD"
      else if n = 30 ∨ n = 31 then "It" else if n ≥ 1000 then "int" else "?"
  | .str _ => "str"
  | .bytes _ => "bytes"
  | .bytearray _ _ => "bytearray"
  | .tup _ => "tuple"
  | _ => "?"

structure BSpec where
  pre : String := "none"
  ret : Option Json := some (toJson (0 : Nat))
  exc : String × String := ("KeyError", "k")

def getBSpec (j : Json) : BSpec :=
  let ret := match j.getObjVal? "ret" with
    | .ok Json.null | .error _ => none
    | .ok v => some v
  let exc := match (j.getObjVal? "exc").toOption.bind fun a => (a.getArr?).toOption with
    | some #[a, b] => ((a.getStr?).toOption.getD "KeyError", (b.getStr?).toOption.getD "k")
    | _ => ("KeyError", "k")
  { pre := (getStr j "pre").toOption.getD "none", ret, exc }

def mkExcB (e : String × String) : PyExc :=
  if e.1 = "KeyError" then .named "KeyError" ("'" ++ e.2 ++ "'") else .named e.1 e.2

/-- The pre actions on `self` (`u`, the unpickler with list `sid` as `self.stack`). -/
def preB (pre : String) : UM Unit := fun s =>
  if pre = "pop" then
    match s.list s.sid with
    | _ :: r => .ok () { s with lists := setList s.sid r s.lists }
    | [] => .ok () s
  else if pre = "newstack" then
    .ok () { s with lists := s.lists ++ [(s.fresh, [])], sid := s.fresh, fresh := s.fresh + 1 }
  else if pre = "push" then .ok () { s with lists := setList s.sid (.obj 9 :: s.list s.sid) s.lists }
  else if pre = "intern" then .ok () { s with proto := 7 }
  else .ok () s

/-- The scripted callback: logs, runs its pre action on its first call, returns the raw answer. -/
def cbB (spec : String → BSpec) (name : String) (args : List UV) : UM Json := fun s =>
  let s1 := { s with cblog := s.cblog ++ [(name, args)] }
  let sp := spec name
  let first := (s1.cblog.filter (·.1 == name)).length == 1
  match (if first then preB sp.pre s1 else .ok () s1) with
  | .error e s2 => .error e s2
  | .ok _ s2 =>
    match sp.ret with
    | some v => .ok v s2
    | none => .error (mkExcB sp.exc) s2

def nameCode (nm : List Nat) : Nat :=
  if nm = nameSetstate then 1 else if nm = nameDict then 2 else if nm = nameItems then 3
  else if nm = nameReadline then 4 else 5

def nameStr (nm : List Nat) : String := String.ofList (nm.map Char.ofNat)

def runB (j : Json) : Except String Json := do
  let op ← getStr j "op"
  let cbsJ := (j.getObjVal? "cbs").toOption
  let spec : String → BSpec := fun k =>
    match cbsJ.bind (fun c => (c.getObjVal? k).toOption) with
    | some sp => getBSpec sp
    | none => {}
  let cb := cbB spec
  let pairsJ := ((j.getObjVal? "pairs").toOption.bind fun a => (a.getArr?).toOption).getD #[]
  let pairs : List (List UV) := pairsJ.toList.map fun l =>
    ((l.getArr?).toOption.getD #[]).toList.map fun p => .tup (((p.getArr?).toOption.getD #[]).toList.map bvDec)
  let stackJ := ((j.getObjVal? "stack").toOption.bind fun a => (a.getArr?).toOption).getD #[]
  let s0 : US := { lists := [(0, (stackJ.toList.map bvDec).reverse)], fresh := 1 }
  let ga : UV → List Nat → UM UV := fun x nm =>
    if isO x then (do let v ← cb s!"ga{nameCode nm}" [x]; pure (bvDec v))
    else fun s => .error (attributeError s!"'{tnB x}' object has no attribute '{nameStr nm}'") s
  let call : UV → List UV → UM UV := fun f a =>
    if isO f then (do let v ← cb "call" (f :: a); pure (bvDec v))
    else fun s => .error (.typeError s!"'{tnB f}' object is not callable") s
  let iterOf : UV → UM UV := fun x =>
    match x with
    | .obj 30 | .obj 31 => pure x
    | .obj 60 => pure (.obj 61)
    | _ => if isO x then (do let v ← cb "iter" [x]; pure (bvDec v))
      else fun s => .error (.typeError s!"'{tnB x}' object is not iterable") s
  let B : BEnv := {
    ga := ga
    isAttr := fun e => e.className == "AttributeError" || e.className == "MyAttr"
    call := call
    isTuple := fun x s => .ok (match x with | .tup _ => true | _ => false) s
    len := fun x s => .ok (match x with | .tup l => l.length | _ => 0) s
    unpack2 := fun x s => match x with
      | .tup [a, b] => .ok (a, b) s
      | .tup l => if l.length < 2 then .error (.valueError s!"not enough values to unpack (expected 2, got {l.length})") s
        else .error (.valueError s!"too many values to unpack (expected 2, got {l.length})") s
      | _ => .error (.typeError "cannot unpack") s
    truth := fun x => match x with
      | .obj 0 | .obj 60 => pure false
      | .obj 30 | .obj 31 => pure true
      | .obj n => if isO x then (do let v ← cb "bool" [x]; pure ((v.getNat?).toOption.getD 0 ≠ 0))
        else pure (n ≠ 1000)
      | .tup l => pure (l ≠ [])
      | .str t => pure (t ≠ [])
      | _ => pure true
    iterOf := iterOf
    nextOf := fun it => match it with
      | .obj 30 | .obj 31 => fun s =>
        let n := match it with | .obj k => k | _ => 0
        let k := (s.cblog.filter fun p => p.1 == "next" && (match p.2 with | [.obj m] => m == n | _ => false)).length
        match cb "next" [it] s with
        | .error e s1 => .error e s1
        | .ok _ s1 => .ok ((pairs.getD (n - 30) [])[k]?) s1
      | _ => pure none
    exactStr := fun x => match x with | .str _ => true | _ => false
    setItem := fun d k v =>
      if d matches .obj 60 then (do let _ ← cb "set" [d, k, v]; pure ())
      else fun s => .error (.typeError s!"'{tnB d}' object does not support item assignment") s
    setAttr := fun x k v =>
      match k with
      | .str _ => if isO x then (do let _ ← cb "attr" [x, k, v]; pure ()) else fun s => .error (.typeError "setattr") s
      | _ => fun s => .error (.typeError s!"attribute name must be string, not '{tnB k}'") s
    internOf := fun s => if s.proto = 7 then .obj 72 else .obj 70 }
  let R : RBEnv := {
    mview := fun x => match x with
      | .bytes b => pure (.tup [.bytes b, .obj 1, .obj 0])
      | .bytearray _ b => pure (.tup [.bytes b, .obj 0, .obj 0])
      | .obj 11 => (do let _ ← cb "buf" [x]; pure (.tup [.bytes [0x61, 0x62], .obj 1, .obj 11]))
      | _ => fun s => .error (.typeError s!"memoryview: a bytes-like object is required, not '{tnB x}'") s
    readonly := fun m => match m with | .tup [_, .obj 1, _] => true | _ => false
    toro := fun m => match m with
      | .tup [b, _, o] => pure (.tup [b, .obj 1, o])
      | _ => pure m
    release := fun m => match m with
      | .tup [_, _, .obj 11] => fun s => match cb "rel" [.obj 11] s with
        | .ok _ s1 => .ok () s1
        | .error _ s1 => .ok () s1
      | _ => pure () }
  let I : InitEnv := { iterOf := iterOf, ga := ga }
  let bufs : Option UV := match j.getObjVal? "bufs" with
    | .ok Json.null | .error _ => none
    | .ok v => some (bvDec v)
  let fld : String → UV := fun k => bvDec ((j.getObjVal? k).toOption.getD (toJson (0 : Nat)))
  let F0 : Nat → UM (Option (UM (Option UV))) := fun _ => pure none
  let _ := F0
  let unitH : UM Unit → Option (UM (Option UV)) := fun h => some (do h; pure none)
  let disp (F : File) : Dispatch := fun b =>
    if b = 0x28 then unitH uLoadMark
    else if b = 0x2e then some (do let v ← uLoadStop; pure (some v))
    else if b = 0x42 then unitH (uLoadBinbytes F)
    else if b = 0x43 then unitH (uLoadShortBinbytes F)
    else none
  let out : EStateM.Result PyExc US Json → Json := fun r =>
    let (rj, s) : Json × US := match r with
      | .ok v s => (Json.mkObj [("ok", v)], s)
      | .error e s => (Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)], s)
    let sl := if op = "loads" ∨ op = "init" then s.list 0 else s.stack
    Json.mkObj [("r", rj),
      ("log", Json.arr (s.cblog.map fun p => Json.arr #[toJson p.1, Json.arr (p.2.map bvEnc).toArray]).toArray),
      ("stack", Json.arr (sl.reverse.map bvEnc).toArray),
      ("proto", toJson (if op = "loads" ∨ op = "init" then 0 else s.proto))]
  let r : EStateM.Result PyExc US Json :=
    if op = "build" then
      match uLoadBuild B 1000 s0 with
      | .ok _ s => .ok Json.null s
      | .error e s => .error e s
    else if op = "rob" then
      match uLoadReadonlyBuffer R s0 with
      | .ok _ s => .ok Json.null s
      | .error e s => .error e s
    else if op = "init" then
      match uInit I (fld "file") (fld "fix") (fld "enc") (fld "errs") bufs s0 with
      | .ok u s => .ok (Json.arr #[(match u.buffers with | none => Json.null | some b => bvEnc b), bvEnc u.readline,
          bvEnc u.read, bvEnc u.encoding, bvEnc u.errors, bvEnc u.fix, toJson (0 : Nat), toJson (0 : Nat)]) s
      | .error e s => .error e s
    else
      let isStr : UV → UM Bool := fun x s => .ok (match x with | .str _ => true | _ => false) s
      let bio : UV → UM Bytes := fun x s => match x with
        | .bytes b => .ok b s
        | .bytearray _ b => .ok b s
        | _ => .error (.typeError s!"a bytes-like object is required, not '{tnB x}'") s
      match uLoads isStr bio iterOf (fun F _ => uLoad F true "_Unpickler" (disp F) 1000) (fld "data") (fld "fix")
          (fld "enc") (fld "errs") bufs s0 with
      | .ok v s => .ok (bvEnc v) s
      | .error e s => .error e s
  return out r

end PyLean.Pickle.U
