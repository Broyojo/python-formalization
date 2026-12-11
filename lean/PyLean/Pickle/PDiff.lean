import PyLean.DiffCore
import PyLean.Pickle.PAtoms

/-!
Difftest handler for the `_Framer` and `_Pickler` methods over a scripted file and scripted
callbacks (`"fn": "pkl"`, `difftest/pickle_pkl_diff.py`).

The case gives `op`, the frame (`null` or its bytes; the `BytesIO` has id 0), the memo
(`[oid, idx]` pairs), `proto`, `bin`, `fast`, `inited`, the file (`fw`: the `pre` action it
runs on its first call, and the call index at which it raises), and one spec per callback
name (`pre` on that name's first call, then `ret` or `exc`). Objects are numbered as in the
Python script. The answer is the result or exception (with its notes), the log of file
writes and callback calls, the frame (its bytes, and whether it is still the first
`BytesIO`), the memo, `proto` and `fast`.
-/

namespace PyLean.Pickle.P

open Lean PyLean PyLean.Diff PyLean.Pickle

/-- A scripted callback: `pre` runs on the first call of that name, then `ret` or `exc`. -/
structure CbSpec where
  pre : String := "none"
  ret : Option Nat := some 0
  exc : String × String := ("KeyError", "k")

def getCb (j : Json) : Except String CbSpec := do
  let pre := (getStr j "pre").toOption.getD "none"
  match j.getObjVal? "ret" with
  | .ok Json.null | .error _ =>
    let e ← field j "exc"
    return { pre, ret := none, exc := ((← getStr e "exc"), (← getStr e "msg")) }
  | .ok v => return { pre, ret := some (← v.getNat?) }

/-- The number of earlier log entries with this name. -/
def calls (s : PS) (name : String) : Nat := (s.log.filter (·.1 == name)).length

def bytesNats (d : Bytes) : List Nat := d.map UInt8.toNat

/-- What a callback or the file runs on its first call (`w` is the file's `write` for the
re-entrant framer calls): `pickler.clear_memo()`, `fast = 1`, `proto = 4`, `framer.write(b'Z')`,
`framer.commit_frame(force=True)`, `framer.start_framing()`, `self.reducer_override = R2`
(`ro` 2), `objs[2].__class__ = O2` (`cls2`), `P.dispatch[O] = D` (`disp`), `self.memo = {}`
(a new `dict` 1000, the old one kept as user code holds it). -/
def preRun (w : FileW) : String → PM Unit
  | "clear" => pClearMemo
  | "fast" => fun s => .ok () { s with fast := true }
  | "proto4" => fun s => .ok () { s with proto := 4 }
  | "fwrite" => fWrite w [0x5a]
  | "commit" => fCommit w true
  | "start" => fStart
  | "setro" => fun s => .ok () { s with user := ("ro", 2) :: s.user }
  | "setcls" => fun s => .ok () { s with user := ("cls2", 1) :: s.user }
  | "setdisp" => fun s => .ok () { s with user := ("disp", 1) :: s.user }
  | "rebindmemo" => fun s => .ok () { s with dicts := (s.memoId, s.memo) :: s.dicts, memoId := 1000, memo := [] }
  | _ => fun s => .ok () s

/-- The file's `write`: log, then (on its first call) the `pre` action, which may re-enter the
pickler with an inner `write` that does not run `pre`; raise at call `raiseAt`. -/
def fileW (pre : String) (raiseAt : Option Nat) (exc : String × String) : Nat → FileW
  | 0, d, s =>
    let k := calls s "w"
    let s := { s with log := s.log ++ [("w", bytesNats d)] }
    if raiseAt = some k then .error ⟨.named exc.1 exc.2, [], []⟩ s else .ok () s
  | depth + 1, d, s =>
    let k := calls s "w"
    let s := { s with log := s.log ++ [("w", bytesNats d)] }
    let inner := fileW pre raiseAt exc depth
    let r : EStateM.Result PErr PS Unit := if k ≠ 0 then .ok () s else preRun inner pre s
    match r with
    | .error e s1 => .error e s1
    | .ok _ s1 => if raiseAt = some k then .error ⟨.named exc.1 exc.2, [], []⟩ s1 else .ok () s1

/-- A scripted callback run: log `name` with `args`, `pre` on the first call, then answer. -/
def cbRun (fw : FileW) (sp : CbSpec) (name : String) (args : List Nat) : PM Nat := fun s =>
  let k := calls s name
  let s := { s with log := s.log ++ [(name, args)] }
  let r : EStateM.Result PErr PS Unit := if k ≠ 0 then .ok () s else preRun fw sp.pre s
  match r with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    match sp.ret with
    | some v => .ok v s1
    | none => .error ⟨.named sp.exc.1 sp.exc.2, [], []⟩ s1

/-! ## The objects of the script -/

/-- Floats by id. -/
def floatOf (o : Nat) : Binary64.F64 :=
  Binary64.F64.ofBits (match o with
    | 20 => 0x3FF8000000000000 | 21 => 0x8000000000000000 | 22 => 0x7E37E43C8800759C
    | _ => 0x7FF8000000000000)

def tyOf (o : Nat) : Nat :=
  if o = 0 then 70 else if 20 ≤ o ∧ o ≤ 23 then 71 else if 2 ≤ o ∧ o ≤ 6 then 50
  else if o = 50 ∨ o = 31 ∨ o = 78 ∨ o = 79 then 51 else if o = 30 ∨ o = 32 ∨ (33 ≤ o ∧ o ≤ 35) then 72
  else if o = 42 then 74 else if (40 ≤ o ∧ o ≤ 46) ∨ o = 48 then 73
  else if o = 7 then 75 else if o = 9 then 79 else if o = 49 then 80 else 76

/-- `type(obj)` in a state: object 2 has class `O2` (78) once user code assigned it. -/
def tyAt (s : PS) (o : Nat) : Nat := if o = 2 ∧ s.user.lookup "cls2" = some 1 then 78 else tyOf o


def tnameOf (o : Nat) : String :=
  if o = 0 then "NoneType" else if o = 1 then "NotImplementedType" else if 20 ≤ o ∧ o ≤ 23 then "float" else if 2 ≤ o ∧ o ≤ 6 then "O"
  else if o = 50 ∨ o = 31 ∨ o = 78 ∨ o = 79 then "Meta" else if o = 30 ∨ o = 32 ∨ (33 ≤ o ∧ o ≤ 35) then "str"
  else if o = 42 then "int" else if o = 45 ∨ o = 52 ∨ o = 53 then "TS" else if (40 ≤ o ∧ o ≤ 46) ∨ o = 48 then "tuple" else if o = 7 then "Red"
  else if o = 9 then "OC" else if o = 49 then "dict" else "?"

def tnameAt (s : PS) (o : Nat) : String := if tyAt s o = 78 then "O2" else tnameOf o

def tupItems (o : Nat) : List Nat :=
  match o with
  | 40 => [2, 3] | 41 => [2] | 43 => [2, 3, 4, 5, 6, 2, 3] | 44 => [2, 3, 4, 5, 6, 2] | 48 => [2, 40, 49]
  | 45 => [2, 3, 4, 5, 6] | 52 => [2, 40, 49] | 53 => [2, 3]
  | _ => []

/-- The `tuple` subclass `TS` whose `__iter__` is a generator running the scripted `next`
before each item. -/
def isTS (o : Nat) : Bool := o = 45 ∨ o = 52 ∨ o = 53

/-- The static iterables of the container ops, by id (`tuple`s, `list`s, pairs, `set`s, dict
item views). -/
def cSeq (o : Nat) : List Nat :=
  match o with
  | 101 => [2] | 102 => [2, 3, 4] | 103 => [2, 3, 4, 5]
  | 110 => [2, 3, 4] | 111 => [2] | 113 => [2, 3, 4, 5, 6]
  | 134 => [30, 200] | 135 => [42, 201] | 136 => [30, 200, 201]
  | 138 => [134, 136] | 139 => [134, 135]
  | 140 | 141 => [200, 201, 202]
  | 150 => [151, 152] | 151 => [30, 200] | 152 => [42, 201]
  | 155 => [156] | 156 => [54, 200]
  | _ => []

/-- `_T(obj)` of the container ops' objects. -/
def cTname (o : Nat) : String :=
  if o = 46 ∨ (101 ≤ o ∧ o ≤ 103) then "tuple" else if 110 ≤ o ∧ o ≤ 113 then "list"
  else if 130 ≤ o ∧ o ≤ 132 then "dict" else if o = 140 ∨ o = 142 then "set"
  else if o = 141 ∨ o = 143 then "frozenset" else if o = 0 then "NoneType" else "?"

/-- An iterator's position: the latest user entry `("cpos", 1000 * it + k)`. -/
def cPos (s : PS) (it : Nat) : Nat :=
  match s.user.find? (fun e => e.1 == "cpos" && e.2 / 1000 == it) with
  | some e => e.2 % 1000
  | none => 0

def cSet (it k : Nat) (s : PS) : PS := { s with user := ("cpos", 1000 * it + k) :: s.user }

/-- The `str` objects `__name__` may answer. -/
def strName (o : Nat) : Option String :=
  match o with
  | 33 => some "__newobj__" | 34 => some "__newobj_ex__" | 35 => some "f" | 47 => some "" | 82 => some "O"
  | _ => none

/-- `callable(x)`: `Red` and `OC` instances, the class `O`, `object.__new__` (81). -/
def isCallableObj (x : Nat) : Bool := x = 7 ∨ x = 9 ∨ x = 50 ∨ x = 81

def isTupleObj (x : Nat) : Bool := (40 ≤ x ∧ x ≤ 46 ∧ x ≠ 42) ∨ x = 48 ∨ x = 52 ∨ x = 53

def strOfObj (o : Nat) : List Nat :=
  match o with
  | 30 => "glob".toList.map Char.toNat
  | 32 => [0xe9]
  | _ => []

def nameStrs : List (List Nat × Nat) :=
  [(nameReduceEx, 1), (nameReduce, 2), (nameClassP, 3), (nameDunderNew, 4), (nameDunderName, 5)]

/-- A list as the test prints it: up to 64 items, longer ones as length, sum and the first 16. -/
def bjN (b : List Nat) : Json :=
  if b.length ≤ 64 then toJson b
  else Json.arr #[toJson "big", toJson b.length, toJson (b.foldl (· + ·) 0 % 2147483648), toJson (b.take 16)]

def runP (j : Json) : Except String Json := do
  let op ← getStr j "op"
  let frame : Option (Nat × Bytes) ← match j.getObjVal? "frame" with
    | .ok Json.null | .error _ => pure none
    | .ok a => pure (some (0, (← a.getArr?).toList.map fun x => ((x.getNat?).toOption.getD 0).toUInt8))
  let memoJ ← (← field j "memo").getArr?
  let memo ← memoJ.toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [a, b] => return ((← a.getNat?), (← b.getNat?))
    | _ => throw "bad memo"
  let s0 : PS := { frame, fid := 1, memo, proto := ← getNat j "proto", bin := ← getBool j "bin",
                   fast := ← getBool j "fast", inited := (getBool j "inited").toOption.getD true }
  let fwJ ← field j "fw"
  let fpre := (getStr fwJ "pre").toOption.getD "none"
  let raiseAt := (getNat fwJ "raise").toOption
  let fexc := ((getStr fwJ "exc").toOption.getD "OSError", (getStr fwJ "msg").toOption.getD "io")
  let fw := fileW fpre raiseAt fexc 1
  let cbsJ := (j.getObjVal? "cbs").toOption
  let spec : String → CbSpec := fun k =>
    match cbsJ.bind (fun c => (c.getObjVal? k).toOption) with
    | some sp => (getCb sp).toOption.getD {}
    | none => {}
  let cb : String → List Nat → PM Nat := fun k args => cbRun fw (spec k) k args
  let dJ := (j.getObjVal? "d").toOption.getD (Json.arr #[])
  let d : Bytes := ((dJ.getArr?).toOption.getD #[]).toList.map fun x => ((x.getNat?).toOption.getD 0).toUInt8
  let pJ := (j.getObjVal? "p").toOption.getD (Json.arr #[])
  let p : Bytes := ((pJ.getArr?).toOption.getD #[]).toList.map fun x => ((x.getNat?).toOption.getD 0).toUInt8
  let o := (getNat j "o").toOption.getD 0
  let hasPid := (getBool j "haspid").toOption.getD false
  let hasRo := (getBool j "hasro").toOption.getD false
  let hasDt := (getBool j "hasdt").toOption.getD false
  let isAttr : PyExc → Bool := fun e => e.className == "AttributeError" || e.className == "MyAttr"
  let E : SEnv := {
    pid := fun x => if hasPid then cb "pid" [x] else pPersistentId x
    savePers := fun x => discard (cb "pers" [x])
    ro := fun s => if s.user.lookup "ro" = some 2 then some (fun x => cb "ro2" [x])
      else if hasRo then some (fun x => cb "ro" [x]) else none
    ty := tyAt
    disp := fun s t => if t = 70 then some (fun _ => fWrite fw [oNONE])
      else if t = 71 then some (fun x => pSaveFloat fw (floatOf x))
      else if t = 50 ∧ s.user.lookup "disp" = some 1 then some (fun x => discard (cb "disp" [x])) else none
    dtGet := fun t => if hasDt then (do let v ← cb "dt" [t]; pure (if v = 99 then none else some v))
      else fun s => .ok none s
    isMeta := fun _ t => t = 51
    ga := fun x nm =>
      if (2 ≤ x ∧ x ≤ 6) ∨ x = 9 then
        (if nm = nameClassP then cb "cls" [x] else cb "ga" [x, (nameStrs.lookup nm).getD 0])
      else fun s => .error ⟨.named "AttributeError" "no", [], []⟩ s
    isAttr := isAttr
    call1 := fun f x => cb "call" [f, x]
    callP := fun f pr => cb "call" [f, pr]
    call0 := fun f => cb "call" [f]
    tyStr := fun _ x => x = 30 ∨ x = 32
    tyTuple := fun _ x => 40 ≤ x ∧ x ≤ 45 ∧ x ≠ 42
    clsStr := fun _ c => c = 31
    clsTuple := fun _ _ => false
    len := fun x => if 40 ≤ x ∧ x ≤ 45 ∧ x ≠ 42 then fun s => .ok (tupItems x).length s
      else fun s => .error ⟨.typeError s!"object of type '{tnameOf x}' has no len()", [], []⟩ s
    items := fun x => fun s => .ok (tupItems x) s
    saveReduce := fun args x => discard (cb "sr" (args ++ [x]))
    saveGlobal := fun x n => discard (cb "sg" (x :: n.toList))
    tname := tnameAt }
  let sv : Nat → Bool → PM Unit := fun x b => discard (cb "save" [x, if b then 1 else 0])
  let gaR : Nat → List Nat → PM Nat := fun x nm =>
    if (2 ≤ x ∧ x ≤ 6) ∨ x = 9 then
      (if nm = nameClassP then cb "cls" [x] else cb "ga" [x, (nameStrs.lookup nm).getD 0])
    else if x = 50 ∧ nm = nameDunderNew then fun s => .ok 81 s
    else if x = 50 ∧ nm = nameDunderName then fun s => .ok 82 s
    else fun s => .error ⟨.named "AttributeError" "no", [], []⟩ s
  let R : REnv := {
    sv := fun x => sv x true
    callable := fun _ x => isCallableObj x
    isTuple := fun x => if isTupleObj x then fun s => .ok true s
      else fun s => match gaR x nameClassP s with
        | .ok _ s1 => .ok false s1
        | .error e s1 => if isAttr e.exc then .ok false (dropErr e s1) else .error e s1
    ga := gaR
    isAttr := isAttr
    eqName := fun x t s => .ok (strName x == some t) s
    iterOf := fun x s => .ok x { s with user := ("itpos", 0) :: s.user }
    nextOf := fun it s =>
      let pos := (s.user.lookup "itpos").getD 0
      match (tupItems it)[pos]? with
      | none => .ok none s
      | some v =>
        if isTS it then
          match cb "next" [it] s with
          | .error e s1 => .error e s1
          | .ok _ s1 => .ok (some v) { s1 with user := ("itpos", pos + 1) :: s1.user }
        else .ok (some v) { s with user := ("itpos", pos + 1) :: s.user }
    exactTuple := fun x => ¬ isTS x
    size := fun x => (tupItems x).length
    repr := fun x s => .ok (if x = 31 then "<class '__main__.SStr'>" else if x = 50 then "<class '__main__.O'>"
      else s!"<__main__.{tnameAt s x} object>") s
    mkPartial := fun c _ _ s =>
      match gaR c nameDunderNew s with
      | .error e s1 => .error e s1
      | .ok r s1 => if isCallableObj r then .ok 77 s1 else .error ⟨.typeError "the first argument must be callable", [], []⟩ s1
    item0 := fun x s => match tupItems x with
      | a :: _ => .ok a s
      | [] => .error ⟨.indexError "tuple index out of range", [], []⟩ s
    tail := fun x s => .ok (if (tupItems x).length ≤ 1 then 46 else 77) s
    batchAppends := fun l x => discard (cb "ba" [l, x])
    batchSetitems := fun l x => discard (cb "bs" [l, x])
    tname := tnameAt
    emptyTuple := 46
    emptyStr := 47 }
  let itseqJ := ((j.getObjVal? "itseq").toOption.bind fun a => (a.getArr?).toOption).getD #[]
  let itseq : List (Option Nat) := itseqJ.toList.map fun x => (x.getNat?).toOption
  let bs : Int := ((j.getObjVal? "bs").toOption.bind fun x => (x.getInt?).toOption).getD 1000
  let C : CEnv := {
    sv := fun x => sv x true
    iterOf := fun x s => if x = 120 then .ok x s else .ok x (cSet x 0 s)
    nextOf := fun it s =>
      if it = 120 then
        match cb "nx" [120] s with
        | .error e s1 => .error e s1
        | .ok _ s1 =>
          let pos := cPos s1 120
          match itseq[pos]? with
          | none => .ok none s1
          | some r => .ok r (cSet 120 (pos + 1) s1)
      else
        let pos := cPos s it
        match (cSeq it)[pos]? with
        | none => .ok none s
        | some v => .ok (some v) (cSet it (pos + 1) s)
    exactSeq := fun x => x ≠ 120
    size := fun x => (cSeq x).length
    batchSize := fun _ => bs
    repr := fun x s =>
      if x = 30 then .ok "'glob'" s else if x = 42 then .ok "100000000000000000000" s
      else if x = 54 then (match cb "repr" [54] s with
        | .error e s1 => .error e s1
        | .ok _ s1 => .ok "rk" s1)
      else .ok (toString x) s
    tname := fun _ x => cTname x
    tupItems := cSeq
    batchAppends := fun l x => discard (cb "ba" [l, x])
    batchSetitems := fun l x => discard (cb "bs" [l, x])
    itemsView := fun _ => 77
    saveReduce := fun c xs x => discard (cb "sr" (c :: xs ++ [x]))
    setItems := fun _ x => cSeq x
    setCls := 160
    frozensetCls := 161 }
  let hasBcb := (getBool j "hasbcb").toOption.getD false
  let bdata : Nat → Bytes := fun x =>
    if x = 171 ∨ x = 181 ∨ x = 210 ∨ x = 211 ∨ x = 212 then [0x61, 0x62]
    else if x = 172 then List.replicate 300 0x78 else if x = 173 ∨ x = 182 then [0xe9]
    else if x = 174 then List.replicate 70000 0x79 else if x = 183 then List.replicate 70000 0x7a
    else if x = 213 then List.replicate 70000 0x71 else []
  let B0 : BEnv := {
    saveReduce := fun f xs x => discard (cb "sr" (f :: xs ++ [x]))
    noMemo := fun _ s => .ok () s
    data := fun _ x => bdata x
    latin1Str := fun _ b => if b = [0xe9] then 32 else 77
    bytesCopy := fun _ b => if b = [0xe9] then 173 else 77
    bytesCls := 176, bytearrayCls := 177, codecsEncode := 175, latin1Name := 178 }
  let Bb : BEnv := { B0 with noMemo := pBytesNoMemo B0 fw }
  let Ba : BEnv := { B0 with noMemo := pBytearrayNoMemo B0 fw }
  let strData : Nat → List Nat := fun x =>
    if x = 191 then [0x61, 0x5c, 0x0a, 0, 0x0d, 0x1a, 0x20ac, 0x1f600, 0xd800, 0xe9]
    else if x = 192 then List.replicate 300 0x78 else if x = 193 then List.replicate 40000 0xe9
    else if x = 194 then [0x61, 0x62] else []
  let PBE : PBEnv := {
    raw := fun x s => if x = 212 then .error ⟨.valueError "operation forbidden on released PickleBuffer object", [], []⟩ s
      else .ok (x + 100) s
    contig := fun _ => true
    readonly := fun m => m = 310 ∨ m = 313 ∨ m = 312
    tobytes := fun _ m => bdata (m - 100)
    release := fun _ s => .ok () s
    bufCb := fun _ => if hasBcb then some 1 else none
    callCb := fun _ x => do let v ← cb "bcb" [x]; pure (v ≠ 0)
    noMemoB := fun b => pBytesNoMemo { B0 with data := fun _ _ => b } fw 0
    noMemoBA := fun b => pBytearrayNoMemo { B0 with data := fun _ _ => b } fw 0 }
  let TE : TEnv := {
    ty := fun s x => if x = 220 then 230 else if x = 221 then 70 else if x = 222 then 71
      else if x = 224 then 231 else if x = 225 then 232 else tyAt s x
    modOf := fun _ c => if c = 230 then 233 else if c = 70 ∨ c = 71 then 226
      else if c = 231 then 0 else if c = 232 then 234 else 227
    qualOf := fun _ c => if c = 230 then "MQ" else if c = 70 then "NoneType" else if c = 71 then "float"
      else if c = 231 then "MN" else if c = 232 then "MM" else if c = 78 then "O2" else "O"
    eqLit := fun a m => if m = 233 then (do let v ← cb "eq" [a]; pure (v ≠ 0)) else fun s => .ok (decide (a = m)) s
    fmt := fun m s => .ok (if m = 233 then "mm" else if m = 234 then "mymod" else "?") s
    litNone := 0, litBuiltins := 226, litMain := 227 }
  let itA := (getNat j "it").toOption.getD 0
  let srJ := ((j.getObjVal? "sr").toOption.bind fun a => (a.getArr?).toOption).getD #[]
  let srA : List Nat := srJ.toList.map fun x => (x.getNat?).toOption.getD 0
  let strOf : Nat → PM (List Nat) := fun x =>
    if x = 30 ∨ x = 32 then fun s => .ok (strOfObj x) s
    else do let v ← cb "str" [x]; pure (strOfObj v)
  let sub : PyExc → Bool := fun e => e.className == "MyUEE"
  let force := (getBool j "force").toOption.getD false
  let spid := (getBool j "spid").toOption.getD true
  let cls := (getStr j "cls").toOption.getD "P"
  let dumpOnce : PM Unit := pDump fw cls sv o
  let r2ref : Option (EStateM.Result PErr PS Unit) := match op with
    | "dump_retry_in" => match dumpOnce s0 with
      | .error _ s1 => some (dumpOnce s1)
      | _ => none
    | "dump_retry_after" => match dumpOnce s0 with
      | .error e s1 => some (dumpOnce (dropErr e s1))
      | _ => none
    | "commit_write_in" => match fCommit fw force s0 with
      | .error _ s1 => some (fWrite fw d s1)
      | _ => none
    | _ => none
  let r : EStateM.Result PErr PS Unit := match op with
    | "dump_retry_in" | "dump_retry_after" => dumpOnce s0
    | "commit_write_in" => fCommit fw force s0
    | "write" => fWrite fw d s0
    | "commit" => fCommit fw force s0
    | "large" => fLarge fw d p s0
    | "end" => fEnd fw s0
    | "memoize" => pMemoize fw o s0
    | "clear_memoize" => (pClearMemo >>= fun _ => pMemoize fw o) s0
    | "dump" => pDump fw cls sv o s0
    | "save_pers" => pSavePers fw sv strOf sub o s0
    | "save" => pSave fw E o spid s0
    | "save_reduce" =>
      match srA with
      | [f, a, st, li, di, ss, ob] => pSaveReduce R fw f a st li di ss ob s0
      | _ => .error ⟨.named "Harness" "bad sr", [], []⟩ s0
    | "save_tuple" => pSaveTuple C fw o s0
    | "save_list" => pSaveList C fw o s0
    | "save_dict" => pSaveDict C fw o s0
    | "save_set" => pSaveSet C fw o 100 s0
    | "save_frozenset" => pSaveFrozenset C fw o 100 s0
    | "batch_appends" => pBatchAppends C fw itA o 100 s0
    | "batch_setitems" => pBatchSetitems C fw itA o 100 s0
    | "save_bytes" => pSaveBytes Bb fw o s0
    | "save_bytearray" => pSaveBytearray Ba fw o s0
    | "save_str" => pSaveStr fw o (strData o) s0
    | "save_picklebuffer" => pSavePicklebuffer PBE fw o s0
    | "T" => match pT TE o s0 with
      | .ok v s1 => .ok () { s1 with log := s1.log ++ [("T", v.toList.map Char.toNat)] }
      | .error e s1 => .error e s1
    | _ => pSaveFloat fw (floatOf o) s0
  let st : PS → List (String × Json) := fun s =>
    [("log", Json.arr (s.log.map fun (n, a) => Json.arr #[toJson n, bjN a]).toArray),
     ("frame", match s.frame with
       | none => Json.null
       | some (i, f) => Json.arr #[bjN (bytesNats f), toJson (i == 0)]),
     ("memo", Json.arr (s.memo.map fun (a, b) => Json.arr #[toJson a, toJson b]).toArray),
     ("memoSame", toJson (s.memoId == 0)),
     ("memo0", Json.arr ((dictOf s 0).map fun (a, b) => Json.arr #[toJson a, toJson b]).toArray),
     ("proto", toJson s.proto), ("fast", toJson s.fast)]
  let rj : EStateM.Result PErr PS Unit → Json := fun r => match r with
    | .ok _ _ => Json.mkObj [("ok", Json.null)]
    | .error e _ => Json.mkObj [("exc", toJson e.exc.className), ("msg", toJson e.exc.message),
        ("notes", toJson e.notes)]
  let fin : PS := match r2ref with
    | some (.ok _ s) | some (.error _ s) => s
    | none => match r with | .ok _ s | .error _ s => s
  return Json.mkObj (("r", rj r) :: ("r2", match r2ref with | some r2 => rj r2 | none => Json.null) :: st fin)

end PyLean.Pickle.P
