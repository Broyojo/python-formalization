import PyLean.DiffCore
import PyLean.Pickle.PSave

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

/-- The file's `write`: log, then (on its first call) the `pre` action, which may re-enter the
pickler with an inner `write` that does not run `pre`; raise at call `raiseAt`. -/
def fileW (pre : String) (raiseAt : Option Nat) (exc : String × String) : Nat → FileW
  | 0, d, s =>
    let k := calls s "w"
    let s := { s with log := s.log ++ [("w", bytesNats d)] }
    if raiseAt = some k then .error ⟨.named exc.1 exc.2, []⟩ s else .ok () s
  | depth + 1, d, s =>
    let k := calls s "w"
    let s := { s with log := s.log ++ [("w", bytesNats d)] }
    let inner := fileW pre raiseAt exc depth
    let r : EStateM.Result PErr PS Unit :=
      if k ≠ 0 then .ok () s
      else match pre with
        | "clear" => .ok () { s with memo := [] }
        | "fast" => .ok () { s with fast := true }
        | "proto4" => .ok () { s with proto := 4 }
        | "fwrite" => fWrite inner [0x5a] s
        | "commit" => fCommit inner true s
        | "start" => fStart s
        | _ => .ok () s
    match r with
    | .error e s1 => .error e s1
    | .ok _ s1 => if raiseAt = some k then .error ⟨.named exc.1 exc.2, []⟩ s1 else .ok () s1

/-- A scripted callback run: log `name` with `args`, `pre` on the first call, then answer. -/
def cbRun (fw : FileW) (sp : CbSpec) (name : String) (args : List Nat) : PM Nat := fun s =>
  let k := calls s name
  let s := { s with log := s.log ++ [(name, args)] }
  let r : EStateM.Result PErr PS Unit :=
    if k ≠ 0 then .ok () s
    else match sp.pre with
      | "clear" => .ok () { s with memo := [] }
      | "fast" => .ok () { s with fast := true }
      | "proto4" => .ok () { s with proto := 4 }
      | "fwrite" => fWrite fw [0x5a] s
      | "commit" => fCommit fw true s
      | "start" => fStart s
      | _ => .ok () s
  match r with
  | .error e s1 => .error e s1
  | .ok _ s1 =>
    match sp.ret with
    | some v => .ok v s1
    | none => .error ⟨.named sp.exc.1 sp.exc.2, []⟩ s1

/-! ## The objects of the script -/

/-- Floats by id. -/
def floatOf (o : Nat) : Binary64.F64 :=
  Binary64.F64.ofBits (match o with
    | 20 => 0x3FF8000000000000 | 21 => 0x8000000000000000 | 22 => 0x7E37E43C8800759C
    | _ => 0x7FF8000000000000)

def tyOf (o : Nat) : Nat :=
  if o = 0 then 70 else if 20 ≤ o ∧ o ≤ 23 then 71 else if 2 ≤ o ∧ o ≤ 6 then 50
  else if o = 50 ∨ o = 31 then 51 else if o = 30 ∨ o = 32 then 72 else if 40 ≤ o ∧ o ≤ 45 then 73
  else if o = 42 then 74 else if o = 7 then 75 else 76

def tnameOf (o : Nat) : String :=
  if o = 0 then "NoneType" else if o = 1 then "NotImplementedType" else if 20 ≤ o ∧ o ≤ 23 then "float" else if 2 ≤ o ∧ o ≤ 6 then "O"
  else if o = 50 ∨ o = 31 then "Meta" else if o = 30 ∨ o = 32 then "str"
  else if o = 42 then "int" else if 40 ≤ o ∧ o ≤ 45 then "tuple" else if o = 7 then "Red" else "?"

def tupItems (o : Nat) : List Nat :=
  match o with
  | 40 => [2, 3] | 41 => [2] | 43 => [2, 3, 4, 5, 6, 2, 3] | 44 => [2, 3, 4, 5, 6, 2] | _ => []

def strOfObj (o : Nat) : List Nat :=
  match o with
  | 30 => "glob".toList.map Char.toNat
  | 32 => [0xe9]
  | _ => []

def nameStrs : List (List Nat × Nat) :=
  [(nameReduceEx, 1), (nameReduce, 2), (nameClassP, 3)]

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
    pid := fun x => if hasPid then cb "pid" [x] else fun s => .ok 0 s
    savePers := fun x => discard (cb "pers" [x])
    ro := if hasRo then some (fun x => cb "ro" [x]) else none
    ty := tyOf
    disp := fun t => if t = 70 then some (fun _ => fWrite fw [oNONE])
      else if t = 71 then some (fun x => pSaveFloat fw (floatOf x)) else none
    dtGet := fun t => if hasDt then (do let v ← cb "dt" [t]; pure (if v = 99 then none else some v))
      else fun s => .ok none s
    isMeta := fun t => t = 51
    ga := fun x nm =>
      if 2 ≤ x ∧ x ≤ 6 then
        (if nm = nameClassP then cb "cls" [x] else cb "ga" [x, (nameStrs.lookup nm).getD 0])
      else fun s => .error ⟨.named "AttributeError" "no", []⟩ s
    isAttr := isAttr
    call1 := fun f x => cb "call" [f, x]
    callP := fun f pr => cb "call" [f, pr]
    call0 := fun f => cb "call" [f]
    tyStr := fun x => x = 30 ∨ x = 32
    tyTuple := fun x => 40 ≤ x ∧ x ≤ 45 ∧ x ≠ 42
    clsStr := fun _ c => c = 31
    clsTuple := fun _ _ => false
    len := fun x => if 40 ≤ x ∧ x ≤ 45 ∧ x ≠ 42 then fun s => .ok (tupItems x).length s
      else fun s => .error ⟨.typeError s!"object of type '{tnameOf x}' has no len()", []⟩ s
    items := fun x => fun s => .ok (tupItems x) s
    saveReduce := fun args x => discard (cb "sr" (args ++ [x]))
    saveGlobal := fun x n => discard (cb "sg" (x :: n.toList))
    tname := tnameOf }
  let sv : Nat → Bool → PM Unit := fun x b => discard (cb "save" [x, if b then 1 else 0])
  let strOf : Nat → PM (List Nat) := fun x =>
    if x = 30 ∨ x = 32 then fun s => .ok (strOfObj x) s
    else do let v ← cb "str" [x]; pure (strOfObj v)
  let sub : PyExc → Bool := fun e => e.className == "MyUEE"
  let force := (getBool j "force").toOption.getD false
  let spid := (getBool j "spid").toOption.getD true
  let cls := (getStr j "cls").toOption.getD "P"
  let r : EStateM.Result PErr PS Unit := match op with
    | "write" => fWrite fw d s0
    | "commit" => fCommit fw force s0
    | "large" => fLarge fw d p s0
    | "end" => fEnd fw s0
    | "memoize" => pMemoize fw o s0
    | "clear_memoize" => (pClearMemo >>= fun _ => pMemoize fw o) s0
    | "dump" => pDump fw cls sv o s0
    | "save_pers" => pSavePers fw sv strOf sub o s0
    | "save" => pSave fw E o spid s0
    | _ => pSaveFloat fw (floatOf o) s0
  let st : PS → List (String × Json) := fun s =>
    [("log", Json.arr (s.log.map fun (n, a) => Json.arr #[toJson n, bjN a]).toArray),
     ("frame", match s.frame with
       | none => Json.null
       | some (i, f) => Json.arr #[bjN (bytesNats f), toJson (i == 0)]),
     ("memo", Json.arr (s.memo.map fun (a, b) => Json.arr #[toJson a, toJson b]).toArray),
     ("proto", toJson s.proto), ("fast", toJson s.fast)]
  match r with
  | .ok _ s => return Json.mkObj (("r", Json.mkObj [("ok", Json.null)]) :: st s)
  | .error e s => return Json.mkObj (("r", Json.mkObj [("exc", toJson e.exc.className),
      ("msg", toJson e.exc.message), ("notes", toJson e.notes)]) :: st s)

end PyLean.Pickle.P
