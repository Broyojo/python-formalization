import PyLean.DiffCore
import PyLean.PyIO.DiffFile
import PyLean.PyIO.IOProto

/-! Difftest handler for the `proto_c`/`proto_py` cases of `difftest/pyio_iobase_diff.py`: the
mirrors of `PyIO/IOProto.lean` over a scripted `World`, whose every call of Python code pops a
script and is logged. -/

namespace PyLean.PyIO.IOProto

open Lean PyLean PyLean.Diff

/-- The harness's objects. -/
inductive SV where
  | int (n : Int)
  | bytes (b : List Nat)
  /-- `L`: `__len__` answers `r` -/
  | len (id : Nat) (r : Except Exn Nat)
  /-- `B`: `__bool__` answers `r`, no `__len__` -/
  | bool (id : Nat) (r : Except Exn Bool)
  /-- `It`: the iterator over the `nexts` script -/
  | it

abbrev Ans1 := Except Exn (PV SV)

structure PSt where
  log : List (String × Nat) := []
  /-- answers of an overriding `closed`; exhausted: `False` -/
  closedS : List Ans1 := []
  /-- answers of looking up the private flag; exhausted: absent (C), `False` (`_pyio`) -/
  flagS : List Ans1 := []
  nexts : List Ans1 := []

inductive HintAns where
  | raise (x : Exn)
  | notImpl
  | int (n : Int)

structure Cfg where
  c : Bool
  closedOv : Bool
  iterOv : Option Ans1
  selfLen : Option (Except Exn Nat)
  selfHint : Option HintAns

def PSt.ev (s : PSt) (n : String) (i : Nat := 0) : PSt := { s with log := s.log ++ [(n, i)] }

def mkE (e : PyExc) : Exn := { e }

/-- `%T` of the harness's objects (its stream class is `S` of module `pf`). -/
def svType : PV SV → String
  | .self => "pf.S" | .none => "NoneType" | .bool _ => "bool"
  | .obj (.int _) => "int" | .obj (.bytes _) => "bytes" | .obj (.len ..) => "L"
  | .obj (.bool ..) => "B" | .obj .it => "It"

def hSize (s : PSt) : PV SV → PSt × Except Exn Nat
  | .obj (.bytes b) => (s, .ok b.length)
  | .obj (.len i r) => (s.ev "len" i, r)
  | v => (s, .error (mkE (.typeError s!"object of type '{svType v}' has no len()")))

def hTruth (s : PSt) : PV SV → PSt × Except Exn Bool
  | .obj (.int n) => (s, .ok (n != 0))
  | .obj (.bytes b) => (s, .ok (!b.isEmpty))
  | .obj (.len i r) => (s.ev "len" i, r.map (· > 0))
  | .obj (.bool i r) => (s.ev "bool" i, r)
  | _ => (s, .ok true)

/-- `if not line:` -/
def hIsTrue (s : PSt) : PV SV → PSt × Except Exn Bool
  | .bool b => (s, .ok b)
  | .none => (s, .ok false)
  | v => hTruth s v

/-- `PyObject_LengthHint(self, 8)`, Objects/abstract.c:95-152, then `list_preallocate_exact`. -/
def hLenHint (cfg : Cfg) (s : PSt) : PSt × Except Exn Nat :=
  let alloc := fun (s : PSt) (n : Nat) =>
    if (n : Int) > ssizeMax / 8 then (s, (.error (mkE memoryError) : Except Exn Nat)) else (s, .ok n)
  let hint := fun (s : PSt) =>
    match cfg.selfHint with
    | none => (s, .ok 8)
    | some h =>
      let s := s.ev "selfhint"
      match h with
      | .notImpl => (s, .ok 8)
      | .raise x => if x.e.className = "TypeError" then (s, .ok 8) else (s, .error x)
      | .int n => if n < 0 then (s, .error (mkE (.valueError "pf.S.__length_hint__() must return a non-negative int")))
          else alloc s n.toNat
  match cfg.selfLen with
  | none => hint s
  | some r =>
    let s := s.ev "selflen"
    match r with
    | .ok n => alloc s n
    | .error x => if x.e.className = "TypeError" then hint s else (s, .error x)

def stopE : Exn := { e := .stopIteration, stop := true }

def hFlag (cfg : Cfg) (s : PSt) : PSt × Ans1 :=
  let s := s.ev "flag"
  match s.flagS with
  | [] => (s, if cfg.c then .error noFlag else .ok (.bool false))
  | r :: rs => ({ s with flagS := rs }, r)

/-- The world without `closed`'s base property and the base `__iter__`. -/
def world0 (cfg : Cfg) : World PSt SV where
  closed s :=
    let s := s.ev "closed"
    match s.closedS with
    | [] => (s, .ok (.bool false))
    | r :: rs => ({ s with closedS := rs }, r)
  flag := hFlag cfg
  truth := hTruth
  iterSlot s := (s.ev "iter", cfg.iterOv.getD (.ok .self))
  isIter v := match v with | .self | .obj .it => true | _ => false
  typeT := svType
  lenHint := hLenHint cfg
  next s v :=
    match v with
    | .self =>
      -- the base `__next__` over the scripted `readline()`
      let s := s.ev "readline"
      let (s, r) := match s.nexts with
        | [] => (s, (.ok (.obj (.bytes [])) : Ans1))
        | r :: rs => ({ s with nexts := rs }, r)
      match r with
      | .error x => (s, .error x)
      | .ok l =>
        if cfg.c then
          match hSize s l with
          | (s, .error x) => (s, .error x)
          | (s, .ok n) => (s, if n = 0 then .error stopE else .ok l)
        else
          match hIsTrue s l with
          | (s, .error x) => (s, .error x)
          | (s, .ok b) => (s, if b then .ok l else .error stopE)
    | _ =>
      let s := s.ev "next"
      match s.nexts with
      | [] => (s, .error stopE)
      | r :: rs => ({ s with nexts := rs }, r)
  size := hSize

def world (cfg : Cfg) : World PSt SV :=
  let w := world0 cfg
  let w := if cfg.closedOv then w else { w with closed := if cfg.c then C.closedGet w else w.flag }
  if cfg.iterOv.isSome then w else { w with iterSlot := if cfg.c then C.iter w else P.iter w }

/-! ### JSON -/

def getExn (j : Json) : Except String Exn := do
  let c ← (← j.getObjVal? "raise").getStr?
  let m ← (← j.getObjVal? "msg").getStr?
  return { e := excOf c m, attrErr := c ∈ ["AttributeError", "FrozenInstanceError"],
           stop := c ∈ ["StopIteration", "SubStop"] }

def isRaise (j : Json) : Bool := (j.getObjVal? "raise").isOk

def getAns (j : Json) : Except String Ans1 := do
  if isRaise j then return .error (← getExn j)
  match j with
  | .null => return .ok .none
  | .bool b => return .ok (.bool b)
  | _ =>
    if let .ok s := j.getStr? then
      return .ok (if s == "self" then .self else .obj .it)
    if let .ok v := j.getObjVal? "i" then return .ok (.obj (.int (← v.getInt?)))
    if let .ok v := j.getObjVal? "b" then
      return .ok (.obj (.bytes (← (← v.getArr?).toList.mapM (·.getNat?))))
    let id ← (← j.getObjVal? "id").getNat?
    if let .ok v := j.getObjVal? "len" then
      return .ok (.obj (.len id (← if isRaise v then .error <$> getExn v else .ok <$> v.getNat?)))
    let v ← j.getObjVal? "bool"
    return .ok (.obj (.bool id (← if isRaise v then .error <$> getExn v else .ok <$> v.getBool?)))

def getAnsList (j : Json) (k : String) : Except String (List Ans1) :=
  match j.getObjVal? k with
  | .error _ => pure []
  | .ok v => do (← v.getArr?).toList.mapM getAns

def getOpt {β : Type} (j : Json) (k : String) (f : Json → Except String β) : Except String (Option β) :=
  match j.getObjVal? k with
  | .error _ => pure none
  | .ok v => some <$> f v

def getHint (j : Json) : Except String HintAns := do
  if isRaise j then return .raise (← getExn j)
  match j with
  | .null => return .notImpl
  | _ => return .int (← j.getInt?)

def warnIdx : Exn := mkE (.named "DeprecationWarning" "pf.Idx.__index__() must return an int, not pf.ISub.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python.")

def getIArg (j : Json) : Except String (IArg PSt) := do
  if let .null := j then return .none
  if let .ok v := j.getObjVal? "int" then return .int (← (← j.getObjVal? "tp").getStr?) (← v.getInt?)
  if let .ok v := j.getObjVal? "noidx" then return .noIndex (← v.getStr?)
  let id ← (← j.getObjVal? "id").getNat?
  let v ← j.getObjVal? "idx"
  let r : Except Exn IdxRet ←
    if isRaise v then .error <$> getExn v
    else if let .ok t := v.getObjVal? "other" then (.ok ∘ .other) <$> t.getStr?
    else if let .ok n := v.getObjVal? "sub" then do
      let n ← n.getInt?
      pure (.ok (.sub n (if (← (← v.getObjVal? "warn").getBool?) then some warnIdx else none)))
    else (.ok ∘ .int) <$> v.getInt?
  return .index "Idx" "pf.Idx" fun s => (s.ev "index" id, r)

def encPV : PV SV → Json
  | .self => toJson "self"
  | .none => Json.null
  | .bool b => toJson b
  | .obj (.int n) => Json.mkObj [("i", toJson n)]
  | .obj (.bytes b) => Json.mkObj [("b", toJson b)]
  | .obj (.len i _) | .obj (.bool i _) => Json.mkObj [("o", toJson i)]
  | .obj .it => toJson "it"

def encX {β : Type} (f : β → Json) : Except Exn β → Json
  | .ok v => Json.mkObj [("ok", f v)]
  | .error x => Json.mkObj [("exc", toJson x.e.className), ("msg", toJson x.e.message)]

def protoStep (cfg : Cfg) (s : PSt) (j : Json) : Except String (PSt × Json) := do
  let w := world cfg
  let pv := fun (r : PSt × Ans1) => (r.1, encX encPV r.2)
  let args : List (IArg PSt) ← match j.getObjVal? "args" with
    | .error _ => pure []
    | .ok v => (← v.getArr?).toList.mapM getIArg
  match ← (← j.getObjVal? "op").getStr? with
  | "closed" => return pv (w.closed s)
  | "enter" => return pv (if cfg.c then C.enter w s else P.enter w s)
  | "iter" =>
    if cfg.iterOv.isSome then return pv (C.getIter w s)
    return pv (if cfg.c then C.iter w s else P.iter w s)
  | "check" =>
    let msg ← getOpt j "msg" (·.getStr?)
    return pv (if cfg.c then C.checkClosedM w s else P.checkClosedM w s msg)
  | "seek" => return pv (if cfg.c then C.seek s args else P.seek "S" s args)
  | "readlines" =>
    let f := s.nexts.length + 2
    let r ← if cfg.c then pure (C.readlines f w s args) else
      match args with
      | [] | [.none] => pure (P.readlines f w s none)
      | [.int _ h] => pure (P.readlines f w s (some h))
      | _ => throw "readlines: int or None only"
    match r with
    | none => throw "readlines: out of fuel"
    | some (s, r) => return (s, encX (fun l => Json.arr (l.map encPV).toArray) r)
  | o => throw s!"unknown op {o}"

def runProto (c : Bool) (j : Json) : Except String Json := do
  let cfg : Cfg := { c, closedOv := (j.getObjVal? "closed").isOk
                     iterOv := ← getOpt j "iter" getAns
                     selfLen := ← getOpt j "selflen" fun v => if isRaise v then .error <$> getExn v else .ok <$> v.getNat?
                     selfHint := ← getOpt j "selfhint" getHint }
  let mut s : PSt := { closedS := ← getAnsList j "closed", flagS := ← getAnsList j "flag", nexts := ← getAnsList j "nexts" }
  let mut out : Array Json := #[]
  for o in ← (← j.getObjVal? "ops").getArr? do
    let (s', r) ← protoStep cfg s o
    s := s'
    out := out.push r
  return Json.mkObj [("ok", Json.arr out),
    ("log", Json.arr (s.log.map fun (n, i) => Json.arr #[toJson n, toJson i]).toArray)]

end PyLean.PyIO.IOProto
