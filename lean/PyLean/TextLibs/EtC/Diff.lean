import PyLean.DiffCore
import PyLean.TextLibs.EtC.Subs
import PyLean.TextLibs.EtC.Iter
import PyLean.TextLibs.EtC.Lift

/-!
Difftest handler `etc.*` (`difftest/textlibs_etree_c.py`): a script of calls on elements, over a small world of str, bytes, int, list, tuple, dict and scripted objects. The world is written for the test only; the functions of the element are the mirrors.

Numbers of objects: those of the case from 0 on; elements from 1000000 on (Element), from 2000000 on (the subclass `Sub`); what the world makes from 2^40 on, with the kind in the last four bits; ints from 2^80 on; str from 2^100 on, with the text in the number.
-/

namespace PyLean.TextLibs.EtC
open Lean PyLean PyLean.Diff

inductive Act
  | raise (n : Nat) | clear (e : Obj) | append (e c : Obj) | append4 (e c : Obj) | pop (e : Obj) | text (e v : Obj) | attrib (e v : Obj) | ret (v : Json)
  deriving Inhabited
inductive Desc
  | none | str (l : List Nat) (sub : Bool) | bytes (l : List Nat) | int (n : Int) | list (sub : Bool) | tuple | dict (kind : String) | slice (a b c : Obj)
  | x (acts : List (String × List Act)) | other
  deriving Inhabited
/-- A parser of expat: the parts of the document that are still to come, with what it calls for each of them -/
structure ExpatS where
  parts : List (List Nat × List Json) := []
  started : Bool := false
  latin : Bool := false
  /-- The document was ended without an error; after an error it stays with it -/
  over : Bool := false
  bad : Bool := false
  root : Bool := false
  depth : Nat := 0
  /-- A letter before the first element: expat waits for the rest of the word. -/
  word : Bool := false
  col : Nat := 0
  code : Nat := 0
  on : List Tell := []
  deriving Inhabited
structure Wd where
  cnt : Nat := 1
  dicts : List (Obj × List (Obj × Obj)) := []
  lists : List (Obj × List Obj) := []
  /-- The lists and dicts whose repr is running -/
  busy : List Obj := []
  warns : Nat := 0
  /-- Calls of scripted methods, and how deep the copies are -/
  calls : Nat := 0
  depth : Nat := 0
  strict : Bool := false
  /-- The factories of the module, and the list of events -/
  facs : Option Obj × Option Obj := (none, none)
  events : Obj := 0
  /-- The parser of the case: names, column, what its class says for `doctype` (0 nothing, 1 a method, 2 it raises), the methods of the target that raise; the ParseErrors with code and position -/
  names : List (List Nat × Obj) := []
  col : Nat := 0
  dt : Nat := 0
  bad : List Nat := []
  errs : List (Obj × String × Obj × Obj) := []
  /-- The object XMLParser of the group `parser`; the parsers of expat; the next document; the methods that its target has, and the one whose lookup raises; the answers of `read` -/
  ps : Obj → Option XP := fun _ => none
  cur : Obj := 0
  xs : List (Nat × ExpatS) := []
  doc : List (List Nat × List Json) := []
  has : List Nat := []
  badget : Nat := 99
  reads : List Obj := []
  /-- What the script itself holds -/
  held : List Obj := []
  deriving Inhabited
def look {α : Type} (l : List (Obj × α)) (x : Obj) : Option α := (l.find? (·.1 == x)).map (·.2)
def put {α : Type} (l : List (Obj × α)) (x : Obj) (v : α) : List (Obj × α) := (x, v) :: l.filter (·.1 != x)
def bigStr : Nat := 2 ^ 100
def strId (l : List Nat) : Obj := bigStr * l.foldl (fun a c => a * 2 ^ 21 + c) 1
partial def strOf (x : Obj) : List Nat :=
  let rec go (x : Nat) (l : List Nat) : List Nat := if x ≤ 1 then l else go (x / 2 ^ 21) (x % 2 ^ 21 :: l)
  go (x / bigStr) []
/-- Made objects: kind 0 a dict, 1 a list, 2 a tuple, 3 a frozendict, 4 a slice -/
def madeId (k kind : Nat) : Obj := 2 ^ 40 + 16 * k + kind
def intId (n : Int) : Obj := 2 ^ 80 + (n + 2 ^ 70).toNat
def descOf (base : Array Desc) (x : Obj) : Desc :=
  if h : x < base.size then base[x] else if x < 1000000 then .other else if x < 6000000 then .other
  else if x ≥ bigStr then (if x % bigStr = 0 then .str (strOf x) false else .bytes (strOf x)) else if x ≥ 2 ^ 80 then .int ((x : Int) - 2 ^ 80 - 2 ^ 70)
  else match x % 16 with | 0 => .dict "dict" | 1 => .list false | 2 => .tuple | 4 => .slice 0 0 0 | _ => .dict "frozendict"
def isE (x : Obj) : Bool := 1000000 ≤ x && x < 3000000
def isSub (x : Obj) : Bool := 2000000 ≤ x && x < 3000000

abbrev Mw := M Wd
inductive Res
  | obj (x : Obj) | js (j : Json)
def getw : Mw Wd := now (·.w)
def modw (f : Wd → Wd) : Mw Unit := modify fun s => { s with w := f s.w }
def named (c t : String) : Exc := .py (.named c t)
def mkDict (l : List (Obj × Obj)) : Mw Obj := do
  let w ← getw; let i := madeId w.cnt 0
  modw fun w => { w with cnt := w.cnt + 1, dicts := put w.dicts i l }; return i
def mkFrozen (l : List (Obj × Obj)) : Mw Obj := do
  let w ← getw; let i := madeId w.cnt 3
  modw fun w => { w with cnt := w.cnt + 1, dicts := put w.dicts i l }; return i
def mkList (kind : Nat) (l : List Obj) : Mw Obj := do
  let w ← getw; let i := madeId w.cnt kind
  modw fun w => { w with cnt := w.cnt + 1, lists := put w.lists i l }; return i
def dictOfW (x : Obj) (w : Wd) : List (Obj × Obj) := (look w.dicts x).getD []
def listOfW (x : Obj) (w : Wd) : List Obj := (look w.lists x).getD []

def nameOf (D : Obj → Desc) (x : Obj) : String := if isSub x then "Sub" else if isE x then "xml.etree.ElementTree.Element" else match D x with
  | .none => "NoneType" | .str _ s => if s then "SubS" else "str" | .bytes _ => "bytes" | .int _ => "int" | .list s => if s then "SubL" else "list" | .tuple => "tuple"
  | .dict k => k | .slice .. => "slice" | .x _ => "X" | .other => "?"
/-- The number of the places that hold `x`, over all that can be reached from what the script holds -/
partial def refCount (s : S Wd) (x : Obj) : Nat :=
  let sons (y : Obj) : List Obj := if isE y then let e := s.get y; [e.tag, e.text.obj, e.tail.obj] ++ (e.extra.bind (·.attrib)).toList ++ kids s y else listOfW y s.w ++ (dictOfW y s.w).flatMap fun p => [p.1, p.2]
  let rec go (todo seen : List Obj) (n : Nat) : Nat := match todo with
    | [] => n
    | y :: todo => let n := if y = x then n + 1 else n
      if seen.contains y || !(isE y || 2 ^ 40 ≤ y && y < 2 ^ 80 || y < 1000000) then go todo seen n else go (sons y ++ todo) (y :: seen) n
  go s.w.held [] 0
/-- One script; its answer is the value of the last act. -/
def runActs : List Act → Mw Json
  | [] => pure .null
  | .raise n :: _ => err (.user n)
  | .clear e :: l => do upd e (fun y => { y with text := ⟨0, false⟩, tail := ⟨0, false⟩, extra := none }); runActs l
  | .append e c :: l => do
    resize e 1
    upd e fun y => { y with extra := y.extra.map fun x => { x with children := x.children ++ [c] } }
    runActs l
  | .append4 e c :: l => do
    if (← now (count e)) ≠ 4 then
      resize e 1
      upd e fun y => { y with extra := y.extra.map fun x => { x with children := x.children ++ [c] } }
    runActs l
  | .pop e :: l => do upd e (fun y => { y with extra := y.extra.map fun x => { x with children := x.children.dropLast } }); runActs l
  | .text e v :: l => do upd e (fun y => { y with text := ⟨v, false⟩ }); runActs l
  | .attrib e v :: l => do upd e (fun y => { y with extra := some { (y.extra.getD ⟨none, [], 4, true⟩) with attrib := some v } }); runActs l
  | .ret v :: _ => pure v
/-- One call of a scripted method; from the 101st on it raises, so that no search and no copy is endless. -/
def runScript (l : List Act) : Mw Json := do
  modw fun w => { w with calls := w.calls + 1 }
  if (← getw).calls > 100 then err (.user 99) else runActs l
def script (D : Obj → Desc) (x : Obj) (name : String) : Option (List Act) := match D x with | .x l => (l.find? (·.1 == name)).map (·.2) | _ => none

/-- `==` of two keys of a dict, for keys whose `__eq__` runs no code of the case -/
partial def keyEq (D : Obj → Desc) (w : Wd) (a b : Obj) : Bool := a == b || match D a, D b with
  | .str l _, .str m _ => l == m
  | .bytes l, .bytes m => l == m
  | .int l, .int m => l == m
  | .tuple, .tuple => let l := listOfW a w; let m := listOfW b w; l.length == m.length && (l.zip m).all fun (x, y) => keyEq D w x y
  | _, _ => false
partial def hash (D : Obj → Desc) (x : Obj) : Mw Unit := do
  if isE x then return ()
  match D x with
  | .list _ | .dict "dict" | .dict "SubD" => err (typeError s!"unhashable type: '{nameOf D x}'")
  | .tuple => (listOfW x (← getw)).forM (hash D)
  | .dict _ => (dictOfW x (← getw)).forM fun (_, v) => hash D v
  | .slice a b c => [a, b, c].forM (hash D)
  | .x _ => match script D x "hash" with | some l => let _ ← runScript l; return () | none => return ()
  | _ => return ()
/-- The hash of a key; a TypeError gets the text of `dict_unhashable_type`. -/
def keyHash (D : Obj → Desc) (what : String) (x : Obj) : Mw Unit := fun s => match hash D x s with
  | (.error (.py (.typeError t)), s) => (.error (typeError s!"cannot use '{nameOf D x}' as a {what} ({t})"), s)
  | r => r
def setPair (D : Obj → Desc) (w : Wd) (l : List (Obj × Obj)) (k v : Obj) : List (Obj × Obj) :=
  if l.any (fun p => keyEq D w p.1 k) then l.map fun p => if keyEq D w p.1 k then (p.1, v) else p else l ++ [(k, v)]
def dset (D : Obj → Desc) (d k v : Obj) : Mw Unit := do
  keyHash D "dict key" k
  modw fun w => { w with dicts := put w.dicts d (setPair D w (dictOfW d w) k v) }
partial def eqW (D : Obj → Desc) (a b : Obj) : Mw Bool := do
  if a = b then return true
  match script D a "eq", script D b "eq" with
  | some l, _ => return (← runScript l) == .bool true
  | none, some l => return (← runScript l) == .bool true
  | none, none => do
    let w ← getw
    let rec go : List Obj → List Obj → Mw Bool
      | x :: l, y :: m => do if (← eqW D x y) = true then go l m else return false
      | _, _ => return true
    if isE a ∨ isE b then return false
    match D a, D b with
    | .list _, .list _ | .tuple, .tuple => do
      let l := listOfW a w; let m := listOfW b w
      if l.length ≠ m.length then return false
      go l m
    | .dict _, .dict _ => do
      let l := dictOfW a w; let m := dictOfW b w
      if l.length ≠ m.length then return false
      let rec pairs : List (Obj × Obj) → Mw Bool
        | [] => return true
        | (k, v) :: l => match m.find? fun p => keyEq D w p.1 k with
          | none => return false
          | some (_, v') => do if (← eqW D v v') = true then pairs l else return false
      pairs l
    | _, _ => return keyEq D w a b
def hexd (n : Nat) (k : Nat) : String := let d := String.ofList (Nat.toDigits 16 n); String.ofList (List.replicate (k - d.length) '0') ++ d
def reprStr (l : List Nat) (pre : String) : String :=
  let q : Nat := if l.contains 39 && !l.contains 34 then 34 else 39
  let one (c : Nat) : String := if c = q ∨ c = 92 then "\\" ++ String.singleton (Char.ofNat c) else if c = 10 then "\\n" else if c = 13 then "\\r" else if c = 9 then "\\t"
    else if c < 32 ∨ c = 127 ∨ (pre = "b" ∧ c > 127) then "\\x" ++ hexd c 2 else String.singleton (Char.ofNat c)
  pre ++ String.singleton (Char.ofNat q) ++ String.join (l.map one) ++ String.singleton (Char.ofNat q)
def big : Int := 2 ^ 63
/-- An int object as a number; `__index__` of a scripted object -/
def index (D : Obj → Desc) (x : Obj) : Mw Int := match D x with
  | .int n => pure n
  | _ => do
    let r ← runScript ((script D x "index").getD [])
    match r with
    | .num _ => return r.getInt?.toOption.getD 0
    | _ => err (typeError "X.__index__() must return an int, not str")
def spath (n : String) (D : Obj → Desc) (l : List Obj) : Mw Obj := match D (l.getLast?.getD 0) with
  | .int _ => err (.user 77)
  | _ => mkList 2 (strId (n.toList.map Char.toNat) :: l)
def joinStr (sep : String) (l : List String) : String := String.intercalate sep l

deriving instance Inhabited for Exc
instance {ω α : Type} : Inhabited (M ω α) := ⟨err default⟩
instance : Inhabited (IO Wd) := ⟨by constructor <;> first | exact default | exact fun _ => default | exact fun s => s | exact fun _ _ => default⟩

mutual
/-- `repr`, for a depth -/
partial def reprW (base : Array Desc) (cfg : Nat) (x : Obj) : Mw String := do
  let D := descOf base
  if isE x then
    let r ← reprOf (world base cfg) x false
    return String.ofList ((strOf r).map Char.ofNat)
  let guard (open_ : String) (m : Mw String) : Mw String := do
    if (← getw).busy.contains x then return open_
    modw fun w => { w with busy := x :: w.busy }
    after m fun s => { s with w := { s.w with busy := s.w.busy.erase x } }
  let items (l : List Obj) : Mw String := return joinStr ", " (← l.mapM (reprW base cfg))
  let pairs : Mw String := do return joinStr ", " (← (dictOfW x (← getw)).mapM fun (k, v) => do return s!"{← reprW base cfg k}: {← reprW base cfg v}")
  match D x with
  | .none => return "None"
  | .str l _ => return reprStr l ""
  | .bytes l => return reprStr l "b"
  | .int n => return toString n
  | .list _ => if (listOfW x (← getw)).isEmpty then return "[]" else guard "[...]" do return "[" ++ (← items (listOfW x (← getw))) ++ "]"
  | .tuple => do
    let l := listOfW x (← getw)
    if l.isEmpty then return "()" else guard "(...)" do return "(" ++ (← items l) ++ (if l.length = 1 then ",)" else ")")
  | .dict "SubD" | .dict "dict" => if (dictOfW x (← getw)).isEmpty then return "{}" else guard "{...}" do return "{" ++ (← pairs) ++ "}"
  | .dict n => if (dictOfW x (← getw)).isEmpty then return n ++ "()" else guard (n ++ "({...})") do return n ++ "({" ++ (← pairs) ++ "})"
  | .slice a b c => return s!"slice({← reprW base cfg a}, {← reprW base cfg b}, {← reprW base cfg c})"
  | .x _ => match script D x "repr" with
    | some l => return (← runScript l).getStr?.toOption.getD "?"
    | none => return "<X>"
  | .other => return "?"
/-- `copy.deepcopy(x, memo)` -/
partial def deepW (base : Array Desc) (cfg : Nat) (x memo : Obj) : Mw Obj := do
  let D := descOf base
  let self := deepW base cfg
  let w ← getw
  match D x with
  | .none | .str _ false | .bytes _ | .int _ => return x
  | _ => pure ()
  let key (x : Obj) : Obj := 2 ^ 95 + x
  let memoGet (w : Wd) (x : Obj) : Option Obj := look (dictOfW memo w) (key x)
  let memoSet (x y : Obj) : Mw Unit := modw fun w => { w with dicts := put w.dicts memo (put (dictOfW memo w) (key x) y) }
  if let some y := memoGet w x then return y
  let y ← if isE x then deepcopyImpl (world base cfg) (deepcopyOf (world base cfg) self) 1000 x memo else match D x with
    | .list false => do
      let y ← mkList 1 []
      memoSet x y
      for a in listOfW x w do
        let b ← self a memo
        modw fun w => { w with lists := put w.lists y (listOfW y w ++ [b]) }
      pure y
    | .tuple => do
      let l := listOfW x w
      let m ← l.mapM fun a => self a memo
      match memoGet (← getw) x with
      | some y => pure y
      | none => if l == m then pure x else mkList 2 m
    | .dict "dict" => do
      let y ← mkDict []
      memoSet x y
      for (k, v) in dictOfW x w do
        let v' ← self v memo
        let k' ← self k memo
        dset D y k' v'
      pure y
    | .dict "frozendict" => do
      let mut l := []
      for (k, v) in dictOfW x w do
        let v' ← self v memo
        let k' ← self k memo
        keyHash D "dict key" k'
        l := setPair D (← getw) l k' v'
      match memoGet (← getw) x with
      | some y => pure y
      | none => mkFrozen l
    | .slice a b c => do
      for p in [a, b, c] do let _ ← self p memo
      mkList 4 []
    | .x _ => match script D x "deepcopy" with
      | some l => do
        match ← runScript l with
        | .num n => pure n.mantissa.toNat
        | _ => pure x
      | none => pure x
    | _ => pure x
  if y ≠ x then
    memoSet x y
    memoSet memo 0
  return y
/-- The outside -/
partial def world (base : Array Desc) (cfg : Nat) : IO Wd :=
  let D := descOf base
  let isD (x : Obj) (p : String → Bool) : Bool := !isE x && match D x with | .dict k => p k | _ => false
  let chars (x : Obj) : List Nat := match D x with | .str l _ => l | .bytes l => l | _ => []
  let isIdx (x : Obj) : Bool := !isE x && match D x with | .int _ => true | .x l => l.any (·.1 == "index") | _ => false
  { none := 0
    emptyStr := strId []
    elementType := 900001
    tpName := nameOf D
    nameOfType := fun t => if t = 900001 then "xml.etree.ElementTree.Element" else "Sub"
    fullName := fun x => if isSub x then "Sub" else nameOf D x
    isAnyDict := fun x => isD x fun _ => true
    isDict := fun x => isD x fun k => k == "dict" || k == "SubD"
    isDictExact := fun x => isD x (· == "dict")
    isList := fun x => !isE x && (D x matches .list _)
    isListExact := fun x => !isE x && (D x matches .list false)
    isStr := fun x => !isE x && (D x matches .str ..)
    isStrExact := fun x => !isE x && (D x matches .str _ false)
    isBytes := fun x => !isE x && (D x matches .bytes _)
    chars := chars
    dictAt := dictOfW
    listAt := listOfW
    newDict := mkDict []
    newList := mkList 1
    newTuple := mkList 2
    newStr := fun t => pure (strId (t.toList.map Char.toNat))
    buildDict := fun l => mkDict (l.map fun p => (strId (p.1.toList.map Char.toNat), p.2))
    copyDict := fun x => do mkDict (dictOfW x (← getw))
    copyAsDict := fun x => do mkDict (dictOfW x (← getw))
    update := fun d k => modw fun w => { w with dicts := put w.dicts d ((dictOfW k w).foldl (fun l p => setPair D w l p.1 p.2) (dictOfW d w)) }
    popAttrib := fun k => do
      let l := dictOfW k (← getw)
      let is (p : Obj × Obj) : Bool := chars p.1 == "attrib".toList.map Char.toNat
      modw fun w => { w with dicts := put w.dicts k (l.filter fun p => !is p) }
      return (l.find? is).map (·.2)
    dictGet := fun d k => do
      keyHash D (if isD d (fun k => k == "dict" || k == "SubD") then "dict key" else "frozendict key") k
      let w ← getw
      return ((dictOfW d w).find? fun p => keyEq D w p.1 k).map (·.2)
    dictSet := fun d k v => if isD d (fun k => k == "dict" || k == "SubD") then dset D d k v else err (typeError s!"frozendict object does not support item assignment")
    dictKeys := fun d => do mkList 1 ((dictOfW d (← getw)).map (·.1))
    dictItems := fun d => do mkList 1 (← (dictOfW d (← getw)).mapM fun p => mkList 2 [p.1, p.2])
    join := fun _ l => do
      let l := listOfW l (← getw)
      match l.zipIdx.find? fun p => isE p.1 || !(D p.1 matches .str ..) with
      | some (x, i) => err (typeError s!"sequence item {i}: expected str instance, {nameOf D x} found")
      | none => return strId (l.flatMap chars)
    eq := eqW D
    truth := fun x => do
      if isE x then return !(kids (← now id) x).isEmpty
      match D x with
      | .none => return false
      | .str l _ | .bytes l => return !l.isEmpty
      | .int n => return n != 0
      | .list _ | .tuple => return !(listOfW x (← getw)).isEmpty
      | .dict _ => return !(dictOfW x (← getw)).isEmpty
      | .x _ => match script D x "bool" with | some l => return (← runScript l) == .bool true | none => return true
      | _ => return true
    repr := reprW base cfg
    address := fun _ => "0x000000000000"
    warn := fun c t n => do
      if (← getw).strict then err (named c t)
      modw fun w => { w with warns := w.warns + (if n = 1 ∧ (c = "DeprecationWarning" ∨ c = "RuntimeWarning") then 1 else 1000) }
    path := fun n l => spath n D l
    isIndex := isIdx
    isSlice := fun x => !isE x && (D x matches .slice ..)
    asSsize := fun x => do
      let n ← index D x
      if n < -big ∨ n ≥ big then err (.py (.indexError s!"cannot fit '{nameOf D x}' into an index-sized integer")) else return n
    unpack := fun x => match D x with
      | .slice a b c => do
        let part (y : Obj) (d : Int) : Mw Int := if y = 0 ∨ (D y matches .none) then pure d else if isIdx y then return max (-big) (min (big - 1) (← index D y))
          else err (typeError "slice indices must be integers or have an __index__ method")
        let step ← part c 1
        if step = 0 then err (.py (.valueError "slice step cannot be zero"))
        let step := if step < -(big - 1) then -(big - 1) else step
        let start ← part a (if step < 0 then big - 1 else 0)
        let stop ← part b (if step < 0 then -big else big - 1)
        return (start, stop, step)
      | _ => pure (0, 0, 1)
    fast := fun x t => do
      if isE x then return kids (← now id) x
      match D x with
      | .list _ | .tuple => return listOfW x (← getw)
      | .str l _ => return l.map fun c => strId [c]
      | .bytes l => return l.map fun c => intId (c : Nat)
      | .dict _ => return (dictOfW x (← getw)).map (·.1)
      | .x _ => match script D x "iter" with
        | some l => match ← runScript l with
          | .arr a => return a.toList.map fun v => v.getNat?.toOption.getD 0
          | _ => return []
        | none => err (typeError t)
      | _ => err (typeError t)
    append := fun l x => modw fun w => { w with lists := put w.lists l (listOfW l w ++ [x]) }
    enter := fun _ => do
      if (← getw).depth ≥ 1000 then err (.py (.named "RecursionError" "")) else modw fun w => { w with depth := w.depth + 1 }
    leave := fun s => { s with w := { s.w with depth := s.w.depth - 1 } }
    unique := fun x s => refCount s x == 1
    deepcopy := some 900010
    call := fun _ l => deepW base cfg (l.getD 0 0) (l.getD 1 0)
    idOf := fun x => pure (2 ^ 95 + x)
    basicSize := fun _ => 0 }
end

/-! ### The builder. It is the object 800000. The factories: 900021 to 900026, and 3000000 + i gives the object i (`-1 - i` of the case as 4000000 + i); the `append` of the events: 900030 to 900032. -/
def tbId : Obj := 800000
instance : Inhabited (BIO Wd) := ⟨{ (default : IO Wd) with getAttr := default, setAttr := default, plus := default, extend := default, method := default, isBytesExact := default, grow := default, isCallable := default, factories := default, setCommentFactory := fun _ w => w, setPiFactory := fun _ w => w }⟩
def bytesNew (l : List Nat) : Mw Obj := do
  let w ← getw; modw fun w => { w with cnt := w.cnt + 1 }; return strId l + w.cnt
partial def bworld (base : Array Desc) (cfg : Nat) : BIO Wd :=
  let D := descOf base
  let W := world base cfg
  let isL (x : Obj) : Bool := !isE x && (D x matches .list _)
  let noAttr (x : Obj) (n : String) : Exc := named "AttributeError" s!"'{nameOf D x}' object has no attribute '{n}'"
  let made (ty : Obj) (l : List Obj) : Mw Obj := do
    let old ← now (·.next)
    let c := (← getw).cnt
    if ty = 900002 then modify fun s => { s with next := 2001000 + c, w := { s.w with cnt := c + 1 } }
    let x ← elementNew W ty l none
    if ty = 900002 then modify fun s => { s with next := old }
    elementInit W x (l.take 1 ++ (l.drop 1).filter W.isDict) none
    return x
  { W with
    join := fun _ l => do
      let l ← W.fast l "can only join an iterable"
      match l.zipIdx.find? fun p => !W.isStr p.1 with
      | some (x, i) => err (typeError s!"sequence item {i}: expected str instance, {nameOf D x} found")
      | none => return strId (l.flatMap W.chars)
    unique := fun x _ => x ≥ bigStr && x % bigStr != 0 && (W.chars x).length ≥ 2
    call := fun f l => match f with
      | 900021 => made 900001 l
      | 900022 => made 900002 l
      | 900023 => err (.user 55)
      | 900024 => mkList 2 l
      | 900025 => do let _ ← endMethod (bworld base cfg) tbId (strId [113]); made 900001 l
      | 900026 => do let _ ← dataMethod (bworld base cfg) tbId (strId [122]); made 900001 l
      | 900030 => do W.append (← getw).events (l.getD 0 0); return 0
      | 900031 => err (.user 56)
      | 900032 => do let _ ← dataMethod (bworld base cfg) tbId (strId [101, 118]); W.append (← getw).events (l.getD 0 0); return 0
      | f => return f - 3000000
    getAttr := fun x n => if isE x then (if n = "tail" then tailGetter W x else textGetter W x) else err (noAttr x n)
    setAttr := fun x n v => if isE x then (if n = "tail" then tailSetter x (some v) else textSetter x (some v)) else err (noAttr x n)
    plus := fun a b => match (if isE a then Desc.other else D a) with
      | .str l _ => return strId (l ++ W.chars b)
      | .bytes _ => err (typeError "can't concat str to bytes")
      | .list _ => err (typeError "can only concatenate list (not \"str\") to list")
      | .tuple => err (typeError "can only concatenate tuple (not \"str\") to tuple")
      | _ => err (typeError s!"unsupported operand type(s) for +: '{nameOf D a}' and 'str'")
    extend := fun l x => do
      let y ← W.fast x "can only assign an iterable"
      modw fun w => { w with lists := put w.lists l (listOfW l w ++ y) }
    method := fun x n c =>
      if isE x then do
        if !isE c then err (typeError s!"append() argument 1 must be xml.etree.ElementTree.Element, not {if c = 0 then "None" else nameOf D c}")
        addSubelement W x c; return 0
      else if isL x then do W.append x c; return 0
      else err (noAttr x n)
    isBytesExact := fun x => !isE x && (D x matches .bytes _)
    grow := fun d c => bytesNew (W.chars d ++ [c])
    isCallable := fun f => (900020 < f && f < 900040) || (3000000 ≤ f && f < 6000000)
    factories := (·.facs)
    setCommentFactory := fun f w => { w with facs := (f, w.facs.2) }
    setPiFactory := fun f w => { w with facs := (w.facs.1, f) } }

/-! ### The parser. The methods of its target are 900040 to 900047. -/
def methodNames : List String := ["start_ns", "end_ns", "start", "data", "end", "comment", "pi", "doctype", "close"]
def text8 (l : List Nat) : Option String := String.fromUTF8? (ByteArray.mk (l.map (·.toUInt8)).toArray)
partial def shownW (l : List Nat) : String := match text8 l with
  | some t => t
  | none => match (List.range 4).findSome? fun k => text8 (l.take (l.length - k)) with
    | some t => t ++ "\uFFFD"
    | none => "?"
def xworld (base : Array Desc) (cfg : Nat) : XIO Wd :=
  let B := bworld base cfg
  let str (t : String) : Obj := strId (t.toList.map Char.toNat)
  { B with
    call := fun f l => if 900040 ≤ f ∧ f < 900049 ∨ 900080 ≤ f ∧ f < 900089 then do
        let raises := 900080 ≤ f
        let f := if raises then f - 40 else f
        let t ← mkList 2 (str (methodNames.getD (f - 900040) "") :: l)
        B.append (← getw).events t
        if raises then err (.user (60 + (f - 900040)))
        return if f = 900048 then str "fin" else 0
      else B.call f l
    setAttr := fun x n v => if 910000 ≤ x ∧ x < 920000 then modw fun w => { w with errs := w.errs.map fun e => if e.1 = x then (if n = "code" then (x, e.2.1, v, e.2.2.2) else (x, e.2.1, e.2.2.1, v)) else e } else B.setAttr x n v
    isBuilder := (· == tbId)
    names := (·.names)
    setNames := fun l w => { w with names := l }
    decode := fun l => match text8 l with | some t => pure (str t) | none => err (named "UnicodeDecodeError" "")
    shown := shownW
    errorString := fun _ => "?"
    newInt := fun n => pure (intId n)
    newError := fun t => do
      let i := 910000 + (← getw).errs.length
      modw fun w => { w with errs := (i, t, 0, 0) :: w.errs }; return i
    hasDoctype := do match (← getw).dt with | 0 => return false | 1 => return true | _ => err (.user 70)
    position := fun w => (1, w.col) }

/-! ### The case -/
def refOf (j : Json) : Obj := match j with
  | .num n => if n.mantissa < 0 then (if n.mantissa < -1000 then 2000000 + ((-n.mantissa).toNat - 1001) else 1000000 + ((-n.mantissa).toNat - 1)) else n.mantissa.toNat
  | _ => 0
def actOf (j : Json) : Act := match j with
  | .arr #[.str "raise", n] => .raise (n.getNat?.toOption.getD 0)
  | .arr #[.str "clear", e] => .clear (refOf e)
  | .arr #[.str "append", e, c] => .append (refOf e) (refOf c)
  | .arr #[.str "append4", e, c] => .append4 (refOf e) (refOf c)
  | .arr #[.str "pop", e] => .pop (refOf e)
  | .arr #[.str "text", e, c] => .text (refOf e) (refOf c)
  | .arr #[.str "attrib", e, c] => .attrib (refOf e) (refOf c)
  | .arr #[.str "ret", v] => .ret v
  | .arr #[.str "retref", v] => .ret (toJson (refOf v))
  | .arr #[.str "retrefs", .arr v] => .ret (.arr (v.map fun x => toJson (refOf x)))
  | _ => .raise 0
def facOf (k : String) : Obj := match k with
  | "mk" => 900021 | "sub" => 900022 | "raise" => 900023 | "tup" => 900024 | "endmk" => 900025 | "datamk" => 900026
  | k => 3000000 + refOf (toJson (((k.drop 4).toString.toInt?).getD 0))
/-- One call on the builder -/
def buildOf (E : BIO Wd) (op : String) (a : List (Option Obj)) (raw : List Json) : Mw Res := do
  let r (i : Nat) : Obj := (a.getD i none).getD 0
  let obj (m : Mw Obj) : Mw Res := do return .obj (← m)
  let ini : Mw Res := do builderInit E tbId (r 0) (r 1) (r 2) (raw.getD 3 .null == .bool true) (raw.getD 4 .null == .bool true); return .obj 0
  match op.splitOn "|" with
  | ["tb"] => do
    let old ← now (·.next)
    modify fun s => { s with next := tbId }
    let _ ← builderNew E
    modify fun s => { s with next := old }
    ini
  | ["init2"] => ini
  | ["setfac"] => obj (setFactories E (r 0) (r 1))
  | ["events", kind, names] => do
    let g := if kind = "list" then 900030 else if kind = "raise" then 900031 else 900032
    let l := if names = "-" then ["end"] else names.splitOn ","
    let h (n : String) : Option Obj := if l.contains n then some (strId (n.toList.map Char.toNat)) else none
    updB tbId fun b => { b with eventsAppend := some g, startEvent := h "start", endEvent := h "end", startNsEvent := h "start-ns", endNsEvent := h "end-ns", commentEvent := h "comment", piEvent := h "pi" }
    return .obj 0
  | ["start"] => obj (startMethod E tbId (r 0) (r 1))
  | ["data"] => obj (dataMethod E tbId (r 0))
  | ["datab"] => obj do dataMethod E tbId (← bytesNew (raw.map fun j => j.getNat?.toOption.getD 0))
  | ["end"] => obj (endMethod E tbId (r 0))
  | ["comment"] => obj (commentMethod E tbId (r 0))
  | ["pi"] => obj (piMethod E tbId (r 0) (a.getD 1 none))
  | ["close"] => obj (closeMethod E tbId)
  | ["ns"] => do
    let t (s : String) : Obj := strId (s.toList.map Char.toNat)
    let _ ← handleStartNs E tbId (t "p") (t "u")
    let _ ← handleStart E tbId (t "{u}a") none
    let _ ← handleEnd E tbId 0
    -- `expat_end_ns_handler` gives None to the builder, not the prefix.
    let _ ← handleEndNs E tbId 0
    return .obj 0
  | ["btext"] => if isE (r 0) then obj (textGetter E.toIO (r 0)) else return .obj 0
  | ["btail"] => if isE (r 0) then obj (tailGetter E.toIO (r 0)) else return .obj 0
  | ["bsettext"] => if isE (r 0) then do textSetter (r 0) (some (r 1)); return .obj 0 else return .obj 0
  | _ => return .js "?"
def natsJ (j : Json) : List Nat := match j with | .arr a => a.toList.map fun x => x.getNat?.toOption.getD 0 | _ => []
def optJ (j : Json) : Option (List Nat) := match j with | .null => none | j => some (natsJ j)
/-- One document: what expat calls, in order -/
def feedOf (E : XIO Wd) (j : Json) : Mw Res := do
  let get (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let has := natsJ (get "methods")
  let bad := natsJ (get "raise")
  let m (i : Nat) : Option Obj := if has.contains i then some ((if bad.contains i then 900080 else 900040) + i) else none
  let builder := get "methods" == .null
  let ent ← mkDict (match get "entity" with | .arr a => a.toList.map (fun p => match p with | .arr #[k, v] => (strId (natsJ k), refOf v) | _ => (0, 0)) | _ => [])
  modw fun w => { w with names := [], dt := (get "doctype").getNat?.toOption.getD 0, bad := natsJ (get "raise") }
  let p : Parser := { target := if builder then tbId else 1, entity := ent, startNs := m 0, endNs := m 1, start := m 2, data := m 3, end_ := m 4, comment := m 5, pi := m 6, doctype := m 7 }
  let mut e : Option Exc := none
  for c in (match get "calls" with | .arr a => a.toList | _ => []) do
    let step (h : H Wd) (e : Option Exc) : Mw (Option Exc) := fun s => let (e, s) := h e s; (.ok e, s)
    match c with
    | .arr #[.str "start", n, .arr l] => e ← step (startHandler E p (natsJ n) (l.toList.map fun q => match q with | .arr #[k, v] => (natsJ k, natsJ v) | _ => ([], []))) e
    | .arr #[.str "data", t] => e ← step (dataHandler E p (natsJ t)) e
    | .arr #[.str "end", t] => e ← step (endHandler E p (natsJ t)) e
    | .arr #[.str "start_ns", a, b] => e ← step (startNsHandler E p (optJ a) (optJ b)) e
    | .arr #[.str "end_ns", a] => e ← step (endNsHandler E p (optJ a)) e
    | .arr #[.str "comment", t] => e ← step (commentHandler E p (natsJ t)) e
    | .arr #[.str "doctype", n, a, b] => e ← step (doctypeHandler E p (natsJ n) (optJ a) (optJ b)) e
    | .arr #[.str "pi", a, b] => e ← step (piHandler E p (natsJ a) (natsJ b)) e
    | .arr #[.str "default", t, k] => do
      modw fun w => { w with col := k.getNat?.toOption.getD 0 }
      e ← step (defaultHandler E p (natsJ t)) e
    | _ => pure ()
  match e with
  | none => return .obj 0
  | some (.user n) => match (← getw).errs.find? (·.1 == n) with
    | some (_, t, c, q) => do
      let num (x : Obj) : Json := toJson ((x : Int) - 2 ^ 80 - 2 ^ 70)
      return .js (.arr #["exc", "ParseError", toJson t, num c, .arr ((listOfW q (← getw)).map num).toArray])
    | none => err (.user n)
  | some x => err x

/-! ### The object XMLParser -/
def putAt {α : Type} (l : List (Nat × α)) (i : Nat) (a : α) : List (Nat × α) := (i, a) :: l.filter (·.1 ≠ i)
def xpOf (w : Wd) (x : Nat) : ExpatS := (w.xs.lookup x).getD default
def modX (x : Nat) (f : ExpatS → ExpatS) : Mw Unit := modw fun w => { w with xs := putAt w.xs x (f (xpOf w x)) }
/-- What expat calls, with latin-1 as UTF-8 -/
def callsOf (E : XIO Wd) (p : Parser) (latin : Bool) (on : List Tell) (c : Json) : Option (H Wd) :=
  let g (j : Json) : List Nat := let l := natsJ j; if latin then l.flatMap fun b => if b < 128 then [b] else [192 + b / 64, 128 + b % 64] else l
  let o (j : Json) : Option (List Nat) := if j == .null then none else some (g j)
  match c with
    | .arr #[.str "start", n, .arr l] => if on.contains .elementHandler then startHandler E p (g n) (l.toList.map fun q => match q with | .arr #[k, v] => (g k, g v) | _ => ([], [])) else none
    | .arr #[.str "data", t] => if on.contains .dataHandler then dataHandler E p (g t) else none
    | .arr #[.str "end", t] => if on.contains .elementHandler then endHandler E p (g t) else none
    | .arr #[.str "start_ns", a, b] => if on.contains .namespaceHandler then startNsHandler E p (o a) (o b) else none
    | .arr #[.str "end_ns", a] => if on.contains .namespaceHandler then endNsHandler E p (o a) else none
    | .arr #[.str "comment", t] => if on.contains .commentHandler then commentHandler E p (g t) else none
    | .arr #[.str "doctype", n, a, b] => if on.contains .doctypeHandler then doctypeHandler E p (g n) (o a) (o b) else none
    | .arr #[.str "pi", a, b] => if on.contains .piHandler then piHandler E p (g a) (g b) else none
    | .arr #[.str "default", t, _] => if on.contains .defaultHandler then defaultHandler E p (g t) else none
    | _ => none
def isCall (k : String) (c : Json) : Bool := match c with | .arr a => a.getD 0 .null == .str k | _ => false
partial def expatRun (E : XIO Wd) (p : Parser) (x : Nat) (data : List Nat) (e : Option Exc) : Mw (Bool × Option Exc) := do
  let st := xpOf (← getw) x
  if data = [] then return (true, e)
  let run (calls : List Json) (e : Option Exc) : Mw (Option Exc) := do
    let mut e := e
    modw fun w => { w with col := st.col }
    for c in calls do
      match callsOf E p st.latin st.on c with
      | some h => e ← (fun s => let (e, s) := h e s; (.ok e, s) : Mw (Option Exc))
      | none => pure ()
    return e
  let failed (code : Nat) : Mw (Bool × Option Exc) := do modX x fun t => { t with bad := true, code := code }; return (false, e)
  match st.parts with
  | (b, calls) :: rest =>
    if data.take b.length = b then do
      let e ← run calls e
      modX x fun t => { t with parts := rest, root := t.root || calls.any (isCall "start"), depth := t.depth + (calls.filter (isCall "start")).length - (calls.filter (isCall "end")).length, col := t.col + if st.latin then b.length else ((text8 b).getD "").length }
      expatRun E p x (data.drop b.length) e
    else if data ≠ [97] then failed 4
    else if st.depth > 0 then do
      let e ← run [.arr #[.str "data", toJson [97]]] e
      modX x fun t => { t with col := t.col + 1 }; return (true, e)
    else if st.root then failed 9 else do modX x fun t => { t with word := true }; return (true, e)
  | [] => failed (if data = [97] then 9 else 4)
def pworld (base : Array Desc) : PIO Wd :=
  let B := xworld base 0
  let W := world base 0
  let str (t : String) : Obj := strId (t.toList.map Char.toNat)
  let X : XIO Wd := { B with
    isBuilder := (· ≠ 900066)
    errorString := fun n => if n = 3 then "no element found" else if n = 4 then "not well-formed (invalid token)" else if n = 2 then "syntax error" else if n = 9 then "junk after document element" else if n = 36 then "parsing finished" else "?"
    call := fun f l => if f = 900060 then do
        if l ≠ [intId 65536] then err (.user 1000)
        match (← getw).reads with
        | [] => return strId []
        | o :: l => do modw fun w => { w with reads := l }; if o = 900061 then err (.user 57) else return o
      -- a method that raises; the target may be one of an older `__init__`
      else if 900080 ≤ f ∧ f < 900089 then B.call f l
      -- `close` of a TreeBuilder
      else if 10 ^ 9 ≤ f ∧ f < 2 * 10 ^ 9 then closeMethod B.toBIO (f - 10 ^ 9)
      else B.call f l
    getAttr := fun x n =>
      if x = 900062 then (if n = "append" then return 900030 else err (.user 1001)) else if x = 900063 then return 900031 else if x = 900064 then return 900032
      else if x = 900065 then return 900060
      else if x = 900066 then do
        let i := methodNames.idxOf n
        if (← getw).has.contains i then return (if (← getw).bad.contains i then 900080 else 900040) + i
        if (← getw).badget = i then err (.user (80 + i))
        err (named "AttributeError" "")
      else if (tbId = x ∨ (1000000 ≤ x ∧ methodNames.contains n)) then (if ["start", "data", "end", "comment", "pi", "close"].contains n then return (if n = "close" then 10 ^ 9 + x else 900070) else err (named "AttributeError" ""))
      else B.getAttr x n }
  { liftX X with
    create := fun enc => lift do
      let w ← getw
      let x := w.xs.length + 1
      modw fun w => { w with xs := (x, { parts := w.doc, latin := enc == some (ascii "iso-8859-1") }) :: w.xs }
      return x
    tell := fun x t s => (lift (modX x fun q => match t with
      | .utf8 => if q.started then q else { q with latin := false }
      | t => { q with on := t :: q.on }) s).2
    parse := fun x data final s =>
      let self := s.w.w.cur
      let q := getXP s self
      let p : Parser := ⟨q.target.getD 0, q.entity.getD 0, q.startNs, q.endNs, q.start, q.data, q.end_, q.comment, q.pi, q.doctype⟩
      let m : Mw (Bool × List (List Nat × Obj)) := do
        modw fun w => { w with names := q.names.getD [] }
        if (xpOf (← getw) x).over then do modX x fun t => { t with code := 36 }; return (false, (← getw).names)
        if (xpOf (← getw) x).bad then return (false, (← getw).names)
        modX x fun t => { t with started := true }
        let (ok, e) ← expatRun X p x data none
        let mut ok := ok
        if ok && final then do
          let short := (xpOf (← getw) x).depth > 0 || !(xpOf (← getw) x).root
          modX x fun t => { t with over := !short, bad := short, code := if t.word then 2 else 3 }
          ok := !short
        match e with
        | some e => do modw fun w => { w with errs := w.errs }; err e
        | none => return (ok, (← getw).names)
      match lift m s with
      | (.ok (ok, n), s) => (.ok ok, putXP s self { getXP s self with names := some n })
      | (.error e, s) => (.error e, putXP s self { getXP s self with names := some s.w.w.names })
    errorCode := fun x s => (xpOf s.w.w x).code
    place := fun x s => (1, (xpOf s.w.w x).col)
    isAttributeError := fun e _ => match e with | .py (.named "AttributeError" _) => true | _ => false
    utf8 := fun x => if (W.chars x).any (fun c => 0xD800 ≤ c ∧ c < 0xE000) then err (named "UnicodeEncodeError" "'utf-8' codec can't encode character '\\ud800' in position 0: surrogates not allowed") else return (String.ofList ((W.chars x).map Char.ofNat)).toUTF8.toList.map (·.toNat)
    encodePass := fun x => return (W.chars x).flatMap fun c => if 0xD800 ≤ c ∧ c < 0xE000 then [224 + c / 4096, 128 + c / 64 % 64, 128 + c % 64] else (String.ofList [Char.ofNat c]).toUTF8.toList.map (·.toNat)
    buffer := fun x => if W.isBytes x then return (W.chars x).length else err (typeError s!"a bytes-like object is required, not '{if x = 0 then "NoneType" else cut 100 (if isE x then (if isSub x then "Sub" else "xml.etree.ElementTree.Element") else W.tpName x)}'")
    memory := fun x _ => W.chars x
    release := fun _ s => s
    hasDeferral := true
    version := (2, 9, 0) }
def docOf (j : Json) : List (List Nat × List Json) := match j with
  | .arr a => a.toList.map fun p => match p with | .arr #[b, .arr c] => (natsJ b, c.toList) | _ => ([], [])
  | _ => []
/-- One call on the parser of the case -/
def parserOf (base : Array Desc) (op : String) (a : List (Option Obj)) (raw : Json) (s0 : S Wd) : Except Exc Res × S Wd :=
  let E := pworld base
  let get (k : String) : Json := (raw.getObjVal? k).toOption.getD .null
  let self := s0.w.cur
  let raw0 : Obj := (a.getD 0 none).getD 0
  let item (j : Json) : Obj := match j with
    | .str "raise" => 900061
    | .arr #[.str "s", l] => strId (natsJ l)
    | .arr #[.str "b", l] => 900100 + 0 * (natsJ l).length
    | j => refOf j
  let m : M (PW Wd) Obj := match op with
    | "pnew" => do
      let old ← now (·.next)
      let x ← parserNew none none
      modify fun s => { s with next := old, w := { s.w with ps := fun y => if y = 950000 then s.w.ps x else s.w.ps y, w := { s.w.w with cur := 950000 } } }
      return 0
    | "pinit" => do
      let ms := get "methods"
      lift (modw fun w => { w with doc := docOf (get "doc"), has := natsJ ms, bad := natsJ (get "raise"), badget := (get "badget").getNat?.toOption.getD 99, dt := (get "doctype").getNat?.toOption.getD 0 })
      parserInit E self (if ms == .null then 0 else if ms == .str "tb" then tbId else 900066) (match get "encoding" with | .str t => some (ascii t) | _ => none)
      for (k, v) in (match get "entity" with | Json.arr a => a.toList.map (fun p => match p with | Json.arr #[k, v] => (strId (natsJ k), refOf v) | _ => (0, 0)) | _ => []) do
        E.dictSet ((← now fun s => (getXP s self).entity).getD 0) k v
      return 0
    | "pfeed" => do
      let x ← match raw with
        | .arr #[.str "b", l] => lift (bytesNew (natsJ l))
        | j => pure (item j)
      parserFeed E self x
    | "pclose" => parserClose E self
    | "pflush" => parserFlush E self
    | "pversion" => versionGetter E self
    | "pwhole" => fun s =>
      let mk : Mw (List Obj) := (match raw with | Json.arr a => a.toList | _ => []).mapM fun (j : Json) => match j with
        | .arr #[.str "b", l] => bytesNew (natsJ l)
        | j => pure (item j)
      let s := match lift mk s with | (.ok l, s) => { s with w := { s.w with w := { s.w.w with reads := l } } } | (_, s) => s
      (parseWhole E 100 self (if raw == .null then 0 else 900065) s).getD (.error (.user 1002), s)
    | "psetev" => do
      let q := match get "queue" with | .str "list" => 900062 | .str "raise" => 900063 | .str "data" => 900064 | j => refOf j
      match get "events" with
      | .null => setEvents E self q none
      | .arr l => do
        let l ← l.toList.mapM fun (j : Json) => match j with
          | .arr #[.str "b", l] => lift (bytesNew (natsJ l))
          | j => pure (item j)
        let t ← lift (mkList 1 l)
        setEvents E self q (some t)
      | j => setEvents E self q (some (refOf j))
    | _ => err (.user 1003)
  let _ := raw0
  match m (upW s0 s0.w.ps) with
  | (r, s) =>
    let t := downW s
    let t := { t with w := { t.w with ps := s.w.ps } }
    match r with
    | .ok x => (.ok (.obj x), t)
    | .error (.user n) => match t.w.errs.find? (·.1 == n) with
      | some (_, text, c, q) =>
        let num (x : Obj) : Json := toJson ((x : Int) - 2 ^ 80 - 2 ^ 70)
        (.ok (.js (.arr #["exc", "ParseError", toJson text, num c, .arr ((listOfW q t.w).map num).toArray])), t)
      | none => (.error (.user n), t)
    | .error e => (.error e, t)
def nats (j : Json) : List Nat := match j with | .arr a => a.toList.map fun x => x.getNat?.toOption.getD 0 | _ => []
def refs (j : Json) : List Obj := match j with | .arr a => a.toList.map refOf | _ => []
def pairsOf (j : Json) : List (Obj × Obj) := match j with
  | .arr a => a.toList.map fun p => match p with | .arr #[k, v] => (refOf k, refOf v) | _ => (0, 0)
  | _ => []
def descIn (j : Json) : Desc := match j with
  | .arr #[.str "none"] => .none
  | .arr #[.str "str", l, .bool s] => .str (nats l) s
  | .arr #[.str "bytes", l] => .bytes (nats l)
  | .arr #[.str "int", .str n] => .int (n.toInt?.getD 0)
  | .arr #[.str "list", _, .bool s] => .list s
  | .arr #[.str "tuple", _] => .tuple
  | .arr #[.str "dict", .str k, _] => .dict k
  | .arr #[.str "slice", a, b, c] => .slice (refOf a) (refOf b) (refOf c)
  | .arr #[.str "x", o] => .x (match o with | .obj m => m.toList.map fun (k, v) => (k, match v with | .arr a => a.toList.map actOf | _ => []) | _ => [])
  | _ => .other

/-- The state at the end as JSON; an object has the number of its first place. -/
partial def ser (D : Obj → Desc) (s : S Wd) (x : Obj) (seen : Array Obj) : Json × Array Obj :=
  let many (l : List Obj) (seen : Array Obj) : Array Json × Array Obj := l.foldl (fun (out, seen) y => let (j, seen) := ser D s y seen; (out.push j, seen)) (#[], seen)
  if !isE x && (match D x with | .none | .str .. | .bytes _ | .int _ => true | _ => false) then
    (match D x with
      | .none => .null
      | .str l sub => .arr #[if sub then "S" else "s", toJson l]
      | .bytes l => .arr #["b", toJson l]
      | .int n => .arr #["i", toJson (toString n)]
      | _ => .null, seen)
  else match seen.findIdx? (· == x) with
    | some i => (.arr #["#", toJson i], seen)
    | none =>
      let seen := seen.push x
      if isE x then
        let e := s.get x
        let (a, seen) := many [e.tag, e.text.obj, e.tail.obj] seen
        let (d, seen) := match e.extra with
          | none => (toJson 0, seen)
          | some y => match y.attrib with
            | none => (toJson 1, seen)
            | some d => ser D s d seen
        let (k, seen) := many (kids s x) seen
        (.arr (#[Json.str <| if isSub x then "E" else "e"] ++ a ++ #[d, .arr k, toJson (match e.extra with | none => 0 | some y => 64 + if y.inline then 0 else 8 * y.allocated)]), seen)
      else match D x with
        | .list sub => let (a, seen) := many (listOfW x s.w) seen; (.arr (#[Json.str <| if sub then "L" else "l"] ++ a), seen)
        | .tuple => let (a, seen) := many (listOfW x s.w) seen; (.arr (#[Json.str "t"] ++ a), seen)
        | .dict k => let (a, seen) := many ((dictOfW x s.w).flatMap fun p => [p.1, p.2]) seen; (.arr (#[toJson k] ++ a), seen)
        | .slice .. => (.arr #["sl"], seen)
        | .x _ => (.arr #["x"], seen)
        | _ => (.arr #["?"], seen)

def excJ : Exc → Json
  | .py e => .arr #["exc", toJson e.className, toJson e.message]
  | .user n => .arr #["exc", "Boom", toJson (toString n)]
/-- One call. The mirrors of the first and the second group -/
def callOf (E : IO Wd) (op : String) (a : List (Option Obj)) (n : Nat) : Mw Res := do
  let r (i : Nat) : Obj := (a.getD i none).getD 0
  let o (i : Nat) : Option Obj := a.getD i none
  let obj (m : Mw Obj) : Mw Res := do return .obj (← m)
  let unit (m : Mw Unit) : Mw Res := do m; return .obj 0
  let args : List Obj := (a.drop 2).filterMap id
  /- `Element(...)` and `Sub(...)`: the type is called with a new dict of the keywords -/
  let kw (d : Option Obj) : Mw (Option Obj) := match d with
    | none => pure none
    | some d => do if (dictOfW d (← getw)).isEmpty then return none else return some (← mkDict (dictOfW d (← getw)))
  match op with
  | "tag" => obj (tagGetter (r 0))
  | "text" => obj (textGetter E (r 0))
  | "tail" => obj (tailGetter E (r 0))
  | "attrib" => obj (attribGetter E (r 0))
  | "settag" => unit (tagSetter (r 0) (o 1))
  | "settext" => unit (textSetter (r 0) (o 1))
  | "settail" => unit (tailSetter (r 0) (o 1))
  | "setattrib" => unit (attribSetter E (r 0) (o 1))
  | "Element" => obj do
    let k ← kw (o 1)
    let x ← elementNew E 900001 args k
    elementInit E x args k; return x
  | "Sub" => obj do
    let k ← kw (o 1)
    let old ← now (·.next)
    modify fun s => { s with next := 2000500 + n }
    let x ← elementNew E 900002 args k
    modify fun s => { s with next := old }
    elementInit E x args k; return x
  | "init" => unit do elementInit E (r 0) args (← kw (o 1))
  | "SubElement" => obj do subelement E args (← kw (o 1))
  | "clear" => obj (clear E (r 0))
  | "copy" => obj (copy E (r 0))
  | "deepcopy" => do
    let memo ← E.newDict
    let x ← deepcopyImpl E (deepcopyOf E fun x m => E.call 0 [x, m]) 1000 (r 0) memo
    modw fun w => { w with lists := put w.lists 899999 [] }
    let n := (dictOfW memo (← getw)).length
    return .obj (← mkList 2 [x, intId n])
  | "sizeof" => return .js (toJson (← sizeOf E (r 0)))
  | "getstate" => obj (getState E (r 0))
  | "setstate" => obj (setState E (fun _ _ => err (.user 0)) (r 0) (r 1))
  | "find" => obj (find E 1000 (r 0) (r 1) (o 2))
  | "findtext" => obj (findtext E 1000 (r 0) (r 1) (o 2) (o 3))
  | "findall" => obj (findall E 1000 (r 0) (r 1) (o 2))
  | "iterfind" => obj (iterfind E (r 0) (r 1) (o 2))
  | "get" => obj (getKey E (r 0) (r 1) (o 2))
  | "bool" => return .js (toJson (← bool E (r 0)))
  | "len" => return .js (toJson (← length (r 0)))
  | "keys" => obj (keys E (r 0))
  | "items" => obj (items E (r 0))
  | "makeelement" => obj (makeElement E (r 0) (r 1) (r 2))
  | "repr" => obj (reprOf E (r 0) false)
  | "set" => obj (setKey E (r 0) (r 1) (r 2))
  | "getitem" => obj (subscr E (r 0) (r 1))
  | "setitem" => unit (assSubscr E (r 0) (r 1) (o 2))
  | "delitem" => unit (assSubscr E (r 0) (r 1) none)
  | "iter" | "itertext" => obj do
    let it ← if op = "iter" then iter E (r 0) (o 1) else itertext E (r 0)
    let mut out := []
    -- at most 60 answers
    for _ in List.range 60 do
      match ← next E it 100000 with
      | none => return ← mkList 1 out.reverse
      | some x => out := x :: out
    mkList 1 out.reverse
  | _ => return .js "?"
def arr (j : Json) (k : String) : List Json := match j.getObjVal? k with | .ok (.arr a) => a.toList | _ => []
def run (fn : String) (j : Json) : Except String Json := do
  let objs := arr j "objs"
  let base := (objs.map descIn).toArray
  let E := world base 0
  let w : Wd := objs.zipIdx.foldl (fun w (o, i) => match o with
    | .arr #[.str "list", l, _] => { w with lists := (i, refs l) :: w.lists }
    | .arr #[.str "tuple", l] => { w with lists := (i, refs l) :: w.lists }
    | .arr #[.str "dict", _, l] => { w with dicts := (i, pairsOf l) :: w.dicts }
    | _ => w) { strict := (j.getObjVal? "strict").toOption == some (.bool true) }
  -- a key that comes twice
  let w := { w with dicts := w.dicts.map fun (i, l) => (i, l.foldl (fun l p => setPair (descOf base) w l p.1 p.2) []) }
  let mut s : S Wd := { el := fun _ => none, it := fun _ => none, tb := fun _ => none, next := 1000000, reprs := [], w := w }
  let els := arr j "els"
  let idOf (i : Nat) (e : Json) : Obj := (if (e.getObjVal? "sub").toOption == some (.bool true) then 2000000 else 1000000) + i
  for (e, i) in els.zipIdx do
    let f (k : String) : Obj := refOf ((e.getObjVal? k).toOption.getD .null)
    let b (k : String) : Bool := (e.getObjVal? k).toOption == some (.bool true)
    let x := idOf i e
    s := { s with next := x }
    s := (elementNew E (if b "sub" then 900002 else 900001) [] none s).2
    s := s.put x { s.get x with tag := f "tag", text := ⟨f "text", b "jt" && E.isListExact (f "text")⟩, tail := ⟨f "tail", b "jl" && E.isListExact (f "tail")⟩ }
    match (e.getObjVal? "attrib").toOption with
    | none | some .null => if b "extra" then s := (createExtra x none s).2
    | some d => s := (attribSetter E x (some (refOf d)) s).2
  for (e, i) in els.zipIdx do
    for c in arr e "kids" do s := (addSubelement E (idOf i e) (refOf c) s).2
  s := { s with next := 1001000, w := { s.w with events := 2 ^ 40 + 1, lists := put s.w.lists (2 ^ 40 + 1) [], held := els.zipIdx.map (fun (e, i) => idOf i e) ++ List.range objs.length } }
  let mut out : Array Res := #[]
  let mut results : Array Obj := #[]
  for (op, n) in (arr j "ops").zipIdx do
    match op with
    | .arr a =>
      let args : List (Option Obj) := a.toList.tail.map fun
        | .null => none
        | .arr #[.str "r", i] => some (results.getD (i.getNat?.toOption.getD 0) 0)
        | .str k => some (facOf k)
        | r => some (refOf r)
      let name := (a.getD 0 .null).getStr?.toOption.getD ""
      let (r, s') := if name.startsWith "p" && fn = "etc.parser" then parserOf base name args (a.getD 1 .null) s else if name = "feed" then feedOf (xworld base 0) (a.getD 1 .null) s else if fn = "etc.build" ∨ fn = "etc.expat" ∨ fn = "etc.parser" then buildOf (bworld base 0) name args a.toList.tail s else callOf E name args n s
      s := s'
      match r with
      | .ok (.obj x) => out := out.push (.obj x); results := results.push x; s := { s with w := { s.w with held := x :: s.w.held } }
      | .ok r => out := out.push r; results := results.push 0
      | .error e => out := out.push (.js (excJ e)); results := results.push 0
    | _ => pure ()
  let mut seen : Array Obj := #[]
  let mut res : Array Json := #[]
  let D := descOf base
  for r in out do
    match r with
    | .js x => res := res.push x
    | .obj x => let (k, q) := ser D s x seen; res := res.push k; seen := q
  let mut state : Array Json := #[]
  for x in els.zipIdx.map (fun (e, i) => idOf i e) ++ List.range objs.length do
    let (k, q) := ser D s x seen; state := state.push k; seen := q
  if fn = "etc.build" ∨ fn = "etc.expat" ∨ fn = "etc.parser" then let (k, _) := ser D s s.w.events seen; state := state.push k
  return Json.mkObj [("ok", .arr #[.arr res, .arr state, toJson s.w.warns])]
end PyLean.TextLibs.EtC
