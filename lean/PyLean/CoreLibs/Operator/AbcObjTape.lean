import PyLean.CoreLibs.Operator.AbcObjLaws
import PyLean.CoreLibs.Functools.EffTape

/-!
A concrete world for the bodies of `AbcObj.lean`: every operation on a scripted object writes a line to a log and takes its
outcome, and what it does to the caches meanwhile, from a tape. difftest/corelibs_abc_diff.py runs the CPython functions on
objects with the same scripts and compares the outcome, the log, the caches, the counter and the flags. `AbcObjWrong.lean`
runs wrong functions in it.

Labels: `o1` to `o4` are scripted objects, `K0` to `K7` classes whose metaclass is scripted (it fails to hash `K5` and `K6`),
`x0` to `x4` instances of the first five, `I0` and `I1` `_abc_data` objects, `L0` a list, `s:n` a `str`, `n:5` an `int`,
`tuple:` and `pair:` tuples, `w` an object without weak references, `bad` one that cannot be hashed.
-/

namespace PyLean.CoreLibs.Operator.AbcObj.Tape

open PyLean PyLean.CoreLibs.Functools.Eff
open PyLean.CoreLibs.Functools.Eff.Tape (label startsWith after splitOn decS)

def lab (r : Ref) : String := String.ofList (decS 200 (r / 2))

structure TS where
  tape : List (String × List (List String)) := []
  log : List String := []
  /-- The items of the set that is being filled. -/
  set : List String := []
  /-- `__abc_tpflags__` of the classes that have one, the types of the instances, and the items of `L0`. -/
  tp : List (String × String) := []
  types : List (String × String) := []
  list : List String := []
  /-- `K7` is gone. -/
  dead : Bool := false
  /-- The base of each class that has one among them. -/
  parent : List (String × String) := []
  deriving DecidableEq

abbrev M (α : Type) := AM TS α

/-! What a callback does to the state besides its outcome. -/

def addPlain (h : Heap) (i : Ref) (k : Slot) (c : Ref) : Heap :=
  if c ∈ h.members i k then h else h.upd i ((h.dataOf i).set k (h.members i k ++ [c]))

/-- A check of `c` by another ABC that shares `i` and whose hook says `k`. -/
def otherCheck (h : Heap) (i : Ref) (k : Slot) (c : Ref) : Heap :=
  if c ∈ h.members i .cache then h
  else
    let d := h.dataOf i
    if d.version < h.counter then
      addPlain (h.upd i { d with negative := d.negative.map fun _ => [], version := h.counter }) i k c
    else if c ∈ h.members i .negative then h else addPlain h i k c

def effect (s : St TS) : List String → St TS
  | ["reg", i, c] => (s.1, { addPlain s.2 (label i) .registry (label c) with counter := s.2.counter + 1 })
  | ["cache", i, c] => (s.1, otherCheck s.2 (label i) .cache (label c))
  | ["neg", i, c] => (s.1, otherCheck s.2 (label i) .negative (label c))
  | ["clear", i] =>
    let d := s.2.dataOf (label i)
    (s.1, s.2.upd (label i) { d with cache := d.cache.map fun _ => [], negative := d.negative.map fun _ => [] })
  | ["unreg", i] =>
    let d := s.2.dataOf (label i)
    (s.1, s.2.upd (label i) { d with registry := d.registry.map fun _ => [] })
  | ["type", x, c] => ({ s.1 with types := (x, c) :: s.1.types }, s.2)
  | ["append", c] => ({ s.1 with list := s.1.list ++ [c] }, s.2)
  | ["pop"] => ({ s.1 with list := s.1.list.dropLast }, s.2)
  | ["kill"] =>
    let f (o : Option (List Ref)) : Option (List Ref) := o.map fun l => l.filter fun c => c ≠ label "K7"
    ({ s.1 with dead := true },
     { s.2 with data := s.2.data.map fun p => (p.1, { p.2 with registry := f p.2.registry, cache := f p.2.cache, negative := f p.2.negative }) })
  | _ => s

def excOf : String → Option PyExc
  | "!A" => some (.named "AttributeError" "a")
  | "!V" => some (.valueError "v")
  | "!T" => some (.typeError "t")
  | _ => none

/-- One operation on a scripted object. -/
def step (line : String) : M String := fun s =>
  let (out, fx) := s.1.tape.headD ("!V", [])
  let s : St TS := ({ s.1 with tape := s.1.tape.drop 1, log := line :: s.1.log }, s.2)
  let s := fx.foldl effect s
  match excOf out with
  | some e => (.error e, s)
  | none => (.ok out, s)

def ref (m : M String) : M Ref := do pure (label (← m))

def isExt (s : String) : Bool := startsWith s "o"
def isClass (s : String) : Bool := startsWith s "K"

/-- What a name is called in the log. -/
def nm (s : String) : String := if startsWith s "s:" then after s "s:" else s

def insertS (x : String) : List String → List String
  | [] => [x]
  | y :: l => if y.toList.map Char.toNat < x.toList.map Char.toNat then y :: insertS x l else x :: y :: l
def sortS (l : List String) : List String := l.foldl (fun l x => insertS x l) []

def insertN (x : Ref) : List Ref → List Ref
  | [] => [x]
  | y :: l => if y < x then y :: insertN x l else x :: y :: l
def sortN : List Ref → List Ref
  | [] => []
  | x :: l => insertN x (sortN l)

theorem insertN_perm (x : Ref) : ∀ l, (insertN x l).Perm (x :: l)
  | [] => .refl _
  | y :: l => by
    unfold insertN; split
    · exact ((insertN_perm x l).cons y).trans (.swap x y l)
    · exact .refl _
theorem sortN_perm : ∀ l, (sortN l).Perm l
  | [] => .refl _
  | x :: l => (insertN_perm x (sortN l)).trans ((sortN_perm l).cons x)

/-- A set as the log shows it. -/
def showSet (l : List String) : String := "fs:" ++ ",".intercalate (sortS l)

def getattrT (o a : Ref) : M Ref :=
  let l := lab o
  if ¬ startsWith (lab a) "s:" then raise (.typeError "~attribute name must be string")
  else if isExt l || isClass l || startsWith l "x" then ref (step ("get " ++ l ++ " " ++ nm (lab a)))
  else raise (.named "AttributeError" "~")

/-- `o` in the log, the filled set with its items. -/
def shown (s : St TS) (o : Ref) : String := if lab o = "SET" then showSet s.1.set else lab o

def callT (f : Ref) (args : List Ref) (kw : List (String × Ref)) : M Ref := fun s =>
  if ¬ (isExt (lab f) ∨ lab f = "print") then (.error (.typeError "~not callable"), s)
  else ref (step ("call " ++ lab f ++ "(" ++ ",".intercalate (args.map lab ++ kw.map fun p => p.1 ++ "=" ++ lab p.2) ++ ")")) s

def truthT (o : Ref) : M Bool :=
  let l := lab o
  if l = "True" then pure true else if l = "False" then pure false
  else do pure (decide ((← step ("bool " ++ l)) = "True"))

def hashT (o : Ref) : M Unit :=
  if lab o = "K5" then raise (.typeError "~hash") else if lab o = "K6" then raise (.valueError "hash") else pure ()

/-- The classes above `c`, itself included. -/
def above (parent : List (String × String)) : Nat → String → List String
  | 0, c => [c]
  | n + 1, c => c :: match parent.lookup c with
    | some p => above parent n p
    | none => []

def pieces (l : List Piece) : String := "".intercalate (l.map fun p => match p with
  | .lit s => s
  | .obj o => nm (lab o))

def showSetN (l : List Ref) : String := if l = [] then "set()" else "{" ++ ", ".intercalate (sortS (l.map lab)) ++ "}"

def digits (n : Nat) : String := String.ofList (Functools.Eff.Tape.showInt n)

def intOf (s : String) : Option Int := if startsWith s "n:" then Functools.Eff.Tape.readInt (after s "n:").toList else none

def tape : AWorld TS where
  getattr := getattrT
  setattr := fun o a v s => (do let _ ← step ("set " ++ lab o ++ " " ++ nm (lab a) ++ " " ++ shown s v); pure () : M Unit) s
  call := callT
  truth := truthT
  iter o := if isExt (lab o) then ref (step ("iter " ++ lab o)) else raise (.typeError "~not iterable")
  next o := do
    let r ← step ("next " ++ lab o)
    pure (if r = "stop" then none else some (label r))
  issub a b := do pure (decide ((← step ("sub " ++ lab a ++ " " ++ lab b)) = "True"))
  superNew mcls name bases ns kw := ref (step ("super " ++ ",".intercalate ([mcls, name, bases, ns].map lab ++ kw.map fun p => p.1 ++ "=" ++ lab p.2)))
  mappingItems o := do pure ((splitOn '|' (after (← step ("items " ++ lab o)) "seq:")).map label)
  seqFast o :=
    let l := lab o
    if startsWith l "pair:" then pure ((splitOn ',' (after l "pair:")).map label)
    else raise (.typeError "items() returned non-iterable")
  unpack2 o :=
    match splitOn ',' (after (lab o) "pair:") with
    | [a, b] => pure (label a, label b)
    | _ => raise (if startsWith (lab o) "pair:" then .valueError "~unpack" else .typeError "~unpack")
  unpack4 o :=
    match splitOn ';' (after (lab o) "quad:") with
    | [a, b, c, d] => pure (label a, label b, label c, label d)
    | _ => raise (if startsWith (lab o) "quad:" then .valueError "~unpack" else .typeError "~unpack")
  newSet _ := fun s => (.ok (label "SET"), ({ s.1 with set := [] }, s.2))
  setAdd _ k := fun s =>
    if lab k = "bad" then (.error (.typeError "~unhashable"), s)
    else (.ok (), ({ s.1 with set := if lab k ∈ s.1.set then s.1.set else lab k :: s.1.set }, s.2))
  frozenOf o := pure o
  weakref o := if isExt (lab o) || isClass (lab o) || startsWith (lab o) "x" then pure () else raise (.typeError "weakref")
  setHas l o := do
    hashT o
    pure (decide (o ∈ l))
  order l _ := sortN l
  alive o s := !(lab o = "K7" && s.1.dead)
  isType o _ := isClass (lab o)
  typeOf o s := label ((s.1.types.lookup (lab o)).getD ("K" ++ after (lab o) "x"))
  isSubtype a b s := decide (lab b ∈ above s.1.parent 8 (lab a))
  tupleItems o := if startsWith (lab o) "tuple:" then some ((splitOn ',' (after (lab o) "tuple:")).map label) else none
  isList o := lab o = "L0"
  listItem _ i s := s.1.list[i]?.map label
  popTpflags o s :=
    ((s.1.tp.lookup (lab o)).map label, ({ s.1 with tp := s.1.tp.filter fun p => p.1 ≠ lab o }, s.2))
  exactInt o := intOf (lab o)
  immutable _ := false
  children c s := (s.1.parent.filter fun p => p.2 = lab c).map fun p => label p.1
  newData s := (label "new", s)
  repr o := if startsWith (lab o) "o" then ref (step ("repr " ++ lab o)) 
    else pure (label ("s:" ++ if startsWith (lab o) "n:" then after (lab o) "n:" else lab o))
  format o := if startsWith (lab o) "o" then ref (step ("format " ++ lab o)) else pure (label (if startsWith (lab o) "n:" then "s:" ++ after (lab o) "n:" else lab o))
  joined l := label ("s:" ++ pieces l)
  str s := label ("s:" ++ s)
  bool b := label (if b then "True" else "False")
  int n := label ("n:" ++ digits n)
  newDump a b c v := pure (label ("quad:" ++ ";".intercalate [showSetN a, showSetN b, showSetN c, "n:" ++ digits v]))
  none := label "None"
  notImplemented := label "NotImplemented"
  print := label "print"
  isAttrErr e := e.className = "AttributeError"
  isTypeErr e := e.className = "TypeError"
  order_perm l _ := sortN_perm l

end PyLean.CoreLibs.Operator.AbcObj.Tape
