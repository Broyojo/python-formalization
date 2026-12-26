import PyLean.CoreLibs.Functools.EffC3

/-!
A concrete world for the bodies of `Eff.lean`: every operation on a scripted object writes a line to a log and takes its
outcome from a tape. difftest/corelibs_diff.py runs the CPython function on objects with the same scripts, so both the
outcome and the order of the operations are compared; `EffWrong.lean` runs wrong functions in it.
-/

namespace PyLean.CoreLibs.Functools.Eff.Tape

open PyLean PyLean.CoreLibs.Functools PyLean.CoreLibs.Functools.Eff

/-! An object is named by a label: `o3` is scripted object 3, `int:5`, `str:x`, `glob:x`, `None`, `dict:a=o1`,
`tuple:o1,o2`, `new:x` a function made by the body. -/

def encS (s : String) : Nat := s.toList.foldr (fun c n => n * 2097152 + (c.toNat + 1)) 0

def decS : Nat → Nat → List Char
  | 0, _ => []
  | _, 0 => []
  | f + 1, n => Char.ofNat (n % 2097152 - 1) :: decS f (n / 2097152)

def label (s : String) : Ref := 2 * encS s + 1
def ofInt : Int → Ref
  | .ofNat n => 4 * n
  | .negSucc n => 4 * n + 2
def toInt (r : Ref) : Int := if r % 4 = 0 then .ofNat (r / 4) else .negSucc (r / 4)

/-! Decimal digits, written out so that the kernel evaluates them. -/

def digitsOf : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | f + 1, n, acc =>
    let acc := Char.ofNat (48 + n % 10) :: acc
    if n < 10 then acc else digitsOf f (n / 10) acc

def showInt : Int → List Char
  | .ofNat n => digitsOf (n + 1) n []
  | .negSucc n => '-' :: digitsOf (n + 2) (n + 1) []

def readNat (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldl (fun n c => n.bind fun n => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (10 * n + (c.toNat - 48)) else none) (some 0)

def readInt : List Char → Option Int
  | '-' :: cs => (readNat cs).map fun n => -(n : Int)
  | cs => (readNat cs).map fun n => (n : Int)

/-- The label of an object. -/
def lab (r : Ref) : String :=
  String.ofList (if r % 2 = 0 then 'i' :: 'n' :: 't' :: ':' :: showInt (toInt r) else decS 200 (r / 2))

def ofLab (s : String) : Ref :=
  match s.toList with
  | 'i' :: 'n' :: 't' :: ':' :: cs => match readInt cs with
    | some i => ofInt i
    | none => label s
  | _ => label s

structure TS where
  /-- The outcomes each operation can have, by its key. -/
  vals : List (String × List String)
  tape : List Nat
  log : List String
  deriving DecidableEq

def note (s : String) : EM TS Unit := fun t => (.ok (), { t with log := s :: t.log })

/-- The next outcome of an operation with these keys, the first one that is in the table. -/
def pick (keys : List String) : EM TS String := fun t =>
  let xs := (keys.findSome? (fun k => t.vals.lookup k)).getD []
  let n := t.tape.headD 0
  let t' := { t with tape := t.tape.drop 1 }
  match (xs[n % xs.length]?).getD "!V" with
  | "!A" => (.error (.named "AttributeError" "a"), t')
  | "!V" => (.error (.valueError "v"), t')
  | "!T" => (.error (.typeError "t"), t')
  | "!S" => (.error .stopIteration, t')
  | "!R" => (.error (.named "RuntimeError" "r"), t')
  | s => (.ok s, t')

def isObj (s : String) : Bool := match s.toList with
  | ['o', d] => d.isDigit
  | _ => false

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList
def after (s p : String) : String := String.ofList (s.toList.drop p.length)
def splitOn (c : Char) (s : String) : List String :=
  if s.isEmpty then [] else (s.toList.splitOn c).map String.ofList

/-- The globals that the difftest replaces by scripted objects. -/
def hooked (s : String) : Bool :=
  s ∈ ["glob:_partial_prepare_merger", "glob:_lru_cache_wrapper", "glob:warnings.warn"]

def items (s : String) : List String := splitOn ',' (after s "tuple:")
def tupleOf (l : List String) : String := "tuple:" ++ ",".intercalate l
def dictItems (s : String) : List (String × String) :=
  (splitOn ',' (after s "dict:")).map (fun p => match splitOn '=' p with
    | [k, v] => (k, v)
    | _ => (p, ""))
def dictOf (l : List (String × String)) : String := "dict:" ++ ",".intercalate (l.map (fun p => p.1 ++ "=" ++ p.2))

def classKinds : String → List Kind
  | "glob:int" => [.int] | "glob:bool" => [.int, .bool] | "glob:partial" => [.partialObj]
  | "glob:partialmethod" => [.partialmethodObj] | "glob:staticmethod" => [.staticMethod]
  | "glob:MethodType" => [.methodObj] | "glob:tuple" => [.tuple] | "glob:dict" => [.dict] | _ => []

def staticKinds (s : String) : List Kind :=
  if startsWith s "int:" then [.int] else if s = "True" ∨ s = "False" then [.int, .bool]
  else if startsWith s "tuple:" then [.tuple] else if startsWith s "dict:" ∨ startsWith s "dsub:" then [.dict] else []

def opName : CmpOp → String
  | .lt => "<" | .le => "<=" | .eq => "==" | .ne => "!=" | .gt => ">" | .ge => ">="

def objs (f : EM TS String) : EM TS Ref := do pure (ofLab (← f))
def missing : EM TS Ref := raise (.named "AttributeError" "~")
def unscripted {α : Type} (s : String) : EM TS α := raise (.named "<unscripted>" s)

def getA (o a : String) : EM TS Ref :=
  if isObj o then do
    note ("get " ++ o ++ " " ++ a)
    objs (pick [a, "get"])
  else if startsWith o "type:" then pure (label (if a = "__module__" then "str:mod" else "str:" ++ after o "type:"))
  else if startsWith o "key:" ∧ a = "obj" then pure (label (after o "key:"))
  else if o = "new:d" ∧ a = "update" then pure (label "new:u")
  else if startsWith o "new:" ∧ a = "__dict__" then pure (label "new:d")
  else missing

/-- `next` until the end: at most `n` items. -/
def drain (o : String) : Nat → EM TS (List String)
  | 0 => unscripted "drain"
  | n + 1 => do
    note ("next " ++ o)
    let x ← pick ["next"]
    if x = "stop" then pure [] else do
      let xs ← drain o n
      pure (x :: xs)

def iterA (o : String) : EM TS String := do
  note ("iter " ++ o)
  pick ["iter"]

/-- `a1, ..., an = o` for an iterator, `UNPACK_SEQUENCE`, `got` items being there. -/
def unpackIt (it : String) (n : Nat) : Nat → List String → EM TS (List String)
  | 0, acc => do
    note ("next " ++ it)
    let x ← pick ["next"]
    if x = "stop" then pure acc.reverse
    else raise (.valueError s!"too many values to unpack (expected {n})")
  | k + 1, acc => do
    note ("next " ++ it)
    let x ← pick ["next"]
    if x = "stop" then raise (.valueError s!"not enough values to unpack (expected {n}, got {acc.length})")
    else unpackIt it n k (x :: acc)

def unpackA (o : String) (n : Nat) : EM TS (List String) :=
  if isObj o then do
    let it ← iterA o
    unpackIt it n n []
  else if startsWith o "tuple:" then pure (items o) else unscripted "unpack"

def callA (f : String) (args : List Ref) (kw : List (String × Ref)) : EM TS Ref :=
  if f = "o1" then raise (.typeError "'T1' object is not callable")
  else if isObj f ∨ hooked f then do
    note ("call " ++ f ++ "(" ++ ",".intercalate (args.map lab) ++ ";" ++
      ",".intercalate (kw.map (fun p => p.1 ++ "=" ++ lab p.2)) ++ ")")
    objs (pick ["call:" ++ f, "call"])
  else match f, args.map lab with
    | "new:u", _ => pure (label "None")
    | "glob:object.__new__", _ => pure (label "o4")
    | "glob:tuple", [t] =>
      if isObj t then do
        let it ← iterA t
        pure (label (tupleOf (← drain it 100)))
      else pure (label t)
    | "glob:dict", [d] => pure (label ("dict:" ++ after d "dsub:"))
    | _, _ => raise (.typeError "~object is not callable")

def boolRef (b : Bool) : Ref := label (if b then "True" else "False")

def tape : EWorld TS where
  getattr o a := getA (lab o) a
  setattr o a v :=
    let o := lab o
    if isObj o ∨ o = "new:key" ∨ startsWith o "glob:" then do
      note ("set " ++ o ++ " " ++ a ++ " " ++ lab v)
      if isObj o ∨ startsWith o "glob:" then
        let _ ← pick ["set"]
        pure ()
      else pure ()
    else pure ()
  call f args kw := callA (lab f) args kw
  isinst o k :=
    let o := lab o
    if isObj o then do
      note ("get " ++ o ++ " __class__")
      let c ← tryE (pick ["__class__"]) (fun e => e.className = "AttributeError") (pure "")
      pure (decide (k ∈ classKinds c))
    else pure (decide (k ∈ staticKinds o))
  truth o :=
    let l := lab o
    if isObj l then do
      note ("bool " ++ l)
      let b ← pick ["truth"]
      pure (decide (b = "True"))
    else pure (decide (l ∉ ["False", "None", "int:0", "tuple:", "dict:"]))
  cmp op a b :=
    let l := lab a
    if isObj l then do
      note ("cmp " ++ l ++ " " ++ opName op ++ " " ++ lab b)
      objs (pick ["cmp"])
    else if (a % 2 = 0 ∨ l = "True" ∨ l = "False") ∧ b % 2 = 0 then
      let x := if l = "True" then 1 else if l = "False" then 0 else toInt a
      let y := toInt b
      pure (boolRef (match op with
        | .lt => decide (x < y) | .le => decide (x ≤ y) | .eq => decide (x = y)
        | .ne => decide (x ≠ y) | .gt => decide (y < x) | .ge => decide (y ≤ x)))
    else unscripted "cmp"
  repr o :=
    let l := lab o
    if isObj l then do
      note ("repr " ++ l)
      let r ← pick ["repr"]
      pure (after r "str:")
    else if startsWith l "str:" then pure ("'" ++ after l "str:" ++ "'")
    else if startsWith l "int:" then pure (after l "int:") else pure l
  format o :=
    let l := lab o
    if isObj l then do
      note ("format " ++ l)
      let r ← pick ["format"]
      pure (after r "str:")
    else if startsWith l "str:" then pure (after l "str:")
    else if startsWith l "int:" then pure (after l "int:") else pure l
  setitem o k v := do
    note ("setitem " ++ lab o ++ " " ++ lab k ++ " " ++ lab v)
    let _ ← pick ["set"]
    pure ()
  item o k :=
    let l := lab o
    if isObj l then do
      note ("item " ++ l ++ " " ++ lab k)
      objs (pick ["item"])
    else match (items l).getLast? with
      | some x => pure (ofLab x)
      | none => unscripted "item"
  binop op a b :=
    let l := lab a
    let m := lab b
    if isObj l then do
      note ("binop " ++ op ++ " " ++ l ++ " " ++ m)
      objs (pick ["binop"])
    else if op = "-" then pure (ofInt (toInt a - toInt b))
    else if op = "*" then pure (label (tupleOf (List.replicate (toInt b).toNat (items l)).flatten))
    else if startsWith m "tuple:" then pure (label (tupleOf (items l ++ items m)))
    else raise (.typeError "~can only concatenate tuple")
  sliceFrom o i := pure (label (tupleOf ((items (lab o)).drop (toInt i).toNat)))
  mergeDicts a b := pure (label (dictOf (mergeKw (dictItems (lab a)) (dictItems (lab b)))))
  len o :=
    let l := lab o
    if isObj l then do
      note ("len " ++ l)
      let n ← pick ["len"]
      pure (toInt (ofLab n))
    else pure (items l).length
  iter o := objs (iterA (lab o))
  next o := do
    note ("next " ++ lab o)
    let x ← pick ["next"]
    pure (if x = "stop" then none else some (ofLab x))
  unpack2 o := do
    match ← unpackA (lab o) 2 with
    | [a, b] => pure (ofLab a, ofLab b)
    | _ => unscripted "unpack2"
  unpack4 o := do
    match ← unpackA (lab o) 4 with
    | [a, b, c, d] => pure (ofLab a, ofLab b, ofLab c, ofLab d)
    | _ => unscripted "unpack4"
  issub c k := pure (decide (lab c = "glob:Psub" ∧ k = .partialObj))
  callable o _ :=
    let l := lab o
    (isObj l && l != "o1") || startsWith l "glob:" || startsWith l "new:"
  typeOf o _ :=
    let l := lab o
    match l.toList with
    | ['o', d] => label ("type:T" ++ String.ofList [d])
    | _ => label (if startsWith l "dict:" then "glob:dict" else if startsWith l "dsub:" then "glob:dsub" else "type:?")
  new m s := (label (match m with
    | .dict => "dict:"
    | .tuple l => tupleOf (l.map lab)
    | .kwdict kw => dictOf (kw.map (fun p => (p.1, lab p.2)))
    | .strs l => tupleOf (l.map (fun x => "str:" ++ x))
    | .params m t => "new:params(" ++ lab m ++ "," ++ lab t ++ ")"
    | .reduceWrapper _ => "new:wrapper"
    | .sdFunction n _ => "new:" ++ n
    | .registerWith _ => "new:lambda"
    | .key _ => "new:key"
    | .cls _ => "o3"), s)
  isAttr e := decide (e.className = "AttributeError")
  isType e := decide (e.className = "TypeError")
  none := label "None"
  int := ofInt
  str s := label ("str:" ++ s)
  bool := boolRef
  glob s := label (if s = "NotImplemented" then s else "glob:" ++ s)
  objectAttr a := label ("objattr:" ++ a)
  names r :=
    if r = label "glob:WRAPPER_ASSIGNMENTS" then wrapperAssignments
    else if r = label "glob:WRAPPER_UPDATES" then wrapperUpdates
    else splitOn ',' (after (lab r) "names:")
  intOf := toInt
  attr_named _ := by simp [PyExc.className]
  type_type _ := by simp [PyExc.className]
  assigned_names := by simp
  updated_names := by
    have h : label ("glob:" ++ "WRAPPER_UPDATES") ≠ label "glob:WRAPPER_ASSIGNMENTS" := by decide +kernel
    simp only [show ("WRAPPER_UPDATES" = "NotImplemented") = False from by decide, if_false, h]
    rfl
  int_of i := by
    cases i with
    | ofNat n =>
      show (if 4 * n % 4 = 0 then Int.ofNat (4 * n / 4) else Int.negSucc (4 * n / 4)) = _
      rw [if_pos (by omega), Nat.mul_div_cancel_left n (by decide)]
    | negSucc n =>
      show (if (4 * n + 2) % 4 = 0 then Int.ofNat ((4 * n + 2) / 4) else Int.negSucc ((4 * n + 2) / 4)) = _
      rw [if_neg (by omega), show (4 * n + 2) / 4 = n by omega]

/-! ### Class hierarchies -/

structure CS where
  tape : List Nat
  log : List String
  deriving DecidableEq

def cpick {α : Type} (line : String) (xs : List (Py α)) : EM CS α := fun t =>
  let n := t.tape.headD 0
  let t' : CS := ⟨t.tape.drop 1, line :: t.log⟩
  match xs[n % xs.length]? with
  | some (.ok a) => (.ok a, t')
  | some (.error e) => (.error e, t')
  | none => (.error .modelFuel, t')

/-- Class 0 is `object`. `nomro` are objects without `__mro__`, `badmro` ones whose `__mro__` raises. -/
def ctape (bases mro subs : List (List Nat)) (nomro badmro : List Nat) : CWorld CS where
  bases c := bases.getD c []
  mro c := mro.getD c []
  isSub a b := cpick s!"sub {a} {b}" [.ok false, .ok true, .ok true, .ok false, .error (.valueError "v"),
    .error .stopIteration]
  isAbc c := if c = 0 then pure false else
    cpick s!"abc {c}" [.ok false, .ok true, .ok true, .ok false, .ok false, .ok true, .error (.valueError "v")]
  hasMro c := if c ∈ badmro then raise (.valueError "m") else pure (decide (c ∉ nomro))
  isAlias c := cpick s!"alias {c}" [.ok false, .ok false, .ok false, .ok false, .ok true, .error (.valueError "v")]
  subclasses c := cpick s!"subs {c}" [.ok (subs.getD c []), .ok (subs.getD c []), .ok (subs.getD c []), .ok [],
    .error (.valueError "v")]

end PyLean.CoreLibs.Functools.Eff.Tape
