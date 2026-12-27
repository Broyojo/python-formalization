import PyLean.CoreLibs.Reprlib.Model

/-!
A world of scripted objects, for the difftest and the wrong functions: every operation on a `ref` writes a line to a log and takes its outcome
from a tape, which may also set a limit of the `Repr` instance. Ints and strs are as they are. The type of `ref k` is number `k % 12` of `types`.
-/

namespace PyLean.CoreLibs.Reprlib.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (EM Then raise)

inductive At where | ref (k : Nat) | int (n : Int) | str (s : Str)
  deriving DecidableEq
inductive O where | at (a : At) | lst (l : List At)
  deriving DecidableEq
inductive It where | tape (k : Nat) | lst (i : Nat)
  deriving DecidableEq

inductive Val where
  | err (base : Bool) | int (n : Int) | str (s : Str) | at (k : Nat) | lst (l : List At) | none
structure Ev where
  set : Option (Lim × Int)
  val : Val

structure St where
  lims : Lim → Int
  fill : Str
  indent : Indent
  max : Nat
  /-- `int(math.log10(n))` for the huge ints of the case. -/
  log10 : List (Nat × Int)
  tape : List Ev
  log : List String
  /-- What is left of each list iterator. -/
  its : List (List At)

def showS (s : Str) : String := String.ofList (s.map Char.ofNat)
def At.name : At → String | .ref k => s!"S{k}" | .int n => toString n | .str s => "'" ++ showS s ++ "'"
def O.name : O → String | .at a => a.name | .lst l => "[" ++ ", ".intercalate (l.map At.name) ++ "]"

def take (what : String) : EM St Val := fun s =>
  let s := { s with log := what :: s.log }
  match s.tape with
  | [] => (.ok .none, s)
  | e :: l =>
    let s := { s with tape := l, lims := match e.set with | some (n, v) => fun m => if m = n then v else s.lims m | none => s.lims }
    match e.val with
    | .err base => (.error (if base then .named "KeyboardInterrupt" "S" else .valueError "S"), s)
    | v => (.ok v, s)

def Val.num : Val → Nat | .int n => (if n.natAbs < 1000000 then n.natAbs else n.natAbs % 1000) | .str s => s.length | .lst l => l.length | _ => 0
def Val.text : Val → Str | .str s => s | _ => Reprlib.str "v"
def Val.atom : Val → Option At | .int n => some (.int n) | .str s => some (.str s) | .at k => some (.ref k) | _ => Option.none
def Val.items : Val → List At | .lst l => l | _ => []

/-- The names of the types, with their modules. -/
def types : List (String × Option String) := [("tuple", some "builtins"), ("list", some "builtins"), ("array", some "array"), ("set", some "builtins"),
  ("frozenset", some "builtins"), ("deque", some "collections"), ("dict", some "builtins"), ("my type", some "m"), ("plain", some "m"),
  ("list", some "other"), ("raises", some "m"), ("none", none)]
def typeOf : O → String × Option String
  | .at (.ref k) => types.getD (k % 12) ("", none)
  | .at (.int _) => ("int", some "builtins")
  | .at (.str _) => ("str", some "builtins")
  | .lst _ => ("list", some "builtins")
def ident : O → Nat | .at (.ref k) => 4096 + k | _ => 48879

inductive Meth where | own (name : String) | my
  deriving DecidableEq

/-- `builtins.repr` of a str of printable ASCII and newlines. -/
def quote (s : Str) : Str :=
  let q := if 39 ∈ s ∧ 34 ∉ s then 34 else 39
  q :: (s.flatMap fun c => if c = 10 then [92, 110] else if c = 92 ∨ c = q then [92, c] else [c]) ++ [q]

def base : World St O It Meth where
  lim l s := s.lims l
  fill := St.fill
  indent := St.indent
  repr1 _ _ := raise .modelFuel
  typeName x _ := str (typeOf x).1
  module x _ := (typeOf x).2.map str
  method n :=
    if n = str "repr_my_type" then pure (some .my)
    else if n = str "repr_raises" then do let _ ← take "raises"; raise (.valueError "raises")
    else match ["tuple", "list", "array", "set", "frozenset", "deque", "dict", "str", "int"].find? fun m => n = str ("repr_" ++ m) with
      | some m => pure (some (.own m))
      | none => pure none
  call _ _ _ := raise .modelFuel
  inst _ _ := raise .modelFuel
  len | .lst l => pure l.length | x => do let v ← take ("len " ++ x.name); pure v.num
  iter
    | .lst l => fun s => (.ok (.lst s.its.length), { s with its := s.its ++ [l] })
    | .at (.ref k) => do let _ ← take s!"iter S{k}"; pure (.tape k)
    | _ => raise .modelFuel
  next
    | .tape k => do let v ← take s!"next S{k}"; pure (v.atom.map .at)
    | .lst i => fun s => match s.its.getD i [] with
      | [] => (.ok none, s)
      | a :: l => (.ok (some (.at a)), { s with its := s.its.set i l })
  getitem x k := do let v ← take (x.name ++ "[" ++ k.name ++ "]"); pure (.at (v.atom.getD (.int 0)))
  truth x := do let v ← take ("bool " ++ x.name); pure (v.num ≠ 0)
  typecode x := do let v ← take ("typecode " ++ x.name); pure v.text
  sorted x := do let v ← take ("sorted " ++ x.name); pure (.lst v.items)
  list x := do let v ← take ("list " ++ x.name); pure (.lst v.items)
  repr | .at (.int n) => fun s => if (dec n.natAbs).length > s.max then (.error (.valueError "digits"), s) else (.ok (dec n), s) | .at (.str s) => pure (quote s) | x => do let v ← take ("repr " ++ x.name); pure v.text
  className | .at (.ref k) => do let _ ← take s!"class S{k}"; pure (str (typeOf (.at (.ref k))).1) | x => pure (str (typeOf x).1)
  id := ident
  isExc e := e.className ≠ "KeyboardInterrupt"
  reprStr := quote
  log10 _ := 0
  maxDigits := St.max

/-- The methods of a `Repr` instance, with `repr_my_type` in a subclass. -/
def callE (W : World St O It Meth) (m : Meth) (x : O) (level : Int) : EM St Str :=
  match m with
  | .my => do let v ← take ("my " ++ x.name ++ " " ++ toString level); pure v.text
  | .own "tuple" => tupleM W x level
  | .own "list" => listM W x level
  | .own "array" => arrayM W x level
  | .own "set" => setM W x level
  | .own "frozenset" => frozensetM W x level
  | .own "deque" => dequeM W x level
  | .own "dict" => dictM W x level
  | .own "str" => (match x with | .at (.str s) => strM W s level | _ => raise .modelFuel)
  | .own "int" => (match x with
    | .at (.int n) => fun s => intM { W with log10 := fun n => (s.log10.lookup n).getD 0 } n (ident x) level s
    | _ => raise .modelFuel)
  | _ => raise .modelFuel

/-- `W` with the methods of the module. -/
def close (W : World St O It Meth) : World St O It Meth := { W with call := callE W, inst := fun x level => instanceM base x level }

/-- The world in which `repr1` is that of the module, to a depth of `n` calls. -/
def world : Nat → World St O It Meth
  | 0 => base
  | n + 1 => { base with repr1 := fun x level => repr1M (close (world n)) x level }

end PyLean.CoreLibs.Reprlib.Tape
