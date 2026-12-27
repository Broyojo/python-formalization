import PyLean.JsonMod.AnyProg
import PyLean.JsonMod.DecObjLaws

/-!
A concrete world for the programs over arbitrary objects (AnyProg.lean). Every operation on a scripted object `ext n` writes a
line to a log and takes its outcome from a tape: a value, `StopIteration` with any value, or another exception. The operations
on a `str`, an `int`, a `bool`, `None`, a tuple and a list are those of the built-in types, with their messages. The wrong
functions run in it, and so do the difftests that use `difftest/scripted.py`.
-/

namespace PyLean.JsonMod.Any

open PyLean PyLean.JsonMod
open PyLean.JsonMod.DecObj (JM Exn Out raise lift decText)

inductive V where
  | none
  | bool (b : Bool)
  | int (i : Int)
  | str (t : PStr)
  | bytes (t : PStr)
  /-- A `RegexFlag`. -/
  | flag (n : Nat)
  /-- A class or function of the module that is run. -/
  | glob (s : String)
  /-- A scripted object: from 100 on it has no `__index__` and no `__int__`, from 200 on also no `__call__`. -/
  | ext (n : Nat)
  /-- Tuples and lists, as a chain of their items. -/
  | tup (t : V)
  | list (t : V)
  | nil
  | cons (a t : V)
  /-- A method of a built-in value, and an iterator over the items `k` of the state. -/
  | bound (o : V) (name : String)
  | it (k : Nat)
  deriving DecidableEq, Inhabited

def V.chain : List V → V
  | [] => .nil
  | a :: t => .cons a (chain t)

def V.items : V → List V
  | .cons a t => a :: t.items
  | _ => []

/-- What a scripted operation does. -/
inductive Act where
  | ret (v : V)
  | stop (v : V)
  | exc (cls msg : String)
  | err (n : Nat)
  deriving DecidableEq

structure St where
  tape : List Act
  log : List V := []
  its : List (List V) := []
  deriving DecidableEq

def excOf (cls msg : String) : PyExc :=
  if cls = "ValueError" then .valueError msg else if cls = "TypeError" then .typeError msg
  else if cls = "IndexError" then .indexError msg else .named cls msg

/-- A scripted operation; an empty tape gives `None`. -/
def step (op : String) (args : List V) : JM St V V := fun s =>
  let s' : St := { s with tape := s.tape.drop 1, log := .cons (.glob op) (.chain args) :: s.log }
  match s.tape.head? with
  | some (.ret v) => (.ok v, s')
  | some (.stop v) => (.error (.stop v), s')
  | some (.exc c m) => (.error (.py (excOf c m)), s')
  | some (.err n) => (.error (.obj (.ext n)), s')
  | none => (.ok .none, s')

def V.typeName : V → String
  | .none => "NoneType"
  | .bool _ => "bool"
  | .int _ => "int"
  | .str _ => "str"
  | .bytes _ => "bytes"
  | .flag _ => "RegexFlag"
  | .glob _ => "G"
  | .ext n => if n < 100 then "Ext" else if n < 200 then "Ext2" else "Ext3"
  | .tup _ => "tuple"
  | .list _ => "list"
  | .bound _ _ => "builtin_function_or_method"
  | .it _ => "iterator"
  | .nil | .cons _ _ => "?"

def V.asInt : V → Option Int
  | .int i => some i
  | .bool b => some (if b then 1 else 0)
  | .flag n => some n
  | _ => Option.none

def V.isExt : V → Bool
  | .ext _ => true
  | _ => false

def typeErr {α : Type} (m : String) : JM St V α := raise (.py (.typeError m))
/-- A case that no difftest generates. -/
def outside {α : Type} : JM St V α := raise .fuel

def wantInt : V → JM St V Int
  | .int i => pure i
  | .bool b => pure (if b then 1 else 0)
  | v => typeErr s!"Ext.__index__() must return an int, not {v.typeName}"

/-- `operator.index(v)`, with the message for an object that has none. -/
def indexOf (bad : String) (v : V) : JM St V Int :=
  match v.asInt, v with
  | some i, _ => pure i
  | none, .ext n => if n < 100 then do let r ← step "index" [v]; wantInt r else typeErr bad
  | none, _ => typeErr bad

def tapeTruth : V → JM St V Bool
  | .none => pure false
  | .bool b => pure b
  | .int i => pure (i ≠ 0)
  | .str t | .bytes t => pure (t ≠ [])
  | .flag n => pure (n ≠ 0)
  | .tup t | .list t => pure (t ≠ .nil)
  | v@(.ext _) => do
    match ← step "bool" [v] with
    | .bool b => pure b
    | r => typeErr s!"{v.typeName}.__bool__() must return a bool, not {r.typeName}"
  | _ => pure true

def tapeText (lim : Nat) : V → JM St V PStr
  | .str t => pure t
  | .none => pure (cs "None")
  | .bool b => pure (cs (if b then "True" else "False"))
  | .int i => lift (decText lim i)
  | v@(.ext _) => do
    match ← step "str" [v] with
    | .str t => pure t
    | r => typeErr s!"{v.typeName}.__str__() must return a str, not {r.typeName}"
  | _ => outside

def tapeDecimal (lim : Nat) (k : Nat) (v : V) : JM St V PStr :=
  let bad : JM St V PStr := typeErr s!"format argument {k}: %d requires a real number, not {v.typeName}"
  match v.asInt, v with
  | some i, _ => lift (decText lim i)
  | none, .ext n =>
    if n < 100 then fun s => match step "int" [v] s with
      | (.ok r, s) => match r.asInt with
        | some i => lift (decText lim i) s
        | none => bad s
      -- a `TypeError` of `__int__` is replaced, other exceptions are not
      | (.error (.py (.typeError _)), s) => bad s
      | (.error e, s) => (.error e, s)
    else bad
  | none, _ => bad

def noOp {α : Type} (sym : String) (a b : V) : JM St V α :=
  typeErr s!"unsupported operand type(s) for {sym}: '{a.typeName}' and '{b.typeName}'"

def tapeAdd (a b : V) : JM St V V :=
  match a.asInt, b.asInt, a, b with
  | some i, some j, _, _ => pure (.int (i + j))
  | _, _, .ext _, _ => step "add" [a, b]
  | _, _, .str s, .str t => pure (.str (s ++ t))
  | _, _, .str _, _ => typeErr s!"can only concatenate str (not \"{b.typeName}\") to str"
  | _, _, .tup _, _ => typeErr s!"can only concatenate tuple (not \"{b.typeName}\") to tuple"
  | _, _, .list _, _ => typeErr s!"can only concatenate list (not \"{b.typeName}\") to list"
  | _, _, .bytes _, _ => typeErr s!"can't concat {b.typeName} to bytes"
  | _, _, _, _ => noOp "+" a b

def tapeSub (a b : V) : JM St V V :=
  match a.asInt, b.asInt, a with
  | some i, some j, _ => pure (.int (i - j))
  | _, _, .ext _ => step "sub" [a, b]
  | _, _, _ => noOp "-" a b

def tapeEq (a b : V) : JM St V V :=
  match a.asInt, b.asInt with
  | some i, some j => pure (.bool (i = j))
  | _, _ => if a.isExt then step "eq" [a, b] else if b.isExt then step "eq" [b, a] else pure (.bool (a = b))

def tooBig (i : Int) : Bool := i < ssizeMin ∨ i > ssizeMax

/-- The item at an index that `__index__` gave. -/
def itemAt (l : List V) (i : Int) (what : String) : JM St V V :=
  if tooBig i then raise (.py (.indexError "cannot fit 'int' into an index-sized integer"))
  else
    let k := if i < 0 then i + l.length else i
    match if k < 0 then none else l[k.toNat]? with
    | some v => pure v
    | none => raise (.py (.indexError s!"{what} index out of range"))

def tapeItem (a b : V) : JM St V V :=
  match a with
  | .ext _ => step "item" [a, b]
  | .str t => do
    let i ← indexOf s!"string indices must be integers, not '{b.typeName}'" b
    itemAt (t.map fun c => .str [c]) i "string"
  | .bytes t => do
    let i ← indexOf s!"byte indices must be integers or slices, not {b.typeName}" b
    itemAt (t.map fun (c : Nat) => .int c) i "index"
  | .tup t => do
    let i ← indexOf s!"tuple indices must be integers or slices, not {b.typeName}" b
    itemAt t.items i "tuple"
  | .list t => do
    let i ← indexOf s!"list indices must be integers or slices, not {b.typeName}" b
    itemAt t.items i "list"
  | _ => typeErr s!"'{a.typeName}' object is not subscriptable"

/-- A bound of a slice. -/
def boundOf (dflt : Int) (v : V) : JM St V Int :=
  if v = .none then pure dflt else indexOf "slice indices must be integers or have an __index__ method" v

def cut {α : Type} (l : List α) (i j : Int) : List α :=
  (l.drop (sliceBound l.length i)).take (sliceBound l.length j - sliceBound l.length i)

def tapeSlice (a i j : V) : JM St V V := do
  let bounds (n : Nat) : JM St V (Int × Int) := do
    let i ← boundOf 0 i
    let j ← boundOf n j
    pure (i, j)
  match a with
  | .ext _ => step "slice" [a, i, j]
  | .str t => do let (i, j) ← bounds t.length; pure (.str (pySlice t i j))
  | .bytes t => do let (i, j) ← bounds t.length; pure (.bytes (pySlice t i j))
  | .tup t => do let (i, j) ← bounds t.items.length; pure (.tup (.chain (cut t.items i j)))
  | .list t => do let (i, j) ← bounds t.items.length; pure (.list (.chain (cut t.items i j)))
  | _ => typeErr s!"'{a.typeName}' object is not subscriptable"

def newIter (l : List V) : JM St V V := fun s => (.ok (.it s.its.length), { s with its := s.its ++ [l] })

def tapeIter : V → JM St V V
  | v@(.ext _) => do
    match ← step "iter" [v] with
    | r@(.ext _) => pure r
    | r => typeErr s!"{v.typeName}.__iter__() must return an iterator, not {r.typeName}"
  | .str t => newIter (t.map fun c => .str [c])
  | .bytes t => newIter (t.map fun (c : Nat) => .int c)
  | .tup t | .list t => newIter t.items
  | v@(.it _) => pure v
  | v => typeErr s!"'{v.typeName}' object is not iterable"

def tapeNext : V → JM St V (Option V)
  | v@(.ext _) => fun s => match step "next" [v] s with
    | (.ok v, s) => (.ok (some v), s)
    | (.error (.stop _), s) => (.ok none, s)
    | (.error e, s) => (.error e, s)
  | .it k => fun s => match s.its.getD k [] with
    | [] => (.ok none, s)
    | a :: l => (.ok (some a), { s with its := s.its.set k l })
  | _ => outside

def tapeUnpack2 (v : V) : JM St V (V × V) :=
  let few (n : Nat) : JM St V (V × V) := raise (.py (.valueError s!"not enough values to unpack (expected 2, got {n})"))
  let sized (l : List V) : JM St V (V × V) := match l with
    | [a, b] => pure (a, b)
    | [] | [_] => few l.length
    | _ => raise (.py (.valueError s!"too many values to unpack (expected 2, got {l.length})"))
  match v with
  | .tup t | .list t => sized t.items
  | .none | .int _ | .bool _ | .glob _ => typeErr s!"cannot unpack non-iterable {v.typeName} object"
  | _ => do
    let i ← tapeIter v
    match ← tapeNext i with
    | none => few 0
    | some a => match ← tapeNext i with
      | none => few 1
      | some b => match ← tapeNext i with
        | none => pure (a, b)
        | some _ => raise (.py (.valueError "too many values to unpack (expected 2)"))

/-- `b in a`, for a `str` or `bytes` `b` of one character. -/
def tapeContains (a b : V) : JM St V V :=
  match a, b with
  | .ext _, _ => step "contains" [a, b]
  | .str t, .str [c] | .bytes t, .bytes [c] => pure (.bool (t.contains c))
  | _, _ => outside

/-- The places where `p` starts in `t`, counted from `k`, for a `p` of one character. -/
def placesOf (c : Nat) : Nat → PStr → List Nat
  | _, [] => []
  | k, d :: t => if d = c then k :: placesOf c (k + 1) t else placesOf c (k + 1) t

/-- `count` and `rfind` of a `str` or `bytes` for one character: `t.count(c, i, j)` and `t.rfind(c, i, j)`. -/
def searchMeth (name : String) (t : PStr) (c : Nat) (i j : V) : JM St V V := do
  let bad := "slice indices must be integers or have an __index__ method"
  let i ← if i = .none then pure 0 else indexOf bad i
  let j ← if j = .none then pure (t.length : Int) else indexOf bad j
  let k := sliceBound t.length i
  let l := placesOf c k (cut t i j)
  if name = "count" then pure (.int l.length)
  else pure (.int (match l.getLast? with | some p => p | none => -1))

def methodsOf : V → List String
  | .str _ | .bytes _ => ["count", "rfind"]
  | .list _ => ["clear"]
  | _ => []

def tapeGet (o : V) (k : String) : JM St V V :=
  match o with
  | .ext _ => step "get" [o, .glob k]
  | .flag n => if k = "value" then pure (.int n)
    else raise (.py (.named "AttributeError" s!"'RegexFlag' object has no attribute '{k}'"))
  | _ => if k ∈ methodsOf o then pure (.bound o k)
    else raise (.py (.named "AttributeError" s!"'{o.typeName}' object has no attribute '{k}'"))

def tapeCall (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .ext n, _ => if n < 200 then step "call" (f :: args) else typeErr s!"'Ext3' object is not callable"
  | .glob _, _ => step "call" (f :: args)
  | .bound (.str t) name, [.str [c], i, j] => searchMeth name t c i j
  | .bound (.bytes t) name, [.bytes [c], i, j] => searchMeth name t c i j
  | .bound (.list _) "clear", [] => pure .none
  | .bound _ _, _ => outside
  | _, _ => typeErr s!"'{f.typeName}' object is not callable"

def callableV : V → Bool
  | .ext n => n < 200
  | .glob _ | .bound _ _ => true
  | _ => false

/-- `isinstance(v, C)`: an object of the script is asked for `__class__`. -/
def tapeIsinst (v : V) (c : String) : JM St V Bool :=
  match v with
  | .ext _ => fun s => match step "get" [v, .glob "__class__"] s with
    | (.ok r, s) => (.ok (r = .glob c), s)
    | (.error (.py (.named "AttributeError" _)), s) => (.ok false, s)
    | (.error e, s) => (.error e, s)
  | _ => pure (v.typeName = c ∨ (c = "int" ∧ v.asInt.isSome))

def excIsV (c : String) : Exn V → Bool
  | .py e => e.className = c
  | .stop _ => c = "StopIteration"
  | _ => false

def tape (lim : Nat) : OWorld St V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  bytes := .bytes
  tuple l := .tup (.chain l)
  list l := .list (.chain l)
  glob := .glob
  isNone v := v = .none
  getattr := tapeGet
  setattr o k v := match o with
    | .ext _ => do let _ ← step "set" [o, .glob k, v]
    | _ => outside
  call := tapeCall
  op o l := match o, l with
    | .eq, [a, b] => tapeEq a b
    | .add, [a, b] => tapeAdd a b
    | .sub, [a, b] => tapeSub a b
    | .item, [a, b] => tapeItem a b
    | .slice, [a, i, j] => tapeSlice a i j
    | .iter, [a] => tapeIter a
    | .contains, [a, b] => tapeContains a b
    | .meth n, a :: args => do let f ← tapeGet a n; tapeCall f args
    | _, _ => outside
  next := tapeNext
  unpack2 := tapeUnpack2
  truth := tapeTruth
  isinst := tapeIsinst
  callable v _ := callableV v
  text := tapeText lim
  decimal := tapeDecimal lim
  format := tapeText lim
  excIs := excIsV

/-- A state with this tape. -/
def on (t : List Act) : St := { tape := t }
abbrev N (n : Nat) : V := .ext n
abbrev S (s : String) : V := .str (cs s)
abbrev I (i : Int) : V := .int i

instance outDec {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

end PyLean.JsonMod.Any
