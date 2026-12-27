import PyLean.JsonMod.AnyTape
import PyLean.TextLibs.Gp.Path
import PyLean.TextLibs.PathModel

/-!
Two worlds for the bodies of Path.lean. In `scripted` every global is scripted, and so are the operations on a scripted object
(JsonMod/AnyTape.lean). In `real` the globals `min`, `max`, `map`, `tuple` and `os.fspath` are the functions of Python on built-in values.
-/

namespace PyLean.TextLibs.Gp

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

def strOf (t : PStr) : String := String.ofList (t.map Char.ofNat)

def tpExc (c : String) (m : PStr) : Exn V := .py (excOf c (strOf m))

/-- `a op b` for `<`, `>` and `!=`; `rop` is the operator of the other operand. -/
def tpCmp (op rop sym : String) (a b : V) (int : Int → Int → Bool) : JM St V V :=
  match a.asInt, b.asInt with
  | some i, some j => pure (.bool (int i j))
  | _, _ => if a.isExt then step op [a, b] else if b.isExt then step rop [b, a]
    else if sym = "!=" then pure (.bool (a ≠ b)) else typeErr s!"'{sym}' not supported between instances of '{a.typeName}' and '{b.typeName}'"

/-- `repr` of a value that the tests use: a `str` without quotes and escapes. -/
def tpRepr : V → JM St V V
  | .str t => pure (.str ([39] ++ t ++ [39]))
  | .none => pure (.str (cs "None"))
  | .bool b => pure (.str (cs (if b then "True" else "False")))
  | .int i => pure (.str (cs (toString i)))
  | v@(.ext _) => do
    match ← step "repr" [v] with
    | .str t => pure (.str t)
    | r => typeErr s!"{v.typeName}.__repr__() must return a str, not {r.typeName}"
  | _ => outside

def tpPrim (name : String) (l : List V) : JM St V V :=
  match name, l with
  | "!=", [a, b] => tpCmp "ne" "ne" "!=" a b fun i j => i ≠ j
  | "<", [a, b] => tpCmp "lt" "gt" "<" a b fun i j => i < j
  | ">", [a, b] => tpCmp "gt" "lt" ">" a b fun i j => i > j
  | "+=", [a, b] => tapeAdd a b
  | "repr", [a] => tpRepr a
  | _, _ => outside

/-- `isinstance(e, C)`: `UnicodeError` is a `ValueError`, and so are the scripted exceptions from 50 on. -/
def tpExcIs (c : String) : Exn V → Bool
  | .py e => e.className = c ∨ (c = "ValueError" ∧ e.className = "UnicodeError")
  | .obj (.ext n) => c = "ValueError" ∧ n ≥ 50
  | _ => false

/-- The class of a built-in value, and the name of a class. -/
def tpGet (o : V) (k : String) : JM St V V :=
  match o, k with
  | .ext _, _ => step "get" [o, .glob k]
  | .glob n, "__name__" => pure (.str (cs n))
  | _, "__class__" => pure (.glob o.typeName)
  | _, _ => tapeGet o k

/-- `t.rfind(c)` for one character. -/
def tpMeth (name : String) (o : V) (args : List V) : JM St V V :=
  match name, o, args with
  | "rfind", .str t, [.str [c]] | "rfind", .bytes t, [.bytes [c]] => pure (.int (Path.rfind c t))
  | "rfind", .str _, [v@(.ext _)] => typeErr s!"rfind() argument 1 must be str, not {v.typeName}"
  | _, .ext _, _ => do let f ← tpGet o name; tapeCall f args
  | _, _, _ => outside

/-- `iter(v)`, with the message of 3.15 (Objects/abstract.c:2828). -/
def tpIter : V → JM St V V
  | v@(.ext _) => do
    match ← step "iter" [v] with
    | r@(.ext _) => pure r
    | r => typeErr s!"{v.typeName}.__iter__() must return an iterator, not {r.typeName}"
  | v => tapeIter v

def scripted : XWorld St V where
  toOWorld := { tape 4300 with
    getattr := tpGet, excIs := tpExcIs
    op := fun o l => match o, l with
      | .meth n, a :: args => tpMeth n a args
      | .iter, [a] => tpIter a
      | _, _ => (tape 4300).op o l }
  prim := tpPrim
  exc := tpExc
  unpack _ _ := outside

/-! ### Built-in values -/

/-- `a < b` for lists of `α`: the first items that differ decide, or the lengths. -/
def lexLt {α : Type} [DecidableEq α] (lt : α → α → Bool) : List α → List α → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: l, b :: m => if a = b then lexLt lt l m else lt a b

def natLt (a b : Nat) : Bool := decide (a < b)

/-- `a < b` for two values of one type: `str`, `bytes`, or lists or tuples of `str`. -/
def ltV : V → V → Option Bool
  | .str a, .str b | .bytes a, .bytes b => some (lexLt natLt a b)
  | .list a, .list b | .tup a, .tup b => some (lexLt (fun x y => match x, y with | .str a, .str b => lexLt natLt a b | _, _ => false) a.items b.items)
  | _, _ => none

/-- `min` and `max` of the items: the first is replaced by a later one that is less (greater). -/
def best (sym : String) (lt : V → V → Option Bool) : V → List V → JM St V V
  | b, [] => pure b
  | b, x :: l => match lt x b with
    | some true => best sym lt x l
    | some false => best sym lt b l
    | none => typeErr s!"'{sym}' not supported between instances of '{x.typeName}' and '{b.typeName}'"

def seqItems : V → List V
  | .tup t | .list t => t.items
  | .str t => t.map fun c => .str [c]
  | _ => []

def fspathV : V → JM St V V
  | .str t => pure (.str t)
  | .bytes t => pure (.bytes t)
  | v => typeErr s!"expected str, bytes or os.PathLike object, not {v.typeName}"

def allOf (f : V → JM St V V) : List V → JM St V (List V)
  | [] => pure []
  | a :: l => do
    let b ← f a
    let r ← allOf f l
    return b :: r

/-- The globals; the result of `map` is only a pair of its arguments. -/
def realCall (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .glob "min", [m] => match seqItems m with
    | a :: l => best "<" ltV a l
    | [] => outside
  | .glob "max", [m] => match seqItems m with
    | a :: l => best ">" (fun x b => ltV b x) a l
    | [] => outside
  | .glob "max", [.int i, .int j] => pure (.int (max i j))
  | .glob "map", [.glob "os.fspath", m] => pure (.cons (.glob "map") m)
  | .glob "tuple", [.cons (.glob "map") m] => do return .tup (.chain (← allOf fspathV (seqItems m)))
  | .glob "warnings.warn", _ => pure .none
  | _, _ => outside

def real : XWorld St V := { scripted with call := realCall }

end PyLean.TextLibs.Gp
