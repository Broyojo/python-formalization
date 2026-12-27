import PyLean.TextLibs.Tb.World

/-!
A world that takes what each step does from a tape and writes the step to a log. The difftest runs the bodies in it, and the wrong functions of
CallsWrong.lean and the like are told apart in it. An object is a list of ints: `[0]` None, `[1, b]`, `[2, n]`, `3 :: text`, `[4, n]` an object that
does everything by the tape, `5 ::` a tuple and `6 ::` a list, `[7, n]` the type of `[4, n]`, `[9, n]` a constant of the module.
-/

namespace PyLean.TextLibs.Tb.Tp

open PyLean PyLean.CoreLibs.Cli

abbrev V := List Int
structure Item where
  raise : Option PyExc := none
  o : V := [0]
  /-- What a call gives, what `next` gives, and what a link or another attribute that is often None gives, if it is not `o`. -/
  c : Option V := none
  x : Option V := none
  m : Option V := none
  b : Bool := false
  i : Int := 0
  t : T := []
  stop : Bool := true
  deriving DecidableEq, Inhabited
structure St where
  tape : List Item := []
  log : List (String × List V) := []
  /-- What is left of the list that a loop runs over. -/
  cur : List V := []
  deriving DecidableEq

def seq (k : Int) (l : List V) : V := k :: l.length :: l.flatMap fun x => (x.length : Int) :: x
def unseq : Nat → V → List V
  | 0, _ => []
  | _, [] => []
  | n + 1, k :: r => r.take k.toNat :: unseq n (r.drop k.toNat)
def str (t : T) : V := 3 :: t.map Int.ofNat
def ob (n : Int) : V := [4, n]
def dig : Nat → Nat → T
  | 0, _ => []
  | k + 1, n => (if n < 10 then [] else dig k (n / 10)) ++ [48 + n % 10]

/-- A step with its line in the log. The new list of `klass()` is `[4, 60]` and its iterator `[4, 61]`; an iterator is always an object. That of `zip` is `[4, 64]` and gives pairs. -/
def op (n : String) (a : List V) : M St Item := fun s =>
  match s.tape with
  | [] => (.ok {}, { s with log := s.log ++ [(n, a)] })
  | i :: r => (match i.raise with | some e => .error e | none => .ok i, { s with tape := r, log := s.log ++ [(n, a)] })
def isExc (c : String) (e : PyExc) : Bool :=
  let n := e.className
  c == n || (c == "ImportError" && n == "ModuleNotFoundError") || (c == "RuntimeError" && (n == "RecursionError" || n == "NotImplementedError")) ||
    (c == "Exception" && !(n == "KeyboardInterrupt" || n == "SystemExit" || n == "GeneratorExit"))
def getO (n : String) (a : List V) : M St V := do
  let i ← op n a
  let c := i.c.getD i.o
  return if n.startsWith "getattr(sys" then i.m.getD i.o
    else if n = "zip(_, _)" then ob 63
    else if n = "iter(_)" ∧ a = [ob 63] then ob 64
    else if n = "_()" ∧ i.c.isSome then ob 60
    else if n = "iter(_)" ∧ a = [ob 60] then ob 61
    else if n = "iter(_)" ∧ c.head? ≠ some 4 then ob 62
    else c
def getA (n : String) (o : V) : M St V := do let i ← op ("." ++ n) [o]; return if n ∈ ["tb_next", "f_back", "_lines", "_lines_dedented", "lineno", "end_lineno", "_code", "exceptions", "__cause__", "__context__", "__notes__"] then i.m.getD i.o else i.o
def attrT (n : String) (o : V) : M St V :=
  if o = [0] then raise (.named "AttributeError" s!"'NoneType' object has no attribute '{n}'") else
  if o = [9, 1] ∧ n = "__name__" then pure (str (cs "str")) else if o = [9, 5] ∧ n = "__name__" then pure (str (cs "repr")) else getA n o
/-- Python's index into a sequence of `n` items. -/
def index (n : Nat) (i : Int) : Option Nat := if 0 ≤ i ∧ i < n then some i.toNat else if i < 0 ∧ -n ≤ i then some (i + n).toNat else none
/-- What is not a step for the difftest: work on texts, ints, tuples and lists themselves, and the making of a generator. -/
def pureT (n : String) (a : List V) : Option (Except PyExc V) :=
  match n, a with
  | "iter(_)", [[0]] => some (.error (.typeError "'NoneType' object is not iterable"))
  | "repr(_)", [[0]] | "ascii(_)", [[0]] => some (.ok (str (cs "None")))
  | "_[_]", [[0], _] => some (.error (.typeError "'NoneType' object is not subscriptable"))
  | "_ += _", [[0], 3 :: _] => some (.error (.typeError "unsupported operand type(s) for +=: 'NoneType' and 'str'"))
  | "''.join(_)", [6 :: _ :: r] => some (.ok (3 :: (unseq r.length r).flatMap (·.drop 1)))
  | "'\\n'.join(_)", [6 :: _ :: r] => some (.ok (3 :: (((unseq r.length r).map (·.drop 1)).intersperse [10]).flatten))
  | "_[_]", [5 :: n :: r, [2, i]] | "_[_]", [6 :: n :: r, [2, i]] => match index n.toNat i with
    | some k => some (.ok ((unseq r.length r).getD k []))
    | none => some (.error (.indexError "tuple index out of range"))
  | "_[_:]", [5 :: _ :: r, [2, i]] => if 0 ≤ i then some (.ok (seq 5 ((unseq r.length r).drop i.toNat))) else let l := unseq r.length r; some (.ok (seq 5 (l.drop (l.length - (-i).toNat))))
  | "_ + _", [5 :: _ :: r, 5 :: _ :: r'] => some (.ok (seq 5 (unseq r.length r ++ unseq r'.length r')))
  | "_ + _", [3 :: t, 3 :: t'] => some (.ok (3 :: (t ++ t')))
  | "_ + _", [[2, x], [2, y]] => some (.ok [2, x + y])
  | "_ - _", [[2, x], [2, y]] => some (.ok [2, x - y])
  | "-_", [[2, x]] => some (.ok [2, -x])
  | "_ // _", [[2, x], [2, y]] => some (.ok [2, x.fdiv y])
  | "_ * _", [[2, x], [2, y]] => some (.ok [2, x * y])
  | "_ * _", [3 :: t, [2, y]] => some (.ok (3 :: (List.replicate y.toNat t).flatten))
  | "{}", [] => some (.ok [8])
  | "{**_, _: _}", [d, k, v] => some (.ok (d ++ [(k.length : Int)] ++ k ++ [(v.length : Int)] ++ v))
  | "extended_frame_gen()", _ => some (.ok (ob 50))
  | "set()", [] => some (.ok (ob 51))
  | _, _ => if n ≠ "import _suggestions" ∧ (n.startsWith "import " ∨ n.startsWith "from ") then some (.ok [0]) else none
def pureTest (n : String) (a : List V) : Option Bool :=
  match n, a with
  | "_ < _", [[2, x], [2, y]] => some (decide (x < y))
  | "_ >= _", [[2, x], [2, y]] => some (decide (x ≥ y))
  | "_ != _", [x, y] => if x.head? = some 4 ∨ y.head? = some 4 then none else some (x != y)
  | "_ in _", [x, 6 :: _ :: r] => some (x ∈ unseq r.length r)
  | "_ in _", [x, 5 :: _ :: r] => if x.head? = some 4 then none else some (x ∈ unseq r.length r)
  | _, _ => none
/-- The calls that give a text: the `t` of the tape. -/
def textual (n : String) : Bool := n ∈ ["_.rstrip()", "_.strip()", "_.lstrip()", "ascii(_)", "repr(_)"]
def callT (n : String) (a : List V) : M St V :=
  if let ("iter(_)", [6 :: k :: r]) := (n, a) then fun s => (.ok (6 :: k :: r), { s with cur := unseq r.length r }) else
  match pureT n a with
  | some (.ok v) => pure v
  | some (.error e) => raise e
  | none => if textual n then do return str (← op n a).t else getO n a
def unpackT (n : Nat) (v : V) : M St (List V) :=
  match v with
  | 5 :: k :: r | 6 :: k :: r => if k = n then pure (unseq n r) else raise (.valueError "~unpack")
  | _ => raise (.typeError "~unpack")
def tW : World St V where
  none := [0]
  bool b := [1, if b then 1 else 0]
  int n := [2, n]
  str := str
  tup := seq 5
  lst := seq 6
  typ v := match v with | [4, n] => [7, n] | [0] => [7, -1] | _ => [7, -2]
  sentinel := [9, 3]
  builtinLimit := [9, 2]
  notImplemented := [9, 4]
  isNone v := v == [0]
  same a b := a == b
  same_eq _ _ := beq_iff_eq
  attr := attrT
  setattr n o v := if o = [0] then raise (.named "AttributeError" s!"'NoneType' object has no attribute '{n}' and no __dict__ for setting new attributes") else do let _ ← op ("." ++ n ++ "=") [o, v]
  call := callT
  num n a := match n, a with
    | "len(_)", [3 :: t] => pure t.length
    | "len(_)", [6 :: k :: _] => pure k
    | n, a => do return (← op n a).i
  test n a := if n = "_ in _" ∧ a[1]? = some [0] then raise (.typeError "argument of type 'NoneType' is not a container or iterable") else
    match pureTest n a with | some b => pure b | none => do return (← op n a).b
  truth v := match v with
    | [0] | [1, 0] | [2, 0] | [3] | 5 :: 0 :: _ | 6 :: 0 :: _ => pure false
    | 4 :: _ => do return (← op "bool" [v]).b
    | _ => pure true
  text v := match v with
    | [0] => pure (cs "None")
    | [1, b] => pure (if b = 0 then cs "False" else cs "True")
    | [2, n] => pure ((if n < 0 then cs "-" else []) ++ dig 30 n.natAbs)
    | [9, 3] => pure (cs "<implicit>")
    | 3 :: t => pure (t.map Int.toNat)
    | _ => do return (← op "str" [v]).t
  next v := if v.head? = some 6 then fun s => (.ok s.cur.head?, { s with cur := s.cur.tail }) else do
    let i ← op "next" [v]; return if i.stop then none else some (if v = ob 61 then i.o else if v = ob 64 then seq 5 [i.o, i.c.getD i.o] else i.x.getD i.o)
  pair v := do let l ← unpackT 2 v; return (l.getD 0 [], l.getD 1 [])
  triple v := do let l ← unpackT 3 v; return (l.getD 0 [], l.getD 1 [], l.getD 2 [])
  quad v := do let l ← unpackT 4 v; return (l.getD 0 [], l.getD 1 [], l.getD 2 [], l.getD 3 [])
  isExc := isExc
end PyLean.TextLibs.Tb.Tp
