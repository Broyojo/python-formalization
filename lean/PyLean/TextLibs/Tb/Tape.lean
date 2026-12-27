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
  b : Bool := false
  t : T := []
  stop : Bool := true
  deriving DecidableEq, Inhabited
structure St where
  tape : List Item := []
  log : List (String × List V) := []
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

/-- A step with its line in the log. -/
def op (n : String) (a : List V) : M St Item := fun s =>
  match s.tape with
  | [] => (.ok {}, { s with log := s.log ++ [(n, a)] })
  | i :: r => (match i.raise with | some e => .error e | none => .ok i, { tape := r, log := s.log ++ [(n, a)] })
def isExc (c : String) (e : PyExc) : Bool :=
  let n := e.className
  c == n || (c == "ImportError" && n == "ModuleNotFoundError") || (c == "RuntimeError" && (n == "RecursionError" || n == "NotImplementedError")) ||
    (c == "Exception" && !(n == "KeyboardInterrupt" || n == "SystemExit" || n == "GeneratorExit"))
def getO (n : String) (a : List V) : M St V := do return (← op n a).o
def attrT (n : String) (o : V) : M St V :=
  if o = [9, 1] ∧ n = "__name__" then pure (str (cs "str")) else if o = [9, 5] ∧ n = "__name__" then pure (str (cs "repr")) else getO ("." ++ n) [o]
def callT (n : String) (a : List V) : M St V :=
  match n, a with
  | "''.join(_)", [6 :: _ :: r] => pure (3 :: (unseq r.length r).flatMap (·.drop 1))
  | n, a => getO n a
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
  setattr n o v := do let _ ← op ("." ++ n ++ "=") [o, v]
  call := callT
  test n a := do return (← op n a).b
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
  next v := do let i ← op "next" [v]; return if i.stop then none else some i.o
  pair v := match v with
    | 5 :: 2 :: r => match unseq 2 r with
      | [a, b] => pure (a, b)
      | _ => raise (.typeError "~pair")
    | _ => raise (.typeError "~pair")
  isExc := isExc
end PyLean.TextLibs.Tb.Tp
