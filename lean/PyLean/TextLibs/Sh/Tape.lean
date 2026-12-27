import PyLean.TextLibs.Sh.Base

/-!
A world that takes what each step does from a tape and writes the step to a log. The difftests run the bodies in it, and the wrong functions are told apart in it. The values that Python itself knows (None, bools,
ints, texts, tuples and lists) have the truth, the text and the items that they have in Python; every other object is a number and asks the tape.
-/

namespace PyLean.TextLibs.Sh

open PyLean
open PyLean.CoreLibs.Cli (raise cs)

/-- `.at 0 []` None, `.at 1 [b]` a bool, `.at 2 t` a text, `.at 3 [n]` an object, `.at 4 t` a global, `.at 5 []` the end of a list, `.pr (.at k n) l`: a tuple (6), a list (7), a function made by the body (8), an
exception made by it (9), one of a step (10) -/
inductive V where
  | at (k : Nat) (t : List Nat)
  | int (n : Int)
  | pr (a b : V)
  deriving DecidableEq, Inhabited
def V.list : List V → V | [] => .at 5 [] | a :: r => .pr a (V.list r)
def V.unlist : V → List V | .pr a r => a :: r.unlist | _ => []
def ob (n : Nat) : V := .at 3 [n]
def tx (s : String) : V := .at 2 (cs s)
def tupV (l : List V) : V := .pr (.at 6 []) (.list l)
def lstV (l : List V) : V := .pr (.at 7 []) (.list l)
def excV (c : String) (l : List V) : V := .pr (.at 9 (cs c)) (.list l)
def errV (c : String) (n : Nat := 0) : V := .pr (.at 10 (cs c)) (ob n)
def outV : V := .at 11 []

structure Item where
  raise : Option V := none
  o : V := .at 0 []
  b : Bool := false
  i : Int := 0
  t : T := []
  stop : Bool := true
  deriving DecidableEq, Inhabited
structure St where
  tape : List Item := []
  log : List (String × List V) := []
  deriving DecidableEq
/-- A step with its line in the log. An empty tape gives None, False, 0, '' and the end. -/
def op (n : String) (a : List V) : M St V Item := fun s =>
  match s.tape with
  | [] => (.ok {}, { s with log := s.log ++ [(n, a)] })
  | i :: r => (match i.raise with | some e => .error e | none => .ok i, { tape := r, log := s.log ++ [(n, a)] })
def dig : Nat → Nat → T
  | 0, _ => []
  | k + 1, n => (if n < 10 then [] else dig k (n / 10)) ++ [48 + n % 10]
def above (c : String) : String := match c with
  | "SameFileError" => "Error"
  | "Error" | "SpecialFileError" | "ReadError" | "FileNotFoundError" | "IsADirectoryError" | "NotADirectoryError" | "PermissionError" | "FileExistsError" => "OSError"
  | "NotImplementedError" => "RuntimeError"
  | "KeyError" => "LookupError"
  | "ModuleNotFoundError" => "ImportError"
  | "KeyboardInterrupt" | "Exception" => "BaseException"
  | _ => "Exception"
def up : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, c, d => c == d || (d != "BaseException" && up n c (above d))
def classes : List String := ["Error", "SameFileError", "SpecialFileError", "ReadError", "RegistryError", "_GiveupOnFastCopy", "FileNotFoundError", "IsADirectoryError", "NotADirectoryError", "PermissionError",
  "FileExistsError", "OSError", "NotImplementedError", "RuntimeError", "KeyError", "LookupError", "ModuleNotFoundError", "ImportError", "KeyboardInterrupt", "AttributeError", "ValueError", "TypeError", "tarfile.TarError"]
def isExcV (c : String) : V → Bool
  | .pr (.at _ t) _ => match classes.find? fun d => cs d == t with | some d => up 8 c d | none => false
  | _ => false
def itemsV : V → M St V (List V)
  | .pr (.at 6 []) l | .pr (.at 7 []) l => return l.unlist
  | v => do return (← op "items" [v]).o.unlist
def tW : World St V where
  none := .at 0 []
  bool b := .at 1 [if b then 1 else 0]
  int := .int
  str := .at 2
  tup := tupV
  lst := lstV
  glob n := .at 4 (cs n)
  clo n l := .pr (.at 8 (cs n)) (.list l)
  exc := excV
  isNone v := v == .at 0 []
  isNone_none := rfl
  same a b := a == b
  isExc := isExcV
  attr n o := if o = .at 0 [] then raise (excV "AttributeError" [tx s!"'NoneType' object has no attribute '{n}'"]) else do return (← op ("." ++ n) [o]).o
  setattr n o v := do let _ ← op ("." ++ n ++ "=") [o, v]
  call n a := match n, a with
    | "_[_]", [.pr (.at k []) l, .int i] => if 6 ≤ k ∧ k ≤ 7 then (match l.unlist[i.toNat]? with | some v => return v | none => raise (excV "IndexError" [])) else do return (← op n a).o
    | "_(_, _)", .at 4 t :: r => do return (← op (String.ofList (t.map Char.ofNat) ++ "(_, _)") r).o
    | n, a => do return (← op n a).o
  num n a := match n, a with
    | "len(_)", [.pr _ l] => return l.unlist.length
    | n, a => do return (← op n a).i
  test n a := match n, a with
    | "_ == _", [.at 2 a, .at 2 b] => return a == b
    | n, a => do return (← op n a).b
  callKw f a k := do
    let names := a.map (fun _ => "_") ++ k.map fun x => match x.1 with | .at 2 t => String.ofList (t.map Char.ofNat) ++ "=_" | _ => "?"
    return (← op ("_(" ++ ", ".intercalate names ++ ")") (f :: a ++ k.map (·.2))).o
  truth v := match v with
    | .at 0 _ | .at 1 [0] | .int 0 | .at 2 [] | .pr (.at 6 []) (.at 5 []) | .pr (.at 7 []) (.at 5 []) => return false
    | .at 3 _ => do return (← op "truth" [v]).b
    | _ => return true
  text v := match v with
    | .at 0 _ => return cs "None"
    | .at 1 [b] => return if b = 0 then cs "False" else cs "True"
    | .int n => return (if n < 0 then cs "-" else []) ++ dig 30 n.natAbs
    | .at 2 t => return t
    | v => do return (← op "text" [v]).t
  repr v := do return (← op "repr" [v]).t
  items := itemsV
  pair v := do let l ← itemsV v; return (l.getD 0 default, l.getD 1 default)
  triple v := do let l ← itemsV v; return (l.getD 0 default, l.getD 1 default, l.getD 2 default)
  next v := do let i ← op "next" [v]; return if i.stop then none else some i.o
  out := outV

/-- The text of a str -/
def keyV : V → List Nat | .at 2 t => t | _ => []
/-- The outcome and the log of a run -/
def out {α : Type} (m : M St V α) (tape : List Item := []) : Except V α × List (String × List V) := let r := m { tape }; (r.1, r.2.log)
def ok (v : V) : Item := { o := v }
def yes : Item := { b := true }
def no : Item := {}
def is (n : Int) : Item := { i := n }
def bad (c : String) (n : Nat := 0) : Item := { raise := some (errV c n) }
end PyLean.TextLibs.Sh
