import PyLean.CoreLibs.NetMod.Base

/-!
A world in which the steps that a law needs have the meaning that Python gives them for texts, ints and the objects of the law. All other steps raise `unmodelled`, so a law that gives a value also says that the body takes none of them.
-/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

/-- The values of the laws: `ref k v` is an object of the kind `k` with what the law knows of it -/
inductive P (R : Type) where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | str (t : T)
  | ref (r : R)
  | many (l : List (P R))
  | name (s : String)
  | exc (c : String) (l : List (P R))

variable {R U : Type}

def unmodelled {α : Type} : M U (P R) α := raise (.exc "unmodelled" [])
/-- `sub` begins at `i` in `s` -/
def At (sub s : T) (i : Nat) : Bool := sub.isPrefixOf (s.drop i)
def foundAt : Option Nat → Int | some i => i | none => -1
/-- `s.find(sub)` and `s.rfind(sub)`: the least and the greatest place, else -1 -/
def find (s sub : T) : Int := foundAt ((List.range (s.length + 1)).find? (At sub s))
def rfind (s sub : T) : Int := foundAt ((List.range (s.length + 1)).reverse.find? (At sub s))
def isNoneP : P R → Bool | .none => true | _ => false
def truthP : P R → Bool
  | .none => false
  | .bool b => b
  | .int n => n != 0
  | .str t => !t.isEmpty
  | .many l => !l.isEmpty
  | _ => true
def testP (n : String) (a : List (P R)) : M U (P R) Bool := match n, a with
  | "_ == _", [.str a, .str b] => return a == b
  | "_ == _", [.int a, .int b] => return a == b
  | "_ >= _", [.int a, .int b] => return decide (a ≥ b)
  | "_ > _", [.int a, .int b] => return decide (a > b)
  | "_ < _", [.int a, .int b] => return decide (a < b)
  | "_ <= _", [.int a, .int b] => return decide (a ≤ b)
  | _, _ => unmodelled
/-- The steps on texts. `lo` is `lower()`. -/
def callP (lo : T → T) (n : String) (a : List (P R)) : M U (P R) (P R) := match n, a with
  | "_.lower()", [.str t] => return .str (lo t)
  | "_.find(_)", [.str s, .str t] => return .int (find s t)
  | "_.rfind(_)", [.str s, .str t] => return .int (rfind s t)
  | "_.startswith(_)", [.str s, .str t] => return .bool (t.isPrefixOf s)
  | "_ + _", [.str s, .str t] => return .str (s ++ t)
  | "_ + _", [.int a, .int b] => return .int (a + b)
  | "_[_:]", [.str s, .int i] => if 0 ≤ i then return .str (s.drop i.toNat) else unmodelled
  | "_[_]", [.str s, .int i] => match (if 0 ≤ i then s[i.toNat]? else s[(s.length + i).toNat]?) with
    | some c => return .str [c]
    | none => raise (.exc "IndexError" [])
  | _, _ => unmodelled
def pW (lo : T → T) : World U (P R) where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .many
  lst := .many
  glob := .name
  clo n _ := .name n
  exc := .exc
  isNone := isNoneP
  isNone_none := rfl
  same _ _ := false
  isExc _ _ := false
  attr _ _ := unmodelled
  setattr _ _ _ := unmodelled
  call := callP lo
  num _ _ := unmodelled
  test := testP
  callKw _ _ _ := unmodelled
  truth v := return truthP v
  text _ := unmodelled
  repr _ := unmodelled
  items _ := unmodelled
  pair _ := unmodelled
  triple _ := unmodelled
  next _ := unmodelled
  out := .exc "out" []
/-- What a call of the same file does is taken from its own body. -/
def calling (W : World U (P R)) (n : String) (f : List (P R) → M U (P R) (P R)) : World U (P R) := { W with call := fun m a => if m = n then f a else W.call m a }
end PyLean.CoreLibs.NetMod
