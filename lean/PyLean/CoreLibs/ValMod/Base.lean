import PyLean.CoreLibs.ValMod.Attr
import PyLean.CoreLibs.NetMod.HostLaw
import PyLean.CoreLibs.HttpMod.Base
import PyLean.TextLibs.UrlSpecSplit
import PyLean.TextLibs.UrlSpecQuote
import PyLean.UnicodeObj.Repr

/-!
A world of actual values for the bodies of CoreLibs: `V` is None, a bool, an int, a float of integer value, a text (code points), bytes, a tuple, a list, a dict in its order, an object with its attributes, a match of `re` (the text, the span and the groups), an exception with its arguments, a name of a module and a function that a body makes.

A step of a body (`W.call "_.lower()" [x]`) means here what Python computes for such values. The meaning of the steps stands in tables of `name ↦ function`; a step that is in no table, or gets values for which the table says nothing, raises `unmodelled`. So a theorem that gives a value also says that the body takes no such step.
-/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.ValMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise cs bind_run pure_run raise_run)

inductive V where
  | none
  | bool (b : Bool)
  | int (n : Int)
  | flt (n : Int)
  | str (t : T)
  | byt (t : T)
  | tup (l : List V)
  | lst (l : List V)
  | dct (l : List (V × V))
  | obj (c : String) (l : List (String × V))
  | mat (t : T) (i j : Nat) (g : List V)
  | exc (c : String) (l : List V)
  | name (s : String)
  | clo (s : String) (l : List V)

variable {U : Type}
abbrev R (U : Type) := Res U V V

def unmodelled {α : Type} : M U V α := raise (.exc "unmodelled" [])
def bad (c : String) (t : String) : V := .exc c [.str (cs t)]
/-- The ValueError of `int(t)`: its message has the first 200 characters of `repr(t)`. A numeral of more than 4300 digits has another message, which is not modelled. -/
def intErr (t : T) : V := .exc "ValueError" [.str (cs "invalid literal for int() with base 10: " ++ (UnicodeObj.unicodeRepr t).take 200)]
@[vrun] theorem intErr_is (t : T) : intErr t = .exc "ValueError" [.str (cs "invalid literal for int() with base 10: " ++ (UnicodeObj.unicodeRepr t).take 200)] := rfl

/-! ### Texts -/

/-- `str.lower()` and `str.upper()` of the project's model of str (UnicodeObj/TextCase.lean), which is that of CPython for all characters -/
def lower (t : T) : T := match UnicodeObj.unicodeLower t with | .ok r => r | .error _ => t
def upper (t : T) : T := match UnicodeObj.unicodeUpper t with | .ok r => r | .error _ => t
def isSpace (c : Nat) : Bool := UnicodeObj.isSpace c
/-- `strip()`, `lstrip()`, `rstrip()` without an argument -/
def lstrip (t : T) : T := t.dropWhile isSpace
def rstrip (t : T) : T := (t.reverse.dropWhile isSpace).reverse
def strip (t : T) : T := rstrip (lstrip t)
def digit (c : Nat) : Bool := decide (48 ≤ c) && decide (c ≤ 57)
/-- The number that decimal digits say -/
def numOf (t : T) : Nat := t.foldl (fun a c => a * 10 + (c - 48)) 0
/-- `sub in t` -/
def hasSub (sub t : T) : Bool := (List.range (t.length + 1)).any (NetMod.At sub t)

/-! ### The tables -/

abbrev Tbl (U : Type) := String → List V → Option (M U V V)
abbrev TTbl := String → List V → Option Bool
/-- The first table that knows the step says what it does. -/
def also (t t' : Tbl U) : Tbl U := fun n a => match t n a with | some m => some m | none => t' n a
def alsoT (t t' : TTbl) : TTbl := fun n a => match t n a with | some m => some m | none => t' n a
def look {α : Type} (n : String) : List (String × α) → Option α
  | [] => none
  | (m, x) :: r => if n = m then some x else look n r

/-- The attribute `n` of an object -/
def attrV (n : String) : V → M U V V
  | .obj _ l => match look n l with | some v => pure v | none => unmodelled
  | _ => unmodelled
def truthV : V → Bool
  | .none => false
  | .bool b => b
  | .int n => n != 0
  | .flt n => n != 0
  | .str t => !t.isEmpty
  | .byt t => !t.isEmpty
  | .tup l => !l.isEmpty
  | .lst l => !l.isEmpty
  | .dct l => !l.isEmpty
  | _ => true
def isNoneV : V → Bool | .none => true | _ => false
def itemsV : V → M U V (List V)
  | .tup l => pure l
  | .lst l => pure l
  | _ => unmodelled
/-- The classes above an exception class, as far as the bodies ask for them -/
def isExcV (c : String) : V → Bool
  | .exc d _ => c == d || c == "Exception" || c == "BaseException" || (c == "ValueError" && (d == "UnicodeEncodeError" || d == "UnicodeDecodeError"))
  | _ => false
/-- `len(x)` where only the number is used -/
def numV (n : String) (a : List V) : M U V Int := match n, a with
  | "len(_)", [.str t] => pure t.length
  | "len(_)", [.byt t] => pure t.length
  | "len(_)", [.lst t] => pure t.length
  | "len(_)", [.tup t] => pure t.length
  | _, _ => unmodelled
/-- The world of values: `l` the calls, `t` the tests, `g` the names of a module that stand for values -/
def vW (l : Tbl U) (t : TTbl) (g : List (String × V) := []) : World U V where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup := .tup
  lst := .lst
  glob n := (look n g).getD (.name n)
  clo := .clo
  exc := .exc
  isNone := isNoneV
  isNone_none := rfl
  same _ _ := false
  isExc := isExcV
  attr := attrV
  setattr _ _ _ := unmodelled
  call n a := (l n a).getD unmodelled
  num := numV
  test n a := match t n a with | some b => pure b | none => unmodelled
  callKw _ _ _ := unmodelled
  truth v := pure (truthV v)
  text _ := unmodelled
  repr _ := unmodelled
  items := itemsV
  pair _ := unmodelled
  triple _ := unmodelled
  next _ := unmodelled
  out := .exc "out" []

/-- `s[i]` for a text or a tuple -/
def itemV : V → Int → M U V V
  | .str s, i => match (if 0 ≤ i then s[i.toNat]? else if 0 ≤ s.length + i then s[(s.length + i).toNat]? else none) with
    | some c => pure (.str [c])
    | none => raise (bad "IndexError" "string index out of range")
  | .tup l, i => match (if 0 ≤ i then l[i.toNat]? else if 0 ≤ l.length + i then l[(l.length + i).toNat]? else none) with
    | some v => pure v
    | none => raise (bad "IndexError" "tuple index out of range")
  | .lst l, i => match (if 0 ≤ i then l[i.toNat]? else if 0 ≤ l.length + i then l[(l.length + i).toNat]? else none) with
    | some v => pure v
    | none => raise (bad "IndexError" "list index out of range")
  | _, _ => unmodelled
/-- Where a slice bound falls: a negative one is counted from the end -/
def bound (n : Nat) (i : Int) : Nat := if 0 ≤ i then min i.toNat n else (n + i).toNat
def fromV : V → Int → M U V V
  | .str s, i => pure (.str (s.drop (bound s.length i)))
  | .tup l, i => pure (.tup (l.drop (bound l.length i)))
  | _, _ => unmodelled
def uptoV : V → Int → M U V V
  | .str s, i => pure (.str (s.take (bound s.length i)))
  | .tup l, i => pure (.tup (l.take (bound l.length i)))
  | _, _ => unmodelled

/-- The steps on texts, ints and tuples that need nothing but themselves -/
def txt (n : String) (a : List V) : Option (M U V V) := match n, a with
  | "_.lower()", [.str t] => some (pure (.str (lower t)))
  | "_.upper()", [.str t] => some (pure (.str (upper t)))
  | "_.strip()", [.str t] => some (pure (.str (strip t)))
  | "_.lstrip()", [.str t] => some (pure (.str (lstrip t)))
  | "_.rstrip()", [.str t] => some (pure (.str (rstrip t)))
  | "_.find(_)", [.str s, .str t] => some (pure (.int (NetMod.find s t)))
  | "_.rfind(_)", [.str s, .str t] => some (pure (.int (NetMod.rfind s t)))
  | "_.startswith(_)", [.str s, .str t] => some (pure (.bool (t.isPrefixOf s)))
  | "_.startswith(_)", [.byt s, .byt t] => some (pure (.bool (t.isPrefixOf s)))
  | "_.endswith(_)", [.str s, .str t] => some (pure (.bool (t.isSuffixOf s)))
  | "_ + _", [.str s, .str t] => some (pure (.str (s ++ t)))
  | "_ + _", [.int a, .int b] => some (pure (.int (a + b)))
  | "_ += _", [.str s, .str t] => some (pure (.str (s ++ t)))
  | "_ += _", [.int a, .int b] => some (pure (.int (a + b)))
  | "_ - _", [.int a, .int b] => some (pure (.int (a - b)))
  | "_ * _", [.int a, .int b] => some (pure (.int (a * b)))
  | "_ * _", [.lst l, .int b] => some (pure (.lst (List.replicate b.toNat l).flatten))
  | "_ % _", [.int a, .int b] => some (if b = 0 then raise (bad "ZeroDivisionError" "division by zero") else pure (.int (a.fmod b)))
  | "-_", [.int a] => some (pure (.int (-a)))
  | "abs(_)", [.int a] => some (pure (.int a.natAbs))
  | "len(_)", [.str t] => some (pure (.int t.length))
  | "len(_)", [.byt t] => some (pure (.int t.length))
  | "len(_)", [.tup l] => some (pure (.int l.length))
  | "len(_)", [.lst l] => some (pure (.int l.length))
  | "len(_)", [.dct l] => some (pure (.int l.length))
  | "[_]", [v] => some (pure (.lst [v]))
  | "_[_]", [v, .int i] => some (itemV v i)
  | "_[_:]", [v, .int i] => some (fromV v i)
  | "_[:_]", [v, .int i] => some (uptoV v i)
  | _, _ => none
/-- The comparisons -/
def cmps (n : String) (a : List V) : Option Bool := match n, a with
  | "_ == _", [.str a, .str b] => some (a == b)
  | "_ == _", [.int a, .int b] => some (a == b)
  | "_ == _", [.byt a, .byt b] => some (a == b)
  | "_ == _", [.none, .str _] => some false
  | "_ != _", [.str a, .str b] => some (a != b)
  | "_ != _", [.int a, .int b] => some (a != b)
  | "_ != _", [.byt a, .byt b] => some (a != b)
  | "_ >= _", [.int a, .int b] => some (decide (a ≥ b))
  | "_ > _", [.int a, .int b] => some (decide (a > b))
  | "_ < _", [.int a, .int b] => some (decide (a < b))
  | "_ <= _", [.int a, .int b] => some (decide (a ≤ b))
  | "_ <= _", [.int a, .flt b] => some (decide (a ≤ b))
  | "_ <= _", [.flt a, .int b] => some (decide (a ≤ b))
  | "_ in _", [.str a, .str b] => some (hasSub a b)
  | _, _ => none

table txt
table cmps
table itemsV
table numV
table itemV
table fromV
table uptoV
table attrV
table NetMod.sumE

/-! ### Running a body -/

section
variable {l : Tbl U} {t : TTbl} {g : List (String × V)} (s : U)
@[vrun] theorem r_call (n : String) (a : List V) : (vW l t g).call n a = (l n a).getD unmodelled := rfl
@[vrun] theorem r_test (n : String) (a : List V) : (vW l t g).test n a = match t n a with | some b => pure b | none => unmodelled := rfl
@[vrun] theorem r_num (n : String) (a : List V) : (vW l t g).num n a = numV n a := rfl
@[vrun] theorem r_attr (n : String) (v : V) : (vW l t g).attr n v = attrV n v := rfl
@[vrun] theorem r_glob (n : String) : (vW l t g).glob n = (look n g).getD (.name n) := rfl
@[vrun] theorem r_truth (v : V) : (vW l t g).truth v = pure (truthV v) := rfl
@[vrun] theorem r_items (v : V) : (vW l t g).items v = itemsV v := rfl
@[vrun] theorem r_none : (vW l t g).none = .none := rfl
@[vrun] theorem r_bool (b : Bool) : (vW l t g).bool b = .bool b := rfl
@[vrun] theorem r_int (b : Int) : (vW l t g).int b = .int b := rfl
@[vrun] theorem r_str (b : T) : (vW l t g).str b = .str b := rfl
@[vrun] theorem r_s (n : String) : World.s (vW l t g) n = .str (cs n) := rfl
@[vrun] theorem r_tup (b : List V) : (vW l t g).tup b = .tup b := rfl
@[vrun] theorem r_lst (b : List V) : (vW l t g).lst b = .lst b := rfl
@[vrun] theorem r_clo (n : String) (b : List V) : (vW l t g).clo n b = .clo n b := rfl
@[vrun] theorem r_exc (n : String) (b : List V) : (vW l t g).exc n b = .exc n b := rfl
@[vrun] theorem r_isNone (v : V) : (vW l t g).isNone v = isNoneV v := id rfl
@[vrun] theorem r_isExc (n : String) (v : V) : (vW l t g).isExc n v = isExcV n v := rfl
theorem ite_run {α : Type} {c : Prop} [Decidable c] {a b : M U V α} : (if c then a else b) s = if c then a s else b s := by split <;> rfl
theorem catchX_run {α : Type} (m : M U V α) (h : V → M U V α) : NetMod.catchX m h s = match m s with | (.ok a, s) => (.ok a, s) | (.error e, s) => h e s := by unfold NetMod.catchX; rcases m s with ⟨_ | _, _⟩ <;> rfl
end
section
variable (b : Bool) (n : Int) (t : T) (l : List V)
@[vrun] theorem t_none : truthV .none = false := rfl
@[vrun] theorem t_bool : truthV (.bool b) = b := rfl
@[vrun] theorem t_int : truthV (.int n) = (n != 0) := rfl
@[vrun] theorem t_str : truthV (.str t) = !t.isEmpty := rfl
@[vrun] theorem t_byt : truthV (.byt t) = !t.isEmpty := rfl
@[vrun] theorem t_tup : truthV (.tup l) = !l.isEmpty := rfl
@[vrun] theorem t_lst : truthV (.lst l) = !l.isEmpty := rfl
@[vrun] theorem t_mat {i j : Nat} : truthV (.mat t i j l) = true := rfl
@[vrun] theorem n_none : isNoneV .none = true := rfl
@[vrun] theorem n_bool : isNoneV (.bool b) = false := rfl
@[vrun] theorem n_int : isNoneV (.int n) = false := rfl
@[vrun] theorem n_flt : isNoneV (.flt n) = false := rfl
@[vrun] theorem n_str : isNoneV (.str t) = false := rfl
@[vrun] theorem n_byt : isNoneV (.byt t) = false := rfl
@[vrun] theorem n_tup : isNoneV (.tup l) = false := rfl
@[vrun] theorem n_mat {i j : Nat} : isNoneV (.mat t i j l) = false := rfl
end
/-- The value that a run gives, with its text, its truth and its number, to tell two runs apart -/
def got : R U → V | (.ok v, _) => v | (.error e, _) => e
def gotT (r : R U) : Option T := match got r with | .str t => some t | _ => none
def gotB (r : R U) : Option Bool := match got r with | .bool t => some t | _ => none
def gotI (r : R U) : Option Int := match got r with | .int t => some t | _ => none
end PyLean.CoreLibs.ValMod
