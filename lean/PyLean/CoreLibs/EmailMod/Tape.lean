import PyLean.TextLibs.Op.Tape

/-! The world of TextLibs/Sh/Tape.lean with the exceptions, comparisons and sums that the bodies of Lib/email meet. The difftests run the bodies in it, and the wrong functions are told apart in it. -/

namespace PyLean.CoreLibs.EmailMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs raise)

/-- The classes right above, for the exceptions that the bodies catch or raise -/
def aboveM (c : String) : List String := match c with
  | "KeyError" | "IndexError" => ["LookupError"]
  | "UnicodeError" | "binascii.Error" => ["ValueError"]
  | "UnicodeEncodeError" => ["UnicodeError"]
  | "errors.MultipartConversionError" => ["errors.MessageError", "TypeError"]
  | "errors.HeaderParseError" => ["errors.MessageParseError"]
  | "errors.MessageParseError" => ["errors.MessageError"]
  | "Exception" | "KeyboardInterrupt" | "GeneratorExit" => ["BaseException"]
  | "BaseException" => []
  | _ => ["Exception"]
def upM : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, c, d => c == d || (aboveM d).any (upM n c)
def isExcM (c : String) : V → Bool
  | .pr (.at _ t) _ => upM 8 c (String.ofList (t.map Char.ofNat))
  | _ => false
def plain : V → Bool | .at 2 _ | .int _ => true | _ => false
def boolV (b : Bool) : V := .at 1 [if b then 1 else 0]
/-- What Python itself knows of a comparison of two texts or ints -/
def known : String → V → V → Option Bool
  | "_ == _", a, b => if plain a && plain b then some (a == b) else none
  | "_ != _", a, b => if plain a && plain b then some (a != b) else none
  | "_ < _", .int a, .int b => some (a < b)
  | "_ > _", .int a, .int b => some (a > b)
  | "_ <= _", .int a, .int b => some (a ≤ b)
  | "_ >= _", .int a, .int b => some (a ≥ b)
  | "_ in _", .at 2 a, .at 2 b => some ((List.range (b.length + 1)).any fun i => a.isPrefixOf (b.drop i))
  | _, _, _ => none
def sumOf : String → V → V → Option V
  | "_ + _", .at 2 a, .at 2 b => some (.at 2 (a ++ b))
  | "_ + _", .int a, .int b => some (.int (a + b))
  | "_ += _", .at 2 a, .at 2 b => some (.at 2 (a ++ b))
  | "_ - _", .int a, .int b => some (.int (a - b))
  | "_[_]", .pr (.at 6 []) l, .int i | "_[_]", .pr (.at 7 []) l, .int i =>
    let l := l.unlist
    let j := if i < 0 then i + l.length else i
    if j < 0 then none else l[j.toNat]?
  | _, _, _ => none
/-- The items of a tuple or a list -/
def elems : V → List V | .pr _ l => l.unlist | _ => []
def itemsM : V → M St V (List V)
  | .pr (.at 6 []) l | .pr (.at 7 []) l => return l.unlist
  | v => do return elems (← op "items" [v]).o
/-- `a, b = v`: a tuple or list of another length is a ValueError with the two numbers. -/
def unpackV (n : Nat) (v : V) : M St V (List V) := do
  let l ← itemsM v
  if l.length = n then return l
  else if l.length < n then raise (excV "ValueError" [tx s!"not enough values to unpack (expected {n}, got {l.length})"])
  else raise (excV "ValueError" [tx s!"too many values to unpack (expected {n}, got {l.length})"])
def eW : World St V := { tW with
  isExc := isExcM
  repr := TextLibs.Op.oW.repr
  truth := fun v => match v with | .at 1 [b] => return b != 0 | v => tW.truth v
  num := fun n a => match n, a with
    | "len(_)", [.at 2 t] => return t.length
    | n, a => tW.num n a
  items := itemsM
  pair := fun v => do let l ← unpackV 2 v; return (l.getD 0 default, l.getD 1 default)
  triple := fun v => do let l ← unpackV 3 v; return (l.getD 0 default, l.getD 1 default, l.getD 2 default)
  test := fun n a => match a with
    | [a, b] => match known n a b with | some r => return r | none => do return (← op n [a, b]).b
    | a => do return (← op n a).b
  call := fun n a => match a with
    | [a, b] => match known n a b with
      | some r => return boolV r
      | none => match sumOf n a b with | some r => return r | none => do return (← op n [a, b]).o
    | a => do return (← op n a).o }
def fuel : Nat := 200
/-- `.at 12 []` is an argument that is left out -/
def left : V := .at 12 []
def pairs : V → List (V × V)
  | .pr _ l => l.unlist.map fun p => match p with | .pr _ q => (q.unlist.getD 0 default, q.unlist.getD 1 default) | _ => (default, default)
  | _ => []
structure Args where
  a : List V
def Args.v (x : Args) (i : Nat) : V := x.a.getD i (.at 0 [])
def Args.o (x : Args) (i : Nat) : Option V := if x.a.getD i left = left then none else some (x.v i)
/-- Items of a tape: the next one of an iterator, an exception, a text -/
def item (v : V) : Item := { o := v, stop := false }
def err (c : String) (n : Nat) : Item := { raise := some (errV c n) }
def txt (t : String) : Item := { t := cs t }
def gl (n : String) : V := .at 4 (cs n)
def unit (m : M St V Unit) : M St V V := do m; return .at 0 []
end PyLean.CoreLibs.EmailMod
