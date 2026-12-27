import PyLean.UnicodeObj.Repr

/-!
Plain values, and an evaluator for the texts of them: `evalText t` is what `eval(t)` gives, for a part of Python's expressions. It is written from
Doc/reference/lexical_analysis.rst and expressions.rst and knows nothing of pprint. `none` says nothing: the text is an error, or not of this part
(names but None, True and False, floats, calls, operators but one minus before an int, sets, bytes, octal escapes, `\N{...}`, a backslash before any
other character, `_` in an int, a zero before another digit, blanks at the ends).
-/

namespace PyLean.TextLibs.Pp.Ev

abbrev T := List Nat

inductive Atom where
  | none
  | true
  | false
  | int (z : Int)
  deriving DecidableEq, Repr
/-- A plain value. -/
inductive Val where
  | atom (a : Atom)
  | str (t : T)
  | list (l : List Val)
  | tup (l : List Val)
  | dict (l : List (Val × Val))

/-! ### `repr` of an atom -/

def digits (n : Nat) : T := if n < 10 then [48 + n] else digits (n / 10) ++ [48 + n % 10]
def atomText : Atom → T
  | .none => [78, 111, 110, 101]
  | .true => [84, 114, 117, 101]
  | .false => [70, 97, 108, 115, 101]
  | .int z => if z < 0 then 45 :: digits z.natAbs else digits z.natAbs

/-! ### Dicts -/

def num : Atom → Option Int
  | .none => Option.none
  | .true => some 1
  | .false => some 0
  | .int z => some z
mutual
/-- `a == b` of two values that can be keys: `1 == True`. -/
def keyEq : Val → Val → Bool
  | .atom a, .atom b => num a == num b
  | .str a, .str b => a == b
  | .tup l, .tup r => keyEqs l r
  | _, _ => false
def keyEqs : List Val → List Val → Bool
  | [], [] => true
  | a :: l, b :: r => keyEq a b && keyEqs l r
  | _, _ => false
end
mutual
def hashable : Val → Bool
  | .atom _ | .str _ => true
  | .tup l => hashables l
  | _ => false
def hashables : List Val → Bool
  | [] => true
  | a :: l => hashable a && hashables l
end
/-- `d[k] = v`: a key that is there stays, with the new value. -/
def put1 : List (Val × Val) → Val × Val → List (Val × Val)
  | [], p => [p]
  | (k, v) :: r, p => if keyEq k p.1 = true then (k, p.2) :: r else (k, v) :: put1 r p
/-- `{k: v, ...}`; TypeError for a key that is no key. -/
def mkDict (l : List (Val × Val)) : Option Val := if l.all (fun p => hashable p.1) = true then some (.dict (l.foldl put1 [])) else none

/-! ### Reading a text -/

/-- Blanks, and in brackets newlines too. -/
def skip (b : Bool) : T → T
  | c :: r => if c = 32 ∨ (b = true ∧ c = 10) then skip b r else c :: r
  | [] => []
def hexVal (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87) else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else none
/-- Exactly so many hexadecimal digits. -/
def hexN : Nat → Nat → T → Option (Nat × T)
  | 0, a, t => some (a, t)
  | n + 1, a, c :: r => match hexVal c with
    | some d => hexN n (a * 16 + d) r
    | none => none
  | _ + 1, _, [] => none
/-- One character of a literal, or an escape. -/
def oneChar : T → Option (Nat × T)
  | [] => none
  | c :: r =>
    if c = 92 then match r with
      | [] => none
      | e :: r =>
        if e = 92 ∨ e = 39 ∨ e = 34 then some (e, r)
        else if e = 110 then some (10, r) else if e = 116 then some (9, r) else if e = 114 then some (13, r)
        else if e = 97 then some (7, r) else if e = 98 then some (8, r) else if e = 102 then some (12, r) else if e = 118 then some (11, r)
        else if e = 120 then hexN 2 0 r else if e = 117 then hexN 4 0 r
        else if e = 85 then match hexN 8 0 r with
          | some (c, r) => if c ≤ 0x10FFFF then some (c, r) else none
          | none => none
        else none
    else if c = 0 ∨ c = 10 ∨ c = 13 then none else some (c, r)
/-- Up to the quote `q`. -/
def strBody (q : Nat) : Nat → T → Option (T × T)
  | 0, _ => none
  | _ + 1, [] => none
  | n + 1, c :: r =>
    if c = q then some ([], r)
    else match oneChar (c :: r) with
      | some (x, u) => match strBody q n u with
        | some (s, u) => some (x :: s, u)
        | none => none
      | none => none
/-- A string literal in one line, without a prefix. -/
def lit : T → Option (T × T)
  | q :: r =>
    if q = 39 ∨ q = 34 then
      if r.take 2 = [q, q] then none else strBody q (r.length + 1) r
    else none
  | [] => none
/-- Literals beside each other are one. -/
def lits (b : Bool) : Nat → T → Option (T × T)
  | 0, _ => none
  | n + 1, t => match lit t with
    | none => none
    | some (s, u) => match skip b u with
      | c :: r => if c = 39 ∨ c = 34 then match lits b n (c :: r) with
          | some (s', u) => some (s ++ s', u)
          | none => none
        else some (s, u)
      | [] => some (s, u)
def isDigit (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)
/-- What can stand in a name, or go on a number. -/
def isWord (c : Nat) : Bool := isDigit c || decide (65 ≤ c ∧ c ≤ 90) || decide (97 ≤ c ∧ c ≤ 122) || c == 95 || c == 46 || decide (128 ≤ c)
def natOf (ds : T) : Nat := ds.foldl (fun a c => a * 10 + (c - 48)) 0
/-- An int in decimal: no zero before other digits, at most 4300 digits. -/
def evInt (t : T) : Option (Nat × T) :=
  let ds := t.takeWhile isWord
  if ds ≠ [] ∧ ds.all isDigit = true ∧ (ds.head? = some 48 → ds.length = 1) ∧ ds.length ≤ 4300 then some (natOf ds, t.dropWhile isWord) else none
def evName (t : T) : Option (Val × T) :=
  let w := t.takeWhile isWord
  let r := t.dropWhile isWord
  if w = atomText .none then some (.atom .none, r) else if w = atomText .true then some (.atom .true, r)
  else if w = atomText .false then some (.atom .false, r) else none
/-- The items up to the bracket `z`, with commas between them, and one behind the last or not. -/
def evItems {α : Type} (ev : T → Option (α × T)) (z : Nat) : Nat → T → Option (List α × T)
  | 0, _ => none
  | n + 1, t => match skip true t with
    | [] => none
    | c :: r => if c = z then some ([], r) else match ev (c :: r) with
      | none => none
      | some (x, u) => match skip true u with
        | [] => none
        | d :: u => if d = 44 then match evItems ev z n u with
            | some (l, u) => some (x :: l, u)
            | none => none
          else if d = z then some ([x], u) else none
/-- `key: value` -/
def evPair (ev : T → Option (Val × T)) (t : T) : Option ((Val × Val) × T) := match ev t with
  | none => none
  | some (k, u) => match skip true u with
    | [] => none
    | c :: u => if c = 58 then match ev (skip true u) with
        | some (v, u) => some ((k, v), u)
        | none => none
      else none
/-- Behind `(`: `()`, a tuple with its comma, or an expression in parentheses. -/
def evParen (ev : T → Option (Val × T)) (t : T) : Option (Val × T) := match skip true t with
  | [] => none
  | c :: r => if c = 41 then some (.tup [], r) else match ev (c :: r) with
    | none => none
    | some (x, u) => match skip true u with
      | [] => none
      | d :: u => if d = 41 then some (x, u) else if d = 44 then match evItems ev 41 (u.length + 1) u with
          | some (l, u) => some (.tup (x :: l), u)
          | none => none
        else none
/-- An expression at the beginning of `t`, and what is behind it. At most `n` brackets are open at once. `b`: a bracket is open. -/
def evExpr : Nat → Bool → T → Option (Val × T)
  | _, _, [] => none
  | n, b, c :: r =>
    if c = 39 ∨ c = 34 then match lits b (r.length + 2) (c :: r) with
      | some (s, u) => some (.str s, u)
      | none => none
    else if c = 45 then match evInt (skip b r) with
      | some (k, u) => some (.atom (.int (-(k : Int))), u)
      | none => none
    else if isDigit c = true then match evInt (c :: r) with
      | some (k, u) => some (.atom (.int k), u)
      | none => none
    else if c = 91 ∨ c = 40 ∨ c = 123 then match n with
      | 0 => none
      | n + 1 =>
        if c = 91 then match evItems (evExpr n true) 93 (r.length + 1) r with
          | some (l, u) => some (.list l, u)
          | none => none
        else if c = 40 then evParen (evExpr n true) r
        else match evItems (evPair (evExpr n true)) 125 (r.length + 1) r with
          | some (l, u) => match mkDict l with
            | some d => some (d, u)
            | none => none
          | none => none
    else evName (c :: r)
/-- `eval(t)`. The tokenizer allows 200 open brackets (`MAXLEVEL`, Parser/lexer/state.h). -/
def evalText (t : T) : Option Val := match evExpr 200 false t with
  | some (v, []) => some v
  | _ => none

/-! ### Values that are the same but for the order of the items of dicts -/

inductive All2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : All2 R [] []
  | cons {x y l r} : R x y → All2 R l r → All2 R (x :: l) (y :: r)
/-- The same keys with related values. -/
inductive Items2 (R : Val → Val → Prop) : List (Val × Val) → List (Val × Val) → Prop where
  | nil : Items2 R [] []
  | cons {k v w l r} : R v w → Items2 R l r → Items2 R ((k, v) :: l) ((k, w) :: r)
/-- `x` and `y` have the same types and contents, and in each dict the same keys with the same values, maybe in another order. -/
inductive Same : Val → Val → Prop where
  | atom (a) : Same (.atom a) (.atom a)
  | str (t) : Same (.str t) (.str t)
  | list {l r} : All2 Same l r → Same (.list l) (.list r)
  | tup {l r} : All2 Same l r → Same (.tup l) (.tup r)
  | dict {l m r} : m.Perm l → Items2 Same m r → Same (.dict l) (.dict r)
/-- What every Python value fulfils: code points up to 0x10FFFF, keys that are hashable and pairwise not equal; and ints of at most 4300 digits, as
`repr` and `eval` refuse longer ones. -/
inductive Plain : Val → Prop where
  | none : Plain (.atom .none)
  | true : Plain (.atom .true)
  | false : Plain (.atom .false)
  | int {z} : z.natAbs < 10 ^ 4300 → Plain (.atom (.int z))
  | str {t} : (∀ c ∈ t, c ≤ 0x10FFFF) → Plain (.str t)
  | list {l} : (∀ x ∈ l, Plain x) → Plain (.list l)
  | tup {l} : (∀ x ∈ l, Plain x) → Plain (.tup l)
  | dict {l} : (∀ p ∈ l, Plain p.1) → (∀ p ∈ l, Plain p.2) → (∀ p ∈ l, hashable p.1 = Bool.true) → l.Pairwise (fun p q => keyEq p.1 q.1 = Bool.false ∧ keyEq q.1 p.1 = Bool.false) →
      Plain (.dict l)
/-- Not more than `n` lists, tuples and dicts are in each other. -/
def Nested : Nat → Val → Prop
  | n, v => match v with
    | .atom _ | .str _ => True
    | .list l | .tup l => match n with
      | 0 => False
      | n + 1 => ∀ x ∈ l, Nested n x
    | .dict l => match n with
      | 0 => False
      | n + 1 => ∀ p ∈ l, Nested n p.1 ∧ Nested n p.2

end PyLean.TextLibs.Pp.Ev
