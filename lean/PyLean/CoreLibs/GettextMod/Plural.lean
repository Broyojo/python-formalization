import PyLean.CoreLibs.CBisect.Spec

/-!
Plural expressions of Lib/gettext.py:60-232, CPython 3.15.2: the tokens, the parser that writes a Python expression, and `c2py`.

Text is a list of code points. The generator `_tokenize` is the list of what it yields; it ends in `eof`, the final `''`, or in `bad value`, where
asking for the next token raises. `_parse` is a recursive function with a budget: the number of nested calls that the interpreter still allows, so
that running out of it is the RecursionError of the source.
-/

namespace PyLean.CoreLibs.GettextMod

open PyLean

abbrev Str := List Nat
def cs (s : String) : Str := s.toList.map Char.toNat
def ofStr (s : Str) : String := String.ofList (s.map Char.ofNat)
/-- `'%d' % n`. -/
def dec (n : Nat) : Str := (Nat.toDigits 10 n).map Char.toNat

/-- The binary operators. -/
inductive Op where
  | or | and | eq | ne | lt | gt | le | ge | add | sub | mul | div | mod
  deriving DecidableEq, Repr

inductive Tok where
  | num (digits : Str) | n | lp | rp | op (o : Op) | bang | quest | colon
  /-- `''`, the end. -/
  | eof
  /-- An invalid token: `next` raises. -/
  | bad (value : Str)
  deriving DecidableEq, Repr

def Op.text : Op → Str
  | .or => cs "||" | .and => cs "&&" | .eq => cs "==" | .ne => cs "!=" | .lt => cs "<" | .gt => cs ">" | .le => cs "<=" | .ge => cs ">="
  | .add => cs "+" | .sub => cs "-" | .mul => cs "*" | .div => cs "/" | .mod => cs "%"
def Tok.text : Tok → Str
  | .num d => d | .n => cs "n" | .lp => cs "(" | .rp => cs ")" | .op o => o.text | .bang => cs "!" | .quest => cs "?" | .colon => cs ":" | .eof => []
  | .bad v => v

/-! ### `_tokenize` -/

def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
/-- The operators and brackets in the order of the pattern, :79-80; `[><!]=?` takes the `=` if there is one. -/
def symbols : List (Str × Tok) := [(cs "(", .lp), (cs ")", .rp), (cs "-", .op .sub), (cs "*", .op .mul), (cs "/", .op .div), (cs "%", .op .mod),
  (cs "+", .op .add), (cs "?", .quest), (cs ":", .colon), (cs ">=", .op .ge), (cs ">", .op .gt), (cs "<=", .op .le), (cs "<", .op .lt),
  (cs "!=", .op .ne), (cs "!", .bang), (cs "==", .op .eq), (cs "&&", .op .and), (cs "||", .op .or)]
def symbol (s : Str) : List (Str × Tok) → Option (Str × Tok)
  | [] => none
  | (t, k) :: l => if s.take t.length = t then some (t, k) else symbol s l

/-- One match of the pattern at the start of a text that is not empty, :75-86: the text that is left and the token, `none` for spaces.
`word c` is `\w`; `\b` after a word character holds if no word character follows. -/
def step (word : Nat → Bool) (s : Str) : Str × Option Tok :=
  let ends (l : Str) : Bool := match l with | [] => true | c :: _ => !word c
  let sp := fun c => c = 32 || c = 9
  if s.takeWhile sp ≠ [] then (s.dropWhile sp, none)
  else if s.takeWhile isDigit ≠ [] ∧ ends (s.dropWhile isDigit) then (s.dropWhile isDigit, some (.num (s.takeWhile isDigit)))
  else if s.head? = some 110 ∧ ends s.tail then (s.tail, some .n)
  else match symbol s symbols with
    | some (t, k) => (s.drop t.length, some k)
    | none => if s.takeWhile word ≠ [] then (s.dropWhile word, some (.bad (s.takeWhile word))) else (s.tail, some (.bad (s.take 1)))

/-- `_tokenize`, :71-96; each match takes a character or more. -/
def tokens (word : Nat → Bool) : Nat → Str → List Tok
  | _, [] => [.eof]
  | 0, _ => []
  | n + 1, s => match step word s with
    | (l, none) => tokens word n l
    | (_, some (.bad v)) => [.bad v]
    | (l, some t) => t :: tokens word n l
def tokenize (word : Nat → Bool) (s : Str) : List Tok := tokens word s.length s

def invalidErr (v : Str) : PyExc := .valueError ("invalid token in plural form: " ++ ofStr v)
/-- `next(tokens)`. -/
def next : List Tok → Py (Tok × List Tok)
  | [] => .error .stopIteration
  | .bad v :: _ => .error (invalidErr v)
  | t :: l => .ok (t, l)

/-! ### `_parse` -/

/-- `_error(value)`, :99-103. -/
def tokenError (value : Str) : PyExc :=
  if value ≠ [] then .valueError ("unexpected token in plural form: " ++ ofStr value) else .valueError "unexpected end of plural form"
def unbalancedErr : PyExc := .valueError "unbalanced parenthesis in plural form"
def recursionErr : PyExc := .named "RecursionError" "maximum recursion depth exceeded"

/-- `_binary_ops`, :106-115. -/
def Op.level : Op → Nat
  | .or => 1 | .and => 2 | .eq | .ne => 3 | .lt | .gt | .le | .ge => 4 | .add | .sub => 5 | .mul | .div | .mod => 6
/-- `_c2py_ops.get(op, op)`, :116. -/
def Op.py : Op → Str
  | .or => cs "or" | .and => cs "and" | .div => cs "//" | o => o.text

/-- `int(digits, 10)`. -/
def value (digits : Str) : Nat := digits.foldl (fun a c => 10 * a + (c - 48)) 0

def paren (s : Str) : Str := cs "(" ++ s ++ cs ")"
/-- The text, the token that comes next, and the tokens after it. -/
abbrev Out := Str × Tok × List Tok

/-- :121-124. -/
def bangs : Str → List Tok → Py Out
  | r, .bang :: l => bangs (r ++ cs "not ") l
  | r, l => match next l with
    | .error e => .error e
    | .ok (t, l) => .ok (r, t, l)

/-- :126-138, with `sub` for the call `_parse(tokens)`: the text and the tokens that are left. -/
def primary (sub : List Tok → Py Out) (r : Str) (t : Tok) (l : List Tok) : Py (Str × List Tok) :=
  match t with
  | .lp =>
    match sub l with
    | .error e => .error e
    | .ok (s, t, l) => if t = .rp then .ok (r ++ paren s, l) else .error unbalancedErr
  | .n => .ok (r ++ t.text, l)
  | .num d => .ok (r ++ dec (value d), l)
  | t => .error (tokenError t.text)
/-- :120-142. -/
def operand (sub : List Tok → Py Out) (l : List Tok) : Py Out := do
  let (r, t, l) ← bangs [] l
  let (r, l) ← primary sub r t l
  let r := if r.take 4 = cs "not " then paren r else r
  let (t, l) ← next l
  .ok (r, t, l)

/-- The loop, :144-156, with the last `j`; `rec` is `_parse`. Each pass takes a token or more, so `n` above their number is enough. -/
def loop (rec : Int → List Tok → Py Out) (priority : Int) : Nat → Str → Nat → Tok → List Tok → Py (Str × Nat × Tok × List Tok)
  | 0, _, _, _, _ => .error .modelFuel
  | n + 1, r, j, .op o, l =>
    if (o.level : Int) < priority then .ok (r, j, .op o, l)
    else do
      let r := if (o.level = 3 ∨ o.level = 4) ∧ (j = 3 ∨ j = 4) then paren r else r
      let (right, t, l) ← rec (o.level + 1) l
      loop rec priority n (r ++ cs " " ++ o.py ++ cs " " ++ right) o.level t l
  | _ + 1, r, j, t, l => .ok (r, j, t, l)

/-- :157-169. -/
def finish (rec : Int → List Tok → Py Out) (priority : Int) (r : Str) (j : Nat) (t : Tok) (l : List Tok) : Py Out := do
  let r := if j = priority ∧ priority = 4 then paren r else r
  if t = .quest ∧ priority ≤ 0 then do
    let (a, t, l) ← rec 0 l
    if t ≠ .colon then .error (tokenError t.text) else do
      let (b, t, l) ← rec (-1) l
      let r := a ++ cs " if " ++ r ++ cs " else " ++ b
      .ok (if priority = 0 then paren r else r, t, l)
  else .ok (r, t, l)

/-- `_parse(tokens, priority)`, :119-169. -/
def parse : Nat → Int → List Tok → Py Out
  | 0, _, _ => .error recursionErr
  | n + 1, priority, l => do
    let (r, t, l) ← operand (parse n (-1)) l
    let (r, j, t, l) ← loop (parse n) priority (l.length + 1) r 100 t l
    finish (parse n) priority r j t l

/-! ### `c2py` -/

/-- :211-220: more than 20 brackets are open at some place. -/
def tooDeep : Int → Str → Bool
  | _, [] => false
  | d, c :: s => if c = 40 then (if d + 1 > 20 then true else tooDeep (d + 1) s) else if c = 41 then tooDeep (d - 1) s else tooDeep d s

def tooLong : PyExc := .valueError "plural form expression is too long"
def tooComplex : PyExc := .valueError "plural form expression is too complex"

/-- `c2py(plural)`, :199-232, with `n` nested calls allowed. The result is the text of the expression in `func`. `compile` is the exception that
`exec` raises for the text of `func`, if it does. -/
def c2py (word : Nat → Bool) (n : Nat) (compile : Str → Option PyExc) (plural : Str) : Py Str :=
  if plural.length > 1000 then .error tooLong
  else
    let r : Py Str := do
      let (r, t, _) ← parse n (-1) (tokenize word plural)
      if t.text ≠ [] then .error (tokenError t.text)
      else if tooDeep 0 r then .error tooComplex
      else match compile r with
        | some e => .error e
        | none => .ok r
    match r with
    | .error e => if e.className = "RecursionError" then .error tooComplex else .error e
    | .ok r => .ok r

end PyLean.CoreLibs.GettextMod
