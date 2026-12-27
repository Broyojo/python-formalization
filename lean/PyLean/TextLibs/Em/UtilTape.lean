import PyLean.TextLibs.Em.AddrTape
import PyLean.TextLibs.Em.Util2

/-!
The worlds in which the bodies of Lib/email/utils.py run: `utS`, where the functions of the module, of other modules and the builtins are scripted, and
`utQ`, where they are the real ones on texts, each function of the module being its body in Util.lean or Util2.lean.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

/-- `'%0wd'` of the digits of a number. -/
def zeros (w : Nat) (t : PStr) : PStr := match t with
  | 45 :: d => 45 :: padL (w - 1) 48 d
  | _ => padL w 48 t

/-- `fmt % args` for `%s`, `%d`, `%02d` and `%04d`. -/
def pctU : Nat → PStr → List V → PStr → JM St V PStr
  | 0, _, _, _ => raise .fuel
  | n + 1, 37 :: 115 :: f, a :: l, r => do let t ← tapeText 4300 a; pctU n f l (r ++ t)
  | n + 1, 37 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctU n f l (r ++ t)
  | n + 1, 37 :: 48 :: 50 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctU n f l (r ++ zeros 2 t)
  | n + 1, 37 :: 48 :: 52 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctU n f l (r ++ zeros 4 t)
  | n + 1, c :: f, l, r => pctU n f l (r ++ [c])
  | _, [], _, r => pure r

def encErr : Exn V := .py (.named "UnicodeEncodeError" "")

/-- The place of a name in the keys and lists of a dict. -/
def keyIn (k : V) : List V → Option V
  | a :: l :: r => if a = k then some l else keyIn k r
  | _ => none
def pairsOf : List V → List V
  | a :: l :: r => .tup (.chain [a, l]) :: pairsOf r
  | _ => []

def byNum (a b : V) : Option Bool :=
  match a, b with
  | .tup a, .tup b => match a.items.head?.bind V.asInt, b.items.head?.bind V.asInt with
    | some i, some j => some (i < j)
    | _, _ => none
  | _, _ => none
/-- A stable sort by the first items. -/
def putNum (x : V) : List V → Option (List V)
  | [] => some [x]
  | a :: l => match byNum x a with
    | some true => some (x :: a :: l)
    | some false => (putNum x l).map (a :: ·)
    | none => none
def sortNum : List V → List V → Option (List V)
  | r, [] => some r
  | r, a :: l => match putNum a r with
    | some r => sortNum r l
    | none => none

/-- The items of what is on the right of `*a, b = o`. -/
def starItems (o : V) : JM St V (List V) :=
  match o with
  | .list t | .tup t => pure t.items
  | .ext _ => do drain (← tpIter (← tpIter o)) 1000 []
  | .str t => pure (t.map fun c => .str [c])
  | _ => typeErr s!"cannot unpack non-iterable {o.typeName} object"

/-- A dict of the module and its lists are `it k`. -/
def ut (base : XWorld St V) : XWorld St V := { base with
  op := fun o l => match o, l with
    | .meth "encode", [.str t] => if t.any (fun c => 0xD800 ≤ c ∧ c < 0xE000) then raise encErr else pure (.bytes [])
    | .meth "encode", [.str t, .str u] => if u = cs "ascii" then if t.all (· < 128) then pure (.bytes t) else raise encErr else base.op o l
    | .meth "encode", [.str t, _, _] => pure (.bytes t)
    | .meth "decode", [.bytes t, _, _] => pure (.str t)
    | .meth "replace(tzinfo=)", a :: args => if a.isExt then do let f ← tpGet a "replace"; tapeCall f args else outside
    | .meth "setdefault", [.it d, k, .list l] => do
      if k.isExt then outside
      match keyIn k (← cell d) with
      | some r => return r
      | none => do
        let r ← newIter l.items
        let _ ← putCell d ((← cell d) ++ [k, r])
        return r
    | .meth "append", [.it k, v] => do putCell k ((← cell k) ++ [v])
    | .meth "items", [.it d] => do return .list (.chain (pairsOf (← cell d)))
    | .iter, [.it k] => do newIter (← cell k)
    | _, _ => base.op o l
  prim := fun name l => match name, l with
    | "%", [.str f, .tup t] => do return .str (← pctU (f.length + 1) f t.items [])
    | "yield", l => step "yield" l
    | "{}", [] => newIter []
    | "sort(key=x[0])", [.list l] => match sortNum [] l.items with
      | some r => pure (.list (.chain r))
      | none => outside
    | "*init, last", [o] => do
      let l ← starItems o
      match l.getLast? with
      | none => raise (.py (.valueError "not enough values to unpack (expected at least 1, got 0)"))
      | some x => return .tup (.chain [.list (.chain l.dropLast), x])
    | "f(*args)", [f, .list l] => base.call f l.items
    | "f(*args, tzinfo=)", [f, .list l, z] => base.call f (l.items ++ [z])
    | _, _ => base.prim name l
  truth := fun v => match v with
    | .it k => do return (← cell k) ≠ []
    | _ => base.truth v
  text := fun v => do match ← pctOne (cs "%s") v with
    | .str t => return t
    | _ => outside
  excIs := fun c e => match c, e with
    | "LookupError", .py e => e.className ∈ ["LookupError", "KeyError", "IndexError"]
    | "UnicodeEncodeError", .py e => e.className = c
    | "OverflowError", .py e => e.className = c
    | "ValueError", _ => base.excIs c e
    | "StopIteration", _ => base.excIs c e
    | _, _ => false }

def utS : XWorld St V := ut adS

/-! ### The module on texts -/

def specialT : PStr := cs "][\\()<>@,:;\"."
/-- `escapesre.sub(r'\\\g<0>', t)` -/
def escT2 (t : PStr) : PStr := t.flatMap fun c => if c = 92 ∨ c = 34 then [92, c] else [c]
def hexPair : PStr → PStr
  | 37 :: a :: b :: t => match hexD a, hexD b with
    | some x, some y => (16 * x + y) :: hexPair t
    | _, _ => 37 :: hexPair (a :: b :: t)
  | c :: t => c :: hexPair t
  | [] => []
def isWord (c : Nat) : Bool := (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95
/-- `rfc2231_continuation.match(t)`: the name and the number; `$` also stands before a last line feed. -/
def contMatch (t : PStr) : Option (PStr × Option PStr) :=
  let t := if t.getLast? = some 10 then t.dropLast else t
  let name := t.takeWhile isWord
  match t.dropWhile isWord with
  | 42 :: r => if name = [] then none else
    let num := r.takeWhile JsonMod.isDigit
    let r := r.dropWhile JsonMod.isDigit
    if num = [] then if r = [] then some (name, none) else none
    else if r = [] ∨ r = [42] then some (name, some num) else none
  | _ => none

/-- What a call of the parser on `t` gives, as an object `AddressList`. -/
def parsed (t : PStr) : JM St V V := fun s => match (addresses (2 * t.length + 2) (20 * t.length + 6) t).1 with
  | .ok l => (.ok (.cons (.glob "AddressList") l), s)
  | .error e => (.error e, s)

/-- The pairs that the generator yields. -/
def yields (W : XWorld St V) (F : Nat) (t : V) : JM St V V := fun s =>
  match iterEscP F { W with prim := fun n l => match n, l with
      | "yield", [p] => fun s => (.ok .none, { s with log := p :: s.log })
      | _, _ => W.prim n l } t { tape := [] } with
  | (.ok _, s') => (.ok (.list (.chain s'.log.reverse)), s)
  | (.error e, _) => (.error e, s)

/-- A call of a function of the module: only its result is left. -/
def kept (m : JM St V V) : JM St V V := fun s => ((m { tape := [] }).1, s)

def utCall (F : Nat) (below : XWorld St V) (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .glob "enumerate", [.str t] => pure (.list (.chain (t.zipIdx.map fun p => .tup (.chain [.int p.2, .str [p.1]]))))
  | .glob "str", [.str t] => pure (.str t)
  | .glob "specialsre.search", [.str t] => pure (if t.any specialT.contains then .bool true else .none)
  | .glob "escapesre.sub", [_, .str t] => pure (.str (escT2 t))
  | .glob "_AddressList", [.str t] => parsed t
  | .glob "_iter_escaped_chars", [t] => yields below F t
  | .glob "_strip_quoted_realnames", [t] => kept (stripP F below t)
  | .glob "_check_parenthesis", [t] => kept (checkParenP F below t)
  | .glob "_pre_parse_validation", [l] => kept (preP F below l)
  | .glob "_post_parse_validation", [l] => kept (postP F below l)
  | .glob "unquote", [t] => kept (unquP below t)
  | .glob "quote", [t] => kept (quoteStrP emR0 t)
  | .glob "decode_rfc2231", [t] => kept (dec2231P below t)
  | .glob "urllib.parse.unquote(encoding=)", [.str t, _] => pure (.str (hexPair t))
  | .glob "rfc2231_continuation.match", [.str t] => pure (match contMatch t with
    | some (n, k) => .cons (.glob "match") (.chain [.str n, match k with | some k => .str k | none => .none])
    | none => .none)
  | _, _ => emBuiltin f args

/-- The functions of the module may call each other to the depth `n`. -/
def utQ (F : Nat) : Nat → XWorld St V
  | 0 => ut { emR0 with call := fun _ _ => outside }
  | n + 1 =>
    let W := ut { emR0 with
      call := utCall F (utQ F n)
      getattr := fun o k => match o, k with
        | .cons (.glob "AddressList") l, "addresslist" => pure l
        | _, _ => emR0.getattr o k }
    { W with op := fun o l => match o, l with
        | .meth "group", [.cons (.glob "match") l, _, _] => pure (.tup l)
        | _, _ => W.op o l }

end PyLean.TextLibs.Em
