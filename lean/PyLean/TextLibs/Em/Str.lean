import PyLean.TextLibs.EmailBase
import PyLean.TextLibs.BinasciiC
import PyLean.TextLibs.Ck.Tape

/-!
The methods of `str` and `bytes` and the builtins that the email modules use, on built-in values, and two worlds: in `em` the functions of
the modules and the builtins are scripted calls and the methods of a `str` are the real ones; `emR` has the real builtins too.
-/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)
open PyLean.UnicodeObj (isSpace isLinebreak)

/-- `t.splitlines()` -/
def linesT : PStr → List PStr
  | [] => []
  | 13 :: 10 :: t => [] :: linesT t
  | c :: t => if isLinebreak c then [] :: linesT t else match linesT t with
    | [] => [[c]]
    | l :: r => (c :: l) :: r

/-- `t.split(c)` for one character. -/
def splitCh (c : Nat) : PStr → List PStr
  | [] => [[]]
  | x :: t => if x = c then [] :: splitCh c t else match splitCh c t with
    | [] => [[x]]
    | l :: r => (x :: l) :: r

/-- `t.split(c, n)` -/
def splitN (c : Nat) : Nat → PStr → List PStr
  | _, [] => [[]]
  | 0, t => [t]
  | n + 1, x :: t => if x = c then [] :: splitN c n t else match splitN c (n + 1) t with
    | [] => [[x]]
    | l :: r => (x :: l) :: r

/-- `t.split()` -/
def wordsT : PStr → List PStr
  | [] => []
  | x :: t => if isSpace x then wordsT t else
    match t with
    | [] => [[x]]
    | y :: _ => if isSpace y then [x] :: wordsT t else match wordsT t with
      | [] => [[x]]
      | l :: r => (x :: l) :: r

/-- `t.replace(old, new)` for an `old` that is not empty; `n` is at least the length of `t`. -/
def replT (old new : PStr) : Nat → PStr → PStr
  | 0, t => t
  | _, [] => []
  | n + 1, c :: t => if old.isPrefixOf (c :: t) then new ++ replT old new n ((c :: t).drop old.length) else c :: replT old new n t

/-- `t.find(p)` -/
def findT (p : PStr) : PStr → Option Nat
  | [] => if p = [] then some 0 else none
  | c :: t => if p.isPrefixOf (c :: t) then some 0 else (findT p t).map (· + 1)

def hexD (c : Nat) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 65 ≤ c ∧ c ≤ 70 then some (c - 55) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87) else none

/-- `'=%02X' % c` for a byte `c`. -/
def hexUp (d : Nat) : Nat := if d < 10 then 48 + d else 55 + d
def escT (c : Nat) : PStr := [61, hexUp (c / 16), hexUp (c % 16)]

/-- The characters that stand for themselves in a header, and in a body. -/
def headSafe (c : Nat) : Bool := (cs "-!*+/").contains c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57)
def bodySafe (c : Nat) : Bool := c == 9 || (32 ≤ c && c ≤ 60) || (62 ≤ c && c ≤ 126)

/-- The entries of `_QUOPRI_HEADER_MAP`, `_QUOPRI_BODY_MAP` and `_QUOPRI_BODY_ENCODE_MAP`, :55-69, :148-150. -/
def headCh (c : Nat) : PStr := if headSafe c then [c] else if c = 32 then [95] else escT c
def bodyCh (c : Nat) : PStr := if bodySafe c then [c] else escT c
def encCh (c : Nat) : PStr := if c = 13 ∨ c = 10 then [c] else bodyCh c

def tableOf : String → Option (Nat → PStr)
  | "_QUOPRI_HEADER_MAP" => some headCh
  | "_QUOPRI_BODY_MAP" => some bodyCh
  | "_QUOPRI_MAP" => some escT
  | "_QUOPRI_BODY_ENCODE_MAP" => some encCh
  | _ => none

/-- `t.translate(table)` for a list of 256 texts: a character from 256 on stands for itself. -/
def transT (f : Nat → PStr) (t : PStr) : PStr := t.flatMap fun c => if c < 256 then f c else [c]

/-- `t.encode('raw-unicode-escape')` -/
def hexLow (n w : Nat) : PStr := (List.range w).reverse.map fun i => let d := n / 16 ^ i % 16; if d < 10 then 48 + d else 87 + d
def rawEsc (t : PStr) : PStr := t.flatMap fun c => if c < 256 then [c] else if c < 65536 then [92, 117] ++ hexLow c 4 else [92, 85] ++ hexLow c 8

/-- `int(t)` for a `str` without white space around it, with the limit of 4300 digits. -/
def intT (t : PStr) : Option Int :=
  let u := t.map fun c => if c < 128 then c else if PyLean.UnicodeObj.isDecimalDigit c then 48 + (PyLean.UnicodeObj.toDecimalDigit c).toNat else 63
  let (neg, d) : Bool × PStr := match u with
    | 45 :: d => (true, d)
    | 43 :: d => (false, d)
    | d => (false, d)
  let parts := splitCh 95 d
  if parts.all (fun p => p ≠ [] && p.all JsonMod.isDigit) && (parts.flatten.length ≤ 4300) then
    let n : Int := (parts.flatten.foldl (fun n c => 10 * n + (c - 48)) 0 : Nat)
    some (if neg then -n else n)
  else none

def strV (l : List PStr) : V := .list (.chain (l.map .str))

/-- A method of a `str`; none: a call that no test makes. -/
def strMeth (name : String) (t : PStr) (args : List V) : Option V :=
  match name, args with
  | "lstrip", [] => some (.str (Email.lstrip t))
  | "rstrip", [] => some (.str (Email.rstrip t))
  | "strip", [] => some (.str (Email.strip t))
  | "splitlines", [] => some (strV (linesT t))
  | "split", [] => some (strV (wordsT t))
  | "split", [.str [c]] => some (strV (splitCh c t))
  | "split", [.str [c], .int 2] => some (strV (splitN c 2 t))
  | "replace", [.str old, .str new] => if old = [] then none else some (.str (replT old new t.length t))
  | "find", [.str p] => some (.int (match findT p t with | some i => i | none => -1))
  | "rfind", [.str [c]] => some (.int (Path.rfind c t))
  | "startswith", [.str p] => some (.bool (p.isPrefixOf t))
  | "endswith", [.str p] => some (.bool (p.isSuffixOf t))
  | "lower", [] => some (.str (Email.lower t))
  | "upper", [] => some (.str (PyLean.UnicodeObj.doUpper t).res)
  | "isdigit", [] => some (.bool (Email.isdigitStr t))
  | "count", [.str [c]] => some (.int (t.countP (· == c)))
  | "translate", [.glob m] => (tableOf m).map fun f => .str (transT f t)
  | "encode", [.str u] => if u = cs "raw-unicode-escape" then some (.bytes (rawEsc t)) else if u = cs "ascii" ∧ t.all (· < 128) then some (.bytes t) else none
  | "join", [.list l] => some (.str (joinT t (l.items.map fun v => match v with | .str u => u | _ => [])))
  | _, _ => none

/-- `sep.join(l)` for a list: the first item that is no `str` is a `TypeError`. -/
def badItem : Nat → List V → Option (Nat × V)
  | _, [] => none
  | k, .str _ :: l => badItem (k + 1) l
  | k, v :: _ => some (k, v)

def emOp (o : Op) (l : List V) : JM St V V :=
  match o, l with
  | .meth "join", [.str sep, .list l] => match badItem 0 l.items with
    | some (k, v) => typeErr s!"sequence item {k}: expected str instance, {v.typeName} found"
    | none => pure (.str (joinT sep (l.items.map fun v => match v with | .str u => u | _ => [])))
  | .meth m, .str t :: args => match strMeth m t args with
    | some v => pure v
    | none => outside
  | .meth "decode", [.bytes t, .str _] => pure (.str t)
  | .item, [.glob m, i] => match tableOf m with
    | some f => tapeItem (.list (.chain ((List.range 256).map fun c => .str (f c)))) i
    | none => outside
  | .contains, [.str t, .str p] => pure (.bool (findT p t).isSome)
  | .contains, [.str _, v] => if v.isExt then typeErr s!"'in <string>' requires string as left operand, not {v.typeName}" else typeErr s!"'in <string>' requires string as left operand, not {v.typeName}"
  | .contains, [.list l, v] => pure (.bool (l.items.contains v))
  | _, _ => ck.op o l

def emPrim (name : String) (l : List V) : JM St V V :=
  match name, l with
  | ">=", [a, b] => tpCmp "ge" "le" ">=" a b fun i j => i ≥ j
  | "neg", [a] => match a.asInt with
    | some i => pure (.int (-i))
    | none => if a.isExt then step "neg" [a] else typeErr s!"bad operand type for unary -: '{a.typeName}'"
  | "*", [a, b] => match a.asInt, b.asInt with
    | some i, some j => pure (.int (i * j))
    | _, _ => if a.isExt then step "mul" [a, b] else outside
  | "//", [a, b] => match a.asInt, b.asInt with
    | some i, some j => pure (.int (i.fdiv j))
    | _, _ => if a.isExt then step "floordiv" [a, b] else outside
  | "mod", [a, b] => match a.asInt, b.asInt with
    | some i, some j => pure (.int (i.fmod j))
    | _, _ => if a.isExt then step "mod" [a, b] else outside
  | _, _ => ckPrim name l

/-- Every function is a scripted call. -/
def em : XWorld St V := { ck with op := emOp, prim := emPrim, call := tapeCall }

def chrV (i : Int) : JM St V V := if 0 ≤ i ∧ i < 1114112 then pure (.str [i.toNat]) else raise (.py (.valueError "chr() arg not in range(0x110000)"))
theorem chrV_ok (n : Nat) (h : n < 1114112) (s : St) : chrV n s = (.ok (.str [n]), s) := by
  unfold chrV; rw [if_pos (by omega)]; rfl

/-- The builtins; the function called `""` is one that no test calls. -/
def emBuiltin (f : V) (args : List V) : JM St V V :=
  match f, args with
  | .glob "chr", [.int i] => chrV i
  | .glob "ord", [.str [c]] => pure (.int c)
  | .glob "len", [.str t] | .glob "len", [.bytes t] => pure (.int t.length)
  | .glob "len", [.list t] | .glob "len", [.tup t] => pure (.int t.items.length)
  | .glob "int", [.int i] => pure (.int i)
  | .glob "int", [.str t] => match intT t with
    | some i => pure (.int i)
    | none => raise (.py (.valueError "invalid literal for int() with base 10"))
  | .glob "int", [.str [a, b], .int 16] => match hexD a, hexD b with
    | some x, some y => pure (.int (16 * x + y : Nat))
    | _, _ => outside
  | .glob "divmod", [.int a, .int 3] => pure (.tup (.chain [.int (a.fdiv 3), .int (a.fmod 3)]))
  | .glob "bytes", [] => pure (.bytes [])
  | .glob "b64encode", [.bytes d] => pure (.bytes (Binascii.b2a64Core Binascii.b64Alpha d true 0 false))
  | .glob "b2a_base64", [.bytes d, .tup (.cons (.str n) (.cons w .nil))] =>
    match if n = cs "newline" then Binascii.b2aB64 (.bytes d) true 0 false none else Binascii.b2aB64 (.bytes d) true (w.asInt.getD 0) true none with
    | .ok r => pure (.bytes r)
    | .error e => raise (.py e)
  | .glob "a2b_base64", [.bytes d] => match Binascii.a2bB64 (.bytes d) none true .absent none false with
    | .ok r => pure (.bytes r)
    | .error e => raise (.py e)
  | _, _ => outside

def emR0 : XWorld St V := { em with call := emBuiltin }

end PyLean.TextLibs.Em
