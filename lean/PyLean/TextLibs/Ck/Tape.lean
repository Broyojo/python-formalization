import PyLean.TextLibs.Gp.Tape
import PyLean.TextLibs.Ck.Cookie
import PyLean.TextLibs.Ck.Text

/-!
The scripted world for the bodies of Lib/http/cookies.py: that of Gp/Tape.lean with formats, dicts made by the module, `str.lower`, `str.join`
and the constants of the module. The functions of the module and of `dict` are scripted calls.
-/

namespace PyLean.TextLibs.Ck

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp
open PyLean.JsonMod.DecObj (JM Exn Out raise lift)

def padL (w c : Nat) (t : PStr) : PStr := List.replicate (w - t.length) c ++ t

/-- `fmt % args` for `%s`, `%r`, `%d`, with a width; the arguments are converted from left to right. -/
def pctGo : Nat → PStr → List V → PStr → JM St V PStr
  | 0, _, _, _ => raise .fuel
  | n + 1, 37 :: 115 :: f, a :: l, r => do let t ← tapeText 4300 a; pctGo n f l (r ++ t)
  | n + 1, 37 :: 114 :: f, a :: l, r => do
    match ← tpRepr a with
    | .str t => pctGo n f l (r ++ t)
    | _ => raise .fuel
  | n + 1, 37 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctGo n f l (r ++ t)
  | n + 1, 37 :: 48 :: 50 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctGo n f l (r ++ padL 2 48 t)
  | n + 1, 37 :: 51 :: 115 :: f, a :: l, r => do let t ← tapeText 4300 a; pctGo n f l (r ++ padL 3 32 t)
  | n + 1, 37 :: 52 :: 100 :: f, a :: l, r => do let t ← tapeDecimal 4300 0 a; pctGo n f l (r ++ padL 4 32 t)
  | n + 1, c :: f, l, r => pctGo n f l (r ++ [c])
  | _, [], _, r => pure r

/-- A dict of the module is `it k`: its keys and values in turn are the entry `k` of the state. -/
def dictSet : List V → V → V → List V
  | k :: v :: l, key, val => if k = key then k :: val :: l else k :: v :: dictSet l key val
  | _, key, val => [key, val]

def dictOf (l : List V) : List V → List V
  | k :: v :: r => dictOf (dictSet l k v) r
  | _ => l

/-- The value of a dict at the time of a call. -/
def snap (s : St) : V → V
  | .it k => .cons (.glob "dict") (.chain (s.its.getD k []))
  | v => v

def unhashable (v : V) : JM St V V := typeErr s!"cannot use '{v.typeName}' as a dict key (unhashable type: '{v.typeName}')"

def ckPrim (name : String) (l : List V) : JM St V V :=
  match name, l with
  | "%", [.str f, .tup t] => do return .str (← pctGo (f.length + 1) f t.items [])
  | "str", [a] => .str <$> tapeText 4300 a
  | "{}", l => newIter (dictOf [] l)
  | "setitem", [.it n, k, v] => if k.isExt then unhashable k else fun s => (.ok .none, { s with its := s.its.set n (dictSet (s.its.getD n []) k v) })
  | "setitem", [o, k, v] => if o.isExt then step "setitem" [o, k, v] else typeErr s!"'{o.typeName}' object does not support item assignment"
  | "<=", [a, b] => tpCmp "le" "ge" "<=" a b fun i j => i ≤ j
  | _, _ => tpPrim name l

def reservedNames : List PStr := ["expires", "path", "comment", "domain", "max-age", "secure", "httponly", "version", "samesite", "partitioned"].map cs
def flagNames : List PStr := ["secure", "httponly", "partitioned"].map cs

def lowerT (t : PStr) : PStr := t.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

def depMsg : String := "{name!r} is deprecated and slated for removal in Python {remove}"

def joinT (sep : PStr) : List PStr → PStr
  | [] => []
  | [a] => a
  | a :: l => a ++ sep ++ joinT sep l

def ckOp (o : Op) (l : List V) : JM St V V :=
  match o, l with
  | .meth "lower", [.str t] => pure (.str (lowerT t))
  | .meth "join", [.str sep, .list l] => pure (.str (joinT sep (l.items.map fun v => match v with | .str t => t | _ => [])))
  | .contains, [.glob "Morsel._reserved", .str t] => pure (.bool (reservedNames.contains t))
  | .contains, [.glob "Morsel._flags", .str t] => pure (.bool (flagNames.contains t))
  | .contains, [.str t, .str p] => pure (.bool ((List.range (t.length + 1)).any fun i => p.isPrefixOf (t.drop i)))
  | .add, [.glob "warnings._DEPRECATED_MSG", .str t] => pure (.str (cs depMsg ++ t))
  | .meth m, a :: args => if a.isExt then do let f ← tpGet a m; fun s => tapeCall f (args.map (snap s)) s else scripted.op o l
  | _, _ => scripted.op o l

/-- `a, b = v` with the message of 3.15 for a bad `__iter__`. -/
def ckUnpack2 : V → JM St V (V × V)
  | v@(.ext _) => do
    let few (n : Nat) : JM St V (V × V) := raise (.py (.valueError s!"not enough values to unpack (expected 2, got {n})"))
    let i ← tpIter v
    match ← tapeNext i with
    | none => few 0
    | some a => match ← tapeNext i with
      | none => few 1
      | some b => match ← tapeNext i with
        | none => pure (a, b)
        | some _ => raise (.py (.valueError "too many values to unpack (expected 2)"))
  | v => tapeUnpack2 v

def ckUnpackSeq (n : Nat) (l : List V) : JM St V (Fin n → V) :=
  if l.length = n then pure fun i => l.getD i .none
  else if l.length < n then raise (.py (.valueError s!"not enough values to unpack (expected {n}, got {l.length})"))
  else raise (.py (.valueError s!"too many values to unpack (expected {n}, got {l.length})"))

/-- The items of an iterator, at most `m`. -/
def ckTake (i : V) : Nat → JM St V (List V)
  | 0 => pure []
  | m + 1 => do
    match ← tapeNext i with
    | none => pure []
    | some a => return a :: (← ckTake i m)

def ckUnpack (n : Nat) (o : V) : JM St V (Fin n → V) :=
  match o with
  | .tup t | .list t => ckUnpackSeq n t.items
  | .str _ => ckUnpackSeq n (seqItems o)
  | .none | .int _ | .bool _ => typeErr s!"cannot unpack non-iterable {o.typeName} object"
  | .ext _ => do
    let i ← tpIter o
    let l ← ckTake i (n + 1)
    if l.length > n then raise (.py (.valueError s!"too many values to unpack (expected {n})")) else ckUnpackSeq n l
  | _ => outside

def ck : XWorld St V := { scripted with
  op := ckOp
  prim := ckPrim
  getattr := fun o k => match o, k with
    | .glob "Morsel", "_reserved" => pure (.glob "Morsel._reserved")
    | .glob "Morsel", "_flags" => pure (.glob "Morsel._flags")
    | _, _ => tpGet o k
  call := fun f args s => tapeCall f (args.map (snap s)) s
  unpack2 := ckUnpack2
  excIs := fun c e => if c = "StopIteration" then excIsV c e else tpExcIs c e
  unpack := ckUnpack }

end PyLean.TextLibs.Ck
