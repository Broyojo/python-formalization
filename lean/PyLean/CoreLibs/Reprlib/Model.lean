import PyLean.CoreLibs.CBisect.Spec

/-!
Lib/reprlib.py, CPython 3.15.2. An object of the world is an identity; its length, iteration, items, truth, `repr`, sorting and the methods
of a `Repr` instance are operations that may change the state, raise and call back. The limits, `fillvalue` and `indent` of the instance are
read from the state wherever the source reads them. Text is a list of code points.
-/

namespace PyLean.CoreLibs.Reprlib

open PyLean PyLean.CoreLibs.CBisect
open PyLean.CoreLibs.Functools.Eff (EM Then raise bind_run pure_run raise_run)

abbrev Str := List Nat
def str (s : String) : Str := s.toList.map Char.toNat

inductive Lim where
  | level | tuple | list | array | dict | set | frozenset | deque | string | long | other
  deriving DecidableEq

/-- `self.indent`; `other` is an object that makes `',\n' + n * indent` a TypeError, with the text of its type. -/
inductive Indent where
  | none | int (n : Int) | str (s : Str) | other (type : Str)
  deriving DecidableEq

structure World (σ O It M : Type) where
  lim : Lim → σ → Int
  fill : σ → Str
  indent : σ → Indent
  /-- `self.repr1(x, level)`. -/
  repr1 : O → Int → EM σ Str
  /-- `type(x).__name__`. -/
  typeName : O → σ → Str
  /-- `getattr(type(x), '__module__', None)`, if it is a str. -/
  module : O → σ → Option Str
  /-- `getattr(self, name, None)`, if it is true. -/
  method : Str → EM σ (Option M)
  call : M → O → Int → EM σ Str
  /-- `self.repr_instance(x, level)`. -/
  inst : O → Int → EM σ Str
  len : O → EM σ Int
  iter : O → EM σ It
  /-- `none` is StopIteration. -/
  next : It → EM σ (Option O)
  getitem : O → O → EM σ O
  truth : O → EM σ Bool
  typecode : O → EM σ Str
  sorted : O → EM σ O
  list : O → EM σ O
  /-- `builtins.repr(x)`. -/
  repr : O → EM σ Str
  /-- `x.__class__.__name__`. -/
  className : O → EM σ Str
  id : O → Nat
  /-- `isinstance(e, Exception)`. -/
  isExc : PyExc → Bool
  /-- `builtins.repr` of a str. -/
  reprStr : Str → Str
  /-- `int(math.log10(n))`. -/
  log10 : Nat → Int
  /-- `sys.get_int_max_str_digits()`. -/
  maxDigits : σ → Nat

section
variable {σ : Type}
def get {α : Type} (f : σ → α) : EM σ α := fun s => (.ok (f s), s)
theorem get_run {α : Type} (f : σ → α) (s : σ) : get f s = (.ok (f s), s) := rfl
end

/-- `s[:n]`. -/
def upto (s : Str) (n : Int) : Str := s.take (if n < 0 then s.length + n else n).toNat
/-- `s[n:]`. -/
def since (s : Str) (n : Int) : Str := s.drop (if n < 0 then s.length + n else n).toNat
/-- `sep.join(l)`. -/
def join (sep : Str) : List Str → Str
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ sep ++ join sep (b :: l)

def hex (n : Nat) : Str := (Nat.toDigits 16 n).map Char.toNat
def dec (n : Int) : Str := str (toString n)

/-- `max(0, (m-3)//2)`. -/
def leftPart (m : Int) : Int := max 0 ((m - 3) / 2)
/-- `max(0, m-3-i)`. -/
def rightPart (m : Int) : Int := max 0 (m - 3 - leftPart m)
/-- `s[:i] + self.fillvalue + s[len(s)-j:]`. -/
def cut (s fill : Str) (m : Int) : Str := upto s (leftPart m) ++ fill ++ since s (s.length - rightPart m)

section
variable {σ O It M : Type} (W : World σ O It M)

def isSpace (c : Nat) : Bool :=
  (9 ≤ c && c ≤ 13) || (28 ≤ c && c ≤ 32) || c = 133 || c = 160 || c = 5760 || (8192 ≤ c && c ≤ 8202) || c = 8232 || c = 8233 || c = 8239 ||
  c = 8287 || c = 12288
/-- `s.split()`; `cur` is the current word, reversed. -/
def split : Str → Str → List Str
  | cur, [] => if cur = [] then [] else [cur.reverse]
  | cur, c :: l => if isSpace c then (if cur = [] then split [] l else cur.reverse :: split [] l) else split (c :: cur) l
termination_by structural _ l => l

/-- `Repr._lookup`, :39-49. -/
def lookup : List (Str × Str) := [("tuple", "builtins"), ("list", "builtins"), ("array", "array"), ("set", "builtins"), ("frozenset", "builtins"),
  ("deque", "collections"), ("dict", "builtins"), ("str", "builtins"), ("int", "builtins")].map fun p => (str p.1, str p.2)

/-- `Repr.repr`, :70-71. -/
def reprM (x : O) : EM σ Str := do let l ← get (W.lim .level); W.repr1 x l

/-- `Repr.repr1`, :73-91. -/
def repr1M (x : O) (level : Int) : EM σ Str := do
  let t ← get (W.typeName x)
  let t := if 32 ∈ t then join (str "_") (split [] t) else t
  match ← W.method (str "repr_" ++ t) with
  | some m =>
    match lookup.lookup t with
    | none => W.call m x level
    | some want =>
      let mod ← get (W.module x)
      if mod = some want then W.call m x level else W.inst x level
  | none => W.inst x level

def indentErr (n : Int) : PyExc := .valueError ("Repr.indent cannot be negative int (was " ++ toString n ++ ")")
def ofStr (s : Str) : String := String.ofList (s.map Char.ofNat)
def indentTypeErr (t : Str) : PyExc := .typeError ("Repr.indent must be a str, int or None, not " ++ ofStr t)

/-- The end of `_join`, :103-111, for an indent that is a str. -/
def joinWith (ind : Str) (pieces : List Str) (level maxlevel : Int) : Str :=
  let sep := str ",\n" ++ (List.replicate (maxlevel - level + 1).toNat ind).flatten
  let s := join sep ([[]] ++ pieces ++ [[]])
  if ind = [] then s.drop 1 else (upto s (-(ind.length : Int))).drop 1

/-- `Repr._join`, :93-111. -/
def joinM (pieces : List Str) (level : Int) : EM σ Str := do
  let ind ← get W.indent
  match ind with
  | .none => pure (join (str ", ") pieces)
  | ind =>
    if pieces = [] then pure [] else do
      let maxlevel ← get (W.lim .level)
      match ind with
      | .int n => if n < 0 then raise (indentErr n) else pure (joinWith (List.replicate n.toNat 32) pieces level maxlevel)
      | .str t => pure (joinWith t pieces level maxlevel)
      | .other t => raise (indentTypeErr t)
      | .none => pure []

def stopErr : PyExc := .valueError "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize."
def indicesErr : PyExc := .valueError "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize."
/-- `islice(x, n)`, Modules/itertoolsmodule.c:1607-1659. -/
def islice (x : O) (n : Int) : EM σ It :=
  if n = -1 ∨ n > 2 ^ 63 - 1 ∨ n < -2 ^ 63 then raise stopErr else if n < 0 then raise indicesErr else W.iter x

/-- A loop over what is left of the slice, `n` items at most. -/
def each (body : O → EM σ Str) (it : It) : Nat → EM σ (List Str)
  | 0 => pure []
  | n + 1 => do
    match ← W.next it with
    | none => pure []
    | some x => do
      let p ← body x
      let l ← each body it n
      pure (p :: l)

/-- `Repr._repr_iterable`, :113-126. -/
def iterableM (x : O) (level : Int) (left right : Str) (maxiter : Int) (trail : Str) : EM σ Str := do
  let n ← W.len x
  if level ≤ 0 ∧ n ≠ 0 then do
    let f ← get W.fill
    pure (left ++ f ++ right)
  else do
    let it ← islice W x maxiter
    let pieces ← each W (fun e => W.repr1 e (level - 1)) it maxiter.toNat
    let f ← get W.fill
    let pieces := if n > maxiter then pieces ++ [f] else pieces
    let s ← joinM W pieces level
    let ind ← get W.indent
    let right := if n = 1 ∧ trail ≠ [] ∧ ind = .none then trail ++ right else right
    pure (left ++ s ++ right)

/-- `_possibly_sorted`, :220-227. -/
def possiblySorted (x : O) : EM σ O := fun s =>
  match W.sorted x s with
  | (.error e, s) => if W.isExc e then W.list x s else (.error e, s)
  | r => r

/-- :128-129. -/
def tupleM (x : O) (level : Int) : EM σ Str := do let m ← get (W.lim .tuple); iterableM W x level (str "(") (str ")") m (str ",")
/-- :131-132. -/
def listM (x : O) (level : Int) : EM σ Str := do let m ← get (W.lim .list); iterableM W x level (str "[") (str "]") m []
/-- :134-138. -/
def arrayM (x : O) (level : Int) : EM σ Str := do
  if ← W.truth x then do
    let c ← W.typecode x
    let m ← get (W.lim .array)
    iterableM W x level (str "array('" ++ c ++ str "', [") (str "])") m []
  else do
    let c ← W.typecode x
    pure (str "array('" ++ c ++ str "')")
/-- :140-144. -/
def setM (x : O) (level : Int) : EM σ Str := do
  if ← W.truth x then do
    let x ← possiblySorted W x
    let m ← get (W.lim .set)
    iterableM W x level (str "{") (str "}") m []
  else pure (str "set()")
/-- :146-151. -/
def frozensetM (x : O) (level : Int) : EM σ Str := do
  if ← W.truth x then do
    let x ← possiblySorted W x
    let m ← get (W.lim .frozenset)
    iterableM W x level (str "frozenset({") (str "})") m []
  else pure (str "frozenset()")
/-- :153-154. -/
def dequeM (x : O) (level : Int) : EM σ Str := do let m ← get (W.lim .deque); iterableM W x level (str "deque([") (str "])") m []

/-- One item of a dict, :164-167. -/
def pair (x : O) (level : Int) (key : O) : EM σ Str := do
  let k ← W.repr1 key (level - 1)
  let v ← W.getitem x key
  let v ← W.repr1 v (level - 1)
  pure (k ++ str ": " ++ v)

/-- `Repr.repr_dict`, :156-172. -/
def dictM (x : O) (level : Int) : EM σ Str := do
  let n ← W.len x
  if n = 0 then pure (str "{}")
  else if level ≤ 0 then do
    let f ← get W.fill
    pure (str "{" ++ f ++ str "}")
  else do
    let keys ← possiblySorted W x
    let m ← get (W.lim .dict)
    let it ← islice W keys m
    let pieces ← each W (pair W x level) it m.toNat
    let m ← get (W.lim .dict)
    let f ← get W.fill
    let s ← joinM W (if n > m then pieces ++ [f] else pieces) level
    pure (str "{" ++ s ++ str "}")

/-- `Repr.repr_str`, :174-181, of an exact str. -/
def strM (x : Str) (_level : Int) : EM σ Str := do
  let m ← get (W.lim .string)
  let s := W.reprStr (upto x m)
  if s.length > m then do
    let s := W.reprStr (upto x (leftPart m) ++ since x (x.length - rightPart m))
    let f ← get W.fill
    pure (cut s f m)
  else pure s

/-- `Repr.repr_int`, :183-204, of an exact int whose `id` is `ident`. `builtins.repr` is a ValueError for more digits than the limit. -/
def intM (x : Int) (ident : Nat) (_level : Int) : EM σ Str := do
  let max ← get W.maxDigits
  if max ≠ 0 ∧ (dec x.natAbs).length > max then
    pure (str "<int instance with roughly " ++ dec (1 + W.log10 x.natAbs) ++ str " digits (limit at " ++ dec max ++ str ") at 0x" ++ hex ident ++ str ">")
  else do
    let m ← get (W.lim .long)
    let f ← get W.fill
    pure (if (dec x).length > m then cut (dec x) f m else dec x)

/-- `Repr.repr_instance`, :206-217. -/
def instanceM (x : O) (_level : Int) : EM σ Str := fun s =>
  match W.repr x s with
  | (.error e, s) => if W.isExc e then (do
      let c ← W.className x
      pure (str "<" ++ c ++ str " instance at 0x" ++ hex (W.id x) ++ str ">") : EM σ Str) s
    else (.error e, s)
  | (.ok t, s) => (do
      let m ← get (W.lim .other)
      let f ← get W.fill
      pure (if t.length > m then cut t f m else t) : EM σ Str) s

end

/-! ### `Repr.__init__` -/

/-- A default value. -/
inductive Lit where | int (n : Int) | str (s : String) | none
  deriving DecidableEq

/-- `Repr.__init__`, :51-68: `kwargs` is the keyword arguments, `set name value` is `self.<name> = value`. -/
def init {σ V : Type} (lit : Lit → V) (set : String → V → EM σ Unit) (kwargs : String → Option V) : EM σ Unit :=
  let arg (name : String) (d : Lit) : V := (kwargs name).getD (lit d)
  do
    set "maxlevel" (arg "maxlevel" (.int 6))
    set "maxtuple" (arg "maxtuple" (.int 6))
    set "maxlist" (arg "maxlist" (.int 6))
    set "maxarray" (arg "maxarray" (.int 5))
    set "maxdict" (arg "maxdict" (.int 4))
    set "maxset" (arg "maxset" (.int 6))
    set "maxfrozenset" (arg "maxfrozenset" (.int 6))
    set "maxdeque" (arg "maxdeque" (.int 6))
    set "maxstring" (arg "maxstring" (.int 30))
    set "maxlong" (arg "maxlong" (.int 40))
    set "maxother" (arg "maxother" (.int 30))
    set "fillvalue" (arg "fillvalue" (.str "..."))
    set "indent" (arg "indent" .none)

/-! ### `recursive_repr` -/

/-- `repr_running` of one decorated function: the pairs of an object's id and a thread. -/
abbrev Keys := List (Nat × Nat)

section
variable {σ O V α : Type}

/-- `wrapper`, :13-23. The user function may do anything to the state; it can reach the keys only through `wrapper`, which this does not use. -/
def wrapper (ident : σ → Nat) (id : O → Nat) (fill : α) (user : O → EM (σ × Keys) α) (self : O) : EM (σ × Keys) α := fun s =>
  let key := (id self, ident s.1)
  if key ∈ s.2 then (.ok fill, s)
  else
    match user self (s.1, key :: s.2) with
    | (r, s) => (r, s.1, s.2.filter (· ≠ key))

/-- What `decorating_function` does to the wrapper, :25-32: `attr name d` is `getattr(user_function, name[, d])`, `set` sets an attribute of
the wrapper; `none`, `empty` and `user` are None, `()` and the user function. -/
def decorate (attr : String → Option V → EM σ V) (set : String → V → EM σ Unit) (none empty user : V) : EM σ Unit := do
  let v ← attr "__module__" Option.none; set "__module__" v
  let v ← attr "__doc__" Option.none; set "__doc__" v
  let v ← attr "__name__" Option.none; set "__name__" v
  let v ← attr "__qualname__" Option.none; set "__qualname__" v
  let v ← attr "__annotate__" (some none); set "__annotate__" v
  let v ← attr "__type_params__" (some empty); set "__type_params__" v
  set "__wrapped__" user
end

end PyLean.CoreLibs.Reprlib
