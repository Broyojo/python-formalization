import PyLean.UnicodeObj.CodecsModule

/-!
Shared ground for the pure-Python codec base classes and helpers of `Lib/codecs.py` (CPython
3.15.2): `CodecInfo`, the incremental coders, `iterencode`/`iterdecode` and the charmap helpers.

These bodies are short, and almost everything they do happens in the objects they touch: `+` on
a buffer, `bool()` of a state, slicing with a `consumed` count that came back from a subclass,
iteration over a caller's iterable, hashing dictionary keys. The model computes the builtin
cases itself (`str`, `bytes`, `bytearray`, `int`, `None`, exact tuples) with CPython's messages
(measured on 3.15.2), and sends every other operand to a `Hooks` record: what a user-defined
object's `__add__`/`__radd__`, `__index__`, `__bool__`, `__str__`, `__getitem__`, `__iter__`,
`__next__`, `__hash__` and methods do. Every hook is fallible and threads the Python state `σ`,
so a hook can raise and can change what later hooks see.

Scope limits, stated once for the whole slice:
* `self` is an ordinary instance: attribute stores go to its `__dict__` and reads look there,
  then at plain class attributes. A class that overrides `__setattr__`/`__getattribute__` or
  defines a property or slot named `buffer`, `errors` or `name` is out of scope.
* Dictionary keys compare with `Hooks.keq`, taken as an equivalence that agrees with `__hash__`
  and does not raise (true of `int`, `str`, `bytes`, `None`); an `__eq__` that raises or has
  effects is out of scope. Hashing is fallible (`Hooks.hash`, builtin `bytearray`).
* `True` and `False` are `Val.obj 1 "bool"` and `Val.obj 0 "bool"` (`Val` has no `bool`).
* Tuple concatenation and every operation on a tuple subclass other than iteration go to the
  hooks.
-/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-! ## Python code over a state -/

/-- Running Python code on the state `σ`: the state afterwards and the result. The state
survives a raise: effects before the exception stay. -/
abbrev PyS (σ α : Type) : Type := σ → σ × Py α

namespace PyS
def pure' {σ α : Type} (a : α) : PyS σ α := fun s => (s, .ok a)
def raise' {σ α : Type} (e : PyExc) : PyS σ α := fun s => (s, .error e)
def bind' {σ α β : Type} (x : PyS σ α) (f : α → PyS σ β) : PyS σ β := fun s =>
  match x s with
  | (s', .ok a) => f a s'
  | (s', .error e) => (s', .error e)
end PyS

instance {σ : Type} : Monad (PyS σ) where
  pure := PyS.pure'
  bind := PyS.bind'

@[simp] theorem PyS.bind_eq {σ α β : Type} (x : PyS σ α) (f : α → PyS σ β) :
    (x >>= f) = PyS.bind' x f := rfl
@[simp] theorem PyS.pure_eq {σ α : Type} (a : α) : (pure a : PyS σ α) = PyS.pure' a := rfl

/-! ## Values -/

/-- `True` and `False`. -/
def vTrue : Val := .obj 1 "bool"
def vFalse : Val := .obj 0 "bool"

/-- An object of a user-defined class: its operations are the hooks'. A tuple subclass counts. -/
def userV : Val → Bool
  | .obj _ _ => true
  | .tuple _ _ false => true
  | _ => false

/-- What user-defined objects do. -/
structure Hooks (σ : Type) where
  /-- `a + b` when an operand is a user object or a tuple: `__add__`/`__radd__` resolution and
  its `TypeError`. -/
  add : Val → Val → PyS σ Val
  /-- `operator.index(v)` of a slice bound that is a user object: `__index__`, or the
  `TypeError` "slice indices must be integers or have an __index__ method". -/
  index : Val → PyS σ Int
  /-- `bool(v)` of a user object: `__bool__`, `__len__`, or true. -/
  truth : Val → PyS σ Bool
  /-- `str(v)` of anything but `None`, `int` and `str`. -/
  str : Val → PyS σ Str
  /-- `v[start:]` of a user object. -/
  slice : Val → Val → PyS σ Val
  /-- `v[0]` of a user object. -/
  item0 : Val → PyS σ Val
  /-- `iter(v)` of a user object: the iterator. -/
  iter : Val → PyS σ Val
  /-- Whether the class of a tuple subclass instance defines `__iter__`. -/
  ownIter : Val → Bool
  /-- Whether the type of a user object has no `__iter__` and is no sequence: unpacking it
  rewrites a `TypeError` from `iter()` (Python/ceval.c:2369-2376). -/
  noIter : Val → Bool
  /-- `next(it)` of a user iterator: `none` for `StopIteration`. -/
  next : Val → PyS σ (Option Val)
  /-- `hash(v)` of a user object or tuple, for its failure. -/
  hash : Val → PyS σ Unit
  /-- `stored == key` in a dictionary lookup (see the scope limit). -/
  keq : Val → Val → Bool
  /-- `v.name(*args)`: the attribute lookup and the call. -/
  method : Val → String → List Val → PyS σ Val
  /-- `f(*args, **kwargs)`. -/
  call : Val → List Val → List (String × Val) → PyS σ Val

variable {σ : Type}

/-- `a + b`: `BINARY_OP` with `NB_ADD`; the builtin cases are `unicode_concat`
(Objects/unicodeobject.c), `bytes_concat`/`bytearray_concat` (Objects/bytesobject.c,
bytearrayobject.c) and `long_add`, with the messages they raise. -/
def addV (H : Hooks σ) (a b : Val) : PyS σ Val :=
  if userV a || userV b then H.add a b else
  match a, b with
  | .tuple _ _ _, _ | _, .tuple _ _ _ => H.add a b
  | .str x, .str y => pure (.str (x ++ y))
  | .str _, _ => PyS.raise' (.typeError s!"can only concatenate str (not \"{b.tpName}\") to str")
  | .bytes x, .bytes y | .bytes x, .bytearray y => pure (.bytes (x ++ y))
  | .bytearray x, .bytes y | .bytearray x, .bytearray y => pure (.bytearray (x ++ y))
  | .bytes _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytes")
  | .bytearray _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytearray")
  | .int x, .int y => pure (.int (x + y))
  | _, _ => PyS.raise' (.typeError s!"unsupported operand type(s) for +: '{a.tpName}' and '{b.tpName}'")

/-- The message of a slice bound with no `__index__` (Objects/sliceobject.c, 3.15 wording). -/
def sliceIdxMsg : String := "slice indices must be integers or have an __index__ method"

/-- `_PyEval_SliceIndex` of the start bound: `None` is no bound. -/
def sliceIdx (H : Hooks σ) (v : Val) : PyS σ (Option Int) :=
  match v with
  | .none => pure none
  | .int n => pure (some n)
  | v => if userV v then do let n ← H.index v; pure (some n)
         else PyS.raise' (.typeError sliceIdxMsg)

/-- Where `seq[start:]` starts in a sequence of length `len` (`PySlice_AdjustIndices`, step 1). -/
def startOf (start : Option Int) (len : Nat) : Nat :=
  match start with
  | none => 0
  | some n => if n < 0 then (n + len).toNat else min n.toNat len

/-- `v[start:]`: `BINARY_SLICE`, then the type's `mp_subscript`. -/
def sliceFrom (H : Hooks σ) (v start : Val) : PyS σ Val :=
  match v with
  | .str s => do let i ← sliceIdx H start; pure (.str (s.drop (startOf i s.length)))
  | .bytes b => do let i ← sliceIdx H start; pure (.bytes (b.drop (startOf i b.length)))
  | .bytearray b => do let i ← sliceIdx H start; pure (.bytearray (b.drop (startOf i b.length)))
  | .none | .int _ => PyS.raise' (.typeError s!"'{v.tpName}' object is not subscriptable")
  | v => H.slice v start

/-- `v[0]`. -/
def item0 (H : Hooks σ) (v : Val) : PyS σ Val :=
  match v with
  | .str s => match s with
    | c :: _ => pure (.str [c])
    | [] => PyS.raise' (.indexError "string index out of range")
  | .bytes b => match b with
    | c :: _ => pure (.int c)
    | [] => PyS.raise' (.indexError "index out of range")
  | .bytearray b => match b with
    | c :: _ => pure (.int c)
    | [] => PyS.raise' (.indexError "bytearray index out of range")
  | .tuple _ items true => match items with
    | x :: _ => pure x
    | [] => PyS.raise' (.indexError "tuple index out of range")
  | .none | .int _ => PyS.raise' (.typeError s!"'{v.tpName}' object is not subscriptable")
  | v => H.item0 v

/-- `bool(v)` (`PyObject_IsTrue`). -/
def truthV (H : Hooks σ) (v : Val) : PyS σ Bool :=
  match v with
  | .none => pure false
  | .int n => pure (n != 0)
  | .str s | .bytes s | .bytearray s => pure !s.isEmpty
  | .tuple _ items true => pure !items.isEmpty
  | v => H.truth v

/-- `str(v)`, as `%s` takes it. -/
def strV (H : Hooks σ) (v : Val) : PyS σ Str :=
  match v with
  | .str s => pure s
  | .none => pure (lit "None")
  | .int n => pure (lit (toString n))
  | v => H.str v

/-! ## Iteration -/

/-- An iterator: over a builtin sequence (its remaining items), or a user iterator. -/
inductive Itr where
  | seq (items : List Val)
  | user (it : Val)

/-- `iter(v)` (`PyObject_GetIter`): a tuple subclass without its own `__iter__` iterates its
items. -/
def iterV (H : Hooks σ) (v : Val) : PyS σ Itr :=
  match v with
  | .str s => pure (.seq (s.map fun c => .str [c]))
  | .bytes b | .bytearray b => pure (.seq (b.map fun (c : Nat) => Val.int (Int.ofNat c)))
  | .tuple _ items true => pure (.seq items)
  | .tuple _ items false => if H.ownIter v then do let it ← H.iter v; pure (.user it)
                            else pure (.seq items)
  | .none | .int _ => PyS.raise' (.typeError s!"'{v.tpName}' object is not iterable")
  | v => do let it ← H.iter v; pure (.user it)

/-- `next(it)`, `none` at the end. -/
def nextI (H : Hooks σ) : Itr → PyS σ (Option (Val × Itr))
  | .seq [] => pure none
  | .seq (x :: xs) => pure (some (x, .seq xs))
  | .user it => do
    match ← H.next it with
    | none => pure none
    | some x => pure (some (x, .user it))

/-- All remaining items (`PySequence_Tuple`'s loop, `list(it)`); `fuel` bounds the number of
`next` calls. -/
def drainI (H : Hooks σ) : Nat → Itr → PyS σ (List Val)
  | 0, _ => PyS.raise' .modelFuel
  | fuel + 1, it => do
    match ← nextI H it with
    | none => pure []
    | some (x, it') => do let xs ← drainI H fuel it'; pure (x :: xs)

/-- `iter(v)` inside unpacking, Python/ceval.c:2368-2378: an exact `TypeError` from an object
whose type has no `__iter__` and is no sequence becomes "cannot unpack non-iterable". -/
def unpackIter (H : Hooks σ) (v : Val) : PyS σ Itr := fun s =>
  match iterV H v s with
  | (s', .error (.typeError m)) =>
    (s', .error (.typeError (if H.noIter v then s!"cannot unpack non-iterable {v.tpName} object" else m)))
  | r => r

/-- `a, b = v`: `UNPACK_SEQUENCE 2`. An exact tuple of two items is taken directly; anything else
goes through `_PyEval_UnpackIterableStackRef`, Python/ceval.c:2358-2428. -/
def unpack2 (H : Hooks σ) (v : Val) : PyS σ (Val × Val) :=
  match v with
  | .tuple _ [a, b] true => pure (a, b)
  | .tuple _ items true =>
    if items.length < 2 then
      PyS.raise' (.valueError s!"not enough values to unpack (expected 2, got {items.length})")
    else PyS.raise' (.valueError s!"too many values to unpack (expected 2, got {items.length})")
  | .none | .int _ => PyS.raise' (.typeError s!"cannot unpack non-iterable {v.tpName} object")
  | v => do
    let it ← unpackIter H v
    match ← nextI H it with
    | none => PyS.raise' (.valueError "not enough values to unpack (expected 2, got 0)")
    | some (a, it) =>
      match ← nextI H it with
      | none => PyS.raise' (.valueError "not enough values to unpack (expected 2, got 1)")
      | some (b, it) =>
        match ← nextI H it with
        | none => pure (a, b)
        | some _ => PyS.raise' (.valueError "too many values to unpack (expected 2)")

/-! ## Dictionaries -/

/-- A `dict`: its items in insertion order. -/
abbrev PDict := List (Val × Val)

/-- `dict_unhashable_type`, Objects/dictobject.c:2442-2460: an exact `TypeError` from hashing is
replaced by "cannot use '%T' as a dict key (%S)"; any other exception passes. -/
def dictKeyErr (key : Val) : PyExc → PyExc
  | .typeError m => .typeError s!"cannot use '{key.tpName}' as a dict key ({m})"
  | e => e

/-- `_PyObject_HashFast(key)` as a dictionary calls it, with `dict_unhashable_type`. -/
def hashKey (H : Hooks σ) (key : Val) : PyS σ Unit :=
  match key with
  | .none | .int _ | .str _ | .bytes _ => pure ()
  | .bytearray _ => PyS.raise' (dictKeyErr key (.typeError "unhashable type: 'bytearray'"))
  | key => fun s => match H.hash key s with
    | (s', .ok ()) => (s', .ok ())
    | (s', .error e) => (s', .error (dictKeyErr key e))

/-- `key in d` (`dict_contains`, Objects/dictobject.c:5234-5244, via `PyDict_Contains`). -/
def dictContains (H : Hooks σ) (d : PDict) (key : Val) : PyS σ Bool := do
  hashKey H key
  pure (d.any fun e => H.keq e.1 key)

/-- `d[key] = value` (`PyDict_SetItem`): an equal stored key keeps its place and its identity and
takes the new value; otherwise the pair goes at the end. -/
def dictSetItem (H : Hooks σ) (d : PDict) (key value : Val) : PyS σ PDict := do
  hashKey H key
  pure (if d.any (fun e => H.keq e.1 key) then
          d.map fun e => if H.keq e.1 key then (e.1, value) else e
        else d ++ [(key, value)])

/-! ## Instances -/

/-- An instance's `__dict__`, in insertion order. -/
abbrev Dict := List (String × Val)

/-- The state of a method on `self`: its `__dict__` and the rest of the world. -/
abbrev St (σ : Type) := Dict × σ

/-- What `self`'s class contributes: its name and its plain class attributes. -/
structure Inst where
  tp : String
  clsAttr : String → Option Val

/-- The `AttributeError` of a missing attribute (`PyObject_GenericGetAttr`). -/
def attrMissing (tp name : String) : PyExc :=
  .named "AttributeError" s!"'{tp}' object has no attribute '{name}'"

/-- `self.name`. -/
def getA (I : Inst) (name : String) : PyS (St σ) Val := fun s =>
  match s.1.lookup name with
  | some v => (s, .ok v)
  | none =>
    match I.clsAttr name with
    | some v => (s, .ok v)
    | none => (s, .error (attrMissing I.tp name))

/-- `self.name = v`. -/
def setA (name : String) (v : Val) : PyS (St σ) Unit := fun s => ((Codecs.dictSet s.1 name v, s.2), .ok ())

/-- A hook on the world, run with `self`'s dictionary around it. -/
def lift {α : Type} (x : PyS σ α) : PyS (St σ) α := fun s =>
  let (w, r) := x s.2
  ((s.1, w), r)

end PyLean.UnicodeObj.CodecsPy
