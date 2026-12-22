import PyLean.UnicodeObj.SrApi

/-!
`str.maketrans`: `unicode_maketrans_impl` (Objects/unicodeobject.c:13198-13277) and
`unicode_maketrans_from_dict` (:13134-13171), CPython 3.15.2, over any type `α` of dict values.

The result is the new dict as its entries in insertion order: each key is the key object
(`PyLong_FromLong` of a code point, an exact `int`, or a key of `x` itself, whose type is kept),
with its hash and value. `PyDict_SetItem` (Objects/dictobject.c) computes `hash(key)` first, which
for an `int` subclass may be a Python `__hash__` that raises; then the entry whose hash is equal and
whose key is equal gets the new value and keeps its key; otherwise the entry is appended.

Scope: an `int` subclass key that overrides `__eq__` is out of scope (key equality is the value of
the ints); a `__hash__` that mutates `x` while it is being iterated is out of scope (the items are
a snapshot); memory exhaustion is not modelled. The clinic wrapper (Objects/clinic/
unicodeobject.c.h:1567-1600) has converted `y` and `z` to `str` before the body runs.
-/

namespace PyLean.UnicodeObj.SubRepr

open PyLean PyLean.UnicodeObj

/-- `hash(n)` of an exact `int`, `long_hash` (Objects/longobject.c): the residue modulo
`2**61 - 1` with the sign of `n`, and -2 for -1. -/
def intHash (n : Int) : Int :=
  let p : Int := 2305843009213693951
  let r : Int := if n < 0 then -((-n) % p) else n % p
  if r = -1 then -2 else r

/-- A key of the dict `x`: a `str` (exact or subclass, `PyUnicode_Check`), an `int` (exact,
`bool` or a subclass, `PyLong_Check`) with its type name, value and what `hash(key)` gives, or
another object. -/
inductive MtKey where
  | str (s : Str)
  | int (tp : String) (v : Int) (hash : Py Int)
  | other (tp : String)

/-- A value of the new dict: an `int` made by `PyLong_FromLong`, `None`, or a value of `x`. -/
inductive MtVal (α : Type) where
  | int (v : Nat)
  | none
  | obj (a : α)
  deriving DecidableEq, Repr

/-- An entry of the new dict: the key object (type name and value), its hash, the value. -/
structure MtEntry (α : Type) where
  tp : String
  key : Int
  hash : Int
  val : MtVal α
  deriving DecidableEq, Repr

/-- The insertion of `insertdict` once the hash is known: an equal key (same hash, same value)
keeps its place and its key object, and takes the new value. -/
def insertEntry {α : Type} : List (MtEntry α) → String → Int → Int → MtVal α → List (MtEntry α)
  | [], tp, k, h, v => [⟨tp, k, h, v⟩]
  | e :: es, tp, k, h, v =>
    if e.hash = h ∧ e.key = k then { e with val := v } :: es else e :: insertEntry es tp k h v

/-- `PyDict_SetItem(d, key, value)`: `hash(key)` (its exception), then the insertion. -/
def dictSetItem {α : Type} (d : List (MtEntry α)) (tp : String) (k : Int) (h : Py Int)
    (v : MtVal α) : Py (List (MtEntry α)) :=
  match h with
  | .error e => .error e
  | .ok hv => .ok (insertEntry d tp k hv v)

/-- `unicode_maketrans_from_dict(x, newdict)`, :13134-13171: the `PyDict_Next` loop over the
items of `x`. The two messages lack a space in the C source. -/
def maketransFromDict {α : Type} : List (MtKey × α) → List (MtEntry α) → Py (List (MtEntry α))
  | [], d => .ok d                                                          -- :13170
  | (.str s, value) :: rest, d =>                                           -- :13140-13141
    if s.length ≠ 1 then                                                    -- :13145
      .error (.valueError "string keys in translatetable must be of length 1")  -- :13146-13148
    else
      let c := s.getD 0 0                                                   -- :13150-13152
      match dictSetItem d "int" c (.ok (intHash c)) (.obj value) with      -- :13155-13156
      | .error e => .error e                                                -- :13157-13158
      | .ok d => maketransFromDict rest d
  | (.int tp k h, value) :: rest, d =>                                      -- :13160
    match dictSetItem d tp k h (.obj value) with                            -- :13161
    | .error e => .error e                                                  -- :13162
    | .ok d => maketransFromDict rest d
  | (.other _, _) :: _, _ =>                                                -- :13164
    .error (.typeError "keys in translate table mustbe strings or integers") -- :13165-13167

/-- The first argument of `maketrans`. -/
inductive MtArg (α : Type) where
  | str (s : Str)
  /-- An exact `dict` or `frozendict` (`PyAnyDict_CheckExact`), its items in order. -/
  | dict (items : List (MtKey × α))
  /-- Any other object, a `dict` subclass included. -/
  | other

/-- The loop of :13229-13243: `x[i]` maps to `y[i]`. -/
def mtPairs {α : Type} (d : List (MtEntry α)) : Str → Str → List (MtEntry α)
  | c :: xs, e :: ys => mtPairs (insertEntry d "int" c (intHash c) (.int e)) xs ys
  | _, _ => d

/-- The loop of :13245-13256: each `z[i]` maps to `None`. -/
def mtDeletes {α : Type} (d : List (MtEntry α)) : Str → List (MtEntry α)
  | [] => d
  | c :: zs => mtDeletes (insertEntry d "int" c (intHash c) .none) zs

/-- `unicode_maketrans_impl(x, y, z)`, :13198-13277. -/
def maketransImpl {α : Type} (x : MtArg α) (y z : Option Str) : Py (List (MtEntry α)) :=
  match y with                                                              -- :13209
  | some y =>
    match x with
    | .str xs =>
      if xs.length ≠ y.length then                                          -- :13219
        .error (.valueError "the first two maketrans arguments must have equal length")
      else
        let d := mtPairs [] xs y                                            -- :13229-13243
        match z with                                                        -- :13245
        | some z => .ok (mtDeletes d z)                                     -- :13246-13256
        | none => .ok d
    | _ => .error (.typeError
        "first maketrans argument must be a string if there is a second argument")  -- :13214-13217
  | none =>
    match x with
    | .dict items => maketransFromDict items []                             -- :13265-13271, :13273
    | _ => .error (.typeError
        "if you give only one argument to maketrans it must be a dict")     -- :13260-13263

end PyLean.UnicodeObj.SubRepr
