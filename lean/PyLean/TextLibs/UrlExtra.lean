import PyLean.TextLibs.UrlModel
import PyLean.UnicodeObj.Repr

/-!
More of `Lib/urllib/parse.py` (CPython 3.15.2): the result methods that 3.15 added to
`_ResultBase` (`__replace__`, `_replace`, `__getstate__`), `_Quoter.__repr__`, and `_to_bytes` and
`unwrap` on arguments of any type.

These are generic where the source is: a field of a result, a keyword value and `_keep_empty`
can be any object, so they are type parameters; `bool(v == False)` on `_keep_empty`, and `repr`
and `str` of arbitrary objects, are fallible oracles.
-/

namespace PyLean.TextLibs.Url

open PyLean

/-! ## `_ResultBase._replace` and `__replace__`, Lib/urllib/parse.py:286-300 -/

/-- A result object with fields of any type: the fields, whether it is one of the `Bytes`
classes, and its `_keep_empty` slot (`none` when unset). -/
structure ResG (α κ : Type) where
  fields : List α
  isBytes : Bool
  keep : Option κ

/-- `field_names` of the three namedtuples, by their length: Lib/urllib/parse.py:320
(`'url fragment'`), :331-332 and :338-339. -/
def resFieldNames : Nat → List String
  | 2 => ["url", "fragment"]
  | 5 => ["scheme", "netloc", "path", "query", "fragment"]
  | 6 => ["scheme", "netloc", "path", "params", "query", "fragment"]
  | _ => []

/-- `kwds.pop(name, default)` on a dict of keyword arguments. -/
def kwPop {α : Type} (kw : List (String × α)) (name : String) (dflt : α) : α × List (String × α) :=
  match kw.find? (·.1 == name) with
  | some (_, v) => (v, kw.filter (·.1 != name))
  | none => (dflt, kw)

/-- `_map(kwds.pop, field_names, self)` consumed by `tuple_new`, Lib/collections/__init__.py:464:
one `pop` per field, in order, stopping at the shorter of the two. -/
def popFields {α : Type} : List String → List α → List (String × α) → List α × List (String × α)
  | n :: ns, x :: xs, kw =>
    let (v, kw) := kwPop kw n x
    let (r, kw) := popFields ns xs kw
    (v :: r, kw)
  | _, _, kw => ([], kw)

/-- The namedtuple `_replace`, Lib/collections/__init__.py:463-467, with `_make` (:454-458). -/
def ntReplace {α : Type} (names : List String) (self : List α) (kw : List (String × α)) :
    Py (List α) :=
  let (result, kw) := popFields names self kw
  if result.length != names.length then
    .error (.typeError s!"Expected {names.length} arguments, got {result.length}")
  else if !kw.isEmpty then .error (.typeError "~Got unexpected field names")
  else .ok result

/-- `_ResultBase._replace`, :294-300: the namedtuple's `_replace` (a new object of the same
class, its `_keep_empty` slot unset), then `result._keep_empty = self._keep_empty`, skipped when
reading `self._keep_empty` raises `AttributeError` (the slot is unset). -/
def resReplace {α κ : Type} (r : ResG α κ) (kw : List (String × α)) : Py (ResG α κ) := do
  let fields ← ntReplace (resFieldNames r.fields.length) r.fields kw
  let result : ResG α κ := { fields, isBytes := r.isBytes, keep := none }
  match r.keep with
  | some k => pure { result with keep := some k }
  | none => pure result

/-- `_ResultBase.__replace__`, :286-292: `super().__replace__` is the namedtuple's `__replace__`,
which is its `_replace` (Lib/collections/__init__.py:504), then the same copy of
`_keep_empty`. -/
def resDunderReplace {α κ : Type} (r : ResG α κ) (kw : List (String × α)) : Py (ResG α κ) := do
  let fields ← ntReplace (resFieldNames r.fields.length) r.fields kw
  let result : ResG α κ := { fields, isBytes := r.isBytes, keep := none }
  match r.keep with
  | some k => pure { result with keep := some k }
  | none => pure result

/-- A `Res` as a `ResG`. -/
def Res.toG (r : Res) : ResG (Option Str) Bool := { fields := r.fields, isBytes := r.isBytes, keep := r.keep }

def ResG.toRes (r : ResG (Option Str) Bool) : Res := { fields := r.fields, isBytes := r.isBytes, keep := r.keep }

/-! ## `_ResultBase.__getstate__`, :308-317 -/

/-- What `object.__getstate__` returns: `None`, or `(None, slots)` where the slot dict holds
`_keep_empty` (`some v`) or is empty (`none`). -/
inductive PState (κ : Type) where
  | none
  | pair (slot : Option κ)
  deriving Repr, DecidableEq

/-- `object.__getstate__` (`object_getstate_default` with `required = 0`,
Objects/typeobject.c:7979-8101) on a result: the classes have no instance dict, so `state` is
`None` (:7991-7992); `_PyType_GetSlotNames` gives `['_keep_empty']`, and the pair `(None, slots)`
is built only when the slot is set (:8030-8094). -/
def objGetstate {κ : Type} (keep : Option κ) : PState κ :=
  match keep with
  | some v => .pair (some v)
  | none => .none

/-- `except LookupError`: `KeyError`, `IndexError` and `LookupError` itself. -/
def isLookupError : PyExc → Bool
  | .keyError _ | .indexError _ => true
  | .named c _ => c == "LookupError"
  | _ => false

/-- `_ResultBase.__getstate__`, :308-317. `eqDefault v` is `bool(v == _MISSING_AS_NONE_DEFAULT)`
(`_MISSING_AS_NONE_DEFAULT` is `False`, :282), which may raise. -/
def resGetstate {κ : Type} (eqDefault : κ → Py Bool) (keep : Option κ) : Py (PState κ) :=
  let state := objGetstate keep
  let body : Py (PState κ) :=
    match state with
    | .none => .error (.typeError "'NoneType' object is not subscriptable")
    | .pair none => .error (.keyError "'_keep_empty'")
    | .pair (some v) =>
      match eqDefault v with
      | .error e => .error e
      | .ok false => .ok state
      | .ok true =>
        -- `del state[1]['_keep_empty']`, then `if state == (None, {}): state = None`
        let state : PState κ := .pair none
        .ok (match state with
          | .pair none => .none
          | s => s)
  match body with
  | .error e => if isLookupError e then .ok state else .error e
  | .ok s => .ok s

/-- `bool(b == False)` for a `bool` `_keep_empty`, as `urlsplit`, `urlparse` and `urldefrag` set
it (`missing_as_none` a `bool`). -/
def boolEqFalse (b : Bool) : Py Bool := .ok (b == false)

/-! ## `_Quoter.__repr__`, :1011-1012 -/

/-- `repr(d)` of a dict with these items in order, `dict_repr` (Objects/dictobject.c:3642-3725):
`'{}'` for no item, else `'{'`, then `repr(key) + ': ' + repr(value)` for each item with `', '`
between them, then `'}'`; a failing `repr` propagates. The dict is the fresh copy `dict(self)`,
so the `Py_ReprEnter` guard never fires. -/
def dictItems {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) : Bool → List (κ × ν) → Py Str
  | _, [] => .ok []
  | first, (k, v) :: r => do
    let sep : Str := if first then [] else [44, 32]
    let a ← rk k
    let b ← rv v
    let t ← dictItems rk rv false r
    pure (sep ++ a ++ [58, 32] ++ b ++ t)

def dictRepr {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (items : List (κ × ν)) : Py Str :=
  if items.isEmpty then .ok [123, 125]
  else do
    let body ← dictItems rk rv true items
    pure ([123] ++ body ++ [125])

/-- `_Quoter.__repr__`, :1011-1012: `f"<Quoter {dict(self)!r}>"`. `dict(self)` copies the
entries in insertion order (`dict_merge`'s dict fast path, as `_Quoter` keeps `dict.__iter__`). -/
def quoterRepr {κ ν : Type} (rk : κ → Py Str) (rv : ν → Py Str) (items : List (κ × ν)) : Py Str := do
  let d ← dictRepr rk rv items
  pure (cs "<Quoter " ++ d ++ [62])

/-- `self[b]` on a `_Quoter` whose cache is `items`: the cached string, else `__missing__`
(:1014-1018), which stores it at the end. `safe` is the `safe` given to `__init__` (:1009). -/
def quoterGet (safe : Str) (items : List (Nat × Str)) (b : Nat) : Str × List (Nat × Str) :=
  match items.find? (·.1 == b) with
  | some (_, s) => (s, items)
  | none =>
    let res := quoteByte safe b
    (res, items ++ [(b, res)])

/-- The cache after looking up `bs` in order, starting empty. -/
def quoterAfter (safe : Str) (bs : List Nat) : List (Nat × Str) :=
  bs.foldl (fun items b => (quoterGet safe items b).2) []

/-- `repr(int)` of a non-negative int. -/
def natRepr (n : Nat) : Str := cs (toString n)

/-- `repr(str)`. -/
def strRepr (s : Str) : Py Str := .ok (UnicodeObj.unicodeRepr s)

/-! ## `_to_bytes` and `unwrap` on any argument, :1209-1233 -/

/-- An argument: a `str`, or another object. -/
inductive Obj (α : Type) where
  | str (s : Str)
  | other (a : α)
  deriving Repr, DecidableEq

/-- `_to_bytes`, :1209-1220: a `str` goes through `url.encode("ASCII").decode()`, and a
`UnicodeError` from either is replaced by `UnicodeError("URL " + repr(url) + " contains
non-ASCII characters")`; any other object is returned as it is. -/
def toBytesG {α : Type} : Obj α → Py (Obj α)
  | .str s =>
    let attempt : Py Str := do
      let b ← asciiEnc s
      UnicodeObj.utf8Decode b .strict
    match attempt with
    | .ok t => .ok (.str t)
    | .error _ => .error (.named "UnicodeError" "~URL contains non-ASCII characters")
  | .other a => .ok (.other a)

/-- `unwrap`, :1223-1233: `str(url)` (`strOf`, the identity on a `str`), then the `str`
body `unwrap` of `UrlModel`. -/
def unwrapG {α : Type} (strOf : α → Py Str) (url : Obj α) : Py Str := do
  let s ← match url with
    | .str s => pure s
    | .other a => strOf a
  pure (unwrap s)

end PyLean.TextLibs.Url
