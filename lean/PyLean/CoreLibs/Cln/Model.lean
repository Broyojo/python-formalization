import PyLean.CoreLibs.Cwx.Model
import PyLean.CoreLibs.Flp.Proofs

/-! The names of the variables of a code object: Objects/codeobject.c:348-373, 379-443, 1662-1728, 2653-2672, 2853-2862, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cln
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-- The fields of _PyCoCached (Include/cpython/code.h) -/
inductive Field | code | varnames | cellvars | freevars
  deriving DecidableEq
/-- What is read of a code object: co_localsplusnames, the bytes of co_localspluskinds, co_nlocalsplus, co_nlocals, co_ncellvars, co_nfreevars, and _co_cached, `none` for NULL. The bits of a byte (Include/internal/pycore_code.h:192-199): 2, 4, 8 an argument, 16 hidden, 32 local, 64 cell, 128 free. -/
structure Co (O : Type) where
  names : List O
  kinds : List Nat
  nlocalsplus : Nat
  nlocals : Nat
  ncellvars : Nat
  nfreevars : Nat
  cached : Option (Field → Option O)
/-- The code object, the places of the tuples (`none` for NULL), and the rest -/
structure St (O S : Type) where
  co : Co O
  tuples : O → List (Option O)
  out : S
/-- What is outside: PyMem_New() for _PyCoCached, false when there is no memory; PyTuple_New(), which gives NULL with a MemoryError then. For 0 it gives the one empty tuple. -/
structure World (O S : Type) where
  newCache : S → Bool × S
  newTuple : Nat → S → Option O × S
def memory : Err := ("MemoryError", [])
def put {A B : Type} [DecidableEq A] (f : A → B) (a : A) (b : B) : A → B := fun x => if x = a then b else f x

/-- _Py_set_localsplus_info() (:379-386): PyTuple_SET_ITEM() and _PyLocals_SetKind() write one place each. -/
def setInfo_ {O : Type} (offset : Nat) (name : O) (kind : Nat) (names : List (Option O)) (kinds : List Nat) : List (Option O) × List Nat := (names.set offset (some name), kinds.set offset kind)
/-- The loop of get_localsplus_counts() (:397-411), n places from i on: nlocals, ncellvars, nfreevars -/
def countLoop_ (kinds : List Nat) : Nat → Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, _, c => c
  | n + 1, i, (l, c, f) =>
    let kind := kinds.getD i 0
    countLoop_ kinds n (i + 1) (
      if kind &&& 0x20 ≠ 0 then (if kind &&& 0x40 ≠ 0 then (l + 1, c + 1, f) else (l + 1, c, f))
      else if kind &&& 0x40 ≠ 0 then (l, c + 1, f)
      else if kind &&& 0x80 ≠ 0 then (l, c, f + 1)
      else (l, c, f))
/-- get_localsplus_counts() (:388-421) for a tuple of `size` names; a pointer is `none` for NULL, else what stands there -/
def counts_ (size : Nat) (kinds : List Nat) (pl pc pf : Option Nat) : Option Nat × Option Nat × Option Nat :=
  let r := countLoop_ kinds size 0 (0, 0, 0)
  (pl.map fun _ => r.1, pc.map fun _ => r.2.1, pf.map fun _ => r.2.2)

variable {O S : Type} [DecidableEq O]
/-- The loop of get_localsplus_names() (:431-440), n places from offset on. A write behind the end of the tuple, which C does not stop, is no write here; the laws ask for enough places. -/
def fillLoop_ (co : Co O) (kind : Nat) : Nat → Nat → Nat → List (Option O) → List (Option O)
  | 0, _, _, t => t
  | n + 1, offset, index, t =>
    if co.kinds.getD offset 0 &&& kind = 0 then fillLoop_ co kind n (offset + 1) index t
    else fillLoop_ co kind n (offset + 1) (index + 1) (t.set index co.names[offset]?)
section
variable (W : World O S)
/-- get_localsplus_names() (:423-443) -/
def names_ (kind num : Nat) (s : St O S) : Except Err O × St O S :=
  match W.newTuple num s.out with
  | (none, x) => (.error memory, { s with out := x })
  | (some t, x) => (.ok t, { s with tuples := put s.tuples t (fillLoop_ s.co kind s.co.nlocalsplus 0 0 (List.replicate num none)), out := x })
/-- init_co_cached() (:348-373); -1 is an error. -/
def initCached_ (s : St O S) : Except Err Int × St O S :=
  match s.co.cached with
  | some _ => (.ok 0, s)
  | none => match W.newCache s.out with
    | (false, x) => (.error memory, { s with out := x })
    | (true, x) => (.ok 0, { s with co := { s.co with cached := some fun _ => none }, out := x })
/-- get_cached_locals() (:1662-1683), where _co_cached is not NULL; the field is read twice, for the build without the GIL. -/
def cachedLocals_ (field : Field) (kind num : Nat) (s : St O S) : Except Err O × St O S :=
  let c := s.co.cached.getD fun _ => none
  match c field with
  | some v => (.ok v, s)
  | none => match names_ W kind num s with
    | (.error e, s) => (.error e, s)
    | (.ok t, s) => (.ok t, { s with co := { s.co with cached := some (put c field (some t)) } })
/-- _PyCode_GetVarnames() (:1685-1692), PyCode_GetVarnames() (:1694-1698), code_getvarnames() (:2653-2658) -/
def varnames_ (s : St O S) : Except Err O × St O S := match initCached_ W s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => cachedLocals_ W .varnames 0x20 s.co.nlocals s
def varnamesC_ (s : St O S) : Except Err O × St O S := varnames_ W s
def varnamesG_ (s : St O S) : Except Err O × St O S := varnames_ W s
/-- _PyCode_GetCellvars() (:1700-1707), PyCode_GetCellvars() (:1709-1713), code_getcellvars() (:2660-2665) -/
def cellvars_ (s : St O S) : Except Err O × St O S := match initCached_ W s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => cachedLocals_ W .cellvars 0x40 s.co.ncellvars s
def cellvarsC_ (s : St O S) : Except Err O × St O S := cellvars_ W s
def cellvarsG_ (s : St O S) : Except Err O × St O S := cellvars_ W s
/-- _PyCode_GetFreevars() (:1715-1722), PyCode_GetFreevars() (:1724-1728), code_getfreevars() (:2667-2672) -/
def freevars_ (s : St O S) : Except Err O × St O S := match initCached_ W s with
  | (.error e, s) => (.error e, s)
  | (.ok _, s) => cachedLocals_ W .freevars 0x80 s.co.nfreevars s
def freevarsC_ (s : St O S) : Except Err O × St O S := freevars_ W s
def freevarsG_ (s : St O S) : Except Err O × St O S := freevars_ W s
end
/-- code__varname_from_oparg_impl() (:2853-2862) with PyTuple_GetItem() (Objects/tupleobject.c:103-115) -/
def fromOparg_ (co : Co O) (oparg : Int) : Except Err O :=
  if oparg < 0 ∨ oparg ≥ co.names.length then .error ("IndexError", cs "tuple index out of range")
  else match co.names[oparg.toNat]? with | some n => .ok n | none => .error ("IndexError", cs "tuple index out of range")
end PyLean.CoreLibs.Cln
