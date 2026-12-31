import PyLean.CoreLibs.Mdf.Model

/-! Keys of constants, comparison, hash and repr of code objects: Objects/codeobject.c:2480-2629, 2933-3094, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Ckc

open PyLean.CoreLibs.Flp (T cs)
export PyLean.CoreLibs.Mdf (int)

/-- A C double as its 64 bits -/
abbrev Dbl := Fin (2 ^ 64)
/-- A constant by the checks of _PyCode_ConstantKey(), with the object: None, Ellipsis, an exact int or str, or a code object; a bool or an exact bytes; an exact float, complex, tuple, frozenset (its items in the order of its table); a slice; anything else -/
inductive Const (O : Type) where
  | one (o : O)
  | typed (o : O)
  | float (o : O) (d : Dbl)
  | complex (o : O) (re im : Dbl)
  | tuple (o : O) (items : List (Const O))
  | fset (o : O) (items : List (Const O))
  | slice (o : O) (start stop step : Const O)
  | other (o : O)
def Const.obj {O : Type} : Const O → O | .one o | .typed o | .float o _ | .complex o _ _ | .tuple o _ | .fset o _ | .slice o _ _ _ | .other o => o
inductive Tag | none | false | true
  deriving DecidableEq
/-- A key: the object itself; or a new tuple with op as its second item: (type(op), op), with None, False or True as a third one; (a tuple of keys, op); (a frozenset, op); (a slice of keys, op); (id(op), op) -/
inductive Key (O F : Type) where
  | same (o : O)
  | typed (o : O) (tag : Option Tag)
  | tuple (keys : List (Key O F)) (o : O)
  | fset (set : F) (o : O)
  | slice (start stop step : Key O F) (o : O)
  | id (o : O)
/-- A call that can raise and change the state -/
abbrev Op (E S α : Type) := S → Except E α × S

/-- What is asked of the outside: F is a frozenset that PyFrozenSet_New() makes, E an exception. -/
structure World (O F E S : Type) where
  frozenset : List (Key O F) → Op E S F
  /-- PyObject_RichCompareBool(a, b, Py_EQ) -/
  eq : O → O → Op E S Bool
  eqKey : Key O F → Key O F → Op E S Bool
  /-- PyObject_Hash(); -1 is the answer only with an exception. -/
  hash : O → Op E S Int
  /-- _PyOpcode_Caches -/
  caches : Nat → Nat

/-- What these functions read of a code object; units: _Py_GetBaseCodeUnit() for each code unit, the opcode and its argument -/
structure Code (O : Type) where
  name : O
  consts : Const O
  names : O
  localsplusnames : O
  linetable : O
  exceptiontable : O
  argcount : Int
  posonlyargcount : Int
  kwonlyargcount : Int
  flags : Int
  firstlineno : Int
  units : List (Nat × Nat)

/-- d == 0.0 && copysign(1.0, d) < 0.0 -/
def negzero_ (d : Dbl) : Bool := decide (d.val % 2 ^ 63 = 0) && decide (d.val / 2 ^ 63 = 1)

section
variable {O F E S : Type} (W : World O F E S)
mutual
/-- _PyCode_ConstantKey() (:2933-3094) -/
def constantKey_ : Const O → Op E S (Key O F)
  | .one o, s => (.ok (.same o), s)
  | .typed o, s => (.ok (.typed o none), s)
  | .float o d, s => (.ok (if negzero_ d = true then .typed o (some .none) else .typed o none), s)
  | .complex o re im, s =>
    let r := negzero_ re
    let i := negzero_ im
    (.ok (if r = true ∧ i = true then .typed o (some .true) else if i = true then .typed o (some .false) else if r = true then .typed o (some .none) else .typed o none), s)
  | .tuple o l, s => match keys_ l s with
    | (.error e, s) => (.error e, s)
    | (.ok ks, s) => (.ok (.tuple ks o), s)
  | .fset o l, s => match keys_ l s with
    | (.error e, s) => (.error e, s)
    | (.ok ks, s) => match W.frozenset ks s with
      | (.error e, s) => (.error e, s)
      | (.ok f, s) => (.ok (.fset f o), s)
  | .slice o a b c, s => match constantKey_ a s with
    | (.error e, s) => (.error e, s)
    | (.ok a, s) => match constantKey_ b s with
      | (.error e, s) => (.error e, s)
      | (.ok b, s) => match constantKey_ c s with
        | (.error e, s) => (.error e, s)
        | (.ok c, s) => (.ok (.slice a b c o), s)
  | .other o, s => (.ok (.id o), s)
/-- The loops over the items of a tuple (:3006-3017) and of a frozenset (:3034-3047) -/
def keys_ : List (Const O) → Op E S (List (Key O F))
  | [], s => (.ok [], s)
  | c :: l, s => match constantKey_ c s with
    | (.error e, s) => (.error e, s)
    | (.ok k, s) => match keys_ l s with
      | (.error e, s) => (.error e, s)
      | (.ok ks, s) => (.ok (k :: ks), s)
end

/-- The answer of tp_richcompare: NotImplemented, a bool, or an exception -/
inductive Ans | notImplemented | bool (b : Bool)
  deriving DecidableEq
/-- The loop over the code units (:2539-2546): cache.cache is the whole unit. -/
def sameUnits_ : Nat → List (Nat × Nat) → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | f + 1, u :: l, v :: r => if u ≠ v then false else sameUnits_ f (l.drop (W.caches u.1)) (r.drop (W.caches u.1))
  | _ + 1, _, _ => true
/-- code_richcompare() (:2500-2588); a and b are `none` when they are no code object. op: 0 to 5 are <, <=, ==, !=, >, >=. -/
def richcompare_ (a b : Option (Code O)) (op : Nat) (s : S) : Except E Ans × S :=
  match a, b with
  | some co, some cp =>
    if op ≠ 2 ∧ op ≠ 3 then (.ok .notImplemented, s) else
    let unequal : Except E Ans := .ok (.bool (if op = 3 then true else false))
    match W.eq co.name cp.name s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) =>
    if co.argcount ≠ cp.argcount then (unequal, s) else
    if co.posonlyargcount ≠ cp.posonlyargcount then (unequal, s) else
    if co.kwonlyargcount ≠ cp.kwonlyargcount then (unequal, s) else
    if co.flags ≠ cp.flags then (unequal, s) else
    if co.firstlineno ≠ cp.firstlineno then (unequal, s) else
    if co.units.length ≠ cp.units.length then (unequal, s) else
    if sameUnits_ W co.units.length co.units cp.units = false then (unequal, s) else
    match constantKey_ W co.consts s with
    | (.error e, s) => (.error e, s)
    | (.ok k1, s) => match constantKey_ W cp.consts s with
    | (.error e, s) => (.error e, s)
    | (.ok k2, s) => match W.eqKey k1 k2 s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) => match W.eq co.names cp.names s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) => match W.eq co.localsplusnames cp.localsplusnames s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) => match W.eq co.linetable cp.linetable s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) => match W.eq co.exceptiontable cp.exceptiontable s with
    | (.error e, s) => (.error e, s)
    | (.ok false, s) => (unequal, s)
    | (.ok true, s) => (.ok (.bool (if op = 2 then true else false)), s)
  | _, _ => (.ok .notImplemented, s)

/-- SCRAMBLE_IN: uhash ^= H; uhash *= PyHASH_MULTIPLIER, with H as a Py_uhash_t -/
def scramble_ (uhash : Nat) (h : Int) : Nat := (uhash ^^^ (h % 2 ^ 64).toNat) * 1000003 % 2 ^ 64
/-- The loop over the code units (:2619-2624); scramble is the macro SCRAMBLE_IN. -/
def hashUnits_ (scramble : Nat → Int → Nat) : Nat → List (Nat × Nat) → Nat → Nat
  | 0, _, h => h
  | _ + 1, [], h => h
  | f + 1, u :: l, h => hashUnits_ scramble f (l.drop (W.caches u.1)) (scramble (scramble h u.1) u.2)
/-- SCRAMBLE_IN_HASH for one object after another (:2608-2613) -/
def hashObjects_ (scramble : Nat → Int → Nat) : List O → Nat → Op E S Nat
  | [], h, s => (.ok h, s)
  | o :: l, h, s => match W.hash o s with
    | (.error e, s) => (.error e, s)
    | (.ok x, s) => hashObjects_ scramble l (scramble h x) s
/-- code_hash() (:2590-2629); an exception goes with -1. -/
def hash_ (co : Code O) (s : S) : Except E Int × S :=
  match hashObjects_ W scramble_ [co.name, co.consts.obj, co.names, co.localsplusnames, co.linetable, co.exceptiontable] 20221211 s with
  | (.error e, s) => (.error e, s)
  | (.ok h, s) =>
    let h := scramble_ h co.argcount
    let h := scramble_ h co.posonlyargcount
    let h := scramble_ h co.kwonlyargcount
    let h := scramble_ h co.flags
    let h := scramble_ h co.firstlineno
    let h := scramble_ h co.units.length
    let h := hashUnits_ W scramble_ co.units.length co.units h
    let r : Int := if h < 2 ^ 63 then h else h - 2 ^ 64
    (.ok (if r = -1 then -2 else r), s)
end

/-- code_repr() (:2480-2499): name and filename are the texts that %U gives, `none` for a co_filename that is NULL or no str; address is the text of %p. -/
def repr_ (name : T) (filename : Option T) (address : T) (firstlineno : Int) : T :=
  let lineno := if firstlineno ≠ 0 then firstlineno else -1
  match filename with
  | some f => cs "<code object " ++ name ++ cs " at " ++ address ++ cs ", file \"" ++ f ++ cs "\", line " ++ int lineno ++ cs ">"
  | none => cs "<code object " ++ name ++ cs " at " ++ address ++ cs ", file ???, line " ++ int lineno ++ cs ">"
end PyLean.CoreLibs.Ckc
