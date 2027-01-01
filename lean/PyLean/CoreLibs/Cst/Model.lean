import PyLean.CoreLibs.Ccd.Laws

/-! Counts of the variables of a code object, and the checks that need them: Objects/codeobject.c:1731-2094, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cst
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Ccd (Unit2)

/-- struct co_locals_counts (Include/internal/pycore_code.h:601-623); args is args.total, cells is cells.total, and so on. -/
structure Locals where
  total : Int := 0
  args : Int := 0
  posonly : Int := 0
  posorkw : Int := 0
  kwonly : Int := 0
  varargs : Int := 0
  varkwargs : Int := 0
  pure : Int := 0
  cells : Int := 0
  cellArgs : Int := 0
  cellOthers : Int := 0
  hidden : Int := 0
  hiddenPure : Int := 0
  hiddenCells : Int := 0
  deriving DecidableEq
/-- struct co_unbound_counts (:625-635); globals is globals.total, known and builtin are globals.numglobal and globals.numbuiltin, neither is globals.numunknown. -/
structure Unbound where
  total : Int := 0
  globals : Int := 0
  known : Int := 0
  builtin : Int := 0
  neither : Int := 0
  attrs : Int := 0
  unknown : Int := 0
  deriving DecidableEq
/-- _PyCode_var_counts_t -/
structure Counts where
  total : Int := 0
  locals : Locals := {}
  free : Int := 0
  unbound : Unbound := {}
  deriving DecidableEq

/-- The loop of _PyCode_GetVarCounts() (:1854-1914) -/
def kinds_ : List Nat → Locals → Int → Locals × Int
  | [], l, free => (l, free)
  | k :: ks, l, free =>
    if k &&& 0x80 ≠ 0 then kinds_ ks l (free + 1) else
    let l := { l with total := l.total + 1 }
    if k &&& 0x0e ≠ 0 then
      let l := { l with args := l.args + 1 }
      let l := if k &&& 0x08 ≠ 0 then
          if k &&& 0x02 ≠ 0 then { l with varargs := 1 } else { l with varkwargs := 1 }
        else if k &&& 0x02 ≠ 0 then
          if k &&& 0x04 ≠ 0 then { l with posorkw := l.posorkw + 1 } else { l with posonly := l.posonly + 1 }
        else { l with kwonly := l.kwonly + 1 }
      let l := if k &&& 0x40 ≠ 0 then { l with cells := l.cells + 1, cellArgs := l.cellArgs + 1 } else l
      kinds_ ks l free
    else if k &&& 0x40 ≠ 0 then
      let l := { l with cells := l.cells + 1, cellOthers := l.cellOthers + 1 }
      let l := if k &&& 0x10 ≠ 0 then { l with hidden := l.hidden + 1, hiddenCells := l.hiddenCells + 1 } else l
      kinds_ ks l free
    else
      let l := { l with pure := l.pure + 1 }
      let l := if k &&& 0x10 ≠ 0 then { l with hidden := l.hidden + 1, hiddenPure := l.hiddenPure + 1 } else l
      kinds_ ks l free
/-- _PyCode_GetVarCounts() (:1844-1949): what is stored in *counts, over what was there; names is the length of co_names. -/
def varCounts_ (kinds : List Nat) (names : Nat) : Counts :=
  let r := kinds_ kinds {} 0
  let unbound : Unbound := { total := names, unknown := names }
  { total := r.1.total + r.2 + unbound.total, locals := r.1, free := r.2, unbound := unbound }

/-- The code and its names, and what is outside. N is the type of the objects in the sets, where equal strings are one. -/
structure Code (N : Type) where
  caches : Nat → Nat
  /-- _Py_GetBaseCodeUnit() -/
  base : Int → Unit2
  len : Nat
  /-- place i of co_names -/
  name : Nat → N
  /-- PySet_Add() to attrnames (true) or globalnames (false), which has these members, has the memory to make its table larger for one more, or has no need of it. Without the memory it returns -1, and the name stands in the set all the same (Objects/setobject.c:253-350). -/
  room : Bool → (N → Bool) → N → Bool
/-- The members of globalnames and of attrnames -/
structure Sets (N : Type) where
  globals : N → Bool
  attrs : N → Bool
section
variable {N : Type} [DecidableEq N] (co : Code N) (gns bns : Option (N → Bool))
def add (m : N → Bool) (n : N) : N → Bool := fun x => m x || x == n
/-- The loop of identify_unbound_names() (:1772-1833); `none` is the return of -1 for a PySet_Add() without memory. -/
def unboundLoop_ : Nat → Nat → Sets N → Unbound → Int → Option (Unbound × Int) × Sets N
  | 0, _, s, u, d => (some (u, d), s)
  | n + 1, i, s, u, d =>
    if i < co.len then
      let inst := co.base i
      let next := i + (1 + co.caches inst.1)
      if inst.1 = 79 then
        let name := co.name (inst.2 >>> 1)
        if s.attrs name then unboundLoop_ n next s u d else
        let u := { u with total := u.total + 1, attrs := u.attrs + 1 }
        let room := co.room true s.attrs name
        let s := { s with attrs := add s.attrs name }
        if room = false then (none, s) else
        unboundLoop_ n next s u (if s.globals name then d + 1 else d)
      else if inst.1 = 91 then
        let name := co.name (inst.2 >>> 1)
        if s.globals name then unboundLoop_ n next s u d else
        let u := { u with total := u.total + 1, globals := u.globals + 1 }
        let u := if (gns.map (· name)).getD false then { u with known := u.known + 1 }
          else if (bns.map (· name)).getD false then { u with builtin := u.builtin + 1 }
          else { u with neither := u.neither + 1 }
        let room := co.room false s.globals name
        let s := { s with globals := add s.globals name }
        if room = false then (none, s) else
        unboundLoop_ n next s u (if s.attrs name then d + 1 else d)
      else unboundLoop_ n next s u d
    else (some (u, d), s)
/-- identify_unbound_names() (:1751-1841): 0 or -1, *counts and *p_numdupes (`none` for a NULL pointer), the sets -/
def unbound_ (s : Sets N) (c : Option Unbound) (d : Option Int) : Int × Option Unbound × Option Int × Sets N :=
  match unboundLoop_ co gns bns co.len 0 s {} 0 with
  | (none, s) => (-1, c, d, s)
  | (some (u, m), s) => (0, c.map fun _ => u, d.map fun _ => m, s)
end

/-- The arguments globalnames and attrnames: NULL, a set with these members, another object -/
inductive Arg (N O : Type) where
  | null
  | set (m : N → Bool)
  | other (o : O)
/-- PySet_New(NULL), false when there is no memory; _PyErr_Format() with the class, the format and its one argument: the exception that is set then, which can be one of the __repr__() of the argument -/
structure World (O S : Type) where
  newSet : S → Bool × S
  format : String → T → O → S → Err × S
section
variable {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N)
/-- One of the two arguments is looked at (:1961-1987). -/
def prep_ (text : T) (a : Arg N O) (x : S) : Except Err (N → Bool) × S := match a with
  | .null => match W.newSet x with
    | (false, y) => (.error ("MemoryError", []), y)
    | (true, y) => (.ok fun _ => false, y)
  | .set m => (.ok m, x)
  | .other o => let r := W.format "TypeError" text o x; (.error r.1, r.2)
/-- A set that was given has the new members; one of its own is given up again. -/
def back (a : Arg N O) (m : N → Bool) : Arg N O := match a with | .set _ => .set m | a => a
/-- _PyCode_SetUnboundVarCounts() (:1951-2013): the answer, *counts, the two arguments afterwards, the state -/
def setUnbound_ (c : Counts) (gn an : Arg N O) (gns bns : Option (N → Bool)) (x : S) : Except Err Unit × Counts × Arg N O × Arg N O × S :=
  match prep_ W (cs "expected a set for \"globalnames\", got %R") gn x with
  | (.error e, x) => (.error e, c, gn, an, x)
  | (.ok g, x) => match prep_ W (cs "expected a set for \"attrnames\", got %R") an x with
    | (.error e, x) => (.error e, c, gn, an, x)
    | (.ok a, x) =>
      match unbound_ co gns bns ⟨g, a⟩ (some {}) (some 0) with
      | (r, u, d, s) =>
        let u := u.getD {}
        let d := d.getD 0
        if r < 0 then (.error ("MemoryError", []), c, back gn s.globals, back an s.attrs, x) else
        let total := c.unbound.total + d
        let u := { u with unknown := total - u.total }
        let u := { u with total := total }
        (.ok (), { c with unbound := u, total := c.total + d }, back gn s.globals, back an s.attrs, x)
end
/-- What the two checks do at their end (:2026-2032, 2054-2060): errmsg, *p_errmsg with `none` for a NULL pointer -/
def tell_ (errmsg : Option T) (p : Option (Option T)) : Int × Option (Option T) := match errmsg with
  | some m => (0, p.map fun _ => some m)
  | none => (1, p)
/-- _PyCode_CheckNoInternalState() (:2016-2033); extra: co_extra is not NULL. -/
def internal_ (extra : Bool) (p : Option (Option T)) : Int × Option (Option T) :=
  tell_ (if extra = true then some (cs "only basic code objects are supported") else none) p
/-- _PyCode_CheckNoExternalState() (:2035-2061) -/
def external_ (c : Counts) (p : Option (Option T)) : Int × Option (Option T) :=
  tell_ (if c.free > 0 then some (cs "closures not supported")
    else if c.unbound.known > 0 then some (cs "globals not supported")
    else if c.unbound.builtin > 0 ∧ c.unbound.neither > 0 then some (cs "globals not supported")
    else none) p
/-- _PyCode_VerifyStateless() (:2063-2094): the answer, globalnames afterwards, the state -/
def stateless_ {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N) (kinds : List Nat) (names : Nat) (extra : Bool) (gn : Arg N O) (gns bns : Option (N → Bool)) (x : S) : Except Err Unit × Arg N O × S :=
  match setUnbound_ W co (varCounts_ kinds names) gn .null gns bns x with
  | (.error e, _, gn, _, x) => (.error e, gn, x)
  | (.ok _, c, gn, _, x) =>
    let r := internal_ extra (some none)
    if r.1 = 0 then (.error ("ValueError", (r.2.getD none).getD []), gn, x) else
    let c := if bns.isSome then { c with unbound := { c.unbound with builtin := c.unbound.builtin + 1 } } else c
    let r := external_ c (some none)
    if r.1 = 0 then (.error ("ValueError", (r.2.getD none).getD []), gn, x) else
    (.ok (), gn, x)
end PyLean.CoreLibs.Cst
