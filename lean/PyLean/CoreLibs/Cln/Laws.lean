import PyLean.CoreLibs.Cln.Model

/-! What the functions of Cln give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cln
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

variable {O S : Type} [DecidableEq O]
/-- The names whose kind has one of the bits of mask, in the order of co_localsplusnames -/
def Of (co : Co O) (mask : Nat) : List O := ((co.names.zip co.kinds).filter fun p => p.2 &&& mask ≠ 0).map (·.1)
/-- co_nlocalsplus is the number of names, and each name has a kind: init_code() and _PyCode_Validate() see to it. -/
def Sized (co : Co O) : Prop := co.nlocalsplus = co.names.length ∧ co.kinds.length = co.names.length
/-- co_nlocals, co_ncellvars and co_nfreevars are the numbers of names that are local, cell and free, as init_code() has them from get_localsplus_counts(). -/
def Counted (co : Co O) : Prop := Sized co ∧ co.nlocals = (Of co 32).length ∧ co.ncellvars = (Of co 64).length ∧ co.nfreevars = (Of co 128).length
/-- r is what a getter gives in the state s: the tuple that the field of _co_cached has, without any change; else a tuple of the names of this kind, which the field has from now on. Without memory the error comes out, and what was made before it stays. -/
def Served (W : World O S) (field : Field) (mask : Nat) (s : St O S) (r : Except Err O × St O S) : Prop :=
  (∀ v, s.co.cached.bind (· field) = some v → r = (.ok v, s)) ∧
  (s.co.cached.bind (· field) = none →
    let p := if s.co.cached.isSome = true then (true, s.out) else W.newCache s.out
    let c := s.co.cached.getD fun _ => none
    (p.1 = false → r = (.error ("MemoryError", []), { s with out := p.2 })) ∧
    (p.1 = true → let q := W.newTuple (Of s.co mask).length p.2
      (q.1 = none → r = (.error ("MemoryError", []), { s with co := { s.co with cached := some c }, out := q.2 })) ∧
      ∀ t, q.1 = some t → r = (.ok t, ⟨{ s.co with cached := some fun f => if f = field then some t else c f }, fun o => if o = t then (Of s.co mask).map some else s.tuples o, q.2⟩)))

structure Fns where
  setInfo : ∀ {O : Type}, Nat → O → Nat → List (Option O) → List Nat → List (Option O) × List Nat
  counts : Nat → List Nat → Option Nat → Option Nat → Option Nat → Option Nat × Option Nat × Option Nat
  names : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Nat → St O S → Except Err O × St O S
  initCached : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err Int × St O S
  cachedLocals : ∀ {O S : Type} [DecidableEq O], World O S → Field → Nat → Nat → St O S → Except Err O × St O S
  varnames : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  varnamesC : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  varnamesG : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  cellvars : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  cellvarsC : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  cellvarsG : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  freevars : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  freevarsC : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  freevarsG : ∀ {O S : Type} [DecidableEq O], World O S → St O S → Except Err O × St O S
  fromOparg : ∀ {O : Type}, Co O → Int → Except Err O
def fns : Fns where
  setInfo := setInfo_
  counts := counts_
  names W := names_ W
  initCached W := initCached_ W
  cachedLocals W := cachedLocals_ W
  varnames W := varnames_ W
  varnamesC W := varnamesC_ W
  varnamesG W := varnamesG_ W
  cellvars W := cellvars_ W
  cellvarsC W := cellvarsC_ W
  cellvarsG W := cellvarsG_ W
  freevars W := freevars_ W
  freevarsC W := freevarsC_ W
  freevarsG W := freevarsG_ W
  fromOparg := fromOparg_

structure Law (F : Fns) : Prop where
  setInfo : ∀ {O : Type} offset (name : O) kind names kinds, offset < names.length → offset < kinds.length → let r := F.setInfo offset name kind names kinds
    r.1.length = names.length ∧ r.2.length = kinds.length ∧ r.1[offset]? = some (some name) ∧ r.2[offset]? = some kind ∧ ∀ j, j ≠ offset → r.1[j]? = names[j]? ∧ r.2[j]? = kinds[j]?
  counts : ∀ size kinds pl pc pf, size ≤ kinds.length → let ks := kinds.take size
    F.counts size kinds pl pc pf = (pl.map fun _ => (ks.filter fun k => k.testBit 5).length, pc.map fun _ => (ks.filter fun k => k.testBit 6).length, pf.map fun _ => (ks.filter fun k => k.testBit 7 && !k.testBit 6 && !k.testBit 5).length)
  names : ∀ {O S : Type} [DecidableEq O] (W : World O S) kind num s, Sized s.co → (Of s.co kind).length ≤ num → let q := W.newTuple num s.out
    (q.1 = none → F.names W kind num s = (.error ("MemoryError", []), { s with out := q.2 })) ∧
    ∀ t, q.1 = some t → F.names W kind num s = (.ok t, { s with tuples := fun o => if o = t then (Of s.co kind).map some ++ List.replicate (num - (Of s.co kind).length) none else s.tuples o, out := q.2 })
  initCached : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, (s.co.cached ≠ none → F.initCached W s = (.ok 0, s)) ∧
    (s.co.cached = none → let q := W.newCache s.out
      (q.1 = false → F.initCached W s = (.error ("MemoryError", []), { s with out := q.2 })) ∧
      (q.1 = true → F.initCached W s = (.ok 0, { s with co := { s.co with cached := some fun _ => none }, out := q.2 })))
  cachedLocals : ∀ {O S : Type} [DecidableEq O] (W : World O S) field kind s, s.co.cached ≠ none → Sized s.co → Served W field kind s (F.cachedLocals W field kind (Of s.co kind).length s)
  varnames : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .varnames 32 s (F.varnames W s)
  varnamesC : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .varnames 32 s (F.varnamesC W s)
  varnamesG : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .varnames 32 s (F.varnamesG W s)
  cellvars : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .cellvars 64 s (F.cellvars W s)
  cellvarsC : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .cellvars 64 s (F.cellvarsC W s)
  cellvarsG : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .cellvars 64 s (F.cellvarsG W s)
  freevars : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .freevars 128 s (F.freevars W s)
  freevarsC : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .freevars 128 s (F.freevarsC W s)
  freevarsG : ∀ {O S : Type} [DecidableEq O] (W : World O S) s, Counted s.co → Served W .freevars 128 s (F.freevarsG W s)
  fromOparg : ∀ {O : Type} (co : Co O) (oparg : Int), (∀ (i : Nat) (h : i < co.names.length), oparg = i → F.fromOparg co oparg = .ok co.names[i]) ∧
    (oparg < 0 ∨ (co.names.length : Int) ≤ oparg → F.fromOparg co oparg = .error ("IndexError", cs "tuple index out of range"))
end PyLean.CoreLibs.Cln
