import PyLean.CoreLibs.Cmk.Model
import PyLean.CoreLibs.Cin.Laws

/-! What the functions of Cmk give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cmk
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- Each character of the text is a letter a-z, A-Z, a digit or the underscore. -/
def Word (v : O) : Prop := ∀ c, c ∈ W.text v → c ∈ Cin.wordChars
/-- Place i of the tuple t has the object v. -/
def At (s : St O S) (t : O) (i : Nat) (v : O) : Prop := (s.tup t)[i]? = some (some v)
/-- v is written into place i of t; the tuple stays the same object. -/
def written (s : St O S) (t : O) (i : Nat) (v : O) : St O S := { s with tup := fun o => if o = t then (s.tup t).set i (some v) else s.tup o }
/-- *modified is set to 1, when there is a pointer. -/
def noted (m : Option Bool) : Option Bool := if m = none then none else some true
/-- The places of t below n are gone through, from the last one down; r is the result: the answer, *modified, the state, or `none` for no answer. rec_ is the function itself, called for an object inside. -/
inductive Interned (rec_ : O → Option Bool → St O S → Res O S) (t : O) : Nat → Option Bool → St O S → Res O S → Prop
  | done {m : Option Bool} {s : St O S} : Interned rec_ t 0 m s (some (.ok (), m, s))
  /-- A NULL in the tuple is read through. -/
  | null {i : Nat} {m : Option Bool} {s : St O S} : (∀ v, ¬At s t i v) → Interned rec_ t (i + 1) m s none
  /-- An object that is no exact str, tuple or frozenset, and a str with another character: stays -/
  | keep {i : Nat} {m : Option Bool} {s : St O S} {v : O} {r : Res O S} : At s t i v → (W.sort v = .other ∨ W.sort v = .str ∧ ¬Word W v) → Interned rec_ t i m s r → Interned rec_ t (i + 1) m s r
  /-- The str stands for its text already, or from now on. -/
  | same {i : Nat} {m : Option Bool} {s : St O S} {v : O} {x : S} {r : Res O S} : At s t i v → W.sort v = .str → Word W v → W.intern v s.out = (v, x) → Interned rec_ t i m { s with out := x } r → Interned rec_ t (i + 1) m s r
  /-- Another str stands for its text, and comes into the place. -/
  | new {i : Nat} {m : Option Bool} {s : St O S} {v w : O} {x : S} {r : Res O S} : At s t i v → W.sort v = .str → Word W v → W.intern v s.out = (w, x) → w ≠ v →
      Interned rec_ t i (noted m) (written { s with out := x } t i w) r → Interned rec_ t (i + 1) m s r
  /-- A tuple is gone through in itself; that something changed in it is not noted. -/
  | tuple {i : Nat} {m m' : Option Bool} {s s' : St O S} {v : O} {r : Res O S} : At s t i v → W.sort v = .tuple → rec_ v none s = some (.ok (), m', s') → Interned rec_ t i m s' r → Interned rec_ t (i + 1) m s r
  | tupleFails {i : Nat} {m m' : Option Bool} {s s' : St O S} {v : O} {e : Err} : At s t i v → W.sort v = .tuple → rec_ v none s = some (.error e, m', s') → Interned rec_ t (i + 1) m s (some (.error e, m, s'))
  | tupleDeep {i : Nat} {m : Option Bool} {s : St O S} {v : O} : At s t i v → W.sort v = .tuple → rec_ v none s = none → Interned rec_ t (i + 1) m s none
  /-- Of a frozenset a tuple is made, and this is gone through. -/
  | listFails {i : Nat} {m : Option Bool} {s : St O S} {v : O} {e : Err} {x : S} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.error e, x) → Interned rec_ t (i + 1) m s (some (.error e, m, { s with out := x }))
  | setDeep {i : Nat} {m : Option Bool} {s : St O S} {v tmp : O} {l : List O} {x : S} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.ok (tmp, l), x) →
      rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } = none → Interned rec_ t (i + 1) m s none
  | setFails {i : Nat} {m m' : Option Bool} {s s' : St O S} {v tmp : O} {l : List O} {x : S} {e : Err} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.ok (tmp, l), x) →
      rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } = some (.error e, m', s') → Interned rec_ t (i + 1) m s (some (.error e, m, s'))
  /-- Nothing was replaced in it: the frozenset stays. -/
  | setSame {i : Nat} {m m' : Option Bool} {s s' : St O S} {v tmp : O} {l : List O} {x : S} {r : Res O S} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.ok (tmp, l), x) →
      rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } = some (.ok (), m', s') → m' ≠ some true → Interned rec_ t i m s' r → Interned rec_ t (i + 1) m s r
  /-- Else a new frozenset of the tuple comes into the place. -/
  | setNewFails {i : Nat} {m : Option Bool} {s s' : St O S} {v tmp : O} {l : List O} {x y : S} {e : Err} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.ok (tmp, l), x) →
      rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } = some (.ok (), some true, s') → W.newSet tmp (s'.tup tmp) s'.out = (.error e, y) →
      Interned rec_ t (i + 1) m s (some (.error e, m, { s' with out := y }))
  | setNew {i : Nat} {m : Option Bool} {s s' : St O S} {v tmp w : O} {l : List O} {x y : S} {r : Res O S} : At s t i v → W.sort v = .frozen → W.toTuple v s.out = (.ok (tmp, l), x) →
      rec_ tmp (some false) { s with tup := fun o => if o = tmp then l.map some else s.tup o, out := x } = some (.ok (), some true, s') → W.newSet tmp (s'.tup tmp) s'.out = (.ok w, y) →
      Interned rec_ t i (noted m) (written { s' with out := y } t i w) r → Interned rec_ t (i + 1) m s r

/-- Unit u is a RESUME that is not the one at the start of a generator expression. -/
def Traceable (u : Unit2) : Prop := u.1 = 128 ∧ u.2 % 8 ≠ 4
/-- k is the first unit for which this is so, or the number of units when there is none. Units are looked at one by one, cache entries too. -/
def FirstTraceable (units : List Unit2) (k : Nat) : Prop := k ≤ units.length ∧ (∀ u, units[k]? = some u → Traceable u) ∧ ∀ j, j < k → ∀ u, units[j]? = some u → ¬Traceable u
/-- How many kinds have bit b -/
def howMany (kinds : List Nat) (b : Nat → Bool) : Nat := (kinds.filter b).length

/-- r is what _PyCode_New() gives from the allocation on, for these parts. -/
def Made (init : O → Con O → St O S → Con O × St O S) (con : Con O) (s : St O S) (r : Option (Except Err O × St O S)) : Prop :=
  let q := W.newCode ((s.byt con.code).length / 2) s.out
  (q.1 = none → r = some (.error ("MemoryError", []), { s with out := q.2 })) ∧
  ∀ co, q.1 = some co → r = some (.ok co, (init co con { s with out := q.2 }).2)
end

structure Fns where
  consts : ∀ {O S : Type} [DecidableEq O], World O S → Nat → O → Option Bool → St O S → Res O S
  internCode : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Con O → St O S → Option (Except Err Unit × St O S)
  init : ∀ {O S : Type} [DecidableEq O], World O S → O → Con O → St O S → Con O × St O S
  new : ∀ {O S : Type} [DecidableEq O], World O S → Nat → Con O → St O S → Option (Except Err O × St O S)
  empty : ∀ {O S : Type} [DecidableEq O], World O S → Nat → List Nat → List Nat → Int → St O S → Option (Except Err O × St O S)
def fns : Fns := ⟨fun W => consts_ W, fun W => internCode_ W, fun W => init_ W, fun W => new_ W, fun W => empty_ W⟩

structure Law (F : Fns) : Prop where
  consts : ∀ {O S : Type} [DecidableEq O] (W : World O S) t m s, F.consts W 0 t m s = none ∧ ∀ n, Interned W (F.consts W n) t (s.tup t).length m s (F.consts W (n + 1) t m s)
  internCode : ∀ {O S : Type} [DecidableEq O] (W : World O S) depth (con : Con O) s, let r := F.internCode W depth con s
    (∀ e s1, W.strings con.names s = (.error e, s1) → r = some (.error e, s1)) ∧
    ∀ s1, W.strings con.names s = (.ok (), s1) →
      (F.consts W depth con.consts none s1 = none → r = none) ∧
      (∀ e m s2, F.consts W depth con.consts none s1 = some (.error e, m, s2) → r = some (.error e, s2)) ∧
      ∀ m s2, F.consts W depth con.consts none s1 = some (.ok (), m, s2) → r = some (W.strings con.lnames s2)
  init : ∀ {O S : Type} [DecidableEq O] (W : World O S) co (con : Con O) s k, (s.tup con.lnames).length = (s.byt con.lkinds).length → FirstTraceable (unitsOf (s.byt con.code)) k →
    let stacksize := if con.stacksize = 0 then 1 else con.stacksize
    let kinds := s.byt con.lkinds
    let file := W.intern con.filename s.out
    let name := W.intern con.name file.2
    let qualname := W.intern con.qualname name.2
    let units := unitsOf (s.byt con.code)
    F.init W co con s = ({ con with stacksize := stacksize }, W.notify .create co ⟨s.tup, s.byt, fun o => if o = co then some
      { consts := con.consts, names := con.names, exctable := con.exctable, flags := con.flags, argcount := con.argcount, posonly := con.posonly, kwonly := con.kwonly, stacksize := stacksize, firstlineno := con.firstlineno
        nlocalsplus := kinds.length, framesize := ((kinds.length + stacksize + 10 : Int) + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
        nlocals := howMany kinds (·.testBit 5), ncellvars := howMany kinds (·.testBit 6), nfreevars := howMany kinds fun k => k.testBit 7 && !k.testBit 6 && !k.testBit 5
        version := s.version, lnames := con.lnames, lkinds := con.lkinds, filename := file.1, name := name.1, qualname := qualname.1, linetable := con.linetable, extras := true
        firsttraceable := k, units := W.quicken units units.length (W.special qualname.2) con.flags } else s.code o,
      if s.version = 0 then 0 else (s.version + 1) % 4294967296, qualname.2⟩)
  new : ∀ {O S : Type} [DecidableEq O] (W : World O S) depth (con : Con O) s, let r := F.new W depth con s
    (F.internCode W depth con s = none → r = none) ∧
    (∀ e s1, F.internCode W depth con s = some (.error e, s1) → r = some (.error e, s1)) ∧
    ∀ s1, F.internCode W depth con s = some (.ok (), s1) →
      (W.ranges s1.out = true → Made W (F.init W) con s1 r) ∧
      (W.ranges s1.out = false → (∀ e s2, W.removeColumns con.linetable s1 = (.error e, s2) → r = some (.error e, s2)) ∧
        ∀ l s2, W.removeColumns con.linetable s1 = (.ok l, s2) → Made W (F.init W) { con with linetable := l } s2 r)
  empty : ∀ {O S : Type} [DecidableEq O] (W : World O S) depth filename funcname firstlineno s, let r := F.empty W depth filename funcname firstlineno s
    let fails (e : Err) (x : S) := r = some (.error e, { s with out := x })
    (∀ x, W.emptyTuple s.out = (none, x) → fails ("MemoryError", []) x) ∧
    ∀ nulltuple x1, W.emptyTuple s.out = (some nulltuple, x1) →
    (∀ e x, W.fromString funcname x1 = (.error e, x) → fails e x) ∧
    ∀ func x2, W.fromString funcname x1 = (.ok func, x2) →
    (∀ e x, W.decodeFS filename x2 = (.error e, x) → fails e x) ∧
    ∀ file x3, W.decodeFS filename x2 = (.ok file, x3) →
    (∀ x, W.newBytes [128, 0, 0, 0, 80, 0, 103, 1] x3 = (none, x) → fails ("MemoryError", []) x) ∧
    ∀ code x4, W.newBytes [128, 0, 0, 0, 80, 0, 103, 1] x3 = (some code, x4) →
    (∀ x, W.newBytes [235, 0] x4 = (none, x) → fails ("MemoryError", []) x) ∧
    ∀ lines x5, W.newBytes [235, 0] x4 = (some lines, x5) →
      r = F.new W depth ⟨file, func, func, 0, code, firstlineno, lines, nulltuple, nulltuple, nulltuple, W.noBytes, 0, 0, 0, 1, W.noBytes⟩
        ⟨fun o => if o = nulltuple then [] else s.tup o, fun o => if o = W.noBytes then [] else if o = lines then [235, 0] else if o = code then [128, 0, 0, 0, 80, 0, 103, 1] else s.byt o, s.code, s.version, x5⟩
end PyLean.CoreLibs.Cmk
