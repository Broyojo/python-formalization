import PyLean.CoreLibs.Ckc.Model

/-! What the functions of Ckc give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Ckc
open PyLean.CoreLibs.Flp (T cs)

section
variable {O F E S : Type}
/-- An exception ends it; else it goes on. -/
def after {α β : Type} (r : Except E α × S) (k : α → S → Except E β × S) : Except E β × S := match r with
  | (.error e, s) => (.error e, s)
  | (.ok a, s) => k a s
/-- The calls for the items in order, up to the first exception -/
def each {α β : Type} (f : α → Op E S β) : List α → Op E S (List β)
  | [], s => (.ok [], s)
  | a :: l, s => after (f a s) fun b s => after (each f l s) fun bs s => (.ok (b :: bs), s)
/-- -0.0 -/
def minus : Dbl := ⟨2 ^ 63, by decide⟩
/-- One test after another, up to the first that says no or raises -/
def all : List (Op E S Bool) → Op E S Bool
  | [], s => (.ok true, s)
  | t :: l, s => after (t s) fun b s => if b = true then all l s else (.ok false, s)
/-- A test that asks nothing -/
def plain (b : Bool) : Op E S Bool := fun s => (.ok b, s)
/-- The code units where an instruction begins: behind each its cache entries are left out. -/
def begins (caches : Nat → Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, u :: l => u :: begins caches n (l.drop (caches u.1))
def code (W : World O F E S) (c : Code O) : List (Nat × Nat) := begins W.caches c.units.length c.units
/-- What two code objects are compared by, in this order; key is for the constants. -/
def tests (W : World O F E S) (key : Const O → Op E S (Key O F)) (a b : Code O) : List (Op E S Bool) := [
  W.eq a.name b.name, plain (decide (a.argcount = b.argcount)), plain (decide (a.posonlyargcount = b.posonlyargcount)), plain (decide (a.kwonlyargcount = b.kwonlyargcount)), plain (decide (a.flags = b.flags)),
  plain (decide (a.firstlineno = b.firstlineno)), plain (decide (a.units.length = b.units.length)), plain (decide (code W a = code W b)),
  fun s => after (key a.consts s) fun x s => after (key b.consts s) fun y s => W.eqKey x y s,
  W.eq a.names b.names, W.eq a.localsplusnames b.localsplusnames, W.eq a.linetable b.linetable, W.eq a.exceptiontable b.exceptiontable]
/-- One number goes into the hash: xor with its 64 bits, times 1000003, in 64 bits. -/
def mix (h : Nat) (x : Int) : Nat := (h ^^^ (x % 2 ^ 64).toNat) * 1000003 % 2 ^ 64
/-- One number after another -/
def mixed (l : List Int) (h : Nat) : Nat := l.foldl mix h
/-- 64 bits as a Py_hash_t, with -2 for -1 -/
def asHash (h : Nat) : Int := if h = 2 ^ 64 - 1 then -2 else if h < 2 ^ 63 then h else h - 2 ^ 64
end

structure Fns where
  constantKey : ∀ {O F E S : Type}, World O F E S → Const O → Op E S (Key O F)
  richcompare : ∀ {O F E S : Type}, World O F E S → Option (Code O) → Option (Code O) → Nat → S → Except E Ans × S
  hash : ∀ {O F E S : Type}, World O F E S → Code O → S → Except E Int × S
  repr : T → Option T → T → Int → T
def fns : Fns := ⟨constantKey_, richcompare_, hash_, repr_⟩

/-- The key of each kind of constant -/
structure KeyLaw {O F E S : Type} (W : World O F E S) (key : Const O → Op E S (Key O F)) : Prop where
  one : ∀ o s, key (.one o) s = (.ok (.same o), s)
  typed : ∀ o s, key (.typed o) s = (.ok (.typed o none), s)
  float : ∀ o d s, key (.float o d) s = (.ok (.typed o (if d = minus then some .none else none)), s)
  complex : ∀ o re im s, key (.complex o re im) s = (.ok (.typed o (if im = minus then some (if re = minus then .true else .false) else if re = minus then some .none else none)), s)
  tuple : ∀ o l s, key (.tuple o l) s = after (each key l s) fun ks s => (.ok (.tuple ks o), s)
  fset : ∀ o l s, key (.fset o l) s = after (each key l s) fun ks s => after (W.frozenset ks s) fun f s => (.ok (.fset f o), s)
  slice : ∀ o a b c s, key (.slice o a b c) s = after (key a s) fun a s => after (key b s) fun b s => after (key c s) fun c s => (.ok (.slice a b c o), s)
  other : ∀ o s, key (.other o) s = (.ok (.id o), s)
structure Law (F : Fns) : Prop where
  constantKey : ∀ {O F' E S : Type} (W : World O F' E S), KeyLaw W (F.constantKey W)
  richcompare : ∀ {O F' E S : Type} (W : World O F' E S) (a b : Option (Code O)) op s, (op ≠ 2 ∧ op ≠ 3 ∨ a = none ∨ b = none → F.richcompare W a b op s = (.ok .notImplemented, s)) ∧
    ∀ x y, a = some x → b = some y → (op = 2 → F.richcompare W a b op s = after (all (tests W (F.constantKey W) x y) s) fun r s => (.ok (.bool r), s)) ∧
      (op = 3 → F.richcompare W a b op s = after (all (tests W (F.constantKey W) x y) s) fun r s => (.ok (.bool !r), s))
  hash : ∀ {O F' E S : Type} (W : World O F' E S) (c : Code O) s, F.hash W c s = after (each W.hash [c.name, c.consts.obj, c.names, c.localsplusnames, c.linetable, c.exceptiontable] s) fun hs s =>
    (.ok (asHash (mixed (hs ++ [c.argcount, c.posonlyargcount, c.kwonlyargcount, c.flags, c.firstlineno, (c.units.length : Int)] ++ (code W c).flatMap fun u => [(u.1 : Int), (u.2 : Int)]) 20221211)), s)
  repr : ∀ name filename address line, F.repr name filename address line =
    cs "<code object " ++ name ++ cs " at " ++ address ++ cs ", file " ++ (match filename with | some f => cs "\"" ++ f ++ cs "\"" | none => cs "???") ++ cs ", line " ++ int (if line = 0 then -1 else line) ++ cs ">"
end PyLean.CoreLibs.Ckc
