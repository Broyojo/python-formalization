import PyLean.CoreLibs.Bvl.Model

/-! What Py_BuildValue() and the functions that it calls give (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Bvl

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op Call cs b8)

variable {O S : Type}

/-! ### The format -/

/-- How many brackets are open behind the first i characters; one that closes nothing counts as -1. -/
def depth (f : T) (i : Nat) : Int := ((f.take i).countP (· ∈ ['(', '[', '{']) : Int) - (f.take i).countP (· ∈ [')', ']', '}'])
def ch (f : T) (i : Nat) : Char := f.getD i '\x00'
/-- The character i begins an item of the level where the counting began. -/
def Starts (f : T) (i : Nat) : Bool := depth f i = 0 && ch f i ∉ [')', ']', '}', '#', '&', ',', ':', ' ', '\t']
def CountAt (f : T) (e : Char) (s : St O S) (y : Int × St O S) : Prop :=
  let Stop (i : Nat) := depth f i ≤ 0 ∧ ch f i = e
  ∃ i, (∀ j, j < i → ¬Stop j ∧ ch f j ≠ '\x00') ∧ ((Stop i ∧ y = ((((List.range i).countP (Starts f) : Nat) : Int), s)) ∨ (¬Stop i ∧ ch f i = '\x00' ∧ y = (-1, s.setString "SystemError" (b8 "unmatched paren in format"))))
/-- p are the separators at the begin of the format, and g is what follows. -/
def EndAt (f : T) (e : Char) (s : St O S) (y : Bool × T × St O S) : Prop := ∀ p g, f = p ++ g → (∀ c ∈ p, c ∈ [' ', '\t', ',', ':']) → ch g 0 ∉ [' ', '\t', ',', ':'] →
  (ch g 0 = e → y = (true, if e = '\x00' then g else g.tail, s)) ∧ (ch g 0 ≠ e → y = (false, f, s.setString "SystemError" (b8 "Unmatched paren in format")))

structure Fns where
  count : ∀ {O S : Type}, T → Char → St O S → Int × St O S
  checkEnd : ∀ {O S : Type}, T → Char → St O S → Bool × T × St O S
  ignore : ∀ {O S : Type}, World O S → Cur O → Char → Nat → St O S → Cur O × St O S
  dict : ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Option O × Cur O × St O S
  list : ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Option O × Cur O × St O S
  stack : ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Bool × Cur O × St O S
  tuple : ∀ {O S : Type}, World O S → Cur O → Char → Int → St O S → Option O × Cur O × St O S
  value : ∀ {O S : Type}, World O S → Cur O → St O S → Option O × Cur O × St O S
  build : ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
  buildSizeT : ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
  va : ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
  vaSizeT : ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
  vaBuild : ∀ {O S : Type}, World O S → T → List (Arg O) → St O S → Option O × St O S
  vaStack : ∀ {O S : Type}, World O S → Int → T → List (Arg O) → St O S → Ptr × Option Int × St O S
def fns : Fns where
  count := count_
  checkEnd := checkEnd_
  ignore W := ignore_ W (mk_ W)
  dict W := dict_ W (mk_ W)
  list W := list_ W (mk_ W)
  stack W := stack_ W (mk_ W)
  tuple W := tuple_ W (mk_ W)
  value W := mk_ W
  build W := vaBuild_ W
  buildSizeT W := vaBuild_ W
  va W := vaBuild_ W
  vaSizeT W := vaBuild_ W
  vaBuild W := vaBuild_ W
  vaStack W := vaStack_ W

section
variable (F : Fns) (W : World O S)

/-! ### Several values -/

/-- n values are made in order, from the place i on, and `put` is done with each. -/
inductive Values (put : Nat → O → St O S → St O S) : Nat → Nat → Cur O → St O S → Cur O → St O S → Prop
  | done {i c s} : Values put i 0 c s c s
  | next {i n c s w c1 s1 c2 s2} : F.value W c s = (some w, c1, s1) → Values put (i + 1) n c1 (put i w s1) c2 s2 → Values put i (n + 1) c s c2 s2
/-- What n more values, and the end of the format of this level, give: ok and the place where the format was left -/
structure FillAt (put : Nat → O → St O S → St O S) (e : Char) (n : Nat) (c : Cur O) (s : St O S) (y : Bool × Cur O × St O S) : Prop where
  all : ∀ c1 s1, Values F W put 0 n c s c1 s1 → ∀ b f s2, F.checkEnd c1.f e s1 = (b, f, s2) → y = (b, ⟨f, c1.va⟩, s2)
  /-- The value i is NULL: the others are read all the same. -/
  fails : ∀ i c1 s1, i < n → Values F W put 0 i c s c1 s1 → ∀ c2 s2, F.value W c1 s1 = (none, c2, s2) → y = (false, F.ignore W c2 e (n - i - 1) s2)
/-- A new tuple or list, whose n places are filled -/
def SeqAt (new : Nat → Op O S O) (c : Cur O) (e : Char) (n : Int) (s : St O S) (y : Option O × Cur O × St O S) : Prop :=
  (n < 0 → y = (none, c, s)) ∧ ∀ k : Nat, n = k → Call (new k s) (fun s => y = (none, F.ignore W c e k s)) fun v s =>
    ∃ r, FillAt F W (W.put v) e k c s r ∧ y = (if r.1 = true then some v else none, r.2)
/-- n pairs are made in order and put into the dict. -/
inductive Pairs (d : O) : Nat → Cur O → St O S → Cur O → St O S → Prop
  | done {c s} : Pairs d 0 c s c s
  | next {n c s k c1 s1 v c2 s2 s3 c4 s4} : F.value W c s = (some k, c1, s1) → F.value W c1 s1 = (some v, c2, s2) → W.setItem d k v s2 = (.ok (), s3) → Pairs d n c2 s3 c4 s4 → Pairs d (n + 1) c s c4 s4
structure PairsAt (d : O) (e : Char) (n : Nat) (c : Cur O) (s : St O S) (y : Option O × Cur O × St O S) : Prop where
  all : ∀ c1 s1, Pairs F W d n c s c1 s1 → ∀ b f s2, F.checkEnd c1.f e s1 = (b, f, s2) → y = (if b = true then some d else none, ⟨f, c1.va⟩, s2)
  /-- i pairs are in the dict: the key is NULL, the value is, or PyDict_SetItem() fails; what is left of the 2 * n values is read all the same. -/
  key : ∀ i c1 s1, i < n → Pairs F W d i c s c1 s1 → ∀ c2 s2, F.value W c1 s1 = (none, c2, s2) → y = (none, F.ignore W c2 e (2 * n - 2 * i - 1) s2)
  value : ∀ i c1 s1, i < n → Pairs F W d i c s c1 s1 → ∀ k c2 s2, F.value W c1 s1 = (some k, c2, s2) → ∀ c3 s3, F.value W c2 s2 = (none, c3, s3) → y = (none, F.ignore W c3 e (2 * n - 2 * i - 2) s3)
  item : ∀ i c1 s1, i < n → Pairs F W d i c s c1 s1 → ∀ k c2 s2, F.value W c1 s1 = (some k, c2, s2) → ∀ v c3 s3, F.value W c2 s2 = (some v, c3, s3) →
    ∀ x s4, W.setItem d k v s3 = (.error x, s4) → y = (none, F.ignore W c3 e (2 * n - 2 * i - 2) { s4 with cur := some x })
structure DictAt (c : Cur O) (e : Char) (n : Int) (s : St O S) (y : Option O × Cur O × St O S) : Prop where
  bad : n < 0 → y = (none, c, s)
  odd : 0 ≤ n → n % 2 = 1 → y = (none, F.ignore W c e n.toNat (s.setString "SystemError" (b8 "Bad dict format")))
  even : ∀ k : Nat, n = 2 * k → Call (W.newDict s) (fun s => y = (none, F.ignore W c e (2 * k) s)) fun d s => PairsAt F W d e k c s y
/-- n values are read and dropped; each is made with no exception set, and behind it the one from before is set again. t is the tuple that takes them, if there was memory for it. -/
inductive Dropped (t : Option O) : Nat → Nat → Cur O → St O S → Cur O → St O S → Prop
  | done {i c s} : Dropped t i 0 c s c s
  | null {i n c s c1 s1 c2 s2} : F.value W c { s with cur := none } = (none, c1, s1) → Dropped t (i + 1) n c1 { s1 with cur := s.cur } c2 s2 → Dropped t i (n + 1) c s c2 s2
  | value {i n c s w c1 s1 c2 s2} : F.value W c { s with cur := none } = (some w, c1, s1) →
      Dropped t (i + 1) n c1 (match t with | some t => W.put t i w { s1 with cur := s.cur } | none => { s1 with cur := s.cur }) c2 s2 → Dropped t i (n + 1) c s c2 s2
/-- The exception stays the one that was set, unless there is no memory for the tuple or the format does not end here. -/
def IgnoreAt (c : Cur O) (e : Char) (n : Nat) (s : St O S) (y : Cur O × St O S) : Prop :=
  let Rest (t : Option O) (s : St O S) := ∃ c1 s1, Dropped F W t 0 n c s c1 s1 ∧ ∀ b f s2, F.checkEnd c1.f e s1 = (b, f, s2) → y = (⟨f, c1.va⟩, s2)
  Call (W.newTuple n s) (Rest none) fun t => Rest (some t)

/-! ### One value -/

/-- The new object, or NULL with its exception; c is where the format and the arguments are left. -/
def Made (r : Except (Exc O) O × St O S) (c : Cur O) (y : Option O × Cur O × St O S) : Prop := Call r (fun s => y = (none, c, s)) fun o s => y = (some o, c, s)
/-- The units for an int, with the bits and the lowest number of the C type that is read -/
def ints : List (Char × Nat × Int) := [('b', 32, -2147483648), ('B', 32, -2147483648), ('h', 32, -2147483648), ('i', 32, -2147483648), ('H', 32, 0), ('I', 32, 0),
  ('n', 64, -9223372036854775808), ('l', 64, -9223372036854775808), ('k', 64, 0), ('L', 64, -9223372036854775808), ('K', 64, 0)]
/-- A text of the argument p: None for NULL, all up to the NUL, or with '#' the number of characters that stands in the next argument, where a negative one means up to the NUL; `long` is the text for one that is too long. -/
def TextAt (p : Option (List Nat)) (make : List Nat → Op O S O) (long : Option String) (g : T) (va : List (Arg O)) (s : St O S) (y : Option O × Cur O × St O S) : Prop :=
  let Up (b : List Nat) (c : Cur O) := ∀ a, a <+: b → 0 ∉ a → (a = b ∨ a ++ [0] <+: b) → (∀ t, long = some t → 2 ^ 63 ≤ a.length → y = (none, c, s.setString "OverflowError" (b8 t))) ∧ (long = none ∨ a.length < 2 ^ 63 → Made (make a s) c y)
  (ch g 0 ≠ '#' → (p = none → y = (some W.none, ⟨g, va⟩, s)) ∧ ∀ b, p = some b → Up b ⟨g, va⟩) ∧
  (∀ g', g = '#' :: g' → ∀ n va', va = .int n :: va' → -2 ^ 63 ≤ n → n < 2 ^ 63 → (p = none → y = (some W.none, ⟨g', va'⟩, s)) ∧ ∀ b, p = some b → (n < 0 → Up b ⟨g', va'⟩) ∧ (0 ≤ n → Made (make (b.take n.toNat) s) ⟨g', va'⟩ y))
/-- What do_mkvalue() gives when c is the character that is read, g what stands behind it -/
structure ValueAt (c : Char) (g : T) (va : List (Arg O)) (s : St O S) (y : Option O × Cur O × St O S) : Prop where
  separator : c ∈ [':', ',', ' ', '\t'] → y = F.value W ⟨g, va⟩ s
  tuple : c = '(' → ∀ n s1, F.count g ')' s = (n, s1) → y = F.tuple W ⟨g, va⟩ ')' n s1
  list : c = '[' → ∀ n s1, F.count g ']' s = (n, s1) → y = F.list W ⟨g, va⟩ ']' n s1
  dict : c = '{' → ∀ n s1, F.count g '}' s = (n, s1) → y = F.dict W ⟨g, va⟩ '}' n s1
  /-- the number of the C type that has the same low bits as the argument -/
  int : ∀ t ∈ ints, c = t.1 → ∀ n va', va = .int n :: va' → ∃ m, t.2.2 ≤ m ∧ m < t.2.2 + 2 ^ t.2.1 ∧ (m - n) % 2 ^ t.2.1 = 0 ∧ Made (W.long m s) ⟨g, va'⟩ y
  float : c = 'f' ∨ c = 'd' → ∀ x va', va = .flt x :: va' → Made (W.float x s) ⟨g, va'⟩ y
  complex : c = 'D' → ∀ x z va', va = .cplx x z :: va' → Made (W.complex x z s) ⟨g, va'⟩ y
  char : c = 'c' → ∀ n va', va = .int n :: va' → Made (W.bytes [(n % 256).toNat] s) ⟨g, va'⟩ y
  ordinal : c = 'C' → ∀ n va', va = .int n :: va' → -2147483648 ≤ n → n ≤ 2147483647 → Made (W.ordinal n s) ⟨g, va'⟩ y
  bool : c = 'p' → ∀ n va', va = .int n :: va' → -2147483648 ≤ n → n ≤ 2147483647 → y = (some (W.bool (n ≠ 0)), ⟨g, va'⟩, s)
  utf8 : c ∈ ['s', 'z', 'U'] → ∀ p va', va = .str p :: va' → TextAt W p W.str (some "string too long for Python string") g va' s y
  wide : c = 'u' → ∀ p va', va = .wide p :: va' → TextAt W p W.wide none g va' s y
  bytes : c = 'y' → ∀ p va', va = .str p :: va' → TextAt W p W.bytes (some "string too long for Python bytes") g va' s y
  /-- O and S make a new reference to the object, N takes the one that is given. -/
  object : c ∈ ['O', 'S', 'N'] → ch g 0 ≠ '&' → ∀ p va', va = .obj p :: va' → (∀ o, p = some o → y = (some o, ⟨g, va'⟩, if c = 'N' then s else W.incref o s)) ∧
    (p = none → (s.cur ≠ none → y = (none, ⟨g, va'⟩, s)) ∧ (s.cur = none → y = (none, ⟨g, va'⟩, s.setString "SystemError" (b8 "NULL object passed to Py_BuildValue"))))
  convert : c ∈ ['O', 'S', 'N'] → ∀ g', g = '&' :: g' → ∀ f a va', va = .conv f :: .int a :: va' → y = ((W.convert f a s).1, ⟨g', va'⟩, (W.convert f a s).2)
  other : c ∉ "([{:, \tbBhiHInlkLKfdDcCpszUuyOSN".toList → y = (none, ⟨g, va⟩, s.setString "SystemError" (b8 "bad format char passed to Py_BuildValue"))

/-! ### The whole -/
structure BuildAt (f : T) (va : List (Arg O)) (s : St O S) (y : Option O × St O S) : Prop where
  bad : ∀ n s1, F.count f '\x00' s = (n, s1) → n < 0 → y = (none, s1)
  empty : ∀ s1, F.count f '\x00' s = (0, s1) → y = (some W.none, s1)
  one : ∀ s1, F.count f '\x00' s = (1, s1) → ∀ v c s2, F.value W ⟨f, va⟩ s1 = (v, c, s2) → y = (v, s2)
  more : ∀ n s1, F.count f '\x00' s = (n, s1) → 1 < n → ∀ v c s2, F.tuple W ⟨f, va⟩ '\x00' n s1 = (v, c, s2) → y = (v, s2)
/-- The array: the given one when it has the places, else a new one; `*p_nargs` is written with 0 for a format that cannot be counted and with the number of the values after a success, and is left as it is after another failure. -/
structure StackAt (len : Int) (f : T) (va : List (Arg O)) (s : St O S) (y : Ptr × Option Int × St O S) : Prop where
  bad : ∀ n s1, F.count f '\x00' s = (n, s1) → n < 0 → y = (.null, some 0, s1)
  empty : ∀ s1, F.count f '\x00' s = (0, s1) → y = (.small, some 0, s1)
  memory : ∀ n s1, F.count f '\x00' s = (n, s1) → 0 < n → len < n → W.alloc (n.toNat * 8) s1 = false → y = (.null, none, s1.format "MemoryError" [])
  fails : ∀ n s1, F.count f '\x00' s = (n, s1) → 0 < n → n ≤ len ∨ W.alloc (n.toNat * 8) s1 = true → ∀ c s2, F.stack W ⟨f, va⟩ '\x00' n s1 = (false, c, s2) → y = (.null, none, s2)
  good : ∀ n s1, F.count f '\x00' s = (n, s1) → 0 < n → n ≤ len ∨ W.alloc (n.toNat * 8) s1 = true → ∀ c s2, F.stack W ⟨f, va⟩ '\x00' n s1 = (true, c, s2) → y = (if n ≤ len then .small else .fresh, some n, s2)
end

structure Law (F : Fns) : Prop where
  count : ∀ {O S : Type} f e (s : St O S), CountAt f e s (F.count f e s)
  checkEnd : ∀ {O S : Type} f e (s : St O S), e ∉ [' ', '\t', ',', ':'] → EndAt f e s (F.checkEnd f e s)
  ignore : ∀ {O S : Type} (W : World O S) c e n s, IgnoreAt F W c e n s (F.ignore W c e n s)
  dict : ∀ {O S : Type} (W : World O S) c e n s, DictAt F W c e n s (F.dict W c e n s)
  list : ∀ {O S : Type} (W : World O S) c e n s, SeqAt F W W.newList c e n s (F.list W c e n s)
  /-- the array is the targets 0, 1 and so on of the state. -/
  stack : ∀ {O S : Type} (W : World O S) c e n s, (n < 0 → F.stack W c e n s = (false, c, s)) ∧ ∀ k : Nat, n = k → FillAt F W (fun i w s => s.put i (.obj w)) e k c s (F.stack W c e n s)
  tuple : ∀ {O S : Type} (W : World O S) c e n s, SeqAt F W W.newTuple c e n s (F.tuple W c e n s)
  value : ∀ {O S : Type} (W : World O S) c s, ValueAt F W (ch c.f 0) c.f.tail c.va s (F.value W c s)
  build : ∀ {O S : Type} (W : World O S) f va s, BuildAt F W f va s (F.build W f va s)
  buildSizeT : ∀ {O S : Type} (W : World O S) f va s, BuildAt F W f va s (F.buildSizeT W f va s)
  va : ∀ {O S : Type} (W : World O S) f va s, BuildAt F W f va s (F.va W f va s)
  vaSizeT : ∀ {O S : Type} (W : World O S) f va s, BuildAt F W f va s (F.vaSizeT W f va s)
  vaBuild : ∀ {O S : Type} (W : World O S) f va s, BuildAt F W f va s (F.vaBuild W f va s)
  vaStack : ∀ {O S : Type} (W : World O S) len f va s, StackAt F W len f va s (F.vaStack W len f va s)
end PyLean.CoreLibs.Bvl
