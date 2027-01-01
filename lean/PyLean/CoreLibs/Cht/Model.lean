/-! The hash table of C, Python/hashtable.c:58-424, CPython 3.15.2, as it is written when NDEBUG is set. Keys are pointers of a type K, told apart by `=`; values are of a type V, NULL too; S is everything that the functions of the caller may change. A table has nbuckets lists of entries, and the head of a list is its first element. -/

namespace PyLean.CoreLibs.Cht

structure Ent (K V : Type) where
  hash : Nat
  key : K
  val : V
  deriving DecidableEq
/-- A block of memory that is given back: the table, an array with n buckets, an entry -/
inductive Blk (K V : Type) | table | buckets (n : Nat) | entry (e : Ent K V)
  deriving DecidableEq
structure Alloc (K V S : Type) where
  malloc : Nat → S → Bool × S
  free : Blk K V → S → S
/-- hash_func: _Py_hashtable_hash_ptr(), or another one -/
inductive HashFn (K S : Type) | ptr | other (f : K → S → Nat × S)
/-- compare_func: _Py_hashtable_compare_direct(), or another one -/
inductive CmpFn (K S : Type) | direct | other (f : K → K → S → Int × S)
structure Tab (K V S : Type) where
  nentries : Nat
  nbuckets : Nat
  buckets : List (List (Ent K V))
  /-- get_entry_func is _Py_hashtable_get_entry_ptr() -/
  ptr : Bool
  hash : HashFn K S
  cmp : CmpFn K S
  dropKey : Option (K → S → S)
  dropVal : Option (V → S → S)
  alloc : Alloc K V S
/-- The address of a key, and PyMem_Malloc() with PyMem_Free() -/
structure World (K V S : Type) where
  addr : K → Nat
  mem : Alloc K V S

/-! ### The numbers of C: size_t has 64 bits, and the limits are computed in float and double -/
/-- n / 2^e, rounded to the next whole number, a half to the even one -/
def halfEven (a b : Nat) : Nat := if b < 2 * (a % b) ∨ (2 * (a % b) = b ∧ a / b % 2 = 1) then a / b + 1 else a / b
/-- (float)n -/
def f24 (n : Nat) : Nat := if n < 2 ^ 24 then n else halfEven n (2 ^ (n.log2 - 23)) * 2 ^ (n.log2 - 23)
/-- (float)n / (float)b < 0.10, for a power of two b, where the quotient is exact; 0.10 is 0x1999999999999a / 2^56 -/
def low (n b : Nat) : Bool := decide (f24 n * 2 ^ 56 < 0x1999999999999a * b)
/-- (float)n / (float)b > 0.50 -/
def high (n b : Nat) : Bool := decide (b < 2 * f24 n)
/-- a / b as a double, without what is behind the point -/
def quot (a b : Nat) : Nat := let l := (a / b).log2; if l ≤ 52 then halfEven (a * 2 ^ (52 - l)) b / 2 ^ (52 - l) else halfEven a (b * 2 ^ (l - 52)) * 2 ^ (l - 52)
/-- (size_t)(n * 2.0 / (0.10 + 0.50)), for n below 2^53; the sum is 5404319552844595 / 2^53 -/
def grow (n : Nat) : Nat := quot (2 * n * 2 ^ 53) 5404319552844595

/-! ### The lists -/
def init_ {A : Type} (_ : List A) : List A := []
def prepend_ {A : Type} (l : List A) (x : A) : List A := x :: l
/-- _Py_slist_remove() (:82-89): the item at i, and the one at prev in front of it -/
def remove_ {A : Type} (l : List A) (prev : Option Nat) (i : Nat) : List A := match prev with
  | some p => l.take (p + 1) ++ l.drop (i + 1)
  | none => l.drop (i + 1)

/-! ### The table -/
/-- _Py_HashPointerRaw(): the address turned right by 4 bits -/
def hashPtr_ (a : Nat) : Nat := (a >>> 4 ||| a <<< 60) % 2 ^ 64
def compareDirect_ {K : Type} [DecidableEq K] (a b : K) : Int := if a = b then 1 else 0
/-- The loop of round_size(); `none` is a loop without an end -/
def double_ (s : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, i => if i < s then double_ s n (i * 2 % 2 ^ 64) else some i
def roundSize_ (s : Nat) : Option Nat := if s < 16 then some 16 else double_ s 65 1
section
variable {K V S : Type} [DecidableEq K] (W : World K V S)
def size_ (t : Tab K V S) : Nat := (80 + t.nbuckets * 8 + t.nentries * 32) % 2 ^ 64
def len_ (t : Tab K V S) : Nat := t.nentries
def callHash (h : HashFn K S) (k : K) (s : S) : Nat × S := match h with | .ptr => (hashPtr_ (W.addr k), s) | .other f => f k s
def callCmp (c : CmpFn K S) (a b : K) (s : S) : Int × S := match c with | .direct => (compareDirect_ a b, s) | .other f => f a b s
def bucket (t : Tab K V S) (h : Nat) : List (Ent K V) := t.buckets[h &&& (t.nbuckets - 1)]?.getD []
/-- The walk of _Py_hashtable_get_entry_generic() and _Py_hashtable_steal(): the place and the entry -/
def walk_ (c : CmpFn K S) (k : K) (h : Nat) : List (Ent K V) → Nat → S → Option (Nat × Ent K V) × S
  | [], _, s => (none, s)
  | e :: l, i, s => if e.hash = h then (let r := callCmp c k e.key s; if r.1 ≠ 0 then (some (i, e), r.2) else walk_ c k h l (i + 1) r.2) else walk_ c k h l (i + 1) s
/-- _Py_hashtable_get_entry_generic() (:140-155) -/
def getGeneric_ (t : Tab K V S) (k : K) (s : S) : Option (Ent K V) × S :=
  let h := callHash W t.hash k s
  let r := walk_ t.cmp k h.1 (bucket t h.1) 0 h.2
  (r.1.map (·.2), r.2)
def walkPtr_ (k : K) : List (Ent K V) → Option (Ent K V)
  | [] => none
  | e :: l => if e.key = k then some e else walkPtr_ k l
/-- _Py_hashtable_get_entry_ptr() (:162-178) -/
def getPtr_ (t : Tab K V S) (k : K) : Option (Ent K V) := walkPtr_ k (bucket t (hashPtr_ (W.addr k)))
/-- _Py_hashtable_get() (:255-264) -/
def get_ (t : Tab K V S) (k : K) (s : S) : Option V × S :=
  let r : Option (Ent K V) × S := if t.ptr then (getPtr_ W t k, s) else getGeneric_ W t k s
  match r with
  | (some e, s) => (some e.val, s)
  | (none, s) => (none, s)
/-- hashtable_rehash() (:290-319), with the new size -/
def rehashTo_ (t : Tab K V S) (size : Option Nat) (s : S) : Option ((Int × Tab K V S) × S) := match size with
  | none => none
  | some n => if n = t.nbuckets then some ((0, t), s) else match t.alloc.malloc (n * 8) s with
    | (false, s) => some ((-1, t), s)
    | (true, s) =>
      let move (bs : List (List (Ent K V))) (e : Ent K V) : List (List (Ent K V)) := bs.modify (e.hash &&& (n - 1)) (prepend_ · e)
      let bs := t.buckets.foldl (fun bs l => l.foldl move bs) (List.replicate n [])
      some ((0, { t with nbuckets := n, buckets := bs }), t.alloc.free (.buckets t.nbuckets) s)
/-- hashtable_rehash() (:287-319) -/
def rehash_ (t : Tab K V S) (s : S) : Option ((Int × Tab K V S) × S) := rehashTo_ t (roundSize_ (grow t.nentries)) s
/-- _Py_hashtable_steal() (:182-213) -/
def steal_ (t : Tab K V S) (k : K) (s : S) : Option ((Option V × Tab K V S) × S) :=
  let h := callHash W t.hash k s
  match walk_ t.cmp k h.1 (bucket t h.1) 0 h.2 with
  | (none, s) => some ((none, t), s)
  | (some (i, e), s) =>
    let t := { t with buckets := t.buckets.modify (h.1 &&& (t.nbuckets - 1)) fun l => remove_ l (if i = 0 then none else some (i - 1)) i, nentries := t.nentries - 1 }
    let s := t.alloc.free (.entry e) s
    if low t.nentries t.nbuckets then (rehash_ t s).map fun r => ((some e.val, r.1.2), r.2) else some ((some e.val, t), s)
/-- _Py_hashtable_set() (:217-251) -/
def set_ (t : Tab K V S) (k : K) (v : V) (s : S) : Option ((Int × Tab K V S) × S) := match t.alloc.malloc 32 s with
  | (false, s) => some ((-1, t), s)
  | (true, s) =>
    let h := callHash W t.hash k s
    let e : Ent K V := ⟨h.1, k, v⟩
    let t1 := { t with nentries := t.nentries + 1 }
    let put (t : Tab K V S) (s : S) : Option ((Int × Tab K V S) × S) := some ((0, { t with buckets := t.buckets.modify (e.hash &&& (t.nbuckets - 1)) (prepend_ · e) }), s)
    if high t1.nentries t1.nbuckets then match rehash_ t1 h.2 with
      | none => none
      | some ((i, t2), s) => if i < 0 then some ((-1, { t2 with nentries := t2.nentries - 1 }), t2.alloc.free (.entry e) s) else put t2 s
    else put t1 h.2
/-- The inner loop of _Py_hashtable_foreach(), with func for the table and user_data -/
def each_ (f : K → V → S → Int × S) : List (Ent K V) → S → Int × S
  | [], s => (0, s)
  | e :: l, s => let r := f e.key e.val s; if r.1 ≠ 0 then r else each_ f l r.2
/-- _Py_hashtable_foreach() (:268-283) over the buckets -/
def foreachIn_ (f : K → V → S → Int × S) : List (List (Ent K V)) → S → Int × S
  | [], s => (0, s)
  | l :: bs, s => let r := each_ f l s; if r.1 ≠ 0 then r else foreachIn_ f bs r.2
def foreach_ {U : Type} (t : Tab K V S) (f : Tab K V S → K → V → Option U → S → Int × S) (u : Option U) (s : S) : Int × S := foreachIn_ (fun k v => f t k v u) t.buckets s
/-- _Py_hashtable_new_full() (:323-366); NULL is `none` -/
def newFull_ (h : HashFn K S) (c : CmpFn K S) (dk : Option (K → S → S)) (dv : Option (V → S → S)) (a : Option (Alloc K V S)) (s : S) : Option (Tab K V S) × S :=
  let a := a.getD W.mem
  match a.malloc 80 s with
  | (false, s) => (none, s)
  | (true, s) => match a.malloc 128 s with
    | (false, s) => (none, a.free .table s)
    | (true, s) => (some { nentries := 0, nbuckets := 16, buckets := List.replicate 16 [], ptr := (match h, c with | .ptr, .direct => true | _, _ => false), hash := h, cmp := c, dropKey := dk, dropVal := dv, alloc := a }, s)
/-- _Py_hashtable_new() (:370-375) -/
def new_ (h : HashFn K S) (c : CmpFn K S) (s : S) : Option (Tab K V S) × S := newFull_ W h c none none none s
/-- _Py_hashtable_destroy_entry() (:379-388) -/
def destroyEntry_ (t : Tab K V S) (e : Ent K V) (s : S) : S :=
  let s := match t.dropKey with | some f => f e.key s | none => s
  let s := match t.dropVal with | some f => f e.val s | none => s
  t.alloc.free (.entry e) s
/-- _Py_hashtable_clear() (:392-407) -/
def clear_ (t : Tab K V S) (s : S) : Option (Tab K V S × S) :=
  let r : List (List (Ent K V)) × S := t.buckets.foldl (fun r l => (r.1 ++ [init_ l], l.foldl (fun s e => destroyEntry_ t e s) r.2)) ([], s)
  (rehash_ { t with buckets := r.1, nentries := 0 } r.2).map fun r => (r.1.2, r.2)
/-- _Py_hashtable_destroy() (:411-424) -/
def destroy_ (t : Tab K V S) (s : S) : S := t.alloc.free .table (t.alloc.free (.buckets t.nbuckets) (t.buckets.foldl (fun s l => l.foldl (fun s e => destroyEntry_ t e s) s) s))
end
end PyLean.CoreLibs.Cht
