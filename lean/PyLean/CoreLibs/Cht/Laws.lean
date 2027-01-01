import PyLean.CoreLibs.Cht.Model

/-! What the functions of Python/hashtable.c do (CPython 3.15.2). -/

namespace PyLean.CoreLibs.Cht

structure Fns where
  init : ∀ {A : Type}, List A → List A
  prepend : ∀ {A : Type}, List A → A → List A
  remove : ∀ {A : Type}, List A → Option Nat → Nat → List A
  hashPtr : Nat → Nat
  compareDirect : ∀ {K : Type} [DecidableEq K], K → K → Int
  roundSize : Nat → Option Nat
  size : ∀ {K V S : Type}, Tab K V S → Nat
  len : ∀ {K V S : Type}, Tab K V S → Nat
  getGeneric : ∀ {K V S : Type} [DecidableEq K], World K V S → Tab K V S → K → S → Option (Ent K V) × S
  getPtr : ∀ {K V S : Type} [DecidableEq K], World K V S → Tab K V S → K → Option (Ent K V)
  get : ∀ {K V S : Type} [DecidableEq K], World K V S → Tab K V S → K → S → Option V × S
  rehash : ∀ {K V S : Type}, Tab K V S → S → Option ((Int × Tab K V S) × S)
  steal : ∀ {K V S : Type} [DecidableEq K], World K V S → Tab K V S → K → S → Option ((Option V × Tab K V S) × S)
  set : ∀ {K V S : Type}, World K V S → Tab K V S → K → V → S → Option ((Int × Tab K V S) × S)
  foreach : ∀ {K V S U : Type}, Tab K V S → (Tab K V S → K → V → Option U → S → Int × S) → Option U → S → Int × S
  newFull : ∀ {K V S : Type}, World K V S → HashFn K S → CmpFn K S → Option (K → S → S) → Option (V → S → S) → Option (Alloc K V S) → S → Option (Tab K V S) × S
  new : ∀ {K V S : Type}, World K V S → HashFn K S → CmpFn K S → S → Option (Tab K V S) × S
  destroyEntry : ∀ {K V S : Type}, Tab K V S → Ent K V → S → S
  clear : ∀ {K V S : Type}, Tab K V S → S → Option (Tab K V S × S)
  destroy : ∀ {K V S : Type}, Tab K V S → S → S
def fns : Fns := ⟨init_, prepend_, remove_, hashPtr_, compareDirect_, roundSize_, size_, len_, getGeneric_, getPtr_, get_, rehash_, steal_, set_, foreach_, newFull_, new_, destroyEntry_, clear_, destroy_⟩

section
variable {K V S : Type}
/-- The first entry of a list with the hash h whose key the comparison of k calls equal. k' gets what is in front of it, the entry and what is behind it; only entries with the hash h are compared, and none after it. -/
def Search (cmp : K → S → Int × S) (h : Nat) (null : S → Prop) (found : List (Ent K V) → Ent K V → List (Ent K V) → S → Prop) : List (Ent K V) → List (Ent K V) → S → Prop
  | _, [], s => null s
  | front, e :: l, s => (e.hash = h → ((cmp e.key s).1 ≠ 0 → found front e l (cmp e.key s).2) ∧ ((cmp e.key s).1 = 0 → Search cmp h null found (front ++ [e]) l (cmp e.key s).2)) ∧ (e.hash ≠ h → Search cmp h null found (front ++ [e]) l s)
variable (F : Fns) (W : World K V S)
/-- The hash of a key -/
def HashOf (h : HashFn K S) (k : K) (s : S) (next : Nat → S → Prop) : Prop := (h = .ptr → next (F.hashPtr (W.addr k)) s) ∧ ∀ f, h = .other f → next (f k s).1 (f k s).2
/-- The comparison of k with the key of an entry -/
def CmpOf [DecidableEq K] (c : CmpFn K S) (k : K) (next : (K → S → Int × S) → Prop) : Prop := (c = .direct → next fun a s => (F.compareDirect k a, s)) ∧ ∀ f, c = .other f → next (f k)
/-- The number of the bucket for a hash -/
def place (t : Tab K V S) (h : Nat) : Nat := h &&& (t.nbuckets - 1)
/-- hashtable_rehash() for a new size: every entry goes to the bucket of its hash. The entries of a bucket are in the order of the old buckets, the last one first. -/
def RehashTo (t : Tab K V S) (s : S) (r : Option ((Int × Tab K V S) × S)) (size : Option Nat) : Prop :=
  (size = none → r = none) ∧ ∀ n, size = some n →
    (n = t.nbuckets → r = some ((0, t), s)) ∧
    (n ≠ t.nbuckets → ((t.alloc.malloc (n * 8) s).1 = false → r = some ((-1, t), (t.alloc.malloc (n * 8) s).2)) ∧ ((t.alloc.malloc (n * 8) s).1 = true → ∃ bs, r = some ((0, { t with nbuckets := n, buckets := bs }), t.alloc.free (.buckets t.nbuckets) (t.alloc.malloc (n * 8) s).2) ∧
      bs.length = n ∧ ∀ j, j < n → bs[j]? = some ((t.buckets.flatten.filter fun e => decide (e.hash &&& (n - 1) = j)).reverse)))
/-- The entry is out of its bucket before it is given back; then the table may get smaller, and a failure of this is not seen. -/
def StealSays [DecidableEq K] (t : Tab K V S) (k : K) (s : S) (r : Option ((Option V × Tab K V S) × S)) : Prop :=
  HashOf F W t.hash k s fun h s => CmpOf F t.cmp k fun cmp => Search cmp h (fun s => r = some ((none, t), s)) (fun front e back s =>
    let t' := { t with nentries := t.nentries - 1, buckets := t.buckets.modify (place t h) fun _ => front ++ back }
    let s := t.alloc.free (.entry e) s
    (low (t.nentries - 1) t.nbuckets = true → r = (F.rehash t' s).map fun r => ((some e.val, r.1.2), r.2)) ∧ (low (t.nentries - 1) t.nbuckets = false → r = some ((some e.val, t'), s))) [] (bucket t h) s
/-- The new entry is the first one of its bucket, which is looked for in the table after it has grown. -/
def SetSays (t : Tab K V S) (k : K) (v : V) (s : S) (r : Option ((Int × Tab K V S) × S)) : Prop :=
  ((t.alloc.malloc 32 s).1 = false → r = some ((-1, t), (t.alloc.malloc 32 s).2)) ∧ ((t.alloc.malloc 32 s).1 = true → HashOf F W t.hash k (t.alloc.malloc 32 s).2 fun h s =>
    let more := { t with nentries := t.nentries + 1 }
    let put (t : Tab K V S) (s : S) : Prop := r = some ((0, { t with buckets := t.buckets.modify (place t h) (⟨h, k, v⟩ :: ·) }), s)
    (high (t.nentries + 1) t.nbuckets = false → put more s) ∧ (high (t.nentries + 1) t.nbuckets = true → (F.rehash more s = none → r = none) ∧ ∀ i t' s', F.rehash more s = some ((i, t'), s') →
      (i < 0 → r = some ((-1, { t' with nentries := t'.nentries - 1 }), t'.alloc.free (.entry ⟨h, k, v⟩) s')) ∧ (0 ≤ i → put t' s')))
/-- f for the table t, one entry after the other, and u, until it gives another number than 0 -/
def Each {U : Type} (f : Tab K V S → K → V → Option U → S → Int × S) (t : Tab K V S) (u : Option U) (r : Int × S) : List (Ent K V) → S → Prop
  | [], s => r = (0, s)
  | e :: l, s => ((f t e.key e.val u s).1 ≠ 0 → r = f t e.key e.val u s) ∧ ((f t e.key e.val u s).1 = 0 → Each f t u r l (f t e.key e.val u s).2)
def NewSays (h : HashFn K S) (c : CmpFn K S) (dk : Option (K → S → S)) (dv : Option (V → S → S)) (a : Option (Alloc K V S)) (s : S) (r : Option (Tab K V S) × S) : Prop :=
  ∀ m, (a = none → m = W.mem) → (∀ x, a = some x → m = x) → ((m.malloc 80 s).1 = false → r = (none, (m.malloc 80 s).2)) ∧ ((m.malloc 80 s).1 = true → ∀ s', s' = (m.malloc 80 s).2 →
    ((m.malloc 128 s').1 = false → r = (none, m.free .table (m.malloc 128 s').2)) ∧ ((m.malloc 128 s').1 = true → ∃ p, (p = true ↔ h = .ptr ∧ c = .direct) ∧ r = (some ⟨0, 16, List.replicate 16 [], p, h, c, dk, dv, m⟩, (m.malloc 128 s').2)))
end

structure Law (F : Fns) : Prop where
  init : ∀ {A : Type} (l : List A), F.init l = []
  prepend : ∀ {A : Type} (l : List A) x, F.prepend l x = x :: l
  /-- The item behind previous, and the head when this is NULL -/
  remove : ∀ {A : Type} (a b : List A) p x, F.remove (x :: b) none 0 = b ∧ F.remove (a ++ p :: x :: b) (some a.length) (a.length + 1) = a ++ p :: b
  /-- The last four bits of an address go to the front. -/
  hashPtr : ∀ a b, a < 2 ^ 60 → b < 16 → F.hashPtr (16 * a + b) = 2 ^ 60 * b + a
  compareDirect : ∀ {K : Type} [DecidableEq K] (a b : K), (a = b → F.compareDirect a b = 1) ∧ (a ≠ b → F.compareDirect a b = 0)
  /-- At least 16, and else the smallest power of two that is not below s; for more than 2^63 the loop has no end. -/
  roundSize : ∀ s, (s < 16 → F.roundSize s = some 16) ∧ (2 ^ 63 < s → F.roundSize s = none) ∧ (16 ≤ s → s ≤ 2 ^ 63 → ∃ k, F.roundSize s = some (2 ^ k) ∧ s ≤ 2 ^ k ∧ ∀ j, s ≤ 2 ^ j → k ≤ j)
  size : ∀ {K V S : Type} (t : Tab K V S), F.size t = (80 + 8 * t.nbuckets + 32 * t.nentries) % 2 ^ 64
  len : ∀ {K V S : Type} (t : Tab K V S), F.len t = t.nentries
  getGeneric : ∀ {K V S : Type} [DecidableEq K] (W : World K V S) t k s, HashOf F W t.hash k s fun h s' => CmpOf F t.cmp k fun cmp => Search cmp h (fun s' => F.getGeneric W t k s = (none, s')) (fun _ e _ s' => F.getGeneric W t k s = (some e, s')) [] (bucket t h) s'
  getPtr : ∀ {K V S : Type} [DecidableEq K] (W : World K V S) t k, let l : List (Ent K V) := bucket t (F.hashPtr (W.addr k))
    ((∀ e ∈ l, e.key ≠ k) → F.getPtr W t k = none) ∧ ∀ (a : List (Ent K V)) e b, l = a ++ e :: b → e.key = k → (∀ x ∈ a, x.key ≠ k) → F.getPtr W t k = some e
  get : ∀ {K V S : Type} [DecidableEq K] (W : World K V S) t k s, (t.ptr = true → F.get W t k s = ((F.getPtr W t k).map (·.val), s)) ∧ (t.ptr = false → F.get W t k s = ((F.getGeneric W t k s).1.map (·.val), (F.getGeneric W t k s).2))
  rehash : ∀ {K V S : Type} (t : Tab K V S) s, RehashTo t s (F.rehash t s) (F.roundSize (grow t.nentries))
  steal : ∀ {K V S : Type} [DecidableEq K] (W : World K V S) t k s, StealSays F W t k s (F.steal W t k s)
  set : ∀ {K V S : Type} (W : World K V S) t k v s, SetSays F W t k v s (F.set W t k v s)
  /-- The entries in the order of the buckets, and in a bucket from its head on -/
  foreach : ∀ {K V S U : Type} (t : Tab K V S) (f : Tab K V S → K → V → Option U → S → Int × S) u s, Each f t u (F.foreach t f u s) t.buckets.flatten s
  newFull : ∀ {K V S : Type} (W : World K V S) h c dk dv a s, NewSays W h c dk dv a s (F.newFull W h c dk dv a s)
  new : ∀ {K V S : Type} (W : World K V S) h c s, F.new W h c s = F.newFull W h c none none none s
  destroyEntry : ∀ {K V S : Type} (t : Tab K V S) e s, ∀ s1 s2, (t.dropKey = none → s1 = s) → (∀ f, t.dropKey = some f → s1 = f e.key s) → (t.dropVal = none → s2 = s1) → (∀ f, t.dropVal = some f → s2 = f e.val s1) → F.destroyEntry t e s = t.alloc.free (.entry e) s2
  clear : ∀ {K V S : Type} (t : Tab K V S) s, F.clear t s = (F.rehash { t with nentries := 0, buckets := t.buckets.map fun _ => [] } (t.buckets.flatten.foldl (fun s e => F.destroyEntry t e s) s)).map fun r => (r.1.2, r.2)
  destroy : ∀ {K V S : Type} (t : Tab K V S) s, F.destroy t s = t.alloc.free .table (t.alloc.free (.buckets t.nbuckets) (t.buckets.flatten.foldl (fun s e => F.destroyEntry t e s) s))
end PyLean.CoreLibs.Cht
