import PyLean.CoreLibs.Hamt.Cells

/-! What each function on nodes of Python/hamt.c gives, for all keys, also those that raise or answer as they like (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

/-- The functions of the file on nodes -/
structure NFns where
  hash : ∀ {O E S : Type}, Keys O E S → O → M E S H32
  mask : H32 → Nat → Nat
  bitpos : H32 → Nat → H32
  bitindex : H32 → H32 → Nat
  bitmapNew : ∀ {O : Type}, Nat → H32 × List (Cell O)
  bitmapCount : ∀ {O : Type}, List (Slot O) → Nat
  bitmapClone : ∀ {O : Type}, H32 × List (Cell O) → H32 × List (Cell O)
  cloneWithout : ∀ {O : Type}, H32 × List (Cell O) → H32 → H32 × List (Cell O)
  collisionNew : ∀ {O : Type}, H32 → Nat → H32 × List (Cell O)
  collisionCount : ∀ {O : Type}, List (O × O) → Nat
  arrayNew : ∀ {O : Type}, Int → Int × List (Option (Node O))
  arrayClone : ∀ {O : Type}, Int × List (Option (Node O)) → Int × List (Option (Node O))
  newBoc : ∀ {O E S : Type}, Keys O E S → AsF E S O → Nat → O → O → H32 → O → O → M E S (Node O)
  bitmapAssoc : ∀ {O E S : Type} [DecidableEq O], Keys O E S → AsF E S O → H32 → List (Slot O) → Nat → H32 → O → O → Bool → M E S (AsV O)
  findIndex : ∀ {O E S : Type} [DecidableEq O], Keys O E S → O → List (O × O) → M E S (Option Nat)
  collisionAssoc : ∀ {O E S : Type} [DecidableEq O], Keys O E S → AsF E S O → H32 → List (O × O) → Nat → H32 → O → O → Bool → M E S (AsV O)
  arrayAssoc : ∀ {O E S : Type} [DecidableEq O], Keys O E S → AsF E S O → Int → List (Option (Node O)) → Nat → H32 → O → O → Bool → M E S (AsV O)
  nodeAssoc : ∀ {O E S : Type} [DecidableEq O], Keys O E S → Nat → AsF E S O
  bitmapWithout : ∀ {O E S : Type} [DecidableEq O], Keys O E S → WoF E S O → H32 → List (Slot O) → Nat → H32 → O → M E S (Wo O)
  collisionWithout : ∀ {O E S : Type} [DecidableEq O], Keys O E S → H32 → List (O × O) → Nat → H32 → O → M E S (Wo O)
  arrayWithout : ∀ {O E S : Type}, WoF E S O → Int → List (Option (Node O)) → Nat → H32 → O → M E S (Wo O)
  nodeWithout : ∀ {O E S : Type} [DecidableEq O], Keys O E S → Nat → WoF E S O
  bitmapFind : ∀ {O E S : Type} [DecidableEq O], Keys O E S → FiF E S O → H32 → List (Slot O) → Nat → H32 → O → M E S (Option O)
  collisionFind : ∀ {O E S : Type} [DecidableEq O], Keys O E S → List (O × O) → O → M E S (Option O)
  arrayFind : ∀ {O E S : Type}, FiF E S O → List (Option (Node O)) → Nat → H32 → O → M E S (Option O)
  nodeFind : ∀ {O E S : Type} [DecidableEq O], Keys O E S → Nat → FiF E S O
def nFns : NFns where
  hash := hash_
  mask := mask_
  bitpos := bitpos_
  bitindex := bitindex_
  bitmapNew := bitmapNew_
  bitmapCount := bitmapCount_
  bitmapClone := bitmapClone_
  cloneWithout := cloneWithoutRaw_
  collisionNew := collisionNew_
  collisionCount := collisionCount_
  arrayNew := arrayNew_
  arrayClone := arrayClone_
  newBoc := newBitmapOrCollision_
  bitmapAssoc := fun N => bitmapAssoc_ N
  findIndex := fun N k l => findIndex_ N k l 0
  collisionAssoc := fun N => collisionAssoc_ N
  arrayAssoc := fun N => arrayAssoc_ N
  nodeAssoc := fun N n => nodeAssoc N n
  bitmapWithout := fun N => bitmapWithout_ N
  collisionWithout := fun N => collisionWithout_ N
  arrayWithout := arrayWithout_
  nodeWithout := fun N n => nodeWithout N n
  bitmapFind := fun N => bitmapFind_ N
  collisionFind := fun N => collisionFind_ N
  arrayFind := arrayFind_
  nodeFind := fun N n => nodeFind N n

variable {O E S α β : Type}
/-- The bits at the place shift of a hash, as a number: 0 to 31 -/
def digit (hash : H32) (shift : Nat) : Nat := hash.toNat / 2 ^ shift % 32
/-- Bit i of a Py_hash_t in two's complement -/
def ibit (h : Int) (i : Nat) : Bool := decide (h / 2 ^ i % 2 = 1)
/-- The int32_t of a hash, and how y goes on with it: bit i is that of the hash with bit 32 + i by exclusive or; -2 stands for -1. -/
def HashAt (N : Keys O E S) (o : O) (s : S) (y : Res E S β) (K : H32 → S → Prop) : Prop := Ask (N.hash o s) y fun h s => ∀ x : H32,
  x ≠ -1#32 → ((∀ i, i < 32 → x.getLsbD i = (ibit h i ^^ ibit h (32 + i))) ∨ (x = -2#32 ∧ ∀ i, i < 32 → ibit h i ≠ ibit h (32 + i))) → K x s
/-- a is b, or what `a == b` says -/
def SameK (N : Keys O E S) (a b : O) (s : S) (y : Res E S β) (K : Bool → S → Prop) : Prop := (a = b → K true s) ∧ (a ≠ b → Ask (N.eq a b s) y K)
def BocAt (N : Keys O E S) (rec : AsF E S O) (shift : Nat) (k1 v1 : O) (h2 : H32) (k2 v2 : O) (s : S) (y : Res E S β) (K : Node O → S → Prop) : Prop :=
  HashAt N k1 s y fun h1 s => (h1 = h2 → K (.collision h2 [(k1, v1), (k2, v2)]) s) ∧ (h1 ≠ h2 →
    On (rec (.bitmap 0#32 []) shift h1 k1 v1 false s) y fun r s => On (rec (r.1.getD (.bitmap 0#32 [])) shift h2 k2 v2 r.2 s) y fun r' s => K (r'.1.getD (r.1.getD (.bitmap 0#32 []))) s)
/-- The children of the array node that a bitmap node grows to, one for each place of the list: the old child, the old pair hashed again and put alone in a node, the new node at the place m, or none -/
def GrowAt (N : Keys O E S) (rec : AsF E S O) (shift : Nat) (bm : H32) (m : Nat) (new : Node O) (y : Res E S β) : List Nat → List (Slot O) → Bool → S → (List (Option (Node O)) → Bool → S → Prop) → Prop
  | [], _, a, s, K => K [] a s
  | i :: is, l, a, s, K => (bm.getLsbD i = false → GrowAt N rec shift bm m new y is l a s fun r => K ((if i = m then some new else none) :: r)) ∧ (bm.getLsbD i = true → ∀ x l', l = x :: l' →
      (∀ n, x = .inr n → GrowAt N rec shift bm m new y is l' a s fun r => K (some n :: r)) ∧
      ∀ k v, x = .inl (k, v) → HashAt N k s y fun h s => On (rec (.bitmap 0#32 []) shift h k v a s) y fun r s => GrowAt N rec shift bm m new y is l' r.2 s fun rs => K (some (r.1.getD (.bitmap 0#32 [])) :: rs))
/-- Of the slots l the one for the place m has C before it. -/
def Cut (bm : H32) (m : Nat) (C : List (Slot O)) : Prop := C.length = ((List.range m).filter fun i => bm.getLsbD i).length
def BmAssocAt (N : Keys O E S) (rec : AsF E S O) (bm : H32) (l : List (Slot O)) (shift : Nat) (hash : H32) (k v : O) (a : Bool) (s : S) (y : Res E S β) (K : AsV O → S → Prop) : Prop :=
  (bm.getLsbD (digit hash shift) = true → ∀ C x D, l = C ++ x :: D → Cut bm (digit hash shift) C →
    (∀ n, x = .inr n → On (rec n (shift + 5) hash k v a s) y fun r s => K (r.1.map fun n' => .bitmap bm (C ++ .inr n' :: D), r.2) s) ∧
    ∀ k0 v0, x = .inl (k0, v0) → SameK N k k0 s y fun e s =>
      (e = true → (v = v0 → K (none, a) s) ∧ (v ≠ v0 → K (some (.bitmap bm (C ++ .inl (k0, v) :: D)), a) s)) ∧
      (e = false → BocAt N rec (shift + 5) k0 v0 hash k v s y fun n s => K (some (.bitmap bm (C ++ .inr n :: D)), true) s)) ∧
  (bm.getLsbD (digit hash shift) = false →
    (l.length < 16 → ∀ C D, l = C ++ D → Cut bm (digit hash shift) C → K (some (.bitmap (bm ||| 1#32 <<< digit hash shift) (C ++ .inl (k, v) :: D)), true) s) ∧
    (16 ≤ l.length → On (rec (.bitmap 0#32 []) (shift + 5) hash k v a s) y fun r s =>
      GrowAt N rec (shift + 5) bm (digit hash shift) (r.1.getD (.bitmap 0#32 [])) y (List.range 32) l r.2 s fun ks a s => K (some (.array (l.length + 1) ks), a) s))
/-- The first key that is k or for which `k == key` is true, and its place -/
def IndexAt (N : Keys O E S) (k : O) (y : Res E S β) : List (O × O) → Nat → S → (Option Nat → S → Prop) → Prop
  | [], _, s, K => K none s
  | p :: l, i, s, K => SameK N k p.1 s y fun e s => (e = true → K (some i) s) ∧ (e = false → IndexAt N k y l (i + 1) s K)

/-- A child as it goes into a bitmap node: a bitmap node with one pair gives this pair, another node itself. -/
def taken : Node O → Slot O
  | .bitmap _ [.inl p] => .inl p
  | c => .inr c
/-- One field for each function. rec is the function that the C code calls for a child. l has a slot for each bit of bm, and an array node 32 places, as the type has it. -/
structure NLaw (F : NFns) : Prop where
  hash : ∀ {O E S : Type} (N : Keys O E S) (o : O) (s : S) y, (HashAt N o s y fun x s => y = (.ok x, s)) ↔ y = F.hash N o s
  mask : ∀ h s, F.mask h s = digit h s
  bitpos : ∀ h s i, (F.bitpos h s).getLsbD i = decide (i = digit h s)
  bitindex : ∀ bm m, m < 32 → F.bitindex bm (1#32 <<< m) = ((List.range m).filter fun i => bm.getLsbD i).length
  bitmapNew : ∀ {O : Type} n, (F.bitmapNew n : _ × List (Cell O)) = (0#32, List.replicate n none)
  bitmapCount : ∀ {O : Type} (l : List (Slot O)), F.bitmapCount l = l.length
  bitmapClone : ∀ {O : Type} bm (l : List (Cell O)), F.bitmapClone (bm, l) = (bm, l)
  cloneWithout : ∀ {O : Type} bm m (C D : List (Cell O)) a b, m < 32 → C.length = 2 * ((List.range m).filter fun i => bm.getLsbD i).length →
    (F.cloneWithout (bm, C ++ a :: b :: D) (1#32 <<< m)).2 = C ++ D ∧ ∀ i, i < 32 → (F.cloneWithout (bm, C ++ a :: b :: D) (1#32 <<< m)).1.getLsbD i = (bm.getLsbD i && decide (i ≠ m))
  collisionNew : ∀ {O : Type} h n, (F.collisionNew h n : _ × List (Cell O)) = (h, List.replicate n none)
  collisionCount : ∀ {O : Type} (l : List (O × O)), F.collisionCount l = l.length
  arrayNew : ∀ {O : Type} n, (F.arrayNew n : _ × List (Option (Node O))) = (n, List.replicate 32 none)
  arrayClone : ∀ {O : Type} n (l : List (Option (Node O))), l.length = 32 → F.arrayClone (n, l) = (n, l)
  newBoc : ∀ {O E S : Type} (N : Keys O E S) rec shift k1 v1 h2 k2 v2 s y, (BocAt N rec shift k1 v1 h2 k2 v2 s y fun n s => y = (.ok n, s)) ↔ y = F.newBoc N rec shift k1 v1 h2 k2 v2 s
  bitmapAssoc : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) rec bm l shift h k v a s y, (bits bm).length = l.length → ((BmAssocAt N rec bm l shift h k v a s y fun r s => y = (.ok r, s)) ↔ y = F.bitmapAssoc N rec bm l shift h k v a s)
  findIndex : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) k l s y, (IndexAt N k y l 0 s fun r s => y = (.ok r, s)) ↔ y = F.findIndex N k l s
  collisionAssoc : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) rec c l shift h k v a s y,
    ((h = c → IndexAt N k y l 0 s fun r s => (r = none → y = (.ok (some (.collision c (l ++ [(k, v)])), true), s)) ∧ ∀ (C : List (O × O)) k0 v0 D, l = C ++ (k0, v0) :: D → r = some C.length →
        (v0 = v → y = (.ok (none, a), s)) ∧ (v0 ≠ v → y = (.ok (some (.collision c (C ++ (k0, v) :: D)), a), s))) ∧
     (h ≠ c → BmAssocAt N rec (1#32 <<< digit c shift) [.inr (.collision c l)] shift h k v a s y fun r s => y = (.ok (some (r.1.getD (.bitmap (1#32 <<< digit c shift) [.inr (.collision c l)])), r.2), s)))
    ↔ y = F.collisionAssoc N rec c l shift h k v a s
  arrayAssoc : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) rec n l shift h k v a s y, l.length = 32 → ((∀ (C : List (Option (Node O))) x D, l = C ++ x :: D → C.length = digit h shift →
      (x = none → BmAssocAt N rec 0#32 [] (shift + 5) h k v a s y fun r s => y = (.ok (some (.array (n + 1) (C ++ some (r.1.getD (.bitmap 0#32 [])) :: D)), r.2), s)) ∧
      ∀ c, x = some c → On (rec c (shift + 5) h k v a s) y fun r s => y = (.ok (some (.array n (C ++ some (r.1.getD c) :: D)), r.2), s)) ↔ y = F.arrayAssoc N rec n l shift h k v a s)
  nodeAssoc : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) n shift, (shift < 32 → (∀ bm l, F.nodeAssoc N (n + 1) (.bitmap bm l) shift = F.bitmapAssoc N (F.nodeAssoc N n) bm l shift) ∧ ∀ c l, F.nodeAssoc N (n + 1) (.array c l) shift = F.arrayAssoc N (F.nodeAssoc N n) c l shift) ∧
    ∀ c l, F.nodeAssoc N (n + 1) (.collision c l) shift = F.collisionAssoc N (F.nodeAssoc N n) c l shift
  /-- Py_UNREACHABLE() for a child that gets empty; withoutDeep shows that no well-formed tree has one. -/
  bitmapWithout : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) rec bm l shift h k s y, (bits bm).length = l.length →
    (((bm.getLsbD (digit h shift) = false → y = (.ok .notFound, s)) ∧ (bm.getLsbD (digit h shift) = true → ∀ C x D, l = C ++ x :: D → Cut bm (digit h shift) C →
      (∀ n, x = .inr n → On (rec n (shift + 5) h k s) y fun r s => (r = .notFound → y = (.ok .notFound, s)) ∧ (r = .empty → y = (.error (.new "NOT REACHED" ""), s)) ∧ ∀ n', r = .new n' →
        (∀ bm' p, n' = .bitmap bm' [.inl p] → y = (.ok (.new (.bitmap bm (C ++ .inl p :: D))), s)) ∧ ((∀ bm' p, n' ≠ .bitmap bm' [.inl p]) → y = (.ok (.new (.bitmap bm (C ++ .inr n' :: D))), s))) ∧
      ∀ k0 v0, x = .inl (k0, v0) → SameK N k0 k s y fun e s => (e = false → y = (.ok .notFound, s)) ∧ (e = true → (l.length = 1 → y = (.ok .empty, s)) ∧
        (l.length ≠ 1 → y = (.ok (.new (.bitmap (bm &&& ~~~(1#32 <<< digit h shift)) (C ++ D))), s))))) ↔ y = F.bitmapWithout N rec bm l shift h k s)
  collisionWithout : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) c l shift h k s y, 0 < l.length →
    (((h ≠ c → y = (.ok .notFound, s)) ∧ (h = c → IndexAt N k y l 0 s fun r s => (r = none → y = (.ok .notFound, s)) ∧ ∀ C p D, l = C ++ p :: D → r = some C.length →
      (C ++ D = [] → y = (.ok .empty, s)) ∧ (∀ p', C ++ D = [p'] → y = (.ok (.new (.bitmap (1#32 <<< digit h shift) [.inl p'])), s)) ∧ (1 < (C ++ D).length → y = (.ok (.new (.collision c (C ++ D))), s))))
    ↔ y = F.collisionWithout N c l shift h k s)
  arrayWithout : ∀ {O E S : Type} (rec : WoF E S O) n l shift h k s y, l.length = 32 → ((∀ (C : List (Option (Node O))) x D, l = C ++ x :: D → C.length = digit h shift → (x = none → y = (.ok .notFound, s)) ∧
      ∀ c, x = some c → On (rec c (shift + 5) h k s) y fun r s => (r = .notFound → y = (.ok .notFound, s)) ∧ (∀ c', r = .new c' → y = (.ok (.new (.array n (C ++ some c' :: D))), s)) ∧
        (r = .empty → (n = 1 → y = (.ok .empty, s)) ∧ (17 ≤ n → y = (.ok (.new (.array (n - 1) (C ++ none :: D))), s)) ∧
          (n ≠ 1 → n < 17 → ∃ bm sl, y = (.ok (.new (.bitmap bm sl)), s) ∧ (∀ i, i < 32 → bm.getLsbD i = ((C ++ none :: D)[i]?.join).isSome) ∧
            sl = (C ++ D).filterMap fun c => c.map taken))) ↔ y = F.arrayWithout rec n l shift h k s)
  nodeWithout : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) n shift, (shift < 32 → (∀ bm l, F.nodeWithout N (n + 1) (.bitmap bm l) shift = F.bitmapWithout N (F.nodeWithout N n) bm l shift) ∧ ∀ c l, F.nodeWithout N (n + 1) (.array c l) shift = F.arrayWithout (F.nodeWithout N n) c l shift) ∧
    ∀ c l, F.nodeWithout N (n + 1) (.collision c l) shift = F.collisionWithout N c l shift
  bitmapFind : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) rec bm l shift h k s y, (bits bm).length = l.length → (((bm.getLsbD (digit h shift) = false → y = (.ok none, s)) ∧ (bm.getLsbD (digit h shift) = true → ∀ C x D, l = C ++ x :: D → Cut bm (digit h shift) C →
      (∀ n, x = .inr n → y = rec n (shift + 5) h k s) ∧ ∀ k0 v0, x = .inl (k0, v0) → SameK N k k0 s y fun e s => y = (.ok (if e = true then some v0 else none), s))) ↔ y = F.bitmapFind N rec bm l shift h k s)
  collisionFind : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) l k s y, (IndexAt N k y l 0 s fun r s => (r = none → y = (.ok none, s)) ∧ ∀ (C : List (O × O)) k0 v0 D, l = C ++ (k0, v0) :: D → r = some C.length → y = (.ok (some v0), s)) ↔ y = F.collisionFind N l k s
  arrayFind : ∀ {O E S : Type} (rec : FiF E S O) l shift h k s y, l.length = 32 → ((∀ (C : List (Option (Node O))) x D, l = C ++ x :: D → C.length = digit h shift → (x = none → y = (.ok none, s)) ∧ ∀ c, x = some c → y = rec c (shift + 5) h k s) ↔ y = F.arrayFind rec l shift h k s)
  nodeFind : ∀ {O E S : Type} [DecidableEq O] (N : Keys O E S) n shift h k, (shift < 32 → (∀ bm l, F.nodeFind N (n + 1) (.bitmap bm l) shift h k = F.bitmapFind N (F.nodeFind N n) bm l shift h k) ∧ ∀ c l, F.nodeFind N (n + 1) (.array c l) shift h k = F.arrayFind (F.nodeFind N n) l shift h k) ∧
    ∀ c l, F.nodeFind N (n + 1) (.collision c l) shift h k = F.collisionFind N l k

end PyLean.CoreLibs.Hamt
