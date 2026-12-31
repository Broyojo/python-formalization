import PyLean.CoreLibs.Hamt.NodeProofs

/-! Functions that a person could write in the place of those on nodes, and that the laws refuse -/

namespace PyLean.CoreLibs.Hamt

open PyLean.CoreLibs.Blt

variable {α β : Type}

/-! ### Results as lists of numbers, which can be compared -/
class Code (α : Type) where
  code : α → List Int
export Code (code)
mutual
def codeNode : Node Nat → List Int
  | .bitmap b l => 1 :: b.toNat :: codeSlots l
  | .array c l => 2 :: c :: codeKids l
  | .collision c l => 3 :: c.toNat :: l.flatMap fun p => [(p.1 : Int), p.2]
def codeSlots : List ((Nat × Nat) ⊕ Node Nat) → List Int
  | [] => [-9]
  | .inl p :: l => -1 :: (p.1 : Int) :: p.2 :: codeSlots l
  | .inr n :: l => -2 :: (codeNode n ++ codeSlots l)
def codeKids : List (Option (Node Nat)) → List Int
  | [] => [-9]
  | none :: l => -3 :: codeKids l
  | some n :: l => -4 :: (codeNode n ++ codeKids l)
end
instance : Code (Node Nat) := ⟨codeNode⟩
instance : Code Nat := ⟨fun n => [n]⟩
instance : Code Int := ⟨fun n => [n]⟩
instance : Code Unit := ⟨fun _ => []⟩
instance : Code Bool := ⟨fun n => [if n then 1 else 0]⟩
instance : Code H32 := ⟨fun n => [n.toNat]⟩
instance [Code α] : Code (Option α) := ⟨fun x => match x with | none => [-5] | some a => -6 :: code a⟩
instance [Code α] [Code β] : Code (α × β) := ⟨fun x => code x.1 ++ -7 :: code x.2⟩
instance [Code α] [Code β] : Code (α ⊕ β) := ⟨fun x => match x with | .inl a => -10 :: code a | .inr a => -11 :: code a⟩
instance [Code α] : Code (List α) := ⟨fun l => l.length :: l.flatMap code⟩
instance : Code (Wo Nat) := ⟨fun x => match x with | .notFound => [-12] | .empty => [-13] | .new n => -14 :: code n⟩
instance [Code α] : Code (Except (Exc Nat) α) := ⟨fun x => match x with | .ok a => -15 :: code a | .error (.out e) => [-16, e] | .error (.new c t) => [-17, c.length, t.length]⟩

abbrev Log := List (Nat × Nat × Nat)
/-- Each question is logged. The hash of a key is the key, but that of 60 has two halves, and that of 61 folds to -1; the hash of 99 and each comparison with 98 raise. Two keys are equal when they are with modulus 50. -/
def K0 : Keys Nat Nat Log where
  hash := fun k s => (if k = 99 then .error 7 else .ok (if k = 60 then 2 ^ 40 + 5 else if k = 61 then 2 ^ 32 - 1 else k), s ++ [(1, k, 0)])
  eq := fun a b s => (if a = 98 ∨ b = 98 then .error 8 else .ok (a % 50 = b % 50), s ++ [(2, a, b)])
/-- Gives a node with one pair for each child -/
def recW : WoF Nat Log Nat := fun _ _ _ _ s => (.ok (.new (.bitmap 1 [.inl (7, 8)])), s)
theorem ne1 {α : Type} [Code α] {A : α → Prop} {p r : α} (h : ∀ y, A y ↔ y = p) (g : ∀ y, A y ↔ y = r) (d : code r ≠ code p) : False := d (congrArg code ((h r).1 ((g r).2 rfl)))
/-- The high half is dropped -/
theorem hash_wrong1 : ¬NLaw { nFns with hash := fun N o => do let h ← ask (N.hash o); return BitVec.ofInt 32 h } := fun q => ne1 (fun y => nLaw.hash K0 60 [] y) (fun y => q.hash K0 60 [] y) (by decide +kernel)
/-- -1 stays -/
theorem hash_wrong2 : ¬NLaw { nFns with hash := fun N o => do let h ← ask (N.hash o); return BitVec.ofInt 32 h ^^^ BitVec.ofInt 32 (h >>> 32) } := fun q => ne1 (fun y => nLaw.hash K0 61 [] y) (fun y => q.hash K0 61 [] y) (by decide +kernel)
/-- 0 for an exception -/
theorem hash_wrong3 : ¬NLaw { nFns with hash := fun N o s => match hash_ N o s with | (.error _, s) => (.ok 0, s) | r => r } := fun q => ne1 (fun y => nLaw.hash K0 99 [] y) (fun y => q.hash K0 99 [] y) (by decide +kernel)
/-- Four bits -/
theorem mask_wrong1 : ¬NLaw { nFns with mask := fun h s => ((h >>> s) &&& 0x0f#32).toNat } := fun q => absurd (congrArg code (q.mask 31 0)) (by decide +kernel)
/-- No shift -/
theorem mask_wrong2 : ¬NLaw { nFns with mask := fun h _ => mask_ h 0 } := fun q => absurd (congrArg code (q.mask 34 5)) (by decide +kernel)
/-- A shift by one more -/
theorem mask_wrong3 : ¬NLaw { nFns with mask := fun h s => mask_ h (s + 1) } := fun q => absurd (congrArg code (q.mask 2 0)) (by decide +kernel)
/-- The next bit -/
theorem bitpos_wrong1 : ¬NLaw { nFns with bitpos := fun h s => 2#32 <<< mask_ h s } := fun q => absurd (q.bitpos 0 0 0) (by decide +kernel)
/-- No shift -/
theorem bitpos_wrong2 : ¬NLaw { nFns with bitpos := fun h _ => 1#32 <<< mask_ h 0 } := fun q => absurd (q.bitpos 32 5 1) (by decide +kernel)
/-- The mask itself -/
theorem bitpos_wrong3 : ¬NLaw { nFns with bitpos := fun h s => (h >>> s) &&& 0x01f#32 } := fun q => absurd (q.bitpos 0 0 0) (by decide +kernel)
/-- All bits -/
theorem bitindex_wrong1 : ¬NLaw { nFns with bitindex := fun bm _ => popcount bm } := fun q => absurd (q.bitindex 7 1 (by decide)) (by decide +kernel)
/-- The bit itself -/
theorem bitindex_wrong2 : ¬NLaw { nFns with bitindex := fun bm b => popcount (bm &&& b) } := fun q => absurd (q.bitindex 7 2 (by decide)) (by decide +kernel)
/-- One more -/
theorem bitindex_wrong3 : ¬NLaw { nFns with bitindex := fun bm b => bitindex_ bm b + 1 } := fun q => absurd (q.bitindex 7 1 (by decide)) (by decide +kernel)
/-- One cell more -/
theorem bitmapNew_wrong1 : ¬NLaw { nFns with bitmapNew := fun n => (0#32, List.replicate (n + 1) none) } := fun q => absurd (congrArg code (q.bitmapNew (O := Nat) 2)) (by decide +kernel)
/-- A bit is set -/
theorem bitmapNew_wrong2 : ¬NLaw { nFns with bitmapNew := fun n => (1#32, List.replicate n none) } := fun q => absurd (congrArg code (q.bitmapNew (O := Nat) 2)) (by decide +kernel)
/-- The empty node for each size -/
theorem bitmapNew_wrong3 : ¬NLaw { nFns with bitmapNew := fun _ => (0#32, []) } := fun q => absurd (congrArg code (q.bitmapNew (O := Nat) 2)) (by decide +kernel)
/-- The size -/
theorem bitmapCount_wrong1 : ¬NLaw { nFns with bitmapCount := fun l => 2 * l.length } := fun q => absurd (congrArg code (q.bitmapCount [(.inl (1, 2) : Slot Nat)])) (by decide +kernel)
/-- One less -/
theorem bitmapCount_wrong2 : ¬NLaw { nFns with bitmapCount := fun l => l.length - 1 } := fun q => absurd (congrArg code (q.bitmapCount [(.inl (1, 2) : Slot Nat)])) (by decide +kernel)
/-- Only the pairs -/
theorem bitmapCount_wrong3 : ¬NLaw { nFns with bitmapCount := fun l => (l.filter fun x => x.isLeft).length } := fun q => absurd (congrArg code (q.bitmapCount [(.inr (.collision 1 []) : Slot Nat)])) (by decide +kernel)
/-- The bits are lost -/
theorem bitmapClone_wrong1 : ¬NLaw { nFns with bitmapClone := fun n => (0#32, n.2) } := fun q => absurd (congrArg code (q.bitmapClone 1 [some (.inl (1 : Nat)), some (.inl 2)])) (by decide +kernel)
/-- Nothing is copied -/
theorem bitmapClone_wrong2 : ¬NLaw { nFns with bitmapClone := fun n => (n.1, (bitmapNew_ n.2.length).2) } := fun q => absurd (congrArg code (q.bitmapClone 1 [some (.inl (1 : Nat)), some (.inl 2)])) (by decide +kernel)
/-- The last cell is not copied -/
theorem bitmapClone_wrong3 : ¬NLaw { nFns with bitmapClone := fun n => (n.1, copy n.2 0 (n.2.length - 1) 0 (bitmapNew_ n.2.length).2) } := fun q => absurd (congrArg code (q.bitmapClone 1 [some (.inl (1 : Nat)), some (.inl 2)])) (by decide +kernel)
/-- The bit stays -/
theorem cloneWithout_wrong1 : ¬NLaw { nFns with cloneWithout := fun n b => (n.1, (cloneWithoutRaw_ n b).2) } := fun q => absurd ((q.cloneWithout 3 0 [] [some (.inl (3 : Nat)), some (.inl 4)] (some (.inl 1)) (some (.inl 2)) (by decide) rfl).2 0 (by decide)) (by decide +kernel)
/-- The pair stays -/
theorem cloneWithout_wrong2 : ¬NLaw { nFns with cloneWithout := fun n b => ((cloneWithoutRaw_ n b).1, n.2) } := fun q => absurd (congrArg code (q.cloneWithout 3 0 [] [some (.inl (3 : Nat)), some (.inl 4)] (some (.inl 1)) (some (.inl 2)) (by decide) rfl).1) (by decide +kernel)
/-- Only the key goes -/
theorem cloneWithout_wrong3 : ¬NLaw { nFns with cloneWithout := fun n b => ((cloneWithoutRaw_ n b).1, n.2.eraseIdx (2 * bitindex_ n.1 b)) } := fun q => absurd (congrArg code (q.cloneWithout 3 0 [] [some (.inl (3 : Nat)), some (.inl 4)] (some (.inl 1)) (some (.inl 2)) (by decide) rfl).1) (by decide +kernel)
/-- The hash is dropped -/
theorem collisionNew_wrong1 : ¬NLaw { nFns with collisionNew := fun _ n => (0#32, List.replicate n none) } := fun q => absurd (congrArg code (q.collisionNew (O := Nat) 5 4)) (by decide +kernel)
/-- A cell for each pair -/
theorem collisionNew_wrong2 : ¬NLaw { nFns with collisionNew := fun h n => (h, List.replicate (n / 2) none) } := fun q => absurd (congrArg code (q.collisionNew (O := Nat) 5 4)) (by decide +kernel)
/-- Always two pairs -/
theorem collisionNew_wrong3 : ¬NLaw { nFns with collisionNew := fun h _ => (h, List.replicate 4 none) } := fun q => absurd (congrArg code (q.collisionNew (O := Nat) 5 6)) (by decide +kernel)
/-- The size -/
theorem collisionCount_wrong1 : ¬NLaw { nFns with collisionCount := fun l => 2 * l.length } := fun q => absurd (congrArg code (q.collisionCount [((1 : Nat), 2), (3, 4)])) (by decide +kernel)
/-- One less -/
theorem collisionCount_wrong2 : ¬NLaw { nFns with collisionCount := fun l => l.length - 1 } := fun q => absurd (congrArg code (q.collisionCount [((1 : Nat), 2), (3, 4)])) (by decide +kernel)
/-- Always two -/
theorem collisionCount_wrong3 : ¬NLaw { nFns with collisionCount := fun _ => 2 } := fun q => absurd (congrArg code (q.collisionCount [((1 : Nat), 2), (3, 4), (5, 6)])) (by decide +kernel)
/-- 16 places -/
theorem arrayNew_wrong1 : ¬NLaw { nFns with arrayNew := fun c => (c, List.replicate 16 none) } := fun q => absurd (congrArg code (q.arrayNew (O := Nat) 3)) (by decide +kernel)
/-- The count is dropped -/
theorem arrayNew_wrong2 : ¬NLaw { nFns with arrayNew := fun _ => (0, List.replicate 32 none) } := fun q => absurd (congrArg code (q.arrayNew (O := Nat) 3)) (by decide +kernel)
/-- One more -/
theorem arrayNew_wrong3 : ¬NLaw { nFns with arrayNew := fun c => (c + 1, List.replicate 32 none) } := fun q => absurd (congrArg code (q.arrayNew (O := Nat) 3)) (by decide +kernel)
/-- The count is lost -/
theorem arrayClone_wrong1 : ¬NLaw { nFns with arrayClone := fun n => (0, n.2) } := fun q => absurd (congrArg code (q.arrayClone (O := Nat) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) rfl)) (by decide +kernel)
/-- Nothing is copied -/
theorem arrayClone_wrong2 : ¬NLaw { nFns with arrayClone := fun n => (n.1, List.replicate 32 none) } := fun q => absurd (congrArg code (q.arrayClone (O := Nat) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) rfl)) (by decide +kernel)
/-- From the place 1 on, shifted -/
theorem arrayClone_wrong3 : ¬NLaw { nFns with arrayClone := fun n => (n.1, copy n.2 0 31 1 (List.replicate 32 none)) } := fun q => absurd (congrArg code (q.arrayClone (O := Nat) 1 (some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 31 none) rfl)) (by decide +kernel)
/-- Always a collision node -/
theorem newBoc_wrong1 : ¬NLaw { nFns with newBoc := fun N _ _ k1 v1 h2 k2 v2 => do let _ ← hash_ N k1; return .collision h2 [(k1, v1), (k2, v2)] } := fun q => ne1 (fun y => nLaw.newBoc K0 (nodeAssoc K0 8) 5 1 10 2 2 20 [] y) (fun y => q.newBoc K0 (nodeAssoc K0 8) 5 1 10 2 2 20 [] y) (by decide +kernel)
/-- The new pair comes first -/
theorem newBoc_wrong2 : ¬NLaw { nFns with newBoc := fun N rec s k1 v1 h2 k2 v2 => do let h1 ← hash_ N k1; if h1 = h2 then return .collision h1 [(k2, v2), (k1, v1)] else newBitmapOrCollision_ N rec s k1 v1 h2 k2 v2 } := fun q => ne1 (fun y => nLaw.newBoc K0 (nodeAssoc K0 8) 5 3 10 3 53 20 [] y) (fun y => q.newBoc K0 (nodeAssoc K0 8) 5 3 10 3 53 20 [] y) (by decide +kernel)
/-- The new key gets the hash of the old one -/
theorem newBoc_wrong3 : ¬NLaw { nFns with newBoc := fun N rec s k1 v1 h2 k2 v2 => do let h1 ← hash_ N k1; if h1 = h2 then return .collision h1 [(k1, v1), (k2, v2)] else do let (r, a) ← rec emptyNode s h1 k1 v1 false; let (r, _) ← rec (got emptyNode r) s h1 k2 v2 a; return got emptyNode r } := fun q => ne1 (fun y => nLaw.newBoc K0 (nodeAssoc K0 8) 5 1 10 2 2 20 [] y) (fun y => q.newBoc K0 (nodeAssoc K0 8) 5 1 10 2 2 20 [] y) (by decide +kernel)
/-- An exception is dropped -/
theorem newBoc_wrong4 : ¬NLaw { nFns with newBoc := fun N rec s k1 v1 h2 k2 v2 st => match newBitmapOrCollision_ N rec s k1 v1 h2 k2 v2 st with | (.error _, st) => (.ok emptyNode, st) | r => r } := fun q => ne1 (fun y => nLaw.newBoc K0 (nodeAssoc K0 8) 5 99 10 2 2 20 [] y) (fun y => q.newBoc K0 (nodeAssoc K0 8) 5 99 10 2 2 20 [] y) (by decide +kernel)
/-- A new node for a value that is there already -/
theorem bitmapAssoc_wrong1 : ¬NLaw { nFns with bitmapAssoc := fun N rec bm l s h k v a => do let r ← bitmapAssoc_ N rec bm l s h k v a; return (some (got (.bitmap bm l) r.1), r.2) } := fun q => ne1 (fun y => nLaw.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (1, 10)] 0 1 1 10 false [] y (by decide)) (fun y => q.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (1, 10)] 0 1 1 10 false [] y (by decide)) (by decide +kernel)
/-- The new pair is not told -/
theorem bitmapAssoc_wrong2 : ¬NLaw { nFns with bitmapAssoc := fun N rec bm l s h k v a => do let r ← bitmapAssoc_ N rec bm l s h k v a; return (r.1, a) } := fun q => ne1 (fun y => nLaw.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (1, 10)] 0 2 2 20 false [] y (by decide)) (fun y => q.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (1, 10)] 0 2 2 20 false [] y (by decide)) (by decide +kernel)
/-- The array node comes at 17 -/
theorem bitmapAssoc_wrong3 : ¬NLaw { nFns with bitmapAssoc := fun N rec bm l s h k v a => if popcount bm = 16 then return (some (.bitmap (bm ||| bitpos_ h s) (l ++ [.inl (k, v)])), true) else bitmapAssoc_ N rec bm l s h k v a } := fun q => ne1 (fun y => nLaw.bitmapAssoc K0 (nodeAssoc K0 8) (0x0000ffff) ((List.range 16).map fun i => .inl (i, 100 + i)) 0 20 20 20 false [] y (by decide)) (fun y => q.bitmapAssoc K0 (nodeAssoc K0 8) (0x0000ffff) ((List.range 16).map fun i => .inl (i, 100 + i)) 0 20 20 20 false [] y (by decide)) (by decide +kernel)
/-- The array node comes at 15 -/
theorem bitmapAssoc_wrong4 : ¬NLaw { nFns with bitmapAssoc := fun N rec bm l s h k v a => if popcount bm = 15 then bitmapAssoc_ N rec bm l s h k v a >>= fun r => return (some (.array 16 (List.replicate 32 none)), r.2) else bitmapAssoc_ N rec bm l s h k v a } := fun q => ne1 (fun y => nLaw.bitmapAssoc K0 (nodeAssoc K0 8) (0x00007fff) ((List.range 15).map fun i => .inl (i, 100 + i)) 0 20 20 20 false [] y (by decide)) (fun y => q.bitmapAssoc K0 (nodeAssoc K0 8) (0x00007fff) ((List.range 15).map fun i => .inl (i, 100 + i)) 0 20 20 20 false [] y (by decide)) (by decide +kernel)
/-- The stored key is asked -/
theorem bitmapAssoc_wrong5 : ¬NLaw { nFns with bitmapAssoc := fun N rec bm l s h k v a => bitmapAssoc_ { N with eq := fun a b => N.eq b a } rec bm l s h k v a } := fun q => ne1 (fun y => nLaw.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (51, 10)] 0 1 1 10 false [] y (by decide)) (fun y => q.bitmapAssoc K0 (nodeAssoc K0 8) 2 [.inl (51, 10)] 0 1 1 10 false [] y (by decide)) (by decide +kernel)
/-- The stored key is asked -/
theorem findIndex_wrong1 : ¬NLaw { nFns with findIndex := fun N k l => findIndex_ { N with eq := fun a b => N.eq b a } k l 0 } := fun q => ne1 (fun y => nLaw.findIndex K0 3 [(53, 1), (103, 2)] [] y) (fun y => q.findIndex K0 3 [(53, 1), (103, 2)] [] y) (by decide +kernel)
/-- The first pair -/
theorem findIndex_wrong2 : ¬NLaw { nFns with findIndex := fun _ _ l => return if l.isEmpty then none else some 0 } := fun q => ne1 (fun y => nLaw.findIndex K0 3 [(4, 1), (53, 2)] [] y) (fun y => q.findIndex K0 3 [(4, 1), (53, 2)] [] y) (by decide +kernel)
/-- An exception means not found -/
theorem findIndex_wrong3 : ¬NLaw { nFns with findIndex := fun N k l s => match findIndex_ N k l 0 s with | (.error _, s) => (.ok none, s) | r => r } := fun q => ne1 (fun y => nLaw.findIndex K0 3 [(98, 1)] [] y) (fun y => q.findIndex K0 3 [(98, 1)] [] y) (by decide +kernel)
/-- The hash is not looked at -/
theorem collisionAssoc_wrong1 : ¬NLaw { nFns with collisionAssoc := fun N rec c l s _ k v a => collisionAssoc_ N rec c l s c k v a } := fun q => ne1 (fun y => nLaw.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (53, 2)] 5 4 4 9 false [] y) (fun y => q.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (53, 2)] 5 4 4 9 false [] y) (by decide +kernel)
/-- The new pair is not told -/
theorem collisionAssoc_wrong2 : ¬NLaw { nFns with collisionAssoc := fun N rec c l s h k v a => do let r ← collisionAssoc_ N rec c l s h k v a; return (r.1, a) } := fun q => ne1 (fun y => nLaw.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 55 9 false [] y) (fun y => q.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 55 9 false [] y) (by decide +kernel)
/-- A new node for a value that is there already -/
theorem collisionAssoc_wrong3 : ¬NLaw { nFns with collisionAssoc := fun N rec c l s h k v a => do let r ← collisionAssoc_ N rec c l s h k v a; return (some (got (.collision c l) r.1), r.2) } := fun q => ne1 (fun y => nLaw.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 3 1 false [] y) (fun y => q.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 3 1 false [] y) (by decide +kernel)
/-- The keys are not compared -/
theorem collisionAssoc_wrong4 : ¬NLaw { nFns with collisionAssoc := fun N rec c l s h k v a => if h = c then return (some (.collision c (l ++ [(k, v)])), true) else collisionAssoc_ N rec c l s h k v a } := fun q => ne1 (fun y => nLaw.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 3 9 false [] y) (fun y => q.collisionAssoc K0 (nodeAssoc K0 8) 3 [(3, 1), (54, 2)] 5 3 3 9 false [] y) (by decide +kernel)
/-- The same node when no pair is new -/
theorem arrayAssoc_wrong1 : ¬NLaw { nFns with arrayAssoc := fun N rec c l s h k v a => do let r ← arrayAssoc_ N rec c l s h k v a; return if r.2 = a then (none, a) else r } := fun q => ne1 (fun y => nLaw.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 1 1 10 false [] y rfl) (fun y => q.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 1 1 10 false [] y rfl) (by decide +kernel)
/-- The count stays -/
theorem arrayAssoc_wrong2 : ¬NLaw { nFns with arrayAssoc := fun N rec c l s h k v a => do let r ← arrayAssoc_ N rec c l s h k v a; return (r.1.map fun n => match n with | .array _ l => .array c l | n => n, r.2) } := fun q => ne1 (fun y => nLaw.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 2 2 10 false [] y rfl) (fun y => q.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 2 2 10 false [] y rfl) (by decide +kernel)
/-- The child gets the shift of its parent -/
theorem arrayAssoc_wrong3 : ¬NLaw { nFns with arrayAssoc := fun N rec c l s h k v a => arrayAssoc_ N (fun n _ => rec n s) c l s h k v a } := fun q => ne1 (fun y => nLaw.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 65 65 10 false [] y rfl) (fun y => q.arrayAssoc K0 (nodeAssoc K0 8) 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 65 65 10 false [] y rfl) (by decide +kernel)
/-- A collision node stays -/
theorem nodeAssoc_wrong1 : ¬NLaw { nFns with nodeAssoc := fun N n t s h k v a => match t with | .collision _ _ => return (none, a) | t => nodeAssoc N n t s h k v a } := fun q => absurd (congrArg (fun f => code (f 1 3 30 false [])) ((q.nodeAssoc K0 2 0).2 1 [(1, 10), (52, 20)])) (by decide +kernel)
/-- An array node stays -/
theorem nodeAssoc_wrong2 : ¬NLaw { nFns with nodeAssoc := fun N n t s h k v a => match t with | .array _ _ => return (none, a) | t => nodeAssoc N n t s h k v a } := fun q => absurd (congrArg (fun f => code (f 1 3 30 false [])) (((q.nodeAssoc K0 2 0).1 (by decide)).2 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none))) (by decide +kernel)
/-- A bitmap node is taken for the empty one -/
theorem nodeAssoc_wrong3 : ¬NLaw { nFns with nodeAssoc := fun N n t s h k v a => match t with | .bitmap _ _ => nodeAssoc N n emptyNode s h k v a | t => nodeAssoc N n t s h k v a } := fun q => absurd (congrArg (fun f => code (f 1 3 30 false [])) (((q.nodeAssoc K0 2 0).1 (by decide)).1 2 [.inl (1, 10)])) (by decide +kernel)
/-- The empty node for the last pair -/
theorem bitmapWithout_wrong1 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k => do let r ← bitmapWithout_ N rec bm l s h k; return match r with | .empty => .new emptyNode | r => r } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (1, 10)] 0 1 1 [] y (by decide)) (fun y => q.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (1, 10)] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- The new key is asked -/
theorem bitmapWithout_wrong2 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k => bitmapWithout_ { N with eq := fun a b => N.eq b a } rec bm l s h k } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (51, 10)] 0 1 1 [] y (by decide)) (fun y => q.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (51, 10)] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- A child with one pair is not merged -/
theorem bitmapWithout_wrong3 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k => do match ← bitmapWithout_ N rec bm l s h k with | .new (.bitmap bm [.inl p]) => return .new (.bitmap bm [.inr (.bitmap 1 [.inl p])]) | r => return r } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 recW 2 [.inr emptyNode] 0 1 1 [] y (by decide)) (fun y => q.bitmapWithout K0 recW 2 [.inr emptyNode] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- An exception means not found -/
theorem bitmapWithout_wrong4 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k st => match bitmapWithout_ N rec bm l s h k st with | (.error _, st) => (.ok .notFound, st) | r => r } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (98, 10)] 0 1 1 [] y (by decide)) (fun y => q.bitmapWithout K0 (nodeWithout K0 8) 2 [.inl (98, 10)] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- A child that gets empty stays, as an empty node; the recursion is the real one -/
theorem bitmapWithout_wrong5 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k => bitmapWithout_ N (fun n s h k => do match ← rec n s h k with | .empty => return .new emptyNode | r => return r) bm l s h k } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 (nodeWithout K0 8) 2 [.inr (.bitmap 1 [.inl (1, 10)])] 0 1 1 [] y (by decide)) (fun y => q.bitmapWithout K0 (nodeWithout K0 8) 2 [.inr (.bitmap 1 [.inl (1, 10)])] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- The child gets the shift of its parent; the recursion is the real one -/
theorem bitmapWithout_wrong6 : ¬NLaw { nFns with bitmapWithout := fun N rec bm l s h k => bitmapWithout_ N (fun n s h k => rec n (s - 5) h k) bm l s h k } := fun q => ne1 (fun y => nLaw.bitmapWithout K0 (nodeWithout K0 8) 2 [.inr (.bitmap 5 [.inl (1, 10), .inl (65, 20)])] 0 65 65 [] y (by decide)) (fun y => q.bitmapWithout K0 (nodeWithout K0 8) 2 [.inr (.bitmap 5 [.inl (1, 10), .inl (65, 20)])] 0 65 65 [] y (by decide)) (by decide +kernel)
/-- The hash is not looked at -/
theorem collisionWithout_wrong1 : ¬NLaw { nFns with collisionWithout := fun N c l s _ k => collisionWithout_ N c l s c k } := fun q => ne1 (fun y => nLaw.collisionWithout K0 3 [(3, 1), (54, 2)] 5 4 3 [] y (by decide)) (fun y => q.collisionWithout K0 3 [(3, 1), (54, 2)] 5 4 3 [] y (by decide)) (by decide +kernel)
/-- A collision node with one pair -/
theorem collisionWithout_wrong2 : ¬NLaw { nFns with collisionWithout := fun N c l s h k => do match ← collisionWithout_ N c l s h k with | .new (.bitmap _ [.inl p]) => return .new (.collision c [p]) | r => return r } := fun q => ne1 (fun y => nLaw.collisionWithout K0 3 [(3, 1), (54, 2)] 5 3 3 [] y (by decide)) (fun y => q.collisionWithout K0 3 [(3, 1), (54, 2)] 5 3 3 [] y (by decide)) (by decide +kernel)
/-- The first pair is kept -/
theorem collisionWithout_wrong3 : ¬NLaw { nFns with collisionWithout := fun N c l s h k => do match ← collisionWithout_ N c l s h k with | .new (.bitmap b _) => return .new (.bitmap b ((l.take 1).map .inl)) | r => return r } := fun q => ne1 (fun y => nLaw.collisionWithout K0 3 [(3, 1), (54, 2)] 5 3 3 [] y (by decide)) (fun y => q.collisionWithout K0 3 [(3, 1), (54, 2)] 5 3 3 [] y (by decide)) (by decide +kernel)
/-- The count stays -/
theorem arrayWithout_wrong1 : ¬NLaw { nFns with arrayWithout := fun rec c l s h k => do match ← arrayWithout_ rec c l s h k with | .new (.array _ l) => return .new (.array c l) | r => return r } := fun q => ne1 (fun y => nLaw.arrayWithout (nodeWithout K0 8) 17 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (fun y => q.arrayWithout (nodeWithout K0 8) 17 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (by decide +kernel)
/-- The bitmap node comes at 16 -/
theorem arrayWithout_wrong2 : ¬NLaw { nFns with arrayWithout := fun rec c l s h k => arrayWithout_ rec (c - 1) l s h k } := fun q => ne1 (fun y => nLaw.arrayWithout (nodeWithout K0 8) 17 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (fun y => q.arrayWithout (nodeWithout K0 8) 17 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (by decide +kernel)
/-- The children are not merged, and the empty one stays -/
theorem arrayWithout_wrong3 : ¬NLaw { nFns with arrayWithout := fun rec c l s h k => do match ← arrayWithout_ rec c l s h k with | .new (.bitmap b _) => return .new (.bitmap b (l.filterMap fun c => c.map .inr)) | r => return r } := fun q => ne1 (fun y => nLaw.arrayWithout (nodeWithout K0 8) 16 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (fun y => q.arrayWithout (nodeWithout K0 8) 16 ((List.range 17).map (fun i => some (.bitmap 1 [.inl (i, 10)])) ++ List.replicate 15 none) 0 3 3 [] y rfl) (by decide +kernel)
/-- Nothing is found in a collision node -/
theorem nodeWithout_wrong1 : ¬NLaw { nFns with nodeWithout := fun N n t s h k => match t with | .collision _ _ => return .notFound | t => nodeWithout N n t s h k } := fun q => absurd (congrArg (fun f => code (f 1 1 [])) ((q.nodeWithout K0 2 0).2 1 [(1, 10), (52, 20)])) (by decide +kernel)
/-- Nothing is found in an array node -/
theorem nodeWithout_wrong2 : ¬NLaw { nFns with nodeWithout := fun N n t s h k => match t with | .array _ _ => return .notFound | t => nodeWithout N n t s h k } := fun q => absurd (congrArg (fun f => code (f 1 1 [])) (((q.nodeWithout K0 2 0).1 (by decide)).2 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none))) (by decide +kernel)
/-- A bitmap node gets empty -/
theorem nodeWithout_wrong3 : ¬NLaw { nFns with nodeWithout := fun N n t s h k => match t with | .bitmap _ _ => return .empty | t => nodeWithout N n t s h k } := fun q => absurd (congrArg (fun f => code (f 2 2 [])) (((q.nodeWithout K0 2 0).1 (by decide)).1 2 [.inl (1, 10)])) (by decide +kernel)
/-- The key is not compared -/
theorem bitmapFind_wrong1 : ¬NLaw { nFns with bitmapFind := fun _ rec bm l s h k => do match ← bitmapFind_ ⟨fun _ s => (.ok 0, s), fun _ _ s => (.ok true, s)⟩ rec bm l s h k with | r => return r } := fun q => ne1 (fun y => nLaw.bitmapFind K0 (nodeFind K0 8) 2 [.inl (1, 10)] 0 1 33 [] y (by decide)) (fun y => q.bitmapFind K0 (nodeFind K0 8) 2 [.inl (1, 10)] 0 1 33 [] y (by decide)) (by decide +kernel)
/-- The child gets the shift of its parent -/
theorem bitmapFind_wrong2 : ¬NLaw { nFns with bitmapFind := fun N rec bm l s h k => bitmapFind_ N (fun n _ => rec n s) bm l s h k } := fun q => ne1 (fun y => nLaw.bitmapFind K0 (nodeFind K0 8) 2 [.inr (.bitmap 4 [.inl (65, 10)])] 0 65 65 [] y (by decide)) (fun y => q.bitmapFind K0 (nodeFind K0 8) 2 [.inr (.bitmap 4 [.inl (65, 10)])] 0 65 65 [] y (by decide)) (by decide +kernel)
/-- The key for the value -/
theorem bitmapFind_wrong3 : ¬NLaw { nFns with bitmapFind := fun N rec bm l s h k => do match ← bitmapFind_ N rec bm l s h k with | none => return none | some _ => return some k } := fun q => ne1 (fun y => nLaw.bitmapFind K0 (nodeFind K0 8) 2 [.inl (1, 10)] 0 1 1 [] y (by decide)) (fun y => q.bitmapFind K0 (nodeFind K0 8) 2 [.inl (1, 10)] 0 1 1 [] y (by decide)) (by decide +kernel)
/-- The value of the first pair -/
theorem collisionFind_wrong1 : ¬NLaw { nFns with collisionFind := fun N l k => do match ← collisionFind_ N l k with | none => return none | some _ => return l.head?.map (·.2) } := fun q => ne1 (fun y => nLaw.collisionFind K0 [(3, 1), (54, 2)] 54 [] y) (fun y => q.collisionFind K0 [(3, 1), (54, 2)] 54 [] y) (by decide +kernel)
/-- The key for the value -/
theorem collisionFind_wrong2 : ¬NLaw { nFns with collisionFind := fun N l k => do match ← collisionFind_ N l k with | none => return none | some _ => return some k } := fun q => ne1 (fun y => nLaw.collisionFind K0 [(3, 1), (54, 2)] 54 [] y) (fun y => q.collisionFind K0 [(3, 1), (54, 2)] 54 [] y) (by decide +kernel)
/-- An exception means not found -/
theorem collisionFind_wrong3 : ¬NLaw { nFns with collisionFind := fun N l k s => match collisionFind_ N l k s with | (.error _, s) => (.ok none, s) | r => r } := fun q => ne1 (fun y => nLaw.collisionFind K0 [(98, 1), (54, 2)] 54 [] y) (fun y => q.collisionFind K0 [(98, 1), (54, 2)] 54 [] y) (by decide +kernel)
/-- The child gets the shift of its parent -/
theorem arrayFind_wrong1 : ¬NLaw { nFns with arrayFind := fun rec l s h k => arrayFind_ (fun n _ => rec n s) l s h k } := fun q => ne1 (fun y => nLaw.arrayFind (nodeFind K0 8) (none :: some (.bitmap 4 [.inl (65, 10)]) :: List.replicate 30 none) 0 65 65 [] y rfl) (fun y => q.arrayFind (nodeFind K0 8) (none :: some (.bitmap 4 [.inl (65, 10)]) :: List.replicate 30 none) 0 65 65 [] y rfl) (by decide +kernel)
/-- Nothing is found -/
theorem arrayFind_wrong2 : ¬NLaw { nFns with arrayFind := fun _ _ _ _ _ => return none } := fun q => ne1 (fun y => nLaw.arrayFind (nodeFind K0 8) (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 1 1 [] y rfl) (fun y => q.arrayFind (nodeFind K0 8) (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 1 1 [] y rfl) (by decide +kernel)
/-- The key for an empty place -/
theorem arrayFind_wrong3 : ¬NLaw { nFns with arrayFind := fun rec l s h k => match l[mask_ h s]? with | some none => return some k | _ => arrayFind_ rec l s h k } := fun q => ne1 (fun y => nLaw.arrayFind (nodeFind K0 8) (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 2 2 [] y rfl) (fun y => q.arrayFind (nodeFind K0 8) (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none) 0 2 2 [] y rfl) (by decide +kernel)
/-- Nothing is found in a collision node -/
theorem nodeFind_wrong1 : ¬NLaw { nFns with nodeFind := fun N n t s h k => match t with | .collision _ _ => return none | t => nodeFind N n t s h k } := fun q => absurd (congrArg (fun f => code (f [])) ((q.nodeFind K0 2 0 1 52).2 1 [(1, 10), (52, 20)])) (by decide +kernel)
/-- Nothing is found in an array node -/
theorem nodeFind_wrong2 : ¬NLaw { nFns with nodeFind := fun N n t s h k => match t with | .array _ _ => return none | t => nodeFind N n t s h k } := fun q => absurd (congrArg (fun f => code (f [])) (((q.nodeFind K0 2 0 1 1).1 (by decide)).2 1 (none :: some (.bitmap 1 [.inl (1, 10)]) :: List.replicate 30 none))) (by decide +kernel)
/-- Nothing is found in a bitmap node -/
theorem nodeFind_wrong3 : ¬NLaw { nFns with nodeFind := fun N n t s h k => match t with | .bitmap _ _ => return none | t => nodeFind N n t s h k } := fun q => absurd (congrArg (fun f => code (f [])) (((q.nodeFind K0 2 0 1 1).1 (by decide)).1 2 [.inl (1, 10)])) (by decide +kernel)
end PyLean.CoreLibs.Hamt
