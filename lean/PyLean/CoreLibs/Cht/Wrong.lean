import PyLean.CoreLibs.Cht.Proofs

/-! A small world for the laws of Cht, a table in use, and functions that the laws refute. Keys and values are numbers, the address of a key is 16 times the key, so its hash by the address is the key; the state has the calls, with a number for each kind, and the blocks that are given back. -/

namespace PyLean.CoreLibs.Cht

inductive Say | hash (k : Nat) | cmp (a b : Nat) | key (k : Nat) | val (v : Nat) | malloc (n : Nat) | free (b : Blk Nat Nat) | each (n k v u : Nat)
  deriving DecidableEq
abbrev Log := List Say
/-- malloc() gives NULL for these sizes -/
def al (bad : List Nat := []) : Alloc Nat Nat Log := ⟨fun n s => (!decide (n ∈ bad), s ++ [.malloc n]), fun b s => s ++ [.free b]⟩
def W0 (bad : List Nat := []) : World Nat Nat Log := ⟨fun k => 16 * k % 2 ^ 64, al bad⟩
theorem ok (bad : List Nat) : ∀ k, (W0 bad).addr k < 2 ^ 64 := fun _ => Nat.mod_lt _ (by decide)
/-- hash by the last digit; two keys count as equal when the second one is not smaller, so the order of the arguments is seen -/
def digit : HashFn Nat Log := .other fun k s => (k % 10, s ++ [.hash k])
def less : CmpFn Nat Log := .other fun a b s => (if a ≤ b then 1 else 0, s ++ [.cmp a b])
def tab (n : Nat) (l : List (Nat × List (Ent Nat Nat))) (bad : List Nat := []) : Tab Nat Nat Log :=
  { nentries := (l.map (·.2.length)).sum, nbuckets := n, buckets := (List.range n).map fun i => (l.lookup i).getD [], ptr := false, hash := digit, cmp := less, dropKey := some fun k s => s ++ [.key k], dropVal := some fun v s => s ++ [.val v], alloc := al bad }
def e (k : Nat) : Ent Nat Nat := ⟨k % 10, k, 100 + k⟩
structure Seen where
  nentries : Nat
  nbuckets : Nat
  buckets : List (List (Ent Nat Nat))
  ptr : Bool
  dropKey : Bool
  dropVal : Bool
  isPtr : Bool
  isDirect : Bool
  gives : Bool
  deriving DecidableEq
def see (t : Tab Nat Nat Log) : Seen := ⟨t.nentries, t.nbuckets, t.buckets, t.ptr, t.dropKey.isSome, t.dropVal.isSome, (match t.hash with | .ptr => true | _ => false), (match t.cmp with | .direct => true | _ => false), (t.alloc.malloc 80 []).1⟩
def seeT (x : Option Nat × Tab Nat Nat Log) := (x.1, see x.2)
def see2 {A : Type} (x : Option ((A × Tab Nat Nat Log) × Log)) : Option ((A × Seen) × Log) := x.map fun r => ((r.1.1, see r.1.2), r.2)
def see1 (x : Option (Tab Nat Nat Log) × Log) : Option Seen × Log := (x.1.map see, x.2)
def seeC (x : Option (Tab Nat Nat Log × Log)) : Option (Seen × Log) := x.map fun r => (see r.1, r.2)
/-- A bucket with three keys, and another one -/
def t3 (bad : List Nat := []) : Tab Nat Nat Log := tab 16 [(1, [e 21, e 11, e 1]), (3, [e 3])] bad
def t8 (bad : List Nat := []) : Tab Nat Nat Log := tab 16 [(1, [e 21, e 11, e 1]), (3, [e 3]), (4, [e 14, e 4]), (5, [e 5, e 15])] bad
def big (bad : List Nat := []) : Tab Nat Nat Log := tab 64 [(1, [e 21, e 11, e 1])] bad
/-- A function for foreach(): it notes the number of entries of the table that it gets, the key, the value and user_data -/
def each : Tab Nat Nat Log → Nat → Nat → Option Nat → Log → Int × Log := fun t k v u s => (if k = 11 then 7 else 0, s ++ [.each t.nentries k v (u.getD 0)])

/-- Use of a table: a new one with the functions for addresses, into which keys are put. The last one is the first of its bucket. The ninth key makes the table grow from 16 to 32 buckets, and the order of the others in a bucket changes at this. A key that is there gives its value, another one NULL; steal() takes one out. A table with 64 buckets has 16 after this, when it has two entries. foreach() ends at the key 11, where its function gives 7. -/
def fill (l : List Nat) (t : Tab Nat Nat Log) : Option (Tab Nat Nat Log) := l.foldl (fun t k => t.bind fun t => (set_ (W0) t k (100 + k) []).map fun r => r.1.2) (some t)
def keys (t : Option (Tab Nat Nat Log)) : Option (Nat × Nat × List (Nat × List Nat)) := t.map fun t => (t.nentries, t.nbuckets, ((List.range t.nbuckets).zip (t.buckets.map fun l => l.map (·.key))).filter fun p => p.2 ≠ [])
def start : Option (Tab Nat Nat Log) := (new_ (W0) .ptr .direct []).1
theorem table_use :
    keys (start.bind (fill [1, 17, 33, 2])) = some (4, 16, [(1, [33, 17, 1]), (2, [2])]) ∧
    keys (start.bind (fill [1, 17, 33, 2, 18, 34, 50, 3])) = some (8, 16, [(1, [33, 17, 1]), (2, [50, 34, 18, 2]), (3, [3])]) ∧
    keys (start.bind (fill [1, 17, 33, 2, 18, 34, 50, 3, 65])) = some (9, 32, [(1, [65, 1, 33]), (2, [2, 34]), (3, [3]), (17, [17]), (18, [18, 50])]) ∧
    (start.bind (fill [1, 17, 33])).map (fun t => ((get_ (W0) t 17 []).1, (get_ (W0) t 49 []).1)) = some (some 117, none) ∧
    keys ((start.bind (fill [1, 17, 33])).bind fun t => (steal_ (W0) t 17 []).map fun r => r.1.2) = some (2, 16, [(1, [33, 1])]) ∧
    keys ((steal_ (W0) (big) 21 []).map fun r => r.1.2) = some (2, 16, [(1, [1, 11])]) ∧
    (foreach_ (t3) each (some 777) []) = (7, [.each 4 21 121 777, .each 4 11 111 777]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ### _Py_slist_init(): the list stays; its head goes; its head stays -/
theorem init_wrong1 : ¬Law { fns with init := fun l => l } := fun q => absurd (q.init [1]) (by decide)
theorem init_wrong2 : ¬Law { fns with init := fun l => l.drop 1 } := fun q => absurd (q.init [1, 2]) (by decide)
theorem init_wrong3 : ¬Law { fns with init := fun l => l.take 1 } := fun q => absurd (q.init [1, 2]) (by decide)
/-! ### _Py_slist_prepend(): at the end; the head is replaced; nothing -/
theorem prepend_wrong1 : ¬Law { fns with prepend := fun l x => l ++ [x] } := fun q => absurd (q.prepend [1] 2) (by decide)
theorem prepend_wrong2 : ¬Law { fns with prepend := fun l x => x :: l.drop 1 } := fun q => absurd (q.prepend [1] 2) (by decide)
theorem prepend_wrong3 : ¬Law { fns with prepend := fun l _ => l } := fun q => absurd (q.prepend [1] 2) (by decide)
/-! ### _Py_slist_remove(): always the head; what is behind the item goes too; the one in front goes -/
theorem remove_wrong1 : ¬Law { fns with remove := fun l _ _ => l.drop 1 } := fun q => absurd (q.remove [1] [4] 2 3).2 (by decide)
theorem remove_wrong2 : ¬Law { fns with remove := fun l _ i => l.take i } := fun q => absurd (q.remove [1] [4] 2 3).2 (by decide)
theorem remove_wrong3 : ¬Law { fns with remove := fun l p i => match p with | some p => l.take p ++ l.drop i | none => l.drop (i + 1) } := fun q => absurd (q.remove [1] [4] 2 3).2 (by decide)
/-! ### _Py_hashtable_hash_ptr(): the address; its last bits are lost; turned to the left -/
theorem hashPtr_wrong1 : ¬Law { fns with hashPtr := fun a => a } := fun q => absurd (q.hashPtr 5 3 (by decide) (by decide)) (by decide)
theorem hashPtr_wrong2 : ¬Law { fns with hashPtr := fun a => a >>> 4 } := fun q => absurd (q.hashPtr 5 3 (by decide) (by decide)) (by decide)
theorem hashPtr_wrong3 : ¬Law { fns with hashPtr := fun a => (a <<< 4 ||| a >>> 60) % 2 ^ 64 } := fun q => absurd (q.hashPtr 5 3 (by decide) (by decide)) (by decide)
/-! ### _Py_hashtable_compare_direct(): always 1; always 0; the other way round -/
theorem compare_wrong1 : ¬Law { fns with compareDirect := fun _ _ => 1 } := fun q => absurd ((q.compareDirect 1 2).2 (by decide)) (by decide)
theorem compare_wrong2 : ¬Law { fns with compareDirect := fun _ _ => 0 } := fun q => absurd ((q.compareDirect 1 1).1 rfl) (by decide)
theorem compare_wrong3 : ¬Law { fns with compareDirect := fun a b => if a = b then 0 else 1 } := fun q => absurd ((q.compareDirect 1 1).1 rfl) (by decide)
/-! ### round_size(): no smallest size; the next power also for a power of two; s itself -/
theorem round_wrong1 : ¬Law { fns with roundSize := fun s => double_ s 65 1 } := fun q => absurd (roundSize_det q 3) (by decide +kernel)
theorem round_wrong2 : ¬Law { fns with roundSize := fun s => roundSize_ (s + 1) } := fun q => absurd (roundSize_det q 32) (by decide +kernel)
theorem round_wrong3 : ¬Law { fns with roundSize := fun s => if 2 ^ 63 < s then none else some (max 16 s) } := fun q => absurd (roundSize_det q 17) (by decide +kernel)
/-! ### _Py_hashtable_size(): without the buckets; without the entries; without the table -/
theorem size_wrong1 : ¬Law { fns with size := fun t => 80 + t.nentries * 32 } := fun q => absurd (q.size (t3)) (by decide +kernel)
theorem size_wrong2 : ¬Law { fns with size := fun t => 80 + t.nbuckets * 8 } := fun q => absurd (q.size (t3)) (by decide +kernel)
theorem size_wrong3 : ¬Law { fns with size := fun t => t.nbuckets * 8 + t.nentries * 32 } := fun q => absurd (q.size (t3)) (by decide +kernel)
/-! ### _Py_hashtable_len(): the buckets; the lists that are not empty; one more -/
theorem len_wrong1 : ¬Law { fns with len := fun t => t.nbuckets } := fun q => absurd (q.len (t3)) (by decide +kernel)
theorem len_wrong2 : ¬Law { fns with len := fun t => (t.buckets.filter fun l => !l.isEmpty).length } := fun q => absurd (q.len (t3)) (by decide +kernel)
theorem len_wrong3 : ¬Law { fns with len := fun t => t.nentries + 1 } := fun q => absurd (q.len (t3)) (by decide +kernel)
/-! ### _Py_hashtable_get_entry_generic(): an entry with another hash is compared too; the two keys the other way round; the last one of the bucket -/
def flip' {K S : Type} : CmpFn K S → CmpFn K S | .direct => .direct | .other f => .other fun a b => f b a
theorem generic_wrong1 : ¬Law { fns with getGeneric := fun W t k s => getGeneric_ W { t with buckets := t.buckets.map fun l => l.map fun e => { e with hash := (callHash W t.hash k s).1 } } k s } := fun q => absurd (getGeneric_det q (W0) (ok []) (tab 16 [(1, [⟨17, 27, 0⟩, e 1])]) 1 []) (by decide +kernel)
theorem generic_wrong2 : ¬Law { fns with getGeneric := fun W t => getGeneric_ W { t with cmp := flip' t.cmp } } := fun q => absurd (getGeneric_det q (W0) (ok []) (t3) 11 []) (by decide +kernel)
theorem generic_wrong3 : ¬Law { fns with getGeneric := fun W t => getGeneric_ W { t with buckets := t.buckets.map List.reverse } } := fun q => absurd (getGeneric_det q (W0) (ok []) (t3) 1 []) (by decide +kernel)
/-! ### _Py_hashtable_get_entry_ptr(): the first of the bucket; another key with the same hash; never one -/
theorem ptr_wrong1 : ¬Law { fns with getPtr := fun W t k => (bucket t (hashPtr_ (W.addr k))).head? } := fun q => absurd (getPtr_det q (W0) (ok []) (t3) 1) (by decide +kernel)
theorem ptr_wrong2 : ¬Law { fns with getPtr := fun W t k => (bucket t (W.addr k)).find? fun e => decide (e.key = k) } := fun q => absurd (getPtr_det q (W0) (ok []) (t3) 1) (by decide +kernel)
theorem ptr_wrong3 : ¬Law { fns with getPtr := fun _ _ _ => none } := fun q => absurd (getPtr_det q (W0) (ok []) (t3) 1) (by decide +kernel)
/-! ### _Py_hashtable_get(): always the one for addresses; always the generic one; NULL -/
theorem get_wrong1 : ¬Law { fns with get := fun W t => get_ W { t with ptr := true } } := fun q => absurd (get_det q (W0) (ok []) (t3) 1 []) (by decide +kernel)
theorem get_wrong2 : ¬Law { fns with get := fun W t => get_ W { t with ptr := false } } := fun q => absurd (get_det q (W0) (ok []) { t3 with ptr := true } 1 []) (by decide +kernel)
theorem get_wrong3 : ¬Law { fns with get := fun W t k s => (none, (get_ W t k s).2) } := fun q => absurd (get_det q (W0) (ok []) (t3) 1 []) (by decide +kernel)
/-! ### hashtable_rehash(): the order of a bucket stays; 0 after a failure; the old buckets are not given back; never smaller -/
theorem rehash_wrong1 : ¬Law { fns with rehash := fun t s => (rehash_ t s).map fun r => ((r.1.1, { r.1.2 with buckets := if r.1.2.nbuckets = t.nbuckets then t.buckets else r.1.2.buckets.map List.reverse }), r.2) } := fun q => absurd (congrArg see2 (rehash_det q (big) [])) (by decide +kernel)
theorem rehash_wrong2 : ¬Law { fns with rehash := fun t s => (rehash_ t s).map fun r => ((0, r.1.2), r.2) } := fun q => absurd (congrArg see2 (rehash_det q (big [128]) [])) (by decide +kernel)
theorem rehash_wrong3 : ¬Law { fns with rehash := fun t s => (rehash_ { t with alloc := ⟨t.alloc.malloc, fun _ s => s⟩ } s).map fun r => ((r.1.1, { r.1.2 with alloc := t.alloc }), r.2) } := fun q => absurd (congrArg see2 (rehash_det q (big) [])) (by decide +kernel)
theorem rehash_wrong4 : ¬Law { fns with rehash := fun t s => if grow t.nentries < t.nbuckets then some ((0, t), s) else rehash_ t s } := fun q => absurd (congrArg see2 (rehash_det q (big) [])) (by decide +kernel)
/-! ### _Py_hashtable_steal(): the entry stays in the bucket; it is not given back; the table never gets smaller; nentries stays; the key is destroyed -/
theorem steal_wrong1 : ¬Law { fns with steal := fun W t k s => (steal_ W t k s).map fun r => ((r.1.1, { r.1.2 with buckets := t.buckets }), r.2) } := fun q => absurd (congrArg see2 (steal_det q (W0) (ok []) (t3) 11 [])) (by decide +kernel)
theorem steal_wrong2 : ¬Law { fns with steal := fun W t k s => (steal_ W { t with alloc := ⟨t.alloc.malloc, fun b s => match b with | .entry _ => s | b => t.alloc.free b s⟩ } k s).map fun r => ((r.1.1, { r.1.2 with alloc := t.alloc }), r.2) } := fun q => absurd (congrArg see2 (steal_det q (W0) (ok []) (t3) 11 [])) (by decide +kernel)
theorem steal_wrong3 : ¬Law { fns with steal := fun W t k s => (steal_ W { t with alloc := ⟨fun _ s => (false, s), t.alloc.free⟩ } k s).map fun r => ((r.1.1, { r.1.2 with alloc := t.alloc }), r.2) } := fun q => absurd (congrArg see2 (steal_det q (W0) (ok []) (big) 11 [])) (by decide +kernel)
theorem steal_wrong4 : ¬Law { fns with steal := fun W t k s => (steal_ W t k s).map fun r => ((r.1.1, { r.1.2 with nentries := t.nentries }), r.2) } := fun q => absurd (congrArg see2 (steal_det q (W0) (ok []) (t3) 11 [])) (by decide +kernel)
theorem steal_wrong5 : ¬Law { fns with steal := fun W t k s => (steal_ W t k (match t.dropKey with | some f => f k s | none => s)) } := fun q => absurd (congrArg see2 (steal_det q (W0) (ok []) (t3) 11 [])) (by decide +kernel)
/-! ### _Py_hashtable_set(): at the end of the bucket; the entry still counts after a failure; it is not given back then; the table never grows; the hash is asked for before the memory; the bucket of the old size -/
theorem set_wrong1 : ¬Law { fns with set := fun W t k v s => (set_ W t k v s).map fun r => ((r.1.1, { r.1.2 with buckets := r.1.2.buckets.map fun l => match l with | x :: l => if l = [] then [x] else l ++ [x] | [] => [] }), r.2) } := fun q => absurd (congrArg see2 (set_det q (W0) (ok []) (t3) 13 9 [])) (by decide +kernel)
theorem set_wrong2 : ¬Law { fns with set := fun W t k v s => (set_ W t k v s).map fun r => ((r.1.1, { r.1.2 with nentries := t.nentries + 1 }), r.2) } := fun q => absurd (congrArg see2 (set_det q (W0) (ok []) (t8 [256]) 6 9 [])) (by decide +kernel)
theorem set_wrong3 : ¬Law { fns with set := fun W t k v s => (set_ W { t with alloc := ⟨t.alloc.malloc, fun b s => match b with | .entry _ => s | b => t.alloc.free b s⟩ } k v s).map fun r => ((r.1.1, { r.1.2 with alloc := t.alloc }), r.2) } := fun q => absurd (congrArg see2 (set_det q (W0) (ok []) (t8 [256]) 6 9 [])) (by decide +kernel)
theorem set_wrong4 : ¬Law { fns with set := fun W t k v s => let h := callHash W t.hash k (t.alloc.malloc 32 s).2; if (t.alloc.malloc 32 s).1 then some ((0, { t with nentries := t.nentries + 1, buckets := t.buckets.modify (place t h.1) (⟨h.1, k, v⟩ :: ·) }), h.2) else some ((-1, t), (t.alloc.malloc 32 s).2) } := fun q => absurd (congrArg see2 (set_det q (W0) (ok []) (t8) 6 9 [])) (by decide +kernel)
theorem set_wrong5 : ¬Law { fns with set := fun W t k v s => if (t.alloc.malloc 32 s).1 then set_ W t k v s else some ((-1, t), (t.alloc.malloc 32 (callHash W t.hash k s).2).2) } := fun q => absurd (congrArg see2 (set_det q (W0) (ok []) (t3 [32]) 6 9 [])) (by decide +kernel)
/-! ### _Py_hashtable_foreach(): it goes on after a number that is not 0; the last bucket first; the result is always 0; user_data is NULL in each call; func gets a table that has no entries -/
theorem foreach_wrong1 : ¬Law { fns with foreach := fun t f => foreach_ t (fun t k v u s => (0, (f t k v u s).2)) } := fun q => absurd (foreach_det q (t3) each (some 777) []) (by decide +kernel)
theorem foreach_wrong2 : ¬Law { fns with foreach := fun t f => foreach_ { t with buckets := t.buckets.reverse } fun _ => f t } := fun q => absurd (foreach_det q (t3) each (some 777) []) (by decide +kernel)
theorem foreach_wrong3 : ¬Law { fns with foreach := fun t f u s => (0, (foreach_ t f u s).2) } := fun q => absurd (foreach_det q (t3) each (some 777) []) (by decide +kernel)
theorem foreach_wrong4 : ¬Law { fns with foreach := fun t f _ => foreach_ t f none } := fun q => absurd (foreach_det q (t3) each (some 777) []) (by decide +kernel)
theorem foreach_wrong5 : ¬Law { fns with foreach := fun t f => foreach_ t fun t => f { t with nentries := 0 } } := fun q => absurd (foreach_det q (t3) each (some 777) []) (by decide +kernel)
/-! ### _Py_hashtable_new_full(): the destroy functions are lost; the function for addresses whatever compares; the table is not given back after the second failure; the allocator is not taken -/
theorem newFull_wrong1 : ¬Law { fns with newFull := fun W h c _ _ => newFull_ W h c none none } := fun q => absurd (congrArg see1 (newFull_det q (W0) digit less (some fun _ s => s) none none [])) (by decide +kernel)
theorem newFull_wrong2 : ¬Law { fns with newFull := fun W h c dk dv a s => let r := newFull_ W h c dk dv a s; (r.1.map fun t => { t with ptr := (match h with | .ptr => true | _ => false) }, r.2) } := fun q => absurd (congrArg see1 (newFull_det q (W0) .ptr less none none none [])) (by decide +kernel)
theorem newFull_wrong3 : ¬Law { fns with newFull := fun W h c dk dv a s => if ((a.getD W.mem).malloc 128 ((a.getD W.mem).malloc 80 s).2).1 then newFull_ W h c dk dv a s else (none, ((a.getD W.mem).malloc 128 ((a.getD W.mem).malloc 80 s).2).2) } := fun q => absurd (congrArg see1 (newFull_det q (W0 [128]) digit less none none none [])) (by decide +kernel)
theorem newFull_wrong4 : ¬Law { fns with newFull := fun W h c dk dv _ => newFull_ W h c dk dv none } := fun q => absurd (congrArg see1 (newFull_det q (W0) digit less none none (some (al [80])) [])) (by decide +kernel)
/-! ### _Py_hashtable_new(): the hash is that of the address; the comparison is the direct one; NULL -/
theorem new_wrong1 : ¬Law { fns with new := fun W _ c => new_ W .ptr c } := fun q => absurd (congrArg see1 (new_det q (W0) digit less [])) (by decide +kernel)
theorem new_wrong2 : ¬Law { fns with new := fun W h _ => new_ W h .direct } := fun q => absurd (congrArg see1 (new_det q (W0) digit less [])) (by decide +kernel)
theorem new_wrong3 : ¬Law { fns with new := fun W h c s => (none, (new_ W h c s).2) } := fun q => absurd (congrArg see1 (new_det q (W0) digit less [])) (by decide +kernel)
/-! ### _Py_hashtable_destroy_entry(): the value first; the entry is not given back; the value stays -/
theorem destroyEntry_wrong1 : ¬Law { fns with destroyEntry := fun t e s => t.alloc.free (.entry e) ((t.dropKey.map fun f => f e.key).getD id ((t.dropVal.map fun f => f e.val).getD id s)) } := fun q => absurd (destroyEntry_det q (t3) (e 1) []) (by decide +kernel)
theorem destroyEntry_wrong2 : ¬Law { fns with destroyEntry := fun t => destroyEntry_ { t with alloc := ⟨t.alloc.malloc, fun _ s => s⟩ } } := fun q => absurd (destroyEntry_det q (t3) (e 1) []) (by decide +kernel)
theorem destroyEntry_wrong3 : ¬Law { fns with destroyEntry := fun t => destroyEntry_ { t with dropVal := none } } := fun q => absurd (destroyEntry_det q (t3) (e 1) []) (by decide +kernel)
/-! ### _Py_hashtable_clear(): nentries stays; the table keeps its size; the entries are not destroyed -/
theorem clear_wrong1 : ¬Law { fns with clear := fun t s => (clear_ t s).map fun r => ({ r.1 with nentries := t.nentries }, r.2) } := fun q => absurd (congrArg seeC (clear_det q (big) [])) (by decide +kernel)
theorem clear_wrong2 : ¬Law { fns with clear := fun t s => some ({ t with nentries := 0, buckets := t.buckets.map fun _ => [] }, t.buckets.flatten.foldl (fun s e => destroyEntry_ t e s) s) } := fun q => absurd (congrArg seeC (clear_det q (big) [])) (by decide +kernel)
theorem clear_wrong3 : ¬Law { fns with clear := fun t => clear_ { t with buckets := t.buckets.map fun _ => [] } } := fun q => absurd (congrArg seeC (clear_det q (big) [])) (by decide +kernel)
/-! ### _Py_hashtable_destroy(): the table before the buckets; the entries are not destroyed; the buckets are not given back -/
theorem destroy_wrong1 : ¬Law { fns with destroy := fun t s => t.alloc.free (.buckets t.nbuckets) (t.alloc.free .table (t.buckets.flatten.foldl (fun s e => destroyEntry_ t e s) s)) } := fun q => absurd (destroy_det q (t3) []) (by decide +kernel)
theorem destroy_wrong2 : ¬Law { fns with destroy := fun t => destroy_ { t with buckets := [] } } := fun q => absurd (destroy_det q (t3) []) (by decide +kernel)
theorem destroy_wrong3 : ¬Law { fns with destroy := fun t s => t.alloc.free .table (t.buckets.flatten.foldl (fun s e => destroyEntry_ t e s) s) } := fun q => absurd (destroy_det q (t3) []) (by decide +kernel)
end PyLean.CoreLibs.Cht
