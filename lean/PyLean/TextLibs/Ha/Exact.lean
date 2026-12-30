import PyLean.TextLibs.Ha.Heap

/-! Lib/multiprocessing/heap.py: what each method of Heap does on any tables, also on those that do not fit together: the outcome, and the heap as it is then. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- A step with the outcome A, and behind it K with its answer and its heap. An exception of A ends it, with the heap of that moment. -/
def Follow {α β : Type} (A : Rz α → Prop) (K : α → Heap → Rz β → Prop) (r : Rz β) : Prop := (∃ e h, A (.error e, h) ∧ r = (.error e, h)) ∨ ∃ a h, A (.ok a, h) ∧ K a h r
theorem bind_iff {α β : Type} {m : Rz α} {k : α → Heap → Rz β} {A : Rz α → Prop} {K : α → Heap → Rz β → Prop} (hm : ∀ q, m = q ↔ A q) (hk : ∀ a h r, k a h = r ↔ K a h r) (r : Rz β) : m.bind k = r ↔ Follow A K r := by
  rcases em : m with ⟨e | a, h⟩
  · constructor
    · intro q; exact .inl ⟨e, h, (hm _).1 em, q.symm⟩
    · rintro (⟨e', h', q, rfl⟩ | ⟨a', h', q, _⟩)
      · have := em.symm.trans ((hm _).2 q); cases this; rfl
      · have := em.symm.trans ((hm _).2 q); cases this
  · constructor
    · intro q; exact .inr ⟨a, h, (hm _).1 em, (hk a h r).1 q⟩
    · rintro (⟨e', h', q, _⟩ | ⟨a', h', q, q'⟩)
      · have := em.symm.trans ((hm _).2 q); cases this
      · have := em.symm.trans ((hm _).2 q); cases this; exact (hk a h r).2 q'
theorem eq_iff {α : Type} (a r : α) : a = r ↔ r = a := ⟨Eq.symm, Eq.symm⟩

/-- The two ends of a block are taken out of _start_to_block and _stop_to_block: KeyError((a, s)) with nothing changed, or KeyError((a, e)) when the first is out already. -/
def EndsAt (a : Arena) (s e : Int) (h : Heap) (r : Rz Unit) : Prop :=
  (h.startTo (a, s) = none ∧ r = (.error (.block a s), h)) ∨
  (h.startTo (a, s) ≠ none ∧ h.stopTo (a, e) = none ∧ r = (.error (.block a e), { h with startTo := h.startTo.del (a, s) })) ∨
  (h.startTo (a, s) ≠ none ∧ h.stopTo (a, e) ≠ none ∧ r = (.ok (), { h with startTo := h.startTo.del (a, s), stopTo := h.stopTo.del (a, e) }))
theorem ends_iff (a : Arena) (s e : Int) (h : Heap) (r : Rz Unit) : dropEnds a s e h = r ↔ EndsAt a s e h r := by
  unfold dropEnds EndsAt
  cases h1 : h.startTo (a, s) <;> cases h2 : h.stopTo (a, e) <;> simp [h1, h2, eq_iff _ r]
/-- The block b is taken out of the list of the length n: KeyError(n) without such a list, ValueError when b is not in it. The first b in the list goes; the list stays while it has another one, else it goes, and then n goes out of _lengths, a ValueError when it is not there. -/
def LenAt (n : Int) (b : Blk) (h : Heap) (r : Rz Unit) : Prop :=
  (h.lenToSeq n = none ∧ r = (.error (.len n), h)) ∨
  ∃ seq, h.lenToSeq n = some seq ∧ ((b ∉ seq ∧ r = (.error .notInList, h)) ∨
    ∃ l₁ l₂, seq = l₁ ++ b :: l₂ ∧ b ∉ l₁ ∧ ((l₁ ++ l₂ ≠ [] ∧ r = (.ok (), { h with lenToSeq := h.lenToSeq.set n (l₁ ++ l₂) })) ∨
      (l₁ ++ l₂ = [] ∧ n ∉ h.lengths ∧ r = (.error .notInList, { h with lenToSeq := h.lenToSeq.del n })) ∨
      (l₁ ++ l₂ = [] ∧ n ∈ h.lengths ∧ r = (.ok (), { h with lenToSeq := h.lenToSeq.del n, lengths := h.lengths.erase n }))))
theorem split_first {α : Type} [DecidableEq α] {b : α} {l : List α} (h : b ∈ l) : ∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ b ∉ l₁ ∧ l.erase b = l₁ ++ l₂ := by
  obtain ⟨a, c, h1, h2, h3⟩ := List.exists_erase_eq h; exact ⟨a, c, h2, h1, h3⟩
theorem erase_split {α : Type} [DecidableEq α] {b : α} {l₁ l₂ : List α} (h : b ∉ l₁) : (l₁ ++ b :: l₂).erase b = l₁ ++ l₂ := by rw [List.erase_append_right _ h]; simp
theorem len_iff (n : Int) (b : Blk) (h : Heap) (r : Rz Unit) : dropLen n b h = r ↔ LenAt n b h r := by
  unfold dropLen LenAt
  cases e : h.lenToSeq n with
  | none => simp [eq_iff _ r]
  | some seq =>
    simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']
    by_cases m : b ∈ seq
    · obtain ⟨l₁, l₂, rfl, nb, er⟩ := split_first m
      rw [if_pos m, er]
      constructor
      · intro q; refine .inr ⟨l₁, l₂, rfl, nb, ?_⟩
        by_cases z : l₁ ++ l₂ = []
        · rw [if_pos z] at q; by_cases k : n ∈ h.lengths
          · rw [if_pos k] at q; exact .inr (.inr ⟨z, k, q.symm⟩)
          · rw [if_neg k] at q; exact .inr (.inl ⟨z, k, q.symm⟩)
        · rw [if_neg z] at q; exact .inl ⟨z, q.symm⟩
      · rintro (⟨q, _⟩ | ⟨m₁, m₂, q, nm, q'⟩)
        · exact absurd m q
        · have : l₁ ++ l₂ = m₁ ++ m₂ := by rw [← er, q, erase_split nm]
          rw [this]; rcases q' with ⟨z, rfl⟩ | ⟨z, k, rfl⟩ | ⟨z, k, rfl⟩
          · rw [if_neg z]
          · rw [if_pos z, if_neg k]
          · rw [if_pos z, if_pos k]
    · rw [if_neg m]; constructor
      · intro q; exact .inl ⟨m, q.symm⟩
      · rintro (⟨_, q⟩ | ⟨m₁, m₂, q, _⟩)
        · exact q.symm
        · exact absurd (by rw [q]; simp) m

/-- _absorb: first the ends, then the list of its length; the answer is (start, stop). -/
def AbsorbAt (b : Blk) (h : Heap) : Rz (Int × Int) → Prop := Follow (EndsAt b.arena b.start b.stop h) fun _ h => Follow (LenAt (b.stop - b.start) b h) fun _ h r => r = (.ok (b.start, b.stop), h)
theorem absorb_iff (b : Blk) (h : Heap) (r : Rz (Int × Int)) : absorb b h = r ↔ AbsorbAt b h r := bind_iff (ends_iff _ _ _ _) (fun _ h => bind_iff (len_iff _ _ h) fun _ h r => eq_iff _ _) r

/-- _add_free_block: the block that ends at start is absorbed and gives the new start, then the one that starts at stop, looked for in the tables behind that, gives the new stop. Follow the block with these ends goes at the end of the list of its length; a new length gets a new list with it, and a place in _lengths as bisect.insort() finds it. Both ends are put in, over what is there. -/
def AddFreeAt (b : Blk) (h : Heap) : Rz Unit → Prop :=
  Follow (fun r : Rz Int => (h.stopTo (b.arena, b.start) = none ∧ r = (.ok b.start, h)) ∨ ∃ c, h.stopTo (b.arena, b.start) = some c ∧ Follow (AbsorbAt c h) (fun p h r => r = (.ok p.1, h)) r) fun start h =>
  Follow (fun r : Rz Int => (h.startTo (b.arena, b.stop) = none ∧ r = (.ok b.stop, h)) ∨ ∃ c, h.startTo (b.arena, b.stop) = some c ∧ Follow (AbsorbAt c h) (fun p h r => r = (.ok p.2, h)) r) fun stop h r =>
  ∃ seq lengths, ((h.lenToSeq (stop - start) = none ∧ seq = [⟨b.arena, start, stop⟩] ∧ lengths = insort h.lengths (stop - start)) ∨ ∃ old, h.lenToSeq (stop - start) = some old ∧ seq = old ++ [⟨b.arena, start, stop⟩] ∧ lengths = h.lengths) ∧
    r = (.ok (), { h with lengths := lengths, lenToSeq := h.lenToSeq.set (stop - start) seq, startTo := h.startTo.set (b.arena, start) ⟨b.arena, start, stop⟩, stopTo := h.stopTo.set (b.arena, stop) ⟨b.arena, start, stop⟩ })
theorem addFree_iff (b : Blk) (h : Heap) (r : Rz Unit) : addFree b h = r ↔ AddFreeAt b h r := by
  refine bind_iff (fun q => ?_) (fun s h r => bind_iff (fun q => ?_) (fun e h r => ?_) r) r
  · unfold leftEdge; cases h.stopTo (b.arena, b.start) with
    | none => simp [eq_iff _ q]
    | some c => simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']; exact bind_iff (absorb_iff c h) (fun _ _ _ => eq_iff _ _) q
  · unfold rightEdge; cases h.startTo (b.arena, b.stop) with
    | none => simp [eq_iff _ q]
    | some c => simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']; exact bind_iff (absorb_iff c h) (fun _ _ _ => eq_iff _ _) q
  · unfold insertFree; dsimp only; cases h.lenToSeq (e - s) <;> simp [eq_iff _ r] <;> exact ⟨fun e => ⟨_, _, ⟨rfl, rfl⟩, e⟩, fun ⟨_, _, ⟨a, b⟩, e⟩ => by subst a b; exact e⟩

/-- _discard_arena: nothing for a size below 4 MB. Else the entry of the arena goes out of _allocated_blocks, KeyError(arena) without one, AssertionError when it is not empty; then the ends 0 and size; then the arena out of _arenas, a ValueError when it is not there; then the block (arena, 0, size) out of the list of its length. -/
def DiscardAt (a : Arena) (h : Heap) (r : Rz Unit) : Prop :=
  (a.size < 4194304 ∧ r = (.ok (), h)) ∨
  (4194304 ≤ a.size ∧ h.allocated a = none ∧ r = (.error (.arena a), h)) ∨
  (4194304 ≤ a.size ∧ ∃ l, h.allocated a = some l ∧ l ≠ [] ∧ r = (.error .assertion, { h with allocated := h.allocated.del a })) ∨
  (4194304 ≤ a.size ∧ h.allocated a = some [] ∧ Follow (EndsAt a 0 a.size { h with allocated := h.allocated.del a }) (fun _ h r => (a ∉ h.arenas ∧ r = (.error .notInList, h)) ∨ (a ∈ h.arenas ∧ LenAt a.size ⟨a, 0, a.size⟩ { h with arenas := h.arenas.erase a } r)) r)
theorem discard_iff (a : Arena) (h : Heap) (r : Rz Unit) : discardArena a h = r ↔ DiscardAt a h r := by
  unfold discardArena DiscardAt
  by_cases z : a.size < 4194304
  · have : ¬4194304 ≤ a.size := by omega
    simp [z, this, eq_iff _ r]
  · have z' : 4194304 ≤ a.size := by omega
    rw [if_neg z]; simp only [z, z', false_and, false_or, true_and]
    cases h.allocated a with
    | none => simp [eq_iff _ r]
    | some l =>
      by_cases n : l = []
      · subst n; simp only [reduceCtorEq, false_and, false_or, if_true, Option.some.injEq, exists_eq_left', ne_eq, not_true_eq_false, true_and]
        refine bind_iff (ends_iff _ _ _ _) (fun _ h r => ?_) r
        by_cases m : a ∈ h.arenas
        · rw [if_pos m]; simp only [m, not_true_eq_false, false_and, false_or, true_and]; exact len_iff _ _ _ _
        · rw [if_neg m]; simp [m, eq_iff _ r]
      · simp [n, eq_iff _ r]

/-- _remove_allocated_block: KeyError((start, stop)) when the block is not in the set of its arena, and an arena without a set has an empty one then. Else it goes out of the set, and an arena whose set is empty then goes to _discard_arena(). -/
def RemoveAt (b : Blk) (h : Heap) (r : Rz Unit) : Prop :=
  (h.allocated b.arena = none ∧ r = (.error (.pair b.start b.stop), { h with allocated := h.allocated.set b.arena [] })) ∨
  ∃ l, h.allocated b.arena = some l ∧ (((b.start, b.stop) ∉ l ∧ r = (.error (.pair b.start b.stop), h)) ∨
    ((b.start, b.stop) ∈ l ∧ l.erase (b.start, b.stop) ≠ [] ∧ r = (.ok (), { h with allocated := h.allocated.set b.arena (l.erase (b.start, b.stop)) })) ∨
    ((b.start, b.stop) ∈ l ∧ l.erase (b.start, b.stop) = [] ∧ DiscardAt b.arena { h with allocated := h.allocated.set b.arena [] } r))
theorem remove_iff (b : Blk) (h : Heap) (r : Rz Unit) : removeAllocated b h = r ↔ RemoveAt b h r := by
  unfold RemoveAt
  cases e : h.allocated b.arena with
  | none => simp [removeAllocated, e, eq_iff _ r]
  | some l =>
    simp only [reduceCtorEq, false_and, false_or, Option.some.injEq, exists_eq_left']
    by_cases m : (b.start, b.stop) ∈ l
    · by_cases n : l.erase (b.start, b.stop) = []
      · simp only [removeAllocated, e, m, n, Option.getD_some, if_true, not_true_eq_false, false_and, false_or, true_and, ne_eq]; exact discard_iff _ _ _
      · simp [removeAllocated, e, m, n, eq_iff _ r]
    · simp [removeAllocated, e, m, tab_same e, eq_iff _ r]

/-- e is what `(arena, start, stop) = v` raises for a value v that is no block: a TypeError for one that cannot be gone through, a ValueError with the two numbers for one with fewer or more than three members (UnpackZ, Mq/Base.lean). An object, or a value with three members, is outside: NOT THE SHAPE. -/
def NoBlock (v : V) (e : Exc) : Prop := (isObj v = true → e = .x badShape) ∧ (¬isObj v = true → ∃ r : R (List V), UnpackZ 3 v deaf blank r (fun l s => r = (.ok l, s)) ∧ (∀ x, r.1 = .error x → e = .x x) ∧ ∀ l, r.1 = .ok l → e = .x badShape)
theorem noBlock_iff (v : V) (e : Exc) : badItem v = e ↔ NoBlock v e := by
  unfold badItem NoBlock unpackErr
  by_cases o : isObj v = true
  · simp [o, eq_iff _ e]
  · rw [if_neg o]; simp only [o, false_implies, true_and, not_false_eq_true, true_implies]
    have un : ∀ r : R (List V), UnpackZ 3 v deaf blank r (fun l s => r = (.ok l, s)) ↔ r = unpackZ 3 v deaf blank := fun r => by
      refine (unpackZ_iff (k := fun l s => (.ok l, s)) fun _ _ => Iff.rfl).trans ?_
      rcases unpackZ 3 v deaf blank with ⟨_ | _, _⟩ <;> exact Iff.rfl
    simp only [un, exists_eq_left]
    rcases unpackZ 3 v deaf blank with ⟨x | l, s⟩ <;> simp [eq_iff _ e]
/-- `_add_free_block(i)` and then `_remove_allocated_block(i)`. A value that is no block raises what `(arena, start, stop) = i` raises. -/
def FreeOneAt (i : Item) (h : Heap) (r : Rz Unit) : Prop := (∃ b, i = .blk b ∧ Follow (AddFreeAt b h) (fun _ h => RemoveAt b h) r) ∨ ∃ v e, i = .other v ∧ NoBlock v e ∧ r = (.error e, h)
theorem freeOne_iff (i : Item) (h : Heap) (r : Rz Unit) : freeOne i h = r ↔ FreeOneAt i h r := by
  cases i with
  | blk b => simp only [FreeOneAt, Item.blk.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false]; exact bind_iff (addFree_iff b h) (fun _ h => remove_iff b h) r
  | other v =>
    simp only [FreeOneAt, reduceCtorEq, false_and, exists_false, false_or, Item.other.injEq, exists_and_left, exists_eq_left', freeOne]
    exact ⟨fun q => ⟨_, (noBlock_iff v _).1 rfl, q.symm⟩, fun ⟨e, h1, h2⟩ => by rw [h2, (noBlock_iff v e).2 h1]⟩
/-- _free_pending_blocks: from the end of the list one after the other is taken off and made free, until the list is empty. The first exception ends it: its block is off the list, and those before it are still in it. -/
inductive PendingAt : Heap → Rz Unit → Prop
  | none (h : Heap) (e : h.pending = []) : PendingAt h (.ok (), h)
  | stop (h : Heap) (l : List Item) (i : Item) (x : Exc) (h' : Heap) (e : h.pending = l ++ [i]) (s : FreeOneAt i { h with pending := l } (.error x, h')) : PendingAt h (.error x, h')
  | next (h : Heap) (l : List Item) (i : Item) (h' : Heap) (r : Rz Unit) (e : h.pending = l ++ [i]) (s : FreeOneAt i { h with pending := l } (.ok (), h')) (t : PendingAt h' r) : PendingAt h r
theorem pending_iff (h : Heap) (r : Rz Unit) : freePending h = r ↔ PendingAt h r := by
  constructor
  · have go : ∀ n h, h.pending.length = n → PendingAt h (freePending h) := by
      intro n; induction n with
      | zero => intro h e; have e := List.eq_nil_of_length_eq_zero e; have := PendingAt.none h e; unfold freePending; rw [e]; exact this
      | succ n ih =>
        intro h e
        obtain ⟨l, x, el⟩ : ∃ l x, h.pending = l ++ [x] := ⟨_, _, (List.dropLast_concat_getLast (by intro q; rw [q] at e; cases e)).symm⟩
        rw [pending_step el]
        have k := freeOne_kept x { h with pending := l }
        rcases q : freeOne x { h with pending := l } with ⟨y | y, h'⟩
        · exact .stop h l x y h' el ((freeOne_iff _ _ _).1 q)
        · rw [q] at k; have k : h'.pending = l := k.2.2.1
          exact .next h l x h' _ el ((freeOne_iff _ _ _).1 q) (ih h' (by rw [k]; rw [el] at e; simpa using e))
    rintro rfl; exact go _ h rfl
  · intro p; induction p with
    | none h e => unfold freePending; rw [e]; rfl
    | stop h l i x h' e s => rw [pending_step e, (freeOne_iff _ _ _).2 s]; rfl
    | next h l i h' r e s t ih => rw [pending_step e, (freeOne_iff _ _ _).2 s, bind_ok]; exact ih

/-- What the lock does with the outcome of the `with` or `try` block: it is given back, also behind an exception. -/
def Unlocked {α : Type} (A : Rz α → Prop) (r : Rz α) : Prop := ∃ q : Rz α, A q ∧ r = (q.1, { q.2 with locked := false })
theorem unlock_iff {α : Type} {m : Rz α} {A : Rz α → Prop} (hm : ∀ q, m = q ↔ A q) (r : Rz α) : unlock m = r ↔ Unlocked A r := by
  constructor
  · intro e; exact ⟨m, (hm m).1 rfl, e.symm⟩
  · rintro ⟨q, h1, h2⟩; rw [h2, (hm q).2 h1]; rfl
/-- free: in another process than that of the heap a ValueError with both pids, and nothing changes. When the lock is held, the argument, whatever it is, goes at the end of the pending blocks, and that is all. Else, with the lock held: _n_frees goes up by 1, then the pending blocks and then the argument are made free. -/
def FreeAt (env : Env) (i : Item) (h : Heap) (r : Rz Unit) : Prop :=
  (env.pid ≠ h.lastpid ∧ (Long env.pid ∨ Long h.lastpid) ∧ r = (.error (.x limitX), h)) ∨
  (env.pid ≠ h.lastpid ∧ ¬Long env.pid ∧ ¬Long h.lastpid ∧ r = (.error (.x (builtinX "ValueError" [] (cs "My pid (" ++ (Bd.num env.pid ++ (cs ") is not last pid " ++ Bd.num h.lastpid))))), h)) ∨
  (env.pid = h.lastpid ∧ h.locked = true ∧ r = (.ok (), { h with pending := h.pending ++ [i] })) ∨
  (env.pid = h.lastpid ∧ h.locked = false ∧ Unlocked (Follow (PendingAt { h with locked := true, frees := h.frees + 1 }) fun _ h => FreeOneAt i h) r)
theorem free_iff (env : Env) (i : Item) (h : Heap) (r : Rz Unit) : free env i h = r ↔ FreeAt env i h r := by
  unfold free FreeAt
  by_cases e : env.pid = h.lastpid
  · rw [if_neg (not_not_intro e)]; cases l : h.locked
    · simp only [e, ne_eq, not_true_eq_false, false_and, false_or, true_and, Bool.false_eq_true, if_false]
      exact unlock_iff (bind_iff (pending_iff _) fun _ h => freeOne_iff i h) r
    · simp [e, eq_iff _ r]
  · rw [if_pos e]; by_cases a : Long env.pid <;> by_cases b : Long h.lastpid <;> simp [digitsN, e, a, b, eq_iff _ r]

/-! ### malloc -/
/-- The page size is a power of 2. -/
def Paged (env : Env) : Prop := ∃ k : Nat, env.page = 2 ^ k
/-- m is the least multiple of k that is not below n. -/
def Rounded (n k m : Int) : Prop := k ∣ m ∧ n ≤ m ∧ m < n + k
theorem rounded_iff (n m : Int) (k : Nat) : roundup n (2 ^ k) = m ↔ Rounded n (2 ^ k) m := by
  constructor
  · rintro rfl; exact roundup_law n k
  · rintro ⟨h1, h2, h3⟩; obtain ⟨g1, g2, g3⟩ := roundup_law n k
    have pk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
    obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := g1
    have : a = b := by
      apply Classical.byContradiction; intro ne
      rcases Int.lt_or_gt_of_ne ne with q | q
      · have := Int.mul_le_mul_of_nonneg_left (show a + 1 ≤ b by omega) (Int.le_of_lt pk); rw [Int.mul_add, Int.mul_one] at this; omega
      · have := Int.mul_le_mul_of_nonneg_left (show b + 1 ≤ a by omega) (Int.le_of_lt pk); rw [Int.mul_add, Int.mul_one] at this; omega
    rw [hb, ha, this]
/-- _new_arena: the length m is size or self._size, the larger one, rounded up to whole pages; self._size is doubled when it is below 4 MB; util.info() and Arena() get m, and each may raise; the arena goes at the end of _arenas, and the answer is all of it. -/
def NewArenaAt (env : Env) (size : Int) (h : Heap) (r : Rz Blk) : Prop := ∃ m now, Rounded (max h.size size) env.page m ∧ ((h.size < 4194304 ∧ now = h.size * 2) ∨ (4194304 ≤ h.size ∧ now = h.size)) ∧
  ((∃ e, env.info = some e ∧ r = (.error (.x e), { h with size := now, asked := h.asked ++ [.info m] })) ∨
   (∃ e, env.info = none ∧ env.make = .error e ∧ r = (.error (.x e), { h with size := now, asked := h.asked ++ [.info m, .arena m] })) ∨
   ∃ i, env.info = none ∧ env.make = .ok i ∧ r = (.ok ⟨⟨i, m⟩, 0, m⟩, { h with size := now, asked := h.asked ++ [.info m, .arena m], arenas := h.arenas ++ [⟨i, m⟩] }))
theorem newArena_iff {env : Env} (pg : Paged env) (size : Int) (h : Heap) (r : Rz Blk) : newArena env size h = r ↔ NewArenaAt env size h r := by
  obtain ⟨k, hk⟩ := pg
  have rd := rounded_iff (max h.size size) (roundup (max h.size size) env.page) k
  have un : ∀ m, Rounded (max h.size size) env.page m → m = roundup (max h.size size) env.page := fun m hm => by rw [hk] at hm ⊢; exact ((rounded_iff _ _ k).2 hm).symm
  have ex : Rounded (max h.size size) env.page (roundup (max h.size size) env.page) := by rw [hk]; exact (rounded_iff _ _ k).1 rfl
  constructor
  · intro e; refine ⟨_, if h.size < 4194304 then h.size * 2 else h.size, ex, ?_, ?_⟩
    · split
      · exact .inl ⟨by assumption, rfl⟩
      · exact .inr ⟨by omega, rfl⟩
    · rw [← e]; unfold newArena; dsimp only
      cases i : env.info with
      | some x => refine .inl ⟨x, rfl, ?_⟩; by_cases z : h.size < 4194304 <;> simp [z]
      | none => cases q : env.make with
        | error x => refine .inr (.inl ⟨x, rfl, rfl, ?_⟩); by_cases z : h.size < 4194304 <;> simp [z]
        | ok x => refine .inr (.inr ⟨x, rfl, rfl, ?_⟩); by_cases z : h.size < 4194304 <;> simp [z]
  · rintro ⟨m, now, hm, hn, q⟩
    rw [un m hm] at q
    have hn : now = if h.size < 4194304 then h.size * 2 else h.size := by
      rcases hn with ⟨a, b⟩ | ⟨a, b⟩
      · rw [if_pos a, b]
      · rw [if_neg (by omega), b]
    subst hn; unfold newArena; dsimp only
    rcases q with ⟨e, a, q⟩ | ⟨e, a, b, q⟩ | ⟨i, a, b, q⟩ <;> rw [q, a] <;> dsimp only <;> try rw [b]
    all_goals by_cases z : h.size < 4194304 <;> simp [z]
/-- _malloc: i is what bisect.bisect_left() gives for _lengths and size. Behind the end of the list a new arena. Else the last block of the list of the i-th length: KeyError(length) without such a list, IndexError when it is empty. A list that is empty then goes, and _lengths loses its i-th place. Follow the two ends of the block go. -/
def MallocInAt (env : Env) (size : Int) (h : Heap) (r : Rz Blk) : Prop := ∃ i, i = bisectLeft h.lengths size ∧ ((i = h.lengths.length ∧ NewArenaAt env size h r) ∨ (i ≠ h.lengths.length ∧ ∃ n, n = h.lengths.getD i 0 ∧
  ((h.lenToSeq n = none ∧ r = (.error (.len n), h)) ∨ (h.lenToSeq n = some [] ∧ r = (.error (.x (builtinX "IndexError" ["LookupError"] (cs "pop from empty list"))), h)) ∨
    ∃ l b, h.lenToSeq n = some (l ++ [b]) ∧ ∃ h', ((l = [] ∧ h' = { h with lenToSeq := h.lenToSeq.del n, lengths := h.lengths.eraseIdx i }) ∨ (l ≠ [] ∧ h' = { h with lenToSeq := h.lenToSeq.set n l })) ∧
      Follow (EndsAt b.arena b.start b.stop h') (fun _ h r => r = (.ok b, h)) r)))
theorem mallocIn_iff {env : Env} (pg : Paged env) (size : Int) (h : Heap) (r : Rz Blk) : mallocIn env size h = r ↔ MallocInAt env size h r := by
  unfold mallocIn MallocInAt; simp only [exists_eq_left]
  by_cases e : bisectLeft h.lengths size = h.lengths.length
  · rw [if_pos e]; simp only [e, true_and, ne_eq, not_true_eq_false, false_and, or_false]; exact newArena_iff pg size h r
  · rw [if_neg e]; simp only [e, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    cases q : h.lenToSeq (h.lengths.getD (bisectLeft h.lengths size) 0) with
    | none => simp [eq_iff _ r]
    | some seq =>
      rcases List.eq_nil_or_concat seq with rfl | ⟨l, b, rfl⟩
      · simp [eq_iff _ r]
      · simp only [List.concat_eq_append, List.getLast?_concat, List.dropLast_concat, reduceCtorEq, false_and, false_or, Option.some.injEq, List.append_eq_nil_iff, and_false, List.cons_ne_self]
        have b1 := fun h' => bind_iff (β := Blk) (ends_iff b.arena b.start b.stop h') (fun _ h r => eq_iff (.ok b, h) r) r
        constructor
        · intro w; refine ⟨l, b, rfl, ?_⟩
          by_cases z : l = []
          · rw [if_pos z] at w; exact ⟨_, .inl ⟨z, rfl⟩, (b1 _).1 w⟩
          · rw [if_neg z] at w; exact ⟨_, .inr ⟨z, rfl⟩, (b1 _).1 w⟩
        · rintro ⟨l', b', w, h', w1, w2⟩
          have wa := (List.append_inj' w rfl).1; have wb := List.singleton_inj.1 (List.append_inj' w rfl).2; clear w; subst wa wb
          rcases w1 with ⟨z, rfl⟩ | ⟨z, rfl⟩
          · rw [if_pos z]; exact (b1 _).2 w2
          · rw [if_neg z]; exact (b1 _).2 w2
/-- What stands behind the pending blocks in malloc: the wanted bytes n are rounded up to m, a multiple of 8; _malloc(m) gives a block; what it has behind m bytes is made free; (start, start + m) goes into the set of its arena, a new one if it has none; and the answer has these ends. -/
def CarveAt (env : Env) (n : Int) (h : Heap) (r : Rz Blk) : Prop := ∃ m, Rounded n 8 m ∧ Follow (MallocInAt env m h) (fun b h => Follow (fun r : Rz Unit => (b.start + m < b.stop ∧ AddFreeAt ⟨b.arena, b.start + m, b.stop⟩ h r) ∨ (b.stop ≤ b.start + m ∧ r = (.ok (), h))) fun _ h r =>
  ∃ l, ((h.allocated b.arena = none ∧ l = [(b.start, b.start + m)]) ∨ ∃ old, h.allocated b.arena = some old ∧ (((b.start, b.start + m) ∈ old ∧ l = old) ∨ ((b.start, b.start + m) ∉ old ∧ l = old ++ [(b.start, b.start + m)]))) ∧
    r = (.ok ⟨b.arena, b.start, b.start + m⟩, { h with allocated := h.allocated.set b.arena l })) r
theorem carve_iff {env : Env} (pg : Paged env) (n : Int) (h : Heap) (r : Rz Blk) : carve env n h = r ↔ CarveAt env n h r := by
  have key : ∀ m, m = roundup n 8 → (carve env n h = r ↔ Follow (MallocInAt env m h) (fun b h => Follow (fun r : Rz Unit => (b.start + m < b.stop ∧ AddFreeAt ⟨b.arena, b.start + m, b.stop⟩ h r) ∨ (b.stop ≤ b.start + m ∧ r = (.ok (), h))) fun _ h r =>
      ∃ l, ((h.allocated b.arena = none ∧ l = [(b.start, b.start + m)]) ∨ ∃ old, h.allocated b.arena = some old ∧ (((b.start, b.start + m) ∈ old ∧ l = old) ∨ ((b.start, b.start + m) ∉ old ∧ l = old ++ [(b.start, b.start + m)]))) ∧
        r = (.ok ⟨b.arena, b.start, b.start + m⟩, { h with allocated := h.allocated.set b.arena l })) r) := by
    rintro m rfl
    refine bind_iff (mallocIn_iff pg _ h) (fun b h r => bind_iff (fun q => ?_) (fun _ h r => ?_) r) r
    · by_cases z : b.start + roundup n 8 < b.stop
      · have : ¬b.stop ≤ b.start + roundup n 8 := by omega
        rw [if_pos z]; simp only [z, this, true_and, false_and, or_false]; exact addFree_iff _ _ _
      · have : b.stop ≤ b.start + roundup n 8 := by omega
        rw [if_neg z]; simp only [z, this, true_and, false_and, false_or]; exact eq_iff _ _
    · unfold addAllocated; cases h.allocated b.arena with
      | none => simp [eq_iff _ r]
      | some l => by_cases m : (b.start, b.start + roundup n 8) ∈ l <;> simp [m, eq_iff _ r]
  have ru := fun m => rounded_iff n m 3
  constructor
  · intro e; exact ⟨_, (ru _).1 rfl, (key _ rfl).1 e⟩
  · rintro ⟨m, h1, h2⟩; exact (key m ((ru m).2 h1).symm).2 h2
/-- What the argument comes to: c is what the two checks give, w the number of bytes that are wanted.
For an int or a bool n: below 0 a ValueError, from sys.maxsize on an OverflowError, each with the digits of n, or the ValueError of more than 4300 digits; else max(n, 1).
For a float x the texts have format(x, 'n'); below 1 one byte is wanted, and any other float that passes the checks, a nan too, is a TypeError, but only when it is rounded.
Every other value is a TypeError of the first check, with the name of its type. -/
def SizeAt (env : Env) (v : V) (c : Except X Unit) (w : Except X Int) : Prop :=
  (∃ n, numOf v = some n ∧ fltOf v = none ∧ (((n < 0 ∨ 9223372036854775807 ≤ n) ∧ Long n ∧ c = .error limitX) ∨
    (n < 0 ∧ ¬Long n ∧ c = .error (builtinX "ValueError" [] (cs "Size " ++ (Bd.num n ++ cs " out of range")))) ∨
    (9223372036854775807 ≤ n ∧ ¬Long n ∧ c = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "Size " ++ (Bd.num n ++ cs " too large")))) ∨
    (0 ≤ n ∧ n < 9223372036854775807 ∧ c = .ok () ∧ w = .ok (max n 1)))) ∨
  (∃ x, fltOf v = some x ∧ ((F64.lt x (F64.ofInt 0) = true ∧ c = .error (builtinX "ValueError" [] (cs "Size " ++ (env.fmt x ++ cs " out of range")))) ∨
    (F64.lt x (F64.ofInt 0) = false ∧ PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge = some true ∧ c = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "Size " ++ (env.fmt x ++ cs " too large")))) ∨
    (F64.lt x (F64.ofInt 0) = false ∧ PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge ≠ some true ∧ c = .ok () ∧
      ((F64.lt x (F64.ofInt 1) = true ∧ w = .ok 1) ∨ (F64.lt x (F64.ofInt 1) = false ∧ w = .error (builtinX "TypeError" [] (cs "unsupported operand type(s) for &: 'float' and 'int'"))))))) ∨
  (numOf v = none ∧ fltOf v = none ∧ c = .error (builtinX "TypeError" [] (cs "'<' not supported between instances of '" ++ (kindName v ++ cs "' and 'int'"))))
theorem size_is (env : Env) (v : V) : SizeAt env v (checkSize env v) (wanted v) := by
  cases f : fltOf v with
  | some x =>
    refine .inr (.inl ⟨x, f, ?_⟩)
    obtain ⟨s1, s2⟩ := size_float env v x f
    cases a : F64.lt x (F64.ofInt 0) with
    | true => exact .inl ⟨rfl, s1 a⟩
    | false =>
      obtain ⟨s2, s3⟩ := s2 a
      by_cases g : PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge = some true
      · exact .inr (.inl ⟨rfl, g, s2 g⟩)
      · obtain ⟨s4, s5, s6⟩ := s3 g
        refine .inr (.inr ⟨rfl, g, s4, ?_⟩)
        cases k : F64.lt x (F64.ofInt 1) with
        | true => exact .inl ⟨rfl, s5 k⟩
        | false => exact .inr ⟨rfl, s6 k⟩
  | none => cases e : numOf v with
    | none => exact .inr (.inr ⟨e, f, size_other env v e f⟩)
    | some n =>
      refine .inl ⟨n, e, f, ?_⟩
      obtain ⟨s1, s2, s3⟩ := size_int env v n e f
      by_cases l : Long n
      · by_cases a : n < 0
        · exact .inl ⟨.inl a, l, (s1 a).1 l⟩
        · by_cases b : 9223372036854775807 ≤ n
          · exact .inl ⟨.inr b, l, (s2 b).1 l⟩
          · exact .inr (.inr (.inr ⟨by omega, by omega, (s3 (by omega) (by omega)).1, (s3 (by omega) (by omega)).2⟩))
      · by_cases a : n < 0
        · exact .inr (.inl ⟨a, l, (s1 a).2 l⟩)
        · by_cases b : 9223372036854775807 ≤ n
          · exact .inr (.inr (.inl ⟨b, l, (s2 b).2 l⟩))
          · exact .inr (.inr (.inr ⟨by omega, by omega, (s3 (by omega) (by omega)).1, (s3 (by omega) (by omega)).2⟩))
theorem size_only {env : Env} {v : V} {c : Except X Unit} {w : Except X Int} (s : SizeAt env v c w) : c = checkSize env v ∧ (c = .ok () → w = wanted v) := by
  rcases s with ⟨n, e, f, s⟩ | ⟨x, f, s⟩ | ⟨e, f, s⟩
  · obtain ⟨s1, s2, s3⟩ := size_int env v n e f
    rcases s with ⟨a | a, l, rfl⟩ | ⟨a, l, rfl⟩ | ⟨a, l, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · exact ⟨((s1 a).1 l).symm, fun q => by cases q⟩
    · exact ⟨((s2 a).1 l).symm, fun q => by cases q⟩
    · exact ⟨((s1 a).2 l).symm, fun q => by cases q⟩
    · exact ⟨((s2 a).2 l).symm, fun q => by cases q⟩
    · exact ⟨(s3 a b).1.symm, fun _ => (s3 a b).2.symm⟩
  · obtain ⟨s1, s2⟩ := size_float env v x f
    rcases s with ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩
    · exact ⟨(s1 a).symm, fun q => by cases q⟩
    · exact ⟨((s2 a).1 b).symm, fun q => by cases q⟩
    · exact ⟨((s2 a).2 b).1.symm, fun _ => (((s2 a).2 b).2.1 k).symm⟩
    · exact ⟨((s2 a).2 b).1.symm, fun _ => (((s2 a).2 b).2.2 k).symm⟩
  · exact ⟨s.trans (size_other env v e f).symm, fun q => by rw [s] at q; cases q⟩
/-- malloc: an exception of the checks changes nothing. In another process than that of the heap all of it is made anew, with the default size and a new lock, before the lock is taken; a lock that is held in the same process makes the call wait. With the lock held _n_mallocs goes up by 1, the pending blocks are made free, and then comes CarveAt; a float above 1 raises only there. -/
def MallocAt (env : Env) (v : V) (h : Heap) (r : Option (Rz Blk)) : Prop := ∃ c w, SizeAt env v c w ∧ ((∃ e, c = .error e ∧ r = some (.error (.x e), h)) ∨ (c = .ok () ∧
  ∃ g : Heap, ((env.pid = h.lastpid ∧ g = h) ∨ (env.pid ≠ h.lastpid ∧ g = { lastpid := env.pid, size := env.page, asked := h.asked })) ∧
    ((g.locked = true ∧ r = none) ∨ (g.locked = false ∧ ∃ q, r = some q ∧ Unlocked (Follow (PendingAt { g with locked := true, mallocs := g.mallocs + 1 }) fun _ h r => (∃ e, w = .error e ∧ r = (.error (.x e), h)) ∨ ∃ n, w = .ok n ∧ CarveAt env n h r) q))))
theorem malloc_iff {env : Env} (pg : Paged env) (v : V) (h : Heap) (r : Option (Rz Blk)) : malloc env v h = r ↔ MallocAt env v h r := by
  unfold malloc MallocAt
  have is := size_is env v
  cases c : checkSize env v with
  | error e =>
    constructor
    · intro q; exact ⟨_, _, is, .inl ⟨e, c, q.symm⟩⟩
    · rintro ⟨c', w, s, ⟨e', h1, h2⟩ | ⟨h1, _⟩⟩
      · have := (size_only s).1; rw [h1, c] at this; cases this; exact h2.symm
      · have := (size_only s).1; rw [h1, c] at this; cases this
  | ok u =>
    have tail : ∀ g : Heap, (if g.locked = true then none else some (unlock ((freePending { g with locked := true, mallocs := g.mallocs + 1 }).bind fun _ h => match wanted v with | .error e => (.error (.x e), h) | .ok n => carve env n h))) = r ↔
        ((g.locked = true ∧ r = none) ∨ (g.locked = false ∧ ∃ q, r = some q ∧ Unlocked (Follow (PendingAt { g with locked := true, mallocs := g.mallocs + 1 }) fun _ h r => (∃ e, wanted v = .error e ∧ r = (.error (.x e), h)) ∨ ∃ n, wanted v = .ok n ∧ CarveAt env n h r) q)) := fun g => by
      have b := unlock_iff (bind_iff (β := Blk) (k := fun _ h => match wanted v with | .error e => (.error (.x e), h) | .ok n => carve env n h) (pending_iff { g with locked := true, mallocs := g.mallocs + 1 }) fun _ h r => (by
        cases wanted v with
        | error e => simp [eq_iff _ r]
        | ok n => simp only [reduceCtorEq, false_and, exists_false, false_or, Except.ok.injEq, exists_eq_left']; exact carve_iff pg n h r :
          (match wanted v with | .error e => (.error (.x e), h) | .ok n => carve env n h) = r ↔ (∃ e, wanted v = .error e ∧ r = (.error (.x e), h)) ∨ ∃ n, wanted v = .ok n ∧ CarveAt env n h r))
      cases g.locked
      · simp only [Bool.false_eq_true, if_false, false_and, false_or, true_and]
        constructor
        · intro e; exact ⟨_, e.symm, (b _).1 rfl⟩
        · rintro ⟨q, rfl, e⟩; rw [(b q).2 e]
      · simp [eq_iff _ r]
    dsimp only
    constructor
    · intro e; refine ⟨_, _, is, .inr ⟨c, _, ?_, (tail _).1 e⟩⟩
      by_cases p : env.pid = h.lastpid
      · exact .inl ⟨p, if_neg (not_not_intro p)⟩
      · exact .inr ⟨p, if_pos p⟩
    · rintro ⟨c', w, s, ⟨e, h1, h2⟩ | ⟨h0, g, h1, h2⟩⟩
      · have := (size_only s).1; rw [h1, c] at this; cases this
      · rw [(size_only s).2 h0] at h2
        have : (if env.pid ≠ h.lastpid then { init env none with asked := h.asked } else h) = g := by
          rcases h1 with ⟨p, rfl⟩ | ⟨p, rfl⟩
          · exact if_neg (not_not_intro p)
          · exact if_pos p
        rw [this]; exact (tail g).2 h2

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
