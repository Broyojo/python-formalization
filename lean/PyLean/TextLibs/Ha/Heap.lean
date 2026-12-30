import PyLean.TextLibs.Ha.Laws

/-! Lib/multiprocessing/heap.py: _free_pending_blocks, free and malloc, and what free() makes of the heap behind malloc() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem Kept.refl (h : Heap) : Kept h h := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- The pending blocks are in use, and none is there twice. -/
def PendingOk (h : Heap) : Prop := h.pending.Nodup ∧ ∀ i ∈ h.pending, ∃ b, i = .blk b ∧ Used h b
theorem Inv.other {h h' : Heap} {F : List Blk} (i : Inv h F) (e : h' = { h with pending := h'.pending, locked := h'.locked, mallocs := h'.mallocs, frees := h'.frees, lastpid := h'.lastpid, size := h'.size, asked := h'.asked }) : Inv h' F ∧ ∀ b, Used h' b ↔ Used h b := by
  have ea : h'.allocated = h.allocated := by rw [e]
  have er : h'.arenas = h.arenas := by rw [e]
  have eu : ∀ b, Used h' b ↔ Used h b := fun b => by unfold Used; rw [ea]
  refine ⟨⟨by rw [e]; exact ⟨i.tables.sorted, i.tables.lengths, i.tables.seqs, i.tables.starts, i.tables.stops⟩, ?_, by rw [ea, er]; exact i.sets, by rw [ea]; exact i.nodups, by rw [ea]; exact i.small⟩, eu⟩
  rw [er, funext fun b => propext (eu b)]; exact i.tiled

/-! ### _free_pending_blocks -/
/-- On a heap whose tables fit together: no exception, no block is pending any more, and exactly those that were are not in use any more. -/
def PendingUsed (p : Heap → Rz Unit) : Prop := ∀ h F, Inv h F → PendingOk h → ∃ h' F', p h = (.ok (), h') ∧ Inv h' F' ∧ h'.pending = [] ∧ (∀ b, Used h' b ↔ Used h b ∧ .blk b ∉ h.pending) ∧ h'.lastpid = h.lastpid ∧ h'.locked = h.locked ∧ h'.mallocs = h.mallocs ∧ h'.frees = h.frees ∧ h'.size = h.size ∧ h'.asked = h.asked
theorem dropLen_kept (n : Int) (b : Blk) (h : Heap) : Kept h (dropLen n b h).2 := by
  unfold dropLen; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem dropEnds_kept (a : Arena) (s e : Int) (h : Heap) : Kept h (dropEnds a s e h).2 := by
  unfold dropEnds; dsimp only; repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem bind_kept {α β : Type} {r : Rz α} {k : α → Heap → Rz β} {h : Heap} (a : Kept h r.2) (b : ∀ x h, Kept h (k x h).2) : Kept h (r.bind k).2 := by
  rcases r with ⟨e | x, h'⟩
  · exact a
  · exact a.trans (b x h')
theorem absorb_kept (b : Blk) (h : Heap) : Kept h (absorb b h).2 := bind_kept (dropEnds_kept _ _ _ _) fun _ _ => bind_kept (dropLen_kept _ _ _) fun _ _ => Kept.refl _
theorem addFree_kept (b : Blk) (h : Heap) : Kept h (addFree b h).2 := by
  unfold addFree
  refine bind_kept (?_ : Kept h (leftEdge b h).2) fun s h => bind_kept (?_ : Kept h (rightEdge b h).2) fun e h => ?_
  · unfold leftEdge; split
    · exact Kept.refl _
    · exact bind_kept (absorb_kept _ _) fun _ _ => Kept.refl _
  · unfold rightEdge; split
    · exact Kept.refl _
    · exact bind_kept (absorb_kept _ _) fun _ _ => Kept.refl _
  · show Kept h (insertFree _ h); unfold insertFree; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem discard_kept (a : Arena) (h : Heap) : Kept h (discardArena a h).2 := by
  unfold discardArena; split
  · exact Kept.refl _
  · split
    · exact Kept.refl _
    · split
      · refine Kept.trans (b := { h with allocated := h.allocated.del a }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (bind_kept (dropEnds_kept _ _ _ _) fun _ h => ?_)
        split
        · exact Kept.trans (b := { h with arenas := h.arenas.erase a }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (dropLen_kept _ _ _)
        · exact Kept.refl _
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem freeOne_kept (i : Item) (h : Heap) : Kept h (freeOne i h).2 := by
  cases i with
  | other v => exact Kept.refl _
  | blk b =>
    refine bind_kept (addFree_kept b h) fun _ h => ?_
    unfold removeAllocated; dsimp only; split
    · split
      · exact Kept.trans (b := { h with allocated := _ }) ⟨rfl, rfl, rfl, rfl, rfl⟩ (discard_kept _ _)
      · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem pending_step {h : Heap} {l : List Item} {i : Item} (e : h.pending = l ++ [i]) : freePending h = (freeOne i { h with pending := l }).bind fun _ h => freePending h := by
  have step : freePending h = (freeOne i { h with pending := l }).bind fun _ h => freePendingN l.length h := by
    unfold freePending; rw [e, List.length_append]; simp only [List.length_singleton, freePendingN, e, List.getLast?_concat, List.dropLast_concat]
  rw [step]
  have k := freeOne_kept i { h with pending := l }
  rcases q : freeOne i { h with pending := l } with ⟨x | x, h'⟩
  · rfl
  · rw [q] at k; have : h'.pending = l := k.2.2.1
    rw [bind_ok, bind_ok]; unfold freePending; rw [this]
theorem pending_used : PendingUsed freePending := by
  have go : ∀ n h F, h.pending.length = n → Inv h F → PendingOk h → ∃ h' F', freePendingN n h = (.ok (), h') ∧ Inv h' F' ∧ h'.pending = [] ∧ (∀ b, Used h' b ↔ Used h b ∧ .blk b ∉ h.pending) ∧ h'.lastpid = h.lastpid ∧ h'.locked = h.locked ∧ h'.mallocs = h.mallocs ∧ h'.frees = h.frees ∧ h'.size = h.size ∧ h'.asked = h.asked := by
    intro n
    induction n with
    | zero => intro h F e i _; have e := List.eq_nil_of_length_eq_zero e; exact ⟨h, F, rfl, i, e, fun b => by simp [e], rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ n ih =>
      intro h F e i ⟨p1, p2⟩
      have ne : h.pending ≠ [] := fun q => by rw [q] at e; cases e
      obtain ⟨l, x, el⟩ : ∃ l x, h.pending = l ++ [x] := ⟨_, _, (List.dropLast_concat_getLast ne).symm⟩
      rw [el] at p1 p2 e
      obtain ⟨b, rfl, ub⟩ := p2 x (by simp)
      obtain ⟨p3, _, p4⟩ := List.nodup_append.1 p1
      obtain ⟨i1, u1⟩ := i.other (h' := { h with pending := l }) rfl
      obtain ⟨h2, F2, q1, q2, q3, _, _, ⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := freeOne_law b _ F i1 ((u1 b).2 ub)
      change h2.pending = l at k3
      obtain ⟨h3, F3, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := ih h2 F2 (by rw [k3]; simpa using e) q2 ⟨by rw [k3]; exact p3, fun x hx => by
        rw [k3] at hx; obtain ⟨c, rfl, uc⟩ := p2 x (List.mem_append_left _ hx)
        exact ⟨c, rfl, (q3 c).2 ⟨(u1 c).2 uc, fun q => p4 _ hx _ (List.mem_singleton.2 rfl) (by rw [q])⟩⟩⟩
      refine ⟨h3, F3, ?_, r2, r3, fun c => ?_, r5.trans k1, r6.trans k2, r7.trans k4, r8.trans k5, r9.trans k6, r10.trans k7⟩
      · simp only [freePendingN, el, List.getLast?_concat, List.dropLast_concat]
        dsimp only at q1; show Rz.bind (Rz.bind _ _) _ = _
        rw [q1, bind_ok, r1]
      · rw [r4, q3, u1, k3, el]; simp only [List.mem_append, List.mem_singleton, Item.blk.injEq, not_or]
        exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  exact fun h F i p => go _ h F rfl i p

/-! ### free on a heap whose tables fit together -/
/-- For a block in use that is not pending, in the process of the heap and while nobody holds the lock: no exception, and exactly it and the pending blocks are not in use any more. -/
def FreeUsed (p : Env → Item → Heap → Rz Unit) : Prop := ∀ env h F b, env.pid = h.lastpid → h.locked = false → Inv h F → PendingOk h → Used h b → .blk b ∉ h.pending →
  ∃ h' F', p env (.blk b) h = (.ok (), h') ∧ Inv h' F' ∧ h'.locked = false ∧ h'.pending = [] ∧ (∀ c, Used h' c ↔ Used h c ∧ .blk c ∉ h.pending ∧ c ≠ b) ∧ h'.frees = h.frees + 1 ∧ h'.mallocs = h.mallocs ∧ h'.lastpid = h.lastpid ∧ h'.size = h.size ∧ h'.asked = h.asked
theorem free_used : FreeUsed free := fun env h F b e l iv pk ub nb => by
  unfold free; rw [if_neg (not_not_intro e), if_neg (by rw [l]; exact Bool.false_ne_true)]
  obtain ⟨i1, u1⟩ := iv.other (h' := { h with locked := true, frees := h.frees + 1 }) rfl
  obtain ⟨h2, F2, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := pending_used _ F i1 ⟨pk.1, fun x hx => (pk.2 x hx).imp fun c q => ⟨q.1, (u1 c).2 q.2⟩⟩
  obtain ⟨h3, F3, q1, q2, q3, _, _, ⟨k1, k2, k3, k4, k5⟩, k6, k7⟩ := freeOne_law b h2 F2 r2 ((r4 b).2 ⟨(u1 b).2 ub, nb⟩)
  rw [r1, bind_ok]
  dsimp only at q1; show ∃ h' F', unlock (Rz.bind _ _) = _ ∧ _
  rw [q1]
  obtain ⟨i4, u4⟩ := q2.other (h' := { h3 with locked := false }) rfl
  exact ⟨_, F3, rfl, i4, rfl, k3.trans r3, fun c => by rw [u4, q3, r4, u1]; exact and_assoc, k5.trans r8, k4.trans r7, k1.trans r5, k6.trans r9, k7.trans r10⟩

/-! ### The checks of malloc() -/
/-- For an int or a bool n: below 0 a ValueError, from sys.maxsize on an OverflowError, each with the digits of n (or the ValueError of more than 4300 digits); else max(n, 1) bytes are wanted. -/
def SizeInt (p : Env → V → Except X Unit) (q : V → Except X Int) : Prop := ∀ env v n, numOf v = some n → fltOf v = none →
  (n < 0 → (Long n → p env v = .error limitX) ∧ (¬Long n → p env v = .error (builtinX "ValueError" [] (cs "Size " ++ (Bd.num n ++ cs " out of range"))))) ∧
  (9223372036854775807 ≤ n → (Long n → p env v = .error limitX) ∧ (¬Long n → p env v = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "Size " ++ (Bd.num n ++ cs " too large"))))) ∧
  (0 ≤ n → n < 9223372036854775807 → p env v = .ok () ∧ q v = .ok (max n 1))
/-- For a float x the texts have format(x, 'n'); below 1 one byte is wanted, and any other float in the range, a nan too, is a TypeError, but only when the pending blocks have been made free. -/
def SizeFloat (p : Env → V → Except X Unit) (q : V → Except X Int) : Prop := ∀ env v x, fltOf v = some x →
  (F64.lt x (F64.ofInt 0) = true → p env v = .error (builtinX "ValueError" [] (cs "Size " ++ (env.fmt x ++ cs " out of range")))) ∧
  (F64.lt x (F64.ofInt 0) = false → (PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge = some true → p env v = .error (builtinX "OverflowError" ["ArithmeticError"] (cs "Size " ++ (env.fmt x ++ cs " too large")))) ∧
    (PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge ≠ some true → p env v = .ok () ∧ (F64.lt x (F64.ofInt 1) = true → q v = .ok 1) ∧ (F64.lt x (F64.ofInt 1) = false → q v = .error (builtinX "TypeError" [] (cs "unsupported operand type(s) for &: 'float' and 'int'")))))
/-- Every other value is a TypeError with the name of its type. -/
def SizeOther (p : Env → V → Except X Unit) : Prop := ∀ env v, numOf v = none → fltOf v = none → p env v = .error (builtinX "TypeError" [] (cs "'<' not supported between instances of '" ++ (kindName v ++ cs "' and 'int'")))
theorem size_int : SizeInt checkSize wanted := fun env v n e f => by
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · constructor <;> intro l <;> simp [checkSize, fmtSize, digitsN, e, f, h, l]
  · have : ¬n < 0 := by omega
    constructor <;> intro l <;> simp [checkSize, fmtSize, digitsN, e, f, this, h, l]
  · have a : ¬n < 0 := by omega
    have b : ¬maxsize ≤ n := by show ¬9223372036854775807 ≤ n; omega
    simp [checkSize, wanted, e, f, a, b]
theorem size_float : SizeFloat checkSize wanted := fun env v x f => by
  refine ⟨fun h => by simp [checkSize, fmtSize, f, h], fun h => ⟨fun g => by simp [checkSize, fmtSize, f, h, g], fun g => ⟨?_, fun k => by simp [wanted, f, k], fun k => by simp [wanted, f, k, typeX]⟩⟩⟩
  have : (PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge).getD false = false := by
    cases q : PyLean.Binary64.float_richcompare x (.int 9223372036854775807) .ge with
    | none => rfl
    | some b => cases b; rfl; exact absurd q g
  simp [checkSize, f, h, this]
theorem size_other : SizeOther checkSize := fun env v e f => by simp [checkSize, e, f, typeX]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
