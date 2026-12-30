import PyLean.TextLibs.Ha.Exact

/-! Lib/multiprocessing/heap.py: malloc() on a heap whose tables fit together, and free() behind malloc() -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-- What an arena can give: util.info() and Arena() do not raise, and the new arena is another object than those that the heap has. -/
def Fresh (env : Env) (h : Heap) : Prop := env.info = none ∧ ∃ i, env.make = .ok i ∧ ∀ a ∈ h.arenas, a.id ≠ i

/-- The first m bytes of the block b are given away, and the rest is free. -/
theorem give_ok {h : Heap} {F : List Blk} {U : Blk → Prop} {b : Blk} {m : Int} (s : Shows h F) (t : Tiled h.arenas F U) (u : U b) (h0 : 0 < m) (h1 : m ≤ b.stop - b.start) (h8 : 8 ∣ m) (no : ∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop) :
    ∃ h', (if b.start + m < b.stop then addFree ⟨b.arena, b.start + m, b.stop⟩ h else (.ok (), h)) = (.ok (), h') ∧ SameRest h h' ∧ ∃ F', F' = (if b.start + m < b.stop then F ++ [⟨b.arena, b.start + m, b.stop⟩] else F) ∧ Shows h' F' ∧ Tiled h.arenas F' fun c => (U c ∧ c ≠ b) ∨ c = ⟨b.arena, b.start, b.start + m⟩ := by
  by_cases z : b.start + m < b.stop
  · simp only [if_pos z]
    obtain ⟨u1, u2, u3, u4⟩ := t.used_in b u
    have ap : ∀ c ∈ F, c.arena = b.arena → (c.stop ≤ b.start ∨ b.stop ≤ c.start) ∧ c.start < c.stop := fun c hc ha => ⟨(t.free_used c hc b u).at ha, t.good.pos c hc⟩
    have nt : ∀ c ∈ F, c.arena = b.arena → c.stop ≠ b.start + m := fun c hc ha => by have := ap c hc ha; omega
    obtain ⟨h', x, y, p1, p2, l, r, p3⟩ := addFree_shows ⟨b.arena, b.start + m, b.stop⟩ h F s t.good z fun c hc => by
      by_cases ha : c.arena = b.arena
      · have := ap c hc ha; exact .inr (by show b.stop ≤ c.start ∨ c.stop ≤ b.start + m; omega)
      · exact .inl (Ne.symm ha)
    have ex : x = b.start + m := l.2 nt
    have ey : y = b.stop := r.2 no
    subst ex ey
    have fe : (F.filter fun c => ¬Touches c ⟨b.arena, b.start + m, b.stop⟩) = F := List.filter_eq_self.2 fun c hc => decide_eq_true fun q => q.2.elim (nt c hc q.1) (no c hc q.1)
    rw [fe] at p3
    exact ⟨h', p1, p2, _, rfl, p3, t.cut u (by omega) z (Int.dvd_add (t.aligned b (.inr u)).1 h8) no⟩
  · simp only [if_neg z]
    have : b.start + m = b.stop := by omega
    refine ⟨h, rfl, rfl, _, rfl, s, ?_⟩
    rw [this]
    have : (fun c => (U c ∧ c ≠ b) ∨ c = (⟨b.arena, b.start, b.stop⟩ : Blk)) = U := funext fun c => propext ⟨fun q => q.elim (·.1) fun e => by rw [e]; exact u, fun q => by
      by_cases e : c = b
      · exact .inr e
      · exact .inl ⟨q, e⟩⟩
    rw [this]; exact t

/-- The set of an arena with one more block -/
theorem add_used {h h' : Heap} {F : List Blk} {As : List Arena} {U : Blk → Prop} {b : Blk} (s : Shows h' F) (t : Tiled As F fun c => U c ∨ c = b) (ar : h'.arenas = As) (al : h'.allocated = h.allocated) (us : ∀ c, U c ↔ Used h c) (nb : ¬Used h b)
    (sets : ∀ a, a ∈ As ↔ a = b.arena ∨ h.allocated a ≠ none) (nd : ∀ a l, h.allocated a = some l → l.Nodup) (sm : ∀ a, h.allocated a = some [] → a.size < 4194304) :
    ∃ h'', addAllocated b.arena (b.start, b.stop) h' = h'' ∧ h'' = { h' with allocated := h.allocated.set b.arena ((h.allocated b.arena).getD [] ++ [(b.start, b.stop)]) } ∧ Inv h'' F ∧ ∀ c, Used h'' c ↔ Used h c ∨ c = b := by
  have nin : (b.start, b.stop) ∉ (h.allocated b.arena).getD [] := fun q => by
    cases e : h.allocated b.arena with
    | none => rw [e] at q; cases q
    | some l => rw [e] at q; exact nb ⟨l, e, q⟩
  have eq : addAllocated b.arena (b.start, b.stop) h' = { h' with allocated := h.allocated.set b.arena ((h.allocated b.arena).getD [] ++ [(b.start, b.stop)]) } := by
    unfold addAllocated; rw [al]; dsimp only; rw [if_neg nin]
  have uu : ∀ c, Used { h' with allocated := h.allocated.set b.arena ((h.allocated b.arena).getD [] ++ [(b.start, b.stop)]) } c ↔ Used h c ∨ c = b := fun c => by
    unfold Used Tab.set; dsimp only
    by_cases q : c.arena = b.arena
    · simp only [q, if_true, Option.some.injEq, exists_eq_left', List.mem_append, List.mem_singleton]
      constructor
      · rintro (w | w)
        · refine .inl ?_; cases e : h.allocated b.arena with
          | none => rw [e] at w; cases w
          | some l => rw [e] at w; exact ⟨l, rfl, w⟩
        · refine .inr ?_; cases c; cases b; simp_all
      · rintro (⟨l, e, w⟩ | rfl)
        · rw [e]; exact .inl w
        · exact .inr rfl
    · simp only [q, if_false]; exact ⟨.inl, fun w => w.elim id fun e => absurd (by rw [e]) q⟩
  refine ⟨_, eq, rfl, ⟨⟨s.sorted, s.lengths, s.seqs, s.starts, s.stops⟩, ?_, fun a => ?_, fun a l e => ?_, fun a e => ?_⟩, uu⟩
  · show Tiled h'.arenas F _
    rw [show Used _ = fun c => Used h c ∨ c = b from funext fun c => propext (uu c), ar]
    have : (fun c => U c ∨ c = b) = fun c => Used h c ∨ c = b := funext fun c => by rw [us]
    rw [← this]; exact t
  · show a ∈ h'.arenas ↔ _
    rw [ar, sets]; unfold Tab.set; dsimp only; split
    · rename_i q; simp [q]
    · rename_i q; simp [q]
  · unfold Tab.set at e; dsimp only at e; split at e
    · cases e; refine List.nodup_append.2 ⟨?_, by simp, by intro x hx y hy q; rw [List.mem_singleton.1 hy] at q; exact nin (q ▸ hx)⟩
      cases e : h.allocated b.arena with
      | none => simp
      | some l => exact nd _ l e
    · exact nd a l e
  · unfold Tab.set at e; dsimp only at e; split at e
    · simp at e
    · exact sm a e

/-- For n wanted bytes: a block with 8 bytes more at most, at a multiple of 8, which shares no byte with a block in use and is one now. When a free block is large enough, it is the first part of the shortest such, the one that became free last; the rest of it is free, and no arena is made. Else it is the first part of a new arena, the last one now. -/
def CarveUsed (p : Env → Int → Heap → Rz Blk) : Prop := ∀ env n h F, 0 < n → Paged env → (4096 ∣ env.page) → Inv h F → ∀ m, Rounded n 8 m →
  ((∃ c ∈ F, m ≤ c.stop - c.start) → ∃ b h', p env n h = (.ok ⟨b.arena, b.start, b.start + m⟩, h') ∧ b ∈ F ∧ m ≤ b.stop - b.start ∧ (∀ c ∈ F, m ≤ c.stop - c.start → b.stop - b.start ≤ c.stop - c.start) ∧
      (∃ F₁ F₂, F = F₁ ++ b :: F₂ ∧ ∀ c ∈ F₂, c.stop - c.start ≠ b.stop - b.start) ∧ ¬Used h ⟨b.arena, b.start, b.start + m⟩ ∧
      Inv h' (F.erase b ++ if b.start + m < b.stop then [⟨b.arena, b.start + m, b.stop⟩] else []) ∧ (∀ c, Used h' c ↔ Used h c ∨ c = ⟨b.arena, b.start, b.start + m⟩) ∧
      h' = { h with lengths := h'.lengths, lenToSeq := h'.lenToSeq, startTo := h'.startTo, stopTo := h'.stopTo, allocated := h.allocated.set b.arena ((h.allocated b.arena).getD [] ++ [(b.start, b.start + m)]) }) ∧
  ((∀ c ∈ F, c.stop - c.start < m) → Fresh env h → 0 < env.page → ∃ a h' F', p env n h = (.ok ⟨a, 0, m⟩, h') ∧ m ≤ a.size ∧ Inv h' F' ∧ a ∉ h.arenas ∧ h'.arenas = h.arenas ++ [a] ∧ (∀ c, Used h' c ↔ Used h c ∨ c = ⟨a, 0, m⟩) ∧ Kept h h')
theorem carve_used : CarveUsed carve := fun env n h F hn pg pd iv m hm => by
  have em : roundup n 8 = m := (rounded_iff n m 3).2 hm
  obtain ⟨m1, m2, m3⟩ := hm
  have tl := iv.tiled
  constructor
  · intro ex
    obtain ⟨b, h1, p1, hb, p2, p3, p4, p5, p6⟩ := (mallocIn_shows env m h F iv.tables tl.good).2 ex
    obtain ⟨k1, k2, k3, k4, k5⟩ := p5.kept
    have ub : ¬Used h b := fun u => by have := (tl.free_used b hb b u).at rfl; have := tl.good.pos b hb; omega
    have t1 := tl.take hb
    have no : ∀ c ∈ F.erase b, c.arena = b.arena → c.start ≠ b.stop := fun c hc ha => (tl.joined b hb c (List.mem_of_mem_erase hc) ha.symm).symm
    obtain ⟨h2, q1, q2, F', ef, q3, q4⟩ := give_ok (U := fun c => Used h c ∨ c = b) p6 (by rw [k5]; exact t1) (.inr rfl) (by omega) p2 m1 no
    obtain ⟨k1', k2', k3', k4', k5'⟩ := q2.kept
    have nu : ¬Used h ⟨b.arena, b.start, b.start + m⟩ := fun u => by
      have o : b.stop ≤ b.start ∨ b.start + m ≤ b.start := (tl.free_used b hb _ u).at rfl; have := tl.good.pos b hb; omega
    have ue : (fun c => ((Used h c ∨ c = b) ∧ c ≠ b) ∨ c = (⟨b.arena, b.start, b.start + m⟩ : Blk)) = fun c => Used h c ∨ c = ⟨b.arena, b.start, b.start + m⟩ := funext fun c => propext
      ⟨fun q => q.elim (fun q => .inl (q.1.resolve_right q.2)) .inr, fun q => q.elim (fun q => .inl ⟨.inl q, fun e => ub (e ▸ q)⟩) .inr⟩
    rw [ue, k5] at q4
    obtain ⟨h3, r1, r2, r3, r4⟩ := add_used (h := h) (b := ⟨b.arena, b.start, b.start + m⟩) q3 q4 (k5'.trans k5) (k4'.trans k4) (fun _ => Iff.rfl) nu (fun a => ⟨fun q => .inr ((iv.sets a).1 q), fun q => q.elim (fun e => e ▸ (tl.free_in b hb).1) fun q => (iv.sets a).2 q⟩) iv.nodups iv.small
    refine ⟨b, h3, ?_, hb, p2, p3, p4, nu, ?_, r4, ?_⟩
    · unfold carve; dsimp only; rw [em, p1, bind_ok, q1, bind_ok]; exact congrArg _ r1
    · have : (F.erase b ++ if b.start + m < b.stop then [⟨b.arena, b.start + m, b.stop⟩] else []) = F' := by rw [ef]; split <;> simp
      rw [this]; exact r3
    · rw [r2]; unfold SameRest at p5 q2; rw [q2]; rw [p5]
  · rintro lt ⟨f1, i, f2, f3⟩ pp
    obtain ⟨k, hk⟩ := id pg
    obtain ⟨L, now, ⟨l1, l2, l3⟩, _, q⟩ := (newArena_iff pg m h _).1 rfl
    have q := (q.resolve_left (by rintro ⟨e, a, _⟩; rw [f1] at a; cases a)).resolve_left (by rintro ⟨e, _, a, _⟩; rw [f2] at a; cases a)
    obtain ⟨j, _, ej, q⟩ := q
    rw [f2] at ej; cases ej
    have na : (⟨i, L⟩ : Arena) ∉ h.arenas := fun w => f3 _ w rfl
    have t1 := tl.arena (a := ⟨i, L⟩) na (by show 0 < L; omega) (Int.dvd_trans (by decide : (8:Int) ∣ 4096) (Int.dvd_trans pd l1))
    generalize e1 : ({ h with size := now, asked := h.asked ++ [.info L, .arena L], arenas := h.arenas ++ [⟨i, L⟩] } : Heap) = h1 at q
    have a1 : h1.arenas = h.arenas ++ [⟨i, L⟩] := by rw [← e1]
    have b1 : h1.allocated = h.allocated := by rw [← e1]
    have s1 : Shows h1 F := by rw [← e1]; exact ⟨iv.tables.sorted, iv.tables.lengths, iv.tables.seqs, iv.tables.starts, iv.tables.stops⟩
    have ge : m ≤ L := by omega
    have no : ∀ c ∈ F, c.arena = (⟨i, L⟩ : Arena) → c.start ≠ L := fun c hc ha => absurd (ha ▸ (tl.free_in c hc).1) na
    obtain ⟨h2, q1, q2, F', _, q3, q4⟩ := give_ok (U := fun c => Used h c ∨ c = ⟨⟨i, L⟩, 0, L⟩) (b := ⟨⟨i, L⟩, 0, L⟩) (m := m) s1 (by rw [a1]; exact t1) (.inr rfl) (by omega) (by show m ≤ L - 0; omega) m1 no
    obtain ⟨k1', k2', k3', k4', k5'⟩ := q2.kept
    simp only [Int.zero_add] at q1 q4
    have nu : ∀ x, ¬Used h ⟨⟨i, L⟩, 0, x⟩ := fun x u => na (tl.used_in _ u).1
    have ue : (fun c => ((Used h c ∨ c = (⟨⟨i, L⟩, 0, L⟩ : Blk)) ∧ c ≠ ⟨⟨i, L⟩, 0, L⟩) ∨ c = (⟨⟨i, L⟩, 0, m⟩ : Blk)) = fun c => Used h c ∨ c = ⟨⟨i, L⟩, 0, m⟩ := funext fun c => propext
      ⟨fun q => q.elim (fun q => .inl (q.1.resolve_right q.2)) .inr, fun q => q.elim (fun q => .inl ⟨.inl q, fun e => nu _ (e ▸ q)⟩) .inr⟩
    rw [ue, a1] at q4
    obtain ⟨h3, r1, r2, r3, r4⟩ := add_used (h := h) (b := ⟨⟨i, L⟩, 0, m⟩) q3 q4 (k5'.trans a1) (k4'.trans b1) (fun _ => Iff.rfl) (nu m) (fun a => by rw [List.mem_append, List.mem_singleton, iv.sets a]; exact Or.comm) iv.nodups iv.small
    refine ⟨⟨i, L⟩, h3, F', ?_, ge, r3, na, ?_, r4, ?_⟩
    · unfold carve; dsimp only; rw [em, (mallocIn_shows env m h F iv.tables tl.good).1 lt, q, bind_ok]; simp only [Int.zero_add]; rw [q1, bind_ok]; exact congrArg _ r1
    · rw [r2]; exact k5'.trans a1
    · have : Kept h h1 := by rw [← e1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have := this.trans k1'; rw [r2]; exact this

/-- malloc(n) for an int from 0 up to sys.maxsize, in the process of the heap and while nobody holds the lock, on a heap whose tables fit together: max(n, 1) rounded up to a multiple of 8 is the length of the answer; it begins at a multiple of 8, lies in an arena of the heap, and shares no byte with a block that is in use; it is in use now, the pending blocks are not any more, and all others are as before. The tables fit together again, so this holds for the next call. -/
def MallocUsed (p : Env → V → Heap → Option (Rz Blk)) : Prop := ∀ env v n h F, numOf v = some n → fltOf v = none → 0 ≤ n → n < 9223372036854775807 → env.pid = h.lastpid → h.locked = false → Paged env → 4096 ∣ env.page → 0 < env.page → Fresh env h → Inv h F → PendingOk h →
  ∃ b h' F', p env v h = some (.ok b, h') ∧ Rounded (max n 1) 8 (b.stop - b.start) ∧ 8 ∣ b.start ∧ b.arena ∈ h'.arenas ∧ 0 ≤ b.start ∧ b.stop ≤ b.arena.size ∧ (∀ c, Used h c → .blk c ∉ h.pending → Apart b c) ∧
    Inv h' F' ∧ (∀ c, Used h' c ↔ (Used h c ∧ .blk c ∉ h.pending) ∨ c = b) ∧ ¬(Used h b ∧ .blk b ∉ h.pending) ∧ h'.pending = [] ∧ h'.locked = false ∧ h'.lastpid = h.lastpid ∧ h'.mallocs = h.mallocs + 1 ∧ h'.frees = h.frees
theorem malloc_used : MallocUsed malloc := fun env v n h F e f n0 n1 ep l pg pd pp fr iv pk => by
  obtain ⟨c1, c2⟩ := (size_int env v n e f).2.2 n0 n1
  obtain ⟨i1, u1⟩ := iv.other (h' := { h with locked := true, mallocs := h.mallocs + 1 }) rfl
  -- the arenas behind the pending blocks are arenas of before
  have sub : ∀ k g G, Inv g G → PendingOk g → g.pending.length = k → ∀ g', freePending g = (.ok (), g') → ∀ a ∈ g'.arenas, a ∈ g.arenas := by
    intro k; induction k with
    | zero => intro g G _ _ e g' q; have e := List.eq_nil_of_length_eq_zero e; unfold freePending at q; rw [e] at q; cases q; exact fun _ => id
    | succ k ih =>
      intro g G ig pg e g' q a ha
      obtain ⟨l, x, el⟩ : ∃ l x, g.pending = l ++ [x] := ⟨_, _, (List.dropLast_concat_getLast (by intro q; rw [q] at e; cases e)).symm⟩
      obtain ⟨p1, p2⟩ := pg; rw [el] at p1 p2
      obtain ⟨b, rfl, ub⟩ := p2 x (by simp)
      obtain ⟨p3, _, p4⟩ := List.nodup_append.1 p1
      obtain ⟨j1, v1⟩ := ig.other (h' := { g with pending := l }) rfl
      obtain ⟨g2, G2, q1, q2, q3, q4, _, ⟨_, _, k3, _, _⟩, _, _⟩ := freeOne_law b _ G j1 ((v1 b).2 ub)
      change g2.pending = l at k3
      rw [pending_step el, show freeOne (.blk b) { g with pending := l } = _ from q1, bind_ok] at q
      refine ((q4 a).1 (ih g2 G2 q2 ⟨by rw [k3]; exact p3, fun x hx => ?_⟩ (by rw [k3]; rw [el] at e; simpa using e) g' q a ha)).1
      rw [k3] at hx; obtain ⟨c, rfl, uc⟩ := p2 x (List.mem_append_left _ hx)
      exact ⟨c, rfl, (q3 c).2 ⟨(v1 c).2 uc, fun q => p4 _ hx _ (List.mem_singleton.2 rfl) (by rw [q])⟩⟩
  have pk1 : PendingOk { h with locked := true, mallocs := h.mallocs + 1 } := ⟨pk.1, fun x hx => (pk.2 x hx).imp fun c q => ⟨q.1, (u1 c).2 q.2⟩⟩
  obtain ⟨h2, F2, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := pending_used _ F i1 pk1
  have sb := sub _ _ F i1 pk1 rfl h2 r1
  obtain ⟨m, hm⟩ : ∃ m, Rounded (max n 1) 8 m := ⟨_, (rounded_iff (max n 1) _ 3).1 rfl⟩
  have mpos : 0 < m := by obtain ⟨_, h, _⟩ := hm; omega
  have fin : ∃ b h3 F3, carve env (max n 1) h2 = (.ok b, h3) ∧ b.stop = b.start + m ∧ Inv h3 F3 ∧ (∀ c, Used h3 c ↔ Used h2 c ∨ c = b) ∧ ¬Used h2 b ∧ Kept h2 h3 := by
    obtain ⟨d1, d2⟩ := carve_used env (max n 1) h2 F2 (by omega) pg pd r2 m hm
    by_cases ex : ∃ c ∈ F2, m ≤ c.stop - c.start
    · obtain ⟨b, h3, w1, _, _, _, _, w2, w3, w4, w5⟩ := d1 ex
      exact ⟨_, h3, _, w1, rfl, w3, w4, w2, by rw [w5]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨f1, i, f2, f3⟩ := fr
      obtain ⟨a, h3, F3, w1, _, w2, w3, _, w4, w5⟩ := d2 (fun c hc => Int.not_le.1 fun q => ex ⟨c, hc, q⟩) ⟨f1, i, f2, fun a ha => f3 a (sb a ha)⟩ pp
      exact ⟨_, h3, F3, w1, by simp, w2, w4, fun u => w3 (r2.tiled.used_in _ u).1, w5⟩
  obtain ⟨b, h3, F3, w1, w2, w3, w4, w5, ⟨k1, k2, k3, k4, k5⟩⟩ := fin
  obtain ⟨i4, u4⟩ := w3.other (h' := { h3 with locked := false }) rfl
  have old : ∀ c, Used h2 c ↔ Used h c ∧ .blk c ∉ h.pending := fun c => by rw [r4, u1]
  have ub := (w4 b).2 (.inr rfl)
  have bi := w3.tiled.used_in b ub
  refine ⟨b, { h3 with locked := false }, F3, ?_, ?_, (w3.tiled.aligned b (.inr ub)).1, bi.1, bi.2.1, bi.2.2.2, fun c u np => ?_, i4, fun c => by rw [u4, w4, old], fun q => w5 ((old b).2 q), k3.trans r3, rfl, k1.trans r5, k4.trans r7, k5.trans r8⟩
  · unfold malloc; rw [c1]; dsimp only; rw [if_neg (not_not_intro ep), if_neg (by rw [l]; exact Bool.false_ne_true)]
    rw [r1, bind_ok, c2]; dsimp only; rw [w1]; rfl
  · rw [w2, show b.start + m - b.start = m by omega]; exact hm
  · have uc := (old c).2 ⟨u, np⟩
    exact w3.tiled.used_apart b c ub ((w4 c).2 (.inl uc)) fun q => w5 (q ▸ uc)

/-- Tables that hold the same free blocks are the same, when those of each length stand in the same order. -/
theorem shows_ext {h h' : Heap} {F F' : List Blk} (s : Shows h F) (s' : Shows h' F') (m : ∀ b, b ∈ F ↔ b ∈ F') (q : ∀ n, seqOf F n = seqOf F' n) : h.lengths = h'.lengths ∧ h.lenToSeq = h'.lenToSeq ∧ h.startTo = h'.startTo ∧ h.stopTo = h'.stopTo := by
  have opt : ∀ {α : Type} {x y : Option α}, (∀ b, x = some b ↔ y = some b) → x = y := fun {α x y} w => by
    cases x with
    | some a => exact ((w a).1 rfl).symm
    | none => cases y with
      | none => rfl
      | some b => exact (w b).2 rfl
  refine ⟨?_, funext fun n => by rw [s.seqs, s'.seqs, q], funext fun ⟨a, x⟩ => opt fun b => by rw [s.starts, s'.starts, m], funext fun ⟨a, x⟩ => opt fun b => by rw [s.stops, s'.stops, m]⟩
  have mem : ∀ n, n ∈ h.lengths ↔ n ∈ h'.lengths := fun n => by rw [s.lengths, s'.lengths]; exact exists_congr fun b => by rw [m]
  have nd : ∀ {l : List Int}, l.Pairwise (· < ·) → l.Nodup := fun w => w.imp fun q => Int.ne_of_lt q
  have pm : h.lengths.Perm h'.lengths := (List.perm_ext_iff_of_nodup (nd s.sorted) (nd s'.sorted)).2 mem
  exact pm.eq_of_pairwise (fun a b _ _ x y => by omega) s.sorted s'.sorted

/-- When a free block is large enough and nothing is pending, malloc() and then free() of the block that it gave leave the heap as it was, all tables and lists included: the rest of the block and the block are one again, at its old place. Only the two counters are up by 1. -/
def RoundTrip (p : Env → V → Heap → Option (Rz Blk)) (q : Env → Item → Heap → Rz Unit) : Prop := ∀ env v n h F, numOf v = some n → fltOf v = none → 0 ≤ n → n < 9223372036854775807 → env.pid = h.lastpid → h.locked = false → Paged env → 4096 ∣ env.page → Inv h F → h.pending = [] →
  (∃ c ∈ F, ∃ m, Rounded (max n 1) 8 m ∧ m ≤ c.stop - c.start) → ∃ b h', p env v h = some (.ok b, h') ∧ q env (.blk b) h' = (.ok (), { h with mallocs := h.mallocs + 1, frees := h.frees + 1 })
theorem round_trip : RoundTrip malloc free := by
  rintro env v n h F e f n0 n1 ep l pg pd iv np ⟨c, hc, m, hm, hcm⟩
  obtain ⟨c1, c2⟩ := (size_int env v n e f).2.2 n0 n1
  obtain ⟨i1, u1⟩ := iv.other (h' := { h with locked := true, mallocs := h.mallocs + 1 }) rfl
  have mpos : 0 < m := by obtain ⟨_, h, _⟩ := hm; omega
  obtain ⟨b, h3, w1, hb, w0, _, ⟨F₁, F₂, eF, w2⟩, w3, w4, w5, w6⟩ := (carve_used env (max n 1) _ F (by omega) pg pd i1 m hm).1 ⟨c, hc, hcm⟩
  have tl := iv.tiled
  generalize eB : (⟨b.arena, b.start, b.start + m⟩ : Blk) = B at *
  have Ba : B.arena = b.arena := by rw [← eB]
  have Bs : B.start = b.start := by rw [← eB]
  have Be : B.stop = b.start + m := by rw [← eB]
  obtain ⟨i4, u4⟩ := w4.other (h' := { h3 with locked := false }) rfl
  have pe : h3.pending = [] := by rw [w6]; exact np
  have pid3 : h3.lastpid = h.lastpid := by rw [w6]
  refine ⟨B, { h3 with locked := false }, ?_, ?_⟩
  · unfold malloc; rw [c1]; dsimp only; rw [if_neg (not_not_intro ep), if_neg (by rw [l]; exact Bool.false_ne_true)]
    have : freePending { h with locked := true, mallocs := h.mallocs + 1 } = (.ok (), { h with locked := true, mallocs := h.mallocs + 1 }) := by unfold freePending; dsimp only; rw [np]; rfl
    rw [this, bind_ok, c2]; dsimp only; rw [w1]; rfl
  · obtain ⟨i5, u5⟩ := w4.other (h' := { h3 with locked := true, frees := h3.frees + 1 }) rfl
    have uB : Used { h3 with locked := true, frees := h3.frees + 1 } B := (u5 B).2 ((w5 B).2 (.inr rfl))
    -- the heap behind the free
    have aB : b.arena ∈ h.arenas := (tl.free_in b hb).1
    obtain ⟨lo, elo⟩ := Option.ne_none_iff_exists'.1 ((iv.sets _).1 aB)
    have nlo : (b.start, b.start + m) ∉ lo := fun q => w3 ((u1 _).2 ⟨lo, by rw [Ba]; exact elo, by rw [Bs, Be]; exact q⟩)
    obtain ⟨h4, s, x, p1, p2, l1, r1, p3⟩ := addFree_shows B { h3 with locked := true, frees := h3.frees + 1 } _ i5.tables i5.tiled.good (by omega) fun c hc => (i5.tiled.free_used c hc B uB).symm
    obtain ⟨k1, k2, k3, k4, k5⟩ := p2.kept
    have a3 : h3.allocated = h.allocated.set b.arena (lo ++ [(b.start, b.start + m)]) := by rw [w6]; show h.allocated.set b.arena ((h.allocated b.arena).getD [] ++ _) = _; rw [elo]; rfl
    have rem : removeAllocated B h4 = (.ok (), { h4 with allocated := h.allocated }) := by
      have e4 : h4.allocated B.arena = some (lo ++ [(B.start, B.stop)]) := by rw [k4, Ba, Bs, Be]; show h3.allocated _ = _; rw [a3]; simp [Tab.set]
      have er : (lo ++ [(B.start, B.stop)]).erase (B.start, B.stop) = lo := by rw [Bs, Be, erase_split nlo]; simp
      have back : h4.allocated.set B.arena lo = h.allocated := by
        rw [k4, Ba]; show h3.allocated.set _ _ = _; rw [a3]; funext y; unfold Tab.set; split
        · rename_i q; rw [q, elo]
        · rfl
      refine (remove_iff _ _ _).2 (.inr ⟨_, e4, .inr ?_⟩)
      rw [er]
      by_cases z : lo = []
      · refine .inr ⟨by simp, z, ?_⟩
        subst z; rw [back]; exact .inl ⟨by rw [Ba]; exact iv.small _ elo, rfl⟩
      · exact .inl ⟨by simp, z, by rw [back]⟩
    have fr : free env (.blk B) { h3 with locked := false } = (.ok (), { h4 with allocated := h.allocated, locked := false }) := by
      unfold free; rw [if_neg (not_not_intro (ep.trans pid3.symm)), if_neg Bool.false_ne_true]
      have : freePending { h3 with locked := true, frees := h3.frees + 1 } = (.ok (), { h3 with locked := true, frees := h3.frees + 1 }) := by unfold freePending; dsimp only; rw [pe]; rfl
      dsimp only; rw [this, bind_ok]; show unlock (Rz.bind (addFree B _) _) = _; rw [p1, bind_ok, rem]; rfl
    rw [fr]
    -- the free blocks are those of before
    have es : s = b.start := by
      rw [← Bs]; refine l1.2 fun c hc ha hs => ?_
      rcases List.mem_append.1 hc with hc | hc
      · exact tl.joined c (List.mem_of_mem_erase hc) b hb (ha.trans Ba) (hs.trans Bs)
      · split at hc
        · rw [List.mem_singleton.1 hc] at hs; simp only at hs; omega
        · cases hc
    have nm : b ∉ F₁ ∧ b ∉ F₂ := by have := tl.good.nodup; rw [eF] at this; have := List.nodup_append.1 this; exact ⟨fun q => this.2.2 b q b (by simp) rfl, (List.nodup_cons.1 this.2.1).1⟩
    have eE : F.erase b = F₁ ++ F₂ := by rw [eF, erase_split nm.1]
    have ex : x = b.stop := by
      by_cases z : b.start + m < b.stop
      · exact r1.1 ⟨b.arena, b.start + m, b.stop⟩ (List.mem_append_right _ (by rw [if_pos z]; simp)) Ba.symm Be.symm
      · have : b.stop = B.stop := by omega
        rw [this]; refine r1.2 fun c hc ha hs => ?_
        rw [if_neg z, List.append_nil] at hc
        exact tl.joined b hb c (List.mem_of_mem_erase hc) (Ba.symm.trans ha.symm) (this.trans hs.symm)
    have ef : (((F.erase b ++ if b.start + m < b.stop then [(⟨b.arena, b.start + m, b.stop⟩ : Blk)] else []).filter fun c => ¬Touches c B) ++ [(⟨B.arena, s, x⟩ : Blk)]) = F.erase b ++ [b] := by
      rw [es, ex, Ba, List.filter_append]
      have f1 : (F.erase b).filter (fun c => decide ¬Touches c B) = F.erase b := List.filter_eq_self.2 fun c hc => decide_eq_true fun q => by
        have cF := List.mem_of_mem_erase hc
        have ne : c ≠ b := fun e => ((tl.good.nodup.mem_erase_iff).1 (e ▸ hc)).1 rfl
        have ca := q.1.trans Ba
        have := (tl.good.apart c cF b hb ne).at ca
        have := tl.good.pos c cF
        rcases q.2 with q | q
        · exact tl.joined c cF b hb ca (q.trans Bs)
        · rw [Be] at q; have := tl.joined b hb c cF ca.symm; omega
      have f2 : (if b.start + m < b.stop then [⟨b.arena, b.start + m, b.stop⟩] else [] : List Blk).filter (fun c => decide ¬Touches c B) = [] := by
        split
        · refine List.filter_eq_nil_iff.2 fun c hc => ?_
          rw [List.mem_singleton.1 hc]; simp only [decide_eq_true_eq, Classical.not_not]; exact ⟨Ba.symm, .inr Be.symm⟩
        · rfl
      rw [f1, f2, List.append_nil]
    rw [ef, eE] at p3
    have mem : ∀ c, c ∈ F ↔ c ∈ F₁ ++ F₂ ++ [b] := fun c => by rw [eF]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc]; exact or_congr_right or_comm
    have sq : ∀ k, seqOf F k = seqOf (F₁ ++ F₂ ++ [b]) k := fun k => by
      unfold seqOf
      have : F.filter (fun c => decide (c.stop - c.start = k)) = (F₁ ++ F₂ ++ [b]).filter (fun c => decide (c.stop - c.start = k)) := by
        rw [eF]; simp only [List.filter_append, List.filter_cons, List.filter_nil]
        by_cases z : b.stop - b.start = k
        · have : F₂.filter (fun c => decide (c.stop - c.start = k)) = [] := List.filter_eq_nil_iff.2 fun c hc => by have := w2 c hc; simp only [decide_eq_true_eq]; omega
          rw [this]; simp [z]
        · simp [z]
      rw [this]
    obtain ⟨t1, t2, t3, t4⟩ := shows_ext iv.tables p3 mem sq
    unfold SameRest at p2; rw [p2, ← t1, ← t2, ← t3, ← t4]
    rw [w6]; dsimp only; rw [l]

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
