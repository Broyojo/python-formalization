import PyLean.TextLibs.Ha.Tiled

/-! Lib/multiprocessing/heap.py: _new_arena, _discard_arena, _remove_allocated_block, _free_pending_blocks, free and malloc on a heap whose tables fit together (Inv), as those of every heap do that only malloc() and free() have changed. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-- b is in use: it is in _allocated_blocks. -/
def Used (h : Heap) (b : Blk) : Prop := ∃ l, h.allocated b.arena = some l ∧ (b.start, b.stop) ∈ l
/-- The tables show the free blocks F; F and the blocks in use cover the arenas; _allocated_blocks has an entry for each arena and for no other; an arena of 4 MB or more has a block in use. -/
structure Inv (h : Heap) (F : List Blk) : Prop where
  tables : Shows h F
  tiled : Tiled h.arenas F (Used h)
  sets : ∀ a, a ∈ h.arenas ↔ h.allocated a ≠ none
  nodups : ∀ a l, h.allocated a = some l → l.Nodup
  small : ∀ a, h.allocated a = some [] → a.size < 4194304
/-- What free() and malloc() do not touch while they work on the tables -/
def Kept (h h' : Heap) : Prop := h'.lastpid = h.lastpid ∧ h'.locked = h.locked ∧ h'.pending = h.pending ∧ h'.mallocs = h.mallocs ∧ h'.frees = h.frees
theorem Kept.trans {a b c : Heap} (h : Kept a b) (g : Kept b c) : Kept a c := ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.1.trans h.2.2.2.1, g.2.2.2.2.trans h.2.2.2.2⟩
theorem SameRest.kept {h h' : Heap} (r : SameRest h h') : Kept h h' ∧ h'.size = h.size ∧ h'.asked = h.asked ∧ h'.allocated = h.allocated ∧ h'.arenas = h.arenas := by
  unfold SameRest at r; rw [r]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ### __init__ -/
/-- A new heap: the pid of now, a lock that nobody holds, PAGESIZE when no size is given, and nothing in it. -/
def InitLaw (p : Env → Option Int → Heap) : Prop := ∀ env size, let h := p env size
  h.lastpid = env.pid ∧ h.locked = false ∧ (∀ n, size = some n → h.size = n) ∧ (size = none → h.size = env.page) ∧ h.mallocs = 0 ∧ h.frees = 0 ∧ h.pending = [] ∧ h.arenas = [] ∧ (∀ a, h.allocated a = none) ∧ Inv h []
theorem init_law : InitLaw init := fun env size => by
  refine ⟨rfl, rfl, fun n e => by subst e; rfl, fun e => by subst e; rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ⟨List.Pairwise.nil, by simp [init], fun n => rfl, by simp [init], by simp [init]⟩, ?_, by simp [init], by simp [init], by simp [init]⟩
  exact ⟨⟨by simp, by simp, by simp⟩, by simp, by simp [Used, init], by simp [Used, init], by simp, by simp, by simp [init], by simp [Used, init], by simp [init], by simp [init]⟩

/-! ### _new_arena -/
/-- For a page size that is a power of 2: the length is the least multiple of it that is not below size and self._size; self._size is doubled when it is below 4 MB; then util.info() and Arena() with the length, each of which may raise; the arena is the last one of _arenas, and the answer is all of it. -/
def NewArenaLaw (p : Env → Int → Heap → Rz Blk) : Prop := ∀ env size h (k : Nat), env.page = 2 ^ k → ∃ length, env.page ∣ length ∧ size ≤ length ∧ h.size ≤ length ∧ (length < size + env.page ∨ length < h.size + env.page) ∧ ∃ now, (h.size < 4194304 → now = h.size * 2) ∧ (4194304 ≤ h.size → now = h.size) ∧
  (∀ e, env.info = some e → p env size h = (.error (.x e), { h with size := now, asked := h.asked ++ [.info length] })) ∧
  (env.info = none → (∀ e, env.make = .error e → p env size h = (.error (.x e), { h with size := now, asked := h.asked ++ [.info length, .arena length] })) ∧
    ∀ i, env.make = .ok i → p env size h = (.ok ⟨⟨i, length⟩, 0, length⟩, { h with size := now, asked := h.asked ++ [.info length, .arena length], arenas := h.arenas ++ [⟨i, length⟩] }))
theorem newArena_law : NewArenaLaw newArena := fun env size h k hk => by
  obtain ⟨r1, r2, r3⟩ := roundup_law (max h.size size) k
  rw [← hk] at r1 r2 r3
  refine ⟨roundup (max h.size size) env.page, r1, by omega, by omega, by omega, if h.size < 4194304 then h.size * 2 else h.size, fun q => if_pos q, fun q => if_neg (by omega), fun e he => ?_, fun he => ⟨fun e hm => ?_, fun i hm => ?_⟩⟩ <;>
    · unfold newArena; simp only [he]; try simp only [hm]
      split <;> simp

/-! ### _discard_arena -/
/-- A small arena is kept. Of a large one the entry in _allocated_blocks goes first: KeyError(arena) without an entry, AssertionError for blocks in it. Then its one free block and the arena itself are gone. -/
def DiscardLaw (p : Arena → Heap → Rz Unit) : Prop := ∀ a h, (a.size < 4194304 → p a h = (.ok (), h)) ∧ (4194304 ≤ a.size →
  (h.allocated a = none → p a h = (.error (.arena a), h)) ∧
  (∀ l, h.allocated a = some l → l ≠ [] → p a h = (.error .assertion, { h with allocated := h.allocated.del a })) ∧
  (h.allocated a = some [] → (h.startTo (a, 0) = none → p a h = (.error (.block a 0), { h with allocated := h.allocated.del a })) ∧
    (h.startTo (a, 0) ≠ none → h.stopTo (a, a.size) = none → p a h = (.error (.block a a.size), { h with allocated := h.allocated.del a, startTo := h.startTo.del (a, 0) })) ∧
    (h.startTo (a, 0) ≠ none → h.stopTo (a, a.size) ≠ none → a ∉ h.arenas → p a h = (.error .notInList, { h with allocated := h.allocated.del a, startTo := h.startTo.del (a, 0), stopTo := h.stopTo.del (a, a.size) })) ∧
    ∀ F, Shows h F → Good F → ⟨a, 0, a.size⟩ ∈ F → a ∈ h.arenas → ∃ h', p a h = (.ok (), h') ∧ Shows h' (F.erase ⟨a, 0, a.size⟩) ∧ h'.arenas = h.arenas.erase a ∧ h'.allocated = h.allocated.del a ∧ Kept h h' ∧ h'.size = h.size ∧ h'.asked = h.asked))
theorem discard_law : DiscardLaw discardArena := fun a h => by
  refine ⟨fun q => by unfold discardArena; rw [if_pos q], fun q => ⟨fun e => ?_, fun l e ne => ?_, fun e => ⟨fun e1 => ?_, fun e1 e2 => ?_, fun e1 e2 e3 => ?_, fun F s g hb ha => ?_⟩⟩⟩
  all_goals unfold discardArena; rw [if_neg (by omega), e]; try dsimp only
  · rw [if_neg ne]
  · simp [dropEnds, e1]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 e1; simp [dropEnds, hb, e2]
  · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 e1; obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 e2; simp [dropEnds, hb, hc, e3]
  · have h1 := (s.starts a 0 _).2 ⟨hb, rfl, rfl⟩
    have h2 := (s.stops a a.size _).2 ⟨hb, rfl, rfl⟩
    obtain ⟨l, q', e', t1, t2, t3⟩ := dropLen_ok (h := { h with allocated := h.allocated.del a, startTo := h.startTo.del (a, 0), stopTo := h.stopTo.del (a, a.size), arenas := h.arenas.erase a }) s.sorted s.lengths s.seqs g.nodup hb
    simp only [Int.sub_zero] at e'
    simp only [dropEnds, h1, h2, if_true, bind_ok, ha, e']
    exact ⟨_, rfl, ⟨t1, t2, t3, starts_erase s g hb, stops_erase s g hb⟩, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-! ### _remove_allocated_block -/
/-- KeyError((start, stop)) when the block is not in use, and then the arena has an entry, a new empty one if it had none. Else the block is taken out, and _discard_arena(arena) is called when no block is left. -/
def RemoveLaw (p : Blk → Heap → Rz Unit) : Prop := ∀ b h, (h.allocated b.arena = none → p b h = (.error (.pair b.start b.stop), { h with allocated := h.allocated.set b.arena [] })) ∧
  (∀ l, h.allocated b.arena = some l → ((b.start, b.stop) ∉ l → p b h = (.error (.pair b.start b.stop), h)) ∧
    ((b.start, b.stop) ∈ l → ∀ l', l.erase (b.start, b.stop) = l' → let h' := { h with allocated := h.allocated.set b.arena l' }; (l' = [] → p b h = discardArena b.arena h') ∧ (l' ≠ [] → p b h = (.ok (), h'))))
theorem tab_same {α β : Type} [DecidableEq α] {t : Tab α β} {k : α} {v : β} (e : t k = some v) : t.set k v = t := funext fun x => by unfold Tab.set; split <;> simp_all
theorem remove_law : RemoveLaw removeAllocated := fun b h => by
  refine ⟨fun e => by simp [removeAllocated, e], fun l e => ⟨fun n => by simp [removeAllocated, e, n, tab_same e], fun m l' el => ?_⟩⟩
  subst el; exact ⟨fun q => by simp [removeAllocated, e, m, q], fun q => by simp [removeAllocated, e, m, q]⟩

/-! ### One block is made free -/
/-- b is the last block in use of an arena of 4 MB or more. -/
def LastOf (h : Heap) (b : Blk) : Prop := 4194304 ≤ b.arena.size ∧ ∀ c, Used h c → c.arena = b.arena → c = b
theorem used_after {h : Heap} {F : List Blk} {b : Blk} (i : Inv h F) {l : List (Int × Int)} (el : h.allocated b.arena = some l) (hm : (b.start, b.stop) ∈ l) (c : Blk) (h' : Heap) (e : h'.allocated = h.allocated.set b.arena (l.erase (b.start, b.stop))) : Used h' c ↔ Used h c ∧ c ≠ b := by
  unfold Used; rw [e]; unfold Tab.set
  by_cases q : c.arena = b.arena
  · simp only [q, if_true, el, Option.some.injEq, exists_eq_left']
    rw [(i.nodups _ _ el).mem_erase_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun e => h1 (by rw [e])⟩
    · rintro ⟨h1, h2⟩; exact ⟨fun e => h2 (by cases c; cases b; simp_all), h1⟩
  · simp only [q, if_false]; exact ⟨fun h => ⟨h, fun e => q (by rw [e])⟩, fun h => h.1⟩
/-- For a block in use: it is not in use any more, everything else is, and the tables still fit together. Its arena is given up exactly when it was the last block of a large one; else b and its free neighbours are one free block. -/
def FreeOneLaw (p : Blk → Heap → Rz Unit) : Prop := ∀ b h F, Inv h F → Used h b → ∃ h' F', p b h = (.ok (), h') ∧ Inv h' F' ∧ (∀ c, Used h' c ↔ Used h c ∧ c ≠ b) ∧ (∀ a, a ∈ h'.arenas ↔ a ∈ h.arenas ∧ ¬(a = b.arena ∧ LastOf h b)) ∧
  (¬LastOf h b → ∃ s e, LeftOf F b s ∧ RightOf F b e ∧ F' = (F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩]) ∧ Kept h h' ∧ h'.size = h.size ∧ h'.asked = h.asked
theorem freeOne_law : FreeOneLaw fun b h => (addFree b h).bind fun _ h => removeAllocated b h := fun b h F i u => by
  obtain ⟨u1, u2, u3, u4⟩ := i.tiled.used_in b u
  obtain ⟨h1, s, e, p1, r1, l1, l2, s1⟩ := addFree_shows b h F i.tables i.tiled.good u3 fun c hc => (i.tiled.free_used c hc b u).symm
  obtain ⟨k1, z1, k2, k3, k4⟩ := r1.kept
  obtain ⟨l, el, hm⟩ := id u
  have ua := used_after i el hm
  have t1 := i.tiled.free u l1 l2
  have el1 : h1.allocated b.arena = some l := k3 ▸ el
  have re := (remove_law b h1).2 l el1 |>.2 hm _ rfl
  rw [k3] at re
  show ∃ h' F', Rz.bind (addFree b h) _ = _ ∧ _
  rw [p1, bind_ok]
  have last : l.erase (b.start, b.stop) = [] ↔ ∀ c, Used h c → c.arena = b.arena → c = b := by
    constructor
    · intro q c hc ha
      apply Classical.byContradiction; intro n
      have := (ua c { h with allocated := h.allocated.set b.arena (l.erase (b.start, b.stop)) } rfl).2 ⟨hc, n⟩
      obtain ⟨l', q1, q2⟩ := this
      simp only [Tab.set, ha, if_true, q, Option.some.injEq] at q1; rw [← q1] at q2; cases q2
    · intro q
      apply List.eq_nil_iff_forall_not_mem.2; intro x hx
      obtain ⟨x1, x2⟩ := (i.nodups _ _ el).mem_erase_iff.1 hx
      have := q ⟨b.arena, x.1, x.2⟩ ⟨l, el, x2⟩ rfl
      exact x1 (by rw [← this])
  -- the heap behind the removal, when no arena is given up
  have mid : ∀ h', h' = { h1 with allocated := h.allocated.set b.arena (l.erase (b.start, b.stop)) } → Shows h' ((F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩]) ∧ Tiled h'.arenas ((F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩]) (Used h') ∧ (∀ a, a ∈ h'.arenas ↔ h'.allocated a ≠ none) ∧ (∀ a l, h'.allocated a = some l → l.Nodup) := fun h' eh => by
    have ea : h'.allocated = h.allocated.set b.arena (l.erase (b.start, b.stop)) := by rw [eh]
    have er : h'.arenas = h.arenas := by rw [eh]; exact k4
    refine ⟨by rw [eh]; exact ⟨s1.sorted, s1.lengths, s1.seqs, s1.starts, s1.stops⟩, ?_, fun a => ?_, fun a m hm' => ?_⟩
    · rw [er, funext fun c => propext (ua c h' ea)]; exact t1
    · rw [er, ea, i.sets]; unfold Tab.set; split
      · rename_i q; subst q; simp [el]
      · rfl
    · rw [ea] at hm'; unfold Tab.set at hm'; split at hm'
      · cases hm'; exact (i.nodups _ _ el).erase _
      · exact i.nodups _ _ hm'
  by_cases dr : LastOf h b
  · have nil := last.2 dr.2
    rw [re.1 nil]
    generalize eh : ({ h1 with allocated := h.allocated.set b.arena (l.erase (b.start, b.stop)) } : Heap) = h2 at *
    obtain ⟨m1, m2, m3, m4⟩ := mid h2 rfl
    have ea2 : h2.allocated = h.allocated.set b.arena (l.erase (b.start, b.stop)) := by rw [← eh]
    have en : h2.allocated b.arena = some [] := by rw [ea2]; simp [Tab.set, nil]
    have ha2 : b.arena ∈ h2.arenas := (m3 _).2 (by rw [en]; exact Option.some_ne_none _)
    have no : ∀ c, Used h2 c → c.arena ≠ b.arena := by
      rintro c ⟨l', q1, q2⟩ q; rw [q, en] at q1; cases q1; cases q2
    obtain ⟨d1, d2, d3⟩ := m2.drop ha2 no
    obtain ⟨h3, w1, w2, w3, w4, w5, w6, w7⟩ := (((discard_law b.arena h2).2 dr.1).2.2 en).2.2.2 _ m1 m2.good d1 ha2
    have used3 : ∀ c, Used h3 c ↔ Used h2 c := fun c => by
      unfold Used; rw [w4]; unfold Tab.del
      by_cases q : c.arena = b.arena
      · simp only [q, if_true, en]; constructor
        · rintro ⟨_, h, _⟩; cases h
        · rintro ⟨_, h, h'⟩; cases h; cases h'
      · simp only [q, if_false]
    have er2 : h2.arenas = h.arenas := by rw [← eh]; exact k4
    refine ⟨h3, _, w1, ⟨w2, ?_, fun a => ?_, fun a m hm => ?_, fun a ha => ?_⟩, fun c => (used3 c).trans (ua c h2 ea2), fun a => ?_, fun n => absurd dr n, ?_, ?_, ?_⟩
    · rw [w3, funext fun c => propext (used3 c)]; exact d3
    · rw [w3, m2.arenas.mem_erase_iff, w4, m3]; unfold Tab.del
      by_cases q : a = b.arena
      · rw [if_pos q]; exact ⟨fun h => absurd q h.1, fun h => absurd rfl h⟩
      · rw [if_neg q]; exact ⟨fun h => h.2, fun h => ⟨q, h⟩⟩
    · rw [w4] at hm; unfold Tab.del at hm; split at hm
      · cases hm
      · exact m4 _ _ hm
    · rw [w4] at ha; unfold Tab.del at ha; split at ha
      · cases ha
      · rename_i q; rw [ea2] at ha; unfold Tab.set at ha; rw [if_neg q] at ha; exact i.small a ha
    · rw [w3, m2.arenas.mem_erase_iff, er2]; exact ⟨fun ⟨q1, q2⟩ => ⟨q2, fun q => q1 q.1⟩, fun ⟨q1, q2⟩ => ⟨fun q => q2 ⟨q, dr⟩, q1⟩⟩
    · have : Kept h1 h2 := by rw [← eh]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact k1.trans (this.trans w5)
    · rw [w6, ← eh]; exact z1
    · rw [w7, ← eh]; exact k2
  · have go : removeAllocated b h1 = (.ok (), { h1 with allocated := h.allocated.set b.arena (l.erase (b.start, b.stop)) }) := by
      by_cases nil : l.erase (b.start, b.stop) = []
      · rw [re.1 nil]; exact (discard_law _ _).1 (by have := last.1 nil; unfold LastOf at dr; by_cases q : 4194304 ≤ b.arena.size; exact absurd ⟨q, this⟩ dr; omega)
      · exact re.2 nil
    obtain ⟨m1, m2, m3, m4⟩ := mid _ rfl
    refine ⟨_, _, go, ⟨m1, m2, m3, m4, fun a ha => ?_⟩, fun c => ua c _ rfl, fun a => ?_, fun _ => ⟨s, e, l1, l2, rfl⟩, ⟨k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2⟩, z1, k2⟩
    · simp only [Tab.set] at ha; split at ha
      · rename_i q; subst q
        apply Classical.byContradiction; intro n; exact dr ⟨by omega, last.1 (Option.some.inj ha)⟩
      · exact i.small a ha
    · show a ∈ h1.arenas ↔ _
      rw [k4]; exact ⟨fun q => ⟨q, fun q' => dr q'.2⟩, fun q => q.1⟩

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
