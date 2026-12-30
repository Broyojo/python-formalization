import PyLean.TextLibs.Ha.Shows

/-! Lib/multiprocessing/heap.py: free blocks and blocks in use cover the arenas, and no byte is in two of them. What a step of free() and of malloc() does to such a covering, without the tables. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

/-- F are the free blocks and U the blocks in use of the arenas As: each byte is in exactly one of them, each block begins and ends at a multiple of 8, and no two free blocks are neighbours. -/
structure Tiled (As : List Arena) (F : List Blk) (U : Blk → Prop) : Prop where
  good : Good F
  free_in : ∀ b ∈ F, b.arena ∈ As ∧ 0 ≤ b.start ∧ b.stop ≤ b.arena.size
  used_in : ∀ b, U b → b.arena ∈ As ∧ 0 ≤ b.start ∧ b.start < b.stop ∧ b.stop ≤ b.arena.size
  used_apart : ∀ b c, U b → U c → b ≠ c → Apart b c
  free_used : ∀ b ∈ F, ∀ c, U c → Apart b c
  joined : ∀ b ∈ F, ∀ c ∈ F, b.arena = c.arena → b.stop ≠ c.start
  cover : ∀ a ∈ As, ∀ x, 0 ≤ x → x < a.size → ∃ b, (b ∈ F ∨ U b) ∧ b.arena = a ∧ b.start ≤ x ∧ x < b.stop
  aligned : ∀ b, b ∈ F ∨ U b → 8 ∣ b.start ∧ 8 ∣ b.stop
  arenas : As.Nodup
  sizes : ∀ a ∈ As, 0 < a.size ∧ 8 ∣ a.size

theorem Apart.symm {b c : Blk} (h : Apart b c) : Apart c b := by unfold Apart at *; exact h.elim (fun h => .inl (Ne.symm h)) fun h => .inr h.symm
theorem leftOf_or {F : List Blk} {b : Blk} {s : Int} (l : LeftOf F b s) : s = b.start ∨ ∃ c ∈ F, c.arena = b.arena ∧ c.stop = b.start ∧ s = c.start := by
  by_cases q : ∀ c ∈ F, c.arena = b.arena → c.stop ≠ b.start
  · exact .inl (l.2 q)
  · simp only [Classical.not_forall, Classical.not_not] at q; obtain ⟨c, h1, h2, h3⟩ := q; exact .inr ⟨c, h1, h2, h3, l.1 c h1 h2 h3⟩
theorem rightOf_or {F : List Blk} {b : Blk} {e : Int} (r : RightOf F b e) : e = b.stop ∨ ∃ c ∈ F, c.arena = b.arena ∧ c.start = b.stop ∧ e = c.stop := by
  by_cases q : ∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop
  · exact .inl (r.2 q)
  · simp only [Classical.not_forall, Classical.not_not] at q; obtain ⟨c, h1, h2, h3⟩ := q; exact .inr ⟨c, h1, h2, h3, r.1 c h1 h2 h3⟩

/-- A block in use becomes free, and is joined with its free neighbours. -/
theorem Tiled.free {As : List Arena} {F : List Blk} {U : Blk → Prop} {b : Blk} {s e : Int} (t : Tiled As F U) (u : U b) (l : LeftOf F b s) (r : RightOf F b e) :
    Tiled As ((F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩]) fun c => U c ∧ c ≠ b := by
  obtain ⟨u1, u2, u3, u4⟩ := t.used_in b u
  obtain ⟨m1, m2, m3⟩ := merged_ok t.good u3 (fun c hc => (t.free_used c hc b u).symm) l r
  have mem : ∀ c, c ∈ (F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩] ↔ (c ∈ F ∧ ¬Touches c b) ∨ c = ⟨b.arena, s, e⟩ := fun c => by simp
  have hs := leftOf_or l
  have he := rightOf_or r
  refine ⟨m3, fun c hc => ?_, fun c hc => t.used_in c hc.1, fun c d hc hd => t.used_apart c d hc.1 hd.1, fun c hc d hd => ?_, fun c hc d hd ha => ?_, fun a ha x h0 h1 => ?_, fun c hc => ?_, t.arenas, t.sizes⟩
  · rcases (mem c).1 hc with ⟨hc, _⟩ | rfl
    · exact t.free_in c hc
    · refine ⟨u1, ?_, ?_⟩
      · rcases hs with q | ⟨c, hc, q1, q2, q3⟩
        · show 0 ≤ s; omega
        · have := (t.free_in c hc).2.1; show 0 ≤ s; omega
      · rcases he with q | ⟨c, hc, q1, q2, q3⟩
        · show e ≤ b.arena.size; omega
        · have := (t.free_in c hc).2.2; rw [q1] at this; show e ≤ b.arena.size; omega
  · rcases (mem c).1 hc with ⟨hc, _⟩ | rfl
    · exact t.free_used c hc d hd.1
    · by_cases ha : b.arena = d.arena
      · refine .inr ?_
        have a1 := (t.used_apart b d u hd.1 (Ne.symm hd.2)).at ha
        have p2 := (t.used_in d hd.1).2.2.1
        show e ≤ d.start ∨ d.stop ≤ s
        rcases hs with q | ⟨c, hc, q1, q2, q3⟩ <;> rcases he with q' | ⟨c', hc', q1', q2', q3'⟩
        · omega
        · have := (t.free_used c' hc' d hd.1).at (q1'.trans ha); have := t.good.pos c' hc'; omega
        · have := (t.free_used c hc d hd.1).at (q1.trans ha); have := t.good.pos c hc; omega
        · have := (t.free_used c' hc' d hd.1).at (q1'.trans ha); have := t.good.pos c' hc'; have := (t.free_used c hc d hd.1).at (q1.trans ha); have := t.good.pos c hc; omega
      · exact .inl ha
  · rcases (mem c).1 hc with ⟨hc, nc⟩ | rfl <;> rcases (mem d).1 hd with ⟨hd, nd⟩ | rfl
    · exact t.joined c hc d hd ha
    · show c.stop ≠ s
      rcases hs with q | ⟨c', hc', q1, q2, q3⟩
      · intro q'; exact nc ⟨ha, .inl (by omega)⟩
      · rw [q3]; exact t.joined c hc c' hc' (ha.trans q1.symm)
    · show e ≠ d.start
      rcases he with q | ⟨c', hc', q1, q2, q3⟩
      · intro q'; exact nd ⟨ha.symm, .inr (by omega)⟩
      · rw [q3]; exact t.joined c' hc' d hd (q1.trans ha)
    · show e ≠ s; omega
  · obtain ⟨c, hc, q1, q2, q3⟩ := t.cover a ha x h0 h1
    by_cases k : c = b ∨ (c ∈ F ∧ Touches c b)
    · refine ⟨⟨b.arena, s, e⟩, .inl ((mem _).2 (.inr rfl)), ?_, ?_⟩
      · rcases k with rfl | ⟨_, k, _⟩
        · exact q1
        · exact k.symm.trans q1
      · show s ≤ x ∧ x < e
        rcases k with rfl | ⟨hc, k, k' | k'⟩
        · omega
        · rw [l.1 c hc k k']; omega
        · rw [r.1 c hc k k']; omega
    · refine ⟨c, ?_, q1, q2, q3⟩
      rcases hc with hc | hc
      · exact .inl ((mem c).2 (.inl ⟨hc, fun q => k (.inr ⟨hc, q⟩)⟩))
      · exact .inr ⟨hc, fun q => k (.inl q)⟩
  · rcases hc with hc | hc
    · rcases (mem c).1 hc with ⟨hc, _⟩ | rfl
      · exact t.aligned c (.inl hc)
      · have := t.aligned b (.inr u)
        constructor
        · show 8 ∣ s
          rcases hs with q | ⟨c, hc, _, _, q⟩
          · rw [q]; exact this.1
          · rw [q]; exact (t.aligned c (.inl hc)).1
        · show 8 ∣ e
          rcases he with q | ⟨c, hc, _, _, q⟩
          · rw [q]; exact this.2
          · rw [q]; exact (t.aligned c (.inl hc)).2
    · exact t.aligned c (.inr hc.1)

/-- A free block is taken. -/
theorem Tiled.take {As : List Arena} {F : List Blk} {U : Blk → Prop} {b : Blk} (t : Tiled As F U) (hb : b ∈ F) : Tiled As (F.erase b) fun c => U c ∨ c = b := by
  have mem : ∀ c, c ∈ F.erase b ↔ c ≠ b ∧ c ∈ F := fun c => t.good.nodup.mem_erase_iff
  refine ⟨t.good.erase b, fun c hc => t.free_in c ((mem c).1 hc).2, ?_, ?_, ?_, fun c hc d hd => t.joined c ((mem c).1 hc).2 d ((mem d).1 hd).2, fun a ha x h0 h1 => ?_, ?_, t.arenas, t.sizes⟩
  · rintro c (hc | rfl)
    · exact t.used_in c hc
    · have := t.free_in c hb; exact ⟨this.1, this.2.1, t.good.pos c hb, this.2.2⟩
  · rintro c d (hc | rfl) (hd | rfl) ne
    · exact t.used_apart c d hc hd ne
    · exact (t.free_used d hb c hc).symm
    · exact t.free_used c hb d hd
    · exact absurd rfl ne
  · rintro c hc d (hd | rfl)
    · exact t.free_used c ((mem c).1 hc).2 d hd
    · exact t.good.apart c ((mem c).1 hc).2 d hb ((mem c).1 hc).1
  · obtain ⟨c, hc, q⟩ := t.cover a ha x h0 h1
    refine ⟨c, ?_, q⟩
    by_cases e : c = b
    · exact .inr (.inr e)
    · exact hc.elim (fun h => .inl ((mem c).2 ⟨e, h⟩)) fun h => .inr (.inl h)
  · rintro c (hc | hc | rfl)
    · exact t.aligned c (.inl ((mem c).1 hc).2)
    · exact t.aligned c (.inr hc)
    · exact t.aligned c (.inl hb)

/-- The end of a block in use is made free. -/
theorem Tiled.cut {As : List Arena} {F : List Blk} {U : Blk → Prop} {b : Blk} {m : Int} (t : Tiled As F U) (u : U b) (h1 : b.start < m) (h2 : m < b.stop) (h8 : 8 ∣ m) (no : ∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop) :
    Tiled As (F ++ [⟨b.arena, m, b.stop⟩]) fun c => (U c ∧ c ≠ b) ∨ c = ⟨b.arena, b.start, m⟩ := by
  obtain ⟨u1, u2, u3, u4⟩ := t.used_in b u
  have ap : ∀ c, (c ∈ F ∨ (U c ∧ c ≠ b)) → c.arena = b.arena → (c.stop ≤ b.start ∨ b.stop ≤ c.start) ∧ c.start < c.stop := fun c hc ha => by
    rcases hc with hc | hc
    · exact ⟨(t.free_used c hc b u).at ha, t.good.pos c hc⟩
    · exact ⟨(t.used_apart c b hc.1 u hc.2).at ha, (t.used_in c hc.1).2.2.1⟩
  have mem : ∀ c, c ∈ F ++ [⟨b.arena, m, b.stop⟩] ↔ c ∈ F ∨ c = ⟨b.arena, m, b.stop⟩ := fun c => by simp
  have rest : ∀ c, (c ∈ F ∨ (U c ∧ c ≠ b)) → Apart c ⟨b.arena, m, b.stop⟩ ∧ Apart c ⟨b.arena, b.start, m⟩ := fun c hc => by
    by_cases ha : c.arena = b.arena
    · have := ap c hc ha; exact ⟨.inr (by show c.stop ≤ m ∨ b.stop ≤ c.start; omega), .inr (by show c.stop ≤ b.start ∨ m ≤ c.start; omega)⟩
    · exact ⟨.inl ha, .inl ha⟩
  have two : Apart ⟨b.arena, m, b.stop⟩ ⟨b.arena, b.start, m⟩ := .inr (.inr (Int.le_refl _))
  refine ⟨t.good.add h2 fun c hc => (rest c (.inl hc)).1.symm, fun c hc => ?_, ?_, ?_, ?_, ?_, fun a ha x h0 hx => ?_, ?_, t.arenas, t.sizes⟩
  · rcases (mem c).1 hc with hc | rfl
    · exact t.free_in c hc
    · exact ⟨u1, by show 0 ≤ m; omega, u4⟩
  · rintro c (hc | rfl)
    · exact t.used_in c hc.1
    · exact ⟨u1, u2, h1, by show m ≤ b.arena.size; omega⟩
  · rintro c d (hc | rfl) (hd | rfl) ne
    · exact t.used_apart c d hc.1 hd.1 ne
    · exact (rest c (.inr hc)).2
    · exact (rest d (.inr hd)).2.symm
    · exact absurd rfl ne
  · intro c hc d hd
    rcases (mem c).1 hc with hc | rfl <;> rcases hd with hd | rfl
    · exact t.free_used c hc d hd.1
    · exact (rest c (.inl hc)).2
    · exact (rest d (.inr hd)).1.symm
    · exact two
  · intro c hc d hd ha
    rcases (mem c).1 hc with hc | rfl <;> rcases (mem d).1 hd with hd | rfl
    · exact t.joined c hc d hd ha
    · have := ap c (.inl hc) ha; show c.stop ≠ m; omega
    · exact (no d hd ha.symm).symm
    · show b.stop ≠ m; omega
  · obtain ⟨c, hc, q1, q2, q3⟩ := t.cover a ha x h0 hx
    by_cases e : c = b
    · subst e
      by_cases k : x < m
      · exact ⟨_, .inr (.inr rfl), q1, q2, k⟩
      · exact ⟨_, .inl ((mem _).2 (.inr rfl)), q1, by show m ≤ x; omega, q3⟩
    · exact ⟨c, hc.elim (fun h => .inl ((mem c).2 (.inl h))) fun h => .inr (.inl ⟨h, e⟩), q1, q2, q3⟩
  · have ab := t.aligned b (.inr u)
    rintro c (hc | hc | rfl)
    · rcases (mem c).1 hc with hc | rfl
      · exact t.aligned c (.inl hc)
      · exact ⟨h8, ab.2⟩
    · exact t.aligned c (.inr hc.1)
    · exact ⟨ab.1, h8⟩

/-- A new arena, all of which is in use -/
theorem Tiled.arena {As : List Arena} {F : List Blk} {U : Blk → Prop} {a : Arena} (t : Tiled As F U) (na : a ∉ As) (h1 : 0 < a.size) (h8 : 8 ∣ a.size) : Tiled (As ++ [a]) F fun c => U c ∨ c = ⟨a, 0, a.size⟩ := by
  have w : ∀ c, c ∈ F ∨ U c → c.arena ∈ As := fun c hc => hc.elim (fun h => (t.free_in c h).1) fun h => (t.used_in c h).1
  have ne : ∀ c, c ∈ F ∨ U c → c.arena ≠ a := fun c hc e => na (e ▸ w c hc)
  refine ⟨t.good, fun c hc => ⟨List.mem_append_left _ (t.free_in c hc).1, (t.free_in c hc).2⟩, ?_, ?_, ?_, t.joined, fun b hb x h0 hx => ?_, ?_, ?_, fun b hb => ?_⟩
  · rintro c (hc | rfl)
    · exact ⟨List.mem_append_left _ (t.used_in c hc).1, (t.used_in c hc).2⟩
    · exact ⟨by simp, Int.le_refl _, h1, Int.le_refl _⟩
  · rintro c d (hc | rfl) (hd | rfl) q
    · exact t.used_apart c d hc hd q
    · exact .inl (ne c (.inr hc))
    · exact .inl (ne d (.inr hd)).symm
    · exact absurd rfl q
  · rintro c hc d (hd | rfl)
    · exact t.free_used c hc d hd
    · exact .inl (ne c (.inl hc))
  · rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨c, hc, q⟩ := t.cover b hb x h0 hx; exact ⟨c, hc.elim .inl fun h => .inr (.inl h), q⟩
    · rw [List.mem_singleton.1 hb] at hx ⊢; exact ⟨_, .inr (.inr rfl), rfl, h0, hx⟩
  · rintro c (hc | hc | rfl)
    · exact t.aligned c (.inl hc)
    · exact t.aligned c (.inr hc)
    · exact ⟨Int.dvd_zero _, h8⟩
  · exact List.nodup_append.2 ⟨t.arenas, by simp, by simp; rintro c hc rfl; exact na hc⟩
  · rcases List.mem_append.1 hb with hb | hb
    · exact t.sizes b hb
    · rw [List.mem_singleton.1 hb]; exact ⟨h1, h8⟩

/-- An arena without a block in use is one free block, and it can go. -/
theorem Tiled.drop {As : List Arena} {F : List Blk} {U : Blk → Prop} {a : Arena} (t : Tiled As F U) (ha : a ∈ As) (no : ∀ c, U c → c.arena ≠ a) : ⟨a, 0, a.size⟩ ∈ F ∧ (∀ c ∈ F, c.arena = a → c = ⟨a, 0, a.size⟩) ∧ Tiled (As.erase a) (F.erase ⟨a, 0, a.size⟩) U := by
  have free : ∀ x, 0 ≤ x → x < a.size → ∃ b ∈ F, b.arena = a ∧ b.start ≤ x ∧ x < b.stop := fun x h0 h1 => by
    obtain ⟨b, hb, q⟩ := t.cover a ha x h0 h1
    exact ⟨b, hb.elim id fun h => absurd q.1 (no b h), q⟩
  obtain ⟨b, hb, q1, q2, q3⟩ := free 0 (Int.le_refl _) (t.sizes a ha).1
  have hb' := t.free_in b hb
  have eb : b = ⟨a, 0, a.size⟩ := by
    have : b.stop = a.size := by
      apply Classical.byContradiction; intro n
      rw [q1] at hb'
      obtain ⟨c, hc, r1, r2, r3⟩ := free b.stop (by omega) (by omega)
      have := (t.good.apart b hb c hc fun e => by rw [e] at r3; omega).at (q1.trans r1.symm)
      have := t.joined b hb c hc (q1.trans r1.symm)
      omega
    cases b; simp only at *; subst q1; rw [this]; congr 1; omega
  subst eb
  have one : ∀ c ∈ F, c.arena = a → c = ⟨a, 0, a.size⟩ := fun c hc h => by
    apply Classical.byContradiction; intro n
    have o := (t.good.apart c hc _ hb n).at h; have i := t.free_in c hc; have p := t.good.pos c hc; rw [h] at i; simp only at o; omega
  have mem : ∀ c, c ∈ F.erase ⟨a, 0, a.size⟩ ↔ c ≠ ⟨a, 0, a.size⟩ ∧ c ∈ F := fun c => t.good.nodup.mem_erase_iff
  have mA : ∀ c, c ∈ As.erase a ↔ c ≠ a ∧ c ∈ As := fun c => t.arenas.mem_erase_iff
  refine ⟨hb, one, t.good.erase _, fun c hc => ?_, fun c hc => ⟨(mA _).2 ⟨no c hc, (t.used_in c hc).1⟩, (t.used_in c hc).2⟩, t.used_apart, fun c hc => t.free_used c ((mem c).1 hc).2,
    fun c hc d hd => t.joined c ((mem c).1 hc).2 d ((mem d).1 hd).2, fun b hb x h0 hx => ?_, fun c hc => t.aligned c (hc.elim (fun h => .inl ((mem c).1 h).2) .inr), t.arenas.erase _, fun b hb => t.sizes b ((mA b).1 hb).2⟩
  · obtain ⟨n, hc⟩ := (mem c).1 hc
    exact ⟨(mA _).2 ⟨fun e => n (one c hc e), (t.free_in c hc).1⟩, (t.free_in c hc).2⟩
  · obtain ⟨nb, hb⟩ := (mA b).1 hb
    obtain ⟨c, hc, q⟩ := t.cover b hb x h0 hx
    exact ⟨c, hc.elim (fun h => .inl ((mem c).2 ⟨fun e => nb (by rw [← q.1, e]), h⟩)) .inr, q⟩

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
