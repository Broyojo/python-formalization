import PyLean.TextLibs.Ha.Model

/-! Lib/multiprocessing/heap.py: what the four tables of free blocks say, and what each function does with them. F is the list of the free blocks, in the order in which they were made free. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-! ### _roundup -/
/-- For an alignment that is a power of 2, as the comment asks: the least multiple of it that is not below n -/
def RoundupLaw (p : Int → Int → Int) : Prop := ∀ (n : Int) (k : Nat), (2 : Int) ^ k ∣ p n (2 ^ k) ∧ n ≤ p n (2 ^ k) ∧ p n (2 ^ k) < n + 2 ^ k
theorem and_not_mask (x : Int) (k : Nat) : Re.pyAnd x (~~~ ((2 : Int) ^ k - 1)) = 2 ^ k * (x / 2 ^ k) := by
  have hk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  apply Re.bitOf_ext; intro i
  rw [Re.bitOf_and, Re.bitOf_not]
  have hi : (0 : Int) < 2 ^ i := Int.pow_pos (by decide)
  by_cases h : i < k
  · obtain ⟨d, rfl⟩ : ∃ d, k = i + (d + 1) := ⟨k - i - 1, by omega⟩
    have hd : (0 : Int) < 2 ^ d := Int.pow_pos (by decide)
    have e1 : ((2 : Int) ^ (i + (d + 1)) - 1) / 2 ^ i = 2 * 2 ^ d - 1 := by
      rw [Int.pow_add, Int.pow_succ, show (2 : Int) ^ i * (2 ^ d * 2) - 1 = (2 ^ i - 1) + 2 ^ i * (2 * 2 ^ d - 1) by rw [Int.mul_sub]; have := Int.mul_comm (2 ^ d : Int) 2; rw [this]; omega, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
    have e2 : (2 : Int) ^ (i + (d + 1)) * (x / 2 ^ (i + (d + 1))) / 2 ^ i = 2 * (2 ^ d * (x / 2 ^ (i + (d + 1)))) := by
      rw [Int.pow_add 2 i (d + 1), Int.mul_assoc, Int.mul_ediv_cancel_left _ (by omega), Int.pow_succ]; rw [Int.mul_comm (2 ^ d) 2, Int.mul_assoc]
    simp only [Re.bitOf, e1, e2]
    have : (2 * 2 ^ d - 1 : Int) % 2 = 1 := by omega
    simp [this]
  · obtain ⟨d, rfl⟩ : ∃ d, i = k + d := ⟨i - k, by omega⟩
    have hd : (0 : Int) < 2 ^ d := Int.pow_pos (by decide)
    have e1 : ((2 : Int) ^ k - 1) / 2 ^ (k + d) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by
      have : (2 : Int) ^ k * 1 ≤ 2 ^ k * 2 ^ d := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.pow_add]; omega)
    have e2 : (2 : Int) ^ k * (x / 2 ^ k) / 2 ^ (k + d) = x / 2 ^ (k + d) := by
      rw [Int.pow_add, ← Int.ediv_ediv_of_nonneg (by omega), Int.mul_ediv_cancel_left _ (by omega), Int.ediv_ediv_of_nonneg (by omega)]
    simp [Re.bitOf, e1, e2]
theorem roundup_eq (n : Int) (k : Nat) : roundup n (2 ^ k) = 2 ^ k * ((n + (2 ^ k - 1)) / 2 ^ k) := and_not_mask _ _
theorem roundup_law : RoundupLaw roundup := fun n k => by
  have hk : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  rw [roundup_eq]
  have := Int.mul_ediv_add_emod (n + (2 ^ k - 1)) (2 ^ k)
  have := Int.emod_nonneg (n + (2 ^ k - 1)) (show (2 : Int) ^ k ≠ 0 by omega)
  have := Int.emod_lt_of_pos (n + (2 ^ k - 1)) hk
  exact ⟨Int.dvd_mul_right _ _, by omega, by omega⟩

/-! ### bisect on a sorted list -/
abbrev Sorted' (l : List Int) : Prop := l.Pairwise (· < ·)
theorem sorted_get {l : List Int} (h : Sorted' l) {i j : Nat} (hij : i < j) (hj : j < l.length) : l.getD i 0 < l.getD j 0 := by
  have := List.pairwise_iff_getElem.1 h i j (by omega) hj hij
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show i < l.length by omega)] using this
theorem bisectL_spec {l : List Int} (h : Sorted' l) (x : Int) : ∀ n lo hi, lo ≤ hi → hi ≤ l.length → hi - lo ≤ n → (∀ i, i < lo → l.getD i 0 < x) → (∀ i, hi ≤ i → i < l.length → x ≤ l.getD i 0) →
    let r := bisectL l x n lo hi; r ≤ l.length ∧ (∀ i, i < r → l.getD i 0 < x) ∧ (∀ i, r ≤ i → i < l.length → x ≤ l.getD i 0)
  | 0, lo, hi, h1, h2, h3, h4, h5 => by have : lo = hi := by omega
                                        subst this; exact ⟨h2, h4, h5⟩
  | n + 1, lo, hi, h1, h2, h3, h4, h5 => by
    unfold bisectL
    by_cases c : lo < hi
    · simp only [c, if_true]
      by_cases d : l.getD ((lo + hi) / 2) 0 < x
      · simp only [d, if_true]
        refine bisectL_spec h x n _ _ (by omega) h2 (by omega) (fun i hi' => ?_) h5
        by_cases e : i = (lo + hi) / 2
        · subst e; exact d
        · have := sorted_get h (show i < (lo + hi) / 2 by omega) (by omega); omega
      · simp only [d, if_false]
        refine bisectL_spec h x n _ _ (by omega) (by omega) (by omega) h4 fun i hi' hl => ?_
        by_cases e : i = (lo + hi) / 2
        · subst e; omega
        · have := sorted_get h (show (lo + hi) / 2 < i by omega) hl; omega
    · simp only [c, if_false]
      have : lo = hi := by omega
      subst this; exact ⟨h2, h4, h5⟩
theorem bisectR_spec {l : List Int} (h : Sorted' l) (x : Int) : ∀ n lo hi, lo ≤ hi → hi ≤ l.length → hi - lo ≤ n → (∀ i, i < lo → l.getD i 0 ≤ x) → (∀ i, hi ≤ i → i < l.length → x < l.getD i 0) →
    let r := bisectR l x n lo hi; r ≤ l.length ∧ (∀ i, i < r → l.getD i 0 ≤ x) ∧ (∀ i, r ≤ i → i < l.length → x < l.getD i 0)
  | 0, lo, hi, h1, h2, h3, h4, h5 => by have : lo = hi := by omega
                                        subst this; exact ⟨h2, h4, h5⟩
  | n + 1, lo, hi, h1, h2, h3, h4, h5 => by
    unfold bisectR
    by_cases c : lo < hi
    · simp only [c, if_true]
      by_cases d : x < l.getD ((lo + hi) / 2) 0
      · simp only [d, if_true]
        refine bisectR_spec h x n _ _ (by omega) (by omega) (by omega) h4 fun i hi' hl => ?_
        by_cases e : i = (lo + hi) / 2
        · subst e; exact d
        · have := sorted_get h (show (lo + hi) / 2 < i by omega) hl; omega
      · simp only [d, if_false]
        refine bisectR_spec h x n _ _ (by omega) h2 (by omega) (fun i hi' => ?_) h5
        by_cases e : i = (lo + hi) / 2
        · subst e; omega
        · have := sorted_get h (show i < (lo + hi) / 2 by omega) (by omega); omega
    · simp only [c, if_false]
      have : lo = hi := by omega
      subst this; exact ⟨h2, h4, h5⟩
theorem insort_sorted {l : List Int} (h : Sorted' l) {x : Int} (hx : x ∉ l) : Sorted' (insort l x) ∧ ∀ y, y ∈ insort l x ↔ y = x ∨ y ∈ l := by
  obtain ⟨h1, h2, h3⟩ := bisectR_spec h x l.length 0 l.length (Nat.zero_le _) (Nat.le_refl _) (by omega) (fun i hi => by omega) (fun i hi hl => by omega)
  unfold insort
  generalize bisectR l x l.length 0 l.length = r at h1 h2 h3
  refine ⟨?_, fun y => by conv => { rhs; rw [← List.take_append_drop r l] }
                          simp only [List.mem_append, List.mem_cons]; grind⟩
  unfold Sorted'; rw [List.pairwise_append]
  refine ⟨h.sublist (List.take_sublist _ _), List.pairwise_cons.2 ⟨fun y hy => ?_, h.sublist (List.drop_sublist _ _)⟩, fun a ha b hb => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    rw [List.length_drop] at hi
    have := h3 (r + i) (by omega) (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r + i < l.length by omega)] using this
  · have ha' : a < x := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      rw [List.length_take] at hi
      have := h2 i (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)] at this
      have ne : l[i] ≠ x := fun e => hx (e ▸ List.getElem_mem _)
      simp only [List.getElem_take]; simp at this; omega
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ha'
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      rw [List.length_drop] at hi
      have := h3 (r + i) (by omega) (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r + i < l.length by omega)] at this
      simp at this ⊢; omega


/-! ### What the tables say -/
/-- The entry of _len_to_seq for the length n -/
def seqOf (F : List Blk) (n : Int) : Option (List Blk) := let l := F.filter fun b => b.stop - b.start = n; if l = [] then none else some l
/-- The tables hold the blocks F and nothing else: _lengths are their lengths, each once and in order; _len_to_seq has the blocks of a length, in the order of F; the other two find a block by its ends. -/
structure Shows (h : Heap) (F : List Blk) : Prop where
  sorted : h.lengths.Pairwise (· < ·)
  lengths : ∀ n, n ∈ h.lengths ↔ ∃ b ∈ F, b.stop - b.start = n
  seqs : ∀ n, h.lenToSeq n = seqOf F n
  starts : ∀ a x b, h.startTo (a, x) = some b ↔ b ∈ F ∧ b.arena = a ∧ b.start = x
  stops : ∀ a x b, h.stopTo (a, x) = some b ↔ b ∈ F ∧ b.arena = a ∧ b.stop = x
/-- No byte is in both. -/
def Apart (b c : Blk) : Prop := b.arena ≠ c.arena ∨ b.stop ≤ c.start ∨ c.stop ≤ b.start
theorem Apart.at {b c : Blk} (h : Apart b c) (e : b.arena = c.arena) : b.stop ≤ c.start ∨ c.stop ≤ b.start := h.elim (fun n => absurd e n) id
/-- Blocks that are not empty and do not overlap -/
structure Good (F : List Blk) : Prop where
  nodup : F.Nodup
  pos : ∀ b ∈ F, b.start < b.stop
  apart : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → Apart b c
/-- Only the four tables of free blocks may differ. -/
def SameRest (h h' : Heap) : Prop := h' = { h with lengths := h'.lengths, lenToSeq := h'.lenToSeq, startTo := h'.startTo, stopTo := h'.stopTo }

theorem erase_filter {F : List Blk} (h : F.Nodup) (b : Blk) : F.erase b = F.filter (fun c => decide (c ≠ b)) := by
  rw [h.erase_eq_filter]; apply List.filter_congr; intro c _; rw [Bool.eq_iff_iff]; simp
theorem Good.erase {F : List Blk} (g : Good F) (b : Blk) : Good (F.erase b) :=
  ⟨g.nodup.erase _, fun c hc => g.pos c (List.mem_of_mem_erase hc), fun c hc d hd => g.apart c (List.mem_of_mem_erase hc) d (List.mem_of_mem_erase hd)⟩
theorem Good.one_start {F : List Blk} (g : Good F) {b c : Blk} (hb : b ∈ F) (hc : c ∈ F) (ha : b.arena = c.arena) (hs : b.start = c.start) : b = c := by
  by_cases e : b = c
  · exact e
  · have := (g.apart b hb c hc e).at ha; have := g.pos b hb; have := g.pos c hc; omega
theorem Good.one_stop {F : List Blk} (g : Good F) {b c : Blk} (hb : b ∈ F) (hc : c ∈ F) (ha : b.arena = c.arena) (hs : b.stop = c.stop) : b = c := by
  by_cases e : b = c
  · exact e
  · have := (g.apart b hb c hc e).at ha; have := g.pos b hb; have := g.pos c hc; omega

theorem dropEnds_ok {F : List Blk} {h : Heap} {b : Blk} (s : Shows h F) (hb : b ∈ F) : dropEnds b.arena b.start b.stop h = (.ok (), { h with startTo := h.startTo.del (b.arena, b.start), stopTo := h.stopTo.del (b.arena, b.stop) }) := by
  have h1 := (s.starts b.arena b.start b).2 ⟨hb, rfl, rfl⟩
  have h2 := (s.stops b.arena b.stop b).2 ⟨hb, rfl, rfl⟩
  simp [dropEnds, h1, h2]
theorem seqOf_mem {F : List Blk} {b : Blk} (hb : b ∈ F) : seqOf F (b.stop - b.start) = some (F.filter fun c => c.stop - c.start = b.stop - b.start) ∧ b ∈ F.filter fun c => c.stop - c.start = b.stop - b.start := by
  have m : b ∈ F.filter fun c => c.stop - c.start = b.stop - b.start := List.mem_filter.2 ⟨hb, by simp⟩
  refine ⟨?_, m⟩
  unfold seqOf; simp only; rw [if_neg fun e => by rw [e] at m; cases m]
theorem filter_erase {F : List Blk} (hF : F.Nodup) (b : Blk) (n : Int) : (F.erase b).filter (fun c => c.stop - c.start = n) = (F.filter fun c => c.stop - c.start = n).erase b := by
  rw [erase_filter hF, erase_filter (hF.filter _), List.filter_filter, List.filter_filter]; apply List.filter_congr; intro c _; rw [Bool.and_comm]
/-- What dropLen does to the tables of lengths -/
theorem dropLen_ok {F : List Blk} {h : Heap} {b : Blk} (s1 : h.lengths.Pairwise (· < ·)) (s2 : ∀ n, n ∈ h.lengths ↔ ∃ b ∈ F, b.stop - b.start = n) (s3 : ∀ n, h.lenToSeq n = seqOf F n) (g : F.Nodup) (hb : b ∈ F) :
    ∃ l q, dropLen (b.stop - b.start) b h = (.ok (), { h with lengths := l, lenToSeq := q }) ∧ l.Pairwise (· < ·) ∧ (∀ n, n ∈ l ↔ ∃ c ∈ F.erase b, c.stop - c.start = n) ∧ ∀ n, q n = seqOf (F.erase b) n := by
  obtain ⟨e, m⟩ := seqOf_mem hb
  have hl : b.stop - b.start ∈ h.lengths := (s2 _).2 ⟨b, hb, rfl⟩
  have other : ∀ n, n ≠ b.stop - b.start → seqOf (F.erase b) n = seqOf F n := fun n hn => by
    unfold seqOf; rw [filter_erase g, List.erase_of_not_mem fun q => hn (of_decide_eq_true (List.mem_filter.1 q).2).symm]
  have len_iff : ∀ n, (∃ c ∈ F.erase b, c.stop - c.start = n) ↔ (F.erase b).filter (fun c => c.stop - c.start = n) ≠ [] := fun n => by
    rw [ne_eq, List.filter_eq_nil_iff]; simp
  have nd : h.lengths.Nodup := s1.imp fun h => by omega
  unfold dropLen; simp only [s3, e, m, if_true]
  by_cases c : (F.filter fun c => c.stop - c.start = b.stop - b.start).erase b = []
  · simp only [c, if_true, hl]
    refine ⟨_, _, rfl, s1.sublist List.erase_sublist, fun n => ?_, fun n => ?_⟩
    · rw [nd.mem_erase_iff, s2]
      by_cases hn : n = b.stop - b.start
      · subst hn; rw [len_iff, filter_erase g, c]; simp
      · constructor
        · rintro ⟨_, d, hd, rfl⟩; exact ⟨d, (List.mem_erase_of_ne (by rintro rfl; exact hn rfl)).2 hd, rfl⟩
        · rintro ⟨d, hd, rfl⟩; exact ⟨hn, d, List.mem_of_mem_erase hd, rfl⟩
    · by_cases hn : n = b.stop - b.start
      · subst hn; simp [Tab.del, seqOf, filter_erase g, c]
      · simp [Tab.del, hn, other n hn, s3]
  · simp only [c, if_false]
    refine ⟨_, _, rfl, s1, fun n => ?_, fun n => ?_⟩
    · rw [s2]
      by_cases hn : n = b.stop - b.start
      · subst hn; rw [len_iff, filter_erase g]; exact ⟨fun _ => c, fun _ => ⟨b, hb, rfl⟩⟩
      · constructor
        · rintro ⟨d, hd, rfl⟩; exact ⟨d, (List.mem_erase_of_ne (by rintro rfl; exact hn rfl)).2 hd, rfl⟩
        · rintro ⟨d, hd, rfl⟩; exact ⟨d, List.mem_of_mem_erase hd, rfl⟩
    · by_cases hn : n = b.stop - b.start
      · subst hn; simp [Tab.set, seqOf, filter_erase g, c]
      · simp [Tab.set, hn, other n hn, s3]
theorem starts_erase {F : List Blk} {h : Heap} {b : Blk} (s : Shows h F) (g : Good F) (hb : b ∈ F) : ∀ a x c, h.startTo.del (b.arena, b.start) (a, x) = some c ↔ c ∈ F.erase b ∧ c.arena = a ∧ c.start = x := fun a x c => by
  rw [g.nodup.mem_erase_iff]; unfold Tab.del
  by_cases e : (a, x) = (b.arena, b.start)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; simp only [if_true]
    exact ⟨fun h => (by cases h), fun ⟨⟨n, h1⟩, h2, h3⟩ => absurd (g.one_start h1 hb h2 h3) n⟩
  · simp only [e, if_false]; rw [s.starts]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun q => e (by rw [← h2, ← h3, q]), h1⟩, h2, h3⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩
theorem stops_erase {F : List Blk} {h : Heap} {b : Blk} (s : Shows h F) (g : Good F) (hb : b ∈ F) : ∀ a x c, h.stopTo.del (b.arena, b.stop) (a, x) = some c ↔ c ∈ F.erase b ∧ c.arena = a ∧ c.stop = x := fun a x c => by
  rw [g.nodup.mem_erase_iff]; unfold Tab.del
  by_cases e : (a, x) = (b.arena, b.stop)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; simp only [if_true]
    exact ⟨fun h => (by cases h), fun ⟨⟨n, h1⟩, h2, h3⟩ => absurd (g.one_stop h1 hb h2 h3) n⟩
  · simp only [e, if_false]; rw [s.stops]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨fun q => e (by rw [← h2, ← h3, q]), h1⟩, h2, h3⟩, fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩⟩

/-! ### _absorb -/
/-- For tables that hold F, with b in it: the ends of b, and the tables hold F without b. -/
def AbsorbShows (p : Blk → Heap → Rz (Int × Int)) : Prop := ∀ b h F, Shows h F → Good F → b ∈ F → ∃ h', p b h = (.ok (b.start, b.stop), h') ∧ SameRest h h' ∧ Shows h' (F.erase b)
theorem absorb_shows : AbsorbShows absorb := fun b h F s g hb => by
  unfold absorb; rw [dropEnds_ok s hb, bind_ok]
  obtain ⟨l, q, e, h1, h2, h3⟩ := dropLen_ok (h := { h with startTo := h.startTo.del (b.arena, b.start), stopTo := h.stopTo.del (b.arena, b.stop) }) s.sorted s.lengths s.seqs g.nodup hb
  rw [e, bind_ok]
  exact ⟨_, rfl, rfl, h1, h2, h3, starts_erase s g hb, stops_erase s g hb⟩

/-! ### _add_free_block -/
theorem Good.add {F : List Blk} {b : Blk} (g : Good F) (hp : b.start < b.stop) (ha : ∀ c ∈ F, Apart b c) : Good (F ++ [b]) := by
  have nb : b ∉ F := fun q => by have := (ha b q).at rfl; omega
  refine ⟨List.nodup_append.2 ⟨g.nodup, by simp, by simp; rintro c hc rfl; exact nb hc⟩, fun c hc => ?_, fun c hc d hd ne => ?_⟩
  · rcases List.mem_append.1 hc with q | q
    · exact g.pos c q
    · rw [List.mem_singleton.1 q]; exact hp
  · rcases List.mem_append.1 hc with q | q <;> rcases List.mem_append.1 hd with r | r
    · exact g.apart c q d r ne
    · rw [List.mem_singleton.1 r]; have := ha c q; unfold Apart at *; grind
    · rw [List.mem_singleton.1 q]; exact ha d r
    · exact absurd ((List.mem_singleton.1 q).trans (List.mem_singleton.1 r).symm) ne
theorem insertFree_shows {h : Heap} {F : List Blk} {b : Blk} (s : Shows h F) (g : Good (F ++ [b])) : SameRest h (insertFree b h) ∧ Shows (insertFree b h) (F ++ [b]) := by
  have seq : ∀ n, seqOf (F ++ [b]) n = if n = b.stop - b.start then some ((F.filter fun c => c.stop - c.start = n) ++ [b]) else seqOf F n := fun n => by
    unfold seqOf; rw [List.filter_append]
    by_cases e : n = b.stop - b.start
    · subst e; simp
    · have : ¬b.stop - b.start = n := fun q => e q.symm
      simp [e, this]
  have mb : b ∈ F ++ [b] := by simp
  have st : ∀ a x c, h.startTo.set (b.arena, b.start) b (a, x) = some c ↔ c ∈ F ++ [b] ∧ c.arena = a ∧ c.start = x := fun a x c => by
    unfold Tab.set
    by_cases e : (a, x) = (b.arena, b.start)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; simp only [if_true, Option.some.injEq]
      exact ⟨fun h => h ▸ ⟨mb, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ => (g.one_start h1 mb h2 h3).symm⟩
    · simp only [e, if_false]; rw [s.starts]
      exact ⟨fun ⟨h1, h2⟩ => ⟨List.mem_append_left _ h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨(List.mem_append.1 h1).elim id fun q => absurd (by rw [← h2, ← h3, List.mem_singleton.1 q]) e, h2, h3⟩⟩
  have en : ∀ a x c, h.stopTo.set (b.arena, b.stop) b (a, x) = some c ↔ c ∈ F ++ [b] ∧ c.arena = a ∧ c.stop = x := fun a x c => by
    unfold Tab.set
    by_cases e : (a, x) = (b.arena, b.stop)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; simp only [if_true, Option.some.injEq]
      exact ⟨fun h => h ▸ ⟨mb, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ => (g.one_stop h1 mb h2 h3).symm⟩
    · simp only [e, if_false]; rw [s.stops]
      exact ⟨fun ⟨h1, h2⟩ => ⟨List.mem_append_left _ h1, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨(List.mem_append.1 h1).elim id fun q => absurd (by rw [← h2, ← h3, List.mem_singleton.1 q]) e, h2, h3⟩⟩
  unfold insertFree
  cases e : h.lenToSeq (b.stop - b.start) with
  | some l =>
    have e' := e; rw [s.seqs] at e'; unfold seqOf at e'; simp only at e'
    split at e'
    · cases e'
    rename_i ne; cases e'
    refine ⟨rfl, s.sorted, fun n => ?_, fun n => ?_, st, en⟩
    · show n ∈ h.lengths ↔ _
      rw [s.lengths]
      constructor
      · rintro ⟨c, hc, q⟩; exact ⟨c, List.mem_append_left _ hc, q⟩
      · rintro ⟨c, hc, q⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact ⟨c, hc, q⟩
        · rw [List.mem_singleton.1 hc] at q; obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
          exact ⟨d, (List.mem_filter.1 hd).1, by have := (List.mem_filter.1 hd).2; simp at this; omega⟩
    · rw [seq]; simp only [Tab.set, s.seqs]; split
      · rename_i q; subst q; rfl
      · rfl
  | none =>
    have e' := e; rw [s.seqs] at e'; unfold seqOf at e'; simp only at e'
    split at e'
    · rename_i ne
      have nl : b.stop - b.start ∉ h.lengths := fun q => by
        obtain ⟨c, hc, q⟩ := (s.lengths _).1 q
        have : c ∈ F.filter fun c => c.stop - c.start = b.stop - b.start := List.mem_filter.2 ⟨hc, by simp [q]⟩
        rw [ne] at this; cases this
      obtain ⟨i1, i2⟩ := insort_sorted s.sorted nl
      refine ⟨rfl, i1, fun n => ?_, fun n => ?_, st, en⟩
      · show n ∈ insort h.lengths _ ↔ _
        rw [i2, s.lengths]
        constructor
        · rintro (rfl | ⟨c, hc, q⟩)
          · exact ⟨b, mb, rfl⟩
          · exact ⟨c, List.mem_append_left _ hc, q⟩
        · rintro ⟨c, hc, q⟩
          rcases List.mem_append.1 hc with hc | hc
          · exact .inr ⟨c, hc, q⟩
          · rw [List.mem_singleton.1 hc] at q; exact .inl q.symm
      · rw [seq]; simp only [Tab.set, s.seqs]; split
        · rename_i q; subst q; rw [ne]; rfl
        · rfl
    · cases e'
/-- c ends where b begins, or begins where b ends. -/
def Touches (c b : Blk) : Prop := c.arena = b.arena ∧ (c.stop = b.start ∨ c.start = b.stop)
instance {c b} : Decidable (Touches c b) := inferInstanceAs (Decidable (_ ∧ _))
/-- s is the start of the free block that ends where b begins, or that of b when there is none. -/
def LeftOf (F : List Blk) (b : Blk) (s : Int) : Prop := (∀ c ∈ F, c.arena = b.arena → c.stop = b.start → s = c.start) ∧ ((∀ c ∈ F, c.arena = b.arena → c.stop ≠ b.start) → s = b.start)
def RightOf (F : List Blk) (b : Blk) (e : Int) : Prop := (∀ c ∈ F, c.arena = b.arena → c.start = b.stop → e = c.stop) ∧ ((∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop) → e = b.stop)
/-- For tables that hold F, and a block b that overlaps none of F: the neighbours of b are gone from the tables, and b with them is the last free block now. -/
def AddFreeShows (p : Blk → Heap → Rz Unit) : Prop := ∀ b h F, Shows h F → Good F → b.start < b.stop → (∀ c ∈ F, Apart b c) →
  ∃ h' s e, p b h = (.ok (), h') ∧ SameRest h h' ∧ LeftOf F b s ∧ RightOf F b e ∧ Shows h' ((F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩])
theorem leftEdge_ok {b : Blk} {h : Heap} {F : List Blk} (s : Shows h F) (g : Good F) : ∃ x h', leftEdge b h = (.ok x, h') ∧ SameRest h h' ∧ LeftOf F b x ∧ Shows h' (F.filter fun c => ¬(c.arena = b.arena ∧ c.stop = b.start)) := by
  unfold leftEdge
  cases e : h.stopTo (b.arena, b.start) with
  | none =>
    have no : ∀ c ∈ F, c.arena = b.arena → c.stop ≠ b.start := fun c hc h1 h2 => by rw [(s.stops _ _ c).2 ⟨hc, h1, h2⟩] at e; cases e
    refine ⟨_, _, rfl, rfl, ⟨fun c hc h1 h2 => absurd h2 (no c hc h1), fun _ => rfl⟩, ?_⟩
    rw [List.filter_eq_self.2 fun c hc => by simpa [Classical.not_and_iff_not_or_not, Decidable.imp_iff_not_or] using no c hc]; exact s
  | some c =>
    obtain ⟨hc, h1, h2⟩ := (s.stops _ _ c).1 e
    obtain ⟨h', q, r, t⟩ := absorb_shows c h F s g hc
    refine ⟨c.start, h', by simp [q], r, ⟨fun d hd h3 h4 => by rw [g.one_stop hd hc (h3.trans h1.symm) (h4.trans h2.symm)], fun no => absurd h2 (no c hc h1)⟩, ?_⟩
    rw [List.filter_congr (q := fun d => decide (d ≠ c)) (fun d hd => by simp only [decide_eq_decide]; exact ⟨fun n q => n (q ▸ ⟨h1, h2⟩), fun n q => n (g.one_stop hd hc (q.1.trans h1.symm) (q.2.trans h2.symm))⟩), ← erase_filter g.nodup]; exact t
theorem rightEdge_ok {b : Blk} {h : Heap} {F : List Blk} (s : Shows h F) (g : Good F) : ∃ x h', rightEdge b h = (.ok x, h') ∧ SameRest h h' ∧ RightOf F b x ∧ Shows h' (F.filter fun c => ¬(c.arena = b.arena ∧ c.start = b.stop)) := by
  unfold rightEdge
  cases e : h.startTo (b.arena, b.stop) with
  | none =>
    have no : ∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop := fun c hc h1 h2 => by rw [(s.starts _ _ c).2 ⟨hc, h1, h2⟩] at e; cases e
    refine ⟨_, _, rfl, rfl, ⟨fun c hc h1 h2 => absurd h2 (no c hc h1), fun _ => rfl⟩, ?_⟩
    rw [List.filter_eq_self.2 fun c hc => by simpa [Classical.not_and_iff_not_or_not, Decidable.imp_iff_not_or] using no c hc]; exact s
  | some c =>
    obtain ⟨hc, h1, h2⟩ := (s.starts _ _ c).1 e
    obtain ⟨h', q, r, t⟩ := absorb_shows c h F s g hc
    refine ⟨c.stop, h', by simp [q], r, ⟨fun d hd h3 h4 => by rw [g.one_start hd hc (h3.trans h1.symm) (h4.trans h2.symm)], fun no => absurd h2 (no c hc h1)⟩, ?_⟩
    rw [List.filter_congr (q := fun d => decide (d ≠ c)) (fun d hd => by simp only [decide_eq_decide]; exact ⟨fun n q => n (q ▸ ⟨h1, h2⟩), fun n q => n (g.one_start hd hc (q.1.trans h1.symm) (q.2.trans h2.symm))⟩), ← erase_filter g.nodup]; exact t
theorem Good.filter {F : List Blk} (g : Good F) (p : Blk → Bool) : Good (F.filter p) :=
  ⟨g.nodup.filter _, fun c hc => g.pos c (List.mem_filter.1 hc).1, fun c hc d hd => g.apart c (List.mem_filter.1 hc).1 d (List.mem_filter.1 hd).1⟩
theorem SameRest.trans {h h' h'' : Heap} (a : SameRest h h') (b : SameRest h' h'') : SameRest h h'' := by unfold SameRest at *; rw [b]; rw [a]
/-- The merged block is no neighbour of the others, and overlaps none. -/
theorem merged_ok {F : List Blk} {b : Blk} {s e : Int} (g : Good F) (hp : b.start < b.stop) (ha : ∀ c ∈ F, Apart b c) (l : LeftOf F b s) (r : RightOf F b e) :
    s ≤ b.start ∧ b.stop ≤ e ∧ Good ((F.filter fun c => ¬Touches c b) ++ [⟨b.arena, s, e⟩]) := by
  have hs : s = b.start ∨ ∃ c ∈ F, c.arena = b.arena ∧ c.stop = b.start ∧ s = c.start := by
    by_cases q : ∀ c ∈ F, c.arena = b.arena → c.stop ≠ b.start
    · exact .inl (l.2 q)
    · simp only [Classical.not_forall, Classical.not_not] at q; obtain ⟨c, h1, h2, h3⟩ := q; exact .inr ⟨c, h1, h2, h3, l.1 c h1 h2 h3⟩
  have he : e = b.stop ∨ ∃ c ∈ F, c.arena = b.arena ∧ c.start = b.stop ∧ e = c.stop := by
    by_cases q : ∀ c ∈ F, c.arena = b.arena → c.start ≠ b.stop
    · exact .inl (r.2 q)
    · simp only [Classical.not_forall, Classical.not_not] at q; obtain ⟨c, h1, h2, h3⟩ := q; exact .inr ⟨c, h1, h2, h3, r.1 c h1 h2 h3⟩
  have h1 : s ≤ b.start := by
    rcases hs with q | ⟨c, hc, _, q, r⟩
    · omega
    · have := g.pos c hc; omega
  have h2 : b.stop ≤ e := by
    rcases he with q | ⟨c, hc, _, q, r⟩
    · omega
    · have := g.pos c hc; omega
  refine ⟨h1, h2, (g.filter _).add (show s < e by omega) fun c hc => ?_⟩
  have nt : ¬Touches c b := of_decide_eq_true (List.mem_filter.1 hc).2
  replace hc := (List.mem_filter.1 hc).1
  have a1 := ha c hc; have a2 := g.pos c hc
  have a3 : ∀ d ∈ F, Touches d b → Apart d c := fun d hd t => g.apart d hd c hc fun q => nt (q ▸ t)
  by_cases ne : b.arena = c.arena
  · unfold Apart Touches at *
    rcases hs with q | ⟨d, hd, q1, q2, q3⟩ <;> rcases he with q | ⟨d', hd', r1, r2, r3⟩
    · subst q; simp only; grind
    · have := a3 d' hd' ⟨r1, .inr r2⟩; have := g.pos d' hd'; simp only; grind
    · have := a3 d hd ⟨q1, .inl q2⟩; have := g.pos d hd; simp only; grind
    · have := a3 d' hd' ⟨r1, .inr r2⟩; have := g.pos d' hd'; have := a3 d hd ⟨q1, .inl q2⟩; have := g.pos d hd; simp only; grind
  · exact .inl ne
theorem addFree_shows : AddFreeShows addFree := fun b h F s g hp ha => by
  obtain ⟨x, h1, e1, r1, l1, s1⟩ := leftEdge_ok (b := b) s g
  obtain ⟨y, h2, e2, r2, l2, s2⟩ := rightEdge_ok (b := b) s1 (g.filter _)
  have l2' : RightOf F b y := by
    refine ⟨fun c hc q1 q2 => l2.1 c (List.mem_filter.2 ⟨hc, ?_⟩) q1 q2, fun no => l2.2 fun c hc => no c (List.mem_filter.1 hc).1⟩
    have := g.pos c hc; simp only [decide_eq_true_eq]; omega
  have g3 := (merged_ok g hp ha l1 l2').2.2
  have ef : ((F.filter fun c => ¬(c.arena = b.arena ∧ c.stop = b.start)).filter fun c => ¬(c.arena = b.arena ∧ c.start = b.stop)) = F.filter fun c => ¬Touches c b := by
    rw [List.filter_filter]; apply List.filter_congr; intro c _; unfold Touches; simp only [← Bool.decide_and, decide_eq_decide]; grind
  rw [ef] at s2
  obtain ⟨r3, s3⟩ := insertFree_shows s2 g3
  exact ⟨_, x, y, by unfold addFree; rw [e1, bind_ok, e2, bind_ok], r1.trans (r2.trans r3), l1, l2', s3⟩

/-! ### _malloc -/
/-- When a free block is long enough: the last one of the least length that is, and it is no free block any more. When there is none: _new_arena(size). -/
def MallocInShows (p : Env → Int → Heap → Rz Blk) : Prop := ∀ env size h F, Shows h F → Good F →
  ((∀ c ∈ F, c.stop - c.start < size) → p env size h = newArena env size h) ∧
  ((∃ c ∈ F, size ≤ c.stop - c.start) → ∃ b h', p env size h = (.ok b, h') ∧ b ∈ F ∧ size ≤ b.stop - b.start ∧ (∀ c ∈ F, size ≤ c.stop - c.start → b.stop - b.start ≤ c.stop - c.start) ∧
    (∃ F1 F2, F = F1 ++ b :: F2 ∧ ∀ c ∈ F2, c.stop - c.start ≠ b.stop - b.start) ∧ SameRest h h' ∧ Shows h' (F.erase b))
theorem erase_last {l : List Blk} (h : l.Nodup) {b : Blk} (e : l.getLast? = some b) : l.erase b = l.dropLast ∧ b ∈ l := by
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 e
  have := List.nodup_append.1 h
  have nb : b ∉ q := fun hb => this.2.2 b hb b (by simp) rfl
  rw [List.erase_append_right _ nb]; simp
theorem last_split {F : List Blk} {p : Blk → Bool} {b : Blk} (e : (F.filter p).getLast? = some b) : ∃ F1 F2, F = F1 ++ b :: F2 ∧ ∀ c ∈ F2, p c = false := by
  obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.1 e
  obtain ⟨l1, l2, h1, h2, h3⟩ := List.filter_eq_append_iff.1 hq
  obtain ⟨m1, m2, h4, h5, h6, h7⟩ := List.filter_eq_cons_iff.1 h3
  exact ⟨l1 ++ m1, m2, by rw [h1, h4]; simp, fun c hc => by have := List.filter_eq_nil_iff.1 h7 c hc; simpa using this⟩
theorem erase_at : ∀ {l : List Int} (_ : l.Nodup) {i : Nat} (h : i < l.length), l.erase l[i] = l.eraseIdx i
  | a :: l, _, 0, _ => by simp
  | a :: l, n, i + 1, h => by
    have q : l[i]'(by simpa using h) ∈ l := List.getElem_mem _
    have ne : ¬a = l[i]'(by simpa using h) := fun e => (List.nodup_cons.1 n).1 (e ▸ q)
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    rw [List.erase_cons_tail (by simpa using ne), erase_at (List.nodup_cons.1 n).2]
theorem mallocIn_shows : MallocInShows mallocIn := fun env size h F s g => by
  obtain ⟨h1, h2, h3⟩ := bisectL_spec s.sorted size h.lengths.length 0 h.lengths.length (Nat.zero_le _) (Nat.le_refl _) (by omega) (fun i hi => by omega) (fun i hi hl => by omega)
  change bisectLeft h.lengths size ≤ _ at h1
  change ∀ i, i < bisectLeft h.lengths size → _ at h2
  change ∀ i, bisectLeft h.lengths size ≤ i → _ at h3
  refine ⟨fun no => ?_, fun ⟨c, hc, hs⟩ => ?_⟩
  · unfold mallocIn; simp only; rw [if_pos]
    apply Classical.byContradiction; intro ne
    have hi : bisectLeft h.lengths size < h.lengths.length := by omega
    have := h3 _ (Nat.le_refl _) hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
    obtain ⟨c, hc, q⟩ := (s.lengths _).1 (List.getElem_mem hi)
    have := no c hc; simp at *; omega
  · have lc := (s.lengths _).2 ⟨c, hc, rfl⟩
    obtain ⟨j, hj, ej⟩ := List.getElem_of_mem lc
    have hi : bisectLeft h.lengths size < h.lengths.length := by
      apply Classical.byContradiction; intro ne
      have := h2 j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at this; simp at this; omega
    unfold mallocIn; simp only; rw [if_neg (by omega)]
    generalize ei : bisectLeft h.lengths size = i at *
    have ln : h.lengths.getD i 0 = h.lengths[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    have big_i := h3 i (Nat.le_refl _) hi
    rw [ln] at big_i ⊢
    have mi : h.lengths[i] ∈ h.lengths := List.getElem_mem hi
    generalize en : h.lengths[i] = n at *
    obtain ⟨d, hd, rfl⟩ := (s.lengths n).1 mi
    obtain ⟨q1, q2⟩ := seqOf_mem hd
    rw [s.seqs, q1]; simp only
    cases el : (F.filter fun c => c.stop - c.start = d.stop - d.start).getLast? with
    | none => rw [List.getLast?_eq_none_iff] at el; rw [el] at q2; cases q2
    | some b =>
      obtain ⟨el1, el2⟩ := erase_last (g.nodup.filter _) el
      obtain ⟨hb, bl⟩ := List.mem_filter.1 el2
      replace bl : b.stop - b.start = d.stop - d.start := by simpa using bl
      have least : ∀ c ∈ F, size ≤ c.stop - c.start → b.stop - b.start ≤ c.stop - c.start := fun c hc hs => by
        obtain ⟨k, hk, ek⟩ := List.getElem_of_mem ((s.lengths _).2 ⟨c, hc, rfl⟩)
        by_cases ki : k < i
        · have := h2 k ki; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] at this; simp at this; omega
        · by_cases ke : k = i
          · subst ke; omega
          · have := List.pairwise_iff_getElem.1 s.sorted i k hi hk (by omega); omega
      have nd : h.lengths.Nodup := s.sorted.imp fun h => by omega
      obtain ⟨l, q, e, t1, t2, t3⟩ := dropLen_ok s.sorted s.lengths s.seqs g.nodup hb
      have same : (if (F.filter fun c => c.stop - c.start = d.stop - d.start).dropLast = [] then { h with lenToSeq := h.lenToSeq.del (d.stop - d.start), lengths := h.lengths.eraseIdx i }
          else { h with lenToSeq := h.lenToSeq.set (d.stop - d.start) (F.filter fun c => c.stop - c.start = d.stop - d.start).dropLast }) = { h with lengths := l, lenToSeq := q } := by
        rw [bl] at e; unfold dropLen at e; simp only [s.seqs, q1, el2, if_true, el1, mi] at e
        have er : h.lengths.erase (d.stop - d.start) = h.lengths.eraseIdx i := by rw [← en]; exact erase_at nd hi
        split at e
        · rename_i c1; rw [if_pos c1, ← er]; exact (Prod.mk.inj e).2
        · rename_i c1; rw [if_neg c1]; exact (Prod.mk.inj e).2
      rw [same]
      have := dropEnds_ok s hb
      have de : dropEnds b.arena b.start b.stop { h with lengths := l, lenToSeq := q } = (.ok (), { h with lengths := l, lenToSeq := q, startTo := h.startTo.del (b.arena, b.start), stopTo := h.stopTo.del (b.arena, b.stop) }) := by
        have h1 := (s.starts b.arena b.start b).2 ⟨hb, rfl, rfl⟩
        have h2 := (s.stops b.arena b.stop b).2 ⟨hb, rfl, rfl⟩
        simp [dropEnds, h1, h2]
      dsimp only; rw [de, bind_ok]
      obtain ⟨F1, F2, u1, u2⟩ := last_split el
      exact ⟨b, _, rfl, hb, by omega, least, ⟨F1, F2, u1, fun c hc => by have := u2 c hc; simp at this; omega⟩, rfl, t1, t2, t3, starts_erase s g hb, stops_erase s g hb⟩

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Ha
