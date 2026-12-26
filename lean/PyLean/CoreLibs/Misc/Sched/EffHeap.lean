import PyLean.CoreLibs.Misc.Sched.EffSpec
import PyLean.CoreLibs.Misc.Sched.Props
import PyLean.Accel.HeapifyLocalC

/-!
What the exact outcomes of `EffSpec.lean` give when the times and priorities are numbers of any kind that compare as numbers do:
`_queue` stays a heap through `enterabs`, `cancel` and `run`, whatever the actions, the clock and the delay function do through
these methods, and `queue` lists the events in order. Two events in the queue have different sequence numbers, so no action,
argument or kwargs is ever compared, and nothing is assumed of them.
-/

namespace PyLean.CoreLibs.Misc.Sched.Eff

open PyLean PyLean.Accel
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run ite_run)

section
variable {σ τ : Type}

/-! ### A list whose events have different sequence numbers -/

structure Dist (D : Event → Prop) (l : List Event) : Prop where
  all : ∀ e ∈ l, D e
  nodup : (l.map (·.sequence)).Nodup

theorem Dist.perm {D : Event → Prop} {l l' : List Event} (h : Dist D l) (p : l'.Perm l) : Dist D l' :=
  ⟨fun e he => h.all e (p.subset he), (p.map _).nodup_iff.2 h.nodup⟩

theorem at_eq (l : List Event) (i : Nat) (h : i < l.length) : at! l i = l[i] := by
  simp [at!, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem at_mem (l : List Event) (i : Nat) (h : i < l.length) : at! l i ∈ l := by
  rw [at_eq l i h]; exact List.getElem_mem h

theorem Dist.ne {D : Event → Prop} {l : List Event} (h : Dist D l) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hij : i ≠ j) : (at! l i).sequence ≠ (at! l j).sequence := by
  rw [at_eq l i hi, at_eq l j hj]
  intro e
  have := List.pairwise_iff_getElem.1 h.nodup
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact this i j (by simpa using hi) (by simpa using hj) hlt (by simpa using e)
  · exact this j i (by simpa using hj) (by simpa using hi) hlt (by simpa using e.symm)

structure Lawful (L : Loc τ) : Prop where
  gs : ∀ l s, L.get (L.set l s) = l
  ss : ∀ l l' s, L.set l (L.set l' s) = L.set l s
  sg : ∀ s, L.set (L.get s) s = s

theorem qLoc_lawful : Lawful (qLoc (σ := σ)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
theorem evLoc_lawful : Lawful (evLoc (σ := σ)) := ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩

/-- `lt` gives `k` and does nothing else, for events of `D` with different sequence numbers. -/
def Quiet (D : Event → Prop) (k : Event → Event → Bool) (lt : Event → Event → EM τ Bool) : Prop :=
  ∀ a b s, D a → D b → a.sequence ≠ b.sequence → lt a b s = (.ok (k a b), s)

variable {L : Loc τ} {D : Event → Prop} {k : Event → Event → Bool} {lt : Event → Event → EM τ Bool}

theorem downLoop_quiet (hL : Lawful L) (hq : Quiet D k lt) (start : Nat) :
    ∀ (fuel : Nat) (l : List Event) (pos : Nat) (s : τ), pos < l.length → Dist D l →
      downLoop L lt l.length start fuel (at! l pos) pos (L.set l s) =
        (.ok (), L.set (cSiftdownLoop k (at! l pos) start fuel l pos) s) ∧
      (cSiftdownLoop k (at! l pos) start fuel l pos).Perm l
  | 0, _, _, _, _, _ => ⟨rfl, List.Perm.refl _⟩
  | fuel + 1, l, pos, s, hpos, hd => by
    simp only [downLoop, cSiftdownLoop, hL.gs, shr1]
    by_cases hgt : pos > start
    · rw [if_pos hgt, if_pos hgt]
      have hp : (pos - 1) / 2 < l.length := by omega
      have hne : pos ≠ (pos - 1) / 2 := by omega
      have hc : lt (at! l pos) (at' l ((pos - 1) / 2)) (L.set l s) = (.ok (k (at! l pos) (at! l ((pos - 1) / 2))), L.set l s) :=
        hq _ _ _ (hd.all _ (at_mem l pos hpos)) (hd.all _ (at_mem l _ hp)) (hd.ne hpos hp hne)
      simp only [hc, hL.gs]
      rw [if_neg (by simp)]
      by_cases hk : k (at! l pos) (at! l ((pos - 1) / 2)) = true
      · rw [if_pos hk, if_pos hk, hL.ss]
        have hperm := sw_perm l ((pos - 1) / 2) pos hp hpos
        have hlen := sw_length l ((pos - 1) / 2) pos
        have hat : at! (sw l ((pos - 1) / 2) pos) ((pos - 1) / 2) = at! l pos := by
          rw [at!_sw l _ _ _ hp hpos, if_neg (Ne.symm hne), if_pos rfl]
        have ih := downLoop_quiet hL hq start fuel (sw l ((pos - 1) / 2) pos) ((pos - 1) / 2) s (by omega) (hd.perm hperm)
        rw [hat, hlen] at ih
        exact ⟨ih.1, ih.2.trans hperm⟩
      · rw [if_neg hk, if_neg hk]; exact ⟨rfl, List.Perm.refl _⟩
    · rw [if_neg hgt, if_neg hgt]; exact ⟨rfl, List.Perm.refl _⟩

theorem siftdown_quiet (hL : Lawful L) (hq : Quiet D k lt) (l : List Event) (start pos : Nat) (s : τ) (hpos : pos < l.length)
    (hd : Dist D l) :
    siftdownE L lt start pos (L.set l s) = (.ok (), L.set (pySiftdown k l start pos) s) ∧ (pySiftdown k l start pos).Perm l := by
  have h := downLoop_quiet hL hq start pos l pos s hpos hd
  have e := cSiftdown_eq k l start pos hpos
  simp only [cSiftdown, if_neg (Nat.not_le.2 hpos), Except.ok.injEq] at e
  rw [e] at h
  refine ⟨?_, h.2⟩
  simp only [siftdownE, hL.gs]
  rw [if_neg (by omega)]
  exact h.1

theorem upLoop_quiet (hL : Lawful L) (hq : Quiet D k lt) :
    ∀ (fuel : Nat) (l : List Event) (pos : Nat) (s : τ), pos < l.length → Dist D l →
      let r := cSiftupLoop k l.length (l.length >>> 1) fuel l pos
      upLoop L lt l.length fuel pos (L.set l s) = (.ok r.2, L.set r.1 s) ∧ r.1.Perm l ∧ r.2 < l.length
  | 0, _, _, _, hpos, _ => ⟨rfl, List.Perm.refl _, hpos⟩
  | fuel + 1, l, pos, s, hpos, hd => by
    simp only [upLoop, cSiftupLoop, hL.gs, shr1]
    by_cases hlt : pos < l.length / 2
    · rw [if_pos hlt, if_pos hlt]
      have go : ∀ c, c < l.length →
          let r := cSiftupLoop k l.length (l.length / 2) fuel (sw l c pos) c
          upLoop L lt l.length fuel c (L.set (sw l c pos) s) = (.ok r.2, L.set r.1 s) ∧ r.1.Perm l ∧ r.2 < l.length := by
        intro c hc
        have hperm := sw_perm l c pos hc hpos
        have hlen := sw_length l c pos
        have ih := upLoop_quiet hL hq fuel (sw l c pos) c s (by omega) (hd.perm hperm)
        rw [hlen, shr1] at ih
        exact ⟨ih.1, ih.2.1.trans hperm, ih.2.2⟩
      by_cases h2 : 2 * pos + 1 + 1 < l.length
      · rw [if_pos h2, if_pos h2]
        have hc : lt (at' l (2 * pos + 1)) (at' l (2 * pos + 1 + 1)) (L.set l s) =
            (.ok (k (at! l (2 * pos + 1)) (at! l (2 * pos + 1 + 1))), L.set l s) :=
          hq _ _ _ (hd.all _ (at_mem l _ (by omega))) (hd.all _ (at_mem l _ h2)) (hd.ne (by omega) h2 (by omega))
        simp only [hc, hL.gs, hL.ss]
        rw [if_neg (by simp)]
        exact go _ (by split <;> omega)
      · rw [if_neg h2, if_neg h2, hL.ss]
        exact go _ (by omega)
    · rw [if_neg hlt, if_neg hlt]; exact ⟨rfl, List.Perm.refl _, hpos⟩

theorem siftup_quiet (hL : Lawful L) (hq : Quiet D k lt) (l : List Event) (pos : Nat) (s : τ) (hpos : pos < l.length)
    (hd : Dist D l) :
    siftupE L lt pos (L.set l s) = (.ok (), L.set (pySiftup k l pos) s) ∧ (pySiftup k l pos).Perm l := by
  have h := upLoop_quiet hL hq l.length l pos s hpos hd
  have e := cSiftup_eq k l pos hpos
  simp only [cSiftup, if_neg (Nat.not_le.2 hpos)] at e
  revert h e
  generalize cSiftupLoop k l.length (l.length >>> 1) l.length l pos = r
  obtain ⟨arr, p⟩ := r
  rintro ⟨h1, h2, h3⟩ e
  have hp : p < arr.length := by rw [h2.length_eq]; exact h3
  have hs := siftdown_quiet hL hq arr pos p s hp (hd.perm h2)
  rw [cSiftdown_eq k arr pos p hp, Except.ok.injEq] at e
  rw [e] at hs
  refine ⟨?_, hs.2.trans h2⟩
  simp only [siftupE, hL.gs]
  rw [if_neg (by omega), h1]
  exact hs.1

theorem push_quiet (hL : Lawful L) (hq : Quiet D k lt) (l : List Event) (e : Event) (s : τ) (hd : Dist D (l ++ [e])) :
    heappushE L lt e (L.set l s) = (.ok (), L.set (pyHeappush k l e) s) := by
  simp only [heappushE, hL.gs, hL.ss]
  exact (siftdown_quiet hL hq (l ++ [e]) 0 _ s (by simp) hd).1

theorem pop_quiet (hw : StrictWeak k) (hL : Lawful L) (hq : Quiet D k lt) (l : List Event) (e : Event) (s : τ) (hh : IsHeap k (e :: l))
    (hd : Dist D (e :: l)) :
    ∃ l', heappopE L lt (L.set (e :: l) s) = (.ok e, L.set l' s) ∧ IsHeap k l' ∧ l'.Perm l ∧ ∀ a ∈ l, k a e = false := by
  obtain ⟨v, h', h1, h2, h3, h4⟩ := pyHeappop_correct hw _ hh (List.cons_ne_nil _ _)
  rcases List.eq_nil_or_concat l with rfl | ⟨m, last, rfl⟩
  · simp [pyHeappop] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨[], by simp [heappopE, hL.gs, hL.ss, at'], h2, List.Perm.refl _, by simp⟩
  · have e1 : (e :: (m ++ [last])).getLast? = some last := by
      rw [← List.cons_append, List.getLast?_concat]
    have e2 : (e :: (m ++ [last])).dropLast = e :: m := by
      rw [← List.cons_append, List.dropLast_concat]
    rw [List.concat_eq_append] at h1 h3 h4 hd ⊢
    simp only [pyHeappop, e1, e2] at h1
    rw [if_pos (List.cons_ne_nil _ _)] at h1
    simp only [Except.ok.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    have hd' : Dist D (last :: m) := by
      have hsub : (last :: m).Sublist (last :: m) := List.Sublist.refl _
      have hp : (e :: (m ++ [last])).Perm (e :: last :: m) := List.Perm.cons _ List.perm_append_comm
      have := hd.perm hp.symm
      exact ⟨fun a ha => this.all a (List.mem_cons_of_mem _ ha), (List.nodup_cons.1 (by simpa using this.nodup)).2⟩
    have hs := siftup_quiet hL hq (last :: m) 0 s (by simp) hd'
    refine ⟨pySiftup k (last :: m) 0, ?_, h2, ?_, fun a ha => h4 a (List.mem_cons_of_mem _ ha)⟩
    · have p := pop_is L lt (L.set (e :: (m ++ [last])) s)
      obtain ⟨q, q1, q2⟩ := p.2.2 e m last (by rw [hL.gs]; rfl)
      rw [hL.ss] at q1
      have hq1 : heappopE L lt (L.set (e :: (m ++ [last])) s) =
          match siftupE L lt 0 (L.set (last :: m) s) with
          | (.error e, s) => (.error e, s)
          | (.ok _, s) => (.ok e, s) := by
        have g1 : at' (e :: (m ++ [last])) ((e :: (m ++ [last])).length - 1) = last := by
          simp [at', List.getD_eq_getElem?_getD]
        have g2 : (e :: (m ++ [last])).take ((e :: (m ++ [last])).length - 1) = e :: m := by simp
        simp only [heappopE, hL.gs, hL.ss, g1, g2]
        rw [if_neg (by simp), if_neg (by simp)]
        rfl
      rw [hq1, hs.1]
    · exact hs.2.trans (List.perm_append_singleton last m).symm

theorem siftups_quiet (hL : Lawful L) (hq : Quiet D k lt) : ∀ (is : List Nat) (l : List Event) (s : τ),
    (∀ i ∈ is, i < l.length) → Dist D l →
      siftupsE L lt is (L.set l s) = (.ok (), L.set (is.foldl (fun h i => pySiftup k h i) l) s)
  | [], _, _, _, _ => rfl
  | i :: is, l, s, hi, hd => by
    have h := siftup_quiet hL hq l i s (hi i (by simp)) hd
    simp only [siftupsE, bind_run, h.1, List.foldl_cons]
    exact siftups_quiet hL hq is _ s (fun j hj => by rw [h.2.length_eq]; exact hi j (by simp [hj])) (hd.perm h.2)

theorem heapifyOrder_ok (n : Nat) (hn : 0 < n / 2) :
    HValid (n / 2) (fun _ => False) (heapifyOrder n) ∧ ∀ j, j ∈ heapifyOrder n ↔ j < n / 2 := by
  by_cases h : n ≤ 2500
  · have e : heapifyOrder n = (List.range (n / 2)).reverse := by
      simp only [heapifyOrder, if_pos h]
      apply List.ext_getElem (by simp [downFrom])
      intro i h1 h2
      simp only [downFrom, List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
    rw [e]
    exact ⟨hvalid_py _ _ (Nat.le_refl _) _ (by intro j; simp <;> omega), fun j => by simp⟩
  · obtain ⟨R, hR, b1, b2⟩ := keepTopBit_spec (n / 2 + 1) (by omega)
    cases R with
    | zero => simp at b2; omega
    | succ q =>
      have hP : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
      have hP2 : 2 ^ (q + 1 + 1) = 4 * 2 ^ q := by rw [Nat.pow_succ, hP]; omega
      have := c_order (n / 2) q (by omega) (by omega)
      have e : heapifyOrder n = (downFrom (n / 2 / 2) (2 * 2 ^ q - 1)).flatMap (fun i => climbSeq (i + 1) i) ++
          (downFrom (2 * 2 ^ q - 1) (n / 2)).flatMap (fun i => climbSeq (i + 1) i) := by
        simp only [heapifyOrder, if_neg h, hR, hP, List.flatMap_append]
      rw [e]; exact this

theorem heapify_quiet (hL : Lawful L) (hq : Quiet D k lt) (l : List Event) (s : τ) (hd : Dist D l) :
    heapifyE L lt (L.set l s) = (.ok (), L.set (pyHeapify k l) s) := by
  simp only [heapifyE, hL.gs]
  by_cases hn : 0 < l.length / 2
  · obtain ⟨v, c⟩ := heapifyOrder_ok l.length hn
    rw [siftups_quiet hL hq _ l s (fun i hi => by have := (c i).1 hi; omega) hd]
    rw [foldl_eq_hcanon k l.length l rfl hn _ v c]
    unfold pyHeapify
    rw [foldl_eq_hcanon k l.length l rfl hn _ (hvalid_py _ _ (Nat.le_refl _) _ (by intro j; simp <;> omega)) (fun j => by simp)]
  · have h0 : l.length / 2 = 0 := by omega
    have e : heapifyOrder l.length = [] := by
      simp only [heapifyOrder, h0]; rw [if_pos (by omega)]; rfl
    rw [e]; simp only [pyHeapify, h0]; rfl

/-! ### Times and priorities that are numbers -/

/-- The times and priorities `N` are numbers: `==` and `<` between them give an object that is true exactly when their values
are equal or in the order `ltK`, a strict total one, and do nothing else. One value can be several objects, as `1` and `1.0`. A
NaN is not in `N`. -/
structure Numbers (W : World σ) (N : Ref → Prop) {κ : Type} [DecidableEq κ] (val : Ref → κ) (ltK : κ → κ → Bool) : Prop where
  order : StrictTotal ltK
  eq : ∀ a b s, N a → N b → (do let r ← W.cmp .eq a b; W.truth r : EM (St σ) Bool) s = (.ok (decide (val a = val b)), s)
  lt : ∀ a b s, N a → N b → (do let r ← W.cmp .lt a b; W.truth r : EM (St σ) Bool) s = (.ok (ltK (val a) (val b)), s)

variable {κ : Type} [DecidableEq κ]

/-- The order of the events: by time, then priority, then sequence number. -/
def before (val : Ref → κ) (ltK : κ → κ → Bool) (a b : Event) : Bool :=
  lex ltK (lex ltK natLt) (val a.time, val a.priority, a.sequence) (val b.time, val b.priority, b.sequence)

theorem before_weak {val : Ref → κ} {ltK : κ → κ → Bool} (h : StrictTotal ltK) : StrictWeak (before val ltK) := by
  have ht := (h.lex (h.lex strictTotal_nat)).strictWeak
  exact ⟨fun a => ht.irrefl _, fun a b c => ht.trans _ _ _, fun a b c => ht.negTrans _ _ _⟩

/-- The time and the priority of the event are numbers. -/
def Numeric (N : Ref → Prop) (e : Event) : Prop := N e.time ∧ N e.priority

theorem itemEq_num {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (a b : Ref)
    (s : St σ) (ha : N a) (hb : N b) : itemEq W (.obj a) (.obj b) s = (.ok (decide (val a = val b)), s) := by
  by_cases hab : a = b
  · subst hab; simp [itemEq, pure_run]
  · simp only [itemEq, if_neg hab]; exact h.eq a b s ha hb

theorem eventLt_quiet {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) :
    Quiet (Numeric N) (before val ltK) (eventLt W) := by
  intro a b s ha hb hne
  simp only [eventLt, Event.items, itemsLt, bind_run, itemEq_num h _ _ s ha.1 hb.1, before, lex]
  by_cases h1 : val a.time = val b.time
  · simp only [h1, decide_true, if_true, bind_run, itemEq_num h _ _ s ha.2 hb.2]
    by_cases h2 : val a.priority = val b.priority
    · simp only [h2, decide_true, if_true, bind_run]
      simp [itemEq, itemLt, pure_run, bind_run, hne, natLt]
    · simp only [h2, decide_false, if_false, Bool.false_eq_true]
      exact h.lt _ _ s ha.2 hb.2
  · simp only [h1, decide_false, if_false, Bool.false_eq_true]
    exact h.lt _ _ s ha.1 hb.1

theorem itemsEq_num {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (a b : Event)
    (s : St σ) (ha : Numeric N a) (hb : Numeric N b) (hne : a.sequence ≠ b.sequence) :
    itemsEq W a.items b.items s = (.ok false, s) := by
  simp only [Event.items, itemsEq, bind_run, itemEq_num h _ _ s ha.1 hb.1]
  by_cases h1 : val a.time = val b.time
  · simp only [h1, decide_true, if_true, bind_run, itemEq_num h _ _ s ha.2 hb.2]
    by_cases h2 : val a.priority = val b.priority
    · simp only [h2, decide_true, if_true, bind_run]
      simp [itemEq, pure_run, hne]
    · simp [h2, pure_run]
  · simp [h1, pure_run]

/-- What holds of a scheduler between calls: the events have numbers as times and priorities and different sequence numbers
that were given out, and the queue is a heap. -/
structure Good (N : Ref → Prop) (val : Ref → κ) (ltK : κ → κ → Bool) (S : Attrs) : Prop where
  num : ∀ e ∈ S.queue, Numeric N e
  nodup : (S.queue.map (·.sequence)).Nodup
  used : ∀ e ∈ S.queue, e.sequence < S.seq
  heap : IsHeap (before val ltK) S.queue

theorem Good.dist {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} {S : Attrs} (h : Good N val ltK S) :
    Dist (Numeric N) S.queue := ⟨h.num, h.nodup⟩

theorem init_good {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (t d : Ref) : Good N val ltK ⟨[], 0, t, d⟩ :=
  ⟨by simp, by simp, by simp, isHeap_nil _⟩

/-- `Good` after a change of the queue to `q`, whose events were there. -/
theorem Good.of_sub {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} {S : Attrs} (h : Good N val ltK S) {q l : List Event}
    (hs : l.Sublist S.queue) (hp : q.Perm l) (hh : IsHeap (before val ltK) q) : Good N val ltK { S with queue := q } :=
  ⟨fun e he => h.num e (hs.subset (hp.subset he)), (hp.map _).nodup_iff.2 (h.nodup.sublist (hs.map _)),
    fun e he => h.used e (hs.subset (hp.subset he)), hh⟩

theorem enterabs_good {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK)
    (time priority action : Ref) (argument kwargs : Option Ref) (S : Attrs) (s : σ) (ht : N time) (hp : N priority)
    (hg : Good N val ltK S) :
    ∃ ev q s', enterabsE W time priority action argument kwargs (S, s) = (.ok ev, ({ S with queue := q, seq := S.seq + 1 }, s')) ∧
      ev.time = time ∧ ev.priority = priority ∧ ev.sequence = S.seq ∧ q.Perm (ev :: S.queue) ∧
      Good N val ltK { S with queue := q, seq := S.seq + 1 } := by
  have key : ∀ (ev : Event) (s1 : σ), ev.time = time → ev.priority = priority → ev.sequence = S.seq →
      heappushE qLoc (eventLt W) ev ({ S with seq := S.seq + 1 }, s1) =
        (.ok (), ({ S with queue := pyHeappush (before val ltK) S.queue ev, seq := S.seq + 1 }, s1)) ∧
      (pyHeappush (before val ltK) S.queue ev).Perm (ev :: S.queue) ∧
      Good N val ltK { S with queue := pyHeappush (before val ltK) S.queue ev, seq := S.seq + 1 } := by
    intro ev s1 e1 e2 e3
    have hn : Numeric N ev := ⟨e1 ▸ ht, e2 ▸ hp⟩
    have hfresh : ∀ a ∈ S.queue, a.sequence ≠ ev.sequence := fun a ha he => by
      have := hg.used a ha; omega
    have hd : Dist (Numeric N) (ev :: S.queue) :=
      ⟨by simpa using ⟨hn, hg.num⟩, by
        simp only [List.map_cons, List.nodup_cons]
        exact ⟨by simpa using fun a ha => hfresh a ha, hg.nodup⟩⟩
    have hc := pyHeappush_correct (before_weak h.order) S.queue ev hg.heap
    refine ⟨?_, hc.2, ?_, ?_, ?_, hc.1⟩
    · exact push_quiet qLoc_lawful (eventLt_quiet h) S.queue ev ({ S with seq := S.seq + 1 }, s1)
        (hd.perm (List.perm_append_singleton _ _))
    · exact fun a ha => hd.all a (hc.2.subset ha)
    · exact (hc.2.map _).nodup_iff.2 hd.nodup
    · intro a ha
      rcases List.mem_cons.1 (hc.2.subset ha) with rfl | h'
      · show a.sequence < S.seq + 1; omega
      · have := hg.used a h'; show a.sequence < S.seq + 1; omega
  cases kwargs with
  | none =>
    have := key ⟨(W.newEvent (W.newDict s).2).1, time, priority, S.seq, action, argument.getD W.emptyTuple, (W.newDict s).1⟩
      (W.newEvent (W.newDict s).2).2 rfl rfl rfl
    exact ⟨_, _, _, by simp only [enterabsE, this.1]; rfl, rfl, rfl, rfl, this.2.1, this.2.2⟩
  | some kw =>
    have := key ⟨(W.newEvent s).1, time, priority, S.seq, action, argument.getD W.emptyTuple, kw⟩ (W.newEvent s).2 rfl rfl rfl
    exact ⟨_, _, _, by simp only [enterabsE, this.1]; rfl, rfl, rfl, rfl, this.2.1, this.2.2⟩

/-- The comparisons of `remove` up to the event `x`, or to the end. -/
theorem remove_num {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (x : Event)
    (hx : Numeric N x) (S : Attrs) (s : σ) (hn : ∀ e ∈ S.queue, Numeric N e)
    (hself : ∀ a ∈ S.queue, a.sequence = x.sequence → a = x) (hid : ∀ a ∈ S.queue, a.self = x.self → a = x) :
    ∀ (fuel i : Nat), i ≤ S.queue.length → S.queue.length < fuel + i →
      (x ∈ S.queue.drop i → ∃ j, S.queue[j]? = some x ∧
        removeE W (.event x) fuel i (S, s) = (.ok (), ({ S with queue := S.queue.eraseIdx j }, s))) ∧
      (x ∉ S.queue.drop i → removeE W (.event x) fuel i (S, s) = (.error notInList, (S, s)))
  | 0, i, h1, h2 => by omega
  | fuel + 1, i, h1, h2 => by
    by_cases hi : i < S.queue.length
    · have hdrop : S.queue.drop i = S.queue[i] :: S.queue.drop (i + 1) := List.drop_eq_getElem_cons hi
      have hat : at' S.queue i = S.queue[i] := at_eq _ _ hi
      have hmem : S.queue[i] ∈ S.queue := List.getElem_mem hi
      simp only [removeE, if_pos hi, hat, argEq]
      by_cases hxi : S.queue[i] = x
      · simp only [hxi, if_true, pure_run]
        refine ⟨fun _ => ⟨i, by rw [List.getElem?_eq_getElem hi, hxi], rfl⟩, fun hno => absurd ?_ hno⟩
        rw [hdrop, hxi]; exact List.mem_cons_self
      · rw [if_neg (fun e => hxi (hid _ hmem e)),
          itemsEq_num h _ _ (S, s) (hn _ hmem) hx (fun e => hxi (hself _ hmem e))]
        have ih := remove_num h x hx S s hn hself hid fuel (i + 1) (by omega) (by omega)
        refine ⟨fun hin => ih.1 ?_, fun hno => ih.2 fun hin => hno ?_⟩
        · rw [hdrop] at hin
          exact (List.mem_cons.1 hin).resolve_left (Ne.symm hxi)
        · rw [hdrop]; exact List.mem_cons_of_mem _ hin
    · have hd : S.queue.drop i = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd]
      exact ⟨fun hin => absurd hin List.not_mem_nil, fun _ => by simp only [removeE, if_neg hi]⟩

theorem cancel_good {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (x : Event)
    (S : Attrs) (s : σ) (hg : Good N val ltK S) (hx : Numeric N x) (hseq : ∀ a ∈ S.queue, a.sequence = x.sequence → a = x)
    (hid : ∀ a ∈ S.queue, a.self = x.self → a = x) (fuel : Nat) (hf : S.queue.length < fuel) :
    (x ∈ S.queue → ∃ q, cancelE W fuel (.event x) (S, s) = (.ok (), ({ S with queue := q }, s)) ∧
      (x :: q).Perm S.queue ∧ Good N val ltK { S with queue := q }) ∧
    (x ∉ S.queue → cancelE W fuel (.event x) (S, s) = (.error notInList, (S, s))) := by
  have r := remove_num h x hx S s hg.num hseq hid fuel 0 (Nat.zero_le _) (by omega)
  rw [List.drop_zero] at r
  refine ⟨fun hin => ?_, fun hno => by simp only [cancelE, bind_run, r.2 hno]⟩
  obtain ⟨j, hj, hr⟩ := r.1 hin
  obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.1 hj
  have hsub : (S.queue.eraseIdx j).Sublist S.queue := List.eraseIdx_sublist ..
  have hc := pyHeapify_correct (before_weak (val := val) h.order) (S.queue.eraseIdx j)
  have hd : Dist (Numeric N) (S.queue.eraseIdx j) :=
    ⟨fun e he => hg.num e (hsub.subset he), hg.nodup.sublist (hsub.map _)⟩
  refine ⟨pyHeapify (before val ltK) (S.queue.eraseIdx j), ?_, ?_, hg.of_sub hsub hc.2 hc.1⟩
  · simp only [cancelE, bind_run, hr]
    exact heapify_quiet qLoc_lawful (eventLt_quiet h) (S.queue.eraseIdx j) (S, s) hd
  · refine (hc.2.cons x).trans ?_
    have e : S.queue = S.queue.take j ++ x :: S.queue.drop (j + 1) := by
      rw [← hj2, ← List.drop_eq_getElem_cons hj1, List.take_append_drop]
    have p : (S.queue.take j ++ x :: S.queue.drop (j + 1)).Perm (x :: (S.queue.take j ++ S.queue.drop (j + 1))) :=
      List.perm_middle
    rw [List.eraseIdx_eq_take_drop_succ]
    rw [← e] at p
    exact p.symm

theorem pop_good {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (S : Attrs) (s : σ)
    (hg : Good N val ltK S) (ev : Event) (rest : List Event) (he : S.queue = ev :: rest) :
    ∃ q, heappopE qLoc (eventLt W) (S, s) = (.ok ev, ({ S with queue := q }, s)) ∧ q.Perm rest ∧
      (∀ a ∈ rest, before val ltK a ev = false) ∧ Good N val ltK { S with queue := q } := by
  obtain ⟨q, h1, h2, h3, h4⟩ := pop_quiet (before_weak h.order) (qLoc_lawful (σ := σ)) (eventLt_quiet h) rest ev (S, s)
    (he ▸ hg.heap) (he ▸ hg.dist)
  refine ⟨q, ?_, h3, h4, hg.of_sub (l := rest) (by rw [he]; exact List.sublist_cons_self _ _) h3 h2⟩
  have e : qLoc.set (ev :: rest) (S, s) = (S, s) := by rw [← he]; rfl
  rw [e] at h1
  exact h1

/-- `f` leaves a good scheduler good, whatever its outcome. -/
def Keeps (N : Ref → Prop) (val : Ref → κ) (ltK : κ → κ → Bool) {α : Type} (f : EM (St σ) α) : Prop :=
  ∀ s, Good N val ltK s.1 → Good N val ltK (f s).2.1

theorem Keeps.bind {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} {α β : Type} {f : EM (St σ) α} {g : α → EM (St σ) β}
    (hf : Keeps N val ltK f) (hg : ∀ a, Keeps N val ltK (g a)) : Keeps N val ltK (f >>= g) := by
  intro s h
  have := hf s h
  rw [bind_run]
  rcases hr : f s with ⟨e | a, s'⟩ <;> rw [hr] at this
  · exact this
  · exact hg a s' this

theorem run_keeps {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK)
    (hcall : ∀ f a, Keeps N val ltK (W.call f a)) (hact : ∀ f a kw, Keeps N val ltK (W.callEx f a kw))
    (hgt : ∀ a b, Keeps N val ltK (W.cmp .gt a b)) (htruth : ∀ a, Keeps N val ltK (W.truth a))
    (hsub : ∀ a b, Keeps N val ltK (W.sub a b)) (tf df bl : Ref) : ∀ fuel, Keeps N val ltK (runLoop W tf df bl fuel)
  | 0 => fun _ hs => hs
  | fuel + 1 => by
    have ih := run_keeps h hcall hact hgt htruth hsub tf df bl fuel
    have hpop : Keeps N val ltK (heappopE qLoc (eventLt W)) := by
      rintro ⟨S, s⟩ hg
      cases hq : S.queue with
      | nil =>
        have : heappopE qLoc (eventLt W) (S, s) = (.error indexErr, (S, s)) := (pop_is qLoc (eventLt W) (S, s)).1 hq
        rw [this]; exact hg
      | cons ev rest =>
        obtain ⟨q, h1, -, -, h2⟩ := pop_good h S s hg ev rest hq
        rw [h1]; exact h2
    intro s hs
    cases hq : s.1.queue with
    | nil => simp only [runLoop, hq]; exact hs
    | cons ev rest =>
      simp only [runLoop, hq]
      refine Keeps.bind (hcall _ _) (fun now => Keeps.bind (hgt _ _) fun c => Keeps.bind (htruth _) fun late => ?_) s hs
      cases late with
      | true =>
        refine Keeps.bind (htruth _) fun b => ?_
        cases b with
        | false => exact hsub _ _
        | true => exact Keeps.bind (hsub _ _) fun d => Keeps.bind (hcall _ _) fun _ => ih
      | false =>
        exact Keeps.bind hpop fun _ => Keeps.bind (hact _ _ _) fun _ => Keeps.bind (hcall _ _) fun _ => ih

theorem pops_quiet {W : World σ} {N : Ref → Prop} {val : Ref → κ} {ltK : κ → κ → Bool} (h : Numbers W N val ltK) (s : St σ) :
    ∀ (n : Nat) (acc l : List Event), l.length = n → IsHeap (before val ltK) l → Dist (Numeric N) l →
      ∃ r, popsE W n acc (l, s) = (.ok (acc ++ r), ([], s)) ∧ r.Perm l ∧ r.Pairwise (fun a b => before val ltK b a = false)
  | 0, acc, l, hl, _, _ => by
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact ⟨[], by simp [popsE, pure_run], List.Perm.refl _, List.Pairwise.nil⟩
  | n + 1, acc, [], hl, _, _ => by simp at hl
  | n + 1, acc, ev :: rest, hl, hh, hd => by
    have hq : Quiet (Numeric N) (before val ltK) (fun a b => onSt (β := List Event) (eventLt W a b)) := by
      intro a b t ha hb hne
      simp only [onSt, eventLt_quiet h a b t.2 ha hb hne]
    obtain ⟨q, h1, h2, h3, h4⟩ := pop_quiet (before_weak h.order) (evLoc_lawful (σ := σ)) hq rest ev ([], s) hh hd
    have hd' : Dist (Numeric N) rest :=
      ⟨fun a ha => hd.all a (List.mem_cons_of_mem _ ha), (List.nodup_cons.1 (by simpa using hd.nodup)).2⟩
    obtain ⟨r, r1, r2, r3⟩ := pops_quiet h s n (acc ++ [ev]) q (by rw [h3.length_eq]; simpa using hl) h2 (hd'.perm h3)
    refine ⟨ev :: r, ?_, (r2.trans h3).cons _, List.Pairwise.cons (fun a ha => h4 a ((r2.trans h3).subset ha)) r3⟩
    have h1' : heappopE evLoc (fun a b => onSt (eventLt W a b)) (ev :: rest, s) = (.ok ev, (q, s)) := h1
    simp only [popsE, h1', r1, List.append_assoc, List.singleton_append]

/-- With numbers as times and priorities, `_queue` is a heap of events with different sequence numbers from `__init__` on:
`enterabs` succeeds, adds its event and keeps that; `cancel` of an event in the queue succeeds, takes out that event alone and
keeps that; of an event that is not there it is a `ValueError` and changes nothing; and `run` keeps that in every outcome when
the clock, the delay function, the actions and the `>`, `-` and truth tests that it calls do. The event that `run` pops is the one
it looked at when nothing changed the queue in between, and no other comes before it. -/
def HeapKept : Prop :=
  ∀ (σ : Type) (W : World σ) (N : Ref → Prop) (κ : Type) [DecidableEq κ] (val : Ref → κ) (ltK : κ → κ → Bool),
    Numbers W N val ltK →
    (∀ tf df s, Good N val ltK (initE W tf df s).2.1) ∧
    (∀ time priority action argument kwargs S s, N time → N priority → Good N val ltK S →
      ∃ ev q s', enterabsE W time priority action argument kwargs (S, s) =
          (.ok ev, ({ S with queue := q, seq := S.seq + 1 }, s')) ∧
        ev.time = time ∧ ev.priority = priority ∧ ev.sequence = S.seq ∧ q.Perm (ev :: S.queue) ∧
        Good N val ltK { S with queue := q, seq := S.seq + 1 }) ∧
    (∀ (x : Event) S s, Good N val ltK S → Numeric N x → (∀ a ∈ S.queue, a.sequence = x.sequence → a = x) →
      (∀ a ∈ S.queue, a.self = x.self → a = x) → ∀ fuel, S.queue.length < fuel →
        (x ∈ S.queue → ∃ q, cancelE W fuel (.event x) (S, s) = (.ok (), ({ S with queue := q }, s)) ∧
          (x :: q).Perm S.queue ∧ Good N val ltK { S with queue := q }) ∧
        (x ∉ S.queue → cancelE W fuel (.event x) (S, s) = (.error notInList, (S, s)))) ∧
    (∀ S s ev rest, Good N val ltK S → S.queue = ev :: rest →
      ∃ q, heappopE qLoc (eventLt W) (S, s) = (.ok ev, ({ S with queue := q }, s)) ∧ q.Perm rest ∧
        (∀ a ∈ rest, before val ltK a ev = false) ∧ Good N val ltK { S with queue := q }) ∧
    ((∀ f a, Keeps N val ltK (W.call f a)) → (∀ f a kw, Keeps N val ltK (W.callEx f a kw)) →
      (∀ a b, Keeps N val ltK (W.cmp .gt a b)) → (∀ a, Keeps N val ltK (W.truth a)) → (∀ a b, Keeps N val ltK (W.sub a b)) →
        ∀ fuel blocking, Keeps N val ltK (runE W fuel blocking))

theorem heapKept_proven : HeapKept := by
  intro σ W N κ _ val ltK h
  exact ⟨fun _ _ _ => init_good _ _, fun t p a arg kw S s ht hp hg => enterabs_good h t p a arg kw S s ht hp hg,
    fun x S s hg hx h1 h2 fuel hf => cancel_good h x S s hg hx h1 h2 fuel hf,
    fun S s ev rest hg he => pop_good h S s hg ev rest he,
    fun h1 h2 h3 h4 h5 fuel bl s hs => run_keeps h h1 h2 h3 h4 h5 _ _ bl fuel s hs⟩

/-- With numbers as times and priorities, `queue` of a scheduler in such a state gives its events, each once, in the order of time,
priority and sequence number, and changes nothing. -/
def QueueInOrder : Prop :=
  ∀ (σ : Type) (W : World σ) (N : Ref → Prop) (κ : Type) [DecidableEq κ] (val : Ref → κ) (ltK : κ → κ → Bool),
    Numbers W N val ltK → ∀ s : St σ, Good N val ltK s.1 →
      ∃ l, queueE W s = (.ok l, s) ∧ l.Perm s.1.queue ∧ l.Pairwise (fun a b => before val ltK b a = false)

theorem queueInOrder_proven : QueueInOrder := by
  intro σ W N κ _ val ltK h s hg
  obtain ⟨r, h1, h2, h3⟩ := pops_quiet h s _ [] s.1.queue rfl hg.heap hg.dist
  exact ⟨r, by simp only [queueE, h1, List.nil_append], h2, h3⟩

end

end PyLean.CoreLibs.Misc.Sched.Eff
