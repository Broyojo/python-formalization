import PyLean.CoreLibs.Functools.EffC3

/-! Proofs of the statements of `EffC3.lean`. -/

namespace PyLean.CoreLibs.Functools.Eff

open PyLean PyLean.CoreLibs.Functools

section
variable {σ : Type}

/-! ### The merge -/

theorem sum_purge (seqs : List (List Cls)) :
    ((seqs.filter (fun s => !s.isEmpty)).map List.length).sum = (seqs.map List.length).sum := by
  induction seqs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filter_cons, ih]

theorem merge_fuel : ∀ (n m : Nat) (seqs : List (List Cls)), (seqs.map List.length).sum < n → n ≤ m →
    c3Merge m seqs = c3Merge n seqs := by
  intro n
  induction n with
  | zero => intro m seqs h; omega
  | succ n ih =>
    intro m seqs h hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [c3Merge]
    split
    · rfl
    · split
      · rfl
      · rename_i c hc
        have hlt : (((seqs.filter (fun s => !s.isEmpty)).map (fun s => if s.head? = some c then s.tail else s)).map
            List.length).sum < n := by
          have := step_lt hc
          omega
        rw [ih m _ hlt (by omega)]
where
  step_lt {c : Cls} {seqs : List (List Cls)} (hc : candidateOf (seqs.filter (fun s => !s.isEmpty)) = some c) :
      (((seqs.filter (fun s => !s.isEmpty)).map (fun s => if s.head? = some c then s.tail else s)).map
        List.length).sum < (seqs.map List.length).sum := by
    obtain ⟨pre, t, post, h1, _, _⟩ := (c3CandidateRule_proven _ c 0).1 hc
    have a : ((seqs.filter (fun s => !s.isEmpty)).map List.length).sum ≤ (seqs.map List.length).sum :=
      Nat.le_of_eq (sum_purge seqs)
    have b : ∀ l : List (List Cls), ((l.map (fun s => if s.head? = some c then s.tail else s)).map List.length).sum ≤
        (l.map List.length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have : (if x.head? = some c then x.tail else x).length ≤ x.length := by split <;> simp
        omega
    rw [h1] at a ⊢
    have := b pre
    have := b post
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.head?_cons, if_true, List.tail_cons,
      List.length_cons] at a ⊢
    omega

/-- The merge does not see empty lists. -/
theorem merge_purge (n : Nat) (seqs : List (List Cls)) :
    c3Merge n (seqs.filter (fun s => !s.isEmpty)) = c3Merge n seqs := by
  cases n with
  | zero => rfl
  | succ n => simp only [c3Merge, List.filter_filter, Bool.and_self]

theorem purge_map (c : Cls) (seqs : List (List Cls)) :
    ((seqs.filter (fun s => !s.isEmpty)).map (fun s => if s.head? = some c then s.tail else s)).filter (fun s => !s.isEmpty) =
      (seqs.map (fun s => if s.head? = some c then s.tail else s)).filter (fun s => !s.isEmpty) := by
  induction seqs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | nil => simpa using ih
    | cons a t => simp only [List.filter_cons, List.map_cons, List.isEmpty_cons, Bool.not_false, if_true, ih]

theorem mem_purge {s : List Cls} {seqs : List (List Cls)} :
    s ∈ seqs.filter (fun s => !s.isEmpty) ↔ s ∈ seqs ∧ s ≠ [] := by
  rw [List.mem_filter]; cases s <;> simp

theorem c3MergeBody_proven : C3MergeBody := by
  intro seqs
  let F := seqs.filter (fun s => !s.isEmpty)
  have tails : ∀ h, (∃ u ∈ seqs, h ∈ u.tail) ↔ ∃ u ∈ F, h ∈ u.tail := by
    intro h
    constructor
    · rintro ⟨u, hu, ht⟩; exact ⟨u, mem_purge.2 ⟨hu, by rintro rfl; simp at ht⟩, ht⟩
    · rintro ⟨u, hu, ht⟩; exact ⟨u, (mem_purge.1 hu).1, ht⟩
  refine ⟨fun h => ?_, fun pre c t post he hc hpre => ?_, fun hne h => ?_⟩
  · have : F = [] := List.filter_eq_nil_iff.2 fun s hs => by simp [h s hs]
    simp only [mergeAll, c3Merge]
    rw [if_pos (by rw [show seqs.filter _ = F from rfl, this]; rfl)]
  · have hF : F ≠ [] := by
      intro h0
      have : (c :: t) ∈ F := mem_purge.2 ⟨by rw [he]; simp, by simp⟩
      rw [h0] at this; simp at this
    have hcand : candidateOf F = some c := by
      have hsplit : F = pre.filter (fun s => !s.isEmpty) ++ (c :: t) :: post.filter (fun s => !s.isEmpty) := by
        simp only [F, he, List.filter_append, List.filter_cons, List.isEmpty_cons, Bool.not_false, if_true]
      have hno : ∀ u ∈ F, c ∉ u.tail := fun u hu => hc u (mem_purge.1 hu).1
      have hp : ∀ p ∈ pre.filter (fun s => !s.isEmpty), ∀ h r, p = h :: r → ∃ u ∈ F, h ∈ u.tail := by
        intro p hp h r hpe
        exact (tails h).1 (hpre h r (hpe ▸ (List.mem_filter.1 hp).1))
      unfold candidateOf
      rw [show F.findSome? _ = (pre.filter (fun s => !s.isEmpty) ++ (c :: t) :: post.filter (fun s => !s.isEmpty)).findSome? _
        from congrArg (List.findSome? _) hsplit, List.findSome?_append]
      refine (congrArg (fun o => Option.or o _) (List.findSome?_eq_none_iff.2 (fun p hpp => ?_))).trans ?_
      · cases p with
        | nil => rfl
        | cons h r =>
          obtain ⟨u, hu, ht⟩ := hp _ hpp h r rfl
          simp only []
          rw [if_pos (List.any_eq_true.2 ⟨u, hu, by simpa using ht⟩)]
      simp only [Option.none_or, List.findSome?_cons]
      rw [if_neg]
      intro ha
      obtain ⟨u, hu, ht⟩ := List.any_eq_true.1 ha
      exact hno u hu (by simpa using ht)
    have hlt := merge_fuel.step_lt (seqs := seqs) hcand
    let G := F.map (fun s => if s.head? = some c then s.tail else s)
    have hrec : c3Merge (seqs.map List.length).sum G =
        mergeAll (seqs.map (fun s => if s.head? = some c then s.tail else s)) := by
      have hG : (G.filter (fun s => !s.isEmpty)) = _ := purge_map c seqs
      rw [← merge_purge, hG, merge_purge]
      refine merge_fuel _ _ _ (Nat.lt_succ_self _) ?_
      rw [← sum_purge, ← purge_map, sum_purge]
      exact hlt
    show c3Merge ((seqs.map List.length).sum + 1) seqs = _
    simp only [c3Merge]
    rw [if_neg (by rw [show seqs.filter _ = F from rfl]; simpa using hF), show candidateOf (seqs.filter _) = some c from hcand]
    simp only [bind, Except.bind]
    rw [show c3Merge _ (List.map _ (seqs.filter _)) = _ from hrec]
    rcases mergeAll _ with _ | _ <;> rfl
  · have hF : F ≠ [] := by
      obtain ⟨s, hs, hn⟩ := hne
      intro h0
      have : s ∈ F := mem_purge.2 ⟨hs, hn⟩
      rw [h0] at this; simp at this
    have hn : candidateOf F = none := by
      rcases hc : candidateOf F with _ | c
      · rfl
      · obtain ⟨pre, t, post, h1, h2, _⟩ := (c3CandidateRule_proven F c 0).1 hc
        obtain ⟨u, hu, ht⟩ := h c t (mem_purge.1 (show (c :: t) ∈ F by rw [h1]; simp)).1
        obtain ⟨u, hu, ht⟩ := (tails c).1 ⟨u, hu, ht⟩
        exact absurd ht (h2 u hu)
    show c3Merge ((seqs.map List.length).sum + 1) seqs = _
    simp only [c3Merge]
    rw [if_neg (by rw [show seqs.filter _ = F from rfl]; simpa using hF), show candidateOf (seqs.filter _) = none from hn]

/-! ### `_c3_mro` -/

theorem filter_picked {α : Type} {p : α → EM σ Bool} {P : α → Bool → σ → σ → Prop}
    (hp : ∀ x b s s', P x b s s' → p x s = (.ok b, s')) {xs l : List α} {s s' : σ} (h : Picked P xs l s s') :
    filterE p xs s = (.ok l, s') := by
  induction h with
  | nil => rfl
  | yes h1 _ ih => simp only [filterE, bind_run, hp _ _ _ _ h1, ih, if_true, pure_run]
  | no h1 _ ih => simp only [filterE, bind_run, hp _ _ _ _ h1, ih, Bool.false_eq_true, if_false, pure_run]

theorem filter_fails {α : Type} {p : α → EM σ Bool} {P : α → Bool → σ → σ → Prop}
    (hp : ∀ x b s s', P x b s s' → p x s = (.ok b, s')) {xs l : List α} {s s1 : σ} (h : Picked P xs l s s1)
    {x : α} {post : List α} {e : PyExc} {s' : σ} (hx : p x s1 = (.error e, s')) :
    filterE p (xs ++ x :: post) s = (.error e, s') := by
  induction h with
  | nil => simp only [List.nil_append, filterE, bind_run, hx]
  | yes h1 _ ih => simp only [List.cons_append, filterE, bind_run, hp _ _ _ _ h1, ih hx]
  | no h1 _ ih => simp only [List.cons_append, filterE, bind_run, hp _ _ _ _ h1, ih hx]

theorem any_fails {α : Type} {p : α → EM σ Bool} {x : α} {post : List α} {e : PyExc} {s1 s' : σ}
    (hx : p x s1 = (.error e, s')) : ∀ (xs : List α) (s : σ), anyE p xs s = (.ok false, s1) →
    anyE p (xs ++ x :: post) s = (.error e, s')
  | [], s, h => by cases h; simp only [List.nil_append, anyE, bind_run, hx]
  | y :: ys, s, h => by
    simp only [List.cons_append, anyE, bind_run] at h ⊢
    rcases hy : p y s with ⟨e' | b, s2⟩
    · rw [hy] at h; cases h
    · rw [hy] at h
      cases b
      · exact any_fails hx ys s2 h
      · cases h

theorem introduces_ok (W : CWorld σ) (cls base : Cls) (b : Bool) (s s' : σ) (h : Introduces W cls base b s s') :
    introducesE W cls base s = (.ok b, s') := by
  rcases h with ⟨rfl, h⟩ | ⟨s1, h, h2⟩
  · simp only [introducesE, bind_run, h, Bool.false_eq_true, if_false, pure_run]
  · simp only [introducesE, bind_run, h, if_true, inGen_ok h2, pure_run, Bool.not_not]

theorem boundary_ok (W : CWorld σ) {bs : List Cls} {k : Nat} {s s' : σ} (h : Boundary W bs k s s') :
    ∀ n i, n = i + bs.length → boundaryE W n i bs.reverse s = (.ok k, s') := by
  induction h with
  | none => intro n i _; rfl
  | @here bs b s s' h1 =>
    intro n i hn
    simp only [List.length_append, List.length_singleton] at hn
    have hk : n - i = bs.length + 1 := by omega
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, boundaryE, bind_run, h1, if_true, pure_run,
      hk]
  | before h1 _ ih =>
    intro n i hn
    simp only [List.length_append, List.length_singleton] at hn
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, boundaryE, bind_run, h1,
      Bool.false_eq_true, if_false]
    exact ih n (i + 1) (by omega)

theorem boundary_err (W : CWorld σ) {bs : List Cls} {e : PyExc} {s s' : σ} (h : BoundaryFails W e bs s s') :
    ∀ n i, boundaryE W n i bs.reverse s = (.error e, s') := by
  induction h with
  | here h1 =>
    intro n i
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, boundaryE, bind_run, h1]
  | before h1 _ ih =>
    intro n i
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, boundaryE, bind_run, h1,
      Bool.false_eq_true, if_false]
    exact ih n (i + 1)

theorem erase_all : ∀ (l abcs : List Cls), abcs.Nodup →
    l.foldl List.erase abcs = abcs.filter (fun c => decide (c ∉ l))
  | [], abcs, _ => (List.filter_eq_self.2 (by simp)).symm
  | x :: l, abcs, h => by
    rw [List.foldl_cons, erase_all l _ (h.erase x), h.erase_eq_filter, List.filter_filter]
    congr 1
    funext c
    by_cases h1 : c = x <;> by_cases h2 : c ∈ l <;> simp [h1, h2]

theorem c3MroBody_proven : C3MroBody := by
  intro σ W n cls abcs s r
  have hR : r = c3MroE W (n + 1) cls abcs s := rfl
  unfold c3MroE at hR
  refine ⟨fun e s1 h => ?_, fun k s1 h => ?_⟩
  · rw [hR, bind_err (boundary_err W h _ 0)]
  rw [bind_ok (boundary_ok W h _ 0 (by omega))] at hR
  intro explicit others
  refine ⟨fun pre base post l s2 ha hp => ?_, fun picked s2 hp => ?_⟩
  · have key : ∀ e s', introducesE W cls base s2 = (.error e, s') → r = (.error e, s') := by
      intro e s' he
      rw [hR, bind_err]
      rw [ha]
      exact filter_fails (introduces_ok W cls) hp he
    refine ⟨fun e s3 h => key _ _ (by simp only [introducesE, bind_run, h]), fun s3 h bs b bs' s4 hb hany e s5 h5 => ?_⟩
    rcases h6 : W.isSub b base s4 with ⟨e' | _, s6⟩
    · rw [h6] at h5
      cases h5
      refine key _ _ ?_
      simp only [introducesE, bind_run, h, if_true, hb]
      rw [inGen_err (any_fails (p := fun b => W.isSub b base) h6 bs s3 hany)]
    · rw [h6] at h5; cases h5
  · rw [bind_ok (filter_picked (introduces_ok W cls) hp)] at hR
    refine ⟨erase_all picked abcs, ?_⟩
    refine then_run hR ?_; intro e s3 _ hR
    refine then_run hR ?_; intro a s4 _ hR
    refine then_run hR ?_; intro o s5 _ hR
    rw [hR, lift_run]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rfl

/-! ### `_compose_mro` -/

theorem related_ok (W : CWorld σ) (cls typ : Cls) (b : Bool) (s s' : σ) (h : Related W cls typ b s s') :
    relatedE W cls typ s = (.ok b, s') := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, ⟨h1, rfl⟩ | ⟨s1, h1, ⟨h2, rfl⟩ | ⟨s2, h2, h3⟩⟩⟩
  · simp only [relatedE, if_pos h, pure_run]
  · simp only [relatedE, if_neg h, bind_run, h1, Bool.not_false, if_true, pure_run]
  · simp only [relatedE, if_neg h, bind_run, h1, Bool.not_true, Bool.false_eq_true, if_false, h2, if_true, pure_run]
  · simp only [relatedE, if_neg h, bind_run, h1, Bool.not_true, Bool.false_eq_true, if_false, h2, h3]

theorem useful_ok (W : CWorld σ) (cls sub : Cls) (b : Bool) (s s' : σ) (h : Useful W cls sub b s s') :
    (if sub ∉ W.mro cls then W.isSub cls sub else pure false : EM σ Bool) s = (.ok b, s') := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, h1⟩
  · rw [if_neg (not_not_intro h)]; rfl
  · rw [if_pos h, h1]

theorem addNew_flatten : ∀ (ls : List (List Cls)) (acc : List Cls), ls.foldl addNew acc = addNew acc ls.flatten
  | [], acc => rfl
  | l :: ls, acc => by
    rw [List.foldl_cons, addNew_flatten ls, List.flatten_cons]
    simp only [addNew, List.foldl_append]

theorem sort_stable (found : List (List Cls)) (n : Nat) :
    (found.mergeSort (fun a b => decide (b.length ≤ a.length))).filter (fun l => decide (l.length = n)) =
      found.filter (fun l => decide (l.length = n)) := by
  have hp := List.mergeSort_perm found (fun a b => decide (b.length ≤ a.length))
  have hs : (found.filter (fun l => decide (l.length = n))).Sublist
      (found.mergeSort (fun a b => decide (b.length ≤ a.length))) := by
    refine List.sublist_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) ?_ List.filter_sublist
    · simp only [decide_eq_true_eq] at *; omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    · rw [List.pairwise_filter]
      refine List.pairwise_of_forall ?_
      intro a b h1 h2
      simp only [decide_eq_true_eq] at *; omega
  have h2 := hs.filter (fun l => decide (l.length = n))
  rw [List.filter_filter] at h2
  simp only [Bool.and_self] at h2
  exact (h2.eq_of_length (hp.filter _).length_eq.symm).symm

theorem sort_unique : ∀ (a b : List (List Cls)), a.Pairwise (fun a b => b.length ≤ a.length) →
    b.Pairwise (fun a b => b.length ≤ a.length) →
    (∀ n, a.filter (fun l => decide (l.length = n)) = b.filter (fun l => decide (l.length = n))) → a = b
  | [], b, _, _, h => by
    cases b with
    | nil => rfl
    | cons y ys => have := h y.length; simp at this
  | x :: xs, [], _, _, h => by have := h x.length; simp at this
  | x :: xs, y :: ys, ha, hb, h => by
    have hlen : x.length = y.length := by
      have h1 : y ∈ (x :: xs) := by
        have : y ∈ (y :: ys).filter (fun l => decide (l.length = y.length)) := by simp
        rw [← h] at this; exact (List.mem_filter.1 this).1
      have h2 : x ∈ (y :: ys) := by
        have : x ∈ (x :: xs).filter (fun l => decide (l.length = x.length)) := by simp
        rw [h] at this; exact (List.mem_filter.1 this).1
      have h3 : y.length ≤ x.length := by
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact Nat.le_refl _
        · exact List.rel_of_pairwise_cons ha h1
      have h4 : x.length ≤ y.length := by
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact Nat.le_refl _
        · exact List.rel_of_pairwise_cons hb h2
      omega
    have hxy : x = y := by
      have := h x.length
      simp only [List.filter_cons, decide_true, if_true, hlen] at this
      exact (List.cons.inj this).1
    subst hxy
    rw [sort_unique xs ys ha.of_cons hb.of_cons]
    intro n
    have := h n
    simp only [List.filter_cons] at this
    split at this
    · exact (List.cons.inj this).2
    · exact this

theorem added_ok (W : CWorld σ) (cls : Cls) (sel : List Cls) (typ : Cls) (acc acc' : List Cls) (s s' : σ)
    (h : Added W cls sel typ acc acc' s s') :
    ∃ found, foundE W cls sel typ s = (.ok found, s') ∧ extendMro acc typ found = acc' := by
  obtain ⟨subs, s1, useful, h1, h2, h3, h4⟩ := h
  have hf : useful.map (fun sub => (W.mro sub).filter (fun s => sel.contains s)) =
      useful.map (fun sub => (W.mro sub).filter (fun x => decide (x ∈ sel))) := by
    simp only [List.contains_eq_mem]
  refine ⟨useful.map (fun sub => (W.mro sub).filter (fun s => sel.contains s)), by
    simp only [foundE, bind_run, h1, filter_picked (useful_ok W cls) h2, pure_run], ?_⟩
  rw [hf]
  by_cases h0 : useful.map (fun sub => (W.mro sub).filter (fun x => decide (x ∈ sel))) = []
  · rw [h3 h0, extendMro, h0]; rfl
  · obtain ⟨sorted, _, p2, p3, p4⟩ := h4 h0
    rw [p4, extendMro, if_neg (by simpa using h0), addNew_flatten]
    congr 2
    refine sort_unique _ _ ?_ p2 (fun n => (sort_stable _ n).trans (p3 n).symm)
    have := List.pairwise_mergeSort (le := fun a b : List Cls => decide (b.length ≤ a.length))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (useful.map (fun sub => (W.mro sub).filter (fun x => decide (x ∈ sel))))
    simpa using this

theorem grow_ok (W : CWorld σ) (cls : Cls) (sel : List Cls) {ts a b : List Cls} {s s' : σ}
    (h : AllAdded W cls sel ts a b s s') : ∀ rest, growE W cls sel a (ts ++ rest) s = growE W cls sel b rest s' := by
  induction h with
  | nil => intro rest; rfl
  | cons h1 _ ih =>
    intro rest
    obtain ⟨found, hf, he⟩ := added_ok W cls sel _ _ _ _ _ h1
    simp only [List.cons_append, growE]
    rw [bind_ok hf, he]
    exact ih rest

theorem addNew_nodup : ∀ (l acc : List Cls), acc.Nodup →
    (addNew acc l).Nodup ∧ ∀ x, x ∈ addNew acc l ↔ x ∈ acc ∨ x ∈ l
  | [], acc, h => ⟨h, fun x => by simp [addNew]⟩
  | y :: l, acc, h => by
    by_cases hy : y ∈ acc
    · have e : addNew acc (y :: l) = addNew acc l := by simp [addNew, hy]
      obtain ⟨h1, h2⟩ := addNew_nodup l acc h
      rw [e]
      refine ⟨h1, fun x => (h2 x).trans ?_⟩
      simp only [List.mem_cons]
      constructor
      · rintro (h | h) <;> simp [h]
      · rintro (h | rfl | h) <;> simp [*]
    · have e : addNew acc (y :: l) = addNew (acc ++ [y]) l := by simp [addNew, hy]
      obtain ⟨h1, h2⟩ := addNew_nodup l (acc ++ [y]) (by
        rw [List.nodup_append]
        exact ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; rintro rfl; exact hy ha⟩)
      rw [e]
      refine ⟨h1, fun x => (h2 x).trans ?_⟩
      simp [or_assoc]

theorem composeMroBody_proven : ComposeMroBody := by
  intro σ W n cls types s r
  have hR : r = composeMroE W n cls types s := rfl
  unfold composeMroE at hR
  refine ⟨fun pre typ post l s1 ht hp hn => ?_, fun rel s1 hp => ?_⟩
  · have key : ∀ e s', relatedE W cls typ s1 = (.error e, s') → r = (.error e, s') := by
      intro e s' he
      rw [hR, bind_err]
      rw [ht]
      exact filter_fails (related_ok W cls) hp he
    refine ⟨fun e s2 h => key _ _ ?_, fun s2 h => ⟨fun e s3 h2 => key _ _ ?_, fun s3 h2 e s4 h3 => key _ _ ?_⟩⟩
    · simp only [relatedE, if_neg hn, bind_run, h]
    · simp only [relatedE, if_neg hn, bind_run, h, Bool.not_true, Bool.false_eq_true, if_false, h2]
    · simp only [relatedE, if_neg hn, bind_run, h, Bool.not_true, Bool.false_eq_true, if_false, h2, h3]
  · rw [bind_ok (filter_picked (related_ok W cls) hp)] at hR
    have hsel : rel.filter (fun t => !strictBase W rel t) =
        rel.filter (fun t => decide (¬ ∃ other ∈ rel, t ≠ other ∧ t ∈ W.mro other)) := by
      congr 1
      funext t
      rw [Bool.eq_iff_iff]
      simp [strictBase]
    simp only [hsel] at hR
    intro sel
    refine ⟨fun pre typ post acc s2 hs ha => ?_, fun acc s2 ha => ?_, fun acc l h => addNew_nodup l acc h⟩
    · have key : ∀ e s', foundE W cls sel typ s2 = (.error e, s') → r = (.error e, s') := by
        intro e s' he
        rw [hR, bind_err]
        show growE W cls sel [] sel s1 = _
        have := grow_ok W cls sel ha (typ :: post)
        rw [← hs] at this
        rw [this]
        simp only [growE, bind_run, he]
      refine ⟨fun e s3 h => key _ _ (by simp only [foundE, bind_run, h]), fun subs s3 h p sub q l s4 hq hp hn e s5 h5 => key _ _ ?_⟩
      simp only [foundE, bind_run, h, hq]
      rw [filter_fails (useful_ok W cls) hp (by rw [if_pos hn]; exact h5)]
    · have := grow_ok W cls sel ha []
      rw [List.append_nil] at this
      rw [hR]
      exact bind_ok this

/-! ### Without ABCs: not the built-in linearization -/

/-- `object` 0, `J` 1, `M(J)` 2, `ABC` 3, `I(ABC)` 4, `C(M, I, J)` 5. -/
def exBases : Cls → List Cls
  | 1 => [0] | 2 => [1] | 3 => [0] | 4 => [3] | 5 => [2, 4, 1] | 0 => [] | _ => [0]

def exMro : Cls → List Cls
  | 0 => [0] | 1 => [1, 0] | 2 => [2, 1, 0] | 3 => [3, 0] | 4 => [4, 3, 0] | 5 => [5, 2, 4, 1, 3, 0] | n => [n, 0]

theorem c3MroLikeBuiltin_refuted : ¬ C3MroLikeBuiltin := by
  intro h
  have hb : ∀ c, mergeAll ([[c]] ++ (exBases c).map exMro ++ [exBases c]) = .ok (exMro c) := by
    intro c
    match c with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | n + 6 =>
      have e : (n + 6 == 0) = false := by simp
      simp [exBases, exMro, mergeAll, c3Merge, candidateOf, bind, Except.bind, pure, Except.pure]
  obtain ⟨n0, h⟩ := h exBases exMro (fun c => c == 3 || c == 4) hb 5
  have h1 := h (n0 + 5) (by omega)
  have h2 : c3MroE (quiet exBases exMro (fun c => c == 3 || c == 4)) (n0 + 5) 5 [] () = (.ok [5, 2, 1, 4, 3, 0], ()) := by rfl
  have h3 := h1.symm.trans h2
  simp [exMro] at h3

end

end PyLean.CoreLibs.Functools.Eff
