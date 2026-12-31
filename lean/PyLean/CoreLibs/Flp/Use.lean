import PyLean.CoreLibs.Flp.Proofs

/-! The laws leave no choice: in a world whose dicts are sound (Sound), a function that has the law gives what the mirror gives, for every argument and state. So a function that differs in one call is refused. -/

namespace PyLean.CoreLibs.Flp

variable {O S : Type} [DecidableEq O]

/-- The place that a lookup finds is one of the dict, a lookup in the dict of the extra names does not take that dict away, and no variable is a free one (Proper then asks nothing). -/
structure Sound (W : World O S) : Prop where
  place : ∀ d k s j s', W.find d k s = (.ok (some j), s') → j < d.length
  extra : ∀ d k s r s' f, (s.frames f).extra = some d → W.find d k s = (.ok r, s') → (s'.frames f).extra = some d
  free : ∀ f i, (W.kinds f).getD i 0 ≠ 128

theorem least (P : Nat → Prop) : ∀ n, P n → ∃ i, P i ∧ ∀ j, j < i → ¬P j := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ih => intro h; exact (Classical.em (∃ j, j < n ∧ P j)).elim (fun ⟨j, a, b⟩ => ih j a b) fun c => ⟨n, h, fun j a b => c ⟨j, a, b⟩⟩
theorem call_cases {α : Type} {r : Except (Exc O) α × St O S} {E : Exc O → St O S → Prop} {K : α → St O S → Prop} (h : Call r E K) : (∃ e s, r = (.error e, s) ∧ E e s) ∨ ∃ a s, r = (.ok a, s) ∧ K a s := by
  obtain ⟨r, s⟩ := r; cases r with
  | error e => exact .inl ⟨e, s, rfl, h.1 e s rfl⟩
  | ok a => exact .inr ⟨a, s, rfl, h.2 a s rfl⟩

section
variable (W : World O S) (f : O)
theorem compared_use (key : O) (h : Int) (read : Bool) (E : Exc O → St O S → Prop) (K : Nat → St O S → Prop) (M : St O S → Prop) : ∀ (l : List (O × Nat)) (s : St O S), Compared W f key read E K M (l.filter fun p => W.nameHash p.1 = h) s →
    (∃ e s', equal_ W f key h read l s = (.error e, s') ∧ E e s') ∨ (∃ i s', equal_ W f key h read l s = (.ok (some (given W f read i s')), s') ∧ K i s') ∨ ∃ s', equal_ W f key h read l s = (.ok none, s') ∧ M s' := by
  intro l; induction l with
  | nil => intro s h; exact .inr (.inr ⟨s, rfl, h⟩)
  | cons p l ih =>
    intro s H; obtain ⟨n, i⟩ := p
    by_cases c : W.nameHash n = h
    · rw [List.filter_cons_of_pos (by simpa using c)] at H
      rcases call_cases H with ⟨e, s1, q, a⟩ | ⟨b, s1, q, a, b'⟩
      · exact .inl ⟨e, s1, by simp only [equal_, c, ne_eq, not_true_eq_false, if_false, q], a⟩
      · by_cases x : b = true ∧ Fits W f read i s1
        · refine .inr (.inl ⟨i, s1, ?_, a x.1 x.2⟩)
          have hf := x.2
          simp only [equal_, c, ne_eq, not_true_eq_false, if_false, q, x.1, if_true, getval_eq, given]
          cases read with
          | true => rw [fits_t] at hf; cases q : var W f i s1 with | none => exact absurd q hf | some v => simp
          | false => rw [fits_f] at hf; simp [hf]
        · have e : equal_ W f key h read ((n, i) :: l) s = equal_ W f key h read l s1 := by
            simp only [equal_, c, ne_eq, not_true_eq_false, if_false, q, getval_eq]
            by_cases hb : b = true
            · have hf : ¬Fits W f read i s1 := fun y => x ⟨hb, y⟩
              rw [if_pos hb]
              cases read with
              | true => rw [fits_t] at hf; cases q : var W f i s1 with | none => simp | some v => simp [q] at hf
              | false => rw [fits_f] at hf; simp [hf]
            · rw [if_neg hb]
          rw [e]; exact ih s1 (b' x)
    · rw [List.filter_cons_of_neg (by simpa using c)] at H
      have e : equal_ W f key h read ((n, i) :: l) s = equal_ W f key h read l s := by simp [equal_, c]
      rw [e]; exact ih s H
theorem search_use {key : O} {read : Bool} {s : St O S} {E : Exc O → St O S → Prop} {K : Nat → St O S → Prop} {M : St O S → Prop} (H : Search W f key read s E K M) :
    (∃ e s', getkeyindex_ W f key read s = (.error e, s') ∧ E e s') ∨ (∃ i s', getkeyindex_ W f key read s = (.ok (some (given W f read i s')), s') ∧ K i s') ∨ ∃ s', getkeyindex_ W f key read s = (.ok none, s') ∧ M s' := by
  rcases call_cases H with ⟨e, s1, q, a⟩ | ⟨h, s1, q, h1, h2, h3⟩
  · exact .inl ⟨e, s1, by simp only [getkeyindex_, q], a⟩
  · by_cases x : ∃ i, Named W f key i
    · by_cases y : ∃ i, Named W f key i ∧ Fits W f read i s1
      · obtain ⟨i0, h0⟩ := y
        obtain ⟨i, ⟨a, b⟩, c⟩ := least (fun i => Named W f key i ∧ Fits W f read i s1) i0 h0
        refine .inr (.inl ⟨i, s1, ?_, h1 i a b fun j hj n t => c j hj ⟨n, t⟩⟩)
        obtain ⟨l1, l2, e, g⟩ := split_places _ _ _ a
        simp only [getkeyindex_, q]
        rw [e, same_hit W f key read s1 i l2 b l1 false fun p hp hk t => c p.2 (g p hp).1 ⟨by rw [Named, (g p hp).2, hk], t⟩]
      · have n : ∀ i, Named W f key i → ¬Fits W f read i s1 := fun i a b => y ⟨i, a, b⟩
        refine .inr (.inr ⟨s1, ?_, h2 x n⟩)
        obtain ⟨i, hi⟩ := x
        simp only [getkeyindex_, q]
        rw [same_miss W f key read s1 _ false fun p hp hk => n p.2 (by rw [Named, (mem_places _ p.1 p.2).1 hp, hk])]
        have : (W.names f).zipIdx.any (fun p => decide (p.1 = key)) = true := List.any_eq_true.2 ⟨(key, i), (mem_places ..).2 hi, by simp⟩
        rw [this]; rfl
    · have n : ∀ i, ¬Named W f key i := fun i a => x ⟨i, a⟩
      have e : getkeyindex_ W f key read s = equal_ W f key h read (W.names f).zipIdx s1 := by
        simp only [getkeyindex_, q]
        rw [same_miss W f key read s1 _ false fun p hp hk => absurd (by rw [Named, (mem_places _ p.1 p.2).1 hp, hk]) (n p.2)]
        have : (W.names f).zipIdx.any (fun p => decide (p.1 = key)) = false := by
          rw [List.any_eq_false]; intro p hp hk
          exact n p.2 (by rw [Named, (mem_places _ p.1 p.2).1 hp, of_decide_eq_true hk])
        rw [this]; rfl
      rw [e]; exact compared_use W f key h read E K M _ _ (h3 n)
variable {W f}
theorem got_use (Q : Sound W) {key : O} {s : St O S} {E : Exc O → St O S → Prop} {K : O → St O S → Prop} (H : Got W f key s E K) : (∃ e s', getitem_ W f key s = (.error e, s') ∧ E e s') ∨ ∃ v s', getitem_ W f key s = (.ok v, s') ∧ K v s' := by
  have miss : ∀ s1, getitem_ W f key s = undefined_ W key s1 → Call (W.repr key s1) E (fun t s => E (.msg "KeyError" (cs "local variable '" ++ t ++ cs "' is not defined")) s) → ∃ e s', getitem_ W f key s = (.error e, s') ∧ E e s' := fun s1 q h => by
    rcases call_cases h with ⟨e, s2, a, b⟩ | ⟨t, s2, a, b⟩
    · exact ⟨e, s2, by rw [q]; simp only [undefined_, a], b⟩
    · exact ⟨_, s2, by rw [q]; simp only [undefined_, a], b⟩
  have H0 := H
  rcases search_use W f H with ⟨e, s1, q, a⟩ | ⟨i, s1, q, a⟩ | ⟨s1, q, a, b⟩
  · exact .inl ⟨e, s1, by simp only [getitem_, q], a⟩
  · cases hv : var W f i s1 with
    | some v => exact .inr ⟨v, s1, by simp only [getitem_, q, given, if_true, hv], a v hv⟩
    | none =>
      exfalso
      rcases search_use W f (search_ok W f key true s (fun e s' => getkeyindex_ W f key true s = (.error e, s')) (fun i s' => getkeyindex_ W f key true s = (.ok (some (given W f true i s')), s') ∧ Fits W f true i s') (fun s' => getkeyindex_ W f key true s = (.ok none, s')) (fun _ _ h => h) (fun _ _ h h' => ⟨h, h'⟩) fun _ h => h) with ⟨_, _, h, _⟩ | ⟨i', s', h, _, h'⟩ | ⟨_, h, _⟩
      · rw [h] at q; simp at q
      · rw [h] at q; simp only [given, if_true, Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at q
        obtain ⟨⟨rfl, _⟩, rfl⟩ := q
        exact (fits_t ..).1 h' hv
      · rw [h] at q; simp at q
  · cases hx : (s1.frames f).extra with
    | none => exact .inl (miss s1 (by simp only [getitem_, q, hx]) (a hx))
    | some d =>
      rcases call_cases (b d hx) with ⟨e, s2, h, c⟩ | ⟨r, s2, h, c1, c2⟩
      · exact .inl ⟨e, s2, by simp only [getitem_, q, hx, h], c⟩
      · cases r with
        | none => exact .inl (miss s2 (by simp only [getitem_, q, hx, h, Option.bind_none]) (c1 rfl))
        | some j =>
          have hd := Q.extra _ _ _ _ _ f hx h
          have lt : j < d.length := Q.place _ _ _ _ _ h
          have hj := List.getElem?_eq_getElem lt
          exact .inr ⟨d[j].2, s2, by simp only [getitem_, q, hx, h, hd, hj, Option.bind_some, Option.getD_some], c2 j rfl d d[j].1 d[j].2 hd hj⟩
theorem stored_of (i : Nat) (v : O) (s : St O S) (hp : Proper W f i s) : Stored W f i v s (store_ W f i v s) := by
  have key : ∀ s', Stored W f i v s s' → Stored W f i v s (store_ W f i v s) := fun s' h => by rw [← stored_eq W f i v s s' hp h]; exact h
  cases q : slot f i s with
  | none => exact key _ ⟨by simp [q], by simp [q], fun _ => rfl, by simp [q]⟩
  | some o =>
    by_cases c : Shared W f i ∧ W.isCell o = true
    · refine key { s with cells := fun c' => if c' = o then some v else s.cells c' } ⟨fun o' h _ _ => ?_, fun h n => ?_, by simp [q], fun o' h _ n => ?_⟩ <;> rw [q] at h <;> cases h
      · rfl
      · exact absurd c n
      · exact absurd c n
    · by_cases e : o = v
      · subst e
        refine key s ⟨fun o' h a b => ?_, fun _ _ => rfl, by simp [q], fun o' h a _ => ?_⟩ <;> rw [q] at h <;> cases h
        · exact absurd ⟨a, b⟩ c
        · exact absurd rfl a
      · refine key (s.on f fun r => { r with fast := r.fast.set i (some v), saved := if W.immortal o = true then r.saved else some (r.saved.getD [] ++ [o]) }) ⟨fun o' h a b => ?_, fun h _ => ?_, by simp [q], fun o' h _ _ => ?_⟩ <;> rw [q] at h <;> cases h
        · exact absurd ⟨a, b⟩ c
        · exact absurd rfl e
        · rfl
theorem put_use (Q : Sound W) {key : O} {value : Option O} {s : St O S} {E : Exc O → St O S → Prop} {K : St O S → Prop} (H : Put W f key value s E K) : (∃ e s', setitem_ W f key value s = (.error e, s') ∧ E e s') ∨ ∃ s', setitem_ W f key value s = (.ok (), s') ∧ K s' := by
  rcases search_use W f H with ⟨e, s1, q, a⟩ | ⟨i, s1, q, a, b⟩ | ⟨s1, q, a, b⟩
  · exact .inl ⟨e, s1, by simp only [setitem_, q], a⟩
  · cases value with
    | none => exact .inl ⟨_, s1, by simp only [setitem_, q, given]; rfl, a rfl⟩
    | some v =>
      have p : Proper W f i s1 := fun h => absurd h (Q.free f i)
      exact .inr ⟨store_ W f i v s1, by simp only [setitem_, q, given], b v rfl p _ (stored_of i v s1 p)⟩
  · by_cases hn : (s1.frames f).extra = none ∧ value = none
    · exact .inl ⟨_, s1, by simp only [setitem_, q, hn, and_self, if_true], a hn.1 hn.2⟩
    · have e0 : (if (s1.frames f).extra = none then s1.on f fun r => { r with extra := some [] } else s1) = s1.on f fun r => { r with extra := some ((s1.frames f).extra.getD []) } := by
        cases hx : (s1.frames f).extra with
        | none => simp
        | some d => simp only [reduceCtorEq, if_false, Option.getD_some]; refine (on_id f s1 _ ?_).symm; rw [← hx]
      have e1 : ((s1.on f fun r => { r with extra := some ((s1.frames f).extra.getD []) }).frames f).extra = some ((s1.frames f).extra.getD []) := by rw [on_self]
      rcases call_cases (b hn) with ⟨e, s2, h, c⟩ | ⟨r, s2, h, c⟩
      · exact .inl ⟨e, s2, by simp only [setitem_, q, hn, if_false, e0, e1, Option.getD_some, h], c⟩
      · have hd := Q.extra _ _ _ _ _ f e1 h
        obtain ⟨c1, c2, c3⟩ := c _ hd
        have go : setitem_ W f key value s = match value, r with
            | none, none => (.error (.key key), s2)
            | none, some j => (.ok (), s2.on f fun g => { g with extra := g.extra.map (·.eraseIdx j) })
            | some v, r => (.ok (), s2.on f fun g => { g with extra := g.extra.map (dictPut · r key v) }) := by simp only [setitem_, q, hn, if_false, e0, e1, Option.getD_some, h]; cases value <;> cases r <;> rfl
        cases value with
        | none => cases r with
          | none => exact .inl ⟨_, s2, go, c1 rfl rfl⟩
          | some j =>
            refine .inr ⟨_, ?_, c2 rfl j rfl⟩
            rw [go]; dsimp only; congr 1; refine on_congr f s2 _ _ ?_
            rw [hd]; simp [List.eraseIdx_eq_take_drop_succ]
        | some v => cases r with
          | none =>
            refine .inr ⟨_, ?_, (c3 v rfl).1 rfl⟩
            rw [go]; dsimp only; congr 1; refine on_congr f s2 _ _ ?_
            rw [hd]; rfl
          | some j =>
            have hj := List.getElem?_eq_getElem (Q.place _ _ _ _ _ h)
            refine .inr ⟨_, ?_, (c3 v rfl).2 j rfl _ _ hj⟩
            rw [go]; dsimp only; congr 1; refine on_congr f s2 _ _ ?_
            rw [hd, Option.map_some, put_mod _ j key _ _ v hj]
theorem merging_use (Q : Sound W) {other : O} {E : Exc O → St O S → Prop} {K : St O S → Prop} : ∀ (l : List O) (s : St O S), Merging W f other E K l s → (∃ e s', mergeLoop_ W f other l s = (.error (some e), s') ∧ E e s') ∨ ∃ s', mergeLoop_ W f other l s = (.ok (), s') ∧ K s' := by
  intro l; induction l with
  | nil => intro s h; exact .inr ⟨s, rfl, h⟩
  | cons k l ih =>
    intro s H
    have step : (∃ e s', mapItem_ W other k s = (.error e, s') ∧ E e s') ∨ ∃ v s', mapItem_ W other k s = (.ok v, s') ∧ Put W f k (some v) s' E (Merging W f other E K l) := by
      cases hg : W.proxy other with
      | none => simp only [mapItem_, hg]; exact call_cases (H.2 hg)
      | some g => simp only [mapItem_, hg]; exact got_use Q (H.1 g hg)
    rcases step with ⟨e, s1, q, a⟩ | ⟨v, s1, q, a⟩
    · exact .inl ⟨e, s1, by simp only [mergeLoop_, q], a⟩
    · rcases put_use Q a with ⟨e, s2, h, b⟩ | ⟨s2, h, b⟩
      · exact .inl ⟨e, s2, by simp only [mergeLoop_, q, h], b⟩
      · have : mergeLoop_ W f other (k :: l) s = mergeLoop_ W f other l s2 := by simp only [mergeLoop_, q, h]
        rw [this]; exact ih s2 b
theorem merge_use (Q : Sound W) {other : O} {s : St O S} (h : ¬Foreign W other) {E : Exc O → St O S → Prop} {K : St O S → Prop} (H : Merge W f other s E K) : (∃ e s', merge_ W f other s = (.error (some e), s') ∧ E e s') ∨ ∃ s', merge_ W f other s = (.ok (), s') ∧ K s' := by
  have h' : ¬(W.isDict other = false ∧ W.proxy other = none) := h
  cases hg : W.proxy other with
  | some g =>
    have e : merge_ W f other s = mergeLoop_ W f other (keys_ W g s) s := by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg]
    rw [e, keys_eq]; exact merging_use Q _ s (H.1 g hg)
  | none =>
    rcases call_cases (H.2 hg) with ⟨e, s1, q, a⟩ | ⟨l, s1, q, a⟩
    · exact .inl ⟨e, s1, by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg, q], a⟩
    · have e : merge_ W f other s = mergeLoop_ W f other l s1 := by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg, q]
      rw [e]; exact merging_use Q _ s1 a
theorem filling_use (Q : Sound W) {g : O} {E : Exc O → St O S → Prop} {K : List (O × O) → St O S → Prop} : ∀ (l : List O) (d : List (O × O)) (s : St O S), Filling W g E K l d s → (∃ e s', fill_ W g l d s = (.error e, s') ∧ E e s') ∨ ∃ d' s', fill_ W g l d s = (.ok d', s') ∧ K d' s' := by
  intro l; induction l with
  | nil => intro d s h; exact .inr ⟨d, s, rfl, h⟩
  | cons k l ih =>
    intro d s H
    rcases got_use Q H with ⟨e, s1, q, a⟩ | ⟨v, s1, q, a⟩
    · exact .inl ⟨e, s1, by simp only [fill_, q], a⟩
    · rcases call_cases a with ⟨e, s2, h, b⟩ | ⟨r, s2, h, b1, b2⟩
      · exact .inl ⟨e, s2, by simp only [fill_, q, h], b⟩
      · have : fill_ W g (k :: l) d s = fill_ W g l (dictPut d r k v) s2 := by simp only [fill_, q, h]
        rw [this]; refine ih _ s2 ?_
        cases r with
        | none => exact b1 rfl
        | some j =>
          have hj := List.getElem?_eq_getElem (Q.place _ _ _ _ _ h)
          rw [put_mod d j k _ _ v hj]; exact b2 j rfl _ _ hj
theorem fill_use (Q : Sound W) {g : O} {d : List (O × O)} {s : St O S} {E : Exc O → St O S → Prop} {K : List (O × O) → St O S → Prop} (H : Fill W g d s E K) : (∃ e s', fill_ W g (keys_ W g s) d s = (.error e, s') ∧ E e s') ∨ ∃ d' s', fill_ W g (keys_ W g s) d s = (.ok d', s') ∧ K d' s' := by
  rw [keys_eq]; exact filling_use Q _ d s H
theorem updated_use (Q : Sound W) {o : O} {d : List (O × O)} {s : St O S} {E : Exc O → St O S → Prop} {K : List (O × O) → St O S → Prop} (H : Updated W o d s E K) : (∃ e s', dictUpdate_ W d o s = (.error e, s') ∧ E e s') ∨ ∃ d' s', dictUpdate_ W d o s = (.ok d', s') ∧ K d' s' := by
  cases hg : W.proxy o with
  | some g => simp only [dictUpdate_, hg]; exact fill_use Q (H.1 g hg)
  | none => simp only [dictUpdate_, hg]; exact call_cases (H.2 hg)
end

/-! ### One answer for each function -/
section
variable {F : Fns} (q : Law F) {W : World O S}
include q
theorem getval_det (f : O) (i : Nat) (s : St O S) : F.getval W f i s = getval_ W f i s := by
  have h := q.getval W f i s; have m := law.getval W f i s
  cases e : slot f i s with
  | none => rw [h.1 e]; exact (m.1 e).symm
  | some o =>
    by_cases c : Shared W f i ∧ W.isCell o = true
    · rw [(h.2 o e).1 c.1 c.2]; exact ((m.2 o e).1 c.1 c.2).symm
    · rw [(h.2 o e).2 c]; exact ((m.2 o e).2 c).symm
theorem hasval_det (f : O) (i : Nat) (s : St O S) : F.hasval W f i s = hasval_ W f i s := Bool.eq_iff_iff.2 ((q.hasval W f i s).trans (law.hasval W f i s).symm)
theorem getkeyindex_det (f key : O) (read : Bool) (s : St O S) : F.getkeyindex W f key read s = getkeyindex_ W f key read s := by
  rcases search_use W f (q.getkeyindex W f key read s) with ⟨e, s', h, a⟩ | ⟨i, s', h, a, b⟩ | ⟨s', h, a⟩ <;> rw [h]
  · exact a
  · cases read with | true => exact a rfl | false => exact b rfl
  · exact a
theorem getitem_det (Q : Sound W) (f key : O) (s : St O S) : F.getitem W f key s = getitem_ W f key s := by
  rcases got_use Q (q.getitem W f key s) with ⟨e, s', h, a⟩ | ⟨v, s', h, a⟩ <;> rw [h] <;> exact a
theorem setitem_det (Q : Sound W) (f key : O) (v : Option O) (s : St O S) : F.setitem W f key v s = setitem_ W f key v s := by
  rcases put_use Q (q.setitem W f key v s) with ⟨e, s', h, a⟩ | ⟨s', h, a⟩ <;> rw [h] <;> exact a
theorem merge_det (Q : Sound W) (f o : O) (s : St O S) : F.merge W f o s = merge_ W f o s := by
  by_cases c : Foreign W o
  · rw [(q.merge W f o s).1 c, merge_foreign W f o s c]
  · rcases merge_use Q c ((q.merge W f o s).2 c) with ⟨e, s', h, a⟩ | ⟨s', h, a⟩ <;> rw [h] <;> exact a
theorem new_det (args : List O) (n : Nat) : F.new W args n = new_ W args n := by
  have h := q.new W args n; have m := law.new W args n
  by_cases c : args.length ≠ 1
  · exact (h.1 c).trans (m.1 c).symm
  · obtain ⟨o, rfl⟩ := List.length_eq_one_iff.1 (Decidable.not_not.1 c)
    have h := h.2 o rfl; have m := m.2 o rfl
    cases i : W.isFrame o with
    | false => exact (h.1 i).trans (m.1 i).symm
    | true => cases n with
      | zero => exact (h.2.2 i rfl).trans (m.2.2 i rfl).symm
      | succ n => exact (h.2.1 i (by omega)).trans (m.2.1 i (by omega)).symm
theorem proxyNew_det (o : O) : F.proxyNew W o = proxyNew_ W o := by
  have h := q.proxyNew W o; have m := law.proxyNew W o
  cases i : W.isFrame o with
  | false => exact (h.2 i).trans (m.2 i).symm
  | true => exact (h.1 i).trans (m.1 i).symm
theorem richcompare_det (Q : Sound W) (f o : O) (op : Nat) (s : St O S) : F.richcompare W f o op s = richcompare_ W f o op s := by
  obtain ⟨h1, h2, h3⟩ := q.richcompare W f o op s
  obtain ⟨m1, _, m3⟩ := law.richcompare W f o op s
  cases p : W.proxy o with
  | some g =>
    by_cases a : op = 2
    · exact ((h1 g p).1 a).trans ((m1 g p).1 a).symm
    · by_cases b : op = 3
      · exact ((h1 g p).2.1 b).trans ((m1 g p).2.1 b).symm
      · exact ((h1 g p).2.2 a b).trans ((m1 g p).2.2 a b).symm
  | none => cases d : W.isDict o with
    | false => exact (h3 ⟨d, p⟩).trans (m3 ⟨d, p⟩).symm
    | true =>
      simp only [richcompare_, p, d, if_true]
      rcases fill_use Q (h2 p d) with ⟨e, s', h, a⟩ | ⟨v, s', h, a⟩ <;> rw [h]
      · exact a
      · rcases call_cases a with ⟨e, s2, h, a⟩ | ⟨v, s2, h, a⟩ <;> simp only [h] <;> exact a
theorem repr_det (Q : Sound W) (p f : O) (s : St O S) : F.repr W p f s = repr_ W p f s := by
  obtain ⟨h1, h2⟩ := q.repr W p f s
  by_cases c : p ∈ s.reprs
  · exact (h1 c).trans (if_pos c).symm
  · have := h2 c
    rcases fill_use Q (h2 c) with ⟨e, s', h, a⟩ | ⟨v, s', h, a⟩
    · rw [a]; simp only [repr_, c, if_false, h]
    · rcases call_cases a with ⟨e, s2, h', a⟩ | ⟨v, s2, h', a⟩ <;> rw [a] <;> simp only [repr_, c, if_false, h, h']
theorem or_det (Q : Sound W) (a b : O) (s : St O S) : F.or W a b s = or_ W a b s := by
  obtain ⟨h1, h2⟩ := q.or W a b s
  by_cases c : Foreign W b
  · exact (h1 c).trans (if_pos c).symm
  · have c' : ¬(W.isDict b = false ∧ W.proxy b = none) := c
    rcases updated_use Q (h2 c) with ⟨e, s', h, x⟩ | ⟨v, s', h, x⟩
    · rw [x]; simp only [or_, c', if_false, h]
    · rcases updated_use Q x with ⟨e, s2, h', x⟩ | ⟨v, s2, h', x⟩ <;> rw [x] <;> simp only [or_, c', if_false, h, h']
theorem inplaceOr_det (Q : Sound W) (p f o : O) (s : St O S) : F.inplaceOr W p f o s = inplaceOr_ W p f o s := by
  obtain ⟨h1, h2⟩ := q.inplaceOr W p f o s
  by_cases c : Foreign W o
  · exact (h1 c).trans (if_pos c).symm
  · have c' : ¬(W.isDict o = false ∧ W.proxy o = none) := c
    rcases merge_use Q c (h2 c) with ⟨e, s', h, x⟩ | ⟨s', h, x⟩ <;> rw [x] <;> simp only [inplaceOr_, c', if_false, h]
theorem update_det (Q : Sound W) (f o : O) (s : St O S) : F.update W f o s = update_ W f o s := by
  obtain ⟨h1, h2⟩ := q.update W f o s
  by_cases c : Foreign W o
  · exact (h1 c).trans ((law.update W f o s).1 c).symm
  · rcases merge_use Q c (h2 c) with ⟨e, s', h, x⟩ | ⟨s', h, x⟩ <;> rw [x] <;> simp only [update_, h] <;> rfl
theorem contains_det (f key : O) (s : St O S) : F.contains W f key s = contains_ W f key s := by
  rcases search_use W f (q.contains W f key s) with ⟨e, s', h, a⟩ | ⟨i, s', h, a⟩ | ⟨s', h, a, b⟩
  · rw [a]; simp only [contains_, h]
  · rw [a]; simp only [contains_, h]
  · cases x : (s'.frames f).extra with
    | none => rw [a x]; simp only [contains_, h, x]
    | some d => rcases call_cases (b d x) with ⟨e, s2, h', c⟩ | ⟨r, s2, h', c⟩ <;> rw [c] <;> simp only [contains_, h, x, h']; cases r <;> simp
theorem containsMethod_det (f key : O) (s : St O S) : F.containsMethod W f key s = containsMethod_ W f key s := by
  rcases search_use W f (q.containsMethod W f key s) with ⟨e, s', h, a⟩ | ⟨i, s', h, a⟩ | ⟨s', h, a, b⟩
  · rw [a]; simp only [containsMethod_, contains_, h]
  · rw [a]; simp only [containsMethod_, contains_, h]
  · cases x : (s'.frames f).extra with
    | none => rw [a x]; simp only [containsMethod_, contains_, h, x]
    | some d => rcases call_cases (b d x) with ⟨e, s2, h', c⟩ | ⟨r, s2, h', c⟩ <;> rw [c] <;> simp only [containsMethod_, contains_, h, x, h']; cases r <;> simp
omit q in
theorem default_use (Q : Sound W) {f key : O} {s : St O S} {y : Res O S} {D : St O S → Prop} (H : Default W f key s y D) :
    (∃ e s', getitem_ W f key s = (.error e, s') ∧ ((isKeyError_ W e = true ∧ D s') ∨ (isKeyError_ W e = false ∧ y = (.error e, s')))) ∨ ∃ v s', getitem_ W f key s = (.ok v, s') ∧ y = (.ok (.obj v), s') := by
  rcases got_use Q H with ⟨e, s', h, a, b⟩ | h
  · refine .inl ⟨e, s', h, ?_⟩
    cases k : isKeyError_ W e with
    | true => exact .inl ⟨rfl, a ((isKey W e).1 k)⟩
    | false => exact .inr ⟨rfl, b fun x => by have := (isKey W e).2 x; rw [k] at this; cases this⟩
  · exact .inr h
theorem get_det (Q : Sound W) (f : O) (args : List O) (s : St O S) : F.get W f args s = get_ W f args s := by
  obtain ⟨h1, h2, h3⟩ := q.get W f args s
  match args with
  | [] => exact (h1 (by simp)).trans ((law.get W f [] s).1 (by simp)).symm
  | [key] => rcases default_use Q (h2 key rfl) with ⟨e, s', h, ⟨k, a⟩ | ⟨k, a⟩⟩ | ⟨v, s', h, a⟩ <;> rw [a] <;> simp [get_, h, *]
  | [key, v] => rcases default_use Q (h3 key v rfl) with ⟨e, s', h, ⟨k, a⟩ | ⟨k, a⟩⟩ | ⟨v, s', h, a⟩ <;> rw [a] <;> simp [get_, h, *]
  | a :: b :: c :: l => exact (h1 (by simp)).trans ((law.get W f (a :: b :: c :: l) s).1 (by simp)).symm
theorem setdefault_det (Q : Sound W) (f : O) (args : List O) (s : St O S) : F.setdefault W f args s = setdefault_ W f args s := by
  obtain ⟨h1, h2, h3⟩ := q.setdefault W f args s
  match args with
  | [] => exact (h1 (by simp)).trans ((law.setdefault W f [] s).1 (by simp)).symm
  | [key] =>
    rcases default_use Q (h2 key rfl) with ⟨e, s', h, ⟨k, a⟩ | ⟨k, a⟩⟩ | ⟨v, s', h, a⟩
    · rcases put_use Q a with ⟨e, s2, h', a⟩ | ⟨s2, h', a⟩ <;> rw [a] <;> simp [setdefault_, h, k, h']
    · rw [a]; simp [setdefault_, h, k]
    · rw [a]; simp [setdefault_, h]
  | [key, v] =>
    rcases default_use Q (h3 key v rfl) with ⟨e, s', h, ⟨k, a⟩ | ⟨k, a⟩⟩ | ⟨v, s', h, a⟩
    · rcases put_use Q a with ⟨e, s2, h', a⟩ | ⟨s2, h', a⟩ <;> rw [a] <;> simp [setdefault_, h, k, h']
    · rw [a]; simp [setdefault_, h, k]
    · rw [a]; simp [setdefault_, h]
  | a :: b :: c :: l => exact (h1 (by simp)).trans ((law.setdefault W f (a :: b :: c :: l) s).1 (by simp)).symm
omit q in
theorem popped_det (Q : Sound W) {f key : O} {default : Option O} {s : St O S} {y y' : Res O S} (H : Popped W f key default s y) (H' : Popped W f key default s y') : y = y' := by
  have miss : ∀ {s1 : St O S}, ((∀ v, default = some v → y = (.ok (.obj v), s1)) ∧ (default = none → y = (.error (.key key), s1))) → ((∀ v, default = some v → y' = (.ok (.obj v), s1)) ∧ (default = none → y' = (.error (.key key), s1))) → y = y' := fun a b => by
    cases h : default with
    | none => rw [a.2 h, b.2 h]
    | some v => rw [a.1 v h, b.1 v h]
  rcases search_use W f H with ⟨e, s1, h, a⟩ | ⟨i, s1, h, a⟩ | ⟨s1, h, a, a0, b⟩ <;> rcases search_use W f H' with ⟨e', s1', h', a'⟩ | ⟨i', s1', h', a'⟩ | ⟨s1', h', a', a0', b'⟩ <;> rw [h] at h' <;> simp only [Prod.mk.injEq, Except.error.injEq, Except.ok.injEq, Option.some.injEq, reduceCtorEq, false_and] at h'
  · obtain ⟨rfl, rfl⟩ := h'; rw [a, a']
  · obtain ⟨_, rfl⟩ := h'; rw [a, a']
  · obtain ⟨_, rfl⟩ := h'
    cases x : (s1.frames f).extra with
    | none => exact miss (a x) (a' x)
    | some d =>
      by_cases n : d = []
      · subst n; exact miss (a0 x) (a0' x)
      rcases call_cases (b d n x) with ⟨e, s2, h, c⟩ | ⟨r, s2, h, c, c1⟩ <;> rcases call_cases (b' d n x) with ⟨e', s2', h', c'⟩ | ⟨r', s2', h', c', c1'⟩ <;> rw [h] at h' <;> simp only [Prod.mk.injEq, Except.error.injEq, Except.ok.injEq, reduceCtorEq, false_and] at h'
      · obtain ⟨rfl, rfl⟩ := h'; rw [c, c']
      · obtain ⟨rfl, rfl⟩ := h'
        cases r with
        | none => exact miss (c rfl) (c' rfl)
        | some j =>
          have hd := Q.extra _ _ _ _ _ f x h
          have hj := List.getElem?_eq_getElem (Q.place _ _ _ _ _ h)
          rw [c1 j rfl d _ _ hd hj, c1' j rfl d _ _ hd hj]
theorem pop_det (Q : Sound W) (f : O) (args : List O) (s : St O S) : F.pop W f args s = pop_ W f args s := by
  obtain ⟨h1, h2, h3, h4⟩ := q.pop W f args s
  obtain ⟨m1, m2, m3, m4⟩ := law.pop W f args s
  match args with
  | [] => exact (h1 rfl).trans (m1 rfl).symm
  | [key] => exact popped_det Q (h3 key rfl) (m3 key rfl)
  | [key, v] => exact popped_det Q (h4 key v rfl) (m4 key v rfl)
  | a :: b :: c :: l => exact (h2 (by simp)).trans (m2 (by simp)).symm
theorem copy_det (Q : Sound W) (f : O) (s : St O S) : F.copy W f s = copy_ W f s := by
  rcases fill_use Q (q.copy W f s) with ⟨e, s', h, a⟩ | ⟨v, s', h, a⟩ <;> rw [a] <;> simp only [copy_, h]
end
end PyLean.CoreLibs.Flp
