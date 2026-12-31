import PyLean.CoreLibs.Flp.Laws

/-! The laws hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Flp

variable {O S : Type} [DecidableEq O]

theorem call_ok {α : Type} (r : Except (Exc O) α × St O S) (E : Exc O → St O S → Prop) (K : α → St O S → Prop) (h1 : ∀ e s, r = (.error e, s) → E e s) (h2 : ∀ a s, r = (.ok a, s) → K a s) : Call r E K := ⟨h1, h2⟩
theorem and_pow (n k : Nat) : (n &&& 2 ^ k ≠ 0) ↔ n.testBit k = true := by
  have : n &&& 2 ^ k = if n.testBit k = true then 2 ^ k else 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : k = i
    · subst h; cases n.testBit k <;> simp [Nat.testBit_two_pow]
    · cases n.testBit k <;> simp [h, Nat.testBit_two_pow]
  rw [this]; have := Nat.two_pow_pos k
  cases n.testBit k <;> simp
theorem bit4 (n : Nat) : (n &&& 0x10 = 0) ↔ ¬n.testBit 4 = true := by have := and_pow n 4; rw [← this]; simp
theorem bit6 (n : Nat) : (n &&& 0x40 ≠ 0) ↔ n.testBit 6 = true := and_pow n 6

section
variable (W : World O S) (f : O)
theorem getval_eq (i : Nat) (s : St O S) : getval_ W f i s = var W f i s := by
  unfold getval_ var slot
  cases (s.frames f).fast.getD i none with
  | none => rfl
  | some v => 
    simp only [kind_, bit6, Option.bind_some, Shared]
    by_cases c : ((W.kinds f).getD i 0 = 128 ∨ ((W.kinds f).getD i 0).testBit 6 = true) ∧ W.isCell v = true
    · exact (if_pos c).trans (if_pos c).symm
    · exact (if_neg c).trans (if_neg c).symm
theorem hasval_eq (i : Nat) (s : St O S) : hasval_ W f i s = (var W f i s).isSome := by
  unfold hasval_; rw [getval_eq]; cases var W f i s <;> rfl

/-- What getkeyindex() gives for the place i -/
def given (read : Bool) (i : Nat) (s : St O S) : Nat × Option O := (i, if read = true then var W f i s else none)
theorem fits_t (i : Nat) (s : St O S) : Fits W f true i s ↔ var W f i s ≠ none := by simp [Fits]
theorem fits_f (i : Nat) (s : St O S) : Fits W f false i s ↔ kind_ W f i &&& 0x10 = 0 := by rw [bit4]; simp [Fits, Hidden, kind_]

theorem same_hit (key : O) (read : Bool) (s : St O S) (i : Nat) (l2 : List (O × Nat)) (h : Fits W f read i s) : ∀ (l1 : List (O × Nat)) (b : Bool), (∀ p ∈ l1, p.1 = key → ¬Fits W f read p.2 s) →
    same_ W f key read s (l1 ++ (key, i) :: l2) b = (true, some (given W f read i s)) := by
  intro l1; induction l1 with
  | nil =>
    intro b _
    simp only [List.nil_append, same_, if_true, getval_eq, given]
    cases read with
    | true =>
      rw [fits_t] at h
      cases q : var W f i s with
      | none => exact absurd q h
      | some v => simp
    | false => rw [fits_f] at h; simp [h]
  | cons p l1 ih =>
    intro b hp
    obtain ⟨n, j⟩ := p
    have ih := fun b => ih b fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    simp only [List.cons_append, same_, getval_eq]
    by_cases c : n = key
    · have hj := hp (n, j) (List.mem_cons_self ..) c
      rw [if_pos c]
      cases read with
      | true =>
        rw [fits_t] at hj
        cases q : var W f j s with
        | none => simp [ih]
        | some v => simp [q] at hj
      | false => rw [fits_f] at hj; simp [hj, ih]
    · rw [if_neg c]; exact ih b
theorem same_miss (key : O) (read : Bool) (s : St O S) : ∀ (l : List (O × Nat)) (b : Bool), (∀ p ∈ l, p.1 = key → ¬Fits W f read p.2 s) →
    same_ W f key read s l b = (b || l.any (fun p => decide (p.1 = key)), none) := by
  intro l; induction l with
  | nil => intro b _; simp [same_]
  | cons p l ih =>
    intro b hp
    obtain ⟨n, j⟩ := p
    have ih := fun b => ih b fun p hp' => hp p (List.mem_cons_of_mem _ hp')
    simp only [same_, getval_eq]
    by_cases c : n = key
    · have hj := hp (n, j) (List.mem_cons_self ..) c
      rw [if_pos c]
      cases read with
      | true =>
        rw [fits_t] at hj
        cases q : var W f j s with
        | none => simp [ih, c]
        | some v => simp [q] at hj
      | false => rw [fits_f] at hj; simp [hj, ih, c]
    · rw [if_neg c, ih b]; simp [c]
theorem mem_places (l : List O) (n : O) (i : Nat) : (n, i) ∈ l.zipIdx ↔ l[i]? = some n := List.mem_zipIdx_iff_getElem?
theorem split_places (l : List O) (n : O) (i : Nat) (h : l[i]? = some n) : ∃ l1 l2, l.zipIdx = l1 ++ (n, i) :: l2 ∧ ∀ p ∈ l1, p.2 < i ∧ l[p.2]? = some p.1 := by
  have hz : l.zipIdx[i]? = some (n, i) := by rw [List.getElem?_zipIdx, h]; simp
  obtain ⟨hi, hz⟩ := List.getElem?_eq_some_iff.1 hz
  refine ⟨l.zipIdx.take i, l.zipIdx.drop (i + 1), ?_, fun p hp => ?_⟩
  · rw [← hz, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 hp
    have hm : p ∈ l.zipIdx := List.mem_of_mem_take hp
    have : p.2 = j := by rw [← e]; simp
    exact ⟨by omega, (mem_places l p.1 p.2).1 hm⟩

theorem compared_ok (key : O) (h : Int) (read : Bool) (E : Exc O → St O S → Prop) (K : Nat → St O S → Prop) (M : St O S → Prop) : ∀ (l : List (O × Nat)) (s : St O S),
    (∀ e s', equal_ W f key h read l s = (.error e, s') → E e s') → (∀ i s', equal_ W f key h read l s = (.ok (some (given W f read i s')), s') → Fits W f read i s' → K i s') → (∀ s', equal_ W f key h read l s = (.ok none, s') → M s') →
    Compared W f key read E K M (l.filter fun p => W.nameHash p.1 = h) s := by
  intro l; induction l with
  | nil => intro s _ _ hM; exact hM s rfl
  | cons p l ih =>
    intro s hE hK hM
    obtain ⟨n, i⟩ := p
    by_cases c : W.nameHash n = h
    · rw [List.filter_cons_of_pos (by simpa using c)]
      refine call_ok _ _ _ (fun e s1 q => hE _ _ ?_) fun b s1 q => ?_
      · simp only [equal_, c, ne_eq, not_true_eq_false, if_false, q]
      · have go : equal_ W f key h read ((n, i) :: l) s = if b = true then (if read = true then match var W f i s1 with
              | some v => (.ok (some (i, some v)), s1)
              | none => equal_ W f key h read l s1
            else if kind_ W f i &&& 0x10 = 0 then (.ok (some (i, none)), s1) else equal_ W f key h read l s1) else equal_ W f key h read l s1 := by
          simp only [equal_, c, ne_eq, not_true_eq_false, if_false, q, getval_eq]; rfl
        constructor
        · intro hb hf
          refine hK i s1 ?_ hf
          rw [go, if_pos hb]
          cases read with
          | true =>
            have hf' := hf; rw [fits_t] at hf'
            cases q : var W f i s1 with
            | none => exact absurd q hf'
            | some v => simp [given, q]
          | false => have hf' := hf; rw [fits_f] at hf'; simp [given, hf']
        · intro hn
          have go' : equal_ W f key h read ((n, i) :: l) s = equal_ W f key h read l s1 := by
            rw [go]
            by_cases hb : b = true
            · have hf : ¬Fits W f read i s1 := fun x => hn ⟨hb, x⟩
              rw [if_pos hb]
              cases read with
              | true =>
                rw [fits_t] at hf
                cases q : var W f i s1 with
                | none => simp
                | some v => simp [q] at hf
              | false => rw [fits_f] at hf; simp [hf]
            · rw [if_neg hb]
          rw [go'] at hE hK hM
          exact ih s1 hE hK hM
    · rw [List.filter_cons_of_neg (by simpa using c)]
      have go : equal_ W f key h read ((n, i) :: l) s = equal_ W f key h read l s := by simp [equal_, c]
      rw [go] at hE hK hM
      exact ih s hE hK hM
/-- The law of a search from what getkeyindex() gives -/
theorem search_ok (key : O) (read : Bool) (s : St O S) (E : Exc O → St O S → Prop) (K : Nat → St O S → Prop) (M : St O S → Prop)
    (hE : ∀ e s', getkeyindex_ W f key read s = (.error e, s') → E e s') (hK : ∀ i s', getkeyindex_ W f key read s = (.ok (some (given W f read i s')), s') → Fits W f read i s' → K i s') (hM : ∀ s', getkeyindex_ W f key read s = (.ok none, s') → M s') :
    Search W f key read s E K M := by
  refine call_ok _ _ _ (fun e s1 q => hE _ _ (by simp only [getkeyindex_, q])) fun h s1 q => ⟨fun i hi hf hl => ?_, fun ⟨i, hi⟩ hn => ?_, fun hn => ?_⟩
  · obtain ⟨l1, l2, e, h1⟩ := split_places _ _ _ hi
    refine hK i s1 ?_ hf
    simp only [getkeyindex_, q]
    rw [e, same_hit W f key read s1 i l2 hf l1 false fun p hp hk => hl p.2 (h1 p hp).1 (by rw [Named, (h1 p hp).2, hk])]
  · refine hM s1 ?_
    simp only [getkeyindex_, q]
    rw [same_miss W f key read s1 _ false fun p hp hk => hn p.2 (by rw [Named, (mem_places _ p.1 p.2).1 hp, hk])]
    have : (W.names f).zipIdx.any (fun p => decide (p.1 = key)) = true := List.any_eq_true.2 ⟨(key, i), (mem_places ..).2 hi, by simp⟩
    rw [this]; rfl
  · have e : getkeyindex_ W f key read s = equal_ W f key h read (W.names f).zipIdx s1 := by
      simp only [getkeyindex_, q]
      rw [same_miss W f key read s1 _ false fun p hp hk => absurd (by rw [Named, (mem_places _ p.1 p.2).1 hp, hk]) (hn p.2)]
      have : (W.names f).zipIdx.any (fun p => decide (p.1 = key)) = false := by
        rw [List.any_eq_false]; intro p hp hk
        exact hn p.2 (by rw [Named, (mem_places _ p.1 p.2).1 hp, of_decide_eq_true hk])
      rw [this]; rfl
    rw [e] at hE hK hM
    exact compared_ok W f key h read E K M _ _ hE hK hM

theorem got_ok (key : O) (s : St O S) (E : Exc O → St O S → Prop) (K : O → St O S → Prop) (hE : ∀ e s', getitem_ W f key s = (.error e, s') → E e s') (hK : ∀ v s', getitem_ W f key s = (.ok v, s') → K v s') : Got W f key s E K := by
  have miss : ∀ s1, getitem_ W f key s = undefined_ W key s1 → Call (W.repr key s1) E fun t s => E (.msg "KeyError" (cs "local variable '" ++ t ++ cs "' is not defined")) s := fun s1 q =>
    call_ok _ _ _ (fun e s2 h => hE _ _ (by rw [q]; simp only [undefined_, h])) fun t s2 h => hE _ _ (by rw [q]; simp only [undefined_, h])
  refine search_ok W f key true s _ _ _ (fun e s1 q => hE _ _ (by simp only [getitem_, q])) (fun i s1 q hf v hv => hK _ _ ?_) fun s1 q => ⟨fun hx => miss s1 ?_, fun d hd => call_ok _ _ _ (fun e s2 h => hE _ _ ?_) fun r s2 h => ⟨fun hr => miss s2 ?_, fun j hr d2 k v h1 h2 => hK _ _ ?_⟩⟩
  · simp only [getitem_, q, given, if_true, hv]
  · simp only [getitem_, q, hx]
  · simp only [getitem_, q, hd, h]
  · simp only [getitem_, q, hd, h, hr, Option.bind_none]
  · simp only [getitem_, q, hd, h, hr, h1, h2, Option.bind_some, Option.getD_some]

theorem on_self (s : St O S) (g : Fr O → Fr O) : (s.on f g).frames f = g (s.frames f) := by simp [St.on]
theorem on_id (s : St O S) (g : Fr O → Fr O) (h : g (s.frames f) = s.frames f) : s.on f g = s := by
  unfold St.on; cases s; congr; funext f'; dsimp only at h ⊢; split
  · rename_i e; rw [h, e]
  · rfl
theorem on_congr (s : St O S) (g g' : Fr O → Fr O) (h : g (s.frames f) = g' (s.frames f)) : s.on f g = s.on f g' := by unfold St.on; rw [h]
theorem on_on (s : St O S) (g g' : Fr O → Fr O) : (s.on f g).on f g' = s.on f fun r => g' (g r) := by
  unfold St.on; congr; funext f'; simp only [if_true]; split <;> rfl
theorem stored_eq (i : Nat) (v : O) (s s' : St O S) (hp : Proper W f i s) (h : Stored W f i v s s') : s' = store_ W f i v s := by
  unfold store_
  cases q : slot f i s with
  | none =>
    have q' : (s.frames f).fast.getD i none = none := q
    simp only [q', Option.filter_none, ite_self]
    rw [if_pos (by simp)]; exact h.empty q
  | some o =>
    have q' : (s.frames f).fast.getD i none = some o := q
    simp only [q']
    by_cases c : Shared W f i ∧ W.isCell o = true
    · have : (if kind_ W f i = 0x80 then some o else if kind_ W f i &&& 0x40 ≠ 0 then (some o).filter W.isCell else none) = some o := by
        rcases c.1 with a | a
        · exact if_pos a
        · split
          · rfl
          · rw [if_pos (show kind_ W f i &&& 0x40 ≠ 0 from (bit6 _).2 a)]; simp [c.2]
      rw [this]; exact h.cell o q c.1 c.2
    · have n1 : ¬kind_ W f i = 0x80 := fun a => c ⟨.inl a, hp a o q⟩
      have : (if kind_ W f i = 0x80 then some o else if kind_ W f i &&& 0x40 ≠ 0 then (some o).filter W.isCell else none) = none := by
        rw [if_neg n1]; split
        · rename_i a
          have : ¬W.isCell o = true := fun x => c ⟨.inr ((bit6 _).1 a), x⟩
          simp [this]
        · rfl
      rw [this]
      by_cases e : o = v
      · subst e; simp only [ne_eq, not_true_eq_false, if_false]; exact h.same q c
      · rw [if_pos (by simpa using fun x => e x.symm), h.other o q e c]
        cases im : W.immortal o with
        | true => simp
        | false =>
          simp only [if_true, Bool.false_eq_true, if_false, addOverwritten_]
          rw [on_on]; refine on_congr f s _ _ ?_
          cases (s.frames f).saved <;> rfl
theorem put_mod (d : List (O × O)) (j : Nat) (k k' w v : O) (h : d[j]? = some (k', w)) : dictPut d (some j) k v = d.take j ++ (k', v) :: d.drop (j + 1) := by
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  unfold dictPut; dsimp only
  rw [List.modify_eq_take_cons_drop hj, e]
theorem put_ok (key : O) (value : Option O) (s : St O S) (E : Exc O → St O S → Prop) (K : St O S → Prop) (hE : ∀ e s', setitem_ W f key value s = (.error e, s') → E e s') (hK : ∀ s', setitem_ W f key value s = (.ok (), s') → K s') : Put W f key value s E K := by
  refine search_ok W f key false s _ _ _ (fun e s1 q => hE _ _ (by simp only [setitem_, q])) (fun i s1 q hf => ⟨fun hv => hE _ _ ?_, fun v hv hp s' hs => hK _ ?_⟩) fun s1 q => ⟨fun hx hv => hE _ _ ?_, fun hn => ?_⟩
  · simp only [setitem_, q, given, hv]; rfl
  · simp only [setitem_, q, given, hv]; rw [stored_eq W f i v s1 s' hp hs]
  · simp only [setitem_, q, hx, hv, and_self, if_true]
  · have e0 : (if (s1.frames f).extra = none then s1.on f fun r => { r with extra := some [] } else s1) = s1.on f fun r => { r with extra := some ((s1.frames f).extra.getD []) } := by
      cases hx : (s1.frames f).extra with
      | none => simp
      | some d =>
        simp only [reduceCtorEq, if_false, Option.getD_some]
        refine (on_id f s1 _ ?_).symm
        rw [← hx]
    have e1 : ((s1.on f fun r => { r with extra := some ((s1.frames f).extra.getD []) }).frames f).extra.getD [] = (s1.frames f).extra.getD [] := by rw [on_self]; rfl
    refine call_ok _ _ _ (fun e s2 h => hE _ _ ?_) fun r s2 h d hd => ⟨fun hv hr => hE _ _ ?_, fun hv j hr => hK _ ?_, fun v hv => ⟨fun hr => hK _ ?_, fun j hr k w hj => hK _ ?_⟩⟩
    · simp only [setitem_, q, hn, if_false, e0, e1, h]
    · simp only [setitem_, q, hn, if_false, e0, e1, h]; rw [hv, hr]
    · simp only [setitem_, q, hn, if_false, e0, e1, h]; rw [hv, hr]
      dsimp only; congr 1; refine on_congr f s2 _ _ ?_
      rw [hd]; simp [List.eraseIdx_eq_take_drop_succ]
    · simp only [setitem_, q, hn, if_false, e0, e1, h]; rw [hv, hr]
      dsimp only; congr 1; refine on_congr f s2 _ _ ?_
      rw [hd]; rfl
    · simp only [setitem_, q, hn, if_false, e0, e1, h]; rw [hv, hr]
      dsimp only; congr 1; refine on_congr f s2 _ _ ?_
      rw [hd, Option.map_some, put_mod d j key k w v hj]

/-! ### The variables that are shown -/
def seen (s : St O S) (l : List (O × Nat)) : List (O × O) := l.filterMap fun p => (var W f p.2 s).map fun v => (p.1, v)
theorem shown_eq (s : St O S) : shown W f s = seen W f s (W.names f).zipIdx ++ (s.frames f).extra.getD [] := rfl
theorem seen_cons (s : St O S) (p : O × Nat) (l : List (O × Nat)) : seen W f s (p :: l) = (match var W f p.2 s with | some v => [(p.1, v)] | none => []) ++ seen W f s l := by
  unfold seen; rw [List.filterMap_cons]; cases var W f p.2 s <;> rfl
theorem keysLoop (s : St O S) : ∀ (l : List (O × Nat)) acc, keysLoop_ W f s l acc = acc ++ (seen W f s l).map (·.1) := by
  intro l; induction l with
  | nil => intro acc; simp [keysLoop_, seen]
  | cons p l ih => intro acc; obtain ⟨n, i⟩ := p; rw [keysLoop_, ih, seen_cons, hasval_eq]; cases var W f i s <;> simp
theorem valuesLoop (s : St O S) : ∀ (l : List (O × Nat)) acc, valuesLoop_ W f s l acc = acc ++ (seen W f s l).map (·.2) := by
  intro l; induction l with
  | nil => intro acc; simp [valuesLoop_, seen]
  | cons p l ih => intro acc; obtain ⟨n, i⟩ := p; rw [valuesLoop_, ih, seen_cons, getval_eq]; cases var W f i s <;> simp
theorem itemsLoop (s : St O S) : ∀ (l : List (O × Nat)) acc, itemsLoop_ W f s l acc = acc ++ seen W f s l := by
  intro l; induction l with
  | nil => intro acc; simp [itemsLoop_, seen]
  | cons p l ih => intro acc; obtain ⟨n, i⟩ := p; rw [itemsLoop_, ih, seen_cons, getval_eq]; cases var W f i s <;> simp
theorem lengthLoop (s : St O S) : ∀ (l : List (O × Nat)) n, lengthLoop_ W f s l n = n + (seen W f s l).length := by
  intro l; induction l with
  | nil => intro n; simp [lengthLoop_, seen]
  | cons p l ih => intro n; obtain ⟨m, i⟩ := p; rw [lengthLoop_, ih, seen_cons, hasval_eq]; cases var W f i s <;> simp <;> omega
theorem push_map {α β : Type} (g : α → β) : ∀ (d : List α) (l : List β), d.foldl (fun l p => l ++ [g p]) l = l ++ d.map g := by
  intro d; induction d with
  | nil => simp
  | cons a d ih => intro l; rw [List.foldl_cons, ih]; simp
theorem keys_eq (s : St O S) : keys_ W f s = (shown W f s).map (·.1) := by
  unfold keys_; rw [shown_eq, keysLoop]
  cases (s.frames f).extra with
  | none => simp
  | some d => simp only [Option.getD_some, List.nil_append]; rw [push_map (fun p : O × O => p.1)]; simp
theorem values_eq (s : St O S) : values_ W f s = (shown W f s).map (·.2) := by
  unfold values_; rw [shown_eq, valuesLoop]
  cases (s.frames f).extra with
  | none => simp
  | some d => simp only [Option.getD_some, List.nil_append]; rw [push_map (fun p : O × O => p.2)]; simp
theorem items_eq (s : St O S) : items_ W f s = shown W f s := by
  unfold items_; rw [shown_eq, itemsLoop]
  cases (s.frames f).extra with
  | none => simp
  | some d => simp only [Option.getD_some, List.nil_append]; rw [push_map (fun p : O × O => (p.1, p.2))]; simp
theorem length_eq (s : St O S) : length_ W f s = (shown W f s).length := by
  unfold length_; rw [shown_eq, lengthLoop]
  cases (s.frames f).extra <;> simp <;> omega
end

section
variable (W : World O S)
theorem mergeLoop_ok (f other : O) (E : Exc O → St O S → Prop) (K : St O S → Prop) : ∀ (l : List O) (s : St O S), (∀ e s', mergeLoop_ W f other l s = (.error (some e), s') → E e s') → (∀ s', mergeLoop_ W f other l s = (.ok (), s') → K s') → Merging W f other E K l s := by
  intro l; induction l with
  | nil => intro s _ hK; exact hK s rfl
  | cons k l ih =>
    intro s hE hK
    have key : ∀ v s1, mapItem_ W other k s = (.ok v, s1) → Put W f k (some v) s1 E (Merging W f other E K l) := fun v s1 q =>
      put_ok W f k (some v) s1 _ _ (fun e s2 h => hE _ _ (by simp only [mergeLoop_, q, h])) fun s2 h =>
        ih s2 (fun e s3 h3 => hE _ _ (by simp only [mergeLoop_, q, h]; exact h3)) fun s3 h3 => hK _ (by simp only [mergeLoop_, q, h]; exact h3)
    have bad : ∀ e s1, mapItem_ W other k s = (.error e, s1) → E e s1 := fun e s1 q => hE _ _ (by simp only [mergeLoop_, q])
    refine ⟨fun g hg => ?_, fun hg => ?_⟩
    · exact got_ok W g k s _ _ (fun e s1 q => bad e s1 (by simp only [mapItem_, hg]; exact q)) fun v s1 q => key v s1 (by simp only [mapItem_, hg]; exact q)
    · exact call_ok _ _ _ (fun e s1 q => bad e s1 (by simp only [mapItem_, hg]; exact q)) fun v s1 q => key v s1 (by simp only [mapItem_, hg]; exact q)
theorem merge_foreign (f other : O) (s : St O S) (h : Foreign W other) : merge_ W f other s = (.error none, s) := if_pos h
theorem merge_ok (f other : O) (s : St O S) (h : ¬Foreign W other) (E : Exc O → St O S → Prop) (K : St O S → Prop) (hE : ∀ e s', merge_ W f other s = (.error (some e), s') → E e s') (hK : ∀ s', merge_ W f other s = (.ok (), s') → K s') : Merge W f other s E K := by
  have h' : ¬(W.isDict other = false ∧ W.proxy other = none) := h
  refine ⟨fun g hg => ?_, fun hg => ?_⟩
  · have e : merge_ W f other s = mergeLoop_ W f other (keys_ W g s) s := by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg]
    rw [e] at hE hK; rw [← keys_eq]; exact mergeLoop_ok W f other E K _ s hE hK
  · refine call_ok _ _ _ (fun e s1 q => hE _ _ (by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg, q])) fun l s1 q => ?_
    have e : merge_ W f other s = mergeLoop_ W f other l s1 := by unfold merge_; rw [if_neg h']; simp only [mapKeys_, hg, q]
    rw [e] at hE hK; exact mergeLoop_ok W f other E K _ s1 hE hK
/-- merge() of a dict or a proxy does not fail without an exception. -/
theorem mergeLoop_some (f other : O) : ∀ (l : List O) (s s' : St O S), mergeLoop_ W f other l s ≠ (.error none, s') := by
  intro l; induction l with
  | nil => intro s s' h; simp [mergeLoop_] at h
  | cons k l ih =>
    intro s s' h
    unfold mergeLoop_ at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · exact ih _ _ h
theorem merge_some (f other : O) (s s' : St O S) (h : ¬Foreign W other) : merge_ W f other s ≠ (.error none, s') := by
  have h' : ¬(W.isDict other = false ∧ W.proxy other = none) := h
  unfold merge_; rw [if_neg h']; split
  · simp
  · exact mergeLoop_some W f other _ _ _
theorem filling_ok (g : O) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) : ∀ (l : List O) (d : List (O × O)) (s : St O S), (∀ e s', fill_ W g l d s = (.error e, s') → E e s') → (∀ d' s', fill_ W g l d s = (.ok d', s') → K d' s') → Filling W g E K l d s := by
  intro l; induction l with
  | nil => intro d s _ hK; exact hK d s rfl
  | cons k l ih =>
    intro d s hE hK
    refine got_ok W g k s _ _ (fun e s1 q => hE _ _ (by simp only [fill_, q])) fun v s1 q => call_ok _ _ _ (fun e s2 h => hE _ _ (by simp only [fill_, q, h])) fun r s2 h => ?_
    have e : fill_ W g (k :: l) d s = fill_ W g l (dictPut d r k v) s2 := by simp only [fill_, q, h]
    rw [e] at hE hK
    have := ih _ _ hE hK
    exact ⟨fun hr => by subst hr; exact this, fun j hr k' w hj => by subst hr; rw [put_mod d j k k' w v hj] at this; exact this⟩
theorem fill_ok (g : O) (d : List (O × O)) (s : St O S) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) (hE : ∀ e s', fill_ W g (keys_ W g s) d s = (.error e, s') → E e s') (hK : ∀ d' s', fill_ W g (keys_ W g s) d s = (.ok d', s') → K d' s') : Fill W g d s E K := by
  unfold Fill; rw [← keys_eq]; exact filling_ok W g E K _ d s hE hK
theorem updated_ok (o : O) (d : List (O × O)) (s : St O S) (E : Exc O → St O S → Prop) (K : List (O × O) → St O S → Prop) (hE : ∀ e s', dictUpdate_ W d o s = (.error e, s') → E e s') (hK : ∀ d' s', dictUpdate_ W d o s = (.ok d', s') → K d' s') : Updated W o d s E K := by
  refine ⟨fun g hg => ?_, fun hg => ?_⟩ <;> simp only [dictUpdate_, hg] at hE hK
  · exact fill_ok W g d s E K hE hK
  · exact call_ok _ _ _ hE hK
theorem isKey (e : Exc O) : isKeyError_ W e = true ↔ IsKeyError W e := by
  cases e <;> simp [isKeyError_, IsKeyError]
theorem default_ok (f key : O) (s : St O S) (y : Res O S) (D : St O S → Prop) (h : ∀ e s', getitem_ W f key s = (.error e, s') → (isKeyError_ W e = true → D s') ∧ (¬isKeyError_ W e = true → y = (.error e, s'))) (hK : ∀ v s', getitem_ W f key s = (.ok v, s') → y = (.ok (.obj v), s')) : Default W f key s y D :=
  got_ok W f key s _ _ (fun e s1 q => by rw [← isKey]; exact h e s1 q) hK
theorem popped_ok (f key : O) (default : Option O) (args : List O) (ha : args = key :: default.toList) (s : St O S) : Popped W f key default s (pop_ W f args s) := by
  have l1 : ¬args.length < 1 := by rw [ha]; simp
  have l2 : ¬args.length > 2 := by rw [ha]; cases default <;> simp
  have k0 : args.getD 0 W.none = key := by rw [ha]; rfl
  have k1 : (if args.length = 2 then args[1]? else none) = default := by rw [ha]; cases default <;> simp
  refine search_ok W f key false s _ _ _ (fun e s1 q => ?_) (fun i s1 q _ => ?_) fun s1 q => ⟨fun hx => ⟨fun v hv => ?_, fun hv => ?_⟩, fun hx => ⟨fun v hv => ?_, fun hv => ?_⟩, fun d hn hd => call_ok _ _ _ (fun e s2 h => ?_) fun r s2 h => ⟨fun hr => ⟨fun v hv => ?_, fun hv => ?_⟩, fun j hr d2 k v h1 h2 => ?_⟩⟩ <;>
    simp only [pop_, l1, l2, if_false, k0, k1, q]
  · rfl
  · rw [hx, hv]
  · rw [hx, hv]
  · rw [hx, hv]; rfl
  · rw [hx, hv]; rfl
  · rw [hd]; simp only [hn, if_false, h]
  · rw [hd]; simp only [hn, if_false, h, hr, hv]
  · rw [hd]; simp only [hn, if_false, h, hr, hv]
  · rw [hd]; simp only [hn, if_false, h, hr, h1, Option.getD_some, h2]
    congr 1; refine on_congr f s2 _ _ ?_
    rw [h1]; simp [List.eraseIdx_eq_take_drop_succ]
theorem contains_ok (f key : O) (s : St O S) (E : Exc O → St O S → Prop) (K : Bool → St O S → Prop) (hE : ∀ e s', contains_ W f key s = (.error e, s') → E e s') (hK : ∀ b s', contains_ W f key s = (.ok b, s') → K b s') :
    Search W f key true s E (fun _ s' => K true s') fun s' => ((s'.frames f).extra = none → K false s') ∧ ∀ d, (s'.frames f).extra = some d → Call (W.find d key s') E fun r s' => K (decide (r ≠ none)) s' := by
  refine search_ok W f key true s _ _ _ (fun e s1 q => hE _ _ (by simp only [contains_, q])) (fun i s1 q _ => hK _ _ (by simp only [contains_, q])) fun s1 q => ⟨fun hx => hK _ _ (by simp only [contains_, q, hx]), fun d hd => call_ok _ _ _ (fun e s2 h => hE _ _ (by simp only [contains_, q, hd, h])) fun r s2 h => hK _ _ ?_⟩
  simp only [contains_, q, hd, h]; cases r <;> simp
end

theorem law : Law fns where
  getval W f i s := by
    show (_ → getval_ W f i s = _) ∧ ∀ o, _ → (_ → _ → getval_ W f i s = _) ∧ (_ → getval_ W f i s = _)
    rw [getval_eq]; unfold var
    exact ⟨fun h => by rw [h]; rfl, fun o h => by rw [h]; exact ⟨fun a b => if_pos ⟨a, b⟩, fun a => if_neg a⟩⟩
  hasval W f i s := by show hasval_ W f i s = true ↔ _; rw [hasval_eq]; cases var W f i s <;> simp
  getkeyindex W f key read s := by
    refine search_ok W f key read s _ _ _ (fun _ _ h => h) (fun i s' h _ => ?_) fun _ h => h
    exact ⟨fun hr => by subst hr; exact h, fun hr => by subst hr; exact h⟩
  getitem W f key s := got_ok W f key s _ _ (fun _ _ h => h) fun _ _ h => h
  addOverwritten f o s := by
    show addOverwritten_ f o s = _
    unfold addOverwritten_; refine on_congr f s _ _ ?_
    cases (s.frames f).saved <;> rfl
  setitem W f key value s := put_ok W f key value s _ _ (fun _ _ h => h) fun _ h => h
  merge W f other s := ⟨merge_foreign W f other s, fun h => merge_ok W f other s h _ _ (fun _ _ q => q) fun _ q => q⟩
  keys W := keys_eq W
  values W := values_eq W
  items W := items_eq W
  length W := length_eq W
  iter W f s := by show Ans.iter _ = _; rw [keys_eq]
  reversed W f s := by show Ans.list _ = _; rw [keys_eq]
  new W args kwds := by
    show (_ → new_ W args kwds = _) ∧ ∀ o, _ → (_ → new_ W args kwds = _) ∧ (_ → _ → new_ W args kwds = _) ∧ (_ → _ → new_ W args kwds = _)
    refine ⟨fun h => ?_, fun o ho => ?_⟩
    · unfold new_; split
      · exact absurd rfl h
      · rfl
    · subst ho
      exact ⟨fun h => if_pos h, fun h k => by simp only [new_, h, Bool.true_eq_false, if_false]; rw [if_pos (by omega)]; rfl, fun h k => by simp only [new_, h, k, Bool.true_eq_false, if_false]; rfl⟩
  proxyNew W o := by
    show (_ → proxyNew_ W o = _) ∧ (_ → proxyNew_ W o = _)
    exact ⟨fun h => by simp [proxyNew_, new_, h], fun h => by simp [proxyNew_, new_, h]⟩
  richcompare W f rhs op s := by
    show (∀ g, _ → (_ → richcompare_ W f rhs op s = _) ∧ (_ → richcompare_ W f rhs op s = _) ∧ (_ → _ → richcompare_ W f rhs op s = _)) ∧ _ ∧ (_ → richcompare_ W f rhs op s = _)
    refine ⟨fun g hg => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩, fun hp hd => ?_, fun h => ?_⟩
    · simp only [richcompare_, hg, h, if_true]
    · simp only [richcompare_, hg, h]; simp
    · simp only [richcompare_, hg, h, h', if_false]
    · refine fill_ok W f [] s _ _ (fun e s1 q => ?_) fun d s1 q => call_ok _ _ _ (fun e s2 h => ?_) fun r s2 h => ?_
      · show richcompare_ W f rhs op s = _; simp only [richcompare_, hp, hd, if_true, q]
      · show richcompare_ W f rhs op s = _; simp only [richcompare_, hp, hd, if_true, q, h]
      · show richcompare_ W f rhs op s = _; simp only [richcompare_, hp, hd, if_true, q, h]
    · simp only [richcompare_, h.2, h.1, Bool.false_eq_true, if_false]
  repr W p f s := by
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    refine fill_ok W f [] _ _ _ (fun e s1 q => ?_) fun d s1 q => call_ok _ _ _ (fun e s2 h2 => ?_) fun r s2 h2 => ?_
    · show repr_ W p f s = _; simp only [repr_, h, if_false, q]
    · show repr_ W p f s = _; simp only [repr_, h, if_false, q, h2]
    · show repr_ W p f s = _; simp only [repr_, h, if_false, q, h2]
  or W a b s := by
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    have h' : ¬(W.isDict b = false ∧ W.proxy b = none) := h
    refine updated_ok W a [] s _ _ (fun e s1 q => ?_) fun d s1 q => updated_ok W b d s1 _ _ (fun e s2 q2 => ?_) fun d2 s2 q2 => ?_
    · show or_ W a b s = _; simp only [or_, h', if_false, q]
    · show or_ W a b s = _; simp only [or_, h', if_false, q, q2]
    · show or_ W a b s = _; simp only [or_, h', if_false, q, q2]
  inplaceOr W p f other s := by
    refine ⟨fun h => if_pos h, fun h => ?_⟩
    have h' : ¬(W.isDict other = false ∧ W.proxy other = none) := h
    refine merge_ok W f other s h _ _ (fun e s1 q => ?_) fun s1 q => ?_
    · show inplaceOr_ W p f other s = _; simp only [inplaceOr_, h', if_false, q]
    · show inplaceOr_ W p f other s = _; simp only [inplaceOr_, h', if_false, q]
  contains W f key s := contains_ok W f key s _ (fun b s' => contains_ W f key s = (.ok b, s')) (fun _ _ h => h) fun _ _ h => h
  containsMethod W f key s := contains_ok W f key s _ (fun b s' => containsMethod_ W f key s = (.ok (.bool b), s')) (fun e s1 h => by show containsMethod_ W f key s = _; simp only [containsMethod_, h]) fun b s1 h => by simp only [containsMethod_, h]
  update W f other s := by
    refine ⟨fun h => ?_, fun h => merge_ok W f other s h _ _ (fun e s1 q => ?_) fun s1 q => ?_⟩
    · show update_ W f other s = _; simp only [update_, merge_foreign W f other s h]; rfl
    · show update_ W f other s = _; simp only [update_, q]; rfl
    · show update_ W f other s = _; simp only [update_, q]
  get W f args s := by
    refine ⟨fun h => ?_, fun key ha => ?_, fun key v ha => ?_⟩
    · exact if_pos (by omega)
    · subst ha
      refine default_ok W f key s _ _ (fun e s1 q => ⟨fun c => ?_, fun c => ?_⟩) fun v s1 q => ?_
      · show get_ W f [key] s = _; simp [get_, q, c]
      · show get_ W f [key] s = _; simp [get_, q, c]
      · show get_ W f [key] s = _; simp [get_, q]
    · subst ha
      refine default_ok W f key s _ _ (fun e s1 q => ⟨fun c => ?_, fun c => ?_⟩) fun w s1 q => ?_
      · show get_ W f [key, v] s = _; simp [get_, q, c]
      · show get_ W f [key, v] s = _; simp [get_, q, c]
      · show get_ W f [key, v] s = _; simp [get_, q]
  setdefault W f args s := by
    refine ⟨fun h => if_pos (by omega), fun key ha => ?_, fun key v ha => ?_⟩
    · subst ha
      refine default_ok W f key s _ _ (fun e s1 q => ⟨fun c => put_ok W f key _ s1 _ _ (fun e2 s2 q2 => ?_) fun s2 q2 => ?_, fun c => ?_⟩) fun v s1 q => ?_
      · show setdefault_ W f [key] s = _; simp [setdefault_, q, c, q2]
      · show setdefault_ W f [key] s = _; simp [setdefault_, q, c, q2]
      · show setdefault_ W f [key] s = _; simp [setdefault_, q, c]
      · show setdefault_ W f [key] s = _; simp [setdefault_, q]
    · subst ha
      refine default_ok W f key s _ _ (fun e s1 q => ⟨fun c => put_ok W f key _ s1 _ _ (fun e2 s2 q2 => ?_) fun s2 q2 => ?_, fun c => ?_⟩) fun w s1 q => ?_
      · show setdefault_ W f [key, v] s = _; simp [setdefault_, q, c, q2]
      · show setdefault_ W f [key, v] s = _; simp [setdefault_, q, c, q2]
      · show setdefault_ W f [key, v] s = _; simp [setdefault_, q, c]
      · show setdefault_ W f [key, v] s = _; simp [setdefault_, q]
  pop W f args s := by
    refine ⟨fun h => ?_, fun h => ?_, fun key ha => popped_ok W f key none args ha s, fun key v ha => popped_ok W f key (some v) args ha s⟩
    · subst h; show pop_ W f [] s = _; unfold pop_; rw [if_pos (by simp)]
      have : cs "pop expected at least 1 argument, got " ++ num 0 = cs "pop expected at least 1 argument, got 0" := by decide +kernel
      simp only [List.length_nil, this]; rfl
    · show pop_ W f args s = _; unfold pop_; rw [if_neg (by omega), if_pos h]
  copy W f s := fill_ok W f [] s _ _ (fun e s1 q => by show copy_ W f s = _; simp only [copy_, q]) fun d s1 q => by show copy_ W f s = _; simp only [copy_, q]
end PyLean.CoreLibs.Flp
