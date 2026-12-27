import PyLean.CoreLibs.InspectMod.SigWrong

/-! Lib/inspect.py, CPython 3.15.2: the exact class of calls on which `Signature.bind` and the call of the function differ. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

theorem slots_filled {kw ex : List (PStr × U)} : ∀ (ps : List (Param U)), (slots false kw ex ps []).isSome → ∀ p ∈ ps, isVar p = false → has p.name kw = true ∨ p.dflt ≠ none
  | [], _, p, hp, _ => by cases hp
  | q :: ps, h, p, hp, hpl => by
    have ht : (slots false kw ex ps []).isSome := by
      unfold slots at h
      cases hk : q.kind <;> rw [hk] at h <;> simp only [Option.isSome_map] at h <;> first | exact h | (rw [Option.isSome_bind] at h; simp only [Option.any_eq_true] at h; obtain ⟨_, -, h⟩ := h; simpa using h)
    rcases List.mem_cons.1 hp with rfl | hp
    · unfold slots at h
      cases hd : p.dflt with
      | some d => right; simp
      | none =>
        left
        unfold has
        cases hk : p.kind <;> rw [hk] at h <;> simp only [byKw, unfilled, hd] at h
        · simp at h
        · cases hl : kw.lookup p.name <;> simp [hl] at h ⊢
        · simp [isVar, hk] at hpl
        · cases hl : kw.lookup p.name <;> simp [hl] at h ⊢
        · simp [isVar, hk] at hpl
    · exact slots_filled ps ht p hp hpl
theorem has_del {kw : List (PStr × U)} {n q : PStr} (h : q ≠ n) : has q (del n kw) = has q kw := by unfold has; rw [lookup_del h]
theorem mem_del {kw : List (PStr × U)} {n : PStr} {x : PStr × U} (h : x ∈ del n kw) : x ∈ kw ∧ x.1 ≠ n := by unfold del at h; simpa using h
theorem mem_has {kw : List (PStr × U)} {x : PStr × U} (h : x ∈ kw) : has x.1 kw = true := by
  cases h' : has x.1 kw with
  | true => rfl
  | false => exact absurd (List.mem_map.2 ⟨x, h, rfl⟩) (has_false.1 h')
def fin2 (kw : List (PStr × U)) (ar : Args U) (k : Option PStr) (po : List PStr) (ps : List (Param U)) : Except PStr (Args U) := match phase2 false ps kw ar k with
  | .error e => .error e
  | .ok (kw, ar, k) => finish kw ar k po
theorem fin2_plain (p : Param U) (ps : List (Param U)) (hv : isVar p = false) (kw : List (PStr × U)) (ar : Args U) (k : Option PStr) (po : List PStr) : fin2 kw ar k po (p :: ps) = match kw.lookup p.name with
    | some v => fin2 (del p.name kw) (put p.name (.one v) ar) k po ps
    | none => if p.dflt = none then .error (cs "missing a required argument: " ++ repr p.name) else fin2 kw ar k po ps := by
  have h1 : p.kind ≠ .varKw := fun h => by simp [isVar, h] at hv
  have h2 : p.kind ≠ .varPos := fun h => by simp [isVar, h] at hv
  unfold fin2; conv => lhs; unfold phase2
  rw [if_neg h1, if_neg h2]
  cases kw.lookup p.name with
  | some v => rfl
  | none => dsimp only; by_cases hd : p.dflt = none <;> simp [hd]
/-- The second loop ends well if each plain parameter has a keyword or a default, and each keyword has a place. -/
theorem fin2_ok (po : List PStr) : ∀ (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (k : Option PStr), (ps.map (·.name)).Nodup → (∀ p ∈ ps, isVar p = false → has p.name kw = true ∨ p.dflt ≠ none) →
    ((∃ p ∈ ps, p.kind = .varKw) ∨ k.isSome ∨ ∀ x ∈ kw, ∃ p ∈ ps, isVar p = false ∧ p.name = x.1) → ∃ r, fin2 kw ar k po ps = .ok r
  | [], kw, ar, k, _, _, h => by
    unfold fin2 phase2 finish
    cases kw with
    | nil => exact ⟨_, rfl⟩
    | cons x l => cases k with
      | some k => exact ⟨_, rfl⟩
      | none => rcases h with ⟨_, h, _⟩ | h | h
                · cases h
                · cases h
                · obtain ⟨_, h, _⟩ := h x (by simp); cases h
  | p :: ps, kw, ar, k, hn, hf, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    cases hv : isVar p with
    | true =>
      by_cases hk : p.kind = .varKw
      · have : fin2 kw ar k po (p :: ps) = fin2 kw ar (some p.name) po ps := by unfold fin2; conv => lhs; unfold phase2; rw [if_pos hk]
        rw [this]; exact fin2_ok po ps kw ar _ hn.2 (fun q hq => hf q (by simp [hq])) (.inr (.inl rfl))
      · have hk' : p.kind = .varPos := by simpa [isVar, hk] using hv
        have : fin2 kw ar k po (p :: ps) = fin2 kw ar k po ps := by unfold fin2; conv => lhs; unfold phase2; rw [if_neg hk, if_pos hk']
        rw [this]; refine fin2_ok po ps kw ar _ hn.2 (fun q hq => hf q (by simp [hq])) ?_
        rcases h with ⟨q, h1, h2⟩ | h | h
        · rcases List.mem_cons.1 h1 with rfl | h1
          · exact absurd h2 hk
          · exact .inl ⟨q, h1, h2⟩
        · exact .inr (.inl h)
        · refine .inr (.inr fun x hx => ?_)
          obtain ⟨q, h1, h2, h3⟩ := h x hx
          rcases List.mem_cons.1 h1 with rfl | h1
          · rw [hv] at h2; cases h2
          · exact ⟨q, h1, h2, h3⟩
    | false =>
      have hk : p.kind ≠ .varKw := fun h => by simp [isVar, h] at hv
      have hvk : (∃ q ∈ p :: ps, q.kind = .varKw) → ∃ q ∈ ps, q.kind = .varKw := fun ⟨q, h1, h2⟩ => by
        rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd h2 hk
        · exact ⟨q, h1, h2⟩
      have hne : ∀ q ∈ ps, q.name ≠ p.name := fun q hq e => hn.1 (List.mem_map.2 ⟨q, hq, e⟩)
      rw [fin2_plain p ps hv]
      cases hl : kw.lookup p.name with
      | some v =>
        refine fin2_ok po ps _ _ _ hn.2 (fun q hq hq' => by rw [has_del (hne q hq)]; exact hf q (by simp [hq]) hq') ?_
        rcases h with h | h | h
        · exact .inl (hvk h)
        · exact .inr (.inl h)
        · refine .inr (.inr fun x hx => ?_)
          obtain ⟨q, h1, h2, h3⟩ := h x (mem_del hx).1
          rcases List.mem_cons.1 h1 with rfl | h1
          · exact absurd h3.symm (mem_del hx).2
          · exact ⟨q, h1, h2, h3⟩
      | none =>
        have hh : has p.name kw = false := by unfold has; rw [hl]; rfl
        have hd : p.dflt ≠ none := by rcases hf p (by simp) hv with h | h; (rw [hh] at h; cases h); exact h
        dsimp only; rw [if_neg hd]
        refine fin2_ok po ps _ _ _ hn.2 (fun q hq => hf q (by simp [hq])) ?_
        rcases h with h | h | h
        · exact .inl (hvk h)
        · exact .inr (.inl h)
        · refine .inr (.inr fun x hx => ?_)
          obtain ⟨q, h1, h2, h3⟩ := h x hx
          rcases List.mem_cons.1 h1 with rfl | h1
          · rw [h3, mem_has hx] at hh; cases hh
          · exact ⟨q, h1, h2, h3⟩
theorem rest2_fin2 (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (po : List PStr) : rest2 false ps kw ar po = fin2 kw ar none po ps := rfl
theorem reach_plain {ps : List (Param U)} {n : PStr} (h : n ∈ reach ps) : ∃ p ∈ ps, isVar p = false ∧ p.name = n := by
  unfold reach at h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; rw [List.mem_filter] at hp
  refine ⟨p, hp.1, ?_, rfl⟩; have := hp.2; simp only [decide_eq_true_eq] at this; rcases this with h | h <;> simp [isVar, h]
/-- If the call is good, bind is. -/
theorem rest1_ok (kw ex : List (PStr × U)) : ∀ (ps : List (Param U)) (as : List U) (ar : Args U) (po : List PStr), (ps.map (·.name)).Nodup → (slots false kw ex ps as).isSome →
    ((∃ p ∈ ps, p.kind = .varKw) ∨ ∀ x ∈ kw, x.1 ∈ reach ps) → ∃ r, rest1 false ps as kw ar po = .ok r
  | [], [], ar, po, hn, _, h => by
    show ∃ r, rest2 false [] kw ar po = .ok r
    rw [rest2_fin2]; refine fin2_ok po [] kw ar none hn (fun _ h => by cases h) ?_
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inr fun x hx => reach_plain (h x hx))
  | [], _ :: _, _, _, _, h, _ => by simp [slots] at h
  | p :: ps, [], ar, po, hn, hs, h => by
    have hall : ∃ r, rest2 false (p :: ps) kw ar po = .ok r := by
      rw [rest2_fin2]; refine fin2_ok po _ kw ar none hn (slots_filled _ hs) ?_
      rcases h with h | h
      · exact .inl h
      · exact .inr (.inr fun x hx => reach_plain (h x hx))
    have ht : (slots false kw ex ps []).isSome := by
      unfold slots at hs
      cases hk : p.kind <;> rw [hk] at hs <;> simp only [Option.isSome_map] at hs <;> first | exact hs | (rw [Option.isSome_bind] at hs; simp only [Option.any_eq_true] at hs; obtain ⟨_, -, hs⟩ := hs; simpa using hs)
    have htail : ¬ (p.kind = .posKw ∨ p.kind = .kwOnly) → p.kind ≠ .varKw → (∃ q ∈ ps, q.kind = .varKw) ∨ ∀ x ∈ kw, x.1 ∈ reach ps := fun h1 h2 => by
      rcases h with ⟨q, h3, h4⟩ | h
      · rcases List.mem_cons.1 h3 with rfl | h3
        · exact absurd h4 h2
        · exact .inl ⟨q, h3, h4⟩
      · rw [reach_no ps h1] at h; exact .inr h
    have hn' := (List.nodup_cons.1 (List.map_cons ▸ hn)).2
    unfold rest1 phase1
    by_cases h1 : p.kind = .varPos
    · rw [if_pos h1]; dsimp only
      rw [rest2_fin2]; refine fin2_ok po _ kw ar none hn' (slots_filled _ ht) ?_
      rcases htail (by simp [h1]) (by simp [h1]) with h | h
      · exact .inl h
      · exact .inr (.inr fun x hx => reach_plain (h x hx))
    rw [if_neg h1]
    by_cases h2 : has p.name kw = true
    · rw [if_pos h2]
      by_cases h3 : p.kind = .posOnly
      · rw [if_pos h3]
        have hd : p.dflt ≠ none := fun hd => by unfold slots at hs; rw [h3] at hs; simp [unfilled, hd] at hs
        rw [if_neg hd]
        exact rest1_ok kw ex ps [] ar _ hn' ht (htail (by simp [h3]) (by simp [h3]))
      · rw [if_neg h3]; exact hall
    · rw [if_neg h2]
      by_cases h4 : p.kind = .varKw ∨ p.dflt ≠ none
      · rw [if_pos h4]; exact hall
      · exfalso
        simp only [not_or, ne_eq, Decidable.not_not] at h4
        rcases slots_filled _ hs p (by simp) (by simp [isVar, h1, h4.1]) with h | h
        · exact h2 h
        · exact h h4.2
  | p :: ps, a :: as, ar, po, hn, hs, h => by
    have hn' := (List.nodup_cons.1 (List.map_cons ▸ hn)).2
    have htail : p.kind ≠ .varKw → (∀ x ∈ kw, x.1 ∈ reach (p :: ps) → x.1 ∈ reach ps) → (∃ q ∈ ps, q.kind = .varKw) ∨ ∀ x ∈ kw, x.1 ∈ reach ps := fun h2 h1 => by
      rcases h with ⟨q, h3, h4⟩ | h
      · rcases List.mem_cons.1 h3 with rfl | h3
        · exact absurd h4 h2
        · exact .inl ⟨q, h3, h4⟩
      · exact .inr fun x hx => h1 x hx (h x hx)
    unfold slots at hs
    unfold rest1 phase1
    cases hk : p.kind with
    | varKw => rw [hk] at hs; simp at hs
    | kwOnly => rw [hk] at hs; simp at hs
    | varPos =>
      rw [hk] at hs; simp only [Option.isSome_map] at hs
      simp only [reduceCtorEq, or_self, if_false, if_true]
      rw [rest2_fin2]; refine fin2_ok po _ kw _ none hn' (slots_filled _ hs) ?_
      rcases htail (by simp [hk]) (fun x _ h => by rwa [reach_no ps (by simp [hk])] at h) with h | h
      · exact .inl h
      · exact .inr (.inr fun x hx => reach_plain (h x hx))
    | posOnly =>
      rw [hk] at hs; simp only [Option.isSome_map] at hs
      simp only [reduceCtorEq, or_self, if_false, ne_eq, not_true, and_false]
      exact rest1_ok kw ex ps as _ po hn' hs (htail (by simp [hk]) (fun x _ h => by rwa [reach_no ps (by simp [hk])] at h))
    | posKw =>
      rw [hk] at hs; dsimp only at hs
      cases hh : has p.name kw with
      | true => rw [hh] at hs; simp at hs
      | false =>
        rw [hh] at hs; simp only [Bool.false_eq_true, if_false, Option.isSome_map] at hs
        simp only [reduceCtorEq, or_self, if_false, Bool.false_eq_true, false_and]
        refine rest1_ok kw ex ps as _ po hn' hs (htail (by simp [hk]) (fun x hx h => ?_))
        rw [reach_yes ps (by simp [hk])] at h
        rcases List.mem_cons.1 h with h | h
        · rw [← h, mem_has hx] at hh; cases hh
        · exact h
theorem call_bind (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) (hv : Valid ps) (h : (call false ps args kw).isSome) : ∃ r, bind false ps args kw = .ok r := by
  unfold call at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨r, hr⟩ := rest1_ok kw _ ps args [] [] hv.names h (by
      by_cases he : extra ps kw = []
      · right; intro x hx; unfold extra at he; have := List.filter_eq_nil_iff.1 he x hx; simpa using this
      · left; simpa [he] using hc)
    exact ⟨r, hr⟩

/-! ### The calls that differ -/

theorem put_key {A : Type} (k : PStr) (v : A) : ∀ d : List (PStr × A), k ∈ (put k v d).map (·.1)
  | [] => by simp [put]
  | (k', v') :: l => by unfold put; split <;> simp [*, put_key k v l]
theorem put_keys {A : Type} (k : PStr) (v : A) : ∀ (d : List (PStr × A)) (n : PStr), n ∈ d.map (·.1) → n ∈ (put k v d).map (·.1)
  | [], n, h => by cases h
  | (k', v') :: l, n, h => by
    unfold put
    rw [List.map_cons, List.mem_cons] at h
    split
    · rcases h with h | h <;> simp [h]
    · rcases h with h | h
      · simp [h]
      · have := put_keys k v l n h; rw [List.map_cons, List.mem_cons]; exact .inr this
theorem fin2_keys (po : List PStr) : ∀ (ps : List (Param U)) (kw : List (PStr × U)) (ar r : Args U) (k : Option PStr), (ps.map (·.name)).Nodup → fin2 kw ar k po ps = .ok r → (∀ n ∈ ar.map (·.1), n ∈ r.map (·.1)) ∧ ∀ q ∈ ps, isVar q = false → has q.name kw = true → q.name ∈ r.map (·.1)
  | [], kw, ar, r, k, _, h => by
    refine ⟨fun n hn => ?_, fun _ h => by cases h⟩
    unfold fin2 phase2 finish at h
    cases kw with
    | nil => cases h; exact hn
    | cons x l => cases k with
      | some k => cases h; exact put_keys k _ _ n hn
      | none => dsimp only at h; split at h <;> cases h
  | p :: ps, kw, ar, r, k, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hne : ∀ q ∈ ps, q.name ≠ p.name := fun q hq e => hn.1 (List.mem_map.2 ⟨q, hq, e⟩)
    cases hv : isVar p with
    | true =>
      have : ∃ k', fin2 kw ar k po (p :: ps) = fin2 kw ar k' po ps := by
        by_cases hk : p.kind = .varKw
        · exact ⟨some p.name, by unfold fin2; conv => lhs; unfold phase2; rw [if_pos hk]⟩
        · have hk' : p.kind = .varPos := by simpa [isVar, hk] using hv
          exact ⟨k, by unfold fin2; conv => lhs; unfold phase2; rw [if_neg hk, if_pos hk']⟩
      obtain ⟨k', hk'⟩ := this
      rw [hk'] at h; have ih := fin2_keys po ps kw ar r k' hn.2 h
      refine ⟨ih.1, fun q hq hq' => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [hv] at hq'; cases hq'
      · exact ih.2 q hq hq'
    | false =>
      rw [fin2_plain p ps hv] at h
      cases hl : kw.lookup p.name with
      | some v =>
        rw [hl] at h; have ih := fin2_keys po ps _ _ r k hn.2 h
        refine ⟨fun n hn => ih.1 n (put_keys _ _ _ n hn), fun q hq hq' hh => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact ih.1 _ (put_key _ _ _)
        · exact ih.2 q hq hq' (by rw [has_del (hne q hq)]; exact hh)
      | none =>
        rw [hl] at h; dsimp only at h
        split at h
        · cases h
        · have ih := fin2_keys po ps _ _ r k hn.2 h
          refine ⟨ih.1, fun q hq hq' hh => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · unfold has at hh; rw [hl] at hh; cases hh
          · exact ih.2 q hq hq' hh
theorem posOk_no {part : Bool} {kw : List (PStr × U)} : ∀ (ps : List (Param U)) (as : List U), (∀ q ∈ ps, q.kind ≠ .posOnly) → PosOk part kw ps as
  | [], _, _ => by unfold PosOk; trivial
  | p :: ps, _ :: as, h => by unfold PosOk; exact posOk_no ps as fun q hq => h q (by simp [hq])
  | p :: ps, [], h => by unfold PosOk; rw [if_neg (h p (by simp))]; trivial
/-- Where `PosOk` fails and bind is good, one of the omitted positional-only parameters has the value of a keyword. -/
theorem rest1_takes (kw : List (PStr × U)) : ∀ (ps : List (Param U)) (as : List U) (ar : Args U) (po : List PStr) (r : Args U), Valid ps → ¬ PosOk false kw ps as → rest1 false ps as kw ar po = .ok r →
    ∃ q ∈ ps.drop as.length, q.kind = .posOnly ∧ q.name ∈ r.map (·.1)
  | [], _, _, _, _, _, h, _ => absurd (by unfold PosOk; trivial) h
  | p :: ps, a :: as, ar, po, r, hv, h, hr => by
    unfold PosOk at h
    have hk : p.kind = .posOnly := Decidable.byContradiction fun hk => h (posOk_no ps as (posOnly_first hv hk))
    unfold rest1 phase1 at hr
    simp only [hk, reduceCtorEq, or_self, if_false, ne_eq, not_true, and_false] at hr
    exact rest1_takes kw ps as _ po r (valid_tail hv) h hr
  | p :: ps, [], ar, po, r, hv, h, hr => by
    have hk : p.kind = .posOnly := Decidable.byContradiction fun hk => h (posOk_no _ [] fun q hq => by
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hk
      · exact posOnly_first hv hk q hq)
    unfold PosOk at h; rw [if_pos hk] at h
    unfold rest1 phase1 at hr
    rw [if_neg (by simp [hk]), if_pos hk] at hr
    by_cases hh : has p.name kw = true
    · rw [if_pos hh] at h hr
      by_cases hd : p.dflt = none
      · rw [if_pos hd] at hr; cases hr
      · rw [if_neg hd] at hr
        obtain ⟨q, h1, h2⟩ := rest1_takes kw ps [] ar _ r (valid_tail hv) (fun h' => h ⟨fun h => (by cases h), h'⟩) hr
        exact ⟨q, List.mem_cons_of_mem _ h1, h2⟩
    · rw [if_neg hh] at h hr
      have : ∃ q ∈ ps, q.kind = .posOnly ∧ has q.name kw = true := Decidable.byContradiction fun hc => h fun q hq hk' => by
        cases h' : has q.name kw with
        | false => rfl
        | true => exact absurd ⟨q, hq, hk', h'⟩ hc
      obtain ⟨q, h1, h2, h3⟩ := this
      by_cases h4 : p.kind = .varKw ∨ p.dflt ≠ none
      · rw [if_pos h4] at hr
        have hr : fin2 kw ar none po (p :: ps) = .ok r := hr
        exact ⟨q, by simp [h1], h2, (fin2_keys po _ kw ar r none hv.names hr).2 q (by simp [h1]) (by simp [isVar, h2]) h3⟩
      · rw [if_neg h4] at hr; cases hr
theorem given_sub {part : Bool} {kw ex : List (PStr × U)} : ∀ (ps : List (Param U)) (as : List U) (l : List (PStr × Slot U)), slots part kw ex ps as = some l → ∀ n ∈ (given l).map (·.1), n ∈ ps.map (·.name)
  | [], [], l, h, n, hn => by simp [slots] at h; subst h; cases hn
  | [], _ :: _, l, h, _, _ => by simp [slots] at h
  | p :: ps, as, l, h, n, hn => by
    have : ∃ s as' l', slots part kw ex ps as' = some l' ∧ l = (p.name, s) :: l' := by
      unfold slots at h
      cases hk : p.kind <;> cases as <;> rw [hk] at h <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, reduceCtorEq] at h <;>
        first | (obtain ⟨l', h1, rfl⟩ := h; exact ⟨_, _, l', h1, rfl⟩) | (obtain ⟨s, -, l', h1, rfl⟩ := h; exact ⟨_, _, l', h1, rfl⟩) | (split at h <;> first | (cases h; done) | (rw [Option.map_eq_some_iff] at h; obtain ⟨l', h1, rfl⟩ := h; exact ⟨_, _, l', h1, rfl⟩))
    obtain ⟨s, as', l', h1, rfl⟩ := this
    have ih := given_sub ps as' l' h1 n
    rw [List.map_cons, List.mem_cons]
    cases s with
    | given a => unfold given at hn; rw [List.map_cons, List.mem_cons] at hn; exact hn.imp id ih
    | dflt a => unfold given at hn; exact .inr (ih hn)
    | open_ => unfold given at hn; exact .inr (ih hn)
/-- The call gives no value to an omitted positional-only parameter. -/
theorem given_not {part : Bool} {kw ex : List (PStr × U)} : ∀ (ps : List (Param U)) (as : List U) (l : List (PStr × Slot U)), (ps.map (·.name)).Nodup → slots part kw ex ps as = some l → ∀ q ∈ ps.drop as.length, q.kind = .posOnly → q.name ∉ (given l).map (·.1)
  | [], as, _, _, _, q, hq, _ => by simp at hq
  | p :: ps, a :: as, l, hn, h, q, hq, hk => by
    rw [List.map_cons, List.nodup_cons] at hn
    have hq : q ∈ ps.drop as.length := hq
    have hq' : q ∈ ps := List.mem_of_mem_drop hq
    have hne : q.name ≠ p.name := fun e => hn.1 (List.mem_map.2 ⟨q, hq', e⟩)
    unfold slots at h
    cases hp : p.kind <;> rw [hp] at h <;> dsimp only at h
    · obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := given_not ps as l' hn.2 h1 q hq hk
      simpa [given, hne] using this
    · split at h
      · cases h
      · obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := given_not ps as l' hn.2 h1 q hq hk
        simpa [given, hne] using this
    · obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := given_not ps [] l' hn.2 h1 q hq' hk
      simpa [given, hne] using this
    · cases h
    · cases h
  | p :: ps, [], l, hn, h, q, hq, hk => by
    have hq : q ∈ p :: ps := hq
    have hn0 := hn
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hq with rfl | hq
    · unfold slots at h; rw [hk] at h; dsimp only at h
      obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have hs : ∀ a, s ≠ .given a := fun a e => by unfold unfilled at h1; split at h1 <;> (try split at h1) <;> cases h1 <;> cases e
      have := fun hh => hn.1 (given_sub ps [] l' h3 q.name hh)
      cases s with
      | given a => exact absurd rfl (hs a)
      | dflt a => simpa [given] using this
      | open_ => simpa [given] using this
    · have hne : q.name ≠ p.name := fun e => hn.1 (List.mem_map.2 ⟨q, hq, e⟩)
      have hr : ∀ s l', slots part kw ex ps [] = some l' → l = (p.name, s) :: l' → q.name ∉ (given l).map (·.1) := fun s l' h1 h2 => by
        have := given_not ps [] l' hn.2 h1 q (by simpa using hq) hk
        subst h2; cases s <;> simpa [given, hne] using this
      unfold slots at h
      cases hp : p.kind <;> rw [hp] at h <;> simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h <;>
        first | (obtain ⟨l', h1, h2⟩ := h; exact hr _ l' h1 h2.symm) | (obtain ⟨s, -, l', h1, h2⟩ := h; exact hr _ l' h1 h2.symm)
/-- The outcome of `bind` is that of the call (the same values for the same parameters, or both a TypeError) exactly if bind raises, or no keyword names an omitted positional-only parameter behind another omitted one that no keyword names. -/
def BindExact : Prop := ∀ (U : Type) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)), Valid ps → (kw.map (·.1)).Nodup →
  ((bind false ps args kw).toOption = (call false ps args kw).map given ↔ (∃ e, bind false ps args kw = .error e) ∨ PosOk false kw ps args)
theorem bindExact_proven : BindExact := by
  intro U ps args kw hv _
  constructor
  · intro h
    cases hb : bind false ps args kw with
    | error e => exact .inl ⟨e, rfl⟩
    | ok r =>
      refine .inr (Classical.byContradiction fun hp => ?_)
      obtain ⟨q, h1, h2, h3⟩ := rest1_takes kw ps args [] [] r hv hp hb
      rw [hb] at h
      obtain ⟨l, h4, h5⟩ := Option.map_eq_some_iff.1 h.symm
      unfold call at h4
      split at h4
      · cases h4
      · exact given_not ps args l hv.names h4 q h1 h2 (by rw [h5]; exact h3)
  · rintro (⟨e, h⟩ | h)
    · rw [h]
      cases hc : call false ps args kw with
      | none => rfl
      | some l => obtain ⟨r, hr⟩ := call_bind ps args kw hv (by rw [hc]; rfl); rw [hr] at h; cases h
    · exact bind_call false ps args kw hv h
end
end PyLean.CoreLibs.InspectMod
