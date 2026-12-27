import PyLean.CoreLibs.InspectMod.Bind

/-! `Signature.bind` against the rules for a call. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli

section
variable {U : Type}

theorem lookup_none {A : Type} {k : PStr} : ∀ {d : List (PStr × A)}, d.lookup k = none ↔ k ∉ d.map (·.1)
  | [] => by simp
  | (k', v) :: d => by
    rw [List.lookup_cons]
    by_cases h : k = k'
    · simp [h]
    · have : (k == k') = false := by simp [h]
      rw [this]; simp only [List.map_cons, List.mem_cons, not_or]; rw [lookup_none]; simp [h]
theorem has_false {A : Type} {k : PStr} {d : List (PStr × A)} : has k d = false ↔ k ∉ d.map (·.1) := by
  unfold has; rw [← lookup_none]; cases d.lookup k <;> simp
theorem put_new {A : Type} {k : PStr} {v : A} : ∀ {d : List (PStr × A)}, k ∉ d.map (·.1) → put k v d = d ++ [(k, v)]
  | [], _ => rfl
  | (k', v') :: d, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    unfold put; rw [if_neg (fun e => h.1 e.symm), put_new h.2]; rfl
theorem lookup_del {A : Type} {k q : PStr} (h : q ≠ k) : ∀ d : List (PStr × A), (del k d).lookup q = d.lookup q
  | [] => rfl
  | (k', v) :: d => by
    have ih := lookup_del h d
    unfold del at ih ⊢
    rw [List.filter_cons]
    by_cases e : k' = k
    · subst e
      have : (q == k') = false := by simp [h]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, List.lookup_cons, this]
      exact ih
    · simp only [ne_eq, e, not_false_eq_true, decide_true, if_true, List.lookup_cons, ih]

/-- The slots depend on the keywords only by the names that they reach. -/
theorem slots_congr (part : Bool) {kw kw' : List (PStr × U)} (ex : List (PStr × U)) : ∀ (ps : List (Param U)) (as : List U),
    (∀ n ∈ reach ps, kw.lookup n = kw'.lookup n) → slots part kw ex ps as = slots part kw' ex ps as
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | p :: ps, as, h => by
    have h' : ∀ n ∈ reach ps, kw.lookup n = kw'.lookup n := fun n hn => h n (by
      unfold reach at hn ⊢; rw [List.filter_cons]; split
      · exact List.mem_cons_of_mem _ hn
      · exact hn)
    have ih := fun as => slots_congr part ex ps as h'
    have hp : p.kind = .posKw ∨ p.kind = .kwOnly → kw.lookup p.name = kw'.lookup p.name := fun hk => h _ (by
      unfold reach; rw [List.filter_cons, if_pos (by simp [hk])]; exact List.mem_cons_self ..)
    have hh : p.kind = .posKw ∨ p.kind = .kwOnly → has p.name kw = has p.name kw' := fun hk => by unfold has; rw [hp hk]
    have hb : p.kind = .posKw ∨ p.kind = .kwOnly → byKw part kw p = byKw part kw' p := fun hk => by unfold byKw; rw [hp hk]
    unfold slots
    cases hk : p.kind <;> cases as <;> simp only [ih] <;> first | rw [hh (.inl hk)] | rw [hb (.inl hk)] | rw [hb (.inr hk)] | skip

/-- No keyword names an omitted positional-only parameter that comes after another omitted one that none names; and in a partial call one that is named has a default. -/
def PosOk (part : Bool) (kw : List (PStr × U)) : List (Param U) → List U → Prop
  | [], _ => True
  | _ :: ps, _ :: as => PosOk part kw ps as
  | p :: ps, [] =>
    if p.kind = .posOnly then
      if has p.name kw then (part = true → p.dflt ≠ none) ∧ PosOk part kw ps []
      else ∀ q ∈ ps, q.kind = .posOnly → has q.name kw = false
    else True

theorem valid_tail {p : Param U} {ps : List (Param U)} (h : Valid (p :: ps)) : Valid ps :=
  ⟨(List.pairwise_cons.1 h.1).2, (List.nodup_cons.1 (by simpa using h.2)).2, fun q hq => h.3 q (List.mem_cons_of_mem _ hq)⟩
theorem valid_name {p : Param U} {ps : List (Param U)} (h : Valid (p :: ps)) : p.name ∉ ps.map (·.name) :=
  (List.nodup_cons.1 (by simpa using h.2)).1
theorem varKw_last {p : Param U} {ps : List (Param U)} (h : Valid (p :: ps)) (hk : p.kind = .varKw) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    have := (List.pairwise_cons.1 h.1).1 q (List.mem_cons_self ..)
    rw [hk] at this
    cases hq : q.kind <;> simp [hq, Kind.num] at this
/-- After a parameter that is not positional-only there is none. -/
theorem posOnly_first {p : Param U} {ps : List (Param U)} (h : Valid (p :: ps)) (hk : p.kind ≠ .posOnly) : ∀ q ∈ ps, q.kind ≠ .posOnly := by
  intro q hq e
  have := ((List.pairwise_cons.1 h.1).1 q hq).1
  rw [e] at this
  cases hp : p.kind <;> simp [hp, Kind.num] at this hk

theorem reach_sub {ps : List (Param U)} {n : PStr} (h : n ∈ reach ps) : n ∈ ps.map (·.name) := by
  unfold reach at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩
theorem reach_no {p : Param U} (ps : List (Param U)) (h : ¬ (p.kind = .posKw ∨ p.kind = .kwOnly)) : reach (p :: ps) = reach ps := by
  unfold reach; rw [List.filter_cons, if_neg (by simpa using h)]
theorem reach_yes {p : Param U} (ps : List (Param U)) (h : p.kind = .posKw ∨ p.kind = .kwOnly) : reach (p :: ps) = p.name :: reach ps := by
  unfold reach; rw [List.filter_cons, if_pos (by simpa using h)]; rfl
theorem extra_no {p : Param U} (ps : List (Param U)) (kw : List (PStr × U)) (h : ¬ (p.kind = .posKw ∨ p.kind = .kwOnly)) : extra (p :: ps) kw = extra ps kw := by
  unfold extra; rw [reach_no ps h]
theorem extra_del {p : Param U} (ps : List (Param U)) (kw : List (PStr × U)) (h : p.kind = .posKw ∨ p.kind = .kwOnly) : extra (p :: ps) kw = extra ps (del p.name kw) := by
  unfold extra del
  rw [reach_yes ps h, List.filter_filter]
  exact List.filter_congr fun x _ => by simp [Bool.and_comm]
theorem del_none {A : Type} {k : PStr} {d : List (PStr × A)} (h : d.lookup k = none) : del k d = d := by
  unfold del
  refine List.filter_eq_self.2 fun x hx => ?_
  have := lookup_none.1 h
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  exact fun e => this (List.mem_map.2 ⟨x, hx, e⟩)

/-- `call`, for keywords `kw` and a list `ex` of those that reach nothing. -/
def callX (part : Bool) (kw ex : List (PStr × U)) (ps : List (Param U)) (as : List U) : Option (List (PStr × Slot U)) :=
  if ex ≠ [] ∧ (ps.all fun p => p.kind ≠ .varKw) then none else slots part kw ex ps as
theorem callX_cons {part : Bool} {kw ex : List (PStr × U)} {p : Param U} {ps : List (Param U)} {as as' : List U} {s : Slot U} (hk : p.kind ≠ .varKw)
    (h : slots part kw ex (p :: ps) as = (slots part kw ex ps as').map ((p.name, s) :: ·)) :
    callX part kw ex (p :: ps) as = (callX part kw ex ps as').map ((p.name, s) :: ·) := by
  unfold callX
  rw [h]
  simp only [List.all_cons, hk, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
  split <;> simp
theorem callX_none {part : Bool} {kw ex : List (PStr × U)} {ps : List (Param U)} {as : List U} (h : slots part kw ex ps as = none) : callX part kw ex ps as = none := by
  unfold callX; rw [h]; split <;> rfl
theorem callX_congr {part : Bool} {kw kw' : List (PStr × U)} (ex : List (PStr × U)) (ps : List (Param U)) (as : List U)
    (h : ∀ n ∈ reach ps, kw.lookup n = kw'.lookup n) : callX part kw ex ps as = callX part kw' ex ps as := by
  unfold callX; rw [slots_congr part ex ps as h]

def rest2 (part : Bool) (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U) (po : List PStr) : Except PStr (Args U) :=
  match phase2 part ps kw ar none with
  | .error e => .error e
  | .ok (kw, ar, k) => finish kw ar k po

theorem map_given_keep {ar : Args U} {n : PStr} {a : Arg U} (r : Option (List (PStr × Slot U))) :
    (r.map ((n, .given a) :: ·)).map (fun l => ar ++ given l) = r.map fun l => (ar ++ [(n, a)]) ++ given l := by
  cases r <;> simp [given]
theorem map_given_drop {ar : Args U} {n : PStr} {s : Slot U} (hs : ∀ a, s ≠ .given a) (r : Option (List (PStr × Slot U))) :
    (r.map ((n, s) :: ·)).map (fun l => ar ++ given l) = r.map fun l => ar ++ given l := by
  cases r with
  | none => rfl
  | some l => cases s with
    | given a => exact absurd rfl (hs a)
    | dflt a => simp [given]
    | open_ => simp [given]

/-- The keywords, when no positional argument is left. -/
theorem rest2_eq (part : Bool) (po : List PStr) : ∀ (ps : List (Param U)) (kw : List (PStr × U)) (ar : Args U), Valid ps →
    (∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) → (∀ q ∈ ps, q.kind = .posOnly → has q.name kw = false) →
    (rest2 part ps kw ar po).toOption = (callX part kw (extra ps kw) ps []).map fun l => ar ++ given l
  | [], kw, ar, _, _, _ => by
    have : extra ([] : List (Param U)) kw = kw := by unfold extra reach; simp
    rw [this]; unfold rest2 phase2 callX finish
    cases kw with
    | nil => simp [slots, given, Except.toOption]
    | cons x kw => simp only [ne_eq, reduceCtorEq, not_false_eq_true, List.all_nil, and_self, if_true]; split <;> rfl
  | p :: ps, kw, ar, hv, hn, hp => by
    have hn' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hn n (List.mem_cons_of_mem _ h)
    have hp' : ∀ q ∈ ps, q.kind = .posOnly → has q.name kw = false := fun q h => hp q (List.mem_cons_of_mem _ h)
    have hnp : p.name ∉ ar.map (·.1) := hn _ (List.mem_cons_self ..)
    -- A parameter that a keyword may name.
    have key : p.kind = .posKw ∨ p.kind = .kwOnly → (rest2 part (p :: ps) kw ar po).toOption = (callX part kw (extra (p :: ps) kw) (p :: ps) []).map fun l => ar ++ given l := by
      intro hk
      have h1 : p.kind ≠ .varKw := by rcases hk with h | h <;> simp [h]
      have h2 : p.kind ≠ .varPos := by rcases hk with h | h <;> simp [h]
      have hs : slots part kw (extra (p :: ps) kw) (p :: ps) [] = (byKw part kw p).bind
          fun s => (slots part kw (extra (p :: ps) kw) ps []).map ((p.name, s) :: ·) := by
        rcases hk with h | h <;> · conv => lhs; unfold slots
                                   rw [h]
      have e2 : phase2 part (p :: ps) kw ar none = match kw.lookup p.name with
          | some v => phase2 part ps (del p.name kw) (put p.name (.one v) ar) none
          | none => if part = false ∧ p.dflt = none then .error (cs "missing a required argument: " ++ repr p.name) else phase2 part ps kw ar none := by
        conv => lhs; unfold phase2
        rw [if_neg h1, if_neg h2]; cases kw.lookup p.name <;> rfl
      unfold rest2
      rw [e2]
      cases hl : kw.lookup p.name with
      | some v =>
        rw [show byKw part kw p = some (.given (.one v)) by unfold byKw; rw [hl]] at hs
        dsimp only
        rw [callX_cons h1 hs, map_given_keep, extra_del ps kw hk, put_new hnp]
        have ih := rest2_eq part po ps (del p.name kw) (ar ++ [(p.name, .one v)]) (valid_tail hv) (fun n h => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hn' n h, fun e => valid_name hv (e ▸ h)⟩) (fun q h hq => by
            have e : q.name ≠ p.name := fun e => valid_name hv (e ▸ List.mem_map.2 ⟨q, h, rfl⟩)
            unfold has; rw [lookup_del e]; exact hp' q h hq)
        unfold rest2 at ih
        rw [ih, callX_congr (kw := del p.name kw) (kw' := kw) _ ps [] fun n h => lookup_del (show n ≠ p.name from fun e => valid_name hv (e ▸ reach_sub h)) kw]
      | none =>
        rw [show byKw part kw p = unfilled part p by unfold byKw; rw [hl]] at hs
        rw [extra_del ps kw hk, del_none hl] at hs ⊢
        have ih := rest2_eq part po ps kw ar (valid_tail hv) hn' hp'
        unfold rest2 at ih
        cases hd : p.dflt with
        | some d =>
          have : unfilled part p = some (.dflt (.one d)) := by unfold unfilled; rw [hd]
          rw [this] at hs
          rw [callX_cons h1 hs, map_given_drop (by simp), ← ih]
          simp
        | none =>
          cases part with
          | true =>
            have : unfilled true p = some .open_ := by unfold unfilled; rw [hd]; rfl
            rw [this] at hs
            rw [callX_cons h1 hs, map_given_drop (by simp), ← ih]
            simp
          | false =>
            have : unfilled false p = none := by unfold unfilled; rw [hd]; rfl
            rw [this] at hs
            rw [callX_none hs]; simp [Except.toOption]
    cases hk : p.kind with
    | posKw => exact key (.inl hk)
    | kwOnly => exact key (.inr hk)
    | varKw =>
      obtain rfl := varKw_last hv hk
      have e : extra [p] kw = kw := by rw [extra_no [] kw (by simp [hk])]; unfold extra reach; simp
      rw [e]; unfold rest2 phase2 callX
      simp only [hk, if_true, phase2, finish, slots, List.all_cons, List.all_nil, ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, and_false, if_false]
      cases kw with
      | nil => simp [given, Except.toOption]
      | cons x kw => simp [given, Except.toOption, put_new hnp]
    | varPos =>
      have hs : slots part kw (extra ps kw) (p :: ps) [] = (slots part kw (extra ps kw) ps []).map ((p.name, .dflt (.tup [])) :: ·) := by
        conv => lhs; unfold slots
        rw [hk]; rfl
      rw [extra_no ps kw (by simp [hk]), callX_cons (by simp [hk]) hs, map_given_drop (by simp), ← rest2_eq part po ps kw ar (valid_tail hv) hn' hp']
      unfold rest2; conv => lhs; unfold phase2
      simp [hk]
    | posOnly =>
      have hl : kw.lookup p.name = none := by have := hp p (List.mem_cons_self ..) hk; unfold has at this; cases h : kw.lookup p.name <;> simp_all
      have hs : slots part kw (extra ps kw) (p :: ps) [] = (unfilled part p).bind fun s => (slots part kw (extra ps kw) ps []).map ((p.name, s) :: ·) := by
        conv => lhs; unfold slots
        rw [hk]
      have ih := rest2_eq part po ps kw ar (valid_tail hv) hn' hp'
      rw [extra_no ps kw (by simp [hk])]
      have e2 : phase2 part (p :: ps) kw ar none = if part = false ∧ p.dflt = none then .error (cs "missing a required argument: " ++ repr p.name) else phase2 part ps kw ar none := by
        conv => lhs; unfold phase2
        simp [hk, hl]
      unfold rest2 at ih ⊢
      rw [e2]
      cases hd : p.dflt with
      | some d =>
        have : unfilled part p = some (.dflt (.one d)) := by unfold unfilled; rw [hd]
        rw [this] at hs
        rw [callX_cons (by simp [hk]) hs, map_given_drop (by simp), ← ih]
        simp
      | none =>
        cases part with
        | true =>
          have : unfilled true p = some .open_ := by unfold unfilled; rw [hd]; rfl
          rw [this] at hs
          rw [callX_cons (by simp [hk]) hs, map_given_drop (by simp), ← ih]
          simp
        | false =>
          have : unfilled false p = none := by unfold unfilled; rw [hd]; rfl
          rw [this] at hs
          rw [callX_none hs]; simp [Except.toOption]

def rest1 (part : Bool) (ps : List (Param U)) (as : List U) (kw : List (PStr × U)) (ar : Args U) (po : List PStr) : Except PStr (Args U) :=
  match phase1 part kw ps as ar po with
  | .error e => .error e
  | .ok (ar, rest, po) => rest2 part rest kw ar po

theorem rest1_eq (part : Bool) : ∀ (ps : List (Param U)) (as : List U) (kw : List (PStr × U)) (ar : Args U) (po : List PStr), Valid ps →
    (∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1)) → PosOk part kw ps as →
    (rest1 part ps as kw ar po).toOption = (callX part kw (extra ps kw) ps as).map fun l => ar ++ given l
  | [], [], kw, ar, po, hv, hn, _ => by
    have := rest2_eq part po [] kw ar hv hn (by simp)
    unfold rest1 phase1; exact this
  | [], a :: as, kw, ar, po, _, _, _ => by
    unfold rest1 phase1; rw [callX_none (by rfl)]; rfl
  | p :: ps, [], kw, ar, po, hv, hn, hpo => by
    have hn' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hn n (List.mem_cons_of_mem _ h)
    -- The second loop goes on with this parameter.
    have go : (p.kind = .posOnly → has p.name kw = false) → phase1 part kw (p :: ps) [] ar po = .ok (ar, p :: ps, po) →
        (rest1 part (p :: ps) [] kw ar po).toOption = (callX part kw (extra (p :: ps) kw) (p :: ps) []).map fun l => ar ++ given l := by
      intro h0 h1
      unfold rest1; rw [h1]
      refine rest2_eq part po (p :: ps) kw ar hv hn fun q hq hk => ?_
      rcases List.mem_cons.1 hq with rfl | hq
      · exact h0 hk
      · by_cases hpk : p.kind = .posOnly
        · unfold PosOk at hpo; rw [if_pos hpk, h0 hpk] at hpo
          simp only [Bool.false_eq_true, if_false] at hpo
          exact hpo q hq hk
        · exact absurd hk (posOnly_first hv hpk q hq)
    by_cases hvp : p.kind = .varPos
    · have hs : slots part kw (extra ps kw) (p :: ps) [] = (slots part kw (extra ps kw) ps []).map ((p.name, .dflt (.tup [])) :: ·) := by
        conv => lhs; unfold slots
        rw [hvp]; rfl
      rw [extra_no ps kw (by simp [hvp]), callX_cons (by simp [hvp]) hs, map_given_drop (by simp),
        ← rest2_eq part po ps kw ar (valid_tail hv) hn' fun q hq hk => absurd hk (posOnly_first hv (by simp [hvp]) q hq)]
      unfold rest1 phase1; simp [hvp]
    · by_cases hh : has p.name kw = true
      · by_cases hk : p.kind = .posOnly
        · unfold PosOk at hpo; rw [if_pos hk, if_pos hh] at hpo
          have hs : slots part kw (extra ps kw) (p :: ps) [] = (unfilled part p).bind fun s => (slots part kw (extra ps kw) ps []).map ((p.name, s) :: ·) := by
            conv => lhs; unfold slots
            rw [hk]
          rw [extra_no ps kw (by simp [hk])]
          cases hd : p.dflt with
          | none =>
            cases part with
            | true => exact absurd hd (hpo.1 rfl)
            | false =>
              have : unfilled false p = none := by unfold unfilled; rw [hd]; rfl
              rw [this] at hs
              rw [callX_none hs]; unfold rest1 phase1; simp [hk, hh, hd, Except.toOption]
          | some d =>
            have : unfilled part p = some (.dflt (.one d)) := by unfold unfilled; rw [hd]
            rw [this] at hs
            rw [callX_cons (by simp [hk]) hs, map_given_drop (by simp), ← rest1_eq part ps [] kw ar (po ++ [p.name]) (valid_tail hv) hn' hpo.2]
            unfold rest1; conv => lhs; unfold phase1
            simp [hk, hh, hd]
        · refine go (fun h => absurd h hk) ?_
          unfold phase1; simp [hvp, hh, hk]
      · have hh' : has p.name kw = false := by simpa using hh
        by_cases hd : p.kind = .varKw ∨ p.dflt ≠ none
        · refine go (fun _ => hh') ?_
          unfold phase1; rw [if_neg hvp, if_neg hh, if_pos hd]
        · cases hpt : part with
          | true => subst hpt; refine go (fun _ => hh') ?_; unfold phase1; rw [if_neg hvp, if_neg hh, if_neg hd, if_pos rfl]
          | false =>
            subst hpt
            simp only [not_or, ne_eq, Decidable.not_not] at hd
            have hu : unfilled false p = none := by unfold unfilled; rw [hd.2]; rfl
            have hl : kw.lookup p.name = none := by unfold has at hh'; cases h : kw.lookup p.name <;> simp_all
            have hb : byKw false kw p = none := by unfold byKw; rw [hl]; exact hu
            rw [callX_none (by unfold slots; cases hk : p.kind <;> simp_all)]
            unfold rest1 phase1; simp [hvp, hh', hd, Except.toOption]
  | p :: ps, a :: as, kw, ar, po, hv, hn, hpo => by
    have hn' : ∀ n ∈ ps.map (·.name), n ∉ ar.map (·.1) := fun n h => hn n (List.mem_cons_of_mem _ h)
    have hnp : p.name ∉ ar.map (·.1) := hn _ (List.mem_cons_self ..)
    have hn2 : ∀ x : Arg U, ∀ n ∈ ps.map (·.name), n ∉ (ar ++ [(p.name, x)]).map (·.1) := fun x n h => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hn' n h, fun e => valid_name hv (e ▸ h)⟩
    have hpo' : PosOk part kw ps as := hpo
    cases hk : p.kind with
    | varKw => rw [callX_none (by unfold slots; rw [hk])]; unfold rest1 phase1; simp [hk, Except.toOption]
    | kwOnly => rw [callX_none (by unfold slots; rw [hk])]; unfold rest1 phase1; simp [hk, Except.toOption]
    | varPos =>
      have hs : slots part kw (extra ps kw) (p :: ps) (a :: as) = (slots part kw (extra ps kw) ps []).map ((p.name, .given (.tup (a :: as))) :: ·) := by
        conv => lhs; unfold slots
        rw [hk]; rfl
      rw [extra_no ps kw (by simp [hk]), callX_cons (by simp [hk]) hs, map_given_keep,
        ← rest2_eq part po ps kw _ (valid_tail hv) (hn2 _) fun q hq h => absurd h (posOnly_first hv (by simp [hk]) q hq)]
      unfold rest1 phase1; simp [hk, put_new hnp]
    | posOnly =>
      have hs : slots part kw (extra ps kw) (p :: ps) (a :: as) = (slots part kw (extra ps kw) ps as).map ((p.name, .given (.one a)) :: ·) := by
        conv => lhs; unfold slots
        rw [hk]
      rw [extra_no ps kw (by simp [hk]), callX_cons (by simp [hk]) hs, map_given_keep, ← rest1_eq part ps as kw _ po (valid_tail hv) (hn2 _) hpo']
      unfold rest1; conv => lhs; unfold phase1
      simp [hk, put_new hnp]
    | posKw =>
      by_cases hh : has p.name kw = true
      · rw [callX_none (by unfold slots; rw [hk]; simp [hh])]; unfold rest1 phase1; simp [hk, hh, Except.toOption]
      · have hh' : has p.name kw = false := by simpa using hh
        have hl : kw.lookup p.name = none := by unfold has at hh'; cases h : kw.lookup p.name <;> simp_all
        have e : extra (p :: ps) kw = extra ps kw := by rw [extra_del ps kw (.inl hk), del_none hl]
        have hs : slots part kw (extra ps kw) (p :: ps) (a :: as) = (slots part kw (extra ps kw) ps as).map ((p.name, .given (.one a)) :: ·) := by
          conv => lhs; unfold slots
          rw [hk]; simp [hh']
        rw [e, callX_cons (by simp [hk]) hs, map_given_keep, ← rest1_eq part ps as kw _ po (valid_tail hv) (hn2 _) hpo']
        unfold rest1; conv => lhs; unfold phase1
        simp [hk, hh', put_new hnp]

/-- `bind` accepts exactly the calls that the function accepts, and gives each parameter the value the call gives it. -/
theorem bind_call (part : Bool) (ps : List (Param U)) (args : List U) (kw : List (PStr × U)) (hv : Valid ps) (h : PosOk part kw ps args) :
    (bind part ps args kw).toOption = (call part ps args kw).map given := by
  have := rest1_eq part ps args kw [] [] hv (by simp) h
  unfold rest1 at this
  simp only [List.nil_append] at this
  exact this
end
end PyLean.CoreLibs.InspectMod
