import PyLean.CoreLibs.TypingMod.Rows3

/-! What the registry names for Lib/typing.py, fourth part: `_collect_type_parameters`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-- The type parameters of an argument, in their order. -/
def occ : View → List Ob
  | .skip => []
  | .many rs => rs.flatMap fun r => match r with | .ok l => l | .error _ => []
  | .param t => [t]
  | .base ps | .sub _ ps => ps
/-- `Generic[...]` or `Protocol[...]`, if `validate_all` is false. -/
def isBase (all : Bool) : View → Bool
  | .base _ => !all
  | _ => false
def obEq (a b : Ob) : Bool := a = b
/-- What is collected from the arguments `p`: the parameters of the last `Generic[...]`; without one, the parameters of all arguments, each once, in the order of the first appearance. -/
def known (all : Bool) (p : List View) : List Ob := match p.reverse.find? (isBase all) with
  | some v => occ v
  | none => firstItems obEq (p.flatMap occ)
/-- An unpacked TypeVarTuple is among them. -/
def TvtSeen (p : List View) : Prop := ∃ ps, View.sub true ps ∈ p
/-- A bare type parameter with a default is among them, which no argument before it has. -/
def DfltSeen (all : Bool) (p : List View) : Prop := ∃ u t v, p = u ++ .param t :: v ∧ hasDefault E t = true ∧ t ∉ known all u
def noAppend : Er := ("AttributeError", cs "'tuple' object has no attribute 'append'")
/-- `e` is the exception that the argument `v` raises after the arguments `p`: for the items of a tuple, that of the call for the first item that has one; for a new bare parameter, if the order is enforced, the TypeError for a default after a TypeVarTuple, or for no default after a default; and for a new parameter after a `Generic[...]` the AttributeError, since `parameters` is a tuple there. -/
def Fault (enforce all : Bool) (p : List View) (v : View) (e : Er) : Prop :=
  let New (l : List Ob) : Prop := p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p
  match v with
  | .skip | .base _ => False
  | .sub _ ps => New ps ∧ e = noAppend
  | .many rs => ∃ a r b, rs = a ++ r :: b ∧ (∀ s ∈ a, ∃ l, s = .ok l ∧ ¬ New l) ∧ (r = .error e ∨ ∃ l, r = .ok l ∧ New l ∧ e = noAppend)
  | .param t => t ∉ known all p ∧
    ((enforce = true ∧ hasDefault E t = true ∧ TvtSeen p ∧ e = ("TypeError", cs "Type parameter with a default follows TypeVarTuple")) ∨
     (enforce = true ∧ hasDefault E t = false ∧ DfltSeen E all p ∧ e = ("TypeError", cs "Type parameter " ++ E.pRep (paramId t) ++ cs " without a default follows type parameter with a default")) ∨
     (¬ (enforce = true ∧ (hasDefault E t = true ∧ TvtSeen p ∨ hasDefault E t = false ∧ DfltSeen E all p)) ∧ p.any (isBase all) = true ∧ e = noAppend))
def NoFault (enforce all : Bool) (p : List View) : Prop := ∀ u v w e, p = u ++ v :: w → ¬ Fault E enforce all u v e
abbrev CollIn := Bool × Bool × List Ob
/-- The exception of the first argument that has one; without one, what is collected from all. -/
def CollectVIs (enforce all : Bool) (l : List View) (r : R (List Ob)) : Prop :=
  (NoFault E enforce all l → r = .ok (known all l)) ∧ ∀ p v q e, l = p ++ v :: q → NoFault E enforce all p → Fault E enforce all p v e → r = .error e

/-! ### The proof -/

theorem obEquiv : Equiv obEq := ⟨fun a => by simp [obEq], fun a b h => by simp [obEq] at *; exact h.symm, fun a b c h h' => by simp [obEq] at *; exact h.trans h'⟩
theorem mem_first (l : List Ob) (x : Ob) : x ∈ firstItems obEq l ↔ x ∈ l := by
  have h := firstItems_any obEquiv l x
  have h1 : ∀ m : List Ob, m.any (obEq x) = true ↔ x ∈ m := fun m => by simp [obEq]
  have h2 : l.any (obEq · x) = true ↔ x ∈ l := by simp [obEq]
  rw [← h1, h, h2]
theorem first_snoc (l : List Ob) (x : Ob) : firstItems obEq (l ++ [x]) = if x ∈ firstItems obEq l then firstItems obEq l else firstItems obEq l ++ [x] := by
  rw [firstItems_snoc]
  have h2 : l.any (obEq · x) = true ↔ x ∈ l := by simp [obEq]
  by_cases h : x ∈ l
  · rw [if_pos (h2.2 h), if_pos ((mem_first l x).2 h), List.append_nil]
  · rw [if_neg fun k => h (h2.1 k), if_neg fun k => h ((mem_first l x).1 k)]
theorem okB {α β : Type} (x : α) (g : α → R β) : ((Except.ok x : R α) >>= g) = g x := rfl
theorem adds_open : ∀ (l m : List Ob) (s : St), s.frozen = false → s.ps = firstItems obEq m → s.adds l = .ok { s with ps := firstItems obEq (m ++ l) }
  | [], m, s, _, h => by rw [List.append_nil, ← h]; rfl
  | x :: l, m, s, hf, h => by
    have h1 : s.add x = .ok { s with ps := firstItems obEq (m ++ [x]) } := by
      obtain ⟨a, b, c, d⟩ := s; dsimp only at hf h; subst hf
      unfold St.add; rw [first_snoc, ← h]; by_cases hx : x ∈ c <;> simp [hx]
    unfold St.adds at *; rw [List.foldlM_cons, h1]
    show List.foldlM St.add _ l = _
    rw [show m ++ x :: l = (m ++ [x]) ++ l by simp]
    exact adds_open l (m ++ [x]) { s with ps := firstItems obEq (m ++ [x]) } hf rfl
theorem adds_known : ∀ (l : List Ob) (s : St), (∀ x ∈ l, x ∈ s.ps) → s.adds l = .ok s
  | [], s, _ => rfl
  | x :: l, s, h => by
    unfold St.adds; rw [List.foldlM_cons, show s.add x = .ok s by unfold St.add; rw [if_pos (h x (by simp))]]
    exact adds_known l s fun y hy => h y (by simp [hy])
theorem adds_new : ∀ (l : List Ob) (s : St), s.frozen = true → (∃ x ∈ l, x ∉ s.ps) → s.adds l = .error noAppend
  | [], s, _, h => by simp at h
  | x :: l, s, hf, h => by
    unfold St.adds; rw [List.foldlM_cons]
    by_cases hx : x ∈ s.ps
    · rw [show s.add x = .ok s by unfold St.add; rw [if_pos hx]]
      obtain ⟨y, hy, h⟩ := h
      exact adds_new l s hf ⟨y, (List.mem_cons.1 hy).resolve_left (fun e => h (e ▸ hx)), h⟩
    · rw [show s.add x = .error noAppend by unfold St.add; rw [if_neg hx, hf]; rfl]; rfl
/-- What the variables of the loop are after the arguments `p`. -/
structure Inv (enforce all : Bool) (p : List View) (s : St) : Prop where
  ps : s.ps = known all p
  frozen : s.frozen = p.any (isBase all)
  tvt : s.tvt = true ↔ TvtSeen p
  dflt : s.dflt = true ↔ enforce = true ∧ DfltSeen E all p
theorem known_open (all : Bool) (p : List View) (h : p.any (isBase all) = false) : known all p = firstItems obEq (p.flatMap occ) := by
  unfold known; rw [List.find?_eq_none.2 fun v hv => by simpa using List.any_eq_false.1 h v (List.mem_reverse.1 hv)]
theorem known_snoc (all : Bool) (p : List View) (v : View) (hv : isBase all v = false) : known all (p ++ [v]) = if p.any (isBase all) = true then known all p else firstItems obEq (p.flatMap occ ++ occ v) := by
  by_cases h : p.any (isBase all) = true
  · rw [if_pos h]; unfold known; rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons, hv]
    obtain ⟨w, hw, h1⟩ := List.any_eq_true.1 h
    cases hf : p.reverse.find? (isBase all) with
    | some w => rfl
    | none => exact absurd h1 (List.find?_eq_none.1 hf w (List.mem_reverse.2 hw))
  · rw [if_neg h, known_open]
    · simp
    · rw [List.any_append, eq_false_of_ne_true h]; simp [hv]
theorem tvtSeen_snoc (p : List View) (v : View) : TvtSeen (p ++ [v]) ↔ TvtSeen p ∨ ∃ ps, v = .sub true ps := by
  unfold TvtSeen; simp only [List.mem_append, List.mem_singleton]
  exact ⟨fun ⟨ps, h⟩ => h.elim (fun h => .inl ⟨ps, h⟩) fun h => .inr ⟨ps, h.symm⟩, fun h => h.elim (fun ⟨ps, h⟩ => ⟨ps, .inl h⟩) fun ⟨ps, h⟩ => ⟨ps, .inr h.symm⟩⟩
theorem split_snoc {α : Type} (p u w : List α) (v x : α) (h : p ++ [v] = u ++ x :: w) : (∃ w', w = w' ++ [v] ∧ p = u ++ x :: w') ∨ (w = [] ∧ x = v ∧ p = u) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', y, rfl⟩
  · have := List.append_inj' h rfl; exact .inr ⟨rfl, by simpa using this.2.symm, this.1⟩
  · rw [List.concat_eq_append] at h ⊢
    have : p ++ [v] = (u ++ x :: w') ++ [y] := by rw [h]; simp
    have := List.append_inj' this rfl; have h2 : v = y := by simpa using this.2
    exact .inl ⟨w', by rw [h2], this.1⟩
theorem dfltSeen_snoc (all : Bool) (p : List View) (v : View) : DfltSeen E all (p ++ [v]) ↔ DfltSeen E all p ∨ ∃ t, v = .param t ∧ hasDefault E t = true ∧ t ∉ known all p := by
  unfold DfltSeen; constructor
  · rintro ⟨u, t, w, e, h1, h2⟩
    rcases split_snoc _ _ _ _ _ e with ⟨w', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨u, t, w', rfl, h1, h2⟩
    · exact .inr ⟨t, rfl, h1, h2⟩
  · rintro (⟨u, t, w, rfl, h1, h2⟩ | ⟨t, rfl, h1, h2⟩)
    · exact ⟨u, t, w ++ [v], by simp, h1, h2⟩
    · exact ⟨p, t, [], rfl, h1, h2⟩
/-- One more list of parameters, from an argument that is no bare parameter. -/
theorem inv_adds {enforce all : Bool} {p : List View} {s : St} (h : Inv E enforce all p s) (v : View) (hb : isBase all v = false) (hp : ∀ t, v ≠ .param t) (s' : St) (h1 : s'.dflt = s.dflt) (h2 : s'.frozen = s.frozen)
    (h3 : s'.tvt = true ↔ TvtSeen (p ++ [v])) (h4 : s'.ps = known all (p ++ [v])) : Inv E enforce all (p ++ [v]) s' :=
  ⟨h4, by rw [h2, h.frozen, List.any_append]; simp [hb], h3, by
    rw [h1, h.dflt, dfltSeen_snoc]; exact and_congr_right fun _ => ⟨.inl, fun k => k.resolve_right fun ⟨t, e, _⟩ => hp t e⟩⟩
theorem adds_step {all : Bool} {p : List View} (m l : List Ob) (s : St) (hf : s.frozen = p.any (isBase all)) (hs : s.ps = if p.any (isBase all) = true then known all p else firstItems obEq m)
    (hn : ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p)) : s.adds l = .ok { s with ps := if p.any (isBase all) = true then known all p else firstItems obEq (m ++ l) } := by
  by_cases h : p.any (isBase all) = true
  · rw [if_pos h] at hs ⊢; rw [adds_known l s fun x hx => by rw [hs]; exact Classical.byContradiction fun k => hn ⟨h, x, hx, k⟩, ← hs]
  · rw [if_neg h] at hs ⊢; exact adds_open l m s (by rw [hf]; exact eq_false_of_ne_true h) hs
theorem many_ok {all : Bool} {p : List View} : ∀ (rs : List (R (List Ob))) (m : List Ob) (s : St), s.frozen = p.any (isBase all) → (s.ps = if p.any (isBase all) = true then known all p else firstItems obEq m) →
    (∀ r ∈ rs, ∃ l, r = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p)) →
    rs.foldlM (fun s r => do s.adds (← r)) s = (.ok { s with ps := if p.any (isBase all) = true then known all p else firstItems obEq (m ++ occ (.many rs)) } : R St)
  | [], m, s, _, hs, _ => by simp only [occ, List.flatMap_nil, List.append_nil]; rw [← hs]; rfl
  | r :: rs, m, s, hf, hs, h => by
    obtain ⟨l, rfl, hn⟩ := h _ (List.mem_cons_self ..)
    rw [List.foldlM_cons]
    show (s.adds l >>= _) = _
    rw [adds_step m l s hf hs hn]
    show List.foldlM _ _ rs = _
    rw [many_ok rs (m ++ l) { s with ps := if p.any (isBase all) = true then known all p else firstItems obEq (m ++ l) } hf rfl fun r hr => h r (List.mem_cons_of_mem _ hr)]
    simp [occ]
theorem many_err {all : Bool} {p : List View} (a : List (R (List Ob))) (r : R (List Ob)) (b : List (R (List Ob))) (e : Er) (s : St) (hf : s.frozen = p.any (isBase all)) (hs : s.ps = known all p)
    (h : ∀ r ∈ a, ∃ l, r = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p)) (he : r = .error e ∨ ∃ l, r = .ok l ∧ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p) ∧ e = noAppend) :
    (a ++ r :: b).foldlM (fun s r => do s.adds (← r)) s = (.error e : R St) := by
  have hs' : s.ps = if p.any (isBase all) = true then known all p else firstItems obEq (p.flatMap occ) := by
    split
    · exact hs
    · rename_i h; rw [hs, known_open _ _ (eq_false_of_ne_true h)]
  rw [List.foldlM_append, many_ok a _ s hf hs' h]
  rw [okB, List.foldlM_cons]
  rcases he with rfl | ⟨l, rfl, ⟨h1, h2⟩, rfl⟩
  · rfl
  · show (St.adds _ l >>= _) = _
    rw [adds_new l _ (by show s.frozen = true; rw [hf, h1]) (by simpa [h1] using h2)]; rfl
theorem inv_ps {enforce all : Bool} {p : List View} {s : St} (h : Inv E enforce all p s) : s.ps = if p.any (isBase all) = true then known all p else firstItems obEq (p.flatMap occ) := by
  split
  · exact h.ps
  · rename_i k; rw [h.ps, known_open _ _ (eq_false_of_ne_true k)]
theorem step_err {enforce all : Bool} {p : List View} {s : St} (h : Inv E enforce all p s) (v : View) (e : Er) (hF : Fault E enforce all p v e) : step E enforce all s v = .error e := by
  cases v with
  | skip => exact hF.elim
  | base ps => exact hF.elim
  | sub u ps => obtain ⟨⟨h1, h2⟩, rfl⟩ := hF; exact adds_new ps _ (by show s.frozen = true; rw [h.frozen, h1]) (by show ∃ x ∈ ps, x ∉ s.ps; rw [h.ps]; exact h2)
  | many rs => obtain ⟨a, r, b, rfl, h1, h2⟩ := hF; exact many_err a r b e s h.frozen h.ps h1 h2
  | param t =>
    obtain ⟨h1, h2⟩ := hF
    have h1' : t ∉ s.ps := by rw [h.ps]; exact h1
    unfold step; dsimp only; rw [if_neg h1']
    have hd : (E.dflt (paramId t)).isSome = hasDefault E t := rfl
    have hadd : ∀ s' : St, s'.ps = s.ps → s'.frozen = s.frozen → p.any (isBase all) = true → s'.add t = .error noAppend := fun s' e1 e2 e3 => by
      unfold St.add; rw [e1, if_neg h1', e2, h.frozen, e3]; rfl
    rcases h2 with ⟨h2, h3, h4, rfl⟩ | ⟨h2, h3, h4, rfl⟩ | ⟨h2, h3, rfl⟩
    · rw [if_pos h2, hd, if_pos ⟨h.tvt.2 h4, h3⟩]
    · rw [if_pos h2, hd, if_neg (by simp [h3]), if_pos ⟨by simp [h3], h.dflt.2 ⟨h2, h4⟩⟩]
    · by_cases he : enforce = true
      · rw [if_pos he, hd, if_neg fun k => h2 ⟨he, .inl ⟨k.2, h.tvt.1 k.1⟩⟩, if_neg fun k => h2 ⟨he, .inr ⟨eq_false_of_ne_true k.1, (h.dflt.1 k.2).2⟩⟩]; exact hadd _ rfl rfl h3
      · rw [if_neg he]; exact hadd _ rfl rfl h3
theorem step_ok {enforce all : Bool} {p : List View} {s : St} (h : Inv E enforce all p s) (v : View) (hF : ∀ e, ¬ Fault E enforce all p v e) : ∃ s', step E enforce all s v = .ok s' ∧ Inv E enforce all (p ++ [v]) s' := by
  have hk := inv_ps E h
  have tv : (∀ ps, v ≠ .sub true ps) → (TvtSeen (p ++ [v]) ↔ TvtSeen p) := fun h1 => by rw [tvtSeen_snoc]; exact ⟨fun k => k.resolve_right fun ⟨ps, e⟩ => h1 ps e, .inl⟩
  cases v with
  | skip =>
    refine ⟨s, rfl, inv_adds E h .skip rfl (fun _ e => by cases e) s rfl rfl (by rw [tv fun _ e => by cases e]; exact h.tvt) ?_⟩
    rw [known_snoc _ _ _ rfl, hk]; simp [occ]
  | sub u ps =>
    have h1 := adds_step (all := all) (p := p) (p.flatMap occ) ps { s with tvt := s.tvt || u } h.frozen hk fun k => hF _ ⟨k, rfl⟩
    refine ⟨_, h1, inv_adds E h (.sub u ps) rfl (fun _ e => by cases e) _ rfl rfl ?_ ?_⟩
    · rw [tvtSeen_snoc, ← h.tvt]; cases u <;> simp
    · rw [known_snoc _ _ _ rfl]; rfl
  | many rs =>
    have hg : ∀ r ∈ rs, ∃ l, r = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p) := by
      apply Classical.byContradiction; intro hc
      have : ∃ a r b, rs = a ++ r :: b ∧ (∀ s ∈ a, ∃ l, s = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p)) ∧ ¬ ∃ l, r = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p) := by
        clear hF tv
        induction rs with
        | nil => exact absurd (fun r hr => by cases hr) hc
        | cons r rs ih =>
          by_cases hr : ∃ l, r = .ok l ∧ ¬ (p.any (isBase all) = true ∧ ∃ x ∈ l, x ∉ known all p)
          · obtain ⟨a, r', b, rfl, h1, h2⟩ := ih fun k => hc fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hr) (k q)
            exact ⟨r :: a, r', b, rfl, fun q hq => (List.mem_cons.1 hq).elim (fun e => e ▸ hr) (h1 q), h2⟩
          · exact ⟨[], r, rs, rfl, fun _ hq => (by cases hq), hr⟩
      obtain ⟨a, r, b, rfl, h1, h2⟩ := this
      cases r with
      | error e => exact hF e ⟨a, _, b, rfl, h1, .inl rfl⟩
      | ok l => exact hF noAppend ⟨a, _, b, rfl, h1, .inr ⟨l, rfl, Classical.byContradiction fun k => h2 ⟨l, rfl, k⟩, rfl⟩⟩
    refine ⟨_, many_ok rs (p.flatMap occ) s h.frozen hk hg, inv_adds E h (.many rs) rfl (fun _ e => by cases e) _ rfl rfl ?_ ?_⟩
    · rw [tv fun _ e => by cases e]; exact h.tvt
    · rw [known_snoc _ _ _ rfl]
  | base ps =>
    have hd : Inv E enforce all p s → (DfltSeen E all (p ++ [.base ps]) ↔ DfltSeen E all p) := fun _ => by rw [dfltSeen_snoc]; exact ⟨fun k => k.resolve_right fun ⟨t, e, _⟩ => (by cases e), .inl⟩
    cases all with
    | true =>
      have h0 : ∀ q : List View, q.any (isBase true) = false := fun q => List.any_eq_false.2 fun v _ => by cases v <;> simp [isBase]
      have h1 := adds_step (all := true) (p := p) (p.flatMap occ) ps s h.frozen hk fun k => by rw [h0] at k; cases k.1
      refine ⟨_, h1, inv_adds E h (.base ps) rfl (fun _ e => by cases e) _ rfl rfl ?_ ?_⟩
      · rw [tv fun _ e => by cases e]; exact h.tvt
      · rw [known_snoc _ _ _ rfl]; rfl
    | false =>
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_⟩⟩
      · unfold known; rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]; rfl
      · rw [List.any_append]; simp [isBase]
      · rw [tv fun _ e => by cases e]; exact h.tvt
      · rw [hd h]; exact h.dflt
  | param t =>
    have hv : TvtSeen (p ++ [.param t]) ↔ TvtSeen p := tv fun _ e => by cases e
    have hocc : known all p = (if p.any (isBase all) = true then known all p else firstItems obEq (p.flatMap occ)) := by rw [← hk, h.ps]
    by_cases ht : t ∈ known all p
    · refine ⟨s, by unfold step; dsimp only; rw [if_pos (by rw [h.ps]; exact ht)], ?_, ?_, ?_, ?_⟩
      · rw [known_snoc _ _ _ rfl, h.ps]; split
        · rfl
        · rename_i k; rw [if_neg k] at hocc; rw [show occ (.param t) = [t] from rfl, first_snoc, ← hocc, if_pos ht]
      · rw [h.frozen, List.any_append]; simp [isBase]
      · rw [hv]; exact h.tvt
      · rw [h.dflt, dfltSeen_snoc]; exact and_congr_right fun _ => ⟨.inl, fun k => k.resolve_right fun ⟨t', e, _, k⟩ => by cases e; exact k ht⟩
    · have ht' : t ∉ s.ps := by rw [h.ps]; exact ht
      have h1 : ¬ (enforce = true ∧ (hasDefault E t = true ∧ TvtSeen p ∨ hasDefault E t = false ∧ DfltSeen E all p)) := by
        rintro ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
        · exact hF _ ⟨ht, .inl ⟨h1, h2, h3, rfl⟩⟩
        · exact hF _ ⟨ht, .inr (.inl ⟨h1, h2, h3, rfl⟩)⟩
      have h2 : p.any (isBase all) = false := eq_false_of_ne_true fun k => hF _ ⟨ht, .inr (.inr ⟨h1, k, rfl⟩)⟩
      have hp : s.ps ++ [t] = known all (p ++ [.param t]) := by
        rw [known_snoc _ _ _ rfl, if_neg (by simp [h2]), show occ (.param t) = [t] from rfl, first_snoc, ← known_open _ _ h2, if_neg ht, h.ps]
      have hadd : ∀ s' : St, s'.ps = s.ps → s'.frozen = s.frozen → s'.add t = .ok { s' with ps := s.ps ++ [t] } := fun s' e1 e2 => by
        unfold St.add; rw [e1, if_neg ht', e2, h.frozen, h2]; rfl
      have hd : (E.dflt (paramId t)).isSome = hasDefault E t := rfl
      have hz : s.frozen = (p ++ [View.param t]).any (isBase all) := by rw [h.frozen, List.any_append]; simp [isBase]
      unfold step; dsimp only; rw [if_neg ht', hd]
      by_cases he : enforce = true
      · rw [if_pos he, if_neg fun k => h1 ⟨he, .inl ⟨k.2, h.tvt.1 k.1⟩⟩, if_neg fun k => h1 ⟨he, .inr ⟨eq_false_of_ne_true k.1, (h.dflt.1 k.2).2⟩⟩]
        refine ⟨_, hadd _ rfl rfl, hp, hz, by rw [hv]; exact h.tvt, ?_⟩
        show (s.dflt || hasDefault E t) = true ↔ _
        rw [Bool.or_eq_true, h.dflt, dfltSeen_snoc]
        exact ⟨fun k => ⟨he, k.elim (fun k => .inl k.2) fun k => .inr ⟨t, rfl, k, ht⟩⟩, fun k => k.2.elim (fun q => .inl ⟨he, q⟩) fun ⟨t', e, q, _⟩ => by cases e; exact .inr q⟩
      · rw [if_neg he]
        refine ⟨_, hadd _ rfl rfl, hp, hz, by rw [hv]; exact h.tvt, ?_⟩
        show s.dflt = true ↔ _
        rw [h.dflt]; exact ⟨fun k => absurd k.1 he, fun k => absurd k.1 he⟩
theorem fold_ok (enforce all : Bool) (p : List View) : NoFault E enforce all p → ∃ s, p.foldlM (step E enforce all) {} = .ok s ∧ Inv E enforce all p s := by
  induction p using snocInd with
  | h0 => exact fun _ => ⟨{}, rfl, rfl, rfl, by simp [TvtSeen], by simp [DfltSeen]⟩
  | h1 p v ih =>
    intro h
    obtain ⟨s, h1, h2⟩ := ih fun u v' w e k => h u v' (w ++ [v]) e (by rw [k]; simp)
    obtain ⟨s', h3, h4⟩ := step_ok E h2 v fun e => h p v [] e rfl
    refine ⟨s', ?_, h4⟩
    rw [List.foldlM_append, h1, okB, List.foldlM_cons, h3]; rfl
theorem collectV_iff (enforce all : Bool) (l : List View) (r : R (List Ob)) : CollectVIs E enforce all l r ↔ r = collectV E enforce all l := by
  have hok : NoFault E enforce all l → collectV E enforce all l = .ok (known all l) := fun h => by
    obtain ⟨s, h1, h2⟩ := fold_ok E enforce all l h; unfold collectV; rw [h1, ← h2.ps]; rfl
  have herr : ∀ p v q e, l = p ++ v :: q → NoFault E enforce all p → Fault E enforce all p v e → collectV E enforce all l = .error e := fun p v q e hl h hF => by
    obtain ⟨s, h1, h2⟩ := fold_ok E enforce all p h
    unfold collectV; rw [hl, List.foldlM_append, h1, okB, List.foldlM_cons, step_err E h2 v e hF]; rfl
  unfold CollectVIs
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h : NoFault E enforce all l
    · rw [h1 h, hok h]
    · have : ∃ p v q e, l = p ++ v :: q ∧ NoFault E enforce all p ∧ Fault E enforce all p v e := by
        clear h1 h2 hok herr
        induction l using snocInd with
        | h0 => exact absurd (fun u v w e k => by simp at k) h
        | h1 l v ih =>
          by_cases hl : NoFault E enforce all l
          · by_cases hv : ∃ e, Fault E enforce all l v e
            · obtain ⟨e, he⟩ := hv; exact ⟨l, v, [], e, rfl, hl, he⟩
            · refine absurd (fun u v' w e k => ?_) h
              rcases split_snoc _ _ _ _ _ k with ⟨w', rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
              · exact hl u v' w' e rfl
              · exact fun he => hv ⟨e, he⟩
          · obtain ⟨p, v', q, e, rfl, h1, h2⟩ := ih hl; exact ⟨p, v', q ++ [v], e, by simp, h1, h2⟩
      obtain ⟨p, v, q, e, hl, h3, h4⟩ := this
      rw [h2 p v q e hl h3 h4, herr p v q e hl h3 h4]
  · rintro rfl; exact ⟨hok, herr⟩

/-! ### The row -/

/-- `_collect_type_parameters(l, enforce_default_ordering=enforce, validate_all=all)`. -/
def CollectIs (i : CollIn) (r : R (List Ob)) : Prop := CollectVIs E i.1 i.2.1 (i.2.2.map fun a => (view E a).1) r
theorem views_map : ∀ l, views E l = l.map (view E)
  | [] => rfl
  | a :: l => by rw [views, views_map l]; rfl
theorem collectE : OnlyP (CollectIs E) (fun i => collect E i.1 i.2.1 i.2.2) := fun i r => by
  unfold CollectIs collect; rw [collectV_iff]; dsimp only; rw [views_map, List.map_map]; rfl
/-- What an argument gives: a class nothing; a tuple what the function gives for each item alone; a type parameter itself; an alias of typing its `__parameters__`, which are what the function gives for its arguments. -/
def ViewsAre : Prop := (∀ n, (view E (.cls n)).1 = .skip) ∧ (∀ l, (view E (.tup l)).1 = .many (l.map fun x => collect E true false [x])) ∧ (∀ n, (view E (.tv n)).1 = .param (.tv n) ∧ (view E (.ps n)).1 = .param (.ps n) ∧ (view E (.tvt n)).1 = .param (.tvt n)) ∧
  (∀ k o l n i ps, collect E (isGP o) false l = .ok ps → (k ≠ .unpack ∨ l.length = 1) → (view E (.gen k o l n i)).1 = if isGP o then .base ps else .sub (isUnpackedTvt (.gen k o l n i)) ps) ∧
  (∀ o m ps, collect E (isGP o) false [o] = .ok ps → isGP o = false → (view E (.ann o m)).1 = .sub false ps)
theorem view_gen (k : Kind) (o : Ob) (l : List Ob) (n : Option String) (i : Bool) : (view E (.gen k o l n i)).1 = (let ps := match collect E (isGP o) false l with | .ok l => l | .error _ => []
    if isGP o then View.base ps else if k = .unpack ∧ l.length ≠ 1 then .many [.error ("AssertionError", [])] else .sub (k = .unpack && (match l with | [.tvt _] => true | _ => false)) ps) := rfl
theorem viewsAre : ViewsAre E := by
  refine ⟨fun _ => rfl, fun l => ?_, fun _ => ⟨rfl, rfl, rfl⟩, fun k o l n i ps h hk => ?_, fun o m ps h ho => ?_⟩
  · rw [view, views_map, List.map_map]; rfl
  · rw [view_gen, h]; dsimp only
    by_cases hg : isGP o = true
    · rw [if_pos hg, if_pos hg]
    · rw [if_neg hg, if_neg hg, if_neg fun q => (hk.elim (fun h => h q.1) fun h => q.2 h)]
      match l with
      | [] => cases k <;> rfl
      | [a] => cases k <;> cases a <;> rfl
      | a :: b :: l => cases k <;> cases a <;> rfl
  · rw [view]; unfold collect at h; rw [views_map] at h; dsimp only; rw [show [(view E o).1] = List.map (·.1) (List.map (view E) [o]) from rfl, h, ho]; rfl
def tT : Ob := .tv 1
def sT : Ob := .tv 2
def dT : Ob := .tv 7
def gI (o : Ob) (l : List Ob) : Ob := .gen .plain o l none true
/-- Wrong: in the order of the last appearance; a parameter twice; only bare parameters; the arguments of a `Generic[...]` are added to the rest; the first `Generic[...]` stays; no order of defaults; a default may follow a TypeVarTuple; the order is asked also inside of an alias; `validate_all` is not looked at; a new parameter after a `Generic[...]` is added; a tuple is passed over. -/
theorem collectWrong : let S := CollectIs E0; let f := fun (i : CollIn) => collect E0 i.1 i.2.1 i.2.2; let flat := fun (i : CollIn) => i.2.2.flatMap fun a => occ (view E0 a).1
    ¬ OnlyP S (fun i => do let _ ← f i; pure (firstItems obEq (flat i).reverse).reverse) ∧ ¬ OnlyP S (fun i => do let _ ← f i; pure (flat i)) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.filter isParam)) ∧ ¬ OnlyP S (fun i => f (i.1, true, i.2.2)) ∧
    ¬ OnlyP S (fun i => match i.2.2.find? (genOf [generic, protocol]) with | some a => f (i.1, i.2.1, [a]) | none => f i) ∧ ¬ OnlyP S (fun i => f (false, i.2)) ∧ ¬ OnlyP S (fun i => match f i with | .error _ => f (false, i.2) | r => r) ∧ ¬ OnlyP S (fun i => do let _ ← f i; f (i.1, i.2.1, flat i)) ∧
    ¬ OnlyP S (fun i => f (i.1, false, i.2.2)) ∧ ¬ OnlyP S (fun i => match f i with | .error ("AttributeError", _) => .ok (firstItems obEq (flat i)) | r => r) ∧ ¬ OnlyP S (fun i => f (i.1, i.2.1, i.2.2.filter fun a => match a with | .tup _ => false | _ => true)) := by
  have h : ∀ (i : CollIn) (g : CollIn → R (List Ob)), g i ≠ collect E0 i.1 i.2.1 i.2.2 → ¬ OnlyP (CollectIs E0) g := fun i g hg => notOnlyP (collectE E0) i hg
  exact ⟨h (true, false, [tT, sT, tT]) _ (by decide +kernel), h (true, false, [tT, tT]) _ (by decide +kernel), h (true, false, [gI listT [tT]]) _ (by decide +kernel), h (true, false, [sT, gI generic [tT, sT]]) _ (by decide +kernel), h (true, false, [gI generic [tT], gI generic [sT]]) _ (by decide +kernel), h (true, false, [dT, tT]) _ (by decide +kernel),
    h (true, false, [unpackT, dT]) _ (by decide +kernel), h (true, false, [gI listT [dT], tT]) _ (by decide +kernel), h (true, true, [sT, gI generic [tT]]) _ (by decide +kernel), h (true, false, [gI generic [tT], sT]) _ (by decide +kernel), h (true, false, [.tup [tT]]) _ (by decide +kernel)⟩
/-- Without a `Generic[...]` base, or with `validate_all`, a result has each parameter of the arguments once, and nothing else. -/
theorem collectOnce (i : CollIn) (ps : List Ob) (h : collect E i.1 i.2.1 i.2.2 = .ok ps) (hb : ∀ a ∈ i.2.2, isBase i.2.1 (view E a).1 = false) : ps = firstItems obEq (i.2.2.flatMap fun a => occ (view E a).1) ∧ ∀ x, x ∈ ps ↔ ∃ a ∈ i.2.2, x ∈ occ (view E a).1 := by
  have h1 := (collectE E i (.ok ps)).2 h.symm
  have h2 : NoFault E i.1 i.2.1 (i.2.2.map fun a => (view E a).1) := by
    intro p v q e hl hF
    have : ∃ p v q e, (i.2.2.map fun a => (view E a).1) = p ++ v :: q ∧ NoFault E i.1 i.2.1 p ∧ Fault E i.1 i.2.1 p v e := by
      apply Classical.byContradiction; intro hc
      have hall : ∀ n, ∀ p v q e, p.length < n → (i.2.2.map fun a => (view E a).1) = p ++ v :: q → ¬ Fault E i.1 i.2.1 p v e := by
        intro n; induction n with
        | zero => intro p v q e h; omega
        | succ n ih => intro p v q e hn hl hF; exact hc ⟨p, v, q, e, hl, fun u v' w e' k => ih u v' (w ++ v :: q) e' (by rw [k] at hn; simp at hn; omega) (by rw [hl, k]; simp), hF⟩
      exact hall (p.length + 1) p v q e (by omega) hl hF
    obtain ⟨p, v, q, e, k1, k2, k3⟩ := this
    have := h1.2 p v q e k1 k2 k3; cases this
  have h3 := h1.1 h2; cases h3
  have h4 : known i.2.1 (i.2.2.map fun a => (view E a).1) = firstItems obEq (i.2.2.flatMap fun a => occ (view E a).1) := by
    rw [known_open _ _ (List.any_eq_false.2 fun v hv => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv; simp [hb a ha]), List.flatMap_map]
  exact ⟨h4, fun x => by rw [h4, mem_first, List.mem_flatMap]⟩
def CollectRow : Prop := (∀ E : Env, OnlyP (CollectIs E) (fun i => collect E i.1 i.2.1 i.2.2) ∧ ViewsAre E ∧ ∀ (i : CollIn) (ps : List Ob), collect E i.1 i.2.1 i.2.2 = .ok ps → (∀ a ∈ i.2.2, isBase i.2.1 (view E a).1 = false) →
  ps = firstItems obEq (i.2.2.flatMap fun a => occ (view E a).1) ∧ ∀ x, x ∈ ps ↔ ∃ a ∈ i.2.2, x ∈ occ (view E a).1) ∧ (type_of% collectWrong)
theorem collectRow_proven : CollectRow := ⟨fun E => ⟨collectE E, viewsAre E, collectOnce E⟩, collectWrong⟩
end PyLean.CoreLibs.TypingMod
