import PyLean.CoreLibs.TypingMod.Rows19
import PyLean.CoreLibs.TypingMod.TDict

/-! What the registry names for Lib/typing.py, twentieth part: `TypedDict`. -/

namespace PyLean.CoreLibs.TypingMod

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env)

/-! ### `_get_typeddict_qualifiers` -/

/-- The qualifiers of an annotation, from the outside: none for Annotated, which is passed through; Required, NotRequired and ReadOnly each give one and are passed through if they have one argument; with another number of arguments the generator ends, after the qualifier, with a ValueError; anything else ends the list. -/
inductive Quals : Ob → Qs → Prop
  | ann {t a m l} : getOrigin E t = .form "Annotated" → getArgs t = a :: m → Quals a l → Quals t l
  | qual {t a l e s} : s ∈ ["Required", "NotRequired", "ReadOnly"] → getOrigin E t = .form s → getArgs t = [a] → Quals a (l, e) → Quals t (s :: l, e)
  | none {t s} : s ∈ ["Required", "NotRequired", "ReadOnly"] → getOrigin E t = .form s → getArgs t = [] → Quals t ([s], some ("ValueError", cs "not enough values to unpack (expected 1, got 0)"))
  | many {t s} : s ∈ ["Required", "NotRequired", "ReadOnly"] → getOrigin E t = .form s → 1 < (getArgs t).length → Quals t ([s], some ("ValueError", cs "too many values to unpack (expected 1, got " ++ cs (toString (getArgs t).length) ++ cs ")"))
  | stop {t} : getOrigin E t ≠ .form "Annotated" ∨ getArgs t = [] → (∀ s ∈ ["Required", "NotRequired", "ReadOnly"], getOrigin E t ≠ .form s) → Quals t ([], none)
theorem depths_mem : ∀ {l : List Ob} {a : Ob}, a ∈ l → depth a ≤ depths l
  | b :: l, a, h => by
    rw [depths]; rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := depths_mem h; omega
theorem depth_pos : ∀ t : Ob, 0 < depth t := fun t => by cases t <;> simp [depth]
theorem form_args {t : Ob} {s : String} {a : Ob} {l : List Ob} (h : getOrigin E t = .form s) (k : getArgs t = a :: l) : depth a < depth t := by
  cases t with
  | ann o m => simp only [getArgs, List.cons.injEq] at k; rw [← k.1, depth]; omega
  | gen c o l' n i =>
    have ho : o = .form s := h
    have : getArgs (.gen c o l' n i) = l' := by rw [getArgs, ho]; rfl
    rw [this] at k; rw [depth, k, depths]; omega
  | ga o l' b =>
    have ho : o = .form s := h
    have : getArgs (.ga o l' b) = l' := by rw [getArgs, ho]; rfl
    rw [this] at k; rw [depth, k, depths]; omega
  | union l' => simp only [getArgs] at k; rw [depth, k, depths]; omega
  | _ => simp [getArgs] at k
theorem quals_sound : ∀ (n : Nat) (t : Ob), depth t ≤ n → Quals E t (qualsF E n t)
  | 0, t, h => absurd (depth_pos t) (by omega)
  | n + 1, t, h => by
    have hr : ∀ {s a l}, getOrigin E t = .form s → getArgs t = a :: l → Quals E a (qualsF E n a) := fun h1 h2 => quals_sound n _ (by have := form_args E h1 h2; omega)
    have hn : ∀ s ∈ ["Required", "NotRequired", "ReadOnly"], getOrigin E t = .form s → Quals E t (match unpackOne (getArgs t) with | .ok a => let r := qualsF E n a; (s :: r.1, r.2) | .error e => ([s], some e)) := by
      intro s hs h1
      match h2 : getArgs t with
      | [] => exact .none hs h1 h2
      | [a] => exact .qual hs h1 h2 (hr h1 h2)
      | a :: b :: l => have := Quals.many (E := E) hs h1 (by rw [h2]; simp); rw [h2] at this; exact this
    rw [qualsF]; dsimp only; split
    · rename_i h1; split
      · rename_i h2; exact .ann h1 h2 (hr h1 h2)
      · rename_i h2; exact .stop (.inr h2) (by intro s hs e; rw [h1] at e; cases e; simp at hs)
    · rename_i h1; exact hn _ (by simp) h1
    · rename_i h1; exact hn _ (by simp) h1
    · rename_i h1; exact hn _ (by simp) h1
    · rename_i h1 h2 h3 h4
      refine .stop (.inl h1) ?_
      intro s hs e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact h2 e
      · exact h3 e
      · exact h4 e
theorem quals_uniq {t : Ob} {l l' : Qs} (h : Quals E t l) : Quals E t l' → l = l' := by
  induction h generalizing l' with
  | ann h1 h2 _ ih => intro k; cases k with
    | ann k1 k2 k3 => rw [h2] at k2; cases k2; exact ih k3
    | qual ks k1 | none ks k1 | many ks k1 => rw [h1] at k1; cases k1; simp at ks
    | stop k1 _ => rcases k1 with k1 | k1; exact absurd h1 k1; rw [h2] at k1; cases k1
  | qual hs h1 h2 _ ih => intro k; cases k with
    | ann k1 => rw [h1] at k1; cases k1; simp at hs
    | qual _ k1 k2 k3 => rw [h1] at k1; cases k1; rw [h2] at k2; cases k2; cases ih k3; rfl
    | none _ _ k2 => rw [h2] at k2; cases k2
    | many _ _ k2 => rw [h2] at k2; simp at k2
    | stop _ k2 => exact absurd h1 (k2 _ hs)
  | none hs h1 h2 => intro k; cases k with
    | ann k1 => rw [h1] at k1; cases k1; simp at hs
    | qual _ k1 k2 k3 => rw [h2] at k2; cases k2
    | none _ k1 => rw [h1] at k1; cases k1; rfl
    | many _ _ k2 => rw [h2] at k2; simp at k2
    | stop _ k2 => exact absurd h1 (k2 _ hs)
  | many hs h1 h2 => intro k; cases k with
    | ann k1 => rw [h1] at k1; cases k1; simp at hs
    | qual _ k1 k2 k3 => rw [k2] at h2; simp at h2
    | none _ _ k2 => rw [k2] at h2; simp at h2
    | many _ k1 => rw [h1] at k1; cases k1; rfl
    | stop _ k2 => exact absurd h1 (k2 _ hs)
  | stop h1 h2 => intro k; cases k with
    | ann k1 k2 => rcases h1 with h1 | h1; exact absurd k1 h1; rw [h1] at k2; cases k2
    | qual ks k1 | none ks k1 | many ks k1 => exact absurd k1 (h2 _ ks)
    | stop => rfl
theorem qualsE : OnlyP (Quals E) (qualsR E) := fun t r => ⟨fun h => quals_uniq E h (quals_sound E _ t (Nat.le_refl _)), fun h => h ▸ quals_sound E _ t (Nat.le_refl _)⟩

/-! ### `_TypedDictMeta.__new__` -/

/-- Required: with Required; else not with NotRequired; else if `total` is true. -/
def ReqIs (total : R Bool) (t : Ob) : Prop := "Required" ∈ quals E t ∨ ("NotRequired" ∉ quals E t ∧ total = .ok true)
theorem reqE (total : R Bool) (t : Ob) : isReq E total t = true ↔ ReqIs E total t := by
  unfold isReq ReqIs; split <;> rename_i h
  · simp [h]
  · split <;> rename_i h2 <;> simp [h, h2]
/-- What the bases say of the name `k`. Required: a base has it as required and not as optional, and no later base as optional. Optional: a base has it so, and no later base as required. Read-only, mutable: any base has it so. -/
def Inherits (bs : List TB) (k : PStr) (s : K4) : Prop :=
  (s.req k = true ↔ ∃ u b w, bs = u ++ b :: w ∧ b.keys.req k = true ∧ b.keys.opt k = false ∧ ∀ c ∈ w, c.keys.opt k = false) ∧ (s.opt k = true ↔ ∃ u b w, bs = u ++ b :: w ∧ b.keys.opt k = true ∧ ∀ c ∈ w, c.keys.req k = false) ∧
  (s.ro k = true ↔ ∃ b ∈ bs, b.keys.ro k = true) ∧ (s.mu k = true ↔ ∃ b ∈ bs, b.keys.mu k = true)
/-- The last item for which `P` holds, all later ones with `Q`. -/
theorem last_step {P Q : TB → Prop} (bs : List TB) (b : TB) : (∃ u c w, bs ++ [b] = u ++ c :: w ∧ P c ∧ ∀ d ∈ w, Q d) ↔ P b ∨ ((∃ u c w, bs = u ++ c :: w ∧ P c ∧ ∀ d ∈ w, Q d) ∧ Q b) := by
  constructor
  · rintro ⟨u, c, w, h, h1, h2⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', d, rfl⟩
    · obtain ⟨-, h⟩ := List.append_inj' h rfl; cases h; exact .inl h1
    · rw [List.concat_eq_append] at h h2; have h' : bs ++ [b] = (u ++ c :: w') ++ [d] := by rw [h]; simp
      obtain ⟨h4, h5⟩ := List.append_inj' h' rfl; cases h5; subst h4
      exact .inr ⟨⟨u, c, w', rfl, h1, fun x hx => h2 x (by simp [hx])⟩, h2 b (by simp)⟩
  · rintro (h | ⟨⟨u, c, w, rfl, h1, h2⟩, h3⟩)
    · exact ⟨bs, b, [], rfl, h, by simp⟩
    · exact ⟨u, c, w ++ [b], by simp, h1, fun x hx => by rcases List.mem_append.1 hx with hx | hx; exact h2 x hx; rw [List.mem_singleton.1 hx]; exact h3⟩
theorem inherits (k : PStr) (bs : List TB) : Inherits bs k (bs.foldl baseStep {}) := by
  have key : ∀ r : List TB, Inherits r.reverse k (r.reverse.foldl baseStep {}) := by
    intro r; induction r with
    | nil => unfold Inherits; simp
    | cons b r ih =>
      rw [List.reverse_cons, List.foldl_append]; generalize r.reverse = l at ih; obtain ⟨h1, h2, h3, h4⟩ := ih
      have e1 := last_step (P := fun b => b.keys.req k = true ∧ b.keys.opt k = false) (Q := fun b => b.keys.opt k = false) l b
      have e2 := last_step (P := fun b => b.keys.opt k = true) (Q := fun b => b.keys.req k = false) l b
      simp only [and_assoc] at e1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e1, ← h1]; show ((_ || _) && !_) = true ↔ _; cases (l.foldl baseStep {}).req k <;> cases b.keys.req k <;> cases b.keys.opt k <;> simp
      · rw [e2, ← h2]; show ((_ && !_) || _) = true ↔ _; cases (l.foldl baseStep {}).opt k <;> cases b.keys.req k <;> cases b.keys.opt k <;> simp
      · show (_ || _) = true ↔ _; rw [Bool.or_eq_true, h3]; simp [or_comm, List.mem_append, or_and_right, exists_or]
      · show (_ || _) = true ↔ _; rw [Bool.or_eq_true, h4]; simp [or_comm, List.mem_append, or_and_right, exists_or]
  simpa using key bs.reverse
/-- An own annotation that is an exception: that of its qualifiers, or, with neither Required nor NotRequired, that of the truth of `total`; else a TypeError if it is read-only and its name is one that a base has as mutable. -/
def Clashes (total : R Bool) (s : K4) (p : PStr × Ob) (e : Er) : Prop :=
  (qualsR E p.2).2 = some e ∨ ((qualsR E p.2).2 = none ∧ "Required" ∉ quals E p.2 ∧ "NotRequired" ∉ quals E p.2 ∧ total = .error e) ∨
  ((qualsR E p.2).2 = none ∧ ("Required" ∈ quals E p.2 ∨ "NotRequired" ∈ quals E p.2 ∨ ∃ b, total = .ok b) ∧ "ReadOnly" ∈ quals E p.2 ∧ s.mu p.1 = true ∧ e = ("TypeError", cs "Cannot override mutable key " ++ E.sRep p.1 ++ cs " with read-only key"))
theorem keyErrE (total : R Bool) (t : Ob) (e : Er) : keyErr E total t = some e ↔ (qualsR E t).2 = some e ∨ ((qualsR E t).2 = none ∧ "Required" ∉ quals E t ∧ "NotRequired" ∉ quals E t ∧ total = .error e) := by
  unfold keyErr; cases (qualsR E t).2 with
  | some x => simp
  | none =>
    cases total with
    | ok b => simp
    | error x => by_cases h1 : "Required" ∈ quals E t <;> by_cases h2 : "NotRequired" ∈ quals E t <;> simp [h1, h2]
theorem keyErrN (total : R Bool) (t : Ob) : keyErr E total t = none ↔ (qualsR E t).2 = none ∧ ("Required" ∈ quals E t ∨ "NotRequired" ∈ quals E t ∨ ∃ b, total = .ok b) := by
  unfold keyErr; cases (qualsR E t).2 with
  | some x => simp
  | none =>
    cases total with
    | ok b => simp
    | error x => by_cases h1 : "Required" ∈ quals E t <;> by_cases h2 : "NotRequired" ∈ quals E t <;> simp [h1, h2]
def Clash (total : R Bool) (s : K4) (p : PStr × Ob) : Prop := ∃ e, Clashes E total s p e
theorem clashE (total : R Bool) (s : K4) (p : PStr × Ob) (e : Er) : Clashes E total s p e ↔ keyErr E total p.2 = some e ∨ (keyErr E total p.2 = none ∧ "ReadOnly" ∈ quals E p.2 ∧ s.mu p.1 = true ∧ e = ("TypeError", cs "Cannot override mutable key " ++ E.sRep p.1 ++ cs " with read-only key")) := by
  unfold Clashes; rw [keyErrE, keyErrN]; simp only [or_assoc, and_assoc]
theorem noClash {total : R Bool} {s : K4} {p : PStr × Ob} (h : ¬ Clash E total s p) : keyErr E total p.2 = none ∧ ¬ ("ReadOnly" ∈ quals E p.2 ∧ s.mu p.1 = true) := by
  unfold Clash at h; simp only [clashE, not_exists, not_or] at h
  have h1 : keyErr E total p.2 = none := by cases k : keyErr E total p.2 with | none => rfl | some e => exact absurd k (h e).1
  exact ⟨h1, fun k => (h _).2 ⟨h1, k.1, k.2, rfl⟩⟩
/-- The sets after the own annotations, seen from the name `k`: they decide for their names, all else is as before. -/
def OwnIs (total : R Bool) (s : K4) (l : Ns) (k : PStr) (s' : K4) : Prop :=
  (∀ t, (k, t) ∈ l → (s'.req k = true ↔ ReqIs E total t) ∧ (s'.opt k = true ↔ ¬ ReqIs E total t) ∧ (s'.ro k = true ↔ "ReadOnly" ∈ quals E t) ∧ (s'.mu k = true ↔ "ReadOnly" ∉ quals E t)) ∧
  ((∀ p ∈ l, p.1 ≠ k) → s'.req k = s.req k ∧ s'.opt k = s.opt k ∧ s'.ro k = s.ro k ∧ s'.mu k = s.mu k)
theorem stepK (total : R Bool) (s : K4) (p : PStr × Ob) (h : ¬ Clash E total s p) : ∃ s', ownStep E total s p = .ok s' ∧ ∀ k, OwnIs E total s [p] k s' := by
  obtain ⟨a, t⟩ := p; obtain ⟨h0, h⟩ := noClash E h; dsimp only at h0 h
  have hq := reqE E total t
  unfold ownStep; dsimp only; rw [h0]; dsimp only
  cases hr : isReq E total t <;> by_cases ho : "ReadOnly" ∈ quals E t
  · have hm : s.mu a = false := by simpa [ho] using h
    simp only [Bool.false_eq_true, if_false]; rw [if_pos ho, if_neg (by simp [hm])]; refine ⟨_, rfl, fun k => ⟨fun t' ht => ?_, fun hk => ?_⟩⟩
    · cases List.mem_singleton.1 ht; rw [← hq, hr]; simp [add, drop, ho, hm]
    · have := hk _ (.head _); dsimp only at this; simp [add, drop, Ne.symm this]
  · simp only [Bool.false_eq_true, if_false]; rw [if_neg ho]; refine ⟨_, rfl, fun k => ⟨fun t' ht => ?_, fun hk => ?_⟩⟩
    · cases List.mem_singleton.1 ht; rw [← hq, hr]; simp [add, drop, ho]
    · have := hk _ (.head _); dsimp only at this; simp [add, drop, Ne.symm this]
  · have hm : s.mu a = false := by simpa [ho] using h
    simp only [if_true]; rw [if_pos ho, if_neg (by simp [hm])]; refine ⟨_, rfl, fun k => ⟨fun t' ht => ?_, fun hk => ?_⟩⟩
    · cases List.mem_singleton.1 ht; rw [← hq, hr]; simp [add, drop, ho, hm]
    · have := hk _ (.head _); dsimp only at this; simp [add, drop, Ne.symm this]
  · simp only [if_true]; rw [if_neg ho]; refine ⟨_, rfl, fun k => ⟨fun t' ht => ?_, fun hk => ?_⟩⟩
    · cases List.mem_singleton.1 ht; rw [← hq, hr]; simp [add, drop, ho]
    · have := hk _ (.head _); dsimp only at this; simp [add, drop, Ne.symm this]
theorem own_ok (total : R Bool) : ∀ (l : Ns) (s : K4), (l.map (·.1)).Nodup → (∀ p ∈ l, ¬ Clash E total s p) → ∃ s', l.foldlM (ownStep E total) s = .ok s' ∧ ∀ k, OwnIs E total s l k s'
  | [], s, _, _ => ⟨s, rfl, fun k => ⟨fun _ h => (by cases h), fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩⟩
  | (a, t) :: l, s, hn, hc => by
    rw [List.map_cons, List.nodup_cons] at hn; dsimp only at hn
    have hl : ∀ p ∈ l, p.1 ≠ a := fun p hp e => hn.1 (List.mem_map.2 ⟨p, hp, e⟩)
    obtain ⟨s1, e1, h1⟩ := stepK E total s (a, t) (hc _ (.head _))
    have hs : ∀ p ∈ l, s1.mu p.1 = s.mu p.1 := fun p hp => ((h1 p.1).2 (by intro q hq; cases List.mem_singleton.1 hq; exact (hl p hp).symm)).2.2.2
    obtain ⟨s2, e2, h2⟩ := own_ok total l s1 hn.2 fun p hp ⟨e, k⟩ => hc p (.tail _ hp) ⟨e, by unfold Clashes at k ⊢; rwa [hs p hp] at k⟩
    refine ⟨s2, by rw [List.foldlM_cons, e1]; exact e2, fun x => ⟨fun t' ht => ?_, fun hk => ?_⟩⟩
    · rcases List.mem_cons.1 ht with e | ht
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; obtain ⟨x1, x2, x3, x4⟩ := (h2 _).2 hl; rw [x1, x2, x3, x4]; exact (h1 _).1 _ (.head _)
      · exact (h2 x).1 t' ht
    · obtain ⟨x1, x2, x3, x4⟩ := (h2 x).2 fun p hp => hk p (.tail _ hp)
      obtain ⟨y1, y2, y3, y4⟩ := (h1 x).2 (by intro q hq; cases List.mem_singleton.1 hq; exact hk _ (.head _))
      exact ⟨x1.trans y1, x2.trans y2, x3.trans y3, x4.trans y4⟩
theorem own_err (total : R Bool) (l u : Ns) (p : PStr × Ob) (w : Ns) (s : K4) (x : Er) (e : l = u ++ p :: w) (hn : (l.map (·.1)).Nodup) (hu : ∀ q ∈ u, ¬ Clash E total s q) (hp : Clashes E total s p x) :
    l.foldlM (ownStep E total) s = .error x := by
  subst e; rw [List.map_append, List.map_cons, List.nodup_append] at hn
  obtain ⟨s', e', h'⟩ := own_ok E total u s hn.1 hu
  have hm : s'.mu p.1 = s.mu p.1 := ((h' p.1).2 fun q hq k => hn.2.2 q.1 (List.mem_map.2 ⟨q, hq, rfl⟩) p.1 (by simp) k).2.2.2
  rw [List.foldlM_append, e']; show (p :: w).foldlM (ownStep E total) s' = _
  rw [List.foldlM_cons]
  have : ownStep E total s' p = .error x := by
    unfold ownStep; rcases (clashE E total s p x).1 hp with h | ⟨h, h1, h2, h3⟩
    · rw [h]
    · rw [h]; dsimp only; rw [if_pos h1, if_pos (by split <;> exact hm.trans h2), h3]; rfl
  rw [this]; rfl
/-- The `__annotate__` of the class for a format: one dict of the annotations of the bases, in their order, and the own ones after them; the first exception passes. The own ones: what the own function gives, each through `_type_check` unless the format is STRING; without such a function the texts for STRING, the checked ones for VALUE and FORWARDREF, and a NotImplementedError for any other. -/
def TaIs (i : TA × Nat) (r : R Ns) : Prop := After (i.1.bases.mapM id) r fun l => ∀ o, ((∀ f, i.1.own = some f → After f o fun a => (i.2 ≠ 4 → o = checkAll E i.1.module none a) ∧ (¬ i.2 ≠ 4 → o = .ok a)) ∧
    (i.1.own = none → (i.2 = 4 → o = i.1.texts) ∧ (¬ i.2 = 4 → (i.2 = 3 ∨ i.2 = 1 → o = .ok i.1.checked) ∧ (¬ (i.2 = 3 ∨ i.2 = 1) → o = .error ("NotImplementedError", cs (toString i.2)))))) → After o r fun o => ∀ d, DictOf (l.flatten ++ o) d → r = .ok d
theorem taE : OnlyP (TaIs E) (fun i => tdAnnotate E i.1 i.2) := by
  rintro ⟨i, f⟩ r; unfold TaIs tdAnnotate; dsimp only
  have ho : OnlyP (fun (_ : Unit) o => (∀ g, i.own = some g → After g o fun a => (f ≠ 4 → o = checkAll E i.module none a) ∧ (¬ f ≠ 4 → o = .ok a)) ∧
    (i.own = none → (f = 4 → o = i.texts) ∧ (¬ f = 4 → (f = 3 ∨ f = 1 → o = .ok i.checked) ∧ (¬ (f = 3 ∨ f = 1) → o = .error ("NotImplementedError", cs (toString f)))))) (fun _ => ownAnnos E i f) := by
    intro _ o; unfold ownAnnos; cases i.own with
    | none => simp only [reduceCtorEq, false_implies, implies_true, true_and, true_implies]; exact iteC Iff.rfl (iteE ..)
    | some g => simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_implies, and_true]; exact afterC fun a => iteC Iff.rfl Iff.rfl
  refine afterC fun l => (viaE ho () (fun o => After o r _)).trans (afterC fun o => ?_)
  have hf : ∀ (l : List Ns) (h : Ns), l.foldl upd h = upd h l.flatten := by
    intro l; induction l with
    | nil => intro h; rfl
    | cons a l ih => intro h; rw [List.foldl_cons, ih, List.flatten_cons, upd_app]
  simp only [dictE, forall_eq, upd_app, hf]; rfl

/-- `__annotate__` of the class: it is assigned, and for each format it gives what `TaIs` says for the bases, the function and the texts of the class body, the checked annotations and the module of this class. -/
def AnnotateIs (i : TDin) (l : Ns) (a : Option Annot) : Prop := ∃ f, a = some f ∧ ∀ fmt, TaIs E (taOf i l fmt, fmt) (f fmt)
theorem annotateE (i : TDin) (l : Ns) (a : Option Annot) : AnnotateIs E i l a ↔ a = some fun fmt => tdAnnotate E (taOf i l fmt) fmt := by
  unfold AnnotateIs; constructor
  · rintro ⟨f, rfl, h⟩; exact congrArg some (funext fun fmt => (taE E _ _).1 (h fmt))
  · rintro rfl; exact ⟨_, rfl, fun fmt => (taE E _ _).2 rfl⟩
/-- `_TypedDictMeta(...)`. A TypeError for a base that is neither a TypedDict nor Generic, then for `closed` (not None) with `extra_items`, unless repr of `closed` raises; the exceptions of the creation of the class, of the own annotations and of `_type_check` pass, in this order. Then the first own annotation that is an exception by `Clashes` gives it. Else the class: its bases are dict, after Generic if a base is a subclass of it; `__orig_bases__` is that of the class body, or else the tuple of the bases of the statement; the own annotations are those of `_type_check`; `__total__`, `__closed__` and `__extra_items__` are the arguments as they are; `__annotate__` is that of `AnnotateIs`; and each name is in the four sets as `OwnIs` says after what the bases say. -/
def TdIs (i : TDin) (r : R TD) : Prop :=
  ((∃ b ∈ i.bases, b.isTD = false ∧ b.isG = false) → r = .error (TE "cannot inherit from both a TypedDict type and a non-TypedDict base class")) ∧ (¬ (∃ b ∈ i.bases, b.isTD = false ∧ b.isG = false) →
  (i.closed ≠ .none ∧ i.extra ≠ none → After i.closedRep r fun c => r = .error ("TypeError", cs "Cannot combine closed=" ++ c ++ cs " and extra_items")) ∧ (¬ (i.closed ≠ .none ∧ i.extra ≠ none) →
  After i.made r fun _ => After i.own.now r fun own => After (checkAll E i.module i.owner own) r fun l => ∀ s, (∀ k, Inherits i.bases k s) →
    (∀ u p w e, l = u ++ p :: w → (∀ q ∈ u, ∀ e, ¬ Clashes E i.totalB s q e) → Clashes E i.totalB s p e → r = .error e) ∧
    ((∀ p ∈ l, ∀ e, ¬ Clashes E i.totalB s p e) → ∃ d, r = .ok d ∧ (((∃ b ∈ i.bases, b.gen = true) → d.bases = [generic, dictT]) ∧ (¬ (∃ b ∈ i.bases, b.gen = true) → d.bases = [dictT])) ∧ ((∀ v, i.orig = some v → d.orig = v) ∧ (i.orig = none → d.orig = .tup (i.bases.map (·.id)))) ∧
      d.checked = l ∧ d.total = i.total ∧ d.closed = i.closed ∧ d.extra = i.extra ∧ AnnotateIs E i l d.annotate ∧ ∀ k, OwnIs E i.totalB s l k d.keys)))
theorem k4_ext {s s' : K4} (h : ∀ k, s.req k = s'.req k ∧ s.opt k = s'.opt k ∧ s.ro k = s'.ro k ∧ s.mu k = s'.mu k) : s = s' := by
  obtain ⟨a, b, c, d⟩ := s; obtain ⟨a', b', c', d'⟩ := s'; dsimp only at h
  rw [show a = a' from funext fun k => (h k).1, show b = b' from funext fun k => (h k).2.1, show c = c' from funext fun k => (h k).2.2.1, show d = d' from funext fun k => (h k).2.2.2]
theorem inherits_uniq {bs : List TB} {s s' : K4} (h : ∀ k, Inherits bs k s) (h' : ∀ k, Inherits bs k s') : s = s' :=
  k4_ext fun k => ⟨Bool.eq_iff_iff.2 ((h k).1.trans (h' k).1.symm), Bool.eq_iff_iff.2 ((h k).2.1.trans (h' k).2.1.symm), Bool.eq_iff_iff.2 ((h k).2.2.1.trans (h' k).2.2.1.symm), Bool.eq_iff_iff.2 ((h k).2.2.2.trans (h' k).2.2.2.symm)⟩
theorem own_uniq {total : R Bool} {s a b : K4} {l : Ns} (h : ∀ k, OwnIs E total s l k a) (h' : ∀ k, OwnIs E total s l k b) : a = b := k4_ext fun k => by
  by_cases hk : ∀ p ∈ l, p.1 ≠ k
  · obtain ⟨x1, x2, x3, x4⟩ := (h k).2 hk; obtain ⟨y1, y2, y3, y4⟩ := (h' k).2 hk; exact ⟨x1.trans y1.symm, x2.trans y2.symm, x3.trans y3.symm, x4.trans y4.symm⟩
  · obtain ⟨p, hp⟩ := Classical.not_forall.1 hk; obtain ⟨hm, e⟩ := Classical.not_imp.1 hp; have e := Classical.not_not.1 e; subst e
    obtain ⟨x1, x2, x3, x4⟩ := (h p.1).1 p.2 hm; obtain ⟨y1, y2, y3, y4⟩ := (h' p.1).1 p.2 hm
    exact ⟨Bool.eq_iff_iff.2 (x1.trans y1.symm), Bool.eq_iff_iff.2 (x2.trans y2.symm), Bool.eq_iff_iff.2 (x3.trans y3.symm), Bool.eq_iff_iff.2 (x4.trans y4.symm)⟩
/-- The own annotations are a dict. -/
def OwnDict (i : TDin) : Prop := ∀ l, i.own.now = .ok l → (l.map (·.1)).Nodup
theorem firstClash (total : R Bool) (s : K4) : ∀ l : Ns, (∀ p ∈ l, ¬ Clash E total s p) ∨ ∃ u p w, l = u ++ p :: w ∧ (∀ q ∈ u, ¬ Clash E total s q) ∧ Clash E total s p
  | [] => .inl fun _ h => by cases h
  | a :: l => by
    by_cases h : Clash E total s a
    · exact .inr ⟨[], a, l, rfl, by simp, h⟩
    · rcases firstClash total s l with k | ⟨u, p, w, e, h1, h2⟩
      · exact .inl (List.forall_mem_cons.2 ⟨h, k⟩)
      · exact .inr ⟨a :: u, p, w, by rw [e]; rfl, List.forall_mem_cons.2 ⟨h, h1⟩, h2⟩
theorem tdE (i : TDin) (hd : OwnDict i) (r : R TD) : TdIs E i r ↔ r = typedDict E i := by
  unfold TdIs typedDict
  have hb : (∃ b ∈ i.bases, b.isTD = false ∧ b.isG = false) ↔ (i.bases.any fun b => !b.isTD && !b.isG) = true := by simp
  rw [hb]
  refine iteC Iff.rfl (iteC (after_iff _ _ _) (afterC fun _ => ?_))
  refine Iff.trans (and_congr_right fun _ => forall_congr' fun own => imp_congr_right fun ho => ?_) (after_iff _ _ _)
  refine Iff.trans (and_congr_right fun _ => forall_congr' fun l => imp_congr_right fun hl => ?_) (after_iff _ _ _)
  have hn : (l.map (·.1)).Nodup := by
    have : l.map (·.1) = own.map (·.1) := map_keys (fun x => typeCheck E x { msg := tdMsg, module := i.module, owner := i.owner }) own l hl
    rw [this]; exact hd own ho
  refine Iff.trans (b := ∀ s, s = i.bases.foldl baseStep {} → _) (forall_congr' fun s => imp_congr_left ⟨fun h => inherits_uniq h fun k => inherits k _, fun h => h ▸ fun k => inherits k _⟩) ?_
  rw [forall_eq]
  have hg : ∀ d : TD, (((∃ b ∈ i.bases, b.gen = true) → d.bases = [generic, dictT]) ∧ (¬ (∃ b ∈ i.bases, b.gen = true) → d.bases = [dictT])) ↔ d.bases = if i.bases.any (·.gen) then [generic, dictT] else [dictT] := fun d => by
    rw [show (∃ b ∈ i.bases, b.gen = true) ↔ i.bases.any (·.gen) = true from List.any_eq_true.symm]; exact iteE ..
  have ho : ∀ d : TD, ((∀ v, i.orig = some v → d.orig = v) ∧ (i.orig = none → d.orig = .tup (i.bases.map (·.id)))) ↔ d.orig = i.orig.getD (.tup (i.bases.map (·.id))) := fun d => by cases i.orig <;> simp
  have hc : ∀ q s, (∀ e, ¬ Clashes E i.totalB s q e) ↔ ¬ Clash E i.totalB s q := fun q s => by unfold Clash; rw [not_exists]
  simp only [hg, ho, hc, annotateE]
  rcases firstClash E i.totalB (i.bases.foldl baseStep {}) l with h | ⟨u, p, w, e, h1, x, h2⟩
  · obtain ⟨s', e', h'⟩ := own_ok E i.totalB l _ hn h
    rw [e']; constructor
    · intro k; obtain ⟨⟨a, b, c, d, t, cl, ex, an⟩, rfl, k1, k2, k3, k5, k6, k7, k8, k4⟩ := k.2 h; dsimp only at k1 k2 k3 k4 k5 k6 k7 k8; subst k1 k2 k3 k5 k6 k7 k8; rw [own_uniq E k4 h']; rfl
    · rintro rfl; exact ⟨fun u p w x e k1 k2 => absurd ⟨x, k2⟩ (h p (by rw [e]; simp)), fun _ => ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h'⟩⟩
  · rw [own_err E i.totalB l u p w _ x e hn h1 h2]; constructor
    · intro k; exact k.1 u p w x e h1 h2
    · rintro rfl; refine ⟨fun u' p' w' x' e' k1 k2 => ?_, fun k => absurd ⟨x, h2⟩ (k p (by rw [e]; simp))⟩
      have := own_err E i.totalB l u' p' w' _ x' e' hn k1 k2; rw [own_err E i.totalB l u p w _ x e hn h1 h2] at this; injection this with this; show Except.error _ = _; rw [this]
/-! ### The assertion, the functional form, and what is wrong -/

/-- `assert required_keys.isdisjoint(optional_keys)`, :3264-3267, never fails. -/
theorem assert_holds (i : TDin) (d : TD) (h : typedDict E i = .ok d) (k : PStr) : ¬ (d.keys.req k = true ∧ d.keys.opt k = true) := by
  have hb : ∀ (bs : List TB) (s : K4), (∀ k, ¬ (s.req k = true ∧ s.opt k = true)) → ∀ k, ¬ ((bs.foldl baseStep s).req k = true ∧ (bs.foldl baseStep s).opt k = true) := by
    intro bs; induction bs with
    | nil => intro s h; exact h
    | cons b bs ih =>
      intro s h; refine ih _ fun k => ?_
      have := h k; show ¬ (((_ || _) && !_) = true ∧ ((_ && !_) || _) = true)
      revert this; cases s.req k <;> cases s.opt k <;> cases b.keys.req k <;> cases b.keys.opt k <;> simp
  have ho : ∀ (l : Ns) (s s' : K4), l.foldlM (ownStep E i.totalB) s = .ok s' → (∀ k, ¬ (s.req k = true ∧ s.opt k = true)) → ∀ k, ¬ (s'.req k = true ∧ s'.opt k = true) := by
    intro l; induction l with
    | nil => intro s s' e h; cases e; exact h
    | cons p l ih =>
      intro s s' e h; rw [List.foldlM_cons] at e
      cases hs : ownStep E i.totalB s p with
      | error x => rw [hs] at e; cases e
      | ok t =>
        rw [hs] at e; refine ih t s' e fun k => ?_
        have hk := h k
        have ht : (t.req = add s.req p.1 ∧ t.opt = drop s.opt p.1) ∨ (t.opt = add s.opt p.1 ∧ t.req = drop s.req p.1) := by
          unfold ownStep at hs; split at hs
          · cases hs
          dsimp only at hs
          cases hr : isReq E i.totalB p.2 <;> rw [hr] at hs <;> simp only [Bool.false_eq_true, if_false, if_true] at hs <;> split at hs
          · split at hs <;> cases hs; exact .inr ⟨rfl, rfl⟩
          · cases hs; exact .inr ⟨rfl, rfl⟩
          · split at hs <;> cases hs; exact .inl ⟨rfl, rfl⟩
          · cases hs; exact .inl ⟨rfl, rfl⟩
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> by_cases e : k = p.1 <;> simp [add, drop, e] <;> simpa [e] using hk
  unfold typedDict at h; split at h
  · cases h
  split at h
  · cases h1 : i.closedRep <;> rw [h1] at h <;> cases h
  cases h1 : i.made with
  | error e => rw [h1] at h; cases h
  | ok _ => rw [h1] at h; cases h2 : i.own.now with
    | error e => rw [h2] at h; cases h
    | ok own => rw [h2] at h; cases h3 : checkAll E i.module i.owner own with
      | error e => simp only [bind, Except.bind, h3] at h; cases h
      | ok l => cases h4 : l.foldlM (ownStep E i.totalB) (i.bases.foldl baseStep {}) with
        | error e => simp only [bind, Except.bind, h3, h4] at h; cases h
        | ok s => simp only [bind, Except.bind, h3, h4] at h; cases h; exact ho l _ s h4 (hb _ _ (by simp)) k
/-- `TypedDict(name, fields, ...)`: the metaclass is called with no bases, `dict(fields)` as the annotations, the module of the caller if it is not None, and the name and the options as they are; `__orig_bases__` is `(TypedDict,)`. The exceptions of `dict(fields)`, of `_caller` and of the metaclass pass. -/
def TdCallIs : Prop := ∀ (α γ : Type) (td : Ob) (new : γ → List Ob → Ns → Option PStr → R α) (o : γ) (f : R Ns) (c : R (Option PStr)) (r : R (α × List Ob)), (After f r fun f => After c r fun m => After (new o [] f m) r fun x => r = .ok (x, [td])) ↔ r = typedDictCall td new o f c
theorem tdCallIs : TdCallIs := fun _ _ _ _ _ _ _ _ => afterC fun _ => afterC fun _ => after_iff _ _ _
instance iNs : DecidableEq (R Ns) := inferInstance
abbrev Seen := (List Bool × Ns) × (List Ob × Option (List (R Ns))) × List Ob × Option Ob
instance iSeenB : DecidableEq (List Ob × Option (List (R Ns))) := instDecidableEqProd
instance iSeenA : DecidableEq (List Bool × Ns) := instDecidableEqProd
instance iSeenC : DecidableEq (List Ob × Option Ob) := instDecidableEqProd
instance iSeenD : DecidableEq ((List Ob × Option (List (R Ns))) × List Ob × Option Ob) := instDecidableEqProd
instance iSeenE : DecidableEq Seen := instDecidableEqProd
instance iSeen : DecidableEq (R Seen) := inferInstanceAs (DecidableEq (Except Er Seen))
/-- What a name is in the result, with `__annotate__` at the formats 1 to 4. -/
def seen (k : PStr) (r : R TD) : R Seen := r.map fun d => (([d.keys.req k, d.keys.opt k, d.keys.ro k, d.keys.mu k], d.checked), (d.bases, d.annotate.map fun f => [1, 2, 3, 4].map f), [d.orig, d.total, d.closed], d.extra)
theorem notTd {g : TDin → R TD} (i : TDin) (hd : OwnDict i) (k : PStr) (h : seen k (g i) ≠ seen k (typedDict E i)) : ¬ ∀ i, OwnDict i → TdIs E i (g i) := fun x => h (by rw [(tdE E i hd _).1 (x i hd)])
def one (a : String) : PStr → Bool := fun k => k = cs a
def bTD (k : K4) : TB := ⟨true, false, false, intT, k, none⟩
def td0 (bs : List TB) (l : Ns) : TDin := ⟨bs, .none, .ok [], none, .val 1 1, .ok true, none, .ok (), .dict l (.ok []), none, none⟩
/-- A base with an `__annotate__`. -/
def bA : TB := { bTD {} with annotate := some fun _ => .ok [(cs "b", strT)] }
theorem td0_dict (bs v) : OwnDict (td0 bs [(cs "a", v)]) := fun l e => by cases e; simp
theorem td0_nil (bs) : OwnDict (td0 bs []) := fun l e => by cases e; simp
def fo2 : Ob := .gen .plain (.form "Required") [intT, strT] none true
def fo (n : String) (a : Ob) : Ob := .gen .plain (.form n) [a] none true
/-- Wrong for the qualifiers: only the outermost; Annotated ends the list; the argument of any alias; no exception for two arguments; the exception without the qualifier. For the class: any base; `closed` with `extra_items`; `total` not used; the bases do not count; the first base decides; no TypeError for a mutable key; Generic never a base; its own bases as `__orig_bases__`; that of the class body is not used; no `__total__`, `__closed__` or `__extra_items__`; an exception of the qualifiers is no annotation; no `__annotate__`; that of a base; one that gives the annotations of the class body without `_type_check`; one without the bases; one that has the function of the class body give the ones for FORWARDREF for each format; one without the module. For `__annotate__` of given annotations: only the own ones; the own ones first; each one checked. For the call: the class itself as a base; no module; other `__orig_bases__`. For issubclass: an answer. -/
def TdWrong : Prop :=
  (¬ OnlyP (Quals E0) (fun t => ((quals E0 t).take 1, (qualsR E0 t).2)) ∧ ¬ OnlyP (Quals E0) (fun t => match t with | .ann _ _ => ([], none) | t => qualsR E0 t) ∧ ¬ OnlyP (Quals E0) (fun t => qualsR E0 (match t with | .gen _ _ [a] _ _ => a | t => t)) ∧ ¬ OnlyP (Quals E0) (fun t => (quals E0 t, none)) ∧ ¬ OnlyP (Quals E0) (fun t => match qualsR E0 t with | (_, some e) => ([], some e) | r => r)) ∧
  (let N := fun (g : TDin → R TD) => ¬ ∀ i, OwnDict i → TdIs E0 i (g i); let f := typedDict E0; N (fun i => f { i with bases := i.bases.map fun b => { b with isTD := true } }) ∧ N (fun i => f { i with extra := none }) ∧ N (fun i => f { i with totalB := .ok true }) ∧
    N (fun i => f { i with bases := [] }) ∧ N (fun i => f { i with bases := i.bases.reverse }) ∧ N (fun i => f { i with bases := i.bases.map fun b => { b with keys := { b.keys with mu := fun _ => false } } }) ∧ N (fun i => (f i).map fun d => { d with bases := [dictT] }) ∧ N (fun i => (f i).map fun d => { d with orig := .tup d.bases }) ∧ N (fun i => f { i with orig := none }) ∧ N (fun i => (f i).map fun d => { d with total := .none }) ∧ N (fun i => (f i).map fun d => { d with closed := .none }) ∧ N (fun i => (f i).map fun d => { d with extra := none }) ∧
    N (fun i => f { i with own := match i.own with | .dict l t => .dict (l.filter fun p => (qualsR E0 p.2).2 = none) t | o => o }) ∧
    N (fun i => (f i).map fun d => { d with annotate := none }) ∧ N (fun i => (f i).map fun d => { d with annotate := i.bases.findSome? (·.annotate) }) ∧ N (fun i => (f i).map fun d => { d with annotate := i.own.now.toOption.map fun l fmt => tdAnnotate E0 (taOf i l fmt) fmt }) ∧
    N (fun i => (f i).map fun d => { d with annotate := some fun fmt => tdAnnotate E0 (taOf { i with bases := [] } d.checked fmt) fmt }) ∧ N (fun i => (f i).map fun d => { d with annotate := some fun fmt => tdAnnotate E0 { taOf i d.checked fmt with own := (taOf i d.checked 3).own } fmt }) ∧
    N (fun i => (f i).map fun d => { d with annotate := some fun fmt => tdAnnotate E0 { taOf i d.checked fmt with module := none } fmt })) ∧
  (let S := TaIs E0; ¬ OnlyP S (fun i => ownAnnos E0 i.1 i.2) ∧ ¬ OnlyP S (fun i => do let o ← ownAnnos E0 i.1 i.2; pure ((← i.1.bases.mapM id).foldl upd o)) ∧ ¬ OnlyP S (fun i => do checkAll E0 i.1.module none (← tdAnnotate E0 i.1 i.2))) ∧
  (let new := fun (_ : Unit) (b : List Ob) (_ : Ns) (m : Option PStr) => (.ok (.tup b, m) : R (Ob × Option PStr)); let C := fun (g : Ob → R Ns → R (Option PStr) → R ((Ob × Option PStr) × List Ob)) => ¬ ∀ td f c, g td f c = typedDictCall td new () f c;
    C (fun td f c => do pure (← new () [td] (← f) (← c), [td])) ∧ C (fun td f c => do let _ ← c; pure (← new () [] (← f) none, [td])) ∧ C (fun _ f c => do pure (← new () [] (← f) (← c), []))) ∧
  ¬ (∀ a b, tdSub a b = .ok false)
theorem tdWrong : TdWrong :=
  ⟨⟨notOnlyP (qualsE E0) (fo "Required" (fo "ReadOnly" intT)) (by decide +kernel), notOnlyP (qualsE E0) (.ann (fo "ReadOnly" intT) [intT]) (by decide +kernel), notOnlyP (qualsE E0) (fo "ReadOnly" intT) (by decide +kernel), notOnlyP (qualsE E0) fo2 (by decide +kernel), notOnlyP (qualsE E0) fo2 (by decide +kernel)⟩,
   ⟨notTd E0 (td0 [⟨false, false, false, intT, {}, none⟩] []) (td0_nil _) [] (by decide +kernel), notTd E0 { td0 [] [] with closed := .val 1 1, extra := some intT } (fun l e => by cases e; simp) [] (by decide +kernel), notTd E0 { td0 [] [(cs "a", intT)] with totalB := .ok false } (fun l e => by cases e; simp) (cs "a") (by decide +kernel),
    notTd E0 (td0 [bTD { req := one "a" }] []) (td0_nil _) (cs "a") (by decide +kernel), notTd E0 (td0 [bTD { req := one "a" }, bTD { opt := one "a" }] []) (td0_nil _) (cs "a") (by decide +kernel), notTd E0 (td0 [bTD { mu := one "a" }] [(cs "a", fo "ReadOnly" intT)]) (td0_dict _ _) (cs "a") (by decide +kernel), notTd E0 (td0 [⟨false, true, true, generic, {}, none⟩] []) (td0_nil _) [] (by decide +kernel),
    notTd E0 (td0 [] []) (td0_nil _) [] (by decide +kernel), notTd E0 { td0 [] [] with orig := some intT } (fun l e => by cases e; simp) [] (by decide +kernel), notTd E0 (td0 [] []) (td0_nil _) [] (by decide +kernel), notTd E0 { td0 [] [] with closed := .val 1 1 } (fun l e => by cases e; simp) [] (by decide +kernel), notTd E0 { td0 [] [] with extra := some intT } (fun l e => by cases e; simp) [] (by decide +kernel), notTd E0 (td0 [] [(cs "a", fo2)]) (td0_dict _ _) [] (by decide +kernel),
    notTd E0 (td0 [] []) (td0_nil _) [] (by decide +kernel), notTd E0 (td0 [bA] []) (td0_nil _) [] (by decide +kernel), notTd E0 (td0 [] [(cs "a", .none)]) (td0_dict _ _) [] (by decide +kernel),
    notTd E0 (td0 [bA] []) (td0_nil _) [] (by decide +kernel), notTd E0 { td0 [] [] with own := .fn fun k => if k = 3 then .ok [] else .ok [(cs "a", intT)] } (fun l e => by cases e; simp) [] (by decide +kernel), notTd E0 { td0 [] [] with own := .fn fun _ => .ok [(cs "a", .str (cs "x"))], module := some (cs "m") } (fun l e => by cases e; simp) [] (by decide +kernel)⟩,
   ⟨notOnlyP (taE E0) (⟨[.ok [(cs "a", intT)]], none, .ok [], [], none⟩, 1) (by decide +kernel), notOnlyP (taE E0) (⟨[.ok [(cs "a", intT)]], none, .ok [], [(cs "a", strT)], none⟩, 1) (by decide +kernel), notOnlyP (taE E0) (⟨[.ok [(cs "a", .none)]], none, .ok [], [], none⟩, 1) (by decide +kernel)⟩,
   ⟨fun h => absurd (h intT (.ok []) (.ok none)) (by decide +kernel), fun h => absurd (h intT (.ok []) (.ok (some []))) (by decide +kernel), fun h => absurd (h intT (.ok []) (.ok none)) (by decide +kernel)⟩,
   fun h => absurd (h intT intT) (by decide +kernel)⟩
def TdRow : Prop := (∀ E : Env, OnlyP (Quals E) (qualsR E) ∧ (∀ i, OwnDict i → ∀ r, TdIs E i r ↔ r = typedDict E i) ∧ (∀ i d, typedDict E i = .ok d → ∀ k, ¬ (d.keys.req k = true ∧ d.keys.opt k = true)) ∧ OnlyP (TaIs E) (fun i => tdAnnotate E i.1 i.2)) ∧ TdCallIs ∧
  (∀ a b, tdSub a b = .error (TE "TypedDict does not support instance and class checks")) ∧ TdWrong
theorem tdRow_proven : TdRow := ⟨fun E => ⟨qualsE E, tdE E, assert_holds E, taE E⟩, tdCallIs, fun _ _ => rfl, tdWrong⟩
/-- No name is read-only and mutable, if this is so for each base. -/
def ReadOnlyOrMutable : Prop := ∀ (E : Env) (i : TDin) (d : TD), (∀ b ∈ i.bases, ∀ k, ¬ (b.keys.ro k = true ∧ b.keys.mu k = true)) → typedDict E i = .ok d → ∀ k, ¬ (d.keys.ro k = true ∧ d.keys.mu k = true)
/-- One base with `a: ReadOnly[int]`, the other with `a: int`. -/
theorem readOnlyOrMutable_refuted : ¬ ReadOnlyOrMutable := fun h => by
  refine h E0 (td0 [bTD { ro := one "a" }, bTD { mu := one "a" }] []) _ ?_ rfl (cs "a") (by decide +kernel)
  intro b hb k; simp only [td0, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> simp [bTD]
end PyLean.CoreLibs.TypingMod
