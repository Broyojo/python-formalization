import PyLean.CoreLibs.TypingMod.Law2

/-! The law of substitution for Lib/typing.py, third part: the arguments of an alias, and the law. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)
open PyLean.CoreLibs.InspectMod (OnlyP notOnlyP)

variable (E : Env) (σ : Sub)

/-! ### Substitution on trees -/

def Lev (c : Bool) (k : Nat) : Prop := (c = true ∧ k = 2) ∨ (c = false ∧ k ≠ 2 ∧ k ≤ 3)
theorem lev_lvl (o : Option Nat) : Lev o.isNone (lvl o) := by cases o <;> simp [Lev, lvl]
theorem al_ok {o : Option Nat} {l l' : List Tr} {nm i} (k : Nat) (h : ok k (.al o nm i l) = true) (h' : oks (lvl o) l' = true) : ok k (.al o nm i l') = true := by
  cases o with
  | none => exact h'
  | some n => rw [ok, Bool.and_eq_true] at *; exact ⟨h.1, h'⟩
mutual
/-- What comes out are trees again. -/
theorem ok_subst : ∀ (t : Tr) (c : Bool) (k : Nat), ok k t = true → Lev c k → (∀ p ∈ vars t, Fits E σ p) → oks k (subst σ c t) = true
  | .cls n, c, k, h, _, _ => by simpa [subst, oks] using h
  | .var n, c, k, _, hl, hf => by
    have := hf (.tv n) (.head _)
    simp only [subst, oks, Bool.and_true]; exact ok_mono _ this (Nat.zero_le _) (by rcases hl with h | h <;> omega)
  | .star n, c, k, h, hl, hf => (oks_mono _ (hf (.tvt n) (.head _)).1 (by simpa [ok] using h) (by rcases hl with h | h <;> omega))
  | .pvar n, c, k, h, hl, hf => by
    have hp : isPl (σ.ps n) = true := hf (.ps n) (.head _)
    simp only [ok, decide_eq_true_eq] at h
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
    · unfold subst; cases hs : σ.ps n with
      | plist l => rw [hs] at hp; exact oks_mono l hp (by omega) (by omega)
      | pvar m => rfl
      | _ => rw [hs] at hp; cases hp
    · have : k = 3 := by omega
      subst this; simp only [subst, oks, Bool.and_true]; exact isPl_ok _ hp
  | .plist l, c, k, h, hl, hf => by
    rw [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [subst, oks, ok, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.1, ok_substs l false 1 h.2 (.inr ⟨rfl, by omega, by omega⟩) hf⟩
  | .al o nm i l, c, k, h, _, hf => by
    simp only [subst, oks, Bool.and_true]; exact al_ok k h (ok_substs l _ _ (ok_al h).1 (lev_lvl o) hf)
theorem ok_substs : ∀ (l : List Tr) (c : Bool) (k : Nat), oks k l = true → Lev c k → (∀ p ∈ varss l, Fits E σ p) → oks k (substs σ c l) = true
  | [], _, _, _, _, _ => rfl
  | a :: l, c, k, h, hl, hf => by
    rw [oks, Bool.and_eq_true] at h; rw [varss] at hf
    exact (oks_append _ _ _).2 ⟨ok_subst a c k h.1 hl fun p hp => hf p (List.mem_append_left _ hp), ok_substs l c k h.2 hl fun p hp => hf p (List.mem_append_right _ hp)⟩
end
mutual
/-- Without type parameters nothing changes. -/
theorem closed : ∀ (t : Tr) (c : Bool), vars t = [] → subst σ c t = [t]
  | .cls _, _, _ => rfl
  | .var _, _, h => by cases h
  | .star _, _, h => by cases h
  | .pvar _, _, h => by cases h
  | .plist l, c, h => by rw [subst, closeds l false h]
  | .al o nm i l, c, h => by rw [subst, closeds l _ h]
theorem closeds : ∀ (l : List Tr) (c : Bool), varss l = [] → substs σ c l = l
  | [], _, _ => rfl
  | a :: l, c, h => by rw [varss, List.append_eq_nil_iff] at h; rw [substs, closed a c h.1, closeds l c h.2]; rfl
end

/-! ### The subscript -/

/-- `X[x]` for an alias of typing that is not of Generic or Protocol and has type parameters. -/
theorem sub_gen (k : Kind) (o : Ob) (l : List Ob) (nm : Option String) (i : Bool) (x : Ob) (hu : isUnpackedTvt (.gen k o l nm i) = false) (hg : isGP o = false) (hp : params E (.gen k o l nm i) ≠ []) :
    subscript E (.gen k o l nm i) x = (do
      let l' ← (items x).mapM fun p => typeConvert E p none false none
      let l' ← unpackArgs l'
      let l' ← newArgs E (subscript E) (rep E (.gen k o l nm i)) o l (params E (.gen k o l nm i)) l'
      copyWith E (.gen k o l nm i) l') := by
  have hs : ∀ b y, depth b ≤ depths l → getItem E (depth (.gen k o l nm i)) b y = subscript E b y := fun b y hb => getItem_eq E b y _ (by rw [depth]; omega)
  have hm : ∀ l', newArgs E (subscript E) (rep E (.gen k o l nm i)) o l (params E (.gen k o l nm i)) l' = newArgs E (getItem E (depth (.gen k o l nm i))) (rep E (.gen k o l nm i)) o l (params E (.gen k o l nm i)) l' := fun l' => by
    unfold newArgs; simp only [makeSubst_sub E _ _ _ _ _ _ l hs]
  simp only [hm]
  unfold subscript; show getItem E (depth (.gen k o l nm i) + 1) _ _ = _
  rw [getItem]; dsimp only
  rw [if_neg (by rw [hu]; decide), if_neg (by rw [hg]; decide), if_neg hp]
theorem unpack_id : ∀ l : List Ob, (∀ a ∈ l, unpackedArgs a = .ok none) → unpackArgs l = .ok l
  | [], _ => rfl
  | a :: l, h => by rw [unpackArgs, h a (.head _), unpack_id l fun b hb => h b (.tail _ hb)]; rfl
theorem mapM_id (f : Ob → R Ob) : ∀ l : List Ob, (∀ a ∈ l, f a = .ok a) → l.mapM f = .ok l
  | [], _ => rfl
  | a :: l, h => by rw [List.mapM_cons, h a (.head _), mapM_id f l fun b hb => h b (.tail _ hb)]; rfl
theorem argMap (f : Ob → Ob) : ∀ (ps : List Ob) (p : Ob), p ∈ ps → argOf ps (ps.map f) p = .ok (f p) := fun ps p h => by
  have : (ps.zip (ps.map f)).lookup p = some (f p) := by
    induction ps with
    | nil => cases h
    | cons a ps ih =>
      rw [List.map_cons, List.zip_cons_cons, List.lookup_cons]
      by_cases e : p = a
      · subst e; simp
      · rw [show (p == a) = false by simpa using e]; exact ih ((List.mem_cons.1 h).resolve_left e)
  unfold argOf; rw [this]
theorem not_ell (t : Tr) (k : Nat) (h : ok k t = true) : emb t ≠ typingEll := by
  cases t with
  | cls n => rw [ok, decide_eq_true_eq] at h; intro e; cases e; exact h.2.2 rfl
  | al o nm i l => cases o <;> exact fun e => by cases e
  | _ => exact fun e => by cases e
theorem call_ok (o : Option Nat) (nm i l) (k : Nat) (h : ok k (.al o nm i l) = true) : decide (orgOf o = abcCallable) = o.isNone := by
  cases o with
  | none => rfl
  | some n => have := ((ok_al h).2 n rfl).2.2; simp [orgOf, abcCallable, this]
/-- All arguments of the call: those of each type parameter, in their order. -/
def argsFor (c : Bool) (ps : List Ob) : List Ob := ps.flatMap (rawOf σ c)
/-- One TypeVarTuple at most. -/
def Uni (l : List Ob) : Prop := ∀ x ∈ l, ∀ y ∈ l, isTvt x = true → isTvt y = true → x = y
theorem get_al (o : Option Nat) (nm : Option String) (i : Bool) (l : List Tr) (k : Nat) (c : Bool) (x : Ob) (h : ok k (.al o nm i l) = true) (hf : ∀ p ∈ varss l, Fits E σ p) (hu : Uni (varss l)) (hne : varss l ≠ [])
    (hx : items x = argsFor σ c (first (varss l)))
    (hM : ∀ c', makeSubst E (subscript E) o.isNone (first (varss l)) ((first (varss l)).map (finOf σ c')) (depths (embs l) + 1) (embs l) = .ok (embs (substs σ o.isNone l))) :
    subscript E (emb (.al o nm i l)) x = .ok (emb (.al o nm i (substs σ o.isNone l))) := by
  have hps := params_al E h
  have hm := mem_first (varss l)
  have hne' : first (varss l) ≠ [] := fun e => by
    cases hv : varss l with
    | nil => exact hne hv
    | cons a m => have := (hm a).2 (by rw [hv]; exact .head _); rw [show firstItems obEq (varss l) = [] from e] at this; cases this
  have hfit : ∀ p ∈ first (varss l), Fits E σ p := fun p hp => hf p ((hm p).1 hp)
  rw [emb_al] at hps ⊢
  rw [sub_gen E _ _ _ _ _ _ (by cases o <;> rfl) (org_gp h) (by rw [hps]; exact hne'), hps, hx]
  have raws : ∀ a ∈ argsFor σ c (first (varss l)), unpackedArgs a = .ok none ∧ typeConvert E a none false none = .ok a := fun a ha => by
    obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 ha; exact (anyLen_raw E σ c z (hfit z hz) a h).2
  rw [mapM_id _ _ fun a ha => (raws a ha).2, okB, unpack_id _ fun a ha => (raws a ha).1, okB]
  obtain ⟨c', b', hp⟩ := prep E σ (rep E (.gen (kindOf o) (orgOf o) (embs l) nm i)) c (first (varss l)) [] [] true (nodup_first _) hfit (fun x hx y hy => hu x ((hm x).1 hx) y ((hm y).1 hy)) rfl (fun a ha => by cases ha)
  have hn : newArgs E (subscript E) (rep E (.gen (kindOf o) (orgOf o) (embs l) nm i)) (orgOf o) (embs l) (first (varss l)) (argsFor σ c (first (varss l))) = .ok (embs (substs σ o.isNone l)) := by
    simp only [List.nil_append] at hp
    unfold newArgs; rw [show prepareAll E (rep E (.gen (kindOf o) (orgOf o) (embs l) nm i)) (first (varss l)) ⟨true, argsFor σ c (first (varss l))⟩ = _ from hp, okB]; dsimp only
    rw [if_neg (by simp), call_ok o nm i l k h]; exact hM c'
  rw [hn, okB, emb_al]
  have ho := ok_substs E σ l _ _ (ok_al h).1 (lev_lvl o) hf
  have hc := collect_trees E _ _ ho
  have hk : kindOf o ≠ .concat := by cases o <;> exact fun h => by cases h
  unfold copyWith; dsimp only; rw [if_neg hk]; unfold mkGen; rw [org_gp h, hc, okB]
  rw [List.map_congr_left (g := id) fun a ha => ?_, List.map_id]; rfl
  rw [embs_map] at ha; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  exact if_neg (not_ell t _ ((oks_iff _ _).1 ho t ht))
theorem mapM_fin (ps0 : List Ob) (c' : Bool) : ∀ ps : List Ob, (∀ p ∈ ps, p ∈ ps0 ∧ Fits E σ p) →
    ps.mapM (fun x => do let a ← argOf ps0 (ps0.map (finOf σ c')) x; if isTvt x then iter a else pure [a]) = .ok (ps.map (rawOf σ false))
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p (.head _)
    have h1 : (do let a ← argOf ps0 (ps0.map (finOf σ c')) p; if isTvt p then iter a else pure [a]) = .ok (rawOf σ false p) := by
      rw [argMap _ _ _ hp.1, okB]; cases p with
      | tv n => rfl
      | ps n => have := hp.2; show Except.ok [emb (σ.ps n)] = Except.ok [plOb false (σ.ps n)]; cases hs : σ.ps n <;> rfl
      | tvt n => cases c' <;> rfl
      | _ => cases hp.2
    rw [List.mapM_cons, h1, okB, mapM_fin ps0 c' ps fun q hq => h q (.tail _ hq)]; rfl
mutual
/-- Each argument of an alias becomes the objects of its substitution. -/
theorem one_tree : ∀ (t : Tr) (k : Nat) (c c' : Bool) (ps : List Ob) (n : Nat), ok k t = true → Lev c k → (∀ p ∈ vars t, p ∈ ps ∧ Fits E σ p) → Uni (vars t) → depth (emb t) ≤ n →
    oneOf E (subscript E) c ps (ps.map (finOf σ c')) n (emb t) = .ok (embs (subst σ c t))
  | .cls m, k, c, c', ps, n, _, _, _, _, _ => rfl
  | .var m, k, c, c', ps, n, _, _, hf, _, _ => by
    have h := hf (.tv m) (.head _)
    have h1 : newOne E (subscript E) ps (ps.map (finOf σ c')) (.tv m) = .ok (emb (σ.tv m)) := by
      unfold newOne; rw [if_pos (show isParam _ = true from rfl), argMap _ _ _ h.1, okB]; exact subst_tv E _ h.2
    have h2 : anyL (emb (σ.tv m)) = none := by
      have := h.2; cases hs : σ.tv m with
      | al o nm i l => cases o <;> rfl
      | plist l => simp [Fits, hs, ok] at this
      | _ => rfl
    show oneOf E (subscript E) c ps _ n (.tv m) = _
    unfold oneOf; rw [if_neg (fun h => by cases h), h1, okB, h2, if_neg (by simp)]; rfl
  | .star m, k, c, c', ps, n, _, _, hf, _, _ => by
    have h := hf (.tvt m) (.head _)
    have h1 : newOne E (subscript E) ps (ps.map (finOf σ c')) (emb (.star m)) = .ok (.tup (embs (σ.ts m))) := by
      have hp : params E (emb (.star m)) = [.tvt m] := rfl
      unfold newOne; rw [if_neg (fun h => by cases h), hp]; dsimp only
      rw [mapM_fin E σ ps c' [.tvt m] (fun p hp => by rw [List.mem_singleton.1 hp]; exact h), okB]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]; rfl
    unfold oneOf; rw [if_neg (fun h => by cases h), h1, okB]
    cases c <;> rfl
  | .pvar m, k, c, c', ps, n, _, _, hf, _, _ => by
    have h := hf (.ps m) (.head _)
    have h1 : newOne E (subscript E) ps (ps.map (finOf σ c')) (.ps m) = .ok (emb (σ.ps m)) := by
      unfold newOne; rw [if_pos (show isParam _ = true from rfl), argMap _ _ _ h.1, okB]; exact subst_ps E _ h.2
    show oneOf E (subscript E) c ps _ n (.ps m) = _
    unfold oneOf; rw [if_neg (fun h => by cases h), h1, okB]; unfold subst
    have h2 : isPl (σ.ps m) = true := h.2
    cases hs : σ.ps m with
    | plist l => cases c <;> rfl
    | pvar j => cases c <;> rfl
    | _ => rw [hs] at h2; cases h2
  | .plist l, k, c, c', ps, n, h, hl, hf, hu, hd => by
    rw [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : c = false := hl.elim (fun h' => by omega) fun h' => h'.1
    subst hc
    have := many_trees l 1 false c' ps n h.2 (.inr ⟨rfl, by omega, by omega⟩) hf hu (by rw [emb, depth] at hd; omega)
    show oneOf E (subscript E) false ps _ n (.tup (embs l)) = _
    have h1 : newOne E (subscript E) ps (ps.map (finOf σ c')) (.tup (embs l)) = .ok (.tup (embs l)) := rfl
    unfold oneOf; rw [if_neg (by simp [isType]), h1, okB, if_neg (by simp), if_neg (by simp [isUnpackedTvt])]; dsimp only
    rw [this]; rfl
  | .al o nm i l, k, c, c', ps, n, h, _, hf, hu, hd => by
    have h1 : newOne E (subscript E) ps (ps.map (finOf σ c')) (emb (.al o nm i l)) = .ok (emb (.al o nm i (substs σ o.isNone l))) := by
      have hp := params_al E h
      unfold newOne; rw [if_neg (by cases o <;> simp [emb, isParam]), hp]
      by_cases hv : varss l = []
      · rw [hv, closeds σ l _ hv]; rfl
      · have hg := get_al E σ o nm i l k false (.tup (argsFor σ false (first (varss l)))) h (fun p hp => (hf p hp).2) hu hv rfl
          (fun c2 => many_trees l _ _ c2 _ _ (ok_al h).1 (lev_lvl o) (fun p hp => ⟨(mem_first _ _).2 hp, (hf p hp).2⟩) hu (Nat.lt_succ_self _))
        have hm := mapM_fin E σ ps c' (first (varss l)) (fun p hp => hf p ((mem_first _ _).1 hp))
        cases he : first (varss l) with
        | nil =>
          exfalso; cases hv' : varss l with
          | nil => exact hv hv'
          | cons a m => have := (mem_first (varss l) a).2 (by rw [hv']; exact .head _); rw [show firstItems obEq (varss l) = [] from he] at this; cases this
        | cons a m => dsimp only; rw [← he, hm, okB]; exact hg
    unfold oneOf; rw [if_neg (by cases o <;> simp [emb, isType]), h1, okB]
    have h2 : ∀ l, anyL (emb (.al o nm i l)) = none := fun l => by cases o <;> rfl
    rw [h2, if_neg (by simp), if_neg (by cases o <;> simp [emb, isUnpackedTvt])]
    cases o <;> rfl
theorem many_trees : ∀ (l : List Tr) (k : Nat) (c c' : Bool) (ps : List Ob) (n : Nat), oks k l = true → Lev c k → (∀ p ∈ varss l, p ∈ ps ∧ Fits E σ p) → Uni (varss l) → depths (embs l) < n →
    makeSubst E (subscript E) c ps (ps.map (finOf σ c')) n (embs l) = .ok (embs (substs σ c l))
  | _, _, _, _, _, 0, _, _, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | [], _, _, _, _, _ + 1, _, _, _, _, _ => rfl
  | a :: l, k, c, c', ps, n + 1, h, hl, hf, hu, hd => by
    rw [oks, Bool.and_eq_true] at h; rw [varss] at hf hu; rw [embs, depths] at hd
    rw [embs, makeSubst_cons, one_tree a k c c' ps n h.1 hl (fun p hp => hf p (List.mem_append_left _ hp)) (fun x hx y hy => hu x (List.mem_append_left _ hx) y (List.mem_append_left _ hy)) (by omega), okB,
      many_trees l k c c' ps (n + 1) h.2 hl (fun p hp => hf p (List.mem_append_right _ hp)) (fun x hx y hy => hu x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)) (by omega), substs, embs_append]; rfl
end
/-- The law: the subscript of the alias of a tree with the arguments for its type parameters is the alias of the substituted tree. -/
theorem subst_law (o : Option Nat) (nm : Option String) (i : Bool) (l : List Tr) (c : Bool) (x : Ob) (h : ok 0 (.al o nm i l) = true) (hf : ∀ p ∈ varss l, Fits E σ p) (hu : Uni (varss l)) (hne : varss l ≠ [])
    (hx : items x = argsFor σ c (first (varss l))) : subscript E (emb (.al o nm i l)) x = .ok (emb (.al o nm i (substs σ o.isNone l))) :=
  get_al E σ o nm i l 0 c x h hf hu hne hx fun c2 => many_trees E σ l _ _ c2 _ _ (ok_al h).1 (lev_lvl o) (fun p hp => ⟨(mem_first _ _).2 hp, hf p hp⟩) hu (Nat.lt_succ_self _)
end PyLean.CoreLibs.TypingMod.Law
