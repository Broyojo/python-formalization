import PyLean.TextLibs.Dom.TreeLaw

/-! `appendChild`, `insertBefore`, `replaceChild` and `removeChild` for a node that is no fragment -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- c, which was where it was in h, now stands in the list of p between a and b, and nowhere else. -/
structure Placed (h h' : H) (p c : Nat) (a b : List Nat) : Prop where
  lists : ∀ q, (h'.nd q).kids = if q = p then a ++ c :: b else without h c q
  parent : ∀ x, (h'.nd x).parent = if x = c then some p else (h.nd x).parent
  par : Par h'
  links : Links h → ¬ Gap h c → (h.nd p).ty ≠ 2 → Links h'
  rest : Rest h h'
  cache : withKids (h.nd c).ty = true → Emptied h' p
/-- c has left its parent and is nowhere. -/
structure Gone (h h' : H) (c : Nat) : Prop extends Taken h h' c where
  par : Par h'
  links : Links h → ¬ Gap h c → Links h'

/-! ### The caches do not matter -/
structure Same (h h' : H) : Prop where
  parent : ∀ x, (h'.nd x).parent = (h.nd x).parent
  prev : ∀ x, (h'.nd x).prev = (h.nd x).prev
  next : ∀ x, (h'.nd x).next = (h.nd x).next
  kids : ∀ x, (h'.nd x).kids = (h.nd x).kids
  rest : Rest h h'
theorem same_clearIf (b : Bool) (p : Nat) (h : H) : Same h (clearIf b p h) := ⟨by simp, by simp, by simp, by simp, rest_clearIf _ _ _⟩
theorem Same.par {h h' : H} (s : Same h h') (w : Par h) : Par h' :=
  ⟨fun p c => by rw [s.parent, s.kids]; exact w.up p c, fun p c => by rw [s.parent, s.kids, s.rest.ty]; exact w.down p c,
   fun p => by rw [s.kids, s.rest.ty]; exact w.nodup p, fun p => by rw [s.kids, s.rest.ty]; exact w.leaf p⟩
theorem Same.links {h h' : H} (s : Same h h') (l : Links h) : Links h' :=
  ⟨fun p hp => by rw [s.kids]; rw [s.rest.ty] at hp; exact chain_same h h' _ _ _ (fun x _ => ⟨s.prev x, s.next x⟩) (l.chain p hp),
   fun c => by rw [s.parent, s.prev, s.next]; exact l.free c, fun c p => by rw [s.parent, s.rest.ty]; exact l.noAttr c p⟩
theorem Same.without {h h' : H} (s : Same h h') (c q : Nat) : without h' c q = without h c q := by unfold Dom.without; rw [s.parent, s.kids]
theorem Same.gap {h h' : H} (s : Same h h') (c : Nat) : Gap h' c ↔ Gap h c := by unfold Gap; simp only [s.parent, s.kids, s.rest.ty]
theorem Same.gone {h h0 h' : H} {c : Nat} (s : Same h h0) (g : Gone h0 h' c) : Gone h h' c :=
  ⟨⟨fun x => by rw [g.parent, s.parent], fun q => by rw [g.kids, s.without], s.rest.trans g.rest⟩, g.par, fun l n => g.links (s.links l) (fun e => n ((s.gap c).1 e))⟩
theorem leave_gone (c : Nat) (h : H) (w : Par h) : ∃ h', leave c h = (.ok (), h') ∧ Gone h h' c := by
  obtain ⟨h', e, t, l⟩ := leave_ok c h w
  exact ⟨h', e, t, t.par w, l⟩
theorem Gone.none {h h' : H} {c : Nat} (g : Gone h h' c) : (h'.nd c).parent = none := by rw [g.parent, if_pos rfl]

theorem types_ne {t s : Nat} (h : t ∈ childTypes s) : childTypes s ≠ [] := fun e => by rw [e] at h; cases h

/-! ### `Node.appendChild` -/
theorem appendRaw_kids (p c : Nat) (h : H) (q : Nat) : (((appendRaw p c h).sNext c none).nd q).kids = if q = p then (h.nd p).kids ++ [c] else (h.nd q).kids := by
  unfold appendRaw; cases (h.nd p).kids.getLast? <;> simp
theorem appendRaw_parent (p c : Nat) (h : H) (x : Nat) : (((appendRaw p c h).sNext c none).nd x).parent = if x = c then some p else (h.nd x).parent := by
  unfold appendRaw; cases (h.nd p).kids.getLast? <;> simp
theorem appendRaw_rest (p c : Nat) (h : H) : Rest h ((appendRaw p c h).sNext c none) := by
  unfold appendRaw
  cases (h.nd p).kids.getLast? with
  | none => exact ((rest_sKids _ _ _).trans (rest_sParent _ _ _)).trans (rest_sNext _ _ _)
  | some l => exact ((((rest_sPrev _ _ _).trans (rest_sNext _ _ _)).trans (rest_sKids _ _ _)).trans (rest_sParent _ _ _)).trans (rest_sNext _ _ _)
theorem appendRaw_links (p c : Nat) (h : H) (hc : (h.nd c).prev = none) (hl : (h.nd p).kids.getLast? ≠ some c) (x : Nat) :
    (((appendRaw p c h).sNext c none).nd x).prev = (if x = c then (h.nd p).kids.getLast? else (h.nd x).prev) ∧
    (((appendRaw p c h).sNext c none).nd x).next = (if x = c then none else if (h.nd p).kids.getLast? = some x then some c else (h.nd x).next) := by
  unfold appendRaw
  cases e : (h.nd p).kids.getLast? with
  | none => by_cases hx : x = c <;> simp [hx, hc]
  | some l =>
    rw [e] at hl
    have : ¬ c = l := fun e => hl (by rw [e])
    by_cases hx : x = c <;> simp [hx, this, eq_comm]
theorem appendOne_ok (p c : Nat) (h : H) (w : Par h) (ht : (h.nd c).ty ∈ childTypes (h.nd p).ty) :
    ∃ h', appendOne p c h = (.ok c, h') ∧ Placed h h' p c (without h c p) [] := by
  unfold appendOne
  rw [if_neg (by simpa using ht)]
  have s := same_clearIf (withKids (h.nd c).ty) p h
  obtain ⟨h1, e1, g0⟩ := leave_gone c _ (s.par w)
  have g := s.gone g0
  dsimp only
  rw [e1, bnd_ok]
  refine ⟨_, rfl, ?_⟩
  have k1 : (h1.nd p).kids = without h c p := g.kids p
  have P : Put h1 ((appendRaw p c h1).sNext c none) p c (without h c p) [] :=
    ⟨appendRaw_parent p c h1, fun q => by rw [appendRaw_kids, k1], fun n => (appendRaw_rest p c h1).ty n⟩
  have ht' : childTypes (h1.nd p).ty ≠ [] := by rw [g.rest.ty]; exact types_ne ht
  refine ⟨fun q => ?_, fun x => ?_, P.par g.par (by simp [k1]) g.none ht', fun l gp hp => ?_, g.rest.trans (appendRaw_rest p c h1), fun hw => ?_⟩
  · rw [P.kids, g.kids]
  · rw [P.parent, g.parent]; split <;> rfl
  · have l1 := g.links l gp
    have hp1 : (h1.nd p).ty ≠ 2 := by rw [g.rest.ty]; exact hp
    have nk : c ∉ (h1.nd p).kids := g.toTaken.nokid w p hp
    have L := appendRaw_links p c h1 (l1.free c g.none).1 (last_ne _ _ nk)
    exact P.links g.par l1 (by simp [k1]) g.none hp1 (fun x => by rw [(L x).1, k1]; simp) (fun x => by rw [(L x).2, k1]; simp)
  · have : Emptied (clearIf (withKids (h.nd c).ty) p h) p := by rw [hw]; exact emptied_clear h p
    exact (g0.rest.trans (appendRaw_rest p c h1)).emptied this

/-! ### `Node.insertBefore` -/
theorem idx_split (a b : List Nat) (r : Nat) (h : r ∉ a) : (a ++ r :: b).idxOf r = a.length := by
  induction a with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, List.idxOf_cons, show (x == r) = false by simp [Ne.symm h.1], ih h.2]; rfl
theorem ins_split (a b : List Nat) (r c : Nat) : (a ++ r :: b).insertIdx a.length c = a ++ c :: r :: b := by
  induction a with
  | nil => rfl
  | cons x l ih => simp [ih]
theorem before_split (a b : List Nat) (r c : Nat) (h : a.length ≠ 0) : (a ++ c :: r :: b)[a.length - 1]? = a.getLast? := by
  rw [List.getElem?_append_left (by omega), List.getLast?_eq_getElem?]
theorem insertOne_type (p c r : Nat) (h : H) (ht : (h.nd c).ty ∉ childTypes (h.nd p).ty) : insertOne p c r h = (.error (cannot h c p), h) := by
  unfold insertOne; rw [if_pos ht]
theorem insertOne_gone (p c r : Nat) (h : H) (w : Par h) (ht : (h.nd c).ty ∈ childTypes (h.nd p).ty) (hr : r ∉ without h c p) :
    ∃ h', insertOne p c r h = (.error notFound, h') ∧ Gone h h' c := by
  unfold insertOne
  rw [if_neg (by simpa using ht)]
  obtain ⟨h1, e1, g⟩ := leave_gone c h w
  rw [e1, bnd_ok, if_pos (by rw [g.kids]; exact hr)]
  exact ⟨h1, rfl, g⟩
theorem insertOne_ok (p c r : Nat) (h : H) (w : Par h) (ht : (h.nd c).ty ∈ childTypes (h.nd p).ty) (a b : List Nat) (e : without h c p = a ++ r :: b) (ha : r ∉ a) :
    ∃ h', insertOne p c r h = (.ok c, h') ∧ Placed h h' p c a (r :: b) := by
  unfold insertOne
  rw [if_neg (by simpa using ht)]
  obtain ⟨h1, e1, g⟩ := leave_gone c h w
  have k1 : (h1.nd p).kids = a ++ r :: b := (g.kids p).trans e
  rw [e1, bnd_ok, if_neg (by rw [k1]; simp)]
  dsimp only
  rw [k1, idx_split _ _ _ ha, clearIf_kids, k1, ins_split]
  -- the three assignments before the test of index
  generalize hg : ((((clearIf (withKids (h1.nd c).ty) p h1).sKids p (a ++ c :: r :: b)).sNext c (some r)).sPrev r (some c)) = g1
  have kg : (g1.nd p).kids = a ++ c :: r :: b := by rw [← hg]; simp
  rw [kg]
  have R1 : Rest h1 g1 := by rw [← hg]; exact (((rest_clearIf _ _ _).trans (rest_sKids _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)
  have cache1 : withKids (h1.nd c).ty = true → Emptied g1 p := by
    intro hw
    rw [← hg, hw]
    exact (((rest_sKids _ _ _).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).emptied (emptied_clear h1 p)
  generalize hf : (if a.length ≠ 0 then (match (a ++ c :: r :: b)[a.length - 1]? with
      | some node => (g1.sNext node (some c)).sPrev c (some node)
      | none => g1) else g1.sPrev c none) = g2
  have ex : g2 = match a.getLast? with | some node => (g1.sNext node (some c)).sPrev c (some node) | none => g1.sPrev c none := by
    rw [← hf]
    cases a with
    | nil => simp
    | cons x l =>
      rw [if_pos (by simp), before_split _ _ _ _ (by simp)]
      simp only [List.getLast?_cons]
  have R2 : Rest g1 g2 := by
    rw [ex]; cases a.getLast? with
    | none => exact rest_sPrev _ _ _
    | some m => exact (rest_sNext _ _ _).trans (rest_sPrev _ _ _)
  have RR : Rest h1 (g2.sParent c (some p)) := (R1.trans R2).trans (rest_sParent _ _ _)
  have P : Put h1 (g2.sParent c (some p)) p c a (r :: b) := by
    refine ⟨fun x => ?_, fun q => ?_, RR.ty⟩
    · rw [sParent_parent, ex]; cases a.getLast? <;> simp [← hg]
    · rw [sParent_kids, ex]; cases a.getLast? <;> simp [← hg]
  refine ⟨_, rfl, ⟨fun q => ?_, fun x => ?_, P.par g.par k1 g.none (by rw [g.rest.ty]; exact types_ne ht), fun l gp hp => ?_, g.rest.trans RR, fun hw => ?_⟩⟩
  · rw [P.kids, g.kids]
  · rw [P.parent, g.parent]; split <;> rfl
  · have l1 := g.links l gp
    have hp1 : (h1.nd p).ty ≠ 2 := by rw [g.rest.ty]; exact hp
    have nk : c ∉ a ++ r :: b := k1 ▸ g.toTaken.nokid w p hp
    have nl : a.getLast? ≠ some c := last_ne _ _ fun h => nk (by simp [h])
    have nr : ¬ c = r := fun h => nk (by simp [h])
    have nd := g.par.nodup p hp1
    rw [k1] at nd
    have nlr : a.getLast? ≠ some r := last_ne _ _ ha
    refine P.links g.par l1 k1 g.none hp1 (fun x => ?_) (fun x => ?_)
    · rw [sParent_prev, ex]
      cases ea : a.getLast? with
      | none => by_cases hx : x = c <;> simp [hx, ← hg, nr, eq_comm]
      | some m => by_cases hx : x = c <;> simp [hx, ← hg, nr, eq_comm]
    · rw [sParent_next, ex]
      cases ea : a.getLast? with
      | none => by_cases hx : x = c <;> simp [hx, ← hg, nr, eq_comm]
      | some m =>
        rw [ea] at nl
        have : ¬ c = m := fun h => nl (by rw [h])
        by_cases hx : x = c <;> simp [hx, ← hg, nr, this, eq_comm]
  · exact (R2.trans (rest_sParent _ _ _)).emptied (cache1 (by rw [g.rest.ty]; exact hw))

/-! ### `Node.replaceChild` -/

/-- c stands in the list of p where o stood, and o is nowhere. -/
structure Swapped (h h' : H) (p c o : Nat) (a b : List Nat) : Prop where
  lists : ∀ q, (h'.nd q).kids = if q = p then a ++ c :: b else without h c q
  parent : ∀ x, (h'.nd x).parent = if x = o then none else if x = c then some p else (h.nd x).parent
  par : Par h'
  links : Links h → ¬ Gap h c → (h.nd p).ty ≠ 2 → Links h'
  rest : Rest h h'
  cache : (withKids (h.nd c).ty || withKids (h.nd o).ty) = true → Emptied h' p
theorem set_split (a b : List Nat) (o c : Nat) : (a ++ o :: b).set a.length c = a ++ c :: b := by
  induction a with
  | nil => rfl
  | cons x l ih => simp [ih]
theorem replaceOne_gone (p c o : Nat) (h : H) (w : Par h) (hco : c ≠ o) (ht : (h.nd c).ty ∈ childTypes (h.nd p).ty) (hr : o ∉ without h c p) :
    ∃ h', replaceOne p c o h = (.error notFound, h') ∧ Gone h h' c := by
  unfold replaceOne
  rw [if_neg (by simpa using ht), if_neg hco]
  obtain ⟨h1, e1, g⟩ := leave_gone c h w
  rw [e1, bnd_ok, if_pos (by rw [g.kids]; exact hr)]
  exact ⟨h1, rfl, g⟩
theorem replaceOne_ok (p c o : Nat) (h : H) (w : Par h) (hp : (h.nd p).ty ≠ 2) (hco : c ≠ o) (ht : (h.nd c).ty ∈ childTypes (h.nd p).ty) (a b : List Nat)
    (e : without h c p = a ++ o :: b) (ha : o ∉ a) : ∃ h', replaceOne p c o h = (.ok (some o), h') ∧ Swapped h h' p c o a b := by
  unfold replaceOne
  rw [if_neg (by simpa using ht), if_neg hco]
  obtain ⟨h1, e1, g⟩ := leave_gone c h w
  have k1 : (h1.nd p).kids = a ++ o :: b := (g.kids p).trans e
  have hp1 : (h1.nd p).ty ≠ 2 := by rw [g.rest.ty]; exact hp
  have mo : o ∈ (h1.nd p).kids := by rw [k1]; simp
  have po := g.par.down p o hp1 mo
  rw [e1, bnd_ok, if_neg (by simpa using mo)]
  dsimp only
  rw [k1, idx_split _ _ _ ha, set_split]
  simp only [sNext_prev, sNext_next, sPrev_prev, sPrev_next, clearIf_prev, clearIf_next, sParent_prev, sParent_next, sKids_prev, sKids_next, oNext_next, if_neg hco, if_true]
  generalize hf : (((((((((h1.sKids p (a ++ c :: b)).sParent c (some p)).sParent o none) |> clearIf (withKids _ || withKids _) p).sNext c (h1.nd o).next).sPrev c (h1.nd o).prev).sNext o none).sPrev o none).oNext (h1.nd o).prev (some c)) = g2
  have nd := g.par.nodup p hp1
  rw [k1] at nd
  have nd2 : (a ++ b).Nodup := nd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  have nob : o ∉ b := (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1
  have nk : c ∉ a ++ o :: b := k1 ▸ g.toTaken.nokid w p hp
  have R1 : Rest h1 g2 := by
    rw [← hf]
    exact ((((((((rest_sKids _ _ _).trans (rest_sParent _ _ _)).trans (rest_sParent _ _ _)).trans (rest_clearIf _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).trans (rest_oNext _ _ _)
  -- compare with o taken out first
  have he : (h1.nd p).kids.erase o = a ++ b := by rw [k1, List.erase_append_right _ ha]; simp
  have Kc := cut_kids p o h1 mo
  have Pc := cut_parent p o h1 mo
  have wc : Par (cutHeap p o h1) := by
    refine Taken.par (h := h1) (c := o) ⟨Pc, fun q => ?_, cut_rest p o h1 mo⟩ g.par
    rw [Kc]; unfold without
    by_cases hr : q = p
    · simp [hr, po]
    · have : ¬ p = q := fun e => hr e.symm
      simp [hr, po, this]
  have kc : ((cutHeap p o h1).nd p).kids = a ++ b := by rw [Kc, if_pos rfl, he]
  have nc : ((cutHeap p o h1).nd c).parent = none := by rw [Pc, if_neg hco]; exact g.none
  generalize hx3 : g2.oPrev (if (h1.nd o).prev = some c then some c else (h1.nd o).next) (some c) = g3
  have R3 : Rest h1 g3 := by rw [← hx3]; exact R1.trans (rest_oPrev _ _ _)
  have tyc := (cut_rest p o h1 mo).ty
  have P : Put (cutHeap p o h1) g3 p c a b := by
    refine ⟨fun x => ?_, fun q => ?_, fun n => by rw [R3.ty, tyc]⟩
    · rw [Pc, ← hx3, ← hf]
      by_cases h1' : x = c
      · simp [h1', hco]
      · have hoc : ¬ o = c := fun e => hco e.symm
        by_cases h2' : x = o <;> simp [h1', h2', hoc]
    · rw [Kc, ← hx3, ← hf]
      by_cases h1' : q = p <;> simp [h1']
  refine ⟨_, rfl, ⟨fun q => ?_, fun x => ?_, P.par wc kc nc (by rw [tyc, g.rest.ty]; exact types_ne ht), fun l gp _ => ?_, g.rest.trans R3, fun hw => ?_⟩⟩
  · rw [P.kids, Kc]; split
    · rfl
    · exact g.kids q
  · rw [P.parent, Pc, g.parent]
    by_cases h1' : x = c
    · have : c ≠ o := hco
      simp [h1', this]
    · simp [h1']
  · have l1 := g.links l gp
    obtain ⟨m1, m2⟩ := chain_mid (k1 ▸ l1.chain p hp1)
    have lc := links_cut p o h1 po g.par l1
    have L := cut_links p o h1 mo (by rw [m2]; exact head_ne _ _ nob) (by rw [m1]; exact last_ne _ _ ha)
    have nca : a.getLast? ≠ some c := last_ne _ _ fun h => nk (by simp [h])
    have ncb : b.head? ≠ some c := head_ne _ _ fun h => nk (by simp [h])
    have noa : a.getLast? ≠ some o := last_ne _ _ ha
    have nob' : b.head? ≠ some o := head_ne _ _ nob
    refine P.links wc lc kc nc (by rw [tyc]; exact hp1) (fun x => ?_) (fun x => ?_)
    · rw [(L x).1, ← hx3, ← hf]
      simp only [oPrev_prev, oNext_prev, sPrev_prev, sNext_prev, clearIf_prev, sParent_prev, sKids_prev, m1, m2, if_neg nca]
      by_cases h1' : x = c
      · subst h1'; simp [hco, ncb]
      · by_cases h2' : x = o
        · subst h2'; simp [h1', nob']
        · simp only [if_neg h1', if_neg h2']; split <;> rfl
    · rw [(L x).2, ← hx3, ← hf]
      simp only [oPrev_next, oNext_next, sPrev_next, sNext_next, clearIf_next, sParent_next, sKids_next, m1, m2]
      by_cases h1' : x = c
      · subst h1'; simp [hco, nca]
      · by_cases h2' : x = o
        · subst h2'; simp [h1', noa]
        · simp only [if_neg h1', if_neg h2']; split <;> rfl
  · refine (rest_oPrev _ _ _).emptied ?_ |> fun e => hx3 ▸ e
    rw [← hf]
    refine ((((rest_sNext _ _ _).trans (rest_sPrev _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).trans (rest_oNext _ _ _) |>.emptied ?_
    have : ((withKids ((((h1.sKids p (a ++ c :: b)).sParent c (some p)).sParent o none).nd c).ty || withKids ((((h1.sKids p (a ++ c :: b)).sParent c (some p)).sParent o none).nd o).ty)) = true := by
      have R0 : Rest h1 (((h1.sKids p (a ++ c :: b)).sParent c (some p)).sParent o none) := ((rest_sKids _ _ _).trans (rest_sParent _ _ _)).trans (rest_sParent _ _ _)
      rw [R0.ty, R0.ty, g.rest.ty, g.rest.ty]; exact hw
    show Emptied (clearIf _ p _) p
    rw [this]; exact emptied_clear _ _
end PyLean.TextLibs.Dom
