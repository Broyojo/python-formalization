import PyLean.TextLibs.Dom.TreeOps

/-! The laws of the tree operations as they stand in the registry -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The classes that take children with the methods of `Node`: Element, DocumentFragment, Attr; a Document has two methods of its own. -/
def Parent (h : H) (p : Nat) : Prop := (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 ∨ (h.nd p).ty = 2
theorem Parent.facts {h : H} {p : Nat} (hp : Parent h p) : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 ∧ (h.nd p).ty ≠ 9 := by
  rcases hp with e | e | e <;> rw [e] <;> decide

/-- `p.removeChild(c)` -/
def RemoveLaw : Prop := ∀ (h : H) (p c : Nat), Par h →
  (Parent h p ∨ (h.nd p).ty = 9 → c ∉ (h.nd p).kids → removeChild p c h = (.error ⟨"NotFoundErr", []⟩, h)) ∧
  (c ∈ (h.nd p).kids → (h.nd c).parent = some p → ∃ h', removeChild p c h = (.ok c, h') ∧ Taken h h' c ∧ Par h' ∧
    ((h.nd p).ty ≠ 9 → Links h → Links h') ∧ ((h.nd p).ty ≠ 9 → withKids (h.nd c).ty = true → Emptied h' p) ∧
    -- a Document leaves the old siblings of c as they are
    ((h.nd p).ty = 9 → ∀ x, (h'.nd x).prev = (if x = c then none else (h.nd x).prev) ∧ (h'.nd x).next = (if x = c then none else (h.nd x).next) ∧ (h'.nd x).cache = (h.nd x).cache))
theorem removeLaw_proven : RemoveLaw := by
  intro h p c w
  refine ⟨fun hp hc => ?_, fun hc hpar => ?_⟩
  · unfold removeChild
    rcases hp with hp | hp
    · obtain ⟨h1, h2, h3⟩ := hp.facts
      rw [if_neg h3, h1, if_neg (by simp), if_neg h2]
      unfold nodeRemove; rw [if_pos hc]; rfl
    · rw [if_pos hp]; unfold docRemove; rw [if_pos hc]; rfl
  · obtain ⟨h', e, g⟩ := leave_gone c h w
    have e' : ∃ v, removeChild p c h = (.ok v, h') := by
      unfold leave at e; rw [hpar] at e; dsimp only at e
      cases e2 : removeChild p c h with
      | mk r h2 => cases r with
        | error x => rw [e2] at e; cases e
        | ok v => rw [e2] at e; cases e; exact ⟨v, rfl⟩
    obtain ⟨v, e'⟩ := e'
    by_cases h9 : (h.nd p).ty = 9
    · have nd := w.nodup p (by rw [h9]; decide)
      have e3 := docRemove_ok p c h hc nd
      have e4 : removeChild p c h = docRemove p c h := by unfold removeChild; rw [if_pos h9]
      rw [e4, e3] at e'; cases e'
      refine ⟨_, by rw [e4, e3], g.toTaken, g.par, fun n => absurd h9 n, fun n => absurd h9 n, fun _ x => ?_⟩
      refine ⟨by simp [docHeap], by simp [docHeap], ?_⟩
      simp only [docHeap, H.sParent, H.sPrev, H.sNext, H.sKids, upd_nd]
      split <;> split <;> rfl
    · have e4 : removeChild p c h = nodeRemove p c h := by
        unfold removeChild at e' ⊢; rw [if_neg h9] at e' ⊢
        split at e'
        · cases e'
        · next h1 =>
          rw [if_neg h1]
          split at e'
          · cases e'
          · next h2 => rw [if_neg h2]
      have e5 := nodeRemove_ok p c h hc
      rw [e4, e5] at e'; cases e'
      refine ⟨_, by rw [e4, e5], g.toTaken, g.par, fun _ l => links_cut p c h hpar w l, fun _ hw => ?_, fun n => absurd n h9⟩
      unfold cutHeap nodeRemove
      rw [if_neg (by simpa using hc)]
      dsimp only
      refine (rest_sParent _ _ _).emptied ?_
      have R : Rest h ((((h.sKids p ((h.nd p).kids.erase c)).oPrev ((h.sKids p ((h.nd p).kids.erase c)).nd c).next ((h.sKids p ((h.nd p).kids.erase c)).nd c).prev))) := (rest_sKids _ _ _).trans (rest_oPrev _ _ _)
      rw [((((R.trans (rest_oNext _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _))).ty, hw]
      exact emptied_clear _ _

/-- `p.insertBefore(c, r)` for a reference node r and a c that is no DocumentFragment -/
def InsertLaw : Prop := ∀ (h : H) (n p c r : Nat), Par h → Parent h p ∨ (h.nd p).ty = 9 → (h.nd c).ty ≠ 11 →
  ((h.nd c).ty ∉ childTypes (h.nd p).ty → insertBefore (n + 1) p c (some r) h = (.error (cannot h c p), h)) ∧
  ((h.nd c).ty ∈ childTypes (h.nd p).ty →
    (r ∉ without h c p → ∃ h', insertBefore (n + 1) p c (some r) h = (.error ⟨"NotFoundErr", []⟩, h') ∧ Gone h h' c) ∧
    (∀ a b, without h c p = a ++ r :: b → r ∉ a → ∃ h', insertBefore (n + 1) p c (some r) h = (.ok c, h') ∧ Placed h h' p c a (r :: b)))
theorem insert_is (n p c r : Nat) (h : H) (hp : Parent h p ∨ (h.nd p).ty = 9) (hc : (h.nd c).ty ≠ 11) : insertBefore (n + 1) p c (some r) h = insertOne p c r h := by
  have : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 := by
    rcases hp with hp | hp
    · exact ⟨hp.facts.1, hp.facts.2.1⟩
    · rw [hp]; decide
  rw [insertBefore, this.1, if_neg (by simp), if_neg this.2, if_neg hc]
theorem insertLaw_proven : InsertLaw := by
  intro h n p c r w hp hc
  rw [insert_is n p c r h hp hc]
  exact ⟨insertOne_type p c r h, fun ht => ⟨insertOne_gone p c r h w ht, insertOne_ok p c r h w ht⟩⟩

/-- `p.appendChild(c)`, and `p.insertBefore(c, None)`, for a c that is no DocumentFragment -/
def AppendLaw : Prop := ∀ (h : H) (n p c : Nat), Par h → (h.nd c).ty ≠ 11 →
  ((Parent h p ∨ (h.nd p).ty = 9) → (h.nd c).ty ∉ childTypes (h.nd p).ty →
    appendChild (n + 1) p c h = (.error (cannot h c p), h) ∧ insertBefore (n + 2) p c none h = (.error (cannot h c p), h)) ∧
  (Parent h p → (h.nd c).ty ∈ childTypes (h.nd p).ty →
    (∃ h', appendChild (n + 1) p c h = (.ok c, h') ∧ Placed h h' p c (without h c p) []) ∧
    (∃ h', insertBefore (n + 2) p c none h = (.ok c, h') ∧ Placed h h' p c (without h c p) [])) ∧
  -- a Document has one Element at most
  ((h.nd p).ty = 9 → (h.nd c).ty ∈ childTypes 9 →
    ((h.nd c).ty = 1 ∧ (∃ x ∈ without h c p, (h.nd x).ty = 1) →
      ∃ h', appendChild (n + 1) p c h = (.error ⟨"HierarchyRequestErr", [.s (cs "two document elements disallowed")]⟩, h') ∧ Gone h h' c) ∧
    (¬ ((h.nd c).ty = 1 ∧ ∃ x ∈ without h c p, (h.nd x).ty = 1) →
      ∃ h', appendChild (n + 1) p c h = (.ok c, h') ∧ Placed h h' p c (without h c p) []))
/-- To leave a parent twice is to leave it once. -/
theorem placed_gone {h h1 h' : H} {p c : Nat} (g : Gone h h1 c) (P : Placed h1 h' p c (without h1 c p) []) : Placed h h' p c (without h c p) [] := by
  have w1 : ∀ q, without h1 c q = without h c q := fun q => by
    show (if (h1.nd c).parent = some q then _ else _) = _
    rw [g.none, if_neg (by simp)]; exact g.kids q
  have gp : ¬ Gap h1 c := fun ⟨q, e, _⟩ => by rw [g.none] at e; cases e
  refine ⟨fun q => by rw [P.lists, w1, w1], fun x => ?_, P.par, fun l n hp => P.links (g.links l n) gp (by rw [g.rest.ty]; exact hp), g.rest.trans P.rest, fun hw => P.cache (by rw [g.rest.ty]; exact hw)⟩
  rw [P.parent, g.parent]; split <;> rfl
theorem docElem_some (h : H) (p : Nat) : (docElem h p).isSome = true ↔ ∃ x ∈ (h.nd p).kids, (h.nd x).ty = 1 := by
  unfold docElem; rw [List.find?_isSome]; simp
theorem appendLaw_proven : AppendLaw := by
  intro h n p c w hc
  refine ⟨fun hp ht => ?_, fun hp ht => ?_, fun h9 ht => ?_⟩
  · have f : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 := by
      rcases hp with hp | hp
      · exact ⟨hp.facts.1, hp.facts.2.1⟩
      · rw [hp]; decide
    constructor
    · rw [appendChild, f.1, if_neg (by simp), if_neg f.2]
      by_cases h9 : (h.nd p).ty = 9
      · rw [if_pos h9, if_pos (by rw [← h9]; exact ht)]
      · rw [if_neg h9, if_neg hc]; unfold appendOne; rw [if_pos ht]
    · rw [insertBefore, f.1, if_neg (by simp), if_neg f.2, if_neg hc]
      rw [if_pos ht]
  · obtain ⟨f1, f2, f3⟩ := hp.facts
    have A : ∀ (m : Nat) (h : H), Parent h p → (h.nd c).ty ≠ 11 → appendChild (m + 1) p c h = appendOne p c h := by
      intro m h hp hc
      obtain ⟨f1, f2, f3⟩ := hp.facts
      rw [appendChild, f1, if_neg (by simp), if_neg f2, if_neg f3, if_neg hc]
    constructor
    · rw [A n h hp hc]; exact appendOne_ok p c h w ht
    · rw [insertBefore, f1, if_neg (by simp), if_neg f2, if_neg hc]
      rw [if_neg (by simpa using ht)]
      obtain ⟨h1, e1, g⟩ := leave_gone c h w
      have hp1 : Parent h1 p := by unfold Parent; rw [g.rest.ty]; exact hp
      rw [e1, bnd_ok, A n h1 hp1 (by rw [g.rest.ty]; exact hc)]
      obtain ⟨h2, e2, P⟩ := appendOne_ok p c h1 g.par (by rw [g.rest.ty, g.rest.ty]; exact ht)
      rw [e2]
      exact ⟨h2, rfl, placed_gone g P⟩
  · obtain ⟨h1, e1, g⟩ := leave_gone c h w
    have k1 : (h1.nd p).kids = without h c p := g.kids p
    have el : (docElem h1 p).isSome = true ↔ ∃ x ∈ without h c p, (h.nd x).ty = 1 := by rw [docElem_some, k1]; simp only [g.rest.ty]
    have step : appendChild (n + 1) p c h = if (h.nd c).ty = 1 ∧ (docElem h1 p).isSome = true then (.error (err "HierarchyRequestErr" "two document elements disallowed"), h1) else appendOne p c h1 := by
      rw [appendChild, h9, show childless 9 = false from rfl, if_neg (by simp), if_neg (by decide), if_pos rfl, if_neg (by simpa using ht), e1, bnd_ok, g.rest.ty, if_neg hc]
    rw [step]
    constructor
    · intro hx; rw [if_pos ⟨hx.1, el.2 hx.2⟩]; exact ⟨h1, rfl, g⟩
    · intro hx; rw [if_neg fun e => hx ⟨e.1, el.1 e.2⟩]
      obtain ⟨h2, e2, P⟩ := appendOne_ok p c h1 g.par (by rw [g.rest.ty, g.rest.ty, h9]; exact ht)
      exact ⟨h2, e2, placed_gone g P⟩

/-- `p.replaceChild(c, o)` for a c that is no DocumentFragment, and p no Attr -/
def ReplaceLaw : Prop := ∀ (h : H) (n p c o : Nat), Par h → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 ∨ (h.nd p).ty = 9 → (h.nd c).ty ≠ 11 →
  ((h.nd c).ty ∉ childTypes (h.nd p).ty → replaceChild n p c o h = (.error (cannot h c p), h)) ∧
  ((h.nd c).ty ∈ childTypes (h.nd p).ty →
    (c = o → replaceChild n p c o h = (.ok none, h)) ∧
    (c ≠ o → o ∉ without h c p → ∃ h', replaceChild n p c o h = (.error ⟨"NotFoundErr", []⟩, h') ∧ Gone h h' c) ∧
    (c ≠ o → ∀ a b, without h c p = a ++ o :: b → o ∉ a → ∃ h', replaceChild n p c o h = (.ok (some o), h') ∧ Swapped h h' p c o a b))
theorem replaceLaw_proven : ReplaceLaw := by
  intro h n p c o w hp hc
  have f : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 ∧ (h.nd p).ty ≠ 2 := by rcases hp with e | e | e <;> rw [e] <;> decide
  have A : replaceChild n p c o h = replaceOne p c o h := by
    unfold replaceChild; rw [f.1, if_neg (by simp), if_neg f.2.1, if_neg hc]
  rw [A]
  refine ⟨fun ht => by unfold replaceOne; rw [if_pos ht], fun ht => ⟨fun e => ?_, fun e => replaceOne_gone p c o h w e ht, fun e => replaceOne_ok p c o h w f.2.2 e ht⟩⟩
  unfold replaceOne; rw [if_neg (by simpa using ht), if_pos e]
end PyLean.TextLibs.Dom
