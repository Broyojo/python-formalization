import PyLean.TextLibs.Dom.More
import PyLean.TextLibs.Dom.MapLaw

/-! The name and the prefix of an attribute, attributes as ids, `replaceWholeText`, and the last small methods -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- h' is h but for the attribute a, which is `y`; the id cache of the document that a's ownerElement belongs to is empty, and the search in it begins anew. -/
def Named (h h' : H) (a : Nat) (y : Nd) : Prop := h'.top = h.top ∧ ∀ x, h'.nd x =
  (let z := if x = a then y else h.nd x
   if (∃ e, (h.nd a).owner = some e ∧ docOf h e = some x) then { z with cache := [], stack := none } else z)
/-- `a.name = v`; `a.prefix = p`: the attributes of the element keep the keys that they had. -/
def NameLaw : Prop := ∀ (h : H) (a : Nat), (h.nd a).ty = 2 → (∀ e, (h.nd a).owner = some e → e ≠ a) →
  (∀ v, Named h (setName a v h) a { h.nd a with name := v }) ∧
  (∀ p, (p = some (cs "xmlns") ∧ (h.nd a).ns ≠ none ∧ (h.nd a).ns ≠ some [] ∧ (h.nd a).ns ≠ some (cs "http://www.w3.org/2000/xmlns/") → setPrefix a p h = (.error (err "NamespaceErr" "illegal use of 'xmlns' prefix for the wrong namespace"), h)) ∧
    (¬ (p = some (cs "xmlns") ∧ (h.nd a).ns ≠ none ∧ (h.nd a).ns ≠ some [] ∧ (h.nd a).ns ≠ some (cs "http://www.w3.org/2000/xmlns/")) → ∀ l, localName h a = some l →
      ∃ h', setPrefix a p h = (.ok (), h') ∧ Named h h' a { h.nd a with pre := p, name := match p with | none => l | some q => q ++ cs ":" ++ l }))
theorem clearOwner_named (h : H) (a : Nat) (g : H) (y : Nd) (o : ∀ e, (h.nd a).owner = some e → e ≠ a) (t : (h.nd a).ty = 2) (gt : g.top = h.top) (y1 : y.owner = (h.nd a).owner) (y2 : y.ty = (h.nd a).ty) (y3 : y.doc = (h.nd a).doc)
    (hg : ∀ x, g.nd x = if x = a then y else h.nd x) : Named h (clearOwner a g) a y := by
  have ga : g.nd a = y := by rw [hg, if_pos rfl]
  unfold clearOwner; rw [ga, y1]
  cases ho : (h.nd a).owner with
  | none => exact ⟨gt, fun x => by rw [hg]; simp [ho]⟩
  | some e =>
    have ea := o e ho
    have ge : g.nd e = h.nd e := by rw [hg, if_neg ea]
    have de : docOf g e = docOf h e := by unfold docOf; rw [ge]
    refine ⟨by rw [clearId_top, gt], fun x => ?_⟩
    rw [(docLaw_proven g e).2.2.2 x, de, hg]
    simp only [ho, Option.some.injEq, exists_eq_left']
theorem named_again {h g : H} {a : Nat} {y : Nd} (z : Nd) (o : ∀ e, (h.nd a).owner = some e → e ≠ a) (t : (h.nd a).ty = 2) (n : Named h g a y) (z1 : z.owner = (h.nd a).owner) (z2 : z.ty = (h.nd a).ty) (z3 : z.doc = (h.nd a).doc) (z4 : z.cache = (h.nd a).cache) (z5 : z.stack = (h.nd a).stack)
    (f : Nd → Nd) (f1 : f (g.nd a) = if (∃ e, (h.nd a).owner = some e ∧ docOf h e = some a) then { z with cache := [], stack := none } else z) : Named h (clearOwner a (g.upd a f)) a z := by
  have ta : ∀ x, ((g.upd a f).nd x).ty = (h.nd x).ty ∧ ((g.upd a f).nd x).doc = (h.nd x).doc ∨ x = a := fun x => by
    by_cases e : x = a
    · exact .inr e
    · left; rw [upd_nd, if_neg e, n.2 x]; simp only [if_neg e]; split <;> exact ⟨rfl, rfl⟩
  have U : ∀ x, (g.upd a f).nd x = (let w := if x = a then z else h.nd x; if (∃ e, (h.nd a).owner = some e ∧ docOf h e = some x) then { w with cache := [], stack := none } else w) := fun x => by
    rw [upd_nd]; by_cases e : x = a
    · subst e; simp only [if_true]; exact f1
    · rw [if_neg e, n.2 x]; simp only [if_neg e]
  have oa : ((g.upd a f).nd a).owner = (h.nd a).owner := by rw [U]; simp only [if_true]; split <;> exact z1
  unfold clearOwner; rw [oa]
  cases ho : (h.nd a).owner with
  | none => exact ⟨n.1, fun x => by rw [U]; try simp [ho]⟩
  | some e =>
    have ea := o e ho
    have de : docOf (g.upd a f) e = docOf h e := by
      rcases ta e with ⟨q1, q2⟩ | q
      · unfold docOf; rw [q1, q2]
      · exact absurd q ea
    refine ⟨by rw [clearId_top]; exact n.1, fun x => ?_⟩
    rw [(docLaw_proven (g.upd a f) e).2.2.2 x, de, U]
    simp only [ho, Option.some.injEq, exists_eq_left']
    split <;> simp_all
theorem nameLaw_proven : NameLaw := by
  intro h a t o
  refine ⟨fun v => ?_, fun p => ⟨fun hp => ?_, fun hp l hl => ?_⟩⟩
  · unfold setName; exact clearOwner_named h a _ _ o t rfl rfl rfl rfl fun x => by rw [upd_nd]; by_cases e : x = a <;> simp [e]
  · unfold setPrefix; rw [if_pos ⟨hp.1, by
      have h1 := hp.2.1; have h2 := hp.2.2.1
      cases hn : (h.nd a).ns with
      | none => exact absurd hn h1
      | some w => cases w with
        | nil => exact absurd hn h2
        | cons _ _ => rfl, hp.2.2.2⟩]
  · have hp' : ¬ (p = some (cs "xmlns") ∧ full (h.nd a).ns = true ∧ (h.nd a).ns ≠ some xmlnsURI) := fun q => hp ⟨q.1, fun e => by rw [e] at q; exact absurd q.2.1 (by decide), fun e => by rw [e] at q; exact absurd q.2.1 (by decide), q.2.2⟩
    unfold setPrefix; rw [if_neg hp']
    have l1 : localName (h.upd a fun x => { x with pre := p }) a = some l := by rw [← hl]; unfold localName; rw [upd_nd, if_pos rfl]
    simp only [l1]
    refine ⟨_, rfl, ?_⟩
    have n1 : Named h (clearOwner a (h.upd a fun x => { x with pre := p })) a { h.nd a with pre := p } :=
      clearOwner_named h a _ _ o t rfl rfl rfl rfl fun x => by rw [upd_nd]; by_cases e : x = a <;> simp [e]
    unfold setName
    cases p with
    | none => exact named_again { h.nd a with pre := none, name := l } o t n1 rfl rfl rfl rfl rfl (fun x => { x with name := l }) (by rw [n1.2 a]; simp only [if_true]; split <;> rfl)
    | some q => exact named_again { h.nd a with pre := some q, name := q ++ cs ":" ++ l } o t n1 rfl rfl rfl rfl rfl (fun x => { x with name := q ++ [58] ++ l }) (by rw [n1.2 a]; simp only [if_true]; split <;> rfl)

/-! ### Attributes as ids -/
def setIdAttribute (n e : Nat) (name : T) (h : H) : R Unit := setIdAttributeNode n e (getAttributeNode e name h) h
def setIdAttributeNS (n e : Nat) (k : Key) (h : H) : R Unit := setIdAttributeNode n e (getAttributeNodeNS e k h) h
/-- An attribute that is not e's, or None, is refused with NotFoundErr; one that is an id already changes nothing; else its `_is_id` is True, e has one id more, e's document counts one more, and its cache is empty. An element without a document raises after the first two steps. The two other methods look the attribute up first. -/
def IdLaw : Prop := ∀ (h : H) (n e : Nat), (h.nd e).ty = 1 → (∀ x, (h.nd x).ty ≠ 5) →
  setIdAttributeNode n e none h = (.error ⟨"NotFoundErr", []⟩, h) ∧
  (∀ a, (h.nd a).owner ≠ some e → setIdAttributeNode n e (some a) h = (.error ⟨"NotFoundErr", []⟩, h)) ∧
  (∀ a, (h.nd a).owner = some e → (h.nd a).isId = true → setIdAttributeNode n e (some a) h = (.ok (), h)) ∧
  (∀ a, (h.nd a).owner = some e → (h.nd a).isId = false → (h.nd a).ty = 2 →
    (∀ d, (h.nd e).doc = some d → (h.nd d).ty = 9 → ∃ h', setIdAttributeNode n e (some a) h = (.ok (), h') ∧ h'.top = h.top ∧ ∀ x, h'.nd x =
      if x = a then { h.nd a with isId := true } else if x = e then { h.nd e with magic := (h.nd e).magic + 1 } else if x = d then { h.nd d with count := (h.nd d).count + 1, cache := [], stack := none } else h.nd x) ∧
    ((h.nd e).doc = none → ∃ h', setIdAttributeNode n e (some a) h = (.error (err "AttributeError" "'NoneType' object has no attribute '_magic_id_count'"), h') ∧ h'.top = h.top ∧ ∀ x, h'.nd x =
      if x = a then { h.nd a with isId := true } else if x = e then { h.nd e with magic := (h.nd e).magic + 1 } else h.nd x)) ∧
  (∀ l, Has h e l → ∀ q, ((q ∉ l.map fun a => (h.nd a).name) → setIdAttribute n e q h = (.error ⟨"NotFoundErr", []⟩, h)) ∧ ∀ a ∈ l, (h.nd a).name = q → setIdAttribute n e q h = setIdAttributeNode n e (some a) h) ∧
  (∀ l, Has h e l → ∀ k, (k ∉ l.map (keyOf h) → setIdAttributeNS n e k h = (.error ⟨"NotFoundErr", []⟩, h)) ∧ ∀ a ∈ l, keyOf h a = k → setIdAttributeNS n e k h = setIdAttributeNode n e (some a) h)
theorem above_none (t : Nat) (h : H) (no : ∀ x, (h.nd x).ty ≠ t) : ∀ n x, above t h n x = none := by
  intro n; induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; unfold above; cases (h.nd x).parent with
    | none => rfl
    | some c => simp only []; rw [if_neg (no c)]; exact ih c
theorem idLaw_proven : IdLaw := by
  intro h n e te no
  refine ⟨rfl, fun a ha => by unfold setIdAttributeNode; simp only [ne_eq, ha, not_false_iff, if_true]; rfl, fun a ha hi => ?_, fun a ha hi ta => ⟨fun d hd td => ?_, fun hd => ?_⟩, fun l w q => ⟨fun hq => ?_, fun a ha hn => ?_⟩, fun l w k => ⟨fun hq => ?_, fun a ha hn => ?_⟩⟩
  · unfold setIdAttributeNode; simp only [ha, ne_eq, not_true, if_false, above_none 5 h no, Option.isSome_none, Bool.false_eq_true, hi, if_true]
  · have ea : e ≠ a := by rintro rfl; rw [te] at ta; cases ta
    have da : d ≠ a := by rintro rfl; rw [td] at ta; cases ta
    have de : d ≠ e := by rintro rfl; rw [td] at te; cases te
    unfold setIdAttributeNode; simp only [ha, ne_eq, not_true, if_false, above_none 5 h no, Option.isSome_none, Bool.false_eq_true, hi, upd_nd, if_true, if_neg ea, hd]
    refine ⟨_, rfl, by rw [clearId_top]; rfl, fun x => ?_⟩
    have dd : docOf (((h.upd a fun x => { x with isId := true }).upd e fun x => { x with magic := x.magic + 1 }).upd d fun x => { x with count := x.count + 1 }) e = some d := by
      unfold docOf; simp only [upd_nd, if_neg (Ne.symm de), if_true, if_neg ea, te, hd]; rfl
    rw [(docLaw_proven _ e).2.2.2 x, dd]
    simp only [upd_nd, Option.some.injEq]
    by_cases x1 : x = a
    · subst x1; simp [da, Ne.symm da, Ne.symm ea, ha]
    · by_cases x2 : x = e
      · subst x2; simp [de, Ne.symm de, ea, hd]
      · by_cases x3 : x = d
        · subst x3; simp [da, de]
        · simp [x1, x2, x3, Ne.symm x3]
  · have ea : e ≠ a := by rintro rfl; rw [te] at ta; cases ta
    unfold setIdAttributeNode; simp only [ha, ne_eq, not_true, if_false, above_none 5 h no, Option.isSome_none, Bool.false_eq_true, hi, upd_nd, if_true, if_neg ea, hd]
    refine ⟨_, rfl, rfl, fun x => ?_⟩
    simp only [upd_nd]
    by_cases x1 : x = a
    · subst x1; simp [Ne.symm ea, ha]
    · by_cases x2 : x = e
      · subst x2; simp [ea, hd]
      · simp [x1, x2]
  · unfold setIdAttribute; rw [((getAttrLaw_proven h e l w).2.1 q hq).1]; rfl
  · unfold setIdAttribute; rw [← hn, ((getAttrLaw_proven h e l w).1 a ha).1]
  · unfold setIdAttributeNS; rw [((getAttrLaw_proven h e l w).2.2.1 k hq).1]; rfl
  · unfold setIdAttributeNS; rw [← hn, ((getAttrLaw_proven h e l w).1 a ha).2.2.2.1]

/-! ### `replaceWholeText` -/
/-- With the Texts and CDATA sections around n (u before, v behind it) under an Element or a DocumentFragment p: all of u and v go; n stays with the new text and is returned, or, for an empty text, goes too, and None is returned. The links stay consistent, and every node that goes has neither parent nor siblings and keeps its text. -/
def ReplaceWholeLaw : Prop := ∀ (h : H) (n p : Nat) (a u v b : List Nat) (t : T), Par h → Links h → (h.nd n).parent = some p → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = a ++ u ++ n :: v ++ b →
  isText (h.nd n).ty = true → (∀ x ∈ u ++ v, isText (h.nd x).ty = true) → (∀ x, a.getLast? = some x → isText (h.nd x).ty = false) → (∀ x, b.head? = some x → isText (h.nd x).ty = false) → ∀ f, (h.nd p).kids.length < f →
  ∃ h', replaceWholeText f n t h = (.ok (if t = [] then none else some n), h') ∧ Par h' ∧ Links h' ∧ (h'.nd p).kids = (if t = [] then a ++ b else a ++ n :: b) ∧ (∀ q, q ≠ p → (h'.nd q).kids = (h.nd q).kids) ∧
    (∀ x, (h'.nd x).parent = if x ∈ u ++ v ∨ (x = n ∧ t = []) then none else (h.nd x).parent) ∧ ∀ x, (h'.nd x).data = if x = n ∧ t ≠ [] then t else (h.nd x).data
/-- Many removals: the children of p go from a ++ w ++ b to a ++ b. -/
structure CutOut (h h' : H) (p : Nat) (w l : List Nat) : Prop where
  par : Par h'
  links : Links h'
  lists : ∀ q, (h'.nd q).kids = if q = p then l else (h.nd q).kids
  parent : ∀ x, (h'.nd x).parent = if x ∈ w then none else (h.nd x).parent
  rest : Rest h h'
theorem cut_one {h : H} {p c : Nat} {a b : List Nat} (w : Par h) (lk : Links h) (tp : (h.nd p).ty = 1 ∨ (h.nd p).ty = 11) (hk : (h.nd p).kids = a ++ c :: b) : ∃ h', parentRemove (some p) c h = (.ok (), h') ∧ CutOut h h' p [c] (a ++ b) := by
  have p2 : (h.nd p).ty ≠ 2 := by rcases tp with e | e <;> rw [e] <;> decide
  have p9 : (h.nd p).ty ≠ 9 := by rcases tp with e | e <;> rw [e] <;> decide
  have mc : c ∈ (h.nd p).kids := by rw [hk]; simp
  have pc := w.down p c p2 mc
  obtain ⟨h', q, T, w', l', _, _⟩ := (removeLaw_proven h p c w).2 mc pc
  have nd := w.nodup p p2
  refine ⟨h', by unfold parentRemove; simp only [q]; rfl, w', l' p9 lk, fun q => ?_, fun x => ?_, T.rest⟩
  · rw [T.kids]; unfold without
    by_cases e : q = p
    · subst e; rw [if_pos pc, if_pos rfl, hk]; rw [hk] at nd
      have : c ∉ a := fun hm => (List.nodup_append.1 nd).2.2 c hm c (.head _) rfl
      rw [List.erase_append_right _ this]; simp
    · rw [if_neg e, if_neg (by rw [pc]; exact fun h => e (Option.some.inj h).symm)]
  · rw [T.parent]; simp
theorem CutOut.trans {h g k : H} {p : Nat} {w1 w2 l1 l2 : List Nat} (c1 : CutOut h g p w1 l1) (c2 : CutOut g k p w2 l2) : CutOut h k p (w1 ++ w2) l2 :=
  ⟨c2.par, c2.links, fun q => by rw [c2.lists, c1.lists]; split <;> rfl, fun x => by
    rw [c2.parent, c1.parent]; by_cases e1 : x ∈ w1 <;> by_cases e2 : x ∈ w2 <;> simp [e1, e2], c1.rest.trans c2.rest⟩
theorem CutOut.refl {h : H} {p : Nat} (w : Par h) (lk : Links h) : CutOut h h p [] (h.nd p).kids := ⟨w, lk, fun q => by split <;> simp_all, fun x => by simp, Rest.refl _⟩
theorem back_cut (p : Nat) : ∀ (k : Nat) (h : H) (a u r : List Nat) (f : Nat), u.length = k → Par h → Links h → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = a ++ u ++ r → (∀ x ∈ u, isText (h.nd x).ty = true) →
    (∀ x, a.getLast? = some x → isText (h.nd x).ty = false) → k < f → ∃ h' w, dropBack (some p) f (a ++ u).getLast? h = (.ok (), h') ∧ CutOut h h' p w (a ++ r) ∧ ∀ x, x ∈ w ↔ x ∈ u := by
  intro k
  induction k with
  | zero =>
    intro h a u r f hu w lk tp hk ht ha hf
    have : u = [] := List.length_eq_zero_iff.1 hu
    subst this
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨h, [], ?_, ?_, fun x => Iff.rfl⟩
    · rw [List.append_nil]; cases hl : a.getLast? with
      | none => rfl
      | some x => unfold dropBack; rw [if_neg (by rw [ha x hl]; simp)]
    · have := CutOut.refl (p := p) w lk; rw [hk] at this; simpa using this
  | succ k ih =>
    intro h a u r f hu w lk tp hk ht ha hf
    obtain ⟨u', x, rfl⟩ : ∃ u' x, u = u' ++ [x] := ⟨u.dropLast, u.getLast (by rintro rfl; cases hu), (List.dropLast_concat_getLast _).symm⟩
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have p2 : (h.nd p).ty ≠ 2 := by rcases tp with e | e <;> rw [e] <;> decide
    have ch := lk.chain p p2
    have hk1 : (h.nd p).kids = (a ++ u') ++ x :: r := by rw [hk]; simp
    rw [hk1] at ch
    obtain ⟨c1, c2, _⟩ := (chain_split _ _ _ _ _).1 ch
    have pv : (h.nd x).prev = (a ++ u').getLast? := by rw [c2]; simp
    obtain ⟨h1, q1, C1⟩ := cut_one w lk tp hk1
    have ty1 := C1.rest.ty
    obtain ⟨h2, w2, q2, C2, m2⟩ := ih h1 a u' r g (by simpa using hu) C1.par C1.links (by rw [ty1]; exact tp) (by rw [C1.lists, if_pos rfl]) (fun y hy => by rw [ty1]; exact ht y (by simp [hy])) (fun y hy => by rw [ty1]; exact ha y hy) (by omega)
    refine ⟨h2, _, ?_, C1.trans C2, fun y => by simp [m2, or_comm]⟩
    rw [← List.append_assoc, List.getLast?_concat]
    unfold dropBack; rw [if_pos (ht x (by simp)), pv]; simp only [q1, bnd_ok]; exact q2
theorem on_cut (p : Nat) : ∀ (v : List Nat) (h : H) (a b : List Nat) (f : Nat), Par h → Links h → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = a ++ (v ++ b) → (∀ x ∈ v, isText (h.nd x).ty = true) →
    (∀ x, b.head? = some x → isText (h.nd x).ty = false) → v.length < f → ∃ h' w, dropOn (some p) f (v ++ b).head? h = (.ok (), h') ∧ CutOut h h' p w (a ++ b) ∧ ∀ x, x ∈ w ↔ x ∈ v := by
  intro v
  induction v with
  | nil =>
    intro h a b f w lk tp hk ht hb hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨h, [], ?_, ?_, fun x => Iff.rfl⟩
    · cases b with
      | nil => rfl
      | cons x b => simp only [List.nil_append, List.head?_cons]; unfold dropOn; rw [if_neg (by rw [hb x rfl]; simp)]
    · have := CutOut.refl (p := p) w lk; rw [hk] at this; simpa using this
  | cons x v ih =>
    intro h a b f w lk tp hk ht hb hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have p2 : (h.nd p).ty ≠ 2 := by rcases tp with e | e <;> rw [e] <;> decide
    have ch := lk.chain p p2
    have hk1 : (h.nd p).kids = a ++ x :: (v ++ b) := hk
    rw [hk1] at ch
    obtain ⟨_, _, c3, _⟩ := (chain_split _ _ _ _ _).1 ch
    have nx : (h.nd x).next = (v ++ b).head? := by rw [c3]; simp
    obtain ⟨h1, q1, C1⟩ := cut_one w lk tp hk1
    have ty1 := C1.rest.ty
    obtain ⟨h2, w2, q2, C2, m2⟩ := ih h1 a b g C1.par C1.links (by rw [ty1]; exact tp) (by rw [C1.lists, if_pos rfl]) (fun y hy => by rw [ty1]; exact ht y (by simp [hy])) (fun y hy => by rw [ty1]; exact hb y hy) (by simp at hf; omega)
    refine ⟨h2, _, ?_, C1.trans C2, fun y => by simp [m2]⟩
    simp only [List.cons_append, List.head?_cons]
    unfold dropOn; rw [if_pos (ht x (by simp)), nx]; simp only [q1, bnd_ok]; exact q2
theorem replaceWholeLaw_proven : ReplaceWholeLaw := by
  intro h n p a u v b t w lk hp tp hk tn ht ha hb f hf
  have p2 : (h.nd p).ty ≠ 2 := by rcases tp with e | e <;> rw [e] <;> decide
  have nd := w.nodup p p2
  have ch := lk.chain p p2
  have hk1 : (h.nd p).kids = (a ++ u) ++ n :: (v ++ b) := by rw [hk]; simp
  rw [hk1] at ch nd hf
  obtain ⟨_, c2, _⟩ := (chain_split _ _ _ _ _).1 ch
  have pv : (h.nd n).prev = (a ++ u).getLast? := by rw [c2]; simp
  have nu : n ∉ u := fun hm => (List.nodup_append.1 nd).2.2 n (by simp [hm]) n (.head _) rfl
  have nv : n ∉ v := fun hm => (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1 (by simp [hm])
  obtain ⟨h1, w1, q1, C1, m1⟩ := back_cut p u.length h a u (n :: (v ++ b)) f rfl w lk tp hk1 (fun x hx => ht x (by simp [hx])) ha (by simp at hf; omega)
  have k1 : (h1.nd p).kids = a ++ n :: (v ++ b) := by rw [C1.lists, if_pos rfl]
  have p21 : (h1.nd p).ty ≠ 2 := by rw [C1.rest.ty]; exact p2
  have ch1 := C1.links.chain p p21
  rw [k1] at ch1
  obtain ⟨_, _, c3, _⟩ := (chain_split _ _ _ _ _).1 ch1
  have nx : (h1.nd n).next = (v ++ b).head? := by rw [c3]; simp
  have tp1 : (h1.nd p).ty = 1 ∨ (h1.nd p).ty = 11 := by rw [C1.rest.ty]; exact tp
  unfold replaceWholeText
  simp only [hp, pv, q1, bnd_ok, nx]
  by_cases t0 : t = []
  · subst t0
    obtain ⟨h2, q2, C2⟩ := cut_one C1.par C1.links tp1 k1
    obtain ⟨h3, w3, q3, C3, m3⟩ := on_cut p v h2 a b f C2.par C2.links (by rw [C2.rest.ty]; exact tp1) (by rw [C2.lists, if_pos rfl]) (fun x hx => by rw [C2.rest.ty, C1.rest.ty]; exact ht x (by simp [hx])) (fun x hx => by rw [C2.rest.ty, C1.rest.ty]; exact hb x hx) (by simp at hf; omega)
    have C := (C1.trans C2).trans C3
    simp only [if_true, q2, bnd_ok, q3, ne_eq, not_true, if_false]
    refine ⟨h3, rfl, C.par, C.links, by rw [C.lists, if_pos rfl], fun q hq => by rw [C.lists, if_neg hq], fun x => ?_, fun x => by rw [C.rest.data]; simp⟩
    rw [C.parent]; simp only [List.mem_append, List.mem_singleton, m1, m3, and_true]
    by_cases x1 : x ∈ u <;> by_cases x2 : x = n <;> by_cases x3 : x ∈ v <;> simp [x1, x2, x3]
  · obtain ⟨h3, w3, q3, C3, m3⟩ := on_cut p v h1 (a ++ [n]) b f C1.par C1.links tp1 (by rw [k1]; simp) (fun x hx => by rw [C1.rest.ty]; exact ht x (by simp [hx])) (fun x hx => by rw [C1.rest.ty]; exact hb x hx) (by simp at hf; omega)
    have C := C1.trans C3
    have s := sData_all h3 n t
    obtain ⟨p4, l4⟩ := sData_par C.par C.links n t
    simp only [if_neg t0, bnd_ok, q3, ne_eq, t0, not_false_iff, if_true]
    refine ⟨h3.sData n t, by simp only [if_false, bnd_ok, q3], p4, l4, by rw [(s p).2.1, C.lists, if_pos rfl]; simp, fun q hq => by rw [(s q).2.1, C.lists, if_neg hq], fun x => ?_, fun x => by rw [(s x).2.2.2.2.2.2, C.rest.data]; simp⟩
    rw [(s x).2.2.1, C.parent]; simp [m1, m3, t0]
end PyLean.TextLibs.Dom
