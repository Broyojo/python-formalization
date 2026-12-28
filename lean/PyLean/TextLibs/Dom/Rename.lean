import PyLean.TextLibs.Dom.Clone
import PyLean.TextLibs.Dom.Ids
import PyLean.TextLibs.Dom.Refute

/-! `Document.renameNode` and `DOMImplementation.createDocument` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### renameNode -/
theorem Has.same {h g : H} {e : Nat} {l : List Nat} (w : Has h e l) (T : ∀ x, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).doc = (h.nd x).doc)
    (F : ∀ x, x = e ∨ x ∈ l → (g.nd x).name = (h.nd x).name ∧ keyOf g x = keyOf h x ∧ (g.nd x).owner = (h.nd x).owner ∧ (g.nd x).kids = (h.nd x).kids ∧ (g.nd x).attrs = (h.nd x).attrs ∧ (g.nd x).attrsNS = (h.nd x).attrsNS)
    (I : ∀ a ∈ l, (g.nd a).isId = true → (g.nd a).doc ≠ none) : Has g e l := by
  have fe := F e (.inl rfl)
  have n : ∀ a ∈ l, (g.nd a).name = (h.nd a).name := fun a ha => (F a (.inr ha)).1
  have k : ∀ a ∈ l, keyOf g a = keyOf h a := fun a ha => (F a (.inr ha)).2.1
  refine ⟨(T e).1.trans w.ty, ?_, by rw [List.map_congr_left n]; exact w.names, by rw [List.map_congr_left k]; exact w.keys, fun a ha => (F a (.inr ha)).2.2.1.trans (w.own a ha), fun a ha => ⟨(T a).1.trans (w.attr a ha).1, fun t ht => ?_⟩, I, fun x d hd => ?_⟩
  · rw [fe.2.2.2.2.1, fe.2.2.2.2.2, table_congr _ n, table_congr _ k]; exact w.dicts
  · rw [(F a (.inr ha)).2.2.2.1] at ht; exact (T t).1.trans ((w.attr a ha).2 t ht)
  · rw [(T x).2] at hd; exact (T d).1.trans (w.docs x d hd)
theorem But.f {u v : Nd} (b : But u v) : v.ty = u.ty ∧ v.name = u.name ∧ v.data = u.data ∧ v.ns = u.ns ∧ v.pre = u.pre ∧ v.loc = u.loc ∧ v.doc = u.doc ∧ v.kids = u.kids ∧ v.owner = u.owner ∧ v.isId = u.isId ∧ v.attrs = u.attrs ∧ v.attrsNS = u.attrsNS := by
  unfold But at b; rw [b]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem clearOwner_but (a : Nat) (h : H) (x : Nat) : But (h.nd x) ((clearOwner a h).nd x) := by
  unfold clearOwner; split
  · exact (clearId_but _ h x).1
  · rfl
/-- g is h, but the node a is u; the id caches and counts of ids are left out. -/
def Turned (h g : H) (a : Nat) (u : Nd) : Prop := But u (g.nd a) ∧ ∀ x, x ≠ a → But (h.nd x) (g.nd x)
theorem Turned.step {h g : H} {a : Nat} {u : Nd} (t : Turned h g a u) (f : Nd → Nd) (hf : ∀ p q, But p q → But (f p) (f q)) : Turned h (clearOwner a (g.upd a f)) a (f u) := by
  refine ⟨?_, fun x hx => ?_⟩
  · have := clearOwner_but a (g.upd a f) a; rw [upd_nd, if_pos rfl] at this; exact (hf _ _ t.1).trans this
  · have := clearOwner_but a (g.upd a f) x; rw [upd_nd, if_neg hx] at this; exact (t.2 x hx).trans this
theorem Turned.upd {h g : H} {a : Nat} {u : Nd} (t : Turned h g a u) (f : Nd → Nd) (hf : ∀ p q, But p q → But (f p) (f q)) : Turned h (g.upd a f) a (f u) :=
  ⟨by rw [upd_nd, if_pos rfl]; exact hf _ _ t.1, fun x hx => by rw [upd_nd, if_neg hx]; exact t.2 x hx⟩
/-- prefix and local name after renaming: both None without a namespace, else the two parts of the name -/
def newPre (ns : Option T) (name : T) : Option T := if ns = none then none else (nssplit name).1
def newLoc (ns : Option T) (name : T) : Option T := if ns = none then none else some (nssplit name).2
/-- `xmlns` with another namespace than its own -/
def BadXmlns (h : H) (n : Nat) (ns : Option T) (name : T) : Prop := ns ≠ none ∧ ns ≠ some xmlnsURI ∧ ((nssplit name).1 = some (cs "xmlns") ∨ (name = cs "xmlns" ∧ (h.nd n).ty = 2))
/-- The namespace that the attribute had until now does not go with the new prefix xmlns. -/
def OldNs (h : H) (n : Nat) (ns : Option T) (name : T) : Prop := newPre ns name = some (cs "xmlns") ∧ full (h.nd n).ns = true ∧ (h.nd n).ns ≠ some xmlnsURI
def nsErr (s : String) : E := err "NamespaceErr" s
/-- The three assignments and the two names, on an attribute whose old namespace is not in the way -/
theorem turn {h g : H} {n : Nat} {u : Nd} (t : Turned h g n u) (p : Option T) (ns loc : Option T) (name : T) (bad : ¬ (p = some (cs "xmlns") ∧ full u.ns = true ∧ u.ns ≠ some xmlnsURI)) :
    ∃ g1, setPrefix n p g = (.ok (), g1) ∧ Turned h (setName n name (setName n name (g1.upd n fun x => { x with loc := some loc, ns := ns }))) n { u with pre := p, loc := some loc, ns := ns, name := name } := by
  have un : (g.nd n).ns = u.ns := t.1.f.2.2.2.1
  unfold setPrefix
  rw [un, if_neg bad]
  refine ⟨_, rfl, ?_⟩
  unfold setName
  have s1 := t.step (fun x => { x with pre := p }) (fun a b h => by unfold But at *; rw [h])
  have s2 := s1.step (fun x => { x with name := (match p with | none => (localName (g.upd n fun x => { x with pre := p }) n).getD [] | some p => p ++ [58] ++ (localName (g.upd n fun x => { x with pre := (some p) }) n).getD (cs "None")) }) (fun a b h => by unfold But at *; rw [h])
  have s3 := s2.upd (fun x => { x with loc := some loc, ns := ns }) (fun a b h => by unfold But at *; rw [h])
  have s4 := s3.step (fun x => { x with name := name }) (fun a b h => by unfold But at *; rw [h])
  have s5 := s4.step (fun x => { x with name := name }) (fun a b h => by unfold But at *; rw [h])
  cases p <;> exact s5
theorem pl_eq (h : H) (n : Nat) (ns : Option T) (name : T) (hx : ¬ BadXmlns h n ns name) :
    (if ns ≠ none then if 58 ∈ name then if (nssplit name).1 = some (cs "xmlns") ∧ ns ≠ some xmlnsURI then .error (err "NamespaceErr" "illegal use of 'xmlns' prefix") else .ok ((nssplit name).1, some (nssplit name).2)
      else if name = cs "xmlns" ∧ ns ≠ some xmlnsURI ∧ (h.nd n).ty = 2 then .error (err "NamespaceErr" "illegal use of the 'xmlns' attribute") else .ok (none, some name)
    else .ok (none, none) : Except E (Option T × Option T)) = .ok (newPre ns name, newLoc ns name) := by
  unfold newPre newLoc
  by_cases h0 : ns = none
  · simp [h0]
  · rw [if_pos h0, if_neg h0, if_neg h0]
    by_cases h1 : 58 ∈ name
    · rw [if_pos h1, if_neg fun q => hx ⟨h0, q.2, .inl q.1⟩]
    · rw [if_neg h1, if_neg fun q => hx ⟨h0, q.2.1, .inr ⟨q.1, q.2.2⟩⟩]
      have : nssplit name = (none, name) := by unfold nssplit; rw [if_neg h1]
      rw [this]
/-- `doc.renameNode(n, ns, name)`. A node of another document, a node that is neither Element nor Attr, the prefix xmlns and the attribute name xmlns with another namespace than theirs are refused, and nothing changes. An Element then has the new name, namespace, prefix and localName, and nothing else changes. So does an attribute without element. An attribute n of the element e is taken out and put back at the end: the others that had the new name, or the new pair of namespace and localName, are gone (without a namespace the localName is None, so that is every attribute that was renamed so before); the data and the id stay; its Text is gone. If the attribute had another namespace than that of xmlns and gets the prefix xmlns, NamespaceErr is raised also with the right new namespace, and n has left e. -/
def RenameLaw : Prop := ∀ (h : H) (fuel d n : Nat) (ns : Option T) (name : T),
  ((h.nd n).doc ≠ some d → ∃ s, renameNode fuel d n ns name h = (.error ⟨"WrongDocumentErr", [.s s]⟩, h)) ∧
  ((h.nd n).doc = some d →
    ((h.nd n).ty ≠ 1 → (h.nd n).ty ≠ 2 → renameNode fuel d n ns name h = (.error (err "NotSupportedErr" "renameNode() only applies to element and attribute nodes"), h)) ∧
    ((h.nd n).ty = 1 ∨ (h.nd n).ty = 2 → BadXmlns h n ns name → renameNode fuel d n ns name h = (.error (nsErr (if 58 ∈ name then "illegal use of 'xmlns' prefix" else "illegal use of the 'xmlns' attribute")), h)) ∧
    (¬ BadXmlns h n ns name →
      ((h.nd n).ty = 1 → renameNode fuel d n ns name h = (.ok n, h.upd n fun x => { x with name := name, ns := ns, pre := newPre ns name, loc := some (newLoc ns name) })) ∧
      ((h.nd n).ty = 2 → (h.nd n).owner = none →
        (OldNs h n ns name → renameNode fuel d n ns name h = (.error (nsErr "illegal use of 'xmlns' prefix for the wrong namespace"), h)) ∧
        (¬ OldNs h n ns name → ∃ g, renameNode fuel d n ns name h = (.ok n, g) ∧ Turned h g n { h.nd n with name := name, ns := ns, pre := newPre ns name, loc := some (newLoc ns name) })) ∧
      (∀ e l, Has h e l → n ∈ l →
        (OldNs h n ns name → ∃ g, renameNode fuel d n ns name h = (.error (nsErr "illegal use of 'xmlns' prefix for the wrong namespace"), g) ∧ Has g e (l.erase n)) ∧
        (¬ OldNs h n ns name → (∀ x, (h.nd x).ty ≠ 5) → ((h.nd n).isId = true → (h.nd e).doc ≠ none) →
          ∃ g, renameNode fuel d n ns name h = (.ok n, g) ∧ Has g e ((l.filter fun b => b ≠ n ∧ (h.nd b).name ≠ name ∧ keyOf h b ≠ (ns, newLoc ns name)) ++ [n]) ∧
            (∀ x, (g.nd x).data = (h.nd x).data ∧ (x ≠ n → (g.nd x).name = (h.nd x).name ∧ keyOf g x = keyOf h x)) ∧
            (g.nd n).name = name ∧ (g.nd n).ns = ns ∧ (g.nd n).pre = newPre ns name ∧ (g.nd n).loc = some (newLoc ns name) ∧ (g.nd n).isId = (h.nd n).isId ∧ (g.nd n).kids = []))))
theorem renameLaw_proven : RenameLaw := by
  intro h fuel d n ns name
  refine ⟨fun hd => ⟨_, by unfold renameNode; rw [if_pos hd]⟩, fun hd => ⟨fun h1 h2 => by unfold renameNode; rw [if_neg (not_not_intro hd), if_pos ⟨h1, h2⟩], fun ht hx => ?_, fun hx => ?_⟩⟩
  · unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (fun q => ht.elim q.1 q.2)]
    obtain ⟨x1, x2, x3⟩ := hx
    simp only [if_pos x1]
    by_cases h1 : 58 ∈ name
    · have x4 : (nssplit name).1 = some (cs "xmlns") := by
        rcases x3 with x3 | x3
        · exact x3
        · rw [x3.1] at h1; exact absurd h1 (by decide)
      simp only [if_pos h1, if_pos (And.intro x4 x2)]; rfl
    · have x4 : name = cs "xmlns" ∧ (h.nd n).ty = 2 := by
        rcases x3 with x3 | x3
        · unfold nssplit at x3; rw [if_neg h1] at x3; cases x3
        · exact x3
      simp only [if_neg h1, if_pos (And.intro x4.1 (And.intro x2 x4.2))]; rfl
  · have pe := pl_eq h n ns name hx
    have base : (h.nd n).ty = 1 ∨ (h.nd n).ty = 2 → ¬ ((h.nd n).ty ≠ 1 ∧ (h.nd n).ty ≠ 2) := fun ht q => ht.elim q.1 q.2
    refine ⟨fun t => ?_, fun t ho => ⟨fun ob => ?_, fun ob => ?_⟩, fun e l w hn => ?_⟩
    · unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (base (.inl t))]; simp only [pe]
      rw [if_neg (by rw [t]; decide)]
    · unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (base (.inr t))]; simp only [pe]
      rw [if_pos t]; simp only [ho, bnd_ok]
      unfold OldNs at ob
      unfold setPrefix; rw [if_pos ob]; rfl
    · obtain ⟨g1, s1, s2⟩ := turn (h := h) (g := h) (n := n) (u := h.nd n) ⟨rfl, fun _ _ => rfl⟩ (newPre ns name) ns (newLoc ns name) name ob
      refine ⟨_, ?_, s2⟩
      unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (base (.inr t))]; simp only [pe]
      rw [if_pos t]; simp only [ho, bnd_ok, s1]
    · have t := (w.attr n hn).1
      have ho := w.own n hn
      have ne : n ≠ e := by rintro rfl; rw [w.ty] at t; cases t
      obtain ⟨h1, L, W, e1, _⟩ := (removeAttrLaw_proven h e l w).2.2 n hn
      have hO : n ∉ (h.nd n).kids := fun hm => by have := (w.attr n hn).2 n hm; rw [t] at this; cases this
      have hE : e ∉ (h.nd n).kids := fun hm => by have := (w.attr n hn).2 e hm; rw [w.ty] at this; cases this
      have K := L.keeps hO hE ne
      have fn := L.attr.f
      have nl := nodup_of_map _ w.names
      have nn : n ∉ l.erase n := fun hm => ((nl.mem_erase_iff).1 hm).1 rfl
      constructor
      · intro ob
        refine ⟨h1, ?_, W⟩
        unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (base (.inr t))]; simp only [pe]
        rw [if_pos t]; simp only [ho, e1, bnd_ok]
        have un : (h1.nd n).ns = (h.nd n).ns := fn.2.2.2.1
        unfold OldNs at ob; rw [← un] at ob
        unfold setPrefix; rw [if_pos ob]; rfl
      · intro ob no5 idd
        obtain ⟨g1, s1, s2⟩ := turn (h := h1) (g := h1) (n := n) (u := h1.nd n) ⟨rfl, fun _ _ => rfl⟩ (newPre ns name) ns (newLoc ns name) name (by rw [fn.2.2.2.1]; exact ob)
        generalize hh2 : setName n name (setName n name (g1.upd n fun x => { x with loc := some (newLoc ns name), ns := ns })) = h2 at s2
        have q := s2.1.f
        have T2 : ∀ x, (h2.nd x).ty = (h1.nd x).ty ∧ (h2.nd x).doc = (h1.nd x).doc ∧ (h2.nd x).data = (h1.nd x).data := fun x => by
          by_cases x1 : x = n
          · subst x1; exact ⟨q.1, q.2.2.2.2.2.2.1, q.2.2.1⟩
          · have := (s2.2 x x1).f; exact ⟨this.1, this.2.2.2.2.2.2.1, this.2.2.1⟩
        have O2 : ∀ x, x ≠ n → keyOf h2 x = keyOf h1 x := fun x x1 => by have := (s2.2 x x1).f; exact keyOf_eq this.1 this.2.2.2.2.2.1 this.2.1 this.2.2.2.1
        have W2 : Has h2 e (l.erase n) := W.same (fun x => ⟨(T2 x).1, (T2 x).2.1⟩)
          (fun x hx => by
            have x1 : x ≠ n := by rcases hx with hx | hx; rw [hx]; exact Ne.symm ne; exact fun h => nn (h ▸ hx)
            have f := (s2.2 x x1).f
            exact ⟨f.2.1, O2 x x1, f.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.2.2⟩)
          (fun a ha hi => by
            have x1 : a ≠ n := fun h => nn (h ▸ ha)
            have f := (s2.2 a x1).f
            rw [f.2.2.2.2.2.2.2.2.2.1] at hi; rw [f.2.2.2.2.2.2.1]; exact W.idDoc a ha hi)
        have t2 : (h2.nd n).ty = 2 := q.1.trans (fn.1.trans t)
        have k2 : (h2.nd n).kids = [] := q.2.2.2.2.2.2.2.1.trans fn.2.2.2.2.2.2.2.1
        have i2 : (h2.nd n).isId = false := q.2.2.2.2.2.2.2.2.2.1.trans fn.2.2.2.2.2.2.2.2.2.1
        have o2 : (h2.nd n).owner = some e := q.2.2.2.2.2.2.2.2.1.trans (fn.2.2.2.2.2.2.2.2.1.trans ho)
        have key2 : keyOf h2 n = (ns, newLoc ns name) := by unfold keyOf localName; simp only [t2, q.2.2.2.2.2.1, q.2.2.2.1]; simp
        obtain ⟨h3, r, e3, W3, _, F3, _, B3⟩ := (setNodeLaw_proven h2 e n (l.erase n) W2 t2 (by rw [k2]; intro t ht; cases ht) (by rw [i2]; intro hh; cases hh)).2 (.inr o2)
        have b3 := (B3 nn ne (fun b hb hm => by have := (W2.attr b hb).2 n hm; rw [t2] at this; cases this)).f
        have oth : others h2 (l.erase n) n = l.filter fun b => b ≠ n ∧ (h.nd b).name ≠ name ∧ keyOf h b ≠ (ns, newLoc ns name) := by
          unfold others
          rw [nl.erase_eq_filter, List.filter_filter]
          apply List.filter_congr; intro b hb
          by_cases x1 : b = n
          · simp [x1]
          · have f := (s2.2 b x1).f
            rw [f.2.1, O2 b x1, K.name, K.key, key2, show (h2.nd n).name = name from q.2.1]
            simp [x1]
        rw [oth] at W3
        have dat : ∀ x, (h3.nd x).data = (h.nd x).data ∧ (x ≠ n → (h3.nd x).name = (h.nd x).name ∧ keyOf h3 x = keyOf h x) := fun x =>
          ⟨by rw [(F3 x).2.2.1, (T2 x).2.2, K.data], fun x1 => by rw [(F3 x).1, (F3 x).2.1, O2 x x1, (s2.2 x x1).f.2.1, K.name, K.key]; exact ⟨rfl, rfl⟩⟩
        have fin : renameNode fuel d n ns name h = if (h.nd n).isId = true then bnd (setIdAttributeNode fuel e (some n) h3) fun _ h => (.ok n, h) else (.ok n, h3) := by
          unfold renameNode; rw [if_neg (not_not_intro hd), if_neg (base (.inr t))]; simp only [pe]
          rw [if_pos t]; simp only [ho, e1, bnd_ok, s1, hh2, e3]
        have r1 : (h3.nd n).name = name := b3.2.1.trans q.2.1
        have r2 : (h3.nd n).ns = ns := b3.2.2.2.1.trans q.2.2.2.1
        have r3 : (h3.nd n).pre = newPre ns name := b3.2.2.2.2.1.trans q.2.2.2.2.1
        have r4 : (h3.nd n).loc = some (newLoc ns name) := b3.2.2.2.2.2.1.trans q.2.2.2.2.2.1
        have r5 : (h3.nd n).isId = false := b3.2.2.2.2.2.2.2.2.2.1.trans i2
        have r6 : (h3.nd n).kids = [] := b3.2.2.2.2.2.2.2.1.trans k2
        have r7 : (h3.nd n).doc = (h.nd e).doc := b3.2.2.2.2.2.2.1.trans (q.2.2.2.2.2.2.1.trans fn.2.2.2.2.2.2.1)
        have r8 : (h3.nd n).owner = some e := b3.2.2.2.2.2.2.2.2.1
        have r9 : (h3.nd n).ty = 2 := b3.1.trans t2
        cases hi : (h.nd n).isId with
        | false =>
          refine ⟨h3, by rw [fin, hi]; rfl, W3, dat, r1, r2, r3, r4, r5, r6⟩
        | true =>
          have ty3 : ∀ x, (h3.nd x).ty = (h.nd x).ty := fun x => by rw [(F3 x).2.2.2.2.1, (T2 x).1, K.ty]
          cases hde : (h.nd e).doc with
          | none => exact absurd hde (idd hi)
          | some d' =>
            have de : (h3.nd e).doc = some d' := by
              rw [(F3 e).2.2.2.2.2 rfl, (T2 e).2.1, L.elem.f.2.2.2.2.2.2.1]; exact hde
            have td : (h3.nd d').ty = 9 := W3.docs e d' de
            obtain ⟨g, x1, x2, x3⟩ := ((idLaw_proven h3 fuel e W3.ty (fun x => by rw [ty3]; exact no5 x)).2.2.2.1 n r8 r5 r9).1 d' de td
            have dn : d' ≠ n := by rintro rfl; rw [r9] at td; cases td
            have de' : d' ≠ e := by rintro rfl; rw [W3.ty] at td; cases td
            have same : ∀ x, (g.nd x).ty = (h3.nd x).ty ∧ (g.nd x).doc = (h3.nd x).doc ∧ (g.nd x).name = (h3.nd x).name ∧ keyOf g x = keyOf h3 x ∧ (g.nd x).owner = (h3.nd x).owner ∧ (g.nd x).kids = (h3.nd x).kids ∧ (g.nd x).attrs = (h3.nd x).attrs ∧ (g.nd x).attrsNS = (h3.nd x).attrsNS ∧ (g.nd x).data = (h3.nd x).data ∧ (x ≠ n → (g.nd x).isId = (h3.nd x).isId) := fun x => by
              have := x3 x
              by_cases y1 : x = n
              · subst y1; rw [if_pos rfl] at this; refine ⟨by rw [this], by rw [this], by rw [this], keyOf_eq (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this]), by rw [this], by rw [this], by rw [this], by rw [this], by rw [this], fun h => absurd rfl h⟩
              · by_cases y2 : x = e
                · subst y2; rw [if_neg y1, if_pos rfl] at this; refine ⟨by rw [this], by rw [this], by rw [this], keyOf_eq (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this]), by rw [this], by rw [this], by rw [this], by rw [this], by rw [this], fun _ => by rw [this]⟩
                · by_cases y3 : x = d'
                  · subst y3; rw [if_neg y1, if_neg y2, if_pos rfl] at this; refine ⟨by rw [this], by rw [this], by rw [this], keyOf_eq (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this]), by rw [this], by rw [this], by rw [this], by rw [this], by rw [this], fun _ => by rw [this]⟩
                  · rw [if_neg y1, if_neg y2, if_neg y3] at this; refine ⟨by rw [this], by rw [this], by rw [this], keyOf_eq (by rw [this]) (by rw [this]) (by rw [this]) (by rw [this]), by rw [this], by rw [this], by rw [this], by rw [this], by rw [this], fun _ => by rw [this]⟩
            have gn : g.nd n = { h3.nd n with isId := true } := by rw [x3, if_pos rfl]
            refine ⟨g, by rw [fin, hi, if_pos rfl, x1]; rfl, W3.same (fun x => ⟨(same x).1, (same x).2.1⟩) (fun x _ => ⟨(same x).2.2.1, (same x).2.2.2.1, (same x).2.2.2.2.1, (same x).2.2.2.2.2.1, (same x).2.2.2.2.2.2.1, (same x).2.2.2.2.2.2.2.1⟩) (fun a ha hia => ?_),
              fun x => ⟨(same x).2.2.2.2.2.2.2.2.1.trans (dat x).1, fun hx => ⟨(same x).2.2.1.trans ((dat x).2 hx).1, (same x).2.2.2.1.trans ((dat x).2 hx).2⟩⟩, by rw [gn]; exact r1, by rw [gn]; exact r2, by rw [gn]; exact r3, by rw [gn]; exact r4, by rw [gn], by rw [gn]; exact r6⟩
            rw [(same a).2.1]
            by_cases y1 : a = n
            · rw [y1, r7, hde]; simp
            · rw [(same a).2.2.2.2.2.2.2.2.2 y1] at hia; exact W3.idDoc a ha hia

/-! ### createDocument -/
/-- Appending to a Document without parent that has no Element yet, or a node that is no Element -/
theorem app_doc {h : H} (G : Good h) {cc e : Nat} (hc : cc < h.top) (he : e < h.top) (ne : e ≠ cc) (tc : (h.nd cc).ty = 9) (pc : (h.nd cc).parent = none) (pe : (h.nd e).parent = none)
    (te : (h.nd e).ty ∈ childTypes 9) (t11 : (h.nd e).ty ≠ 11) (one : ¬ ((h.nd e).ty = 1 ∧ ∃ x ∈ (h.nd cc).kids, (h.nd x).ty = 1)) :
    ∃ g, appendChild 2 cc e h = (.ok e, g) ∧ Good g ∧ g.top = h.top ∧ (g.nd cc).kids = (h.nd cc).kids ++ [e] ∧ (∀ y, y ≠ cc → lk (g.nd y) = lk (h.nd y)) ∧ (∀ y, y ≠ cc → y ≠ e → y ∉ (h.nd cc).kids → norm (g.nd y) = norm (h.nd y)) ∧
      norm { g.nd cc with kids := [] } = norm { h.nd cc with kids := [] } := by
  have W : without h e cc = (h.nd cc).kids := by unfold without; simp [pe]
  obtain ⟨g, e1, P⟩ := ((appendLaw_proven h 1 cc e G.par t11).2.2 tc te).2 (by rw [W]; exact one)
  exact ⟨g, e1, placed_step G hc he ne (by rw [tc]; decide) pc pe P⟩
/-- What createDocument returns: the document d with the children l; `old` is what was there. -/
structure NewDoc (h g : H) (d : Nat) (dt : Option Nat) (l : List Nat) : Prop where
  good : Good g
  kids : (g.nd d).kids = l
  doc : (g.nd d).ty = 9 ∧ (g.nd d).name = cs "#document" ∧ (g.nd d).doctype = dt ∧ (g.nd d).parent = none ∧ (g.nd d).doc = none
  old : ∀ y < h.top, some y ≠ dt → norm (g.nd y) = norm (h.nd y)
/-- `impl.createDocument(ns, q, dt)`: a DocumentType that has a parent is refused, and nothing changes; so are an empty or missing name when one of the three arguments is given, the prefix xml with another namespace than its own, and any prefix without a namespace (here only a Document that nobody has is left). With three Nones the result is an empty Document. Else it is a new Document whose children are dt, if there is one, and a new Element with that name, namespace and prefix; both have it as ownerDocument, dt is its doctype, and the links are consistent. -/
def CreateDocLaw : Prop := ∀ (h : H) (ns q : Option T) (dt : Option Nat), Good h → (∀ t, dt = some t → t < h.top ∧ (h.nd t).ty = 10) →
  ((∃ t, dt = some t ∧ (h.nd t).parent ≠ none) → createDocument ns q dt h = (.error (err "WrongDocumentErr" "doctype object owned by another DOM tree"), h)) ∧
  (¬ (∃ t, dt = some t ∧ (h.nd t).parent ≠ none) →
    (ns = none → q = none → dt = none → ∃ g, createDocument ns q dt h = (.ok h.top, g) ∧ NewDoc h g h.top none []) ∧
    (¬ (ns = none ∧ q = none ∧ dt = none) →
      ((q = none ∨ q = some []) → (createDocument ns q dt h).1 = .error (err "InvalidCharacterErr" "Element with no name") ∧ ∀ y < h.top, (createDocument ns q dt h).2.nd y = h.nd y) ∧
      ∀ name, q = some name → name ≠ [] →
        ((nssplit name).1 = some (cs "xml") → ns ≠ some (cs "http://www.w3.org/XML/1998/namespace") → (createDocument ns q dt h).1 = .error (nsErr "illegal use of 'xml' prefix") ∧ ∀ y < h.top, (createDocument ns q dt h).2.nd y = h.nd y) ∧
        (¬ ((nssplit name).1 = some (cs "xml") ∧ ns ≠ some (cs "http://www.w3.org/XML/1998/namespace")) →
          (full (nssplit name).1 = true ∧ full ns = false → (createDocument ns q dt h).1 = .error (nsErr "illegal use of prefix without namespaces") ∧ ∀ y < h.top, (createDocument ns q dt h).2.nd y = h.nd y) ∧
          (¬ (full (nssplit name).1 = true ∧ full ns = false) → ∃ g, createDocument ns q dt h = (.ok h.top, g) ∧ NewDoc h g h.top dt (dt.toList ++ [h.top + 1]) ∧
            lk (g.nd (h.top + 1)) = lk { ty := 1, name := name, ns := ns, pre := (nssplit name).1, doc := some h.top } ∧ ∀ t, dt = some t → lk (g.nd t) = lk { h.nd t with doc := some h.top }))))
theorem createDocLaw_proven : CreateDocLaw := by
  intro h ns q dt G
  have tk : taken dt h = true ↔ ∃ t, dt = some t ∧ (h.nd t).parent ≠ none := by
    cases dt with
    | none => simp [taken]
    | some t => simp [taken, Option.isSome_iff_ne_none]
  intro hdt
  constructor
  · intro ht; unfold createDocument; simp only []; rw [if_pos (tk.2 ht)]
  intro ht
  have ht' := fun q => ht (tk.1 q)
  let h1 := (alloc { ty := 9, name := cs "#document" } h).2
  have n1 : ∀ y, y ≠ h.top → h1.nd y = h.nd y := fun y hy => if_neg hy
  have n0 : h1.nd h.top = { ty := 9, name := cs "#document" } := if_pos rfl
  have G1 : Good h1 := G.alloc _ rfl ⟨rfl, rfl, rfl⟩
  refine ⟨fun a b c => ?_, fun some_ => ⟨fun hq => ?_, fun name hq hn => ?_⟩⟩
  · subst a b c
    refine ⟨h1.upd h.top fun x => { x with doctype := none }, by unfold createDocument newDocument; simp [alloc, h1, taken, ownType], ?_⟩
    have e : ∀ x, (h1.upd h.top fun x => { x with doctype := none }).nd x = h1.nd x := fun x => by
      rw [upd_nd]; split
      · next hx => rw [hx, n0]
      · rfl
    exact ⟨G1.congr rfl fun x => by rw [e], by rw [e, n0], by rw [e, n0]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩, fun y hy _ => by rw [e, n1 y (by omega)]⟩
  · have : q.getD [] = [] := by rcases hq with rfl | rfl <;> rfl
    have E : createDocument ns q dt h = (.error (err "InvalidCharacterErr" "Element with no name"), h1) := by
      unfold createDocument; simp only []; rw [if_neg ht']; simp only [newDocument, this, true_and]; rw [if_pos some_]; try rfl
    rw [E]; exact ⟨rfl, fun y hy => n1 y (by omega)⟩
  · subst hq
    have gn : ¬ ((some name).getD [] = [] ∧ ¬ (ns = none ∧ some name = none ∧ dt = none)) := fun q => hn q.1
    refine ⟨fun x1 x2 => ?_, fun nx => ⟨fun fx => ?_, fun nf => ?_⟩⟩
    · have E : createDocument ns (some name) dt h = (.error (nsErr "illegal use of 'xml' prefix"), h1) := by
        unfold createDocument; simp only []; rw [if_neg ht']; simp only [newDocument]; rw [if_neg gn, if_pos some_]
        simp only [Option.getD_some]; rw [if_pos ⟨x1, x2⟩]; rfl
      rw [E]; exact ⟨rfl, fun y hy => n1 y (by omega)⟩
    · have E : createDocument ns (some name) dt h = (.error (nsErr "illegal use of prefix without namespaces"), h1) := by
        unfold createDocument; simp only []; rw [if_neg ht']; simp only [newDocument]; rw [if_neg gn, if_pos some_]
        simp only [Option.getD_some]; rw [if_neg nx, if_pos fx]; rfl
      rw [E]; exact ⟨rfl, fun y hy => n1 y (by omega)⟩
    · let u : Nd := { ty := 1, name := name, ns := ns, pre := (nssplit name).1, doc := some h.top }
      let h2 := (alloc u h1).2
      have m1 : ∀ y, y ≠ h.top + 1 → h2.nd y = h1.nd y := fun y hy => if_neg hy
      have m0 : h2.nd (h.top + 1) = u := if_pos rfl
      have G2 : Good h2 := G1.alloc _ rfl ⟨rfl, rfl, rfl⟩
      have t2 : h2.top = h.top + 2 := rfl
      have a1 : createElementNS h.top ns name h1 = (h.top + 1, h2) := by
        unfold createElementNS newElement withDoc alloc H.upd; simp only [h2, u, alloc, h1, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top + 1 <;> simp [e]
      have dd : h2.nd h.top = { ty := 9, name := cs "#document" } := by rw [m1 _ (by omega), n0]
      have E : ∀ X, bnd (addType h.top dt h2) (fun _ h' => bnd (appendChild 2 h.top (h.top + 1) h') fun _ h => ((.ok (), h) : R Unit)) = (.ok (), X) →
          createDocument ns (some name) dt h = (.ok h.top, (ownType h.top dt X).upd h.top fun x => { x with doctype := dt }) := fun X hX => by
        unfold createDocument; simp only []; rw [if_neg ht']; simp only [newDocument]; rw [if_neg gn, if_pos some_]
        simp only [Option.getD_some]; rw [if_neg nx, if_neg nf]
        have a1' : createElementNS (alloc { ty := 9, name := cs "#document" } h).1 ns name (alloc { ty := 9, name := cs "#document" } h).2 = (h.top + 1, h2) := a1
        rw [a1']
        have hX' : bnd (addType (alloc { ty := 9, name := cs "#document" } h).1 dt h2) (fun _ h' => bnd (appendChild 2 (alloc { ty := 9, name := cs "#document" } h).1 (h.top + 1) h') fun _ h => ((.ok (), h) : R Unit)) = (.ok (), X) := hX
        simp only []
        rw [hX']; rfl
      cases dt with
      | none =>
        obtain ⟨g, e1, G3, t3, k3, l3, o3, c3⟩ := app_doc G2 (cc := h.top) (e := h.top + 1) (by omega) (by omega) (by omega) (by rw [dd]) (by rw [dd]) (by rw [m0]) (by rw [m0]; exact (by decide : 1 ∈ childTypes 9)) (by rw [m0]; exact (by decide : (1 : Nat) ≠ 11)) (by rw [dd]; simp)
        rw [dd] at k3 c3 o3
        have fd : (g.nd h.top).ty = 9 ∧ (g.nd h.top).name = cs "#document" ∧ (g.nd h.top).doctype = none ∧ (g.nd h.top).parent = none ∧ (g.nd h.top).doc = none :=
          ⟨by have q := congrArg Nd.ty c3; exact q, by have q := congrArg Nd.name c3; exact q, by have q := congrArg Nd.doctype c3; exact q, by have q := congrArg Nd.parent c3; exact q, by have q := congrArg Nd.doc c3; exact q⟩
        have U : ∀ x, (g.upd h.top fun x => { x with doctype := none }).nd x = g.nd x := fun x => by
          rw [upd_nd]; split
          · next hx => rw [hx]; have := fd.2.2.1; cases hh : g.nd h.top; rw [hh] at this; simp only at this; rw [this]
          · rfl
        refine ⟨g.upd h.top fun x => { x with doctype := none }, E g (by simp only [addType, bnd_ok, e1]), ⟨G3.congr rfl fun x => by rw [U], by rw [U, k3]; rfl, by rw [U]; exact fd, fun y hy _ => by
          rw [U, o3 y (by omega) (by omega) (by simp), m1 y (by omega), n1 y (by omega)]⟩, by rw [U, l3 _ (by omega), m0], fun t ht => by cases ht⟩
      | some t =>
        obtain ⟨tt, t10⟩ := hdt t rfl
        have pt : (h.nd t).parent = none := by
          cases hp : (h.nd t).parent with
          | none => rfl
          | some p => exact absurd ⟨t, rfl, by rw [hp]; simp⟩ ht
        have ot : h2.nd t = h.nd t := by rw [m1 t (by omega), n1 t (by omega)]
        obtain ⟨g, e1, G3, t3, k3, l3, o3, c3⟩ := app_doc G2 (cc := h.top) (e := t) (by omega) (by omega) (by omega) (by rw [dd]) (by rw [dd]) (by rw [ot]; exact pt) (by rw [ot, t10]; decide) (by rw [ot, t10]; decide) (by rw [ot, t10]; simp)
        rw [dd] at k3 c3 o3
        have f1 : lk (g.nd (h.top + 1)) = lk u := by rw [l3 _ (by omega), m0]
        have f1' := norm5 (o3 (h.top + 1) (by omega) (by omega) (by simp)); rw [m0] at f1'
        have d9 : (g.nd h.top).ty = 9 := by have q := congrArg Nd.ty c3; exact q
        have dp : (g.nd h.top).parent = none := by have q := congrArg Nd.parent c3; exact q
        have k3' : (g.nd h.top).kids = [t] := k3
        have tt3 : (g.nd t).ty = 10 := (lk_f (l3 t (by omega))).1.trans (by rw [ot]; exact t10)
        obtain ⟨g', e2, G4, t4, k4, l4, o4, c4⟩ := app_doc G3 (cc := h.top) (e := h.top + 1) (by omega) (by omega) (by omega) d9 dp f1'.2.2.1 (by rw [f1'.1]; exact (by decide : 1 ∈ childTypes 9)) (by rw [f1'.1]; exact (by decide : (1 : Nat) ≠ 11)) (by rw [k3']; simp [tt3])
        rw [k3'] at k4 o4
        have tp : (g'.nd t).parent = some h.top := G4.par.down h.top t (by have q := congrArg Nd.ty c4; exact fun hh => by rw [show (g'.nd h.top).ty = (g.nd h.top).ty from q, d9] at hh; cases hh) (by rw [k4]; simp)
        have fd : (g'.nd h.top).ty = 9 ∧ (g'.nd h.top).name = cs "#document" ∧ (g'.nd h.top).parent = none ∧ (g'.nd h.top).doc = none :=
          ⟨by have q := congrArg Nd.ty (c4.trans c3); exact q, by have q := congrArg Nd.name (c4.trans c3); exact q, by have q := congrArg Nd.parent (c4.trans c3); exact q, by have q := congrArg Nd.doc (c4.trans c3); exact q⟩
        have th : t ≠ h.top := by omega
        have U : ∀ x, ((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x =
            if x = h.top then { g'.nd h.top with doctype := some t } else if x = t then { g'.nd t with doc := some h.top } else g'.nd x := fun x => by
          simp only [upd_nd]
          by_cases x1 : x = h.top
          · subst x1; rw [if_pos rfl, if_pos rfl, if_neg (Ne.symm th)]
          · rw [if_neg x1, if_neg x1]
            by_cases x2 : x = t
            · subst x2; rw [if_pos rfl, if_pos rfl, ← tp]
            · rw [if_neg x2, if_neg x2]
        have five : ∀ x, (((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x).ty = (g'.nd x).ty ∧ (((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x).kids = (g'.nd x).kids ∧
            (((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x).parent = (g'.nd x).parent ∧ (((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x).prev = (g'.nd x).prev ∧
            (((g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }).nd x).next = (g'.nd x).next := fun x => by
          rw [U]; split
          · next hx => rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · split
            · next hx => rw [hx]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨(g'.upd t fun x => { x with doc := some h.top, parent := some h.top }).upd h.top fun x => { x with doctype := some t }, E g' (by simp only [addType, bnd_ok, e1, e2]), ⟨G4.ext (Nat.le_refl _) (fun x _ => five x) (fun x hx => ?_), by rw [U, if_pos rfl]; exact k4, by rw [U, if_pos rfl]; exact ⟨fd.1, fd.2.1, rfl, fd.2.2.1, fd.2.2.2⟩, fun y hy yt => ?_⟩, ?_, fun t' ht' => ?_⟩
        · have f := five x; have a := G4.free x hx; have b := G4.links.free x a.1
          exact ⟨f.2.2.1.trans a.1, f.2.2.2.1.trans b.1, f.2.2.2.2.trans b.2, .inl (f.2.1.trans a.2)⟩
        · have y1 : y ≠ t := fun h => yt (h ▸ rfl)
          rw [U, if_neg (by omega), if_neg y1, o4 y (by omega) (by omega) (by simp [y1]), o3 y (by omega) y1 (by simp), m1 y (by omega), n1 y (by omega)]
        · rw [U, if_neg (by omega), if_neg (by omega), l4 _ (by omega), f1]
        · cases ht'
          rw [U, if_neg th, if_pos rfl]
          have a := (l4 t th).trans (l3 t th); rw [ot] at a
          have q := congrArg (fun u : Nd => lk { u with doc := some h.top }) a; exact q

/-! ### Two renamed attributes -/
/-- When renameNode gives a new name to an attribute, the attributes with other names stay. -/
def RenameKeeps : Prop := ∀ (h g : H) (n d a b e : Nat) (name : T), Has h e [a, b] → (h.nd a).name ≠ name → renameNode n d b none name h = (.ok b, g) → (attrsOf g e).length = 2
/-- `<r x="1" b="2"/>` in the document 0, whose attribute x was a before renameNode -/
def renamed : H := heap [{ ty := 9, name := cs "#document" }, { ty := 1, name := cs "r", doc := some 0, attrs := some [(cs "x", 2), (cs "b", 3)], attrsNS := some [((none, none), 2), ((none, some (cs "b")), 3)] },
  { ty := 2, name := cs "x", loc := some none, data := cs "1", owner := some 1, doc := some 0 }, { ty := 2, name := cs "b", data := cs "2", owner := some 1, doc := some 0 }]
theorem renamed_has : Has renamed 1 [2, 3] := by
  refine ⟨rfl, .inl ⟨rfl, rfl⟩, by decide, by decide, by decide, by decide, by decide, fun n d hd => ?_⟩
  match n, hd with
  | 0, hd => cases hd
  | 1, hd => cases hd; rfl
  | 2, hd => cases hd; rfl
  | 3, hd => cases hd; rfl
  | n + 4, hd => exact absurd hd (by simp [renamed, heap])
theorem renameKeeps_refuted : ¬ RenameKeeps := by
  intro H
  have := H renamed (renameNode 1 0 3 none (cs "y") renamed).2 1 0 2 3 1 (cs "y") renamed_has (by decide) rfl
  revert this; decide
end PyLean.TextLibs.Dom
