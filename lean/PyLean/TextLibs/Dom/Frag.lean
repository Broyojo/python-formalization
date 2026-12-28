import PyLean.TextLibs.Dom.TreeEntry

/-! Fragments: the children of a DocumentFragment go one by one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The children `ok` of f now stand in p between a and b, in their order, and f has `rest` left. -/
structure Poured (h h' : H) (f p : Nat) (a ok rest b : List Nat) : Prop where
  lists : ∀ q, (h'.nd q).kids = if q = p then a ++ ok ++ b else if q = f then rest else (h.nd q).kids
  parent : ∀ x, (h'.nd x).parent = if x ∈ ok then some p else (h.nd x).parent
  par : Par h'
  links : Links h → Links h'
  rest : Rest h h'
/-- The children of f up to the first that p does not take -/
def fits (h : H) (f p : Nat) : List Nat := (h.nd f).kids.takeWhile fun c => (h.nd c).ty ∈ childTypes (h.nd p).ty
def left (h : H) (f p : Nat) : List Nat := (h.nd f).kids.dropWhile fun c => (h.nd c).ty ∈ childTypes (h.nd p).ty
/-- What a loop over the children of f gives: the exception of the first child that p does not take, if there is one -/
def Pours (h : H) (f p : Nat) (a b : List Nat) (v : α) (r : R α) : Prop := ∃ h', Poured h h' f p a (fits h f p) (left h f p) b ∧
  r = (match left h f p with | [] => .ok v | c :: _ => .error (cannot h' c p), h')

/-- `p.insertBefore(f, r)` and `p.appendChild(f)` for a DocumentFragment f. p is an Element, another DocumentFragment or, with a reference node, a Document. -/
def FragmentLaw : Prop := ∀ (h : H) (n p f : Nat), Par h → (h.nd f).ty = 11 → (∀ c ∈ (h.nd f).kids, (h.nd c).ty ∈ childTypes 11) → p ≠ f →
  (∀ r a b, (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 ∨ (h.nd p).ty = 9 → (h.nd p).kids = a ++ r :: b → r ∉ a → Pours h f p a (r :: b) f (insertBefore (n + 2) p f (some r) h)) ∧
  ((h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → Pours h f p (h.nd p).kids [] f (insertBefore (n + 3) p f none h) ∧ Pours h f p (h.nd p).kids [] f (appendChild (n + 2) p f h))

/-! ### Proof -/
theorem rest_cannot {h h' : H} (r : Rest h h') (c p : Nat) : cannot h' c p = cannot h c p := by unfold cannot rep; simp only [r.ty, r.name, r.data]
theorem Poured.nil {h : H} (w : Par h) (f p : Nat) (a b l : List Nat) (hp : (h.nd p).kids = a ++ b) (hf : (h.nd f).kids = l) (hpf : p ≠ f) : Poured h h f p a [] l b := by
  refine ⟨fun q => ?_, fun x => by simp, w, id, .refl h⟩
  by_cases h1 : q = p
  · simp [h1, hp]
  · by_cases h2 : q = f
    · subst h2; simp [h1, hf]
    · simp [h1, h2]
theorem pour (g : Nat → H → R Nat) (f p : Nat) (b : List Nat) (hpf : p ≠ f)
    (T : Nat)
    (hg1 : ∀ h c, Par h → (h.nd c).ty ∈ childTypes 11 → (h.nd p).ty = T → (h.nd c).ty ∉ childTypes (h.nd p).ty → g c h = (.error (cannot h c p), h))
    (hg2 : ∀ h c a, Par h → (h.nd c).ty ∈ childTypes 11 → (h.nd p).ty = T → (h.nd c).ty ∈ childTypes (h.nd p).ty → (h.nd c).parent = some f → (h.nd p).kids = a ++ b →
      ∃ h', g c h = (.ok c, h') ∧ Placed h h' p c a b) (hT : T ≠ 2)
    (l : List Nat) : ∀ (a : List Nat) (h : H), Par h → (h.nd f).ty = 11 → (h.nd f).kids = l → (∀ c ∈ l, (h.nd c).ty ∈ childTypes 11) → (h.nd p).ty = T → (h.nd p).kids = a ++ b →
      ∃ h', Poured h h' f p a (fits h f p) (left h f p) b ∧ eachKid g l h = (match left h f p with | [] => .ok () | c :: _ => .error (cannot h' c p), h') := by
  induction l with
  | nil =>
    intro a h w hf hk ht hp hkp
    have e1 : fits h f p = [] := by unfold fits; rw [hk]; rfl
    have e2 : left h f p = [] := by unfold left; rw [hk]; rfl
    rw [e1, e2]
    exact ⟨h, .nil w f p a b [] hkp hk hpf, rfl⟩
  | cons c r ih =>
    intro a h w hf hk ht hp hkp
    have hc := ht c (.head _)
    have pc : (h.nd c).parent = some f := w.down f c (by rw [hf]; decide) (by rw [hk]; exact .head _)
    by_cases ha : (h.nd c).ty ∈ childTypes (h.nd p).ty
    · obtain ⟨h1, e1, P⟩ := hg2 h c a w hc hp ha pc hkp
      have hf1 : (h1.nd f).kids = r := by
        rw [P.lists, if_neg (Ne.symm hpf)]; unfold without; rw [if_pos pc, hk]; simp
      obtain ⟨h2, Q, e2⟩ := ih (a ++ [c]) h1 P.par (by rw [P.rest.ty]; exact hf) hf1 (fun x hx => by rw [P.rest.ty]; exact ht x (.tail _ hx)) (by rw [P.rest.ty]; exact hp)
        (by rw [P.lists, if_pos rfl]; simp)
      have f1 : fits h f p = c :: fits h1 f p := by
        unfold fits; rw [hk, hf1]; simp only [P.rest.ty]; rw [List.takeWhile_cons_of_pos (by simpa using ha)]
      have f2 : left h f p = left h1 f p := by
        unfold left; rw [hk, hf1]; simp only [P.rest.ty]; rw [List.dropWhile_cons_of_pos (by simpa using ha)]
      refine ⟨h2, ?_, ?_⟩
      · rw [f1, f2]
        refine ⟨fun q => ?_, fun x => ?_, Q.par, fun l => Q.links (P.links l (fun ⟨q, e, e9, _⟩ => ?_) (by rw [hp]; exact hT)), P.rest.trans Q.rest⟩
        · rw [Q.lists]
          by_cases h1' : q = p
          · simp [h1']
          · by_cases h2' : q = f
            · simp [h1', h2']
            · simp only [if_neg h1', if_neg h2']; rw [P.lists, if_neg h1']; unfold without; rw [pc, if_neg (by simpa using Ne.symm h2')]
        · rw [Q.parent, P.parent]
          by_cases h1' : x ∈ fits h1 f p
          · simp [h1']
          · by_cases h2' : x = c <;> simp [h1', h2']
        · rw [pc] at e; cases e; rw [hf] at e9; cases e9
      · simp only [eachKid, e1, bnd_ok]; rw [e2, f2]
    · have f1 : fits h f p = [] := by unfold fits; rw [hk, List.takeWhile_cons_of_neg (by simpa using ha)]
      have f2 : left h f p = c :: r := by unfold left; rw [hk, List.dropWhile_cons_of_neg (by simpa using ha)]
      rw [f1, f2]
      refine ⟨h, .nil w f p a b _ hkp hk hpf, ?_⟩
      simp only [eachKid]; rw [hg1 h c w hc hp ha]; rfl
theorem pours_of {h : H} {f p : Nat} {a b : List Nat} {r : R Unit} (v : Nat)
    (hr : ∃ h', Poured h h' f p a (fits h f p) (left h f p) b ∧ r = (match left h f p with | [] => .ok () | c :: _ => .error (cannot h' c p), h')) :
    Pours h f p a b v (bnd r fun _ h => (.ok v, h)) := by
  obtain ⟨h', P, e⟩ := hr
  refine ⟨h', P, ?_⟩
  rw [e]
  cases left h f p <;> rfl
theorem not11 {t : Nat} (h : t ∈ childTypes 11) : t ≠ 11 := by rintro rfl; exact absurd h (by decide)
theorem without_other {h : H} {c f p : Nat} (e : (h.nd c).parent = some f) (hpf : p ≠ f) : without h c p = (h.nd p).kids := by
  unfold without; rw [e, if_neg (by simpa using Ne.symm hpf)]
theorem fragmentLaw_proven : FragmentLaw := by
  intro h n p f w hf hk hpf
  constructor
  · intro r a b hp e ha
    have hp' : ∀ h' : H, (h'.nd p).ty = (h.nd p).ty → (Parent h' p ∨ (h'.nd p).ty = 9) := fun h' e => by
      unfold Parent; rw [e]; rcases hp with h1 | h1 | h1 <;> simp [h1]
    have fc : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 ∧ (h.nd p).ty ≠ 2 := by rcases hp with e | e | e <;> rw [e] <;> decide
    rw [insertBefore, fc.1, if_neg (by simp), if_neg fc.2.1, if_pos hf]
    apply pours_of
    refine pour _ f p (r :: b) hpf (h.nd p).ty (fun h1 c w1 hc hp1 ht => ?_) (fun h1 c a w1 hc hp1 ht pc ek => ?_) fc.2.2 _ a h w hf rfl hk rfl e
    · exact (insertLaw_proven h1 n p c r w1 (hp' h1 hp1) (not11 hc)).1 ht
    · have nd := w1.nodup p (by rw [hp1]; exact fc.2.2)
      rw [ek] at nd
      have hr : r ∉ a := fun hm => (List.nodup_append.1 nd).2.2 r hm r (.head _) rfl
      exact ((insertLaw_proven h1 n p c r w1 (hp' h1 hp1) (not11 hc)).2 ht).2 a b (by rw [without_other pc hpf, ek]) hr
  · intro hp
    have hp' : ∀ h' : H, (h'.nd p).ty = (h.nd p).ty → Parent h' p := fun h' e => by
      unfold Parent; rw [e]; rcases hp with h1 | h1 <;> simp [h1]
    have fc : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 ∧ (h.nd p).ty ≠ 2 ∧ (h.nd p).ty ≠ 9 := by rcases hp with e | e <;> rw [e] <;> decide
    constructor
    · rw [insertBefore, fc.1, if_neg (by simp), if_neg fc.2.1, if_pos hf]
      apply pours_of
      refine pour _ f p [] hpf (h.nd p).ty (fun h1 c w1 hc hp1 ht => ?_) (fun h1 c a w1 hc hp1 ht pc ek => ?_) fc.2.2.1 _ _ h w hf rfl hk rfl (by simp)
      · exact ((appendLaw_proven h1 n p c w1 (not11 hc)).1 (.inl (hp' h1 hp1)) ht).2
      · obtain ⟨h2, e2, P⟩ := ((appendLaw_proven h1 n p c w1 (not11 hc)).2.1 (hp' h1 hp1) ht).2
        rw [without_other pc hpf, ek, List.append_nil] at P
        exact ⟨h2, e2, P⟩
    · rw [appendChild, fc.1, if_neg (by simp), if_neg fc.2.1, if_neg fc.2.2.2, if_pos hf]
      apply pours_of
      refine pour _ f p [] hpf (h.nd p).ty (fun h1 c w1 hc hp1 ht => ?_) (fun h1 c a w1 hc hp1 ht pc ek => ?_) fc.2.2.1 _ _ h w hf rfl hk rfl (by simp)
      · exact ((appendLaw_proven h1 n p c w1 (not11 hc)).1 (.inl (hp' h1 hp1)) ht).1
      · obtain ⟨h2, e2, P⟩ := ((appendLaw_proven h1 n p c w1 (not11 hc)).2.1 (hp' h1 hp1) ht).1
        rw [without_other pc hpf, ek, List.append_nil] at P
        exact ⟨h2, e2, P⟩

/-- `p.replaceChild(f, o)` for a DocumentFragment f and an Element or DocumentFragment p: o goes, and the children of f come where it was; the result is f, not o. -/
def FragReplaceLaw : Prop := ∀ (h : H) (n p f o : Nat), Par h → Links h → (h.nd f).ty = 11 → (∀ c ∈ (h.nd f).kids, (h.nd c).ty ∈ childTypes 11) → p ≠ f → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 →
  (o ∉ (h.nd p).kids → replaceChild (n + 3) p f o h = (.error ⟨"NotFoundErr", []⟩, h)) ∧
  (∀ a b, (h.nd p).kids = a ++ o :: b → ∃ h1, Gone h h1 o ∧ Links h1 ∧ fits h1 f p = fits h f p ∧ left h1 f p = left h f p ∧ Pours h1 f p a b (some f) (replaceChild (n + 3) p f o h))
theorem fragReplaceLaw_proven : FragReplaceLaw := by
  intro h n p f o w l hf hk hpf hp
  have fc : childless (h.nd p).ty = false ∧ (h.nd p).ty ≠ 6 ∧ (h.nd p).ty ≠ 2 ∧ (h.nd p).ty ≠ 9 := by rcases hp with e | e <;> rw [e] <;> decide
  have hP : Parent h p := by unfold Parent; rcases hp with h1 | h1 <;> simp [h1]
  have A : replaceChild (n + 3) p f o h = bnd (removeChild p o h) fun _ h1 => bnd (insertBefore (n + 3) p f (h.nd o).next h1) fun x h => (.ok (some x), h) := by
    unfold replaceChild; rw [fc.1, if_neg (by simp), if_neg fc.2.1, if_pos hf]
  rw [A]
  constructor
  · intro ho; rw [(removeLaw_proven h p o w).1 (.inl hP) ho]; rfl
  · intro a b e
    have mo : o ∈ (h.nd p).kids := by rw [e]; simp
    have po := w.down p o fc.2.2.1 mo
    obtain ⟨h1, e1, t, w1, l1, _⟩ := (removeLaw_proven h p o w).2 mo po
    have l1 := l1 fc.2.2.2 l
    have nd := w.nodup p fc.2.2.1
    rw [e] at nd
    have hoa : o ∉ a := fun hm => (List.nodup_append.1 nd).2.2 o hm o (.head _) rfl
    have nxt : (h.nd o).next = b.head? := (chain_mid (e ▸ l.chain p fc.2.2.1)).2
    have k1 : (h1.nd p).kids = a ++ b := by rw [t.kids]; unfold without; rw [if_pos po, e, List.erase_append_right _ hoa]; simp
    have kf : (h1.nd f).kids = (h.nd f).kids := by rw [t.kids]; exact without_other po (Ne.symm hpf)
    refine ⟨h1, ⟨t, w1, fun _ _ => l1⟩, l1, by unfold fits; simp only [kf, t.rest.ty], by unfold left; simp only [kf, t.rest.ty], ?_⟩
    rw [e1, bnd_ok, nxt]
    have F := fragmentLaw_proven h1 n p f w1 (by rw [t.rest.ty]; exact hf) (fun c hc => by rw [t.rest.ty]; exact hk c (kf ▸ hc)) hpf
    have fin : ∀ r, Pours h1 f p a b f r → Pours h1 f p a b (some f) (bnd r fun x h => (.ok (some x), h)) := by
      rintro r ⟨h2, P, e2⟩
      refine ⟨h2, P, ?_⟩
      rw [e2]; cases left h1 f p <;> rfl
    cases b with
    | nil =>
      have := (F.2 (by rw [t.rest.ty]; exact hp)).1
      rw [k1, List.append_nil] at this
      exact fin _ this
    | cons r b =>
      have nd2 : (a ++ r :: b).Nodup := nd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
      have hra : r ∉ a := fun hm => (List.nodup_append.1 nd2).2.2 r hm r (.head _) rfl
      exact fin _ (fragmentLaw_proven h1 (n + 1) p f w1 (by rw [t.rest.ty]; exact hf) (fun c hc => by rw [t.rest.ty]; exact hk c (kf ▸ hc)) hpf |>.1 r a b (by rw [t.rest.ty]; rcases hp with h | h <;> simp [h]) k1 hra)
end PyLean.TextLibs.Dom
