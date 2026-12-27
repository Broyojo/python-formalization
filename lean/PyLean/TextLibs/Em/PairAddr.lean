import PyLean.TextLibs.Em.PairRun

/-! What the parser reads from `name <local@domain>` and from `local@domain`: the methods from `getdomain` to `getaddrlist`. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- An atom: no special character, no white space. -/
def Atom (a : PStr) : Prop := a ≠ [] ∧ ∀ c ∈ a, c ∉ atomT ∧ UnicodeObj.isSpace c = false
/-- `a.b.c` -/
def dotted (l : List PStr) : PStr := joinT [46] l

/-- A phrase and its words: atoms and quoted strings with white space about them. -/
inductive Phrase : PStr → List PStr → Prop where
  | nil : Phrase [] []
  | ws (c : Nat) (t : PStr) (l : List PStr) : c ∈ cs " \t\r\n" → Phrase t l → Phrase (c :: t) l
  | word (w t : PStr) (l : List PStr) : w ≠ [] → (∀ c ∈ w, c ∉ phraseT) → Stops phraseT t → Phrase t l → Phrase (w ++ t) (w :: l)
  | quoted (q t : PStr) (l : List PStr) : 13 ∉ q → Phrase t l → Phrase (34 :: (escT2 q ++ 34 :: t)) (q :: l)

variable {F : Nat}
abbrev M (F n : Nat) : String → List V → JM Ps V V := methods F (adW F n)

theorem rest_fuel {s : Ps} (h : Ok F s) : 2 * (rest s).length + 2 ≤ F := by
  have := h.fuel
  have : (rest s).length ≤ s.field.length := by unfold rest; rw [List.length_drop]; omega
  omega

section
variable {n : Nat}
theorem m_atom {s : Ps} {w r : PStr} (h : Ok F s) (er : rest s = w ++ r) (hw : ∀ c ∈ w, c ∉ atomT) (st : Stops atomT r) :
    Runs (M F (n + 1) "getatom" []) s fun v s' => v = .str w ∧ To F s s' r := e_getatom (b := M F n) (.inr ⟨rfl, rfl⟩) h er hw st
theorem m_atomP {s : Ps} {w r : PStr} (h : Ok F s) (er : rest s = w ++ r) (hw : ∀ c ∈ w, c ∉ phraseT) (st : Stops phraseT r) :
    Runs (M F (n + 1) "getatom" [.str phraseT]) s fun v s' => v = .str w ∧ To F s s' r := e_getatom (b := M F n) (.inl rfl) h er hw st
theorem m_none {s : Ps} (h : Ok F s) (st : ∀ c t, rest s = c :: t → c ∉ blankT) :
    Runs (M F (n + 1) "gotonext" []) s fun v s' => v = .str [] ∧ To F s s' (rest s) := e_gotonext (b := M F n) 0 h (by simp) st
theorem m_skip {s : Ps} {w r : PStr} (h : Ok F s) (er : rest s = w ++ r) (hw : ∀ c ∈ w, c ∈ cs " \t\n\r") (st : ∀ c t, r = c :: t → c ∉ blankT) :
    Runs (M F (n + 1) "gotonext" []) s fun _ s' => To F s s' r := e_skip (b := M F n) h er hw st
theorem m_quote {s : Ps} {t r : PStr} (h : Ok F s) (er : rest s = 34 :: (escT2 t ++ 34 :: r)) (ht : 13 ∉ t) :
    Runs (M F (n + 2) "getquote" []) s fun v s' => v = .str t ∧ To F s s' r := e_getdelimited (b := M F n) h er ht
end

theorem self1_eq (b : String → List V → JM Ps V V) (name : String) : self1 (adAt b) me name = b name [] := rfl
theorem fws_phrase : ∀ y ∈ cs " \t\r\n", y ∈ phraseT := by decide
theorem lws_atom : ∀ y ∈ lwsT, y ∈ atomT := by decide
theorem plain_ne {c x : Nat} (h : c ∉ atomT) (hx : x ∈ atomT) : c ≠ x := fun e => h (e ▸ hx)
theorem plain_blank {c : Nat} (h : c ∉ atomT) : c ∉ blankT := fun x => by
  have : ∀ y ∈ blankT, y ∈ atomT := by decide
  exact h (this c x)
theorem dotted_cons (a a2 : PStr) (as : List PStr) : dotted (a :: a2 :: as) = a ++ 46 :: dotted (a2 :: as) := by
  show a ++ [46] ++ joinT [46] (a2 :: as) = _
  simp [dotted]
theorem dotted_len : ∀ l : List PStr, (∀ a ∈ l, Atom a) → l.length ≤ (dotted l).length
  | [], _ => Nat.le_refl _
  | [a], h => by
    have := List.length_pos_iff.2 (h a (by simp)).1
    show 1 ≤ a.length; omega
  | a :: a2 :: as, h => by
    have := dotted_len (a2 :: as) fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [dotted_cons, List.length_append, List.length_cons]
    have := List.length_pos_iff.2 (h a (by simp)).1
    simp only [List.length_cons] at *; omega

/-! ### `getdomain` -/

/-- The end, or a `>`. -/
def Ends (r : PStr) : Prop := r = [] ∨ ∃ t, r = 62 :: t
theorem Ends.stops {r : PStr} (h : Ends r) : Stops atomT r := fun c t e => by
  rcases h with rfl | ⟨t', rfl⟩
  · cases e
  · cases e; decide

section
variable {n : Nat}
/-- A pass of `getdomain` at an atom. -/
theorem dom_atom {s : Ps} {a r : PStr} {l : List PStr} (h : Ok F s) (er : rest s = a ++ r) (ha : Atom a) (st : Stops atomT r) :
    Runs (domainPass (adAt (M F (n + 1))) me (strs l)) s fun v s' => v = .inl (strs (l ++ [a])) ∧ To F s s' r := by
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil ha.1
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  have hs : ch s = c := rest_ch er
  have hc := (ha.2 c (by simp)).1
  have no : ∀ {x : Nat}, x ∈ atomT → ch s ≠ x := fun hx => hs ▸ plain_ne hc hx
  unfold domainPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
  refine Runs.test (p_attr _ s h m "LWS" lwsT rfl) (fun x => absurd rfl (no (lws_atom _ x))) fun _ => ?_
  refine Runs.test (p_is _ s h m "(" 40 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_is _ s h m "[" 91 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_is _ s h m "@" 64 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_attr _ s h m "atomends" atomT rfl) (fun x => absurd (hs ▸ x) hc) fun _ => ?_
  refine Runs.bind (m_atom h er (fun x hx => (ha.2 x hx).1) st) fun v s1 ⟨e, t⟩ => ?_
  exact Runs.pure ⟨by rw [e]; simp [strs], t⟩
theorem dom_dot {s : Ps} {r : PStr} {l : List PStr} (h : Ok F s) (er : rest s = 46 :: r) :
    Runs (domainPass (adAt (M F (n + 1))) me (strs l)) s fun v s' => v = .inl (strs (l ++ [[46]])) ∧ To F s s' r := by
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  have hs : ch s = 46 := rest_ch er
  unfold domainPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
  refine Runs.test (p_attr _ s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "[" 91 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun _ => ?_) fun x => absurd hs x
  exact e_adv h er fun s1 t => Runs.pure ⟨by simp [strs, cs]; rfl, t⟩
theorem dom_end {s : Ps} {l : List PStr} (h : Ok F s) (er : Ends (rest s)) :
    Runs (domainPass (adAt (M F (n + 1))) me (strs l)) s fun v s' => v = .inr (some (strs l)) ∧ To F s s' (rest s) := by
  unfold domainPass
  refine Runs.test (p_lt _ s) (fun m => ?_) fun _ => Runs.pure ⟨rfl, To.refl h⟩
  have hs : ch s = 62 := by
    rcases er with e | ⟨t, e⟩
    · exact absurd e ((rest_more h).1 m)
    · exact rest_ch e
  refine Runs.test (p_attr _ s h m "LWS" lwsT rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "[" 91 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "@" 64 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  exact Runs.test (p_attr _ s h m "atomends" atomT rfl) (fun _ => Runs.pure ⟨rfl, To.refl h⟩) fun x => absurd (by rw [hs]; decide) x

theorem dom_loop : ∀ (as : List PStr) (s : Ps) (r : PStr) (l : List PStr) (k : Nat), as ≠ [] → (∀ a ∈ as, Atom a) → Ok F s → rest s = dotted as ++ r → Ends r →
    2 * as.length < k → Runs (whileX (domainPass (adAt (M F (n + 1))) me) k (strs l)) s fun v s' => (∃ l', v = some (strs l') ∧ l'.flatten = l.flatten ++ dotted as) ∧ To F s s' r
  | [], _, _, _, _, h, _, _, _, _, _ => absurd rfl h
  | [a], s, r, l, k, _, ha, h, er, st, hk => by
    refine Runs.pass (by omega) ((dom_atom h er (ha a (by simp)) st.stops).bind' fun v s1 ⟨e, t1⟩ => ?_)
    subst e
    refine Runs.pass (by simp at hk; omega) ((dom_end t1.ok (t1.left ▸ st)).bind' fun v s2 ⟨e, t2⟩ => ?_)
    subst e
    exact ⟨⟨_, rfl, by simp [dotted, joinT]⟩, t1.trans (t1.left ▸ t2)⟩
  | a :: a2 :: as, s, r, l, k, _, ha, h, er, st, hk => by
    rw [dotted_cons, List.append_assoc] at er
    refine Runs.pass (by omega) ((dom_atom h er (ha a (by simp)) (fun c t e => by cases e; decide)).bind' fun v s1 ⟨e, t1⟩ => ?_)
    subst e
    refine Runs.pass (by simp at hk; omega) ((dom_dot t1.ok t1.left).bind' fun v s2 ⟨e, t2⟩ => ?_)
    subst e
    refine (dom_loop (a2 :: as) s2 r _ _ (by simp) (fun x hx => ha x (List.mem_cons_of_mem _ hx)) t2.ok t2.left st (by simp at hk ⊢; omega)).mono fun v s3 ⟨⟨l', e, f⟩, t3⟩ => ?_
    exact ⟨⟨l', e, by rw [f, dotted_cons]; simp⟩, (t1.trans t2).trans t3⟩

theorem m_domain {as : List PStr} {s : Ps} {r : PStr} (ne : as ≠ []) (ha : ∀ a ∈ as, Atom a) (h : Ok F s) (er : rest s = dotted as ++ r) (st : Ends r) :
    Runs (M F (n + 2) "getdomain" []) s fun v s' => v = .str (dotted as) ∧ To F s s' r := by
  have hf := rest_fuel h
  have hl := dotted_len as ha
  rw [er, List.length_append] at hf
  show Runs (getdomainP F (adAt (M F (n + 1))) me) s _
  unfold getdomainP
  refine (dom_loop as s r [] F ne ha h er st (by omega)).bind fun v s1 ⟨⟨l', e, f⟩, t⟩ => ?_
  subst e
  exact e_join l' ⟨by rw [f]; rfl, t⟩

/-! ### `getaddrspec` -/

theorem strip_atom {a : PStr} (h : Atom a) : Email.strip a ≠ [] := by
  have k : ∀ l : PStr, (∀ c ∈ l, UnicodeObj.isSpace c = false) → l.dropWhile UnicodeObj.isSpace = l := fun l hl => by
    cases l with
    | nil => rfl
    | cons c l => rw [List.dropWhile_cons, hl c (by simp)]; rfl
  have h1 := k a fun c hc => (h.2 c hc).2
  have h2 := k a.reverse fun c hc => (h.2 c (by simpa using hc)).2
  show ((a.dropWhile UnicodeObj.isSpace).reverse.dropWhile UnicodeObj.isSpace).reverse ≠ []
  rw [h1, h2]; simpa using h.1

theorem spec_atom {s : Ps} {a r : PStr} {l : List PStr} (h : Ok F s) (er : rest s = a ++ r) (ha : Atom a) (st : Stops atomT r) (nb : ∀ c t, r = c :: t → c ∉ blankT) :
    Runs (specPass (adAt (M F (n + 1))) me (strs l)) s fun v s' => v = .inl (strs (l ++ [a])) ∧ To F s s' r := by
  obtain ⟨c, w, rfl⟩ := List.exists_cons_of_ne_nil ha.1
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  have hs : ch s = c := rest_ch er
  have hc := (ha.2 c (by simp)).1
  have no : ∀ {x : Nat}, x ∈ atomT → ch s ≠ x := fun hx => hs ▸ plain_ne hc hx
  unfold specPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_is _ s h m "\"" 34 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
  refine Runs.test (p_attr _ s h m "atomends" atomT rfl) (fun x => absurd (hs ▸ x) hc) fun _ => ?_
  refine Runs.bind (m_atom h er (fun x hx => (ha.2 x hx).1) st) fun v s1 ⟨e, t⟩ => ?_
  refine Runs.bind (Q := fun v s' => v = strs (l ++ [c :: w]) ∧ To F s s' r) ?_ fun v s2 ⟨e, t⟩ => Runs.pure ⟨by rw [e], t⟩
  unfold specWs
  refine Runs.bind (m_none t.ok (t.left ▸ nb)) fun v2 s2 ⟨e2, t2⟩ => ?_
  subst e e2
  simp only [ite_true]
  refine Runs.step (a := false) (s' := s2) rfl ?_
  exact Runs.pure ⟨by simp [strs], t.trans (t.left ▸ t2)⟩

theorem drop_atom {s : Ps} {a : PStr} {l : List PStr} (ha : Atom a) : dropBlank (adAt (M F (n + 1))) (strs (l ++ [a])) s = (.ok (strs (l ++ [a])), s) := by
  have e : (strs (l ++ [a])).getLast? = some (.str a) := by simp [strs]
  unfold dropBlank
  rw [e]
  show ((adAt (M F (n + 1))).op (.meth "strip") [.str a] >>= _) s = _
  rw [bind_run]
  show ((if decide (Email.strip a ≠ []) = true then pure _ else pure _ : JM Ps V (List V)) s) = _
  rw [if_pos (by simpa using strip_atom ha)]; rfl

theorem spec_dot {s : Ps} {a r : PStr} {l : List PStr} (h : Ok F s) (er : rest s = 46 :: r) (ha : Atom a) (nb : ∀ c t, r = c :: t → c ∉ blankT) :
    Runs (specPass (adAt (M F (n + 1))) me (strs (l ++ [a]))) s fun v s' => v = .inl (strs (l ++ [a] ++ [[46]])) ∧ To F s s' r := by
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  have hs : ch s = 46 := rest_ch er
  unfold specPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun _ => ?_) fun x => absurd hs x
  refine Runs.step (drop_atom ha) (e_adv h er fun s1 t => ?_)
  refine Runs.bind (Q := fun v s' => v = strs (l ++ [a] ++ [[46]]) ∧ To F s s' r) ?_ fun v s2 ⟨e, t⟩ => Runs.pure ⟨by rw [e], t⟩
  unfold specWs
  refine Runs.bind (m_none t.ok (t.left ▸ nb)) fun v2 s2 ⟨e2, t2⟩ => ?_
  exact Runs.pure ⟨by simp [strs, cs]; rfl, t.trans (t.left ▸ t2)⟩
theorem spec_at {s : Ps} {a r : PStr} {l : List PStr} (h : Ok F s) (er : rest s = 64 :: r) (ha : Atom a) :
    Runs (specPass (adAt (M F (n + 1))) me (strs (l ++ [a]))) s fun v s' => v = .inr (strs (l ++ [a])) ∧ To F s s' (64 :: r) := by
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  have hs : ch s = 64 := rest_ch er
  unfold specPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
  refine Runs.test (p_is _ s h m "." 46 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_is _ s h m "\"" 34 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
  refine Runs.test (p_attr _ s h m "atomends" atomT rfl) (fun _ => ?_) fun x => absurd (by rw [hs]; decide) x
  exact Runs.step (drop_atom ha) (Runs.pure ⟨rfl, er ▸ To.refl h⟩)

theorem atom_blank {a r : PStr} (ha : Atom a) : ∀ c t, a ++ r = c :: t → c ∉ blankT := fun c t e => by
  obtain ⟨d, w, rfl⟩ := List.exists_cons_of_ne_nil ha.1
  cases e; exact plain_blank (ha.2 _ (by simp)).1
theorem dotted_blank {as : List PStr} {r : PStr} (ne : as ≠ []) (ha : ∀ a ∈ as, Atom a) : ∀ c t, dotted as ++ r = c :: t → c ∉ blankT := by
  match as, ne with
  | [a], _ => exact atom_blank (ha a (by simp))
  | a :: a2 :: as, _ => rw [dotted_cons, List.append_assoc]; exact atom_blank (ha a (by simp))

theorem spec_loop : ∀ (as : List PStr) (s : Ps) (r : PStr) (l : List PStr) (k : Nat), as ≠ [] → (∀ a ∈ as, Atom a) → Ok F s → rest s = dotted as ++ 64 :: r →
    2 * as.length < k → Runs (whileX (specPass (adAt (M F (n + 1))) me) k (strs l)) s fun v s' => (∃ l', v = strs l' ∧ l'.flatten = l.flatten ++ dotted as) ∧ To F s s' (64 :: r)
  | [], _, _, _, _, h, _, _, _, _ => absurd rfl h
  | [a], s, r, l, k, _, ha, h, er, hk => by
    refine Runs.pass (by omega) ((spec_atom h er (ha a (by simp)) (fun c t e => by cases e; decide) (fun c t e => by cases e; decide)).bind' fun v s1 ⟨e, t1⟩ => ?_)
    subst e
    refine Runs.pass (by simp at hk; omega) ((spec_at t1.ok t1.left (ha a (by simp))).bind' fun v s2 ⟨e, t2⟩ => ?_)
    subst e
    exact ⟨⟨_, rfl, by simp [dotted, joinT]⟩, t1.trans t2⟩
  | a :: a2 :: as, s, r, l, k, _, ha, h, er, hk => by
    rw [dotted_cons, List.append_assoc] at er
    have ha' : ∀ x ∈ a2 :: as, Atom x := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    refine Runs.pass (by omega) ((spec_atom h er (ha a (by simp)) (fun c t e => by cases e; decide) (fun c t e => by cases e; decide)).bind' fun v s1 ⟨e, t1⟩ => ?_)
    subst e
    refine Runs.pass (by simp at hk; omega) ((spec_dot t1.ok t1.left (ha a (by simp)) (dotted_blank (by simp) ha')).bind' fun v s2 ⟨e, t2⟩ => ?_)
    subst e
    refine (spec_loop (a2 :: as) s2 r _ _ (by simp) ha' t2.ok t2.left (by simp at hk ⊢; omega)).mono fun v s3 ⟨⟨l', e, f⟩, t3⟩ => ?_
    exact ⟨⟨l', e, by rw [f, dotted_cons]; simp⟩, (t1.trans t2).trans t3⟩

/-- `local@domain` before the end or a `>`. -/
theorem m_spec {as ds : List PStr} {s : Ps} {r : PStr} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a) (h : Ok F s)
    (er : rest s = dotted as ++ 64 :: (dotted ds ++ r)) (st : Ends r) :
    Runs (M F (n + 3) "getaddrspec" []) s fun v s' => v = .str (dotted as ++ 64 :: dotted ds) ∧ To F s s' r := by
  have hf := rest_fuel h
  have hl := dotted_len as ha
  rw [er, List.length_append] at hf
  show Runs (getaddrspecP F (adAt (M F (n + 2))) me) s _
  unfold getaddrspecP
  refine Runs.bind (m_none h (er ▸ dotted_blank na ha)) fun _ s1 ⟨_, t1⟩ => ?_
  refine (spec_loop as s1 _ [] F na ha t1.ok (t1.left.trans er) (by omega)).bind fun v s2 ⟨⟨l', e, f⟩, t2⟩ => ?_
  subst e
  have m : More s2 := (rest_more t2.ok).2 (by rw [t2.left]; simp)
  refine Runs.test (p_ge _ s2) (fun x => absurd x (by unfold More at m; omega)) fun _ => ?_
  refine Runs.step (p_cur _ s2 t2.ok m) ?_
  refine Runs.step (a := false) ((p_ne _ s2 _ _).trans (by rw [rest_ch t2.left]; rfl)) ?_
  simp only [Bool.false_eq_true, ite_false]
  refine e_adv t2.ok t2.left fun s3 t3 => ?_
  refine Runs.bind (m_none t3.ok (t3.left ▸ dotted_blank nd hd)) fun _ s4 ⟨_, t4⟩ => ?_
  refine Runs.bind (m_domain nd hd t4.ok (t4.left.trans t3.left) st) fun v s5 ⟨e, t5⟩ => ?_
  subst e
  have ne : dotted ds ≠ [] := fun e => by
    have := dotted_len ds hd; rw [e] at this
    exact nd (List.length_eq_zero_iff.1 (by simpa using this))
  refine Runs.test (P := dotted ds ≠ []) rfl (fun _ => ?_) fun x => absurd ne x
  refine Runs.step (m := joinE _ _) (a := .str (dotted as ++ [64])) (s' := s5) ?_ ?_
  · have := p_join (M F (n + 2)) s5 [] (l' ++ [[64]])
    rw [join_nil] at this
    refine Eq.trans ?_ (this.trans (by simp [f]))
    simp [strs, cs]; rfl
  · exact Runs.of (a := .str (dotted as ++ [64] ++ dotted ds)) rfl ⟨by simp, (((t1.trans t2).trans t3).trans t4).trans t5⟩

/-! ### `getrouteaddr` -/

/-- `<local@domain>` -/
theorem m_route {as ds : List PStr} {s : Ps} {r : PStr} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a) (h : Ok F s)
    (er : rest s = 60 :: (dotted as ++ 64 :: (dotted ds ++ 62 :: r))) :
    Runs (M F (n + 4) "getrouteaddr" []) s fun v s' => v = .str (dotted as ++ 64 :: dotted ds) ∧ To F s s' r := by
  have hf := rest_fuel h
  show Runs (getrouteaddrP F (adAt (M F (n + 3))) me) s _
  unfold getrouteaddrP
  have m : More s := (rest_more h).2 (by rw [er]; simp)
  refine Runs.step (p_cur _ s h m) ?_
  refine Runs.test (p_ne _ s _ _) (fun x => absurd (by rw [rest_ch er]; decide) x) fun _ => ?_
  refine e_adv h er fun s1 t1 => ?_
  refine Runs.bind (m_none t1.ok (t1.left ▸ dotted_blank na ha)) fun _ s2 ⟨_, t2⟩ => ?_
  have t2 := t1.trans (t1.left ▸ t2)
  refine Runs.bind (Q := fun v s' => v = some (.str (dotted as ++ 64 :: dotted ds)) ∧ To F s s' r) (Runs.pass (by omega) ?_) fun v s3 ⟨e, t⟩ => ?_
  · obtain ⟨a, as', rfl⟩ := List.exists_cons_of_ne_nil na
    obtain ⟨c, w, hw⟩ := List.exists_cons_of_ne_nil (ha a (by simp)).1
    have hc := ((ha a (by simp)).2 c (by simp [hw])).1
    have head : ∃ t, dotted (a :: as') = c :: t := by
      cases as' with
      | nil => exact ⟨w, hw⟩
      | cons a2 as' => exact ⟨w ++ 46 :: dotted (a2 :: as'), by rw [dotted_cons, hw]; rfl⟩
    obtain ⟨t, ht⟩ := head
    have hs : ch s2 = c := rest_ch (t := t ++ 64 :: (dotted ds ++ 62 :: r)) (t2.left.trans (by rw [ht]; rfl))
    have m2 : More s2 := (rest_more t2.ok).2 (by rw [t2.left]; simp)
    unfold routePass
    refine Runs.test (p_lt _ s2) (fun _ => ?_) fun x => absurd m2 x
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.test (p_is _ s2 t2.ok m2 ">" 62 rfl) (fun x => absurd (hs ▸ x) (plain_ne hc (by decide))) fun _ => ?_
    refine Runs.test (p_is _ s2 t2.ok m2 "@" 64 rfl) (fun x => absurd (hs ▸ x) (plain_ne hc (by decide))) fun _ => ?_
    refine Runs.test (p_is _ s2 t2.ok m2 ":" 58 rfl) (fun x => absurd (hs ▸ x) (plain_ne hc (by decide))) fun _ => ?_
    refine Runs.bind (m_spec na ha nd hd t2.ok t2.left (.inr ⟨r, rfl⟩)) fun v s3 ⟨e, t3⟩ => ?_
    exact e_adv t3.ok t3.left fun s4 t4 => Runs.pure ⟨by rw [e], (t2.trans t3).trans t4⟩
  · subst e; exact Runs.pure ⟨rfl, t⟩

/-! ### `getphraselist` -/

/-- A character at which a phrase ends. -/
def Halt (c : Nat) : Prop := c ∈ phraseT ∧ c ∉ cs " \t\r\n" ∧ c ≠ 34 ∧ c ≠ 40

theorem self_quote {s : Ps} {t r : PStr} (h : Ok F s) (er : rest s = 34 :: (escT2 t ++ 34 :: r)) (ht : 13 ∉ t) :
    Runs (self1 (adAt (M F (n + 2))) me "getquote") s fun v s' => v = .str t ∧ To F s s' r := by rw [self1_eq]; exact m_quote h er ht

theorem phrase_loop {T : PStr} {l : List PStr} (p : Phrase T l) : ∀ (s : Ps) (c : Nat) (r : PStr) (l0 : List PStr) (k : Nat), Ok F s → rest s = T ++ c :: r → Halt c → T.length < k →
    Runs (whileX (phrasePass (adAt (M F (n + 2))) me) k (strs l0)) s fun v s' => v = strs (l0 ++ l) ∧ To F s s' (c :: r) := by
  induction p with
  | nil =>
    intro s c r l0 k h er hc hk
    have er : rest s = c :: r := er
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr _ s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd (hs ▸ x) hc.2.1) fun _ => ?_
    refine Runs.test (p_is _ s h m "\"" 34 rfl) (fun x => absurd (hs ▸ x) hc.2.2.1) fun _ => ?_
    refine Runs.test (p_is _ s h m "(" 40 rfl) (fun x => absurd (hs ▸ x) hc.2.2.2) fun _ => ?_
    exact Runs.test (p_attr _ s h m "phraseends" phraseT rfl) (fun _ => Runs.pure ⟨by simp, er ▸ To.refl h⟩) fun x => absurd (hs ▸ hc.1) x
  | ws d t l hd p ih =>
    intro s c r l0 k h er hc hk
    have er : rest s = d :: (t ++ c :: r) := er
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr _ s h m "FWS" (cs " \t\r\n") rfl) (fun _ => ?_) fun x => absurd (rest_ch er ▸ hd) x
    exact e_adv h er fun s1 t1 => Runs.pure ((ih s1 c r l0 (k - 1) t1.ok t1.left hc (by simp at hk; omega)).mono fun v s2 ⟨a, t2⟩ => ⟨a, t1.trans t2⟩)
  | word w t l hw hp st p ih =>
    intro s c r l0 k h er hc hk
    rw [List.append_assoc] at er
    obtain ⟨d, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    have hd := hp d (by simp)
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    have hs : ch s = d := rest_ch er
    have no : ∀ {x : Nat}, x ∈ phraseT → ch s ≠ x := fun hx e => hd (hs ▸ e ▸ hx)
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr _ s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd rfl (no (fws_phrase _ x))) fun _ => ?_
    refine Runs.test (p_is _ s h m "\"" 34 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_is _ s h m "(" 40 rfl) (fun x => absurd x (no (by decide))) fun _ => ?_
    refine Runs.test (p_attr _ s h m "phraseends" phraseT rfl) (fun x => absurd (hs ▸ x) hd) fun _ => ?_
    refine Runs.step (m := (adAt (M F (n + 2))).getattr me "getatom") (a := .bound me "getatom") (s' := s) rfl ?_
    refine Runs.step (m := (adAt (M F (n + 2))).getattr me "phraseends") (a := .str phraseT) (s' := s) rfl ?_
    refine Runs.bind (m_atomP (n := n + 1) h er hp fun x y e => ?_) fun v s1 ⟨e, t1⟩ => Runs.pure ?_
    · cases t with
      | nil => cases e; exact hc.1
      | cons z t => cases e; exact st _ _ rfl
    · subst e
      show Runs (whileX _ (k - 1) (strs l0 ++ [V.str (d :: w')])) s1 _
      rw [show strs l0 ++ [V.str (d :: w')] = strs (l0 ++ [d :: w']) by simp [strs]]
      exact (ih s1 c r _ (k - 1) t1.ok t1.left hc (by simp at hk; omega)).mono fun v s2 ⟨a, t2⟩ => ⟨by rw [a]; simp, t1.trans t2⟩
  | quoted q t l hq p ih =>
    intro s c r l0 k h er hc hk
    have er : rest s = 34 :: (escT2 q ++ 34 :: (t ++ c :: r)) := by rw [er]; simp
    have m : More s := (rest_more h).2 (by rw [er]; simp)
    have hs := rest_ch er
    refine Runs.pass (by omega) ?_
    unfold phrasePass
    refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd m x
    refine Runs.test (p_attr _ s h m "FWS" (cs " \t\r\n") rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is _ s h m "\"" 34 rfl) (fun _ => ?_) fun x => absurd hs x
    refine Runs.bind (self_quote h er hq) fun v s1 ⟨e, t1⟩ => Runs.pure ?_
    subst e
    show Runs (whileX _ (k - 1) (strs l0 ++ [V.str q])) s1 _
    rw [show strs l0 ++ [V.str q] = strs (l0 ++ [q]) by simp [strs]]
    exact (ih s1 c r _ (k - 1) t1.ok t1.left hc (by simp at hk; omega)).mono fun v s2 ⟨a, t2⟩ => ⟨by rw [a]; simp, t1.trans t2⟩

theorem m_phrase {T : PStr} {l : List PStr} (p : Phrase T l) {s : Ps} {c : Nat} {r : PStr} (h : Ok F s) (er : rest s = T ++ c :: r) (hc : Halt c) :
    Runs (M F (n + 3) "getphraselist" []) s fun v s' => v = .list (.chain (strs l)) ∧ To F s s' (c :: r) := by
  have hf := rest_fuel h
  rw [er, List.length_append] at hf
  show Runs (getphraselistP F (adAt (M F (n + 2))) me) s _
  unfold getphraselistP
  exact (phrase_loop p s c r [] F h er hc (by omega)).bind fun v s1 ⟨e, t⟩ => Runs.pure ⟨by rw [e]; rfl, t⟩

/-- White space at the front of a phrase is not in its words. -/
theorem Phrase.front {T : PStr} {l : List PStr} (p : Phrase T l) : ∃ w T', T = w ++ T' ∧ (∀ c ∈ w, c ∈ cs " \t\n\r") ∧ Phrase T' l ∧ ∀ c t, T' = c :: t → c ∉ blankT := by
  induction p with
  | nil => exact ⟨[], [], rfl, by simp, .nil, fun _ _ e => by cases e⟩
  | ws c t l hc p ih =>
    obtain ⟨w, T', e, hw, p', st⟩ := ih
    refine ⟨c :: w, T', by rw [e]; rfl, fun x hx => ?_, p', st⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have : ∀ y ∈ cs " \t\r\n", y ∈ cs " \t\n\r" := by decide
      exact this _ hc
    · exact hw x hx
  | word w t l hw hp st p _ =>
    refine ⟨[], w ++ t, rfl, by simp, .word w t l hw hp st p, fun c u e x => ?_⟩
    obtain ⟨d, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    cases e
    have : ∀ y ∈ blankT, y ∈ phraseT := by decide
    exact hp c (by simp) (this c x)
  | quoted q t l hq p _ => exact ⟨[], _, rfl, by simp, .quoted q t l hq p, fun c u e => by cases e; decide⟩

/-! ### `getaddress` -/

/-- `self.commentlist` is empty. -/
def NoCom (s : Ps) : Prop := s.heap.getD s.cl [] = []
theorem To.com {s s' : Ps} {r : PStr} (t : To F s s' r) (h : NoCom s) : NoCom s' := by unfold NoCom; rw [t.cl, t.heap]; exact h

/-- What `getaddress` does after its list is read: nothing is left. -/
theorem addr_tail {s : Ps} {v : V} (h : Ok F s) (e : rest s = []) :
    Runs (do let _ ← (adAt (M F (n + 1))).op (.meth "gotonext") [me]
             if ← posCmp (adAt (M F (n + 1))) "<" me then
               if ← isCh (adAt (M F (n + 1))) me "," then do adv (adAt (M F (n + 1))) me; return v else return v
             else return v : JM Ps V V) s fun v' s' => v' = v ∧ To F s s' [] := by
  refine Runs.bind (m_none h (fun c t x => by rw [e] at x; cases x)) fun _ s1 ⟨_, t1⟩ => ?_
  rw [e] at t1
  exact Runs.test (p_lt _ s1) (fun m => absurd t1.left ((rest_more t1.ok).1 m)) fun _ => Runs.pure ⟨rfl, t1⟩

/-- The pair of a name and an address. -/
def pairV (name addr : PStr) : V := .tup (.chain [.str name, .str addr])

theorem set_com {s : Ps} (h : Ok F s) : ∃ s', (adAt (M F n)).setattr me "commentlist" (.list .nil) s = (.ok (), s') ∧ Ok F s' ∧ rest s' = rest s ∧ NoCom s' :=
  ⟨_, rfl, ⟨h.small, h.fuel, h.low⟩, rfl, by simp [NoCom, V.items]⟩

/-- `phrase <local@domain>` -/
theorem m_address {as ds l : List PStr} {T : PStr} {s : Ps} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a) (p : Phrase T l) (h : Ok F s)
    (er : rest s = T ++ 60 :: (dotted as ++ 64 :: (dotted ds ++ [62]))) :
    Runs (M F (n + 5) "getaddress" []) s fun v s' => v = .list (.chain [pairV (joinT [32] l) (dotted as ++ 64 :: dotted ds)]) ∧ Ok F s' ∧ rest s' = [] := by
  have hc : Halt 60 := by unfold Halt; decide
  show Runs (getaddressP F (adAt (M F (n + 4))) me) s _
  unfold getaddressP
  obtain ⟨s1, e1, h1, r1, c1⟩ := set_com (n := n + 4) h
  refine Runs.step e1 ?_
  obtain ⟨w, T', eT, hw, p', st⟩ := p.front
  refine Runs.bind (m_skip h1 (r1.trans (er.trans (by rw [eT, List.append_assoc]))) hw (fun c t e => ?_)) fun _ s2 t2 => ?_
  · cases T' with
    | nil => cases e; decide
    | cons d T' => cases e; exact st _ _ rfl
  refine Runs.step (m := (adAt (M F (n + 4))).getattr me "pos") (a := .int s2.pos) (s' := s2) rfl ?_
  refine Runs.step (m := (adAt (M F (n + 4))).getattr me "commentlist") (a := .it s2.cl) (s' := s2) rfl ?_
  refine Runs.bind (m_phrase p' t2.ok t2.left hc) fun v s3 ⟨e, t3⟩ => ?_
  subst e
  refine Runs.bind (m_none t3.ok (fun c t e => by rw [t3.left] at e; cases e; decide)) fun _ s4 ⟨_, t4⟩ => ?_
  rw [t3.left] at t4
  have m : More s4 := (rest_more t4.ok).2 (by rw [t4.left]; simp)
  have hs := rest_ch t4.left
  refine Runs.bind (Q := fun v s' => v = .list (.chain [pairV (joinT [32] l) (dotted as ++ 64 :: dotted ds)]) ∧ To F s4 s' []) ?_ fun v s5 ⟨e, t5⟩ => ?_
  · unfold addrBody
    refine Runs.test (p_ge _ s4) (fun x => absurd x (by unfold More at m; omega)) fun _ => ?_
    refine Runs.test (p_in _ s4 t4.ok m _) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is _ s4 t4.ok m ":" 58 rfl) (fun x => absurd (hs ▸ x) (by decide)) fun _ => ?_
    refine Runs.test (p_is _ s4 t4.ok m "<" 60 rfl) (fun _ => ?_) fun x => absurd hs x
    unfold routeAddr
    refine Runs.bind (m_route na ha nd hd t4.ok t4.left) fun v s5 ⟨e, t5⟩ => ?_
    subst e
    have c5 : NoCom s5 := t5.com (t4.com (t3.com (t2.com c1)))
    refine Runs.step (m := (adAt (M F (n + 4))).getattr me "commentlist") (a := .it s5.cl) (s' := s5) rfl ?_
    refine Runs.step (a := false) (s' := s5) (by show (Except.ok (decide (s5.heap.getD s5.cl [] ≠ [])), s5) = _; rw [c5]; rfl) ?_
    simp only [Bool.false_eq_true, ite_false]
    refine Runs.step (a := .str (joinT [32] l)) (s' := s5) (p_join _ s5 [32] l) (Runs.pure ⟨rfl, t5⟩)
  · subst e
    refine (addr_tail (n := n + 3) t5.ok t5.left).mono ?_
    exact fun v s6 ⟨e, t6⟩ => ⟨e, t6.ok, t6.left⟩

/-! ### `AddressList(text).addresslist` -/

theorem addresses_one {T : PStr} {v : V} {s : Ps} (hF : 4 ≤ F) (hT : T ≠ []) (h : Ok F s) (e : rest s = T)
    (one : Runs (M F n "getaddress" []) s fun v' s' => v' = .list (.chain [v]) ∧ Ok F s' ∧ rest s' = []) :
    Runs (getaddrlistP F (adAt (M F n)) me) s fun v' _ => v' = .list (.chain [v]) := by
  unfold getaddrlistP
  refine Runs.bind (Q := fun l _ => l = [v]) (Runs.pass (by omega) ?_) fun l s1 e => Runs.pure (by rw [e]; rfl)
  unfold listPass
  refine Runs.test (p_lt _ s) (fun _ => ?_) fun x => absurd ((rest_more h).2 (e ▸ hT)) x
  refine Runs.bind one fun v' s1 ⟨e1, h1, r1⟩ => ?_
  subst e1
  refine Runs.step (a := true) (s' := s1) rfl ?_
  simp only [ite_true]
  refine Runs.step (a := .it s1.heap.length) (s' := { s1 with heap := s1.heap ++ [[v]] }) rfl ?_
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 2 := ⟨F - 2, by omega⟩
  refine Runs.step (a := [v]) (s' := { s1 with heap := (s1.heap ++ [[v]]).set s1.heap.length [] }) ?_ (Runs.pure ?_)
  · rw [forX, bind_run]
    have a : (adAt (M (f + 2) n)).next (.it s1.heap.length) { s1 with heap := s1.heap ++ [[v]] } =
        (.ok (some v), { s1 with heap := (s1.heap ++ [[v]]).set s1.heap.length [] }) := by
      show (match (s1.heap ++ [[v]]).getD s1.heap.length [] with
        | [] => ((.ok none, _) : Out Ps V (Option V))
        | a :: l => (.ok (some a), _)) = _
      rw [show (s1.heap ++ [[v]]).getD s1.heap.length [] = [v] by simp]
    rw [a]
    dsimp only
    rw [bind_run, pure_run]
    dsimp only
    rw [forX, bind_run]
    have b : (adAt (M (f + 2) n)).next (.it s1.heap.length) { s1 with heap := (s1.heap ++ [[v]]).set s1.heap.length [] } =
        (.ok none, { s1 with heap := (s1.heap ++ [[v]]).set s1.heap.length [] }) := by
      show (match ((s1.heap ++ [[v]]).set s1.heap.length []).getD s1.heap.length [] with
        | [] => ((.ok none, _) : Out Ps V (Option V))
        | a :: l => (.ok (some a), _)) = _
      rw [show ((s1.heap ++ [[v]]).set s1.heap.length []).getD s1.heap.length [] = [] by simp]
    rw [b]; rfl
  · refine Runs.pass (by omega) ?_
    refine Runs.test (p_lt _ _) (fun m => ?_) fun _ => Runs.pure rfl
    exact absurd r1 ((rest_more h1).1 m)

/-- `local@domain` alone. -/
theorem m_bare {as ds : List PStr} {s : Ps} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a) (h : Ok F s)
    (er : rest s = dotted as ++ 64 :: dotted ds) :
    Runs (M F (n + 5) "getaddress" []) s fun v s' => v = .list (.chain [pairV [] (dotted as ++ 64 :: dotted ds)]) ∧ Ok F s' ∧ rest s' = [] := by
  have hc : Halt 64 := by unfold Halt; decide
  show Runs (getaddressP F (adAt (M F (n + 4))) me) s _
  unfold getaddressP
  obtain ⟨s1, e1, h1, r1, c1⟩ := set_com (n := n + 4) h
  refine Runs.step e1 ?_
  refine Runs.bind (m_none h1 (r1.trans er ▸ dotted_blank na ha)) fun _ s2 ⟨_, t2⟩ => ?_
  rw [r1, er] at t2
  refine Runs.step (m := (adAt (M F (n + 4))).getattr me "pos") (a := .int s2.pos) (s' := s2) rfl ?_
  refine Runs.step (m := (adAt (M F (n + 4))).getattr me "commentlist") (a := .it s2.cl) (s' := s2) rfl ?_
  have chars : ∀ as : List PStr, (∀ a ∈ as, Atom a) → ∀ c ∈ dotted as, c ∉ phraseT := by
    have sub : ∀ y ∈ phraseT, y ∈ atomT := by decide
    intro as
    induction as with
    | nil => intro _ c hc; cases hc
    | cons a as ih => cases as with
      | nil => exact fun ha c hc x => ((ha a (by simp)).2 c hc).1 (sub c x)
      | cons a2 as =>
        intro ha c hc
        rw [dotted_cons] at hc
        rcases List.mem_append.1 hc with hc | hc
        · exact fun x => ((ha a (by simp)).2 c hc).1 (sub c x)
        rcases List.mem_cons.1 hc with rfl | hc
        · decide
        · exact ih (fun x hx => ha x (List.mem_cons_of_mem _ hx)) c hc
  have ne : dotted as ≠ [] := fun e => by
    have := dotted_len as ha; rw [e] at this
    exact na (List.length_eq_zero_iff.1 (by simpa using this))
  have p : Phrase (dotted as ++ []) [dotted as] := .word _ _ _ ne (chars as ha) (fun _ _ e => by cases e) .nil
  refine Runs.bind (m_phrase (r := dotted ds) p t2.ok (t2.left.trans (by simp)) hc) fun v s3 ⟨e, t3⟩ => ?_
  subst e
  refine Runs.bind (m_none t3.ok (fun c t e => by rw [t3.left] at e; cases e; decide)) fun _ s4 ⟨_, t4⟩ => ?_
  rw [t3.left] at t4
  have m : More s4 := (rest_more t4.ok).2 (by rw [t4.left]; simp)
  have hs := rest_ch t4.left
  refine Runs.bind (Q := fun v s' => v = .list (.chain [pairV [] (dotted as ++ 64 :: dotted ds)]) ∧ Ok F s' ∧ rest s' = []) ?_ fun v s5 ⟨e, h5, r5⟩ => ?_
  · unfold addrBody
    refine Runs.test (p_ge _ s4) (fun x => absurd x (by unfold More at m; omega)) fun _ => ?_
    refine Runs.test (p_in _ s4 t4.ok m _) (fun _ => ?_) fun x => absurd (by rw [hs]; decide) x
    refine Runs.step (m := (adAt (M F (n + 4))).setattr me "pos" (.int s2.pos)) (a := ()) (s' := { s4 with pos := s2.pos }) rfl ?_
    refine Runs.step (m := (adAt (M F (n + 4))).setattr me "commentlist" (.it s2.cl)) (a := ()) (s' := { s4 with pos := s2.pos, cl := s2.cl }) rfl ?_
    have t24 := t3.trans t4
    have h' : Ok F { s4 with pos := s2.pos, cl := s2.cl } := ⟨t4.ok.small, t4.ok.fuel, t2.ok.low⟩
    have r' : rest { s4 with pos := s2.pos, cl := s2.cl } = dotted as ++ 64 :: (dotted ds ++ []) := by
      show s4.field.drop s2.pos.toNat = _
      rw [t24.field, List.append_nil]; exact t2.left
    refine Runs.bind (m_spec na ha nd hd h' r' (.inl rfl)) fun v s5 ⟨e, t5⟩ => ?_
    subst e
    have c5 : NoCom s5 := t5.com (by
      show s4.heap.getD s2.cl [] = []
      rw [t24.heap]; exact t2.com c1)
    refine Runs.step (m := (adAt (M F (n + 4))).getattr me "commentlist") (a := .it s5.cl) (s' := s5) rfl ?_
    refine Runs.step (a := .str []) (s' := s5) ?_ (Runs.pure ⟨rfl, t5.ok, t5.left⟩)
    show (Except.ok (V.str (joinT [32] (strsOf (s5.heap.getD s5.cl [])))), s5) = _
    rw [c5]; rfl
  · subst e
    refine (addr_tail (n := n + 3) h5 r5).mono ?_
    exact fun v s6 ⟨e, t6⟩ => ⟨e, t6.ok, t6.left⟩

theorem read_any {t : PStr} {v : V} (ne : t ≠ []) (small : (t.length : Int) ≤ ssizeMax)
    (one : ∀ F n (s : Ps), Ok F s → rest s = t → Runs (M F (n + 5) "getaddress" []) s fun v' s' => v' = .list (.chain [v]) ∧ Ok F s' ∧ rest s' = []) :
    ∃ s, addresses (2 * t.length + 2) (20 * t.length + 6) t = (.ok (.list (.chain [v])), s) := by
  have hl := List.length_pos_iff.2 ne
  unfold addresses
  rw [if_neg ne]
  have h : Ok (2 * t.length + 2) { field := t } := ⟨small, Nat.le_refl _, Int.le_refl _⟩
  obtain ⟨v', s, a, q⟩ := addresses_one (n := 20 * t.length + 5) (by omega) ne h rfl (one _ (20 * t.length) _ h rfl)
  exact ⟨s, by rw [← q]; exact a⟩

/-- `AddressList(phrase <local@domain>).addresslist` -/
theorem read_pair {as ds l : List PStr} {T : PStr} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a) (p : Phrase T l)
    (t : PStr) (et : t = T ++ 60 :: (dotted as ++ 64 :: (dotted ds ++ [62]))) (small : (t.length : Int) ≤ ssizeMax) :
    ∃ s, addresses (2 * t.length + 2) (20 * t.length + 6) t = (.ok (.list (.chain [pairV (joinT [32] l) (dotted as ++ 64 :: dotted ds)])), s) :=
  read_any (by rw [et]; simp) small fun _ _ _ h e => m_address na ha nd hd p h (e.trans et)
theorem read_bare {as ds : List PStr} (na : as ≠ []) (ha : ∀ a ∈ as, Atom a) (nd : ds ≠ []) (hd : ∀ a ∈ ds, Atom a)
    (t : PStr) (et : t = dotted as ++ 64 :: dotted ds) (small : (t.length : Int) ≤ ssizeMax) :
    ∃ s, addresses (2 * t.length + 2) (20 * t.length + 6) t = (.ok (.list (.chain [pairV [] (dotted as ++ 64 :: dotted ds)])), s) :=
  read_any (by rw [et]; simp) small fun _ _ _ h e => m_bare na ha nd hd h (e.trans et)
end
end PyLean.TextLibs.Em
