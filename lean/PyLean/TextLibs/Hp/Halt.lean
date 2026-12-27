import PyLean.TextLibs.Hp.TokLaw

/-! Patterns that never read past a `>`: what stands behind it does not matter to them, if the text before it has no quotes. -/

namespace PyLean.TextLibs.Hp

open PyLean PyLean.CoreLibs.Cli

/-- Neither `&` nor a quote. -/
def Plainc (x : Nat) : Prop := x ≠ 38 ∧ x ≠ 39 ∧ x ≠ 34
def PlainT (t : T) : Prop := ∀ x ∈ t, Plainc x

/-- The set takes neither `>` nor a character of such a text. -/
def Rx.Dead : Rx → Prop
  | .set p => p 62 = false ∧ ∀ x, Plainc x → p x = false
  | _ => False
def Rx.Halts : Rx → Prop
  | .set p => p 62 = false
  | .seq a b => a.Halts ∧ (b.Halts ∨ a.Dead)
  | .alt a b => a.Halts ∧ b.Halts
  | .star a | .grp _ a => a.Halts
  | _ => True

/-- Two states before the same `>`, at `n`, with anything behind it. -/
def St (n : Nat) (s s' : At) : Prop := ∃ v b b', s.rest = v ++ 62 :: b ∧ s'.rest = v ++ 62 :: b' ∧ (∀ x ∈ v, Plainc x) ∧ s.pos + v.length = n ∧ s'.pos = s.pos ∧ s'.prev = s.prev ∧ s'.caps = s.caps

theorem starM_stop {a : Rx} {n : Nat}
    (ih : ∀ (s s' : At) (k k' : At → Option At), St n s s' → (∀ t t', St n t t' → Alike 0 (k t) (k' t')) → Alike 0 (a.m s k) (a.m s' k')) :
    ∀ (i i' : Nat) (s s' : At) (k k' : At → Option At), n - s.pos < i → n - s.pos < i' → St n s s' → (∀ t t', St n t t' → Alike 0 (k t) (k' t')) →
      Alike 0 (starM a.m i s k) (starM a.m i' s' k')
  | 0, _, _, _, _, _, h, _, _, _ => by omega
  | _, 0, _, _, _, _, _, h, _, _ => by omega
  | i + 1, i' + 1, s, s', k, k', h1, h2, h, hk => by
    rw [starM_succ, starM_succ]
    refine Alike.orElse (ih _ _ _ _ h fun t t' ht => ?_) (hk _ _ h)
    obtain ⟨v, _, _, _, _, _, e1, e2, _⟩ := id h
    obtain ⟨w, _, _, _, _, _, e3, e4, _⟩ := id ht
    rw [e2, e4]
    split
    · exact starM_stop ih i i' t t' k k' (by omega) (by omega) ht hk
    · rfl

theorem m_stop {n : Nat} : ∀ (r : Rx) (_ : r.Halts) (s s' : At) (k k' : At → Option At), St n s s' → (∀ t t', St n t t' → Alike 0 (k t) (k' t')) → Alike 0 (r.m s k) (r.m s' k')
  | .eps, _, _, _, _, _, h, hk => hk _ _ h
  | .set p, hp, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, e3, e4, e5, e6, e7⟩ := h
    have hp : p 62 = false := hp
    simp only [Rx.m, e1, e2]
    cases v with
    | nil => simp only [List.nil_append, hp, Bool.false_eq_true, if_false]; rfl
    | cons x v =>
      simp only [List.cons_append]
      split
      · refine hk _ _ ⟨v, b, b', rfl, rfl, fun y hy => e3 y (by simp [hy]), ?_, by simp only [e5], rfl, e7⟩
        simp only [List.length_cons] at e4; simp only []; omega
      · rfl
  | .seq a b, hr, s, s', k, k', h, hk => by
    simp only [Rx.m]
    rcases hr.2 with hb | hd
    · exact m_stop a hr.1 _ _ _ _ h fun t t' ht => m_stop b hb _ _ _ _ ht hk
    · cases a with
      | set p =>
        obtain ⟨v, b1, b2, e1, e2, e3, _⟩ := h
        have hd : p 62 = false ∧ ∀ x, Plainc x → p x = false := hd
        simp only [Rx.m, e1, e2]
        cases v with
        | nil => simp only [List.nil_append, hd.1, Bool.false_eq_true, if_false]; rfl
        | cons x v => simp only [List.cons_append, hd.2 x (e3 x (by simp)), Bool.false_eq_true, if_false]; rfl
      | _ => exact hd.elim
  | .alt a b, hr, s, s', k, k', h, hk => by
    rw [alt_m, alt_m]; exact Alike.orElse (m_stop a hr.1 _ _ _ _ h hk) (m_stop b hr.2 _ _ _ _ h hk)
  | .star a, hr, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, e3, e4, _⟩ := id h
    refine starM_stop (m_stop a hr) _ _ _ _ _ _ ?_ ?_ h hk
    · rw [e1, List.length_append, List.length_cons]; omega
    · rw [e2, List.length_append, List.length_cons]; omega
  | .ahead p, _, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, _⟩ := id h
    simp only [Rx.m, e1, e2]
    cases v <;> simp only [List.nil_append, List.cons_append] <;> split <;> first | exact hk _ _ h | rfl
  | .notAhead p, _, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, _⟩ := id h
    simp only [Rx.m, e1, e2]
    cases v <;> simp only [List.nil_append, List.cons_append] <;> split <;> first | exact hk _ _ h | rfl
  | .behind p, _, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', _, _, _, _, _, e6, _⟩ := id h
    simp only [Rx.m, e6]
    cases s.prev with
    | none => rfl
    | some c => simp only []; split
                · exact hk _ _ h
                · rfl
  | .eof, _, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, _⟩ := h
    simp only [Rx.m, e1, e2]
    rw [if_neg (by simp), if_neg (by simp)]; rfl
  | .grp i a, hr, s, s', k, k', h, hk => by
    obtain ⟨v, b, b', e1, e2, e3, e4, e5, _⟩ := id h
    refine m_stop a hr _ _ _ _ h fun t t' ht => hk _ _ ?_
    obtain ⟨w, c, c', f1, f2, f3, f4, f5, f6, f7⟩ := ht
    refine ⟨w, c, c', f1, f2, f3, f4, f5, f6, ?_⟩
    simp only [f7, f5, e5, e1, e2]
    congr 2
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-- The outcome is the same whatever stands behind the `>`. -/
def Stops (r : Rx) : Prop := ∀ (n : Nat) (s s' : At), St n s s' → Alike 0 (r.m s some) (r.m s' some)

theorem halts_stops {r : Rx} (h : r.Halts) : Stops r := fun _ s s' hs => m_stop r h s s' _ _ hs fun t t' ht => by
  obtain ⟨_, _, _, _, _, _, _, e5, _, e7⟩ := ht; simp [Alike, e5, e7]

/-- Halting parts, and then a `>` or nothing. -/
theorem last_stops (l : List Rx) (z : Rx) (hz : z = ch '>' ∨ z = Rx.opt (ch '>')) (hl : ∀ r ∈ l, r.Halts) : Stops (rx (l ++ [z])) := by
  intro n
  induction l with
  | nil =>
    intro s s' h
    obtain ⟨v, b, b', e1, e2, e3, e4, e5, e6, e7⟩ := h
    have g : ∀ c : Nat, (c == '>'.toNat) = (c == 62) := fun _ => rfl
    have hch : ∀ (q q' : Option At), Alike 0 q q' → Alike 0 (((ch '>').m s some).orElse fun _ => q) (((ch '>').m s' some).orElse fun _ => q') := by
      intro q q' hq
      refine Alike.orElse ?_ hq
      simp only [ch, Rx.m, e1, e2, g]
      cases v with
      | nil => simp [Alike, e5, e7]
      | cons x v => simp only [List.cons_append]; split
                    · simp [Alike, e5, e7]
                    · rfl
    have hs : Alike 0 (some s) (some s') := by simp [Alike, e5, e7]
    rcases hz with rfl | rfl
    · have := hch none none rfl
      have e : ∀ o : Option At, (o.orElse fun _ => none) = o := by intro o; cases o <;> rfl
      rw [e, e] at this; exact this
    · show Alike 0 ((Rx.alt (ch '>') .eps).m s some) ((Rx.alt (ch '>') .eps).m s' some)
      rw [alt_m, alt_m]; exact hch _ _ hs
  | cons r l ih =>
    intro s s' h
    exact m_stop r (hl r (by simp)) _ _ _ _ h fun t t' ht => ih (fun r hr => hl r (by simp [hr])) t t' ht

/-- The places before a `>` at `n`. -/
theorem st_at {t : T} (ht : PlainT t) {n a : Nat} (hn : t[n]? = some 62) (ha : a ≤ n) (b : T) : St n (atPos t a) (atPos (t ++ b) a) := by
  obtain ⟨hl, h62⟩ := List.getElem?_eq_some_iff.1 hn
  have hd : t.drop a = (t.drop a).take (n - a) ++ 62 :: t.drop (n + 1) := by
    conv => lhs; rw [← List.take_append_drop (n - a) (t.drop a)]
    rw [List.drop_drop, show a + (n - a) = n by omega, List.drop_eq_getElem_cons hl, h62]
  refine ⟨(t.drop a).take (n - a), t.drop (n + 1), t.drop (n + 1) ++ b, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [(at0 t a).1]; exact hd
  · rw [(at0 (t ++ b) a).1, List.drop_append_of_le_length (by omega)]
    conv => lhs; rw [hd]
    simp
  · intro x hx; exact ht x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  · simp only [atPos, List.length_take, List.length_drop]; omega
  · simp only [atPos, List.length_append]; omega
  · simp only [atPos, List.length_append]
    have e1 : min ((a : Int)).toNat (t.length + b.length) = a := by omega
    have e2 : min ((a : Int)).toNat t.length = a := by omega
    rw [e1, e2]
    split
    · rfl
    · rw [List.getElem?_append_left (by omega)]

theorem rmatch_stops {r : Rx} (hr : Stops r) {t : T} (ht : PlainT t) {n a : Nat} (hn : t[n]? = some 62) (ha : a ≤ n) (b : T) : rmatch r (t ++ b) a = rmatch r t a := by
  have h := st_at ht hn ha b
  have h1 := alike_mt (p := (atPos t a).pos) (hr n _ _ h)
  obtain ⟨_, _, _, _, _, _, _, e5, _⟩ := h
  unfold rmatch
  rw [e5]
  rw [Nat.add_zero] at h1
  rw [h1]
  cases r.m (atPos t a) some <;> simp [Mt.up]

theorem searchGo_ge {r : Rx} : ∀ {t : T} {prev : Option Nat} {p : Nat} {m : Mt}, searchGo r prev p t = some m → p ≤ m.start
  | [], prev, p, m, h => by
    rw [searchGo] at h
    cases h1 : r.m ⟨prev, p, [], []⟩ some with
    | none => rw [h1] at h; cases h
    | some e => rw [h1] at h; cases h; exact Nat.le_refl _
  | c :: t, prev, p, m, h => by
    rw [searchGo] at h
    split at h
    · cases h; exact Nat.le_refl _
    · have := searchGo_ge h; omega

theorem searchGo_stops {r : Rx} (hr : Stops r) (b b' : T) : ∀ (v : T) (prev : Option Nat) (p : Nat) (m : Mt), (∀ x ∈ v, Plainc x) → searchGo r prev p (v ++ 62 :: b) = some m → m.start ≤ p + v.length →
    searchGo r prev p (v ++ 62 :: b') = some m
  | v, prev, p, m, hv, h, hm => by
    have hst : St (p + v.length) ⟨prev, p, v ++ 62 :: b, []⟩ ⟨prev, p, v ++ 62 :: b', []⟩ := ⟨v, b, b', rfl, rfl, hv, rfl, rfl, rfl, rfl⟩
    have ha := hr _ _ _ hst
    have key : ∀ x q, v ++ 62 :: b = x :: q → ∃ q', v ++ 62 :: b' = x :: q' ∧ ((v = [] ) ∨ ∃ v', v = x :: v' ∧ q = v' ++ 62 :: b ∧ q' = v' ++ 62 :: b') := by
      intro x q h
      cases v with
      | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨b', by simp [h.1], .inl rfl⟩
      | cons y v => simp only [List.cons_append, List.cons.injEq] at h; exact ⟨v ++ 62 :: b', by simp [h.1], .inr ⟨v, by simp [h.1], h.2.symm, rfl⟩⟩
    cases h1 : v ++ 62 :: b with
    | nil => cases v <;> cases h1
    | cons x q =>
      obtain ⟨q', h2, h3⟩ := key x q h1
      rw [h1] at h ha; rw [h2] at ha; rw [h2]
      simp only [searchGo] at h ⊢
      unfold Alike at ha
      cases o1 : r.m ⟨prev, p, x :: q, []⟩ some with
      | some e =>
        rw [o1] at h ha
        cases o2 : r.m ⟨prev, p, x :: q', []⟩ some with
        | none => rw [o2] at ha; cases ha
        | some e' =>
          rw [o2] at ha
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Nat.add_zero] at ha
          simp only [ha.1, ha.2]; exact h
      | none =>
        rw [o1] at h ha
        cases o2 : r.m ⟨prev, p, x :: q', []⟩ some with
        | some e' => rw [o2] at ha; cases ha
        | none =>
          simp only [] at h ⊢
          rcases h3 with rfl | ⟨v', rfl, rfl, rfl⟩
          · have := searchGo_ge h; simp only [List.length_nil] at hm; omega
          · exact searchGo_stops hr b b' v' _ _ m (fun x hx => hv x (by simp [hx])) h (by simp only [List.length_cons] at hm; omega)
termination_by v => v.length
decreasing_by simp_all

theorem rsearch_stops {r : Rx} (hr : Stops r) {t : T} (ht : PlainT t) {n a : Nat} (hn : t[n]? = some 62) (ha : a ≤ n) {m : Mt} (h : rsearch r t a = some m) (hm : m.start ≤ n) (b : T) :
    rsearch r (t ++ b) a = some m := by
  obtain ⟨v, c, c', e1, e2, e3, e4, e5, e6, _⟩ := st_at ht hn ha b
  unfold rsearch at h ⊢
  simp only [] at h ⊢
  rw [e1] at h; rw [e2, e5, e6]
  exact searchGo_stops hr c c' v _ _ m e3 h (by omega)

/-! ### The patterns of the module -/

theorem tagfind_stops : Stops tagfindRx := halts_stops (by
  simp [tagfindRx, afterRx, rx, Rx.Halts, ch, tagCh, sp, slash, gt, isAlpha])
theorem quote_dead (c : Char) (h : c = '\'' ∨ c = '"') : (ch c).Dead := by
  rcases h with rfl | rfl
  · exact ⟨rfl, fun x hx => by simp only [beq_eq_false_iff_ne]; exact hx.2.1⟩
  · exact ⟨rfl, fun x hx => by simp only [beq_eq_false_iff_ne]; exact hx.2.2⟩
theorem value_halts : valueRx.Halts :=
  ⟨⟨rfl, .inr (quote_dead _ (.inl rfl))⟩, ⟨rfl, .inr (quote_dead _ (.inr rfl))⟩, trivial, .inl ⟨rfl, .inl trivial⟩⟩
theorem name_halts : attrnameRx.Halts := ⟨trivial, .inl ⟨rfl, .inl ⟨rfl, .inl trivial⟩⟩⟩
theorem eq_halts : eqRx.Halts := ⟨rfl, .inl ⟨rfl, .inl ⟨rfl, .inl trivial⟩⟩⟩
theorem after_halts : afterRx.Halts := ⟨rfl, rfl, .inl ⟨trivial, .inl trivial⟩⟩
theorem attrfind_stops : Stops attrfindRx := halts_stops
  ⟨name_halts, .inl ⟨⟨⟨eq_halts, .inl ⟨value_halts, .inl trivial⟩⟩, trivial⟩, .inl ⟨after_halts, .inl trivial⟩⟩⟩
theorem locate_stops : Stops locatetagendRx := last_stops [.set isAlpha, .star (.set tagCh), .star (.set fun c => sp c || slash c),
    .star (rx [attrnameRx, Rx.opt (rx [eqRx, valueRx]), .star (.set fun c => sp c || slash c)])] (Rx.opt (ch '>')) (.inr rfl) (by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact ⟨name_halts, .inl ⟨⟨⟨eq_halts, .inl ⟨value_halts, .inl trivial⟩⟩, trivial⟩, .inl ⟨rfl, .inl trivial⟩⟩⟩)
theorem endtagopen_stops : Stops endtagopenRx := halts_stops ⟨rfl, .inl ⟨rfl, .inl ⟨rfl, .inl trivial⟩⟩⟩
theorem abrupt_stops : Stops commentabruptcloseRx := last_stops [Rx.opt (ch '-')] (ch '>') (.inl rfl) (by
  intro r hr; rw [List.mem_singleton] at hr; subst hr; exact ⟨rfl, trivial⟩)
theorem close_stops : Stops commentcloseRx' := last_stops [ch '-', ch '-', Rx.opt (ch '!')] (ch '>') (.inl rfl) (by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rfl
  · rfl
  · exact ⟨rfl, trivial⟩)
theorem piclose_stops : Stops picloseRx := by
  have h := last_stops [] (ch '>') (.inl rfl) (by simp)
  exact h

end PyLean.TextLibs.Hp
