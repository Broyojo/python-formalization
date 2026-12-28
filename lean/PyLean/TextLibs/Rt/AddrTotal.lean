import PyLean.TextLibs.Rt.AddrGram

/-! Every text is read by the grammar of AddrGram.lean; for the relations with a local part: every text whose only white space is blank, tab, CR and LF. -/

namespace PyLean.TextLibs.Rt.Adr

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp PyLean.TextLibs.Ck PyLean.TextLibs.Em

/-- No other white space than blank, tab, CR and LF: no vertical tab, no no-break space and the like. -/
def Tame (t : PStr) : Prop := ∀ c ∈ t, UnicodeObj.isSpace c = true → c ∈ cs " \t\r\n"
theorem Tame.of {t r : PStr} (h : Tame t) (s : r <:+ t) : Tame r := fun c m => h c (s.mem m)

theorem suf_cons {c : Nat} {t r : PStr} (h : r <:+ t) : r <:+ c :: t := h.trans (List.suffix_cons c t)
theorem Frag.suf {e n t v r} (h : Frag e n t v r) : r <:+ t := by
  induction h with
  | over => exact List.suffix_refl _
  | close => exact List.suffix_cons _ _
  | lone => exact List.nil_suffix
  | pair _ _ ih => exact suf_cons (suf_cons ih)
  | inner _ _ _ i1 i2 => exact suf_cons (i2.trans i1)
  | char _ _ _ _ ih => exact suf_cons ih
theorem Skip.suf {t b k r} (h : Skip t b k r) : r <:+ t := by
  induction h with
  | done => exact List.suffix_refl _
  | comment f _ ih => exact suf_cons (ih.trans f.suf)
  | _ => rename_i ih; exact suf_cons ih
theorem Word.suf {e t a u} (h : Word e t a u) : u <:+ t := ⟨a, h.is.symm⟩
theorem Words.suf {t l k r} (h : Words t l k r) : r <:+ t := by
  induction h with
  | done => exact List.suffix_refl _
  | blank _ _ ih => exact suf_cons ih
  | quoted f _ ih | comment f _ ih => exact suf_cons (ih.trans f.suf)
  | word f _ ih => exact ih.trans f.suf
theorem Domain.suf {t l k r} (h : Domain t l k r) : r <:+ t := by
  induction h with
  | done => exact List.suffix_refl _
  | blank _ _ ih | dot _ ih => exact suf_cons ih
  | literal f _ ih | comment f _ ih => exact suf_cons (ih.trans f.suf)
  | word f _ ih => exact ih.trans f.suf
theorem Local.suf {t l k r} (h : Local t l k r) : r <:+ t := by
  induction h with
  | done => exact List.suffix_refl _
  | dot s _ ih => exact suf_cons (ih.trans s.suf)
  | quoted f s _ ih => exact suf_cons ((ih.trans s.suf).trans f.suf)
  | word f _ s _ ih => exact (ih.trans s.suf).trans f.suf
theorem Spec.suf {t l k r} (h : Spec t l k r) : r <:+ t := by
  cases h with
  | alone s l => exact l.suf.trans s.suf
  | bad s l s2 d => exact ((d.suf.trans s2.suf).trans ((List.suffix_cons _ _).trans l.suf)).trans s.suf
  | full s l s2 d => exact ((d.suf.trans s2.suf).trans ((List.suffix_cons _ _).trans l.suf)).trans s.suf
theorem Route.suf {t l k r} (h : Route t l k r) : r <:+ t := by
  induction h with
  | over => exact List.suffix_refl _
  | close => exact List.suffix_cons _ _
  | cut => exact List.nil_suffix
  | via s _ d s2 _ ih => exact suf_cons (((ih.trans s2.suf).trans d.suf).trans s.suf)
  | colon s _ ih => exact suf_cons (ih.trans s.suf)
  | spec _ s => exact (List.tail_suffix _).trans s.suf

/-- What stands at the front of a text: a character of `e`, or a word. -/
theorem word_total (e : PStr) (c : Nat) (t : PStr) (h : c ∉ e) : ∃ a u, Word e (c :: t) (c :: a) u := by
  suffices ∀ t : PStr, ∃ a u, t = a ++ u ∧ (∀ x ∈ a, x ∉ e) ∧ Stops e u by
    obtain ⟨a, u, e1, e2, e3⟩ := this t
    exact ⟨a, u, by rw [e1]; rfl, by simp, fun x m => by rcases List.mem_cons.1 m with rfl | m; exact h; exact e2 x m, e3⟩
  intro t; induction t with
  | nil => exact ⟨[], [], rfl, by simp, fun _ _ e => by cases e⟩
  | cons d t ih =>
    by_cases hd : d ∈ e
    · exact ⟨[], d :: t, rfl, by simp, fun x u e => by cases e; exact hd⟩
    · obtain ⟨a, u, e1, e2, e3⟩ := ih
      exact ⟨d :: a, u, by rw [e1]; rfl, fun x m => by rcases List.mem_cons.1 m with rfl | m; exact hd; exact e2 x m, e3⟩

theorem frag_total : ∀ (N : Nat) (e : PStr) (n : Bool) (t : PStr), 92 ∉ e → 40 ∉ e → t.length ≤ N → ∃ v r, Frag e n t v r
  | _, _, _, [], _, _, _ => ⟨[], [], .over⟩
  | 0, _, _, _ :: _, _, _, h => absurd h (by simp)
  | N + 1, e, n, c :: t, h1, h2, h => by
    simp only [List.length_cons] at h
    by_cases hc : c ∈ e
    · exact ⟨_, _, .close hc⟩
    by_cases h92 : c = 92
    · subst h92
      cases t with
      | nil => exact ⟨_, _, .lone h1⟩
      | cons d t =>
        obtain ⟨v, r, f⟩ := frag_total N e n t h1 h2 (by simp at h; omega)
        exact ⟨_, _, .pair h1 f⟩
    by_cases h40 : n = true ∧ c = 40
    · obtain ⟨rfl, rfl⟩ := h40
      obtain ⟨w, u, f⟩ := frag_total N (cs ")\r") true t (by decide) (by decide) (by omega)
      obtain ⟨v, r, f2⟩ := frag_total N e true u h1 h2 (by have := f.len; omega)
      exact ⟨_, _, .inner h2 f f2⟩
    · obtain ⟨v, r, f⟩ := frag_total N e n t h1 h2 (by omega)
      exact ⟨_, _, .char hc h92 (fun a b => h40 ⟨a, b⟩) f⟩
theorem quoted_total (t : PStr) : ∃ v r, Quoted t v r := frag_total _ _ _ t (by decide) (by decide) (Nat.le_refl _)
theorem paren_total (t : PStr) : ∃ v r, Paren t v r := frag_total _ _ _ t (by decide) (by decide) (Nat.le_refl _)
theorem literal_total (t : PStr) : ∃ v r, Literal t v r := frag_total _ _ _ t (by decide) (by decide) (Nat.le_refl _)

theorem skip_n : ∀ (N : Nat) (t : PStr), t.length ≤ N → ∃ b k r, Skip t b k r
  | _, [], _ => ⟨_, _, _, .done fun _ _ e => by cases e⟩
  | 0, _ :: _, h => absurd h (by simp)
  | N + 1, c :: t, h => by
    simp only [List.length_cons] at h
    by_cases h1 : c ∈ cs " \t"
    · obtain ⟨b, k, r, s⟩ := skip_n N t (by omega); exact ⟨_, _, _, .blank h1 s⟩
    by_cases h2 : c ∈ cs "\n\r"
    · obtain ⟨b, k, r, s⟩ := skip_n N t (by omega); exact ⟨_, _, _, .line h2 s⟩
    by_cases h3 : c = 40
    · subst h3
      obtain ⟨w, u, f⟩ := paren_total t
      obtain ⟨b, k, r, s⟩ := skip_n N u (by have := f.len; omega); exact ⟨_, _, _, .comment f s⟩
    · refine ⟨_, _, _, .done fun x u e m => ?_⟩
      cases e
      have : blankT = cs " \t" ++ cs "\n\r" ++ [40] := by decide
      rw [this] at m; simp only [List.mem_append, List.mem_singleton] at m
      exact m.elim (fun m => m.elim h1 h2) h3
theorem skip_total (t : PStr) : ∃ b k r, Skip t b k r := skip_n _ t (Nat.le_refl _)

theorem words_n : ∀ (N : Nat) (t : PStr), t.length ≤ N → ∃ l k r, Words t l k r
  | _, [], _ => ⟨_, _, _, .done fun _ _ e => by cases e⟩
  | 0, _ :: _, h => absurd h (by simp)
  | N + 1, c :: t, h => by
    simp only [List.length_cons] at h
    by_cases h1 : c ∈ cs " \t\r\n"
    · obtain ⟨b, k, r, s⟩ := words_n N t (by omega); exact ⟨_, _, _, .blank h1 s⟩
    by_cases h2 : c = 34
    · subst h2
      obtain ⟨w, u, f⟩ := quoted_total t
      obtain ⟨b, k, r, s⟩ := words_n N u (by have := f.len; omega); exact ⟨_, _, _, .quoted f s⟩
    by_cases h3 : c = 40
    · subst h3
      obtain ⟨w, u, f⟩ := paren_total t
      obtain ⟨b, k, r, s⟩ := words_n N u (by have := f.len; omega); exact ⟨_, _, _, .comment f s⟩
    by_cases h4 : c ∈ stopT
    · exact ⟨_, _, _, .done fun x u e => by cases e; exact h4⟩
    · have hp : c ∉ phraseT := fun m => by
        rcases (by decide : ∀ x ∈ phraseT, x ∈ cs " \t\r\n" ∨ x = 34 ∨ x = 40 ∨ x ∈ stopT) c m with m | m | m | m
        · exact h1 m
        · exact h2 m
        · exact h3 m
        · exact h4 m
      obtain ⟨a, u, f⟩ := word_total phraseT c t hp
      obtain ⟨b, k, r, s⟩ := words_n N u (by have := f.len; simp only [List.length_cons] at this; omega)
      exact ⟨_, _, _, .word f s⟩
theorem words_total (t : PStr) : ∃ l k r, Words t l k r := words_n _ t (Nat.le_refl _)

theorem domain_n : ∀ (N : Nat) (t : PStr), t.length ≤ N → ∃ l k r, Domain t l k r
  | _, [], _ => ⟨_, _, _, .done fun _ _ e => by cases e⟩
  | 0, _ :: _, h => absurd h (by simp)
  | N + 1, c :: t, h => by
    simp only [List.length_cons] at h
    by_cases h1 : c ∈ cs " \t"
    · obtain ⟨b, k, r, s⟩ := domain_n N t (by omega); exact ⟨_, _, _, .blank h1 s⟩
    by_cases h2 : c = 91
    · subst h2
      obtain ⟨w, u, f⟩ := literal_total t
      obtain ⟨b, k, r, s⟩ := domain_n N u (by have := f.len; omega); exact ⟨_, _, _, .literal f s⟩
    by_cases h3 : c = 40
    · subst h3
      obtain ⟨w, u, f⟩ := paren_total t
      obtain ⟨b, k, r, s⟩ := domain_n N u (by have := f.len; omega); exact ⟨_, _, _, .comment f s⟩
    by_cases h5 : c = 46
    · subst h5; obtain ⟨b, k, r, s⟩ := domain_n N t (by omega); exact ⟨_, _, _, .dot s⟩
    by_cases h4 : c ∈ cs ")<>@,:;\"]\r\n"
    · exact ⟨_, _, _, .done fun x u e => by cases e; exact h4⟩
    · have hp : c ∉ atomT := fun m => by
        rcases (by decide : ∀ x ∈ atomT, x ∈ cs " \t" ∨ x = 91 ∨ x = 40 ∨ x = 46 ∨ x ∈ cs ")<>@,:;\"]\r\n") c m with m | m | m | m | m
        · exact h1 m
        · exact h2 m
        · exact h3 m
        · exact h5 m
        · exact h4 m
      obtain ⟨a, u, f⟩ := word_total atomT c t hp
      obtain ⟨b, k, r, s⟩ := domain_n N u (by have := f.len; simp only [List.length_cons] at this; omega)
      exact ⟨_, _, _, .word f s⟩
theorem domain_total (t : PStr) : ∃ l k r, Domain t l k r := domain_n _ t (Nat.le_refl _)

theorem local_n : ∀ (N : Nat) (t : PStr), Tame t → t.length ≤ N → ∃ l k r, Local t l k r ∧ ((∃ c u, t = c :: u ∧ c ∉ cs "()<>@,:;[] \t\r\n") → r.length < t.length)
  | _, [], _, _ => ⟨_, _, _, .done (fun _ _ e => by cases e), fun ⟨_, _, e, _⟩ => by cases e⟩
  | 0, _ :: _, _, h => absurd h (by simp)
  | N + 1, c :: t, q, h => by
    simp only [List.length_cons] at h
    have qt : Tame t := q.of (List.suffix_cons _ _)
    by_cases h5 : c = 46
    · subst h5
      obtain ⟨b, k, u, s⟩ := skip_total t
      obtain ⟨l, k2, r, L, _⟩ := local_n N u (qt.of s.suf) (by have := s.len; omega)
      exact ⟨_, _, _, .dot s L, fun _ => by have := s.len; have := L.len; simp only [List.length_cons]; omega⟩
    by_cases h2 : c = 34
    · subst h2
      obtain ⟨w, u, f⟩ := quoted_total t
      obtain ⟨b, k, x, s⟩ := skip_total u
      obtain ⟨l, k2, r, L, _⟩ := local_n N x (qt.of (s.suf.trans f.suf)) (by have := s.len; have := f.len; omega)
      exact ⟨_, _, _, .quoted f s L, fun _ => by have := s.len; have := L.len; have := f.len; simp only [List.length_cons]; omega⟩
    by_cases h4 : c ∈ cs "()<>@,:;[] \t\r\n"
    · exact ⟨_, _, _, .done fun x u e => by cases e; exact h4, fun ⟨x, u, e, n⟩ => by cases e; exact absurd h4 n⟩
    · have hp : c ∉ atomT := fun m => by
        rcases (by decide : ∀ x ∈ atomT, x = 46 ∨ x = 34 ∨ x ∈ cs "()<>@,:;[] \t\r\n") c m with m | m | m
        · exact h5 m
        · exact h2 m
        · exact h4 m
      have hs : UnicodeObj.isSpace c = false := by
        cases e : UnicodeObj.isSpace c with
        | false => rfl
        | true => exact absurd ((by decide : ∀ x ∈ cs " \t\r\n", x ∈ cs "()<>@,:;[] \t\r\n") c (q c (by simp) e)) h4
      obtain ⟨a, u, f⟩ := word_total atomT c t hp
      obtain ⟨b, k, x, s⟩ := skip_total u
      have f1 := f.len
      simp only [List.length_cons] at f1
      obtain ⟨l, k2, r, L, _⟩ := local_n N x (q.of (s.suf.trans f.suf)) (by have := s.len; omega)
      exact ⟨_, _, _, .word f ⟨c, by simp, hs⟩ s L, fun _ => by have := s.len; have := L.len; simp only [List.length_cons]; omega⟩

theorem spec_n (t : PStr) (q : Tame t) : ∃ a k r, Spec t a k r ∧ ((∃ c u, t = c :: u ∧ c ∉ cs "()<>,:;[] \t\r\n") → r.length < t.length) := by
  obtain ⟨b, k, u, s⟩ := skip_total t
  obtain ⟨l, k2, r, L, p⟩ := local_n _ u (q.of s.suf) (Nat.le_refl _)
  have l1 := s.len; have l2 := L.len
  -- the first character is read by the local part, or is the `@` behind it
  have first (h : ∃ c v, t = c :: v ∧ c ∉ cs "()<>,:;[] \t\r\n") (n : r.head? ≠ some 64 ∨ r.length < u.length) : r.length < t.length := by
    obtain ⟨c, v, e, hc⟩ := h
    have : u = t := by
      cases s with
      | done => rfl
      | blank hb => cases e; exact absurd ((by decide : ∀ x ∈ cs " \t", x ∈ cs "()<>,:;[] \t\r\n") c hb) hc
      | line hb => cases e; exact absurd ((by decide : ∀ x ∈ cs "\n\r", x ∈ cs "()<>,:;[] \t\r\n") c hb) hc
      | comment => cases e; exact absurd (by decide) hc
    subst this
    rcases n with n | n
    · by_cases h64 : c = 64
      · subst h64
        cases L with
        | done => rw [e] at n; exact absurd rfl n
        | word f => rw [e] at f; obtain ⟨x, y, z⟩ := List.exists_cons_of_ne_nil f.ne
                    have i := f.is; rw [z] at i; cases i; exact absurd (f.free 64 (by rw [z]; simp)) (by decide)
        | dot => cases e
        | quoted => cases e
      · exact p ⟨c, v, e, fun m => by
          rcases (by decide : ∀ x ∈ cs "()<>@,:;[] \t\r\n", x = 64 ∨ x ∈ cs "()<>,:;[] \t\r\n") c m with m | m
          · exact h64 m
          · exact hc m⟩
    · exact n
  by_cases h : r.head? = some 64
  · obtain ⟨x, rfl⟩ : ∃ x, r = 64 :: x := by
      cases r with
      | nil => cases h
      | cons c x => cases h; exact ⟨x, rfl⟩
    obtain ⟨b2, k3, y, s2⟩ := skip_total x
    obtain ⟨d, k4, r, D⟩ := domain_total y
    have l3 := s2.len; have l4 := D.len
    simp only [List.length_cons] at l2
    by_cases hd : d = [] ∨ r.head? = some 64
    · exact ⟨_, _, _, .bad s L s2 D hd, fun _ => by omega⟩
    · rw [not_or] at hd
      exact ⟨_, _, _, .full s L s2 D hd.1 hd.2, fun _ => by omega⟩
  · exact ⟨_, _, _, .alone s L h, fun z => first z (.inl h)⟩

theorem route_n : ∀ (N : Nat) (t : PStr), Tame t → t.length ≤ N → ∃ a k r, Route t a k r
  | _, [], _, _ => ⟨_, _, _, .over⟩
  | 0, _ :: _, _, h => absurd h (by simp)
  | N + 1, c :: t, q, h => by
    simp only [List.length_cons] at h
    have qt : Tame t := q.of (List.suffix_cons _ _)
    obtain ⟨b, k, u, s⟩ := skip_total t
    have l1 := s.len
    by_cases h1 : c = 62
    · subst h1; exact ⟨_, _, _, .close⟩
    by_cases h2 : c = 58
    · subst h2
      obtain ⟨a, k2, r, R⟩ := route_n N u (qt.of s.suf) (by omega)
      exact ⟨_, _, _, .colon s R⟩
    by_cases h3 : c = 64
    · subst h3
      by_cases hu : u = []
      · subst hu; exact ⟨_, _, _, .cut s⟩
      obtain ⟨d, k2, x, D⟩ := domain_total u
      obtain ⟨b2, k3, y, s2⟩ := skip_total x
      obtain ⟨a, k4, r, R⟩ := route_n N y (qt.of ((s2.suf.trans D.suf).trans s.suf)) (by have := D.len; have := s2.len; omega)
      exact ⟨_, _, _, .via s hu D s2 R⟩
    · obtain ⟨a, k, r, S, _⟩ := spec_n (c :: t) q
      exact ⟨_, _, _, .spec (by rw [show cs ">@:" = [62, 64, 58] by decide]; simp [h1, h2, h3]) S⟩

theorem Words.head {t l k r} (h : Words t l k r) : t = r ∨ ∃ c u, t = c :: u ∧ c ∉ stopT := by
  cases h with
  | done => exact .inl rfl
  | blank hc => exact .inr ⟨_, _, rfl, (by decide : ∀ x ∈ cs " \t\r\n", x ∉ stopT) _ hc⟩
  | quoted => exact .inr ⟨_, _, rfl, by decide⟩
  | comment => exact .inr ⟨_, _, rfl, by decide⟩
  | word f =>
    obtain ⟨x, y, z⟩ := List.exists_cons_of_ne_nil f.ne
    refine .inr ⟨x, y ++ _, by rw [f.is, z]; rfl, fun m => f.free x (by rw [z]; simp) ((by decide : ∀ x ∈ stopT, x ∈ phraseT) x m)⟩
theorem Words.some_less {t w l k r} (h : Words t (w :: l) k r) : r.length < t.length := by
  generalize e : w :: l = l' at h
  induction h with
  | done => cases e
  | blank _ _ ih => have := ih e; simp only [List.length_cons]; omega
  | quoted f W _ => have := f.len; have := W.len; simp only [List.length_cons]; omega
  | comment f _ ih => have := f.len; have := ih e; simp only [List.length_cons]; omega
  | word f W _ => have := f.len; have := W.len; omega

theorem addr_n : ∀ (N : Nat), (∀ t, Tame t → t.length ≤ N → ∃ m r, Addr t m r ∧ r <:+ t ∧ (t ≠ [] → r.length < t.length)) ∧
    ∀ t, Tame t → t.length ≤ N → ∃ m r, Members t m r ∧ r <:+ t
  | 0 => by
    constructor
    · intro t _ h
      have : t = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      exact ⟨[], [], .mk (z := []) (.done fun _ _ e => by cases e) (.done fun _ _ e => by cases e) .nothing (.done fun _ _ e => by cases e), List.suffix_refl _, fun n => absurd rfl n⟩
    · intro t _ h
      have : t = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; exact ⟨_, _, .over, List.suffix_refl _⟩
  | N + 1 => by
    obtain ⟨iA, iM⟩ := addr_n N
    have A : ∀ t, Tame t → t.length ≤ N + 1 → ∃ m r, Addr t m r ∧ r <:+ t ∧ (t ≠ [] → r.length < t.length) := by
      intro t q h
      obtain ⟨b, k, u, s⟩ := skip_total t
      obtain ⟨l, k1, x, W⟩ := words_total u
      have l1 := s.len; have l2 := W.len
      have qx := q.of (W.suf.trans s.suf)
      suffices ∃ m y, Core k u l k1 x m y ∧ y <:+ t ∧ (t ≠ [] → y.length < t.length) by
        obtain ⟨m, y, C, sy, ly⟩ := this
        obtain ⟨b2, k2, z, s2⟩ := skip_total y
        refine ⟨m, _, .mk s W C s2, ?_, fun n => ?_⟩
        · split
          · exact ((List.tail_suffix _).trans s2.suf).trans sy
          · exact s2.suf.trans sy
        · have := ly n; have := s2.len
          split
          · rw [List.length_tail]; omega
          · omega
      cases x with
      | nil =>
        have p : t ≠ [] → ([] : PStr).length < t.length := fun n => by simpa using List.length_pos_iff.2 n
        cases l with
        | nil => exact ⟨_, _, .nothing, List.nil_suffix, p⟩
        | cons w l => exact ⟨_, _, .first (fun _ _ e => by cases e), List.nil_suffix, p⟩
      | cons c x =>
        have sx : x <:+ t := (List.suffix_cons _ _).trans (W.suf.trans s.suf)
        simp only [List.length_cons] at l2
        by_cases h1 : c = 64
        · subst h1
          obtain ⟨a, k2, y, S, p⟩ := spec_n u (q.of s.suf)
          refine ⟨_, _, .spec S, S.suf.trans s.suf, fun _ => ?_⟩
          have : ∃ c v, u = c :: v ∧ c ∉ cs "()<>,:;[] \t\r\n" := by
            rcases W.head with e | ⟨c, v, e, n⟩
            · exact ⟨64, x, e, by decide⟩
            · refine ⟨c, v, e, fun m => ?_⟩
              rcases (by decide : ∀ x ∈ cs "()<>,:;[] \t\r\n", x ∈ stopT ∨ x ∈ blankT) c m with m | m
              · exact n m
              · exact s.stops c v e m
          have := p this; omega
        by_cases h2 : c = 60
        · subst h2
          obtain ⟨b2, k2, y, s2⟩ := skip_total x
          obtain ⟨a, k3, r, R⟩ := route_n _ y (q.of (s2.suf.trans sx)) (Nat.le_refl _)
          exact ⟨_, _, .angle s2 R, (R.suf.trans s2.suf).trans sx, fun _ => by have := s2.len; have := R.len; omega⟩
        by_cases h3 : c = 58
        · subst h3
          obtain ⟨m, r, M, sm⟩ := iM x (q.of sx) (by omega)
          exact ⟨_, _, .group M, sm.trans sx, fun _ => by have := sm.length_le; omega⟩
        have hc : c ∉ cs "@:<" := by rw [show cs "@:<" = [64, 58, 60] by decide]; simp [h1, h2, h3]
        cases l with
        | nil => exact ⟨_, _, .stray hc, sx, fun _ => by omega⟩
        | cons w l => exact ⟨_, _, .first fun _ _ e => by cases e; exact hc, W.suf.trans s.suf, fun _ => by have := W.some_less; omega⟩
    refine ⟨A, fun t q h => ?_⟩
    by_cases ht : t = []
    · subst ht; exact ⟨_, _, .over, List.suffix_refl _⟩
    obtain ⟨b, k, u, s⟩ := skip_total t
    by_cases h1 : u.head? = some 59
    · obtain ⟨x, rfl⟩ : ∃ x, u = 59 :: x := by
        cases u with
        | nil => cases h1
        | cons c x => cases h1; exact ⟨x, rfl⟩
      exact ⟨_, _, .close ht s, (List.suffix_cons _ _).trans s.suf⟩
    · obtain ⟨m, v, a, sv, lv⟩ := A u (q.of s.suf) (by have := s.len; omega)
      have : v.length < t.length := by
        by_cases hu : u = []
        · subst hu; have := sv.length_le; have := List.length_pos_iff.2 ht; simp only [List.length_nil] at *; omega
        · have := lv hu; have := s.len; omega
      obtain ⟨m2, r, M, sr⟩ := iM v (q.of (sv.trans s.suf)) (by omega)
      exact ⟨_, _, .more ht s h1 a M, (sr.trans sv).trans s.suf⟩

theorem addr_total (t : PStr) (q : Tame t) : ∃ m r, Addr t m r := by
  obtain ⟨m, r, A, _⟩ := (addr_n _).1 t q (Nat.le_refl _); exact ⟨m, r, A⟩
theorem listed_n : ∀ (N : Nat) (t : PStr), Tame t → t.length ≤ N → ∃ m, Listed t m
  | _, [], _, _ => ⟨_, .over⟩
  | 0, _ :: _, _, h => absurd h (by simp)
  | N + 1, c :: t, q, h => by
    obtain ⟨m, u, A, s, p⟩ := (addr_n _).1 (c :: t) q (Nat.le_refl _)
    have p := p (by simp)
    obtain ⟨m2, L⟩ := listed_n N u (q.of s) (by omega)
    exact ⟨_, .more (by simp) A L⟩
theorem listed_total (t : PStr) (q : Tame t) : ∃ m, Listed t m := listed_n _ t q (Nat.le_refl _)
end PyLean.TextLibs.Rt.Adr
